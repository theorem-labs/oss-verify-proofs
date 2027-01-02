(*         (Part D,           ): dsl_ser_u32(S, v) on the PLAIN image (dsl.c; table form), compositional over the S cells:
   [s] -> [s ++ ser_u32 v]. H_seru32's twin: on the plain image dsl_ser_bytes is inlined, so the function stores v's four
   little-endian bytes at sp+12 and folds them in a loop that stops at the 4 MiB cap (raising the truncation flag). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import P_serraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_SER_U32 : Z := AddrP.f_dsl_ser_u32.

(** an [sb] of a non-literal register: name its byte and file the store (H_seru32.sb_fix over the plain image) *)
Ltac psb_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?w)) _) => change (le1 w) with [Z_to_bv 8 (bv_unsigned w)]; mem_after_store
  end.

(** a 16-byte junk frame as 12 junk bytes and the four one-byte cells the stores fill *)
Lemma cb16_bytes4 : forall (m : word -> option byte) A (j : list byte),
  rw_cells psegs m A [CB 16 j] ->
  exists (j12 : list byte) (b12 b13 b14 b15 : byte), rw_cells psegs m A [CB 12 j12; C1 b12; C1 b13; C1 b14; C1 b15].
Proof.
  intros m A j H. pose proof H as [[[WJ WR] _] _]. cbn [cell_wf] in WJ.
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 j]]]]]]]]]]]]]]]]];
    cbn [length] in WJ; try discriminate WJ.
  exists [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11], b12, b13, b14, b15.
  eapply rw_cells_recast; [exact H| | reflexivity| reflexivity]. cbn [cells_wf cell_wf length]. repeat split.
Qed.

(** the cap counter the entry computes: and(snez(c >> 22) - 1, c - 4 MiB) is c - 4 MiB for any count c <= 4 MiB *)
Lemma p32_counter : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land ((Z.b2z (0 <? (c mod 18446744073709551616) ≫ 22) + -1) mod 18446744073709551616)
                     ((c + -4194304) mod 18446744073709551616)) = Z_to_bv 64 (c - 4194304).
Proof.
  intros c Hc. destruct (Z.eq_dec c 4194304) as [->|NE]; [reflexivity|].
  replace ((c mod 18446744073709551616) ≫ 22) with 0
    by (rewrite Z.mod_small by lia; rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
  change ((Z.b2z (0 <? 0) + -1) mod 18446744073709551616) with (Z.ones 64).
  rewrite Z.land_comm, Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.mod_mod by lia. rewrite Z_to_bv_mod64'. try (f_equal; lia).
Qed.

(** the same when the count is a variable (no [mod] on the shifted word) *)
Lemma p32_counter0 : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land ((Z.b2z (0 <? c ≫ 22) + -1) mod 18446744073709551616) ((c + -4194304) mod 18446744073709551616))
  = Z_to_bv 64 (c - 4194304).
Proof. intros c Hc. rewrite <- (p32_counter c Hc). rewrite (Z.mod_small c) by lia. reflexivity. Qed.

(** what the loop leaves, over an ABSTRACT accepted prefix [acc] and flag [tr]: back at ra, sp restored, S folded *)
Definition p32_post (x1 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo A : Z) (acc : list Z) (tr : Z) (bz : list Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ ((zlength acc + 4 <= 4194304
         /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + 4)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < 4 /\ zlength acc + j = 4194304
            /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

Section P32Loop.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp lo A : Z) (acc : list Z) (tr : Z) (b0 b1 b2 b3 : byte) (j12 : list byte)
            (m : word -> option byte).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis SPL : lo + 16 <= sp.
  Hypothesis LO0 : 0 <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis AW : A + 20 <= lo \/ sp <= A.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.
  Hypothesis FR0 : rw_cells psegs m (sp + -16) [CB 12 j12; C1 b0; C1 b1; C1 b2; C1 b3].
  Hypothesis ST0 : stk psegs m lo (sp + -16).

  Let bs := [b0; b1; b2; b3].
  Let POST := p32_post x1 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A acc tr
                (map bv_unsigned bs) m.

  (** the loop at + 0x54: i bytes taken (S = h_i, c + i, tr), a1 = c + i - 4 MiB, a2 = 4 - i, a3 = sp - 4 + i, a4 = c + 1 + i,
      a5 = the FNV prime *)
  Lemma p32_loop : forall (k : nat) (i : Z) (mi : word -> option byte) (x16 x17 : word),
    Z.to_nat (4 - i) = k -> 0 <= i < 4 -> zlength acc + i <= 4194304 ->
    munch [(A, A + 20)] m mi -> wmono psegs m mi -> mem_inv psegs mi ->
    rw_cells psegs mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 (zlength acc + i - 4194304))
               (Z_to_bv 64 (4 - i)) (Z_to_bv 64 (sp + -4 + i)) (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 1099511628211) x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_ser_u32 + 0x54))) fc None mi (seg_rom psegs)).
  Proof using AP AB SPL LO0 SPH AW ACL FR0 ST0.
    induction k as [|k IH]; intros i mi x16 x17 Hk Hi Hc MU WM MIi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = 4%nat) by reflexivity.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    (* the frame and its four bytes in the loop's memory *)
    assert (FRi : rw_cells psegs mi (sp + -16) [CB 12 j12; C1 b0; C1 b1; C1 b2; C1 b3])
      by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]).
    assert (STi : stk psegs mi lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]).
    pose proof (proj1 (rw_cells_app psegs _ (sp + -16) [CB 12 j12] _) FRi) as [_ BUF].
    apply rw_cells_bytes_at in BUF. cbn [cells_size csize cells_bytes cbytes app Nat.add] in BUF.
    replace (sp + -16 + Z.of_nat 12) with (sp + -4) in BUF by lia.
    (* beqz a1 *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: truncated := 1 ; addi sp,16 ; ret *)
      br_t K0. clear K0.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (FRx : rw_cells psegs mx (sp + -16) [CB 12 j12; C1 b0; C1 b1; C1 b2; C1 b3])
          by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
        assert (STx : stk psegs mx lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
      release_frame FRx STx sp. zstep.
      apply evt_done. unfold POST, p32_post. do 9 eexists.
      split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact STx|].
      right. exists i. split; [lia|]. split; [exact CAP|]. eassumption.
    - br_f K0. clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(cbn; lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegs _ (sp + -4) bs i b (wa (sp + -4 + i)) BUF NB ltac:(lia) eq_refl) as RD.
      (* lbu ; ld h ; a2-1 ; a3+1 ; xor ; mul *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (H_fold.firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
            rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd h ; sd count ; a4+1 ; a1+1 ; bnez a2 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) 4) as [END|MORE].
      + (* all four taken: j + 0x90 ; addi sp,16 ; ret *)
        br_f K1. clear K1.
        zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (FRx : rw_cells psegs mx (sp + -16) [CB 12 j12; C1 b0; C1 b1; C1 b2; C1 b3])
            by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
          assert (STx : stk psegs mx lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
        zstep. release_frame FRx STx sp. zstep.
        apply evt_done. unfold POST, p32_post. do 9 eexists.
        split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact STx|].
        left. split; [lia|].
        replace (Z.to_nat (i + 1)) with 4%nat in * by lia.
        rewrite firstn_all2 in * by (rewrite LBZ; lia).
        replace (zlength acc + 4) with (c + 1 + i) by (subst c; lia). eassumption.
      + br_t K1. clear K1.
        replace (sp + -4 + i + 1) with (sp + -4 + (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        replace (4 - i + -1) with (4 - (i + 1)) by lia.
        eapply (IH (i + 1)); [lia| lia| lia| eassumption| eassumption| eassumption|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. eassumption.
  Qed.

  (** the loop entered with nothing taken (the registers as the entry leaves them) *)
  Lemma p32_loop0 : forall (x16 x17 : word),
    mem_inv psegs m ->
    rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 (zlength acc - 4194304))
               (Z_to_bv 64 4) (Z_to_bv 64 (sp + -4)) (Z_to_bv 64 (zlength acc + 1)) (Z_to_bv 64 1099511628211) x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_ser_u32 + 0x54))) fc None m (seg_rom psegs)).
  Proof using AP AB SPL LO0 SPH AW ACL FR0 ST0.
    intros x16 x17 MI SC.
    pose proof (p32_loop 4%nat 0 m x16 x17) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) _) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| apply munch_refl| apply wmono_refl| exact MI| exact SC].
  Qed.
End P32Loop.

(** dsl_ser_u32's post on the plain image (H_seru32.ser_u32_post's twin) *)
Definition pser_u32_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (v : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(sp - 16, sp); (A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ pscells m' A (s ++ DslState.ser_u32 v).

Lemma p_dsl_ser_u32_spec : forall (sp lo A v : Z) (s : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> stk psegs m lo sp -> lo + 16 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> (A + 20 <= lo \/ sp <= A) ->
  pscells m A s ->
  evt psegs (pser_u32_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s v m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 v) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_SER_U32) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI ST LO AL RA A8 A0 AB AP SC.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 16, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold pscells in SC. unfold P_DSL_SER_U32.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  (* addi sp,-16 *)
  zstep. carve_frame 16%nat ST.
  match goal with H : rw_cells psegs ?mx (sp + -16) [CB 16 ?jb] |- _ =>
    destruct (cb16_bytes4 mx (sp + -16) jb H) as (j12 & b12 & b13 & b14 & b15 & FRs); clear H end.
  (* srli 8 ; srli 16 ; srli 24 ; ld a7,8(a0) ; lui t0 ; li a2,4 ; addi a3,sp,12 ; sb x4 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. psb_fix. zstep. psb_fix. zstep. psb_fix. zstep. psb_fix.
  (* add t0 ; srli a1,a7,22 ; snez ; addi -1 ; and ; li a4,1 ; slli a5 ; addi a4 ; addi a5 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  first [rewrite (p32_counter0 (zlength acc) ACL)| rewrite (p32_counter (zlength acc) ACL)].
  match goal with H : rw_cells psegs ?mx (sp + -16) [CB 12 _; C1 _; C1 _; C1 _; C1 _] |- _ => rename H into FR1 end.
  match goal with H : stk psegs ?mx lo (sp + -16) |- _ => rename H into ST1 end.
  match goal with H : rw_cells psegs ?mx A [C8 _; C8 _; C4 _] |- _ => rename H into SC1 end.
  match goal with H : mem_inv psegs ?mx |- _ => rename H into MI1 end.
  eapply evt_mono.
  { eapply (p32_loop0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc sp lo A acc (if zlength s <=? 4194304 then 0 else 1)
              _ _ _ _ j12 _ ltac:(lia) ltac:(lia) ltac:(lia) LO0 ltac:(lia) AP ACL FR1 ST1); [exact MI1| exact SC1]. }
  intros ms' (y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & E & MU' & WM' & MI' & ST' & CASES).
  exists y5, x6, x7, y11, y12, y13, y14, y15, y16, y17, m'. split; [exact E|].
  split. { eapply munch_trans; [eassumption| eapply munch_weaken; [| exact MU']]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
  split; [eapply wmono_trans; [eassumption| exact WM']|]. split; [exact MI'|]. split; [exact ST'|].
  unfold pscells. rewrite <- H_seru32.ser_u32_bytes.
  rewrite EACC in CASES.
  eapply (p_cells_conv (Z.to_nat 4194304) m' A s _ 4); [rewrite Z2Nat.id by lia; reflexivity| reflexivity| lia| exact CASES].
Qed.

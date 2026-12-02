(*         (Part D,           ): the serializers of the VM's own byte objects on the PLAIN image, table form:
   ArmStmtP.ser_stmtP K_RAW / K_ZBUF ser_bytes_streamf.
                         (edition sr1): ported to the             plain image: the path moved by -0x18, the frame is
   48 bytes with 4 saves (ra s0 s1 s2); the exported p_ser_rawz_spec keeps its statement. On the plain image dsl_ser_bytes is inlined into dsl_serialize:
   for kind 1 / 2 the loop folds min(n, 4 MiB - count) bytes and raises the truncation flag at the cap (U_serraw's twin). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fold H_serbytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_SERIALIZE' : Z := AddrP.f_dsl_serialize.

(** the S cells for a stream on the plain image (H_serbytes.scells over DPImg.psegs; ArmStmtP.PS_cellsN at an address) *)
Definition pscells (m : word -> option byte) (A : Z) (s : list Z) : Prop :=
  rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)));
                      C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))].


(** H_serbytes.ser_cells_conv over the plain image's segments (the cap kept abstract) *)
Lemma p_cells_conv : forall (K : nat) (m' : word -> option byte) (A : Z) (s bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> 0 < n ->
  ((zlength (firstn K s) + n <= 4194304
    /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K s ++ bz))); C8 (Z_to_bv 64 (zlength (firstn K s) + n));
                            C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
   \/ (exists j, 0 <= j < n /\ zlength (firstn K s) + j = 4194304
       /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K s ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength (firstn K s) + j));
                               C4 (Z_to_bv 64 1)])) ->
  rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (firstn K (s ++ bz)))); C8 (Z_to_bv 64 (zlength (firstn K (s ++ bz))));
                       C4 (Z_to_bv 64 (if zlength (s ++ bz) <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A s bz n EK LEN N0 CASES.
  assert (LACC : zlength (firstn K s) = Z.min 4194304 (zlength s)) by (unfold zlength; rewrite length_firstn; lia).
  destruct CASES as [(ROOMn & SC)|(j & Hj & CAPj & SC)].
  - rewrite LACC in ROOMn.
    assert (SL : zlength s + n <= 4194304) by lia.
    rewrite (H_serbytes.acc_all K s bz) by (rewrite length_firstn; unfold zlength in SL; lia).
    replace (zlength s <=? 4194304) with true in SC by (symmetry; apply Z.leb_le; lia).
    replace (zlength (s ++ bz) <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ bz)) with (zlength (firstn K s) + n) by (unfold zlength; rewrite length_app; lia).
    exact SC.
  - rewrite LACC in CAPj.
    rewrite (H_serbytes.acc_cap K s bz (Z.to_nat j)) by (rewrite ?length_firstn; unfold zlength in *; lia).
    replace (zlength (s ++ bz) <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; rewrite length_app; lia).
    replace (zlength (firstn K s ++ firstn (Z.to_nat j) bz)) with (zlength (firstn K s) + j)
      by (unfold zlength; rewrite length_app, (length_firstn (Z.to_nat j)); lia).
    exact SC.
Qed.

(** what the kind-1/2 path leaves, over an ABSTRACT accepted prefix [acc] and flag [tr]: back at ra with a0 = 0, sp and the
    callee-saved registers restored, S folded *)
Definition p_loop_post (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo A : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ ((zlength acc + n <= 4194304
         /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + n)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
            /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

Section PLoop.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp lo A P n e : Z) (acc : list Z) (tr : Z) (bs : list byte) (j : list byte)
            (m : word -> option byte).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis PP : 0 < P.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis SPL : lo + 64 <= sp.
  Hypothesis LO0 : 0 <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis ASP : sp <= A.
  Hypothesis PLO : P + n <= lo.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.
  Hypothesis EH : (e = n /\ zlength acc + n <= 4194304) \/ (e = 4194304 - zlength acc + 1 /\ 4194304 - zlength acc < n).
  Hypothesis FR0 : rw_cells psegs m (sp + -48) [CB 16 j; C8 x18; C8 x9; C8 x8; C8 x1].
  Hypothesis ST0 : stk psegs m lo (sp + -48).

  Let POST := p_loop_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A acc tr
                (map bv_unsigned bs) n m.

  (** the inlined loop at +0xb4: i bytes taken (S = h_i, c + i, tr), s1 = p + i, a1 = c + 1 + i, a2 = c + i - 4 MiB,
      a3 = p + e (the end: min(n - 1, 4 MiB - c) + 1), a0 = the FNV prime *)
  Lemma p_loop : forall (k : nat) (i : Z) (mi : word -> option byte) (x14 x15 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 -> i < e ->
    munch [(A, A + 20)] m mi -> wmono psegs m mi -> mem_inv psegs mi -> bytes_at psegs mi P bs ->
    rw_cells psegs mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (P + i)) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1 + i)) (Z_to_bv 64 (zlength acc + i - 4194304)) (Z_to_bv 64 (P + e)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x9c))) fc None mi (seg_rom psegs)).
  Proof using AP AB PP LEN SPL LO0 SPH ASP PLO ACL EH FR0 ST0.
    induction k as [|k IH]; intros i mi x14 x15 Hk Hi Hc He MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    (* beqz a2 *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: a0 = 0 ; truncated := 1 ; the epilogue *)
      br_t K0. clear K0.
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (FRx : rw_cells psegs mx (sp + -48) [CB 16 j; C8 x18; C8 x9; C8 x8; C8 x1])
          by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
        assert (STx : stk psegs mx lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
      zstep. zstep. zstep. zstep. release_frame FRx STx sp. zstep. zstep.
      apply evt_done. unfold POST, p_loop_post. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|]. split; [exact STx|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - br_f K0. clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PBi NB ltac:(lia) eq_refl) as RD.
      (* lbu ; ld h ; s1+1 ; xor ; mul *)
      zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (H_fold.firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
            rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd h ; sd count ; a1+1 ; a2+1 ; bne s1,a3 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) e) as [END|MORE].
      + (* the end pointer: j +0x910 ; a0 = 0 ; the epilogue *)
        br_f K1. clear K1.
        assert (EN : e = n /\ c + n <= 4194304) by (clear - EH END ROOM Hc; subst c; lia).
        zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (FRx : rw_cells psegs mx (sp + -48) [CB 16 j; C8 x18; C8 x9; C8 x8; C8 x1])
            by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
          assert (STx : stk psegs mx lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
        zstep. zstep. zstep. zstep. release_frame FRx STx sp. zstep. zstep.
        apply evt_done. unfold POST, p_loop_post. do 11 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|]. split; [exact STx|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t K1. clear K1.
        replace (P + i + 1) with (P + (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| lia| exact MU| exact WM| exact MIi| exact PBi|].
        replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

  (** the loop entered with nothing taken (the registers as the entry leaves them) *)
  Lemma p_loop0 : forall (x14 x15 : word),
    0 < n -> mem_inv psegs m -> bytes_at psegs m P bs ->
    rw_cells psegs m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegs POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 P) (Z_to_bv 64 1099511628211)
               (Z_to_bv 64 (zlength acc + 1)) (Z_to_bv 64 (zlength acc - 4194304)) (Z_to_bv 64 (P + e)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrP.f_dsl_serialize + 0x9c))) fc None m (seg_rom psegs)).
  Proof using AP AB PP LEN SPL LO0 SPH ASP PLO ACL EH FR0 ST0.
    intros x14 x15 N0 MI PB SC.
    pose proof (p_loop (Z.to_nat n) 0 m x14 x15) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| clear - EH N0 ACL; lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PLoop.

(** dsl_serialize for kind 1 / 2 on the plain image: the frame, the inlined dsl_ser_bytes, a0 = 0 *)
Definition p_ser_rawz_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (bs : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(sp - 64, sp); (A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ pscells m' A (s ++ map bv_unsigned bs).

(** the loop's post over the stream's accepted prefix is the function's post *)
Lemma p_ser_conv : forall (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32)
    (sp lo A : Z) (s : list Z) (bs : list byte) (n : Z) (m m0 : word -> option byte) (ms' : machine_state),
  munch [(sp - 64, sp); (A, A + 20)] m m0 -> wmono psegs m m0 -> Z.of_nat (length bs) = n -> 0 < n ->
  p_loop_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A (firstn (Z.to_nat 4194304) s)
    (if zlength s <=? 4194304 then 0 else 1) (map bv_unsigned bs) n m0 ms' ->
  p_ser_rawz_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s bs m ms'.
Proof.
  intros until ms'. intros MU WM LEN N0 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & E & MU' & WM' & MI' & ST' & CASES).
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, m'. split; [exact E|].
  split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
  split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|].
  unfold pscells. exact (p_cells_conv (Z.to_nat 4194304) m' A s (map bv_unsigned bs) n ltac:(lia) ltac:(rewrite length_map; exact LEN) N0 CASES).
Qed.

Lemma p_ser_rawz_spec : forall (sp lo kind A P n : Z) (s : list Z) (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> stk psegs m lo sp -> lo + 64 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  kind = 1 \/ kind = 2 -> A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
  bytes_at psegs m P bs -> 0 < P -> Z.of_nat (length bs) = n -> P + n <= lo -> pscells m A s ->
  evt psegs (p_ser_rawz_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s bs m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kind) (Z_to_bv 64 P) (Z_to_bv 64 n) (Z_to_bv 64 A)
             x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_SERIALIZE') fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI ST LO AL RA KR A8 A0 AB ASP PB P0 LEN PLO SC.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. unfold pscells in SC.
  pose proof (munch_refl [(sp - 64, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  unfold P_DSL_SERIALIZE'.
  (* addi sp,-64 ; sd ra s0 s1 s2 s3 s4 s5 *)
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0,a3 ; a3 = kind-1 ; li a4,2 ; mv s1,a1 ; bltu a3,a4 *)
  zstep. zstep. zstep. zstep. zstep. br_t Br. try clear Br.
  (* beqz n *)
  zstep.
  destruct (Z.eq_dec n 0) as [N0|NP].
  - br_t K0. try clear K0.
    (* +0x910: a0 = 0 ; ld ra s0 .. s5 ; addi sp,64 ; ret *)
    zstep.
    match goal with H : rw_cells psegs ?mx (sp + -48) (CB 16 _ :: _) |- _ => rename H into FRe end.
    zstep. zstep. zstep. zstep. release_frame FRe ST sp. zstep. zstep.
    apply evt_done. unfold p_ser_rawz_post. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
    destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r. rewrite EACC in SC. exact SC.
  - br_f K0. try clear K0.
    (* ld c ; lui a4,4M ; li a0,1 ; mv a3,c ; bltu c,4M *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z_lt_dec (zlength acc) 4194304) as [CL|CE].
    + br_t K1. try clear K1.
      (* sll ; a5 = n-1 ; a4 = 4M - c ; lui a2 ; bltu a5,a4 *)
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z_lt_dec (n - 1) (4194304 - zlength acc)) as [NL|NG].
      * br_t K2. try clear K2.
        zstep. zstep. zstep. zstep. zstep.
        replace (n + -1 + P + 1) with (P + n) by lia.
        match goal with H : rw_cells psegs ?mx (sp + -48) (CB 16 _ :: _) |- _ => rename H into FRe end.
        eapply evt_mono.
        { eapply p_loop0 with (e := n) (lo := lo) (sp := sp) (A := A) (P := P) (n := n) (bs := bs) (acc := acc) (tr := if zlength s <=? 4194304 then 0 else 1);
            first [ exact FRe| exact ST| exact MI| exact PB| exact SC| exact LEN| exact ACL| lia ]. }
        intros ms' PO. rewrite EACC in PO. eapply p_ser_conv; [exact MU| exact WM| exact LEN| lia| exact PO].
      * br_f K2. try clear K2.
        zstep. zstep. zstep. zstep. zstep. zstep.
        replace (4194304 - zlength acc + P + 1) with (P + (4194304 - zlength acc + 1)) by lia.
        match goal with H : rw_cells psegs ?mx (sp + -48) (CB 16 _ :: _) |- _ => rename H into FRe end.
        eapply evt_mono.
        { eapply p_loop0 with (e := 4194304 - zlength acc + 1) (lo := lo) (sp := sp) (A := A) (P := P) (n := n) (bs := bs) (acc := acc)
                              (tr := if zlength s <=? 4194304 then 0 else 1);
            first [ exact FRe| exact ST| exact MI| exact PB| exact SC| exact LEN| exact ACL| lia ]. }
        intros ms' PO. rewrite EACC in PO. eapply p_ser_conv; [exact MU| exact WM| exact LEN| lia| exact PO].
    + br_f K1. try clear K1.
      zstep. zstep. zstep. zstep. zstep. zstep.
      br_f K2. try clear K2.
      zstep. zstep. zstep. zstep. zstep. zstep.
      assert (CEQ : zlength acc = 4194304) by lia.
      replace (0 + P + 1) with (P + (4194304 - zlength acc + 1)) by lia.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (zlength acc - 4194304)) by (f_equal; lia).
      match goal with H : rw_cells psegs ?mx (sp + -48) (CB 16 _ :: _) |- _ => rename H into FRe end.
      eapply evt_mono.
      { eapply p_loop0 with (e := 4194304 - zlength acc + 1) (lo := lo) (sp := sp) (A := A) (P := P) (n := n) (bs := bs) (acc := acc)
                            (tr := if zlength s <=? 4194304 then 0 else 1);
          first [ exact FRe| exact ST| exact MI| exact PB| exact SC| exact LEN| exact ACL| lia ]. }
      intros ms' PO. rewrite EACC in PO. eapply p_ser_conv; [exact MU| exact WM| exact LEN| lia| exact PO].
Qed.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_strlen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_seru32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_DSL_SER_STR : Z := AddrPS.f_dsl_ser_str.



Local Lemma fnv_fold_app1L : forall h l b, fnv_fold h (l ++ [b]) = fnv_step (fnv_fold h l) b.
Proof. intros h l b. unfold fnv_fold. rewrite fold_left_app. reflexivity. Qed.
Local Lemma fnv_step_rangeL : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Local Lemma fnv_fold_rangeL : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [exact Hh|]. cbn [fnv_fold fold_left]. apply IH. apply fnv_step_rangeL. Qed.
Local Lemma firstn_S_snocL : forall {A} (l : list A) n x, nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|y l IH]; intros [|n] x H; cbn in H; try discriminate.
  - inversion H. reflexivity.
  - cbn [firstn]. rewrite (IH n x H). reflexivity.
Qed.
Local Lemma fnv64_snocL : forall l b, fnv64 (l ++ [b]) = fnv_step (fnv64 l) b.
Proof. intros l b. unfold fnv64. apply fnv_fold_app1L. Qed.
Local Lemma fnv64_rangeL : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_rangeL. unfold fnv_basis. lia. Qed.
Local Lemma byte_mod32L : forall a j, 0 <= j -> j + 8 <= 32 -> (a / 2^j) mod 2^8 = ((a mod 2^32) / 2^j) mod 2^8.
Proof.
  intros a j Hj Hj8. apply Z.bits_inj'. intros n Hn. destruct (Z_lt_dec n 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Local Lemma ser_u32_modL : forall a b, a mod 2^32 = b mod 2^32 -> DslState.ser_u32 a = DslState.ser_u32 b.
Proof.
  intros a b H. unfold DslState.ser_u32. cbn [le_bytes]. rewrite !Z.div_div by lia.
  f_equal; [| f_equal; [| f_equal; [| f_equal]]].
  - rewrite (Znumtheory.Zmod_div_mod 256 (2^32) a), (Znumtheory.Zmod_div_mod 256 (2^32) b), H by (try lia; exists 16777216; reflexivity).
    reflexivity.
  - change (a / 256 mod 256) with (a / 2^8 mod 2^8). change (b / 256 mod 256) with (b / 2^8 mod 2^8).
    rewrite (byte_mod32L a 8), (byte_mod32L b 8), H by lia. reflexivity.
  - change (a / (256 * 256) mod 256) with (a / 2^16 mod 2^8). change (b / (256 * 256) mod 256) with (b / 2^16 mod 2^8).
    rewrite (byte_mod32L a 16), (byte_mod32L b 16), H by lia. reflexivity.
  - change (a / (256 * 256 * 256) mod 256) with (a / 2^24 mod 2^8). change (b / (256 * 256 * 256) mod 256) with (b / 2^24 mod 2^8).
    rewrite (byte_mod32L a 24), (byte_mod32L b 24), H by lia. reflexivity.
Qed.
Local Lemma ser_u32_swrapL : forall x, DslState.ser_u32 (bv_swrap 32 x) = DslState.ser_u32 x.
Proof.
  intros x. apply ser_u32_modL. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 `div` 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Local Lemma ser_str_someL : forall p (str : list byte) (sv : option (list Z)), sv = (if p =? 0 then None else Some (map bv_unsigned str)) -> p <> 0 ->
  DslState.ser_str sv
  = DslState.ser_u32 (bv_swrap 32 (if 4294967294 <? Z.of_nat (length str) then 4294967294 else Z.of_nat (length str))) ++ map bv_unsigned str.
Proof.
  intros p str sv -> PN. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN).
  unfold DslState.ser_str. rewrite DslLemmas.lengthN_length, length_map, nat_N_Z. rewrite ser_u32_swrapL. reflexivity.
Qed.

 
Definition ps_loop_post (r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo A : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR r1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc r1) fc None m' (seg_rom psegsS)
    /\ munch [(A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo sp
    /\ ((zlength acc + n <= 4194304
         /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ bz))); C8 (Z_to_bv 64 (zlength acc + n)); C4 (Z_to_bv 64 tr)])
        \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
            /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (Z_to_bv 64 (zlength acc + j));
                                    C4 (Z_to_bv 64 1)])).

Section PSLoop.
  Variables (r1 r8 r9 r18 x1 x3 x4 x5 x6 x7 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp lo A P n e : Z) (acc : list Z) (tr : Z) (bs : list byte) (m : word -> option byte).
  Hypothesis AP : 0 < A.
  Hypothesis AB : A + 24 <= 2^64.
  Hypothesis PP : 0 < P.
  Hypothesis LEN : Z.of_nat (length bs) = n.
  Hypothesis SPL : lo + 32 <= sp.
  Hypothesis LO0 : 0 <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis AW : A + 20 <= lo \/ sp <= A.
  Hypothesis PLO : P + n <= lo.
  Hypothesis PA : P + n <= A \/ A + 20 <= P.
  Hypothesis ACL : 0 <= zlength acc <= 4194304.
  Hypothesis EH : (e = n /\ zlength acc + n <= 4194304) \/ (e = 4194304 - zlength acc + 1 /\ 4194304 - zlength acc < n).
  Hypothesis FR0 : rw_cells psegsS m (sp + -32) [C8 r18; C8 r9; C8 r8; C8 r1].
  Hypothesis ST0 : stk psegsS m lo (sp + -32).

  Let POST := ps_loop_post r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A acc tr
                (map bv_unsigned bs) n m.

  

  Lemma ps_loop : forall (k : nat) (i : Z) (mi : word -> option byte) (x14 x15 : word),
    Z.to_nat (n - i) = k -> 0 <= i < n -> zlength acc + i <= 4194304 -> i < e ->
    munch [(A, A + 20)] m mi -> wmono psegsS m mi -> mem_inv psegsS mi -> bytes_at psegsS mi P bs ->
    rw_cells psegsS mi A [C8 (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                         C8 (Z_to_bv 64 (zlength acc + i)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (P + i)) (Z_to_bv 64 (zlength acc + 1 + i))
               (Z_to_bv 64 (zlength acc + i - 4194304)) (Z_to_bv 64 (P + e)) (Z_to_bv 64 1099511628211) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_ser_str + 0x94))) fc None mi (seg_rom psegsS)).
  Proof using AP AB PP LEN SPL LO0 SPH AW PLO PA ACL EH FR0 ST0.
    induction k as [|k IH]; intros i mi x14 x15 Hk Hi Hc He MU WM MIi PBi SC; [lia|].
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PBi) as PBB.
    pose proof (fnv64_rangeL (acc ++ firstn (Z.to_nat i) bz)) as Rh.
     
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    -  
      br_t K0. clear K0.
      zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (FRx : rw_cells psegsS mx (sp + -32) [C8 r18; C8 r9; C8 r8; C8 r1])
          by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
        assert (STx : stk psegsS mx lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
      zstep. zstep. zstep. zstep. zstep. release_frame FRx STx sp. zstep.
      apply evt_done. unfold POST, ps_loop_post. do 12 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|]. split; [exact STx|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - br_f K0. clear K0.
      destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegsS _ P bs i b (wa (P + i)) PBi NB ltac:(lia) eq_refl) as RD.
       
      zstep. zstep. zstep. zstep. zstep.
      fold (acc ++ firstn (Z.to_nat i) bz).
      replace (Z_to_bv 64 (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
        with (Z_to_bv 64 (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
        by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
            rewrite (firstn_S_snocL _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
            rewrite app_assoc, fnv64_snocL; unfold fnv_step, m64, ones64, fnv_prime; change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
       
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec (i + 1) e) as [END|MORE].
      +  
        br_f K1. clear K1.
        assert (EN : e = n /\ c + n <= 4194304) by (clear - EH END ROOM Hc; subst c; lia).
        zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (FRx : rw_cells psegsS mx (sp + -32) [C8 r18; C8 r9; C8 r8; C8 r1])
            by (eapply rw_cells_transport; [exact FR0| exact MU| exact WM| cbn; lia]);
          assert (STx : stk psegsS mx lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM| cbn; lia]) end.
        zstep. zstep. zstep. zstep. zstep. release_frame FRx STx sp. zstep.
        apply evt_done. unfold POST, ps_loop_post. do 12 eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIi|]. split; [exact STx|].
        left. split; [lia|].
        rewrite firstn_all2 in SC by (rewrite LBZ; lia).
        replace (zlength acc + n) with (c + 1 + i) by (subst c; lia). exact SC.
      + br_t K1. clear K1.
        replace (P + i + 1) with (P + (i + 1)) by lia.
        replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia. replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
        apply (IH (i + 1)); [lia| lia| lia| lia| exact MU| exact WM| exact MIi| |].
        * exact PBi.
        * replace (c + (i + 1)) with (c + 1 + i) by lia. exact SC.
  Qed.

   
  Lemma ps_loop0 : forall (x14 x15 : word),
    0 < n -> mem_inv psegsS m -> bytes_at psegsS m P bs ->
    rw_cells psegsS m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 tr)] ->
    evt psegsS POST
      (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 P) (Z_to_bv 64 (zlength acc + 1))
               (Z_to_bv 64 (zlength acc - 4194304)) (Z_to_bv 64 (P + e)) (Z_to_bv 64 1099511628211) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_ser_str + 0x94))) fc None m (seg_rom psegsS)).
  Proof using AP AB PP LEN SPL LO0 SPH AW PLO PA ACL EH FR0 ST0.
    intros x14 x15 N0 MI PB SC.
    pose proof (ps_loop (Z.to_nat n) 0 m x14 x15) as L.
    rewrite !Z.add_0_r, Z.sub_0_r in L. change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L. rewrite app_nil_r in L.
    apply L; [reflexivity| lia| lia| clear - EH N0 ACL; lia| apply munch_refl| apply wmono_refl| exact MI| exact PB| exact SC].
  Qed.
End PSLoop.

 
Definition ps_tail_post (r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp lo A : Z) (s bz : list Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR r1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc r1) fc None m' (seg_rom psegsS)
    /\ munch [(A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo sp /\ pscellsS m' A (s ++ bz).

 
Lemma ps_conv : forall (r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32)
    (sp lo A : Z) (s : list Z) (str : list byte) (m : word -> option byte) (ms' : machine_state),
  0 < Z.of_nat (length str) ->
  ps_loop_post r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A (firstn (Z.to_nat 4194304) s)
    (if zlength s <=? 4194304 then 0 else 1) (map bv_unsigned str) (Z.of_nat (length str)) m ms' ->
  ps_tail_post r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A s (map bv_unsigned str) m ms'.
Proof.
  intros until ms'. intros N0 (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & E & MU' & WM' & MI' & ST' & CASES).
  exists y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, m'. split; [exact E|].
  split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|].
  unfold pscellsS. eapply (p_cells_convS (Z.to_nat 4194304) m' A s _ (Z.of_nat (length str)));
    [rewrite Z2Nat.id by lia; reflexivity| rewrite length_map; reflexivity| exact N0| exact CASES].
Qed.

Lemma ps_tail : forall (sp lo A p : Z) (s : list Z) (str : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (r1 r8 r9 r18 x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> stk psegsS m lo (sp + -32) -> lo + 32 <= sp -> sp <= 2^64 -> 0 <= lo ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> (A + 20 <= lo \/ sp <= A) ->
  rw_cells psegsS m (sp + -32) [C8 r18; C8 r9; C8 r8; C8 r1] -> pscellsS m A s ->
  0 < p -> bytes_at psegsS m p str -> p + Z.of_nat (length str) <= lo -> (p + Z.of_nat (length str) <= A \/ A + 20 <= p) ->
  evt psegsS (ps_tail_post r1 r8 r9 r18 x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp lo A s (map bv_unsigned str) m)
    (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 (Z.of_nat (length str))) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrPS.f_dsl_ser_str + 0x4c))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI ST LO SPH LO0 A8 A0 AB AW FR SC P0 BY PLO PA.
  pose proof (bytes_at_bound _ _ _ _ BY) as PBB.
  unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
  set (L := Z.of_nat (length str)) in *.
  set (tr := if zlength s <=? 4194304 then 0 else 1) in *.
   
  zstep.
  destruct (Z.eq_dec L 0) as [L0|LN].
  - br_t B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold ps_tail_post. do 12 eexists.
    split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI|]. split; [exact ST|].
    destruct str as [|b0 str']; [| exfalso; unfold L in L0; cbn [length] in L0; lia]. cbn [map]. rewrite app_nil_r. unfold pscellsS. rewrite EACC in SC. exact SC.
  - br_f B0. clear B0.
     
    zstep. zstep. zstep. zstep.
    destruct (Z_lt_dec (zlength acc) 4194304) as [CL|CE].
    + br_t B1. clear B1.
       
      zstep. zstep. zstep. zstep.
      destruct (Z_lt_dec (L - 1) (4194304 - zlength acc)) as [NL|NG].
      * br_t B2. clear B2.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        replace (zlength acc + -4194304) with (zlength acc - 4194304) by lia.
        replace (L + -1 + p + 1) with (p + L) by lia.
        eapply evt_mono.
        { eapply ps_loop0 with (e := L) (lo := lo) (sp := sp) (A := A) (P := p) (n := L) (bs := str) (acc := acc) (tr := tr);
            first [ exact FR| exact ST| exact MI| exact BY| exact SC| reflexivity| exact ACL| lia ]. }
        intros ms' PO. subst tr. rewrite EACC in PO. eapply ps_conv; [lia| exact PO].
      * br_f B2. clear B2.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        replace (zlength acc + -4194304) with (zlength acc - 4194304) by lia.
        replace (4194304 - zlength acc + p + 1) with (p + (4194304 - zlength acc + 1)) by lia.
        eapply evt_mono.
        { eapply ps_loop0 with (e := 4194304 - zlength acc + 1) (lo := lo) (sp := sp) (A := A) (P := p) (n := L) (bs := str) (acc := acc) (tr := tr);
            first [ exact FR| exact ST| exact MI| exact BY| exact SC| reflexivity| exact ACL| lia ]. }
        intros ms' PO. subst tr. rewrite EACC in PO. eapply ps_conv; [lia| exact PO].
    + br_f B1. clear B1.
      assert (CE4 : zlength acc = 4194304) by lia.
       
      zstep. zstep. zstep. zstep. zstep. br_f B2. clear B2. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      replace (0 + p + 1) with (p + 1) by lia.
      replace (Z_to_bv 64 0) with (Z_to_bv 64 (zlength acc - 4194304)) by (rewrite CE4; reflexivity).
      eapply evt_mono.
      { eapply ps_loop0 with (e := 1) (lo := lo) (sp := sp) (A := A) (P := p) (n := L) (bs := str) (acc := acc) (tr := tr);
          first [ exact FR| exact ST| exact MI| exact BY| exact SC| reflexivity| exact ACL| lia ]. }
      intros ms' PO. subst tr. rewrite EACC in PO. eapply ps_conv; [lia| exact PO].
Qed.

 
Definition pstr_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (sv : option (list Z)) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(sp - 48, sp); (A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo sp
    /\ pscellsS m' A (s ++ DslState.ser_str sv).

Lemma p_dsl_ser_str_spec : forall (sp lo A p : Z) (s : list Z) (str slack : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> stk psegsS m lo sp -> lo + 48 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> (A + 20 <= lo \/ sp <= A) -> pscellsS m A s -> 0 <= p < 2^64 ->
  (p <> 0 -> bytes_at psegsS m p (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (p + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
             /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= A \/ A + 20 <= p)) ->
  evt psegsS (pstr_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s
               (if p =? 0 then None else Some (map bv_unsigned str)) m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 p) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_SER_STR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI ST LO AL RA A8 A0 AB AP SC PR STRP.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 48, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold pscellsS in SC. unfold P_DSL_SER_STR.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec p 0) as [P0|PN].
  -  
    subst p. br_t Br. try clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    eapply evt_mono; [eapply (p_dsl_ser_u32_spec sp lo A _ s _ F fc); [exact MI| exact ST| lia| exact AL| exact RA| exact A8| exact A0| exact AB| exact AP| exact SC]|].
    intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & E & MU' & WM' & MI' & ST' & SC').
    exists y5, y6, y7, (Z_to_bv 64 A), y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, m'. split; [exact E|].
    split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']]. unfold sub_fp. cbn [outside]. intros x (H1 & H2 & _).
             refine (conj _ (conj H2 I)). lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|].
    match type of SC' with pscellsS _ _ (_ ++ DslState.ser_u32 ?V) =>
      replace (DslState.ser_u32 V) with (DslState.ser_str (if 0 =? 0 then None else Some (map bv_unsigned str))) in SC' by reflexivity end.
    exact SC'.
  - br_f Br. try clear Br.
    destruct (STRP PN) as (BY & NZ & PAD & PLO & PAPT).
     
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (BY1 : bytes_at psegsS mx p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY| exact MU|]; rewrite length_app; cbn [length]; cbn; lia) end.
    eapply evt_cut.
    { eapply strlen_spec with (a0 := Z_to_bv 64 p) (str := str) (slack := slack);
        [rewrite unsigned_lit by lia; exact BY1| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI]. }
    cbv beta. intros ms' PO. unfold strlen_post in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
    rewrite unsigned_lit in BY2 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_ser_str + 0x28))) by (cbn; lia).
    match goal with H : rw_cells psegsS ?m1 (sp + -32) _ |- _ => rename H into FR1 end.
    match goal with H : stk psegsS ?m1 lo (sp + -32) |- _ => rename H into ST1 end.
    assert (FR2 : rw_cells psegsS m2 (sp + -32) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; trivial]).
    assert (ST2 : stk psegsS m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; trivial]).
    assert (SC2 : rw_cells psegsS m2 A _) by (eapply rw_cells_transport; [exact SC| exact MU2| exact WM2| cbn; trivial]).
    clear FR1 ST1 SC.
     
    zstep. zstep. zstep. zstep. zstep.
    set (L := Z.of_nat (length str)) in *.
    destruct (Z_lt_dec L 4294967294) as [LT|GE].
    + br_t Br. try clear Br. zstep. zstep. zstep.
      replace (L + 0) with (if 4294967294 <? L then 4294967294 else L) by (replace (4294967294 <? L) with false by (symmetry; apply Z.ltb_ge; lia); lia).
      set (C := if 4294967294 <? L then 4294967294 else L) in *.
      eapply evt_cut.
      { eapply (p_dsl_ser_u32_spec (sp + -32) lo A _ s _ F fc);
          [ exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| reflexivity| exact A8| exact A0| exact AB| lia| exact SC2]. }
      intros ms3 PO3. destruct PO3 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_ser_str + 0x4c))) by (cbn; lia).
      assert (FR3 : rw_cells psegsS m3 (sp + -32) _) by (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3| cbn; lia]).
      assert (BY3 : bytes_at psegsS m3 p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY2| exact MU3|]; rewrite length_app; cbn [length]; cbn; lia).
      clear FR2.
      pose proof (proj1 (bytes_at_app psegsS m3 p str _) BY3) as [BYs _].
      eapply evt_mono.
      { eapply (ps_tail sp lo A p _ str m3 F fc); [exact MI3| exact ST3| lia| lia| exact LO0| exact A8| exact A0| exact AB| exact AP
                                                 | exact FR3| exact SC3| lia| exact BYs| lia| lia]. }
      intros ms4 (w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m4 & E4 & MU4 & WM4 & MI4 & ST4 & SC4).
      exists w5, w6, w7, w10, w11, w12, w13, w14, w15, w16, w17, t3, t4, t5, t6, m4. split; [exact E4|].
      split.
      { eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]| eapply munch_weaken; [| exact MU3]]
                            | eapply munch_weaken; [| exact MU4]];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia. }
      split; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WM2]| exact WM3]| exact WM4]|].
      split; [exact MI4|]. split; [exact ST4|].
      unfold pscellsS in SC4 |- *. rewrite <- app_assoc in SC4. rewrite (ser_str_someL p str _ eq_refl PN). subst C. subst L. exact SC4.
    + br_f Br. try clear Br. zstep. zstep. zstep. zstep.
      replace (Z_to_bv 64 (-2)) with (Z_to_bv 64 (bv_swrap 32 (if 4294967294 <? L then 4294967294 else L)))
        by (f_equal; destruct (Z.ltb_spec 4294967294 L); [reflexivity| replace L with 4294967294 by lia; reflexivity]).
      set (C := if 4294967294 <? L then 4294967294 else L) in *.
      eapply evt_cut.
      { eapply (p_dsl_ser_u32_spec (sp + -32) lo A _ s _ F fc);
          [ exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| reflexivity| exact A8| exact A0| exact AB| lia| exact SC2]. }
      intros ms3 PO3. destruct PO3 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_ser_str + 0x4c))) by (cbn; lia).
      assert (FR3 : rw_cells psegsS m3 (sp + -32) _) by (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3| cbn; lia]).
      assert (BY3 : bytes_at psegsS m3 p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY2| exact MU3|]; rewrite length_app; cbn [length]; cbn; lia).
      clear FR2.
      pose proof (proj1 (bytes_at_app psegsS m3 p str _) BY3) as [BYs _].
      eapply evt_mono.
      { eapply (ps_tail sp lo A p _ str m3 F fc); [exact MI3| exact ST3| lia| lia| exact LO0| exact A8| exact A0| exact AB| exact AP
                                                 | exact FR3| exact SC3| lia| exact BYs| lia| lia]. }
      intros ms4 (w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m4 & E4 & MU4 & WM4 & MI4 & ST4 & SC4).
      exists w5, w6, w7, w10, w11, w12, w13, w14, w15, w16, w17, t3, t4, t5, t6, m4. split; [exact E4|].
      split.
      { eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]| eapply munch_weaken; [| exact MU3]]
                            | eapply munch_weaken; [| exact MU4]];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia. }
      split; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WM2]| exact WM3]| exact WM4]|].
      split; [exact MI4|]. split; [exact ST4|].
      unfold pscellsS in SC4 |- *. rewrite <- app_assoc in SC4. rewrite (ser_str_someL p str _ eq_refl PN). subst C. subst L. exact SC4.
Qed.

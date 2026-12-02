(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_slot_forget_SU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section SlotForget.
  Variables (Q : machine_state -> Prop) (vA kind p : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
  Hypothesis V : VAT psegsUS m vA v.
  Hypothesis WF : vmc_wf v.
  Hypothesis AL : vA mod 8 = 0.
  Hypothesis VP : 0 < vA.
  Hypothesis VB : vA + VSIZE <= 2^64.
  Hypothesis MI : mem_inv psegsUS m.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis HP : 0 <= p < 2^64.
  Hypothesis KN : (forall i, 0 <= i < 16 -> ~ slot_is (mv_h v) i kind p) ->
   forall (y10 y13 y14 y15 y16 y17 y5 y6 : word),
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 y10 (Z_to_bv 64 kind) (Z_to_bv 64 p) y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsUS)).
  Hypothesis KF : forall i, 0 <= i < 16 -> slot_is (mv_h v) i kind p -> (forall j, 0 <= j < i -> ~ slot_is (mv_h v) j kind p) ->
   forall (m' : word -> option byte) (y10 y13 y14 y15 y16 y17 y5 y6 : word),
     VAT psegsUS m' vA (set_h v (firstn (Z.to_nat i) (mv_h v) ++ hzero :: skipn (S (Z.to_nat i)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * i, vA + VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 y10 (Z_to_bv 64 kind) (Z_to_bv 64 p) y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS)).

   
  Lemma sf_loop : forall (c : nat) (i : Z) (y5 y6 : word),
    (c + Z.to_nat i = 16)%nat -> (0 < c)%nat -> 0 <= i ->
    (forall j, 0 <= j < i -> ~ slot_is (mv_h v) j kind p) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 (24 * i))
                       (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (vA + 200)) (Z_to_bv 64 (18446744073709551615 - (vA + 192)))
                       (Z_to_bv 64 384) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_slot_forget + 0x18))) fc None m (seg_rom psegsUS)).
  Proof.
    induction c as [|c IH]; intros i y5 y6 Hc Hc0 Hi NO; [lia|].
    unfold VSIZE, VH_OFF in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    assert (Hi16 : i < 16) by lia.
     
    destruct (nth_error (mv_h v) (Z.to_nat i)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat i) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof (proj1 (VAT_hsplit psegsUS m vA v ltac:(unfold NHANDLES; exact HL)) V) as (VLO & VH & VHI).
    rewrite SPLIT in VH. apply (proj1 (hcells_split3 psegsUS m (vA + 192) pre (kj, pj, nj) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE, VH2 by lia. unfold hcell in VE.
    

    replace (vA + 192 + 24 * i) with (vA + 24 * i + 192) in VE by lia.
     
    zstep. br_f G0. clear G0.
    zstep. replace (vA + 192 + 24 * i) with (vA + 24 * i + 192) by lia.
    zstep. rewrite (sx32_small kj) by lia.
     
    assert (STEP : forall (z5 z6 : word), ~ slot_is (mv_h v) i kind p ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 z5 z6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 (24 * i))
                         (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 (vA + 200)) (Z_to_bv 64 (18446744073709551615 - (vA + 192)))
                         (Z_to_bv 64 384) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_slot_forget + 0x34))) fc None m (seg_rom psegsUS))).
    { intros z5 z6 NI. zstep. replace (24 * i + 24) with (24 * (i + 1)) by lia. zstep.
      destruct (Z.eq_dec (i + 1) 16) as [LAST|MORE].
      - br_f G4. clear G4. zstep.
        apply KN. intros j Hj. destruct (Z.eq_dec j i) as [->|NJ]; [exact NI|]. apply NO. lia.
      - br_t G4. clear G4.
        apply (IH (i + 1)); try lia.
        intros j Hj. destruct (Z.eq_dec j i) as [->|NJ]; [exact NI|]. apply NO. lia. }
     
    zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    2: { br_t G1. clear G1. apply STEP. intros (nn & Hn). rewrite NE in Hn. inversion Hn. lia. }
    br_f G1. clear G1. subst kj.
     
    zstep. replace (vA + 200 + 24 * i) with (vA + 24 * i + 200) by lia.
    zstep. zstep.
    destruct (Z.eq_dec pj p) as [EP|NP].
    2: { br_f G2. clear G2. apply STEP. intros (nn & Hn). rewrite NE in Hn. inversion Hn. lia. }
    br_t G2. clear G2. subst pj.
     
    pose proof (munch_refl [(vA + 192 + 24 * i, vA + 192 + 24 * i + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    pose proof (conj VLO (conj VH1 (conj VH2 VHI))) as KEEP. clear VLO VH1 VH2 VHI.
    zstep. zstep. zstep. zstep.
    destruct KEEP as (VLO & VH1 & VH2 & VHI).
    replace (vA + 24 * i + 192) with (vA + 192 + 24 * i) in VE by lia.
    assert (HC : hclear_list (mv_h v) (Z.to_nat i) = pre ++ hzero :: post).
    { unfold hclear_list. rewrite SPLIT. rewrite firstn_app, LPRE, firstn_all2, Nat.sub_diag by lia. cbn [firstn]. rewrite app_nil_r.
      rewrite skipn_app, LPRE. replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      rewrite (skipn_all2 pre) by lia. reflexivity. }
    assert (HCL : length (hclear_list (mv_h v) (Z.to_nat i)) = NHANDLES).
    { rewrite hclear_list_length; [unfold NHANDLES; exact HL|]. rewrite HL. lia. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V' : VAT psegsUS mx vA (set_h v (hclear_list (mv_h v) (Z.to_nat i)))) end.
    { apply (proj2 (VAT_hsplit psegsUS _ vA (set_h v (hclear_list (mv_h v) (Z.to_nat i))) HCL)).
      cbn [mv_h set_h]. rewrite HC.
      split; [| split].
      - eapply rw_cells_transport; [exact VLO| exact MU| exact WM| cbn; lia].
      - apply (proj2 (hcells_split3 psegsUS _ (vA + 192) pre hzero post)). rewrite LPRE, Z2Nat.id by lia.
        split; [| split].
        + eapply rw_cells_transport; [exact VH1| exact MU| exact WM| cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia].
        + unfold hcell, hzero. exact VE.
        + eapply rw_cells_transport; [exact VH2| exact MU| exact WM| cbn; lia].
      - eapply rw_cells_transport; [exact VHI| exact MU| exact WM| cbn; lia]. }
    clear VLO VH1 VE VH2 VHI.
    zstep.
    eapply (KF i); [lia | exists nj; exact NE | exact NO | exact V' | exact MU | exact WM | assumption].
  Qed.
End SlotForget.

Lemma U_slot_forget_SU_proof : U_slot_forget_SU_stmt.
Proof.
  unfold U_slot_forget_SU_stmt.
  intros until x31. intros V WF AL VP VB MI HK HP KN KF. unfold VSIZE in *.
  unfold SU_SLOT_FORGET.
   
  zstep. rewrite (land7_mod8 vA) by lia. zstep. br_f G0. clear G0.
  zstep. zstep. zstep. rewrite (lxor_ones64 (vA + 192)) by lia. zstep.
  change (Z_to_bv 64 0) with (Z_to_bv 64 (24 * 0)).
  eapply sf_loop with (c := 16%nat) (i := 0); try eassumption; try lia.
  all: try (intros j Hj; lia).
Qed.

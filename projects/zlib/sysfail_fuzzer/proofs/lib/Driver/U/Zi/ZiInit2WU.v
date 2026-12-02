(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiCopyWalkULem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInitU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brv :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?t else ?e) ?fc ?rv ?m ?ro) =>
      let v := eval vm_compute in c in
      lazymatch v with
      | true => change (evt segs Q (MS R F t fc rv m ro))
      | false => change (evt segs Q (MS R F e fc rv m ro))
      end
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition U_I2 : Z := AddrUS.f_inflateInit2_.
Definition U_I2_RA_ZA : Z := (addr! (AddrUS.f_inflateInit2_ + 0x74)).    
Definition U_I2_RA_IR2 : Z := (addr! (AddrUS.f_inflateInit2_ + 0xb0)).   

Section I2U.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 112 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis SA : S + 7176 <= lo.
  Hypothesis SPV : S + 7176 <= pv \/ pv + 112 <= S.

   
  Definition i2u_frame (m : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegsUS m (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Definition i2u_pre (m : word -> option byte) (jm : list byte) : Prop :=
    stk psegsUS m lo sp /\ mem_inv psegsUS m
    /\ rw_cells psegsUS m (pv + 48) [CB 8 jm]
    /\ rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].

   
  Definition i2u_mid0 (m m' : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    munch [(sp - 48, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' lo (sp + -48) /\ i2u_frame m' j0 x1 x8 x9 x18 x19
    /\ rw_cells psegsUS m' (pv + 48) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegsUS m' (pv + 64)
         [C8 (Z_to_bv 64 AddrUS.f_zcalloc); C8 (Z_to_bv 64 AddrUS.f_zcfree); C8 (Z_to_bv 64 0)].

  

  Lemma i2u_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (jm : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    i2u_pre m jm ->
    (forall (m' : word -> option byte) (j0 : list byte),
       i2u_mid0 m m' j0 x1 x8 x9 x18 x19 ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_I2_RA_ZA) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 7176) x9
                  (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 7176) (Z_to_bv 64 AddrUS.f_zcalloc) (Z_to_bv 64 112)
                  x15 x16 x17 (Z_to_bv 64 pv) x11 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrUS.f_zcalloc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 (Z_to_bv 64 AddrUS.d_lit_zlib_version)
               (Z_to_bv 64 112) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_I2) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV PVA.
    try clear SPV SA SS. try clear S.
    intros until x31. intros (ST & MI & ZM & ZZ) K.
    destruct PV as (PV0 & PV8 & PVH). pose proof PVA as PVA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
     
    rewrite !ZiCopyWalkULem.rw_cells_cons2 in ZZ. cbn [csize] in ZZ.
    repeat match goal with
    | H : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in H
    end.
    destruct ZZ as (ZA & ZF & ZO).
    replace (pv + 64 + 8) with (pv + 72) in ZF by lia. replace (pv + 64 + 8 + 8) with (pv + 80) in ZO by lia.
    destruct (ZiInitU.cells8_c8 m (pv + 48) _ ZM ltac:(reflexivity)) as (vm & ZM8). clear ZM.
    pose proof (munch_refl [(sp - 48, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    unfold U_I2, U_I2_RA_ZA, i2u_mid0, i2u_frame in *.
     
    zstep. carve_frame 48%nat ST. do 5 zstep.
     
    zstep. zstep. first [brv | brf].
    zstep. zstep. first [brv | brf].
    zstep. zstep. zstep. first [brv | brf].
     
    zstep. brf.
    zstep. rewrite (land7_mod8 pv) by lia. zstep. brf.
     
    zstep. zstep. zstep. first [brv | brt].
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [brv | brf].
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with H : rw_cells psegsUS _ (sp + -48) _ |- _ =>
      eapply K;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H | assumption | idtac]
    end.
     
    all: rewrite !ZiCopyWalkULem.rw_cells_cons2; cbn [csize].
    all: change (Z.of_nat 8) with 8.
    all: replace (pv + 64 + 8 + 8) with (pv + 80) by lia.
    all: replace (pv + 64 + 8) with (pv + 72) by lia.
    all: split; [assumption| split; assumption].
  Qed.

   
  Lemma i2u_zalloc_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 : list byte)
      (x1 x8 x9 x18 x19 y1 y8 y9 y18 y19 : word)
      (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo (sp + -48) -> mem_inv psegsUS m -> i2u_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-4)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_I2_RA_ZA) fc None m (seg_rom psegsUS)).
  Proof using LO SPH.
    try clear SPV SA SS PVA PV. try clear S pv.
    intros until x31. intros ST MI FR K. unfold U_I2_RA_ZA, i2u_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
     
    zstep. first [brv | brt].
    zstep. zstep. zstep. do 5 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  

  Lemma i2u_zalloc_block : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 body : list byte) (v56 : word)
      (x1 x8 x9 x18 x19 y1 y9 y19 : word)
      (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo (sp + -48) -> mem_inv psegsUS m -> i2u_frame m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegsUS m S [CB 7176 body] -> rw_cells psegsUS m (pv + 56) [C8 v56] ->
    (forall (m1 m' : word -> option byte) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(S, S + 7176)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
       rw_cells psegsUS m1 S [CB 7176 (repeat (Z_to_bv 8 0) 7176)] ->
       munch [(pv + 56, pv + 64); (S, S + 12)] m1 m' -> wmono psegsUS m1 m' -> mem_inv psegsUS m' ->
       stk psegsUS m' lo (sp + -48) -> i2u_frame m' j0 x1 x8 x9 x18 x19 ->
       rw_cells psegsUS m' (pv + 56) [C8 (Z_to_bv 64 S)] ->
       rw_cells psegsUS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180)] ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_I2_RA_IR2) (Z_to_bv 64 (sp + -48)) x3 x4 t0' t1' t2' (Z_to_bv 64 7176) (Z_to_bv 64 S)
                  (Z_to_bv 64 pv) y19 (Z_to_bv 64 16180) a3' a4' a5' a6' a7' (Z_to_bv 64 pv) y19
                  x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6')
             F (Z_to_bv 64 AddrUS.f_inflateReset2) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 7176) y9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_I2_RA_ZA) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV PVA SS SA SPV.
    intros until x31. intros ST MI FR BLK C56 K.
    destruct PV as (PV0 & PV8 & PVH). destruct SS as (S0 & S8 & SH).
    pose proof PVA as PVA'. pose proof SA as SA'. pose proof SPV as SPV'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold U_I2_RA_ZA, U_I2_RA_IR2, i2u_frame in *.
     
    zstep. brf.
    zstep. zstep. zstep. zstep.
     
    eapply (ZiInitU.memset_Z0 _ m F fc) with (D := S) (n := 7176) (junk := body); [lia| lia| lia| exact BLK| exact MI|].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 MU1 WM1 MI1 ZB.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    assert (FR1 : rw_cells psegsUS m1 (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn [disjoint_from]; simpl_sizes; lia]).
    assert (ST1 : stk psegsUS m1 lo (sp + -48))
      by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (C561 : rw_cells psegsUS m1 (pv + 56) [C8 v56])
      by (eapply rw_cells_transport; [exact C56| exact MU1| exact WM1| cbn [disjoint_from]; simpl_sizes; lia]).
    clear FR ST C56.
    change (Z.to_nat 7176) with 7176%nat in ZB.
     
    assert (ZBk : ZiCopyWalkULem.hide (rw_cells psegsUS m1 S [CB 7176 (repeat (Z_to_bv 8 0) 7176)])) by exact ZB.
    assert (MU1h : ZiCopyWalkULem.hide (munch [(S, S + 7176)] m m1)) by exact MU1.
    assert (WM1h : ZiCopyWalkULem.hide (wmono psegsUS m m1)) by exact WM1.
    assert (MI1h : ZiCopyWalkULem.hide (mem_inv psegsUS m1)) by exact MI1.
    clear MU1 WM1.
    change (repeat (Z_to_bv 8 0) 7176) with (ZiInitU.zb 7176) in ZB.
    assert (LZ : length (ZiInitU.zb 7176) = 7176%nat) by (unfold ZiInitU.zb; apply repeat_length).
    assert (ZBl : rw_cells psegsUS m1 S [CB (length (ZiInitU.zb 7176)) (ZiInitU.zb 7176)]) by (rewrite LZ; exact ZB).
    clear ZB.
     
    pose proof (ZiInitU.cells8_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) 0 8 ZBl
                  ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as CS0.
    change (bytes_le_to_Z (cells_bytes [CB 8 (ZiInitCellU.sl (ZiInitU.zb 7176) 0 8)])) with 0 in CS0.
    change (Z.of_nat 0) with 0 in CS0. rewrite Z.add_0_r in CS0.
    pose proof (ZiInitU.cells4_val _ _ _ (ZiInitU.piece_cb _ S (ZiInitU.zb 7176) 8 4 ZBl
                  ltac:(rewrite LZ; apply Nat.leb_le; vm_compute; reflexivity)) eq_refl) as CS8.
    change (bytes_le_to_Z (cells_bytes [CB 4 (ZiInitCellU.sl (ZiInitU.zb 7176) 8 4)])) with 0 in CS8.
    change (Z.of_nat 8) with 8 in CS8.
    clear ZBl.
    pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 12)] m1) as MU2. pose proof (wmono_refl psegsUS m1) as WM2.
     
    zstep. rewrite (land7_mod8 S) by lia. zstep. zstep. brf.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold ZiCopyWalkULem.hide in ZBk, MU1h, WM1h, MI1h.
    refine (K m1 _ t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU1h WM1h MI1h ZBk _ _ _ _ _ _ _); try eassumption.
     
    rewrite ZiCopyWalkULem.rw_cells_cons2. cbn [csize]. change (Z.of_nat 8) with 8.
    split; assumption.
  Qed.

   
  Lemma i2u_reset2_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 : list byte)
      (x1 x8 x9 x18 x19 y1 y8 y9 y18 y19 : word)
      (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo (sp + -48) -> mem_inv psegsUS m -> i2u_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_I2_RA_IR2) fc None m (seg_rom psegsUS)).
  Proof using LO SPH.
    try clear SPV SA SS PVA PV. try clear S pv.
    intros until x31. intros ST MI FR K. unfold U_I2_RA_IR2, i2u_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
     
    zstep. first [brv | brt].
    zstep. zstep. do 5 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.
End I2U.

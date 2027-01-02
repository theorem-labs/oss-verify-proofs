(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_vnote A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_notecntL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU LibRepCurDef_r2 note_counters_siteASU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module DZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition A_FMT_tin_SU : Z := AddrUS.a_note_counters_1.    

 
 
 
Lemma udigits_aux_lengthSU : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSU : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSU 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSU : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSU (- v)). pose proof (udecZ_lengthSU v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_lengthSU : forall f v acc, (length (DZ.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DZ.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma hex8_lengthSU : forall v, (1 <= length (DZ.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DZ.hex8, DZ.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthSU 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexdigits_auxSU : forall f v acc, bytes_ok acc -> bytes_ok (DZ.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DZ.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8SU : forall v, bytes_ok (DZ.hex8 v).
Proof.
  intros v. unfold DZ.hex8, DZ.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_auxSU; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

 
Lemma tin_line_lenSU : forall a b c e,
  1 <= zlength (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DZ.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl) <= 239.
Proof.
  intros a b c e. pose proof (udecZ_lengthSU a) as L1. pose proof (udecZ_lengthSU b) as L2.
  pose proof (hex8_lengthSU c) as L3. pose proof (sdecZ_lengthSU e) as L4.
  assert (H : (1 <= length (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DZ.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl)
               <= 239)%nat).
  { unfold nl.
    set (p1 := udecZ a) in *. set (p2 := udecZ b) in *. set (p3 := DZ.hex8 c) in *. set (p4 := sdecZ e) in *.
    clearbody p1 p2 p3 p4. rewrite !length_app. cbn. lia. }
  unfold zlength. lia.
Qed.

 
 
 
Section NcWalkSU.
  Variables (F : bvmap 5 word) (fc : bv 32) (vA pv tin tout adler dtype : Z).

  Lemma nc_segSU : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (pv + 16) [C8 (Z_to_bv 64 tin)] -> rw_cells psegsUS m (pv + 40) [C8 (Z_to_bv 64 tout)] ->
    rw_cells psegsUS m (pv + 88) [C4 (Z_to_bv 64 dtype)] -> rw_cells psegsUS m (pv + 96) [C8 (Z_to_bv 64 adler)] ->
    -2^31 <= dtype < 2^31 ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A_FMT_tin_SU) (Z_to_bv 64 tin) (Z_to_bv 64 tout)
               (Z_to_bv 64 adler) (Z_to_bv 64 dtype) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_NOTE_COUNTERS_SU) fc None m
          (seg_rom psegsUS)).
  Proof.
    intros until x31. intros PV8 PV0 PVH MI CIN COUT CDT CAD RDT K.
    unfold P_NOTE_COUNTERS_SU, P_vnote.P_DSL_NOTE, A_FMT_tin_SU in *.
    pose proof (land7_mod8 pv PV0 PV8) as PL7.
     
    zstep. rewrite PL7 in *. zstep. br_f Br. try clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    try rewrite sx32_small by lia.
    exact K.
  Qed.
End NcWalkSU.

 
 
 
Lemma note_counters_siteASU_of {rc : runConstT} : @note_siteGSU_stmt rc -> @note_counters_siteASU_stmt rc.
Proof.
  intros NSG. unfold note_counters_siteASU_stmt. intros librep hp LR_FRAME LR_VM TW. unfold note_counters_siteASU_body.
  intros until fc. intros AOK MI FRC FRB SP16 SPD SPLO ZC PV8 PV0 PVLO OBR FRM0.
  pose proof MI as (LA & LBL & V & REL & WF & ARC & SCR & RH & BRK & LR & AEF & SO & PAY & CFG & B12 & B13 & B14 & ERR & SOP
                    & PRE & SYS & SBUF & MEMI & ST & AUX & GZR).
  pose proof AOK as (A16 & ALO & AST & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  destruct ZC as (CIN & COUT & CDT & CAD & RIN & ROUT & RAD & RDT).
   
  pose proof FRC as (_ & FA0 & FA1 & _).
  assert (SPB : 0 <= sp /\ sp <= 2^64) by (clear -FA0 FA1; lia).
  assert (LOSP : ac_lo F <= sp) by (clear -SPLO; unfold SU_VNOTE_DEPTH in *; lia).
  pose proof (udecZ_lengthSU (zs_total_in z)) as L1. pose proof (udecZ_lengthSU (zs_total_out z)) as L2.
  pose proof (hex8_lengthSU (zs_adler z)) as L3. pose proof (sdecZ_lengthSU (zs_data_type z)) as L4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters. unfold wz in *.
   
  eapply implM_evt; [| intros ms' H'; exact H'].
  eapply (nc_segSU FR fc (ac_sp F + SU_V_OFF) pv (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z));
    [exact PV8| exact PV0| clear -PVLO LOSP SPB; lia| exact MEMI| exact CIN| exact COUT| exact CDT| exact CAD| exact RDT|].
  apply evt_done.
  eapply (NSG librep hp LR_FRAME LR_VM TW F sp d st m c ZF_tin _
            [PA_lu (zs_total_in z); PA_lu (zs_total_out z); PA_lu (zs_adler z); PA_i (zs_data_type z)] A_FMT_tin_SU [] frame);
    [ exact AOK | exact MI | exact FRC | exact FRB | exact SP16 | exact SPD | exact SPLO
    | cbn [u64s map app]; apply bytes_at_nil; clear -SPB; lia
    | vm_compute; reflexivity
    | cbn [app Pf_iface.args_static]; unfold Pf_iface.arg_static; rewrite !unsigned_lit by lia;
      split; [lia|]; split; [lia|]; split; [lia|]; split; [| exact I];
      split; [lia|]; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64);
      apply Z.mod_mod_divide; exists (2^32); reflexivity
    | unfold nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.A_notecntL.zline_tin; lia
    | vm_compute; reflexivity
    | apply tin_line_lenSU
    | unfold nl; repeat first [apply bytes_ok_hex8SU| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                              | apply bytes_ok_app| apply bytes_ok_cons; [lia|]]
    | unfold zlength; cbn [length Z.of_nat]; clear -SPD; unfold SU_V_OFF, SU_DS_FRAME in *; lia
    | exact OBR
    | exact FRM0 ].
Qed.

 
Theorem note_counters_siteASU_proof {rc : runConstT} : @note_counters_siteASU_stmt rc.
Proof.
  exact (note_counters_siteASU_of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_noteGOU.note_siteGSU_proof rc)).
Qed.

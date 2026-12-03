(*                      (claim                             ;                C2,                  ; api r2         , ASan
   pin         , lps         ): D17b/DUA/Tr2/Sp/ASpMachOf.v = the r2 port of         D17b/DUA/Sp/ASpMachOf.v (replay 0),
   11-15 names kept.                                (no literal to map) +              (13 From lines, 10 qualified names);
   no other change. Generic (no instance, no image literal): arm_machA from LibRepA.lib_lawsA, img_factsA, the arms, the
   destructors, the serializers and lr_ser_nowin13A. SpineA (C1) builds its AMA with it. The 11-15 header follows. *)
(* seat P (           ; subagent of           , on loan to             )           , on             's word of this
   day ("seat P makes the ASpMachOf group"): AN EDITION of          over round o14's machine record
   (Orig/DUA/Sp/ASpMach.v         ,       's Orig owner edition r0). THREE changes in arm_machA_ofL, nothing else:
   (1) the premise [ser_refuse_stmtA ..] is gone (the contract has no such statement, the record no such field);
   (2) the three arm premises stand as they were (the B form for k <> 2, 22; the TB form for 2 and for 22) and are
       folded IN THE PROOF into the record's ONE field am_stepA by ArmBudAS.arm_stmtAxTSB_ofB / _ofTB;
   (3) a NEW LAST premise, the record's new last field lr_ser_nowin13A word for word.
   EDITION 2 (seat P,           , on             's word "arm 22 in the TS form"; A DRAFT until its diff is read):
   change (2) is taken one step further: the three arm premises become ONE, in the record's own form
   (forall k, k < 28 -> k <> 27 -> ArmBudAS.arm_stmtAxTSB .. k), because an arm whose top is stated in the TS form
   (22; 12, 14, 23 are the same case) lifts only to the TSB form, not to the TB form the old third premise asked.
   The instance (ASpMachI2) folds its B / TB / TSB lifts into that one premise.
   No open proof and no assumed statement. *)
(*              (          ,            arm_machA's assembling theorem is mine): ASpMach.arm_machA from its parts, the
   ASan twin of LibRepU.arm_machU_ofL.
   - LibRepA.lib_lawsA gives the fifteen lr_* fields, word for word (lr_beginA r3 = ll_beginA, armed flag included).
   - The image facts (gs_frameA, the seven aci_* ranges, gs_spineA), the 27 arms in the exit form, arm 2 in the trrec
     form, the two destructors and the six serializers are taken as they stand.
   The instance at the concrete representation (LibRepFullA) and the arms' Section hypotheses are the next file's.
   r1 (       , C-ASan part 2,           ; ASpMach r6): the 27 arms in ArmBudA2's B form, arm 2 in its TB form. *)
(* the imports are ASpMach's, then LibRepA / ASpMach / ArmBudA2 qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS.   (* seat P: the one form of am_stepA *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section ASpMachOf.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the image part: gs_frameA .. gs_spineA, in arm_machA's order *)
  Record img_factsA : Prop := mkImgFactsA {
    if_gs_frameA : forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m';
    if_aci_fileA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                              /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv;
    if_aci_bufA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                             /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv;
    if_aci_dslcA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                              /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv;
    if_aci_errnoA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                               /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv;
    if_aci_gotstdA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA;
    if_aci_stdcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA;
    if_aci_auxvA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                              /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv;
    if_gs_spineA : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)
  }.

  Theorem arm_machA_ofL : LibRepA.lib_lawsA librep hp -> img_factsA ->
    (* edition 2: ONE arm premise, the record's field am_stepA word for word *)
    (forall k, (k < 28)%N -> k <> 27%N ->
       ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k) ->
    (forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
       kill_stmtA librep hp AI glob_shzA ASpMach.A_DEFLATE_END_M (zkill_def z ds) pv F i d) ->
    (forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_inf z st) ->
       kill_stmtA librep hp AI glob_shzA ASpMach.A_INFLATE_END_M (zkill_inf z st) pv F i d) ->
    ser_stmtA librep hp AI glob_shzA DslZlib.K_DEF (ASpMach.ser_def_streamfA zser_def) ->
    ser_stmtA librep hp AI glob_shzA DslZlib.K_INF (ASpMach.ser_inf_streamfA zser_inf) ->
    ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW ASpMach.ser_bytes_streamfA ->
    ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF ASpMach.ser_bytes_streamfA ->
    ser_none_stmtA librep hp AI glob_shzA ->
    (* seat P: the record's new last field (ASpMach.lr_ser_nowin13A), word for word *)
    (forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
       h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 ds = false) ->
    ASpMach.arm_machA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    intros [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15] [I1 I2 I3 I4 I5 I6 I7 I8 I9]
           S KD KI SD SI SR SZ SN NW.
    exact (ASpMach.mkArmMachA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA
             L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 I1 I2 I3 I4 I5 I6 I7 I8 I9
             S KD KI SD SI SR SZ SN NW).
  Qed.
End ASpMachOf.

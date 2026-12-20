(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzReadM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA ArmStmtSA SASpFrame LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzStateA GzRepsCA GzCallA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetcCallerA GzipReadCallFrameA
  GzipGetsOneWalkA GzipUngetcCallA GzReadOperationsA GzRdOpsNrLeafPfA BufferSourceA.
Import ListNotations. Local Open Scope Z_scope.
Module Site := SA_A43_walk.
Module Op := stage_siteSA_io_proof.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
#[local] Abbreviation lr := LibRepFullA.librepFullA.
#[local] Abbreviation hp := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
Module H := AMalloc_iface.
Module Src := GzipGetcCallerA.
#[local] Abbreviation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOneInputsA.
Definition accepted := GzipBufferedGets.accepted.
Definition first_byte := GzipGetsOneInputsA.first_byte.
Definition first_shadow {rc:runConstT} := @GzipGetsOneInputsA.first_shadow rc.
Definition selected_handle {rc:runConstT} := @GzipGetsOneInputsA.selected_handle rc.

Theorem native {rc:runConstT} F FB R d s m c sv idx e g p
    gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s3 s4 s5 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let sp:=wz (ac_s1 F) in let top:=ac_s1 F in
  actx_okA F -> ac_sp F=top+SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists l md,dframeA F FB l md sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) -> accepted g ->
  evtF psegsAS R (fun ms=>exists mx, ms=MS (mkR (wz Site.SA43_RET_GETS) sp gp tp t0 t1 t2 s0 s1 (wz io) (wz SHB) (wz io) (wz io)
      (wz (-5)) a5 a6 a7 (wz FB) s3 s4 s5 (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 t3 t4 t5 t6)
      fr (wz Site.SA43_RET_GETS) fc None mx (seg_rom psegsAS) /\
    rw_cells psegsAS mx io [C1 (Z_to_bv 8 0)] /\ munch [(top-176,top);(io,io+1)] m mx /\
    mem_inv psegsAS mx /\ stk psegsAS mx (ac_lo F) top /\ wmono psegsAS m mx)
   (MS (mkR (wz Site.SA43_RET_GETS) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz 1) a3 a4 a5 a6 a7 (wz FB)
       s3 s4 s5 (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS)).
Proof.
  intros sp top ok eqtop fb slen fp mc frame fake inv source payload accepted.
  destruct (GzipGetsOneInputsA.inputs F FB R d s m c sv idx e g p 176
    ltac:(unfold ARM_STACK_A,SA_DS_FRAME;lia) ok eqtop fb slen fp mc frame fake inv source payload accepted)
    as (b & ptr & above & block & hfp & base & geo & entryfp & apart & valid & stack & mdcell & error & empty &
      ag & sk & e32 & h32 & normal & dest & shadow & sfp & topw).
  eapply evtF_mono.
  - eapply GzipGetsOneWalkA.one with (p:=p)(old:=b)(err:=gz_err g)(have:=gz_have g)(lo:=ac_lo F);assumption.
  - intros ms (mx & -> & nul & written & valid' & stack' & wm). exists mx.
      split;[rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]);reflexivity|].
      rewrite topw in written,stack'. exact (conj nul (conj written (conj valid' (conj stack' wm)))).
Qed.

 
Theorem call {rc:runConstT} F FB R d s m c sv idx e g p u
    ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let sp:=wz (ac_s1 F) in let top:=ac_s1 F in
  actx_okA F -> ac_sp F=top+SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists l md,dframeA F FB l md sv m) -> dfkA FB m ->
  dinv d -> ShadowGzipHandle.source d c idx e g p -> accepted g -> 0<=u<65536 -> u mod Site.SA43_BND=1 ->
  evtF psegsAS R (fun ms=>exists mx, ms=MS (mkR (wz Site.SA43_RET_GETS) sp gp tp t0 t1 t2 s0 s1 (wz io) (wz SHB) (wz io) (wz io)
      (wz (-5)) a5 a6 a7 (wz FB) s3 s4 s5 (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 t3 t4 t5 t6)
      fr (wz Site.SA43_RET_GETS) fc None mx (seg_rom psegsAS) /\
    rw_cells psegsAS mx io [C1 (Z_to_bv 8 0)] /\ munch [(top-176,top);(io,io+1)] m mx /\
    mem_inv psegsAS mx /\ stk psegsAS mx (ac_lo F) top /\ wmono psegsAS m mx)
   (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz u) a1 a2 a3 a4 a5 a6 a7 (wz FB) s3 s4 s5 (wz p) s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz Site.SA43_RET_U16) fc None m (seg_rom psegsAS)).
Proof.
  intros sp top ok eqtop fb slen fp mc frame fake inv source accepted raw length.
  pose proof source as (positive & _).
  eapply (Site.sa43_s2 _ R FB p u m fr fc);[lia|exact raw| | |intro;lia|].
  - unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in fb;lia.
  - pose proof (@ATOP_hi rc). unfold ABase.ablk,ABase.KLS in fb;lia.
  - intros _. rewrite length. pose proof source as (pv & idx_ok & _ & _ & actual & selected & pointer).
    assert (slot:SA_A43_proof.hslot43 d c idx e p) by (repeat first [assumption|split|now exists g]).
    exact (native F FB R d s m c sv idx e g p gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
      s3 s4 s5 s9 s10 s11 t3 t4 t5 t6 fr fc ok eqtop fb slen fp mc frame fake inv slot actual accepted).
Qed.

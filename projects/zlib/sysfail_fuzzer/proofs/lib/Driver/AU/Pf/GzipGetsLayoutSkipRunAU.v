(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzBoundS GzRunS GzReadRun GzStateBlkA LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekEntryAU GzipGetsSeekHeadAU GzipGetsRetryEntryAU GzipSkipLayoutEntryAU
  GzipGetsNativeFetchAU GzipSkipLayoutNativeAU GzipGetcInvokeAU DriverAstrGetsContextAU GzipFetchCallerFrameAU GzipSkipCallStateAU GzipRuntimePinAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module U := GzipSkipCallStateAU.
Module B := GzipGetsNativeFetchAU.
Module N := GzipSkipLayoutEntryAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation ret := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation back := (wz (AddrAUS.f_gzgets+304)).
Local Notation thread := (wz RATP_A).
Local Notation io := AddrAUS.d_sc_io.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation meminv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pin := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU GzipGetsSkipReturnAU GzipFetchCallerFrameAU.
Module Return := GzipGetsSkipReturnAU.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition pc_result F FB p n s9 code h last :=
  (code= -1 \/ code=0 /\ gz_skip h=0) /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    last=MS (GzipGetsSeekHeadAU.returned_regs p (ac_s1 F) back (wz(ac_gp F)) thread t0 t1 t2 n code a1 a2 a3 a4 a5 a6 a7
      (wz(shadow_of FB)) (wz FB) (wz p) (wz(FB+208)) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6)
      fr back (ms_fcsr last) None (ms_mem last) (seg_rom image).

Theorem run D child F FB d st R la lib p g n m fc old junk s9 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let L:=ac_L F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in let top:=ac_s1 F in
  let lo:=ac_lo F in let limit:=ac_ab F in let sp:=wz top in let slots:=GzipGetsRetryEntryAU.outer F FB p n junk s9 in
  GzipFetchIndexedAU.specification resv (child-144) -> GzipFetchLayoutAU.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 144<child<=D-144 -> (child-144) mod 8=0 -> GzStackDepthsSA.GZERROR_STACK_SA<=child-144 ->
  0<p<2^64 -> gz_mode g=GZ_READ -> 0<gz_skip g -> 1<=n<=32768 -> GzipGetcInvokeAU.conditions g ->
  GzReadSAUW2.rd_f2sA g d -> GzBoundS.gz_bndU g -> d_alloc_n d+15<2^31 -> bv_unsigned sp=top ->
  pre D 15 L R m st d lb lib fk ret sp thread fc lo limit -> pin m thread -> handle m d lib p g ->
  GzipFetchCallerFrameAU.saved GzipFetchCallerFrameAU.gzgets p m R top lo slots -> rw_cells image m io [CB 32769 old] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift (gzgets_siteP_prefix.skl fuel (sf g) g) d) st
    (Return.returned resv D sp thread L R lb lib fk ret lo limit p n g d m slots old (pc_result F FB p n s9))
    (MS (GzipGetsSeekHeadAU.skip_args (wz(top-144)) (wz(ac_gp F)) thread t0 t1 t2 (wz n) (wz 0) p
      a2 a3 a4 a5 a6 a7 (wz(shadow_of FB)) (wz FB) (wz io) (wz p) (wz(FB+208)) s9 (wz SHB) (wz(V_A F)) t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom image)).
Proof.
  intros L lb fk top lo limit sp slots fetch layout fits align diagnostic pointer mode pending width conditions files [low bounded] budget topw parent pinned hand saved array.
  destruct saved as (_ & (cells & stack & valid & geometry & area) & _).
  pose proof (GzipSkipLayoutNativeAU.call resv child (proj1 fits) diagnostic align fetch) as skip.
  rewrite <-topw in stack |- * at 1.
  eapply (N.call resv D 15 child L R m st d lb lib fk ret sp (wz(ac_gp F)) thread fc lo limit p g fuel (sf g));
    try solve [assumption|lia|unfold GzBoundS.GZ_STEP;lia].
  { unfold GzReadSAUW2C.GZSKIP_TICKS_WAU;lia. }
  intros code h gh es dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx fcx mf libx
    execution log relation events costs tick fresh survivors outcome count schedule config counted child_post lkeep bkeep file_h post_handle.
  assert (even:child mod 8=0).
  { replace child with ((child-144)+144) by ring;rewrite Z.add_mod by lia;rewrite align;reflexivity. }
  rewrite <-topw in cells.
  eapply Return.finish with (child:=child) (T:=15) (libx:=libx);
    first [exact even|exact eq_refl|exact parent|exact pinned|exact hand|exact cells|exact array|exact child_post|
      exact lkeep|exact post_handle|exact (proj1 (proj1 (proj1 relation)))|exact file_h|exact schedule|exact config|lia|idtac].
  split;[exact outcome|]. exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx;now rewrite topw.
Qed.
End Caller.

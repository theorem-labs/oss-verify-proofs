(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA GzipSkipLayoutLoopA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSkipNx GzRdSFuel GzStateBlkA GzBoundS LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostSeqA GzReadSA GzReadSAW2 GzWriteSA
  GzRepsCA GzStackDepthsSA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipGetcReadTraceA GzipFetchCallerFrameA GzipGetsNativeFetchA
  GzipGetsSeekEntryA GzipGetsSkipSiteA GzipReadCallFrameA GzipSkipGlobalsA GzipSkipCallStateA
  GzipRuntimePinA GzipSkipCallerA GzSkipWalkA SA_A43_walk.
Import ListNotations. Local Open Scope Z_scope.
Module S := GzipGetsSkipSiteA.
Module W := GzSkipWalkA.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation pin := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation db := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation io := AddrAS.d_sc_io.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSkipReturnA GzipGetsLayoutSkipInvokeA GzipGetsSeekWalkA.
Module Return := GzipGetsSkipReturnA.
Module Invoke := GzipGetsLayoutSkipInvokeA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation model g d := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
  (gzgets_siteP_prefix.skl fuel (GzRdSFuel.GZ_RD_SFUEL g) g) d).

Local Notation effect depth := (@W.skip_postA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA GzipSkipGlobalsA.globals
  GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA depth db AciLocaleSA.LOCP_SA).

Lemma finish D child F FB d st R la lib p g n m fc old junk s9 s10 libx code h dx sx Rx last :
  let L:=ac_L F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in let top:=ac_s1 F in
  let lo:=ac_lo F in let B:=ac_ab F in let sp:=wz top in let slots:=GzipGetsSeekEntryA.outer F FB p n junk s9 s10 in
  0<child<=D-176 -> child mod 8=0 -> db<=child -> 0<=n<=32768 -> bv_unsigned sp=top ->
  pre D 15 L R m st d lb lib fk ret sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  rw_cells image m (top-176) slots -> rw_cells image m io [CB 32769 old] ->
  effect child 176 top thread L R lb lib fk lo B p slots m d g sx dx (ms_mem last) libx (ms_fcsr last) Rx h ->
  Invoke.pc_result p top (wz(ac_gp F)) code h last ->
  Return.returned resv D sp thread L R lb lib fk ret lo B p n g d m slots old (Invoke.pc_result p top (wz(ac_gp F))) ((code,h),dx) sx Rx last.
Proof.
  intros L lb fk top lo B sp slots fits align depth width topw parent pinned hand cells array
    ((inner & kept & maps & footprint & schedule & config & alloc) & rep & (ids & listed & unique) &
      inv & lower & upper & files & middle & block & hfp & locale & limit) pc.
  assert (hnd:handle (ms_mem last) dx libx p h).
  { destruct inv as (rh & (wb & wq & ui) & msg & copy & _).
    apply (GzipGetcReadTraceA.returned_handle dx libx (ms_mem last) p [] h);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (listed b hit) as (k & mapped & _).
    exists k;split;[exact mapped|now apply LibBlkMapA.bmapA_In in mapped]. }
  assert (weak:post child (wz (top-176)) thread L R lb lib fk (fun a=>fp d lib p g a \/ False) lo m sx dx
      (ms_mem last) libx (ms_fcsr last) B Rx).
  { rewrite Z.max_l in inner by exact depth.
    destruct inner as [(a & b & v & k & e & f & j & i & m0 & l & cap & rt & [glob newpin] & rest) meta].
    split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e (conj f (conj j (conj i
      (conj m0 (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  rewrite <-topw in weak,cells.
  eapply Return.finish;first [exact fits|exact align|exact eq_refl|exact width|exact parent|exact pinned|
    exact hand|exact cells|exact array|exact weak|exact kept|exact hnd|exact (proj1 inv)|exact files|
    exact schedule|exact config|exact alloc|exact pc].
Qed.
Theorem run D child F FB d st R la lib p g n m fc old junk s9 s10
    link t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let L:=ac_L F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in let top:=ac_s1 F in
  let lo:=ac_lo F in let B:=ac_ab F in let sp:=wz top in let slots:=GzipGetsSeekEntryA.outer F FB p n junk s9 s10 in
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-176 -> child mod 8=0 -> db<=child ->
  gz_mode g=GZ_READ -> 0<gz_skip g -> 1<=n<=32768 -> GzipGetcInvokeA.conditions g ->
  GzReadSAW2.rd_f2sA g d -> GzBoundS.gz_bndU g -> d_alloc_n d+15<2^31 -> bv_unsigned sp=top ->
  pre D 15 L R m st d lb lib fk ret sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  GzipFetchCallerFrameA.saved GzipFetchCallerFrameA.gzgets p m R top lo slots ->
  rw_cells image m io [CB 32769 old] ->
  ImplA.implMDA R (model g d) st (Return.returned resv D sp thread L R lb lib fk ret lo B p n g d m slots old (Invoke.pc_result p top (wz(ac_gp F))))
    (MS (GzipGetsSeekWalkA.seek_regs p top link (wz(ac_gp F)) thread t0 t1 t2 (wz 3) (wz 3) (wz SHB)
      a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (wz(AddrAS.f_gzgets+408)) fc None m (seg_rom image)).
Proof.
  intros L lb fk top lo B sp slots fetch layout fits align depth mode pending width conditions files bound budget topw parent pinned hand saved array.
  destruct (GzipSkipCallerA.inputs m d lib p g lb hand mode conditions files) as (turns & inv & owned).
  pose proof saved as (_ & (cells & stack & valid & _) & _).
  assert (spill:S.frame p slots).
  { exists junk,n,(wz SHB),s10,s9,(wz n),(wz (FB+208)),(wz p),(wz 2),(wz (V_A F)),(wz (shadow_of FB)),
      (wz FB),(wz top),(wz (ac_sp F)),ret. split;[|reflexivity]. exact (proj1 (proj1 (proj1 cells))). }
  assert (pre0:pre D 0 L R m st d lb lib fk ret sp thread fc lo B).
  { assert (zero:d_alloc_n d+0<2^31) by lia. destruct parent as [first (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
    exact (conj first (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj zero tail)))))))))). }
  pose proof (GzipSkipCallerA.prepare resv 176 ret D child L R m st d lb lib fk ret sp thread fc lo B
    ltac:(lia) eq_refl eq_refl fits depth pre0 pinned budget valid) as inner. rewrite topw in inner. specialize (inner stack).
  eapply (GzipSkipLayoutLoopA.run resv child S.site (proj1 fits) align fetch (GzRdSFuel.GZ_RD_SFUEL g) fuel p top lo B g d st L R lb lib fk
    m layout ret ret link (wz (ac_gp F)) thread t0 t1 t2 (wz 3) (wz 3) (wz SHB) a3 a4 a5 a6 a7 t3 t4 t5 t6 ret fr fc slots
    (Return.returned resv D sp thread L R lb lib fk ret lo B p n g d m slots old (Invoke.pc_result p top (wz(ac_gp F)))) S.pieces eq_refl eq_refl (Nat.le_refl _) turns pending spill ltac:(change (Z.of_nat (cells_size slots)<=176);cbn;lia) inner
    (proj1 (proj1 hand)) owned (conj inv (conj bound files)) saved (proj1 pinned) S.eof_literal).
  - intros rs sx dx mf libx fcx Rx h link' u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx live after cleared.
    apply evtF_done. eapply (finish D child F FB d st R la lib p g n m fc old junk s9 s10 libx);
      first [exact fits|exact align|exact depth|exact topw|exact parent|exact pinned|exact hand|exact cells|exact array|exact after|lia|idtac].
    split;[exact cleared|]. exists rs,link',u0,u1,u2,y0,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx. exact (conj live eq_refl).
  - intros sx dx mf libx fcx Rx h last after empty [ended formed].
    destruct ended as (link' & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & frx & fcy & ->).
    cbn [W.sk_msA ms_fcsr MS] in formed;subst fcy. apply evtF_done.
    eapply (finish D child F FB d st R la lib p g n m fc old junk s9 s10 libx);
      first [exact fits|exact align|exact depth|exact topw|exact parent|exact pinned|exact hand|exact cells|exact array|exact after|lia|idtac].
    split;[reflexivity|];split;[exact empty|];do 17 eexists;reflexivity.
Qed.
End Call.

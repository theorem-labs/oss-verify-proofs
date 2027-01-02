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
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition returned D F FB R d st m c p g n (v:(Z*gzst)*_) sx Rx last :=
  let '((code,h),dx):=v in let top:=ac_s1 F in let sp:=wz top in let lb:=ac_lb F in let fk:=ac_fk (arm_ctxA F FB) in
  let L:=ac_L F in let lo:=ac_lo F in let limit:=ac_ab F in let mf:=ms_mem last in let fc:=ms_fcsr last in
  exists la lib er start libx junk s9 old t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr es,
    last=MS (GzipGetsSeekHeadAU.returned_regs p top back (wz (ac_gp F)) thread t0 t1 t2 n code
      a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of FB)) (wz FB) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
      fr back fc None mf (seg_rom image) /\
    meminv (arm_ctxA F FB) R d st m c la lib er /\ munch [(top-144,top)] m start /\ wmono image m start /\ handle m d lib p g /\
    post D sp thread L R (lb++la) lib fk (fp d lib p g) lo start sx dx mf libx fc limit Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzReadSAUW2.blk_mkeepA g h (table d lib) (table dx libx) /\
    B.fresh_blocks d dx /\ B.kept_blocks d dx g /\ GzReadRun.rrelI GzReadSkipW.INVW g (code,h) (GzRunS.gz_kept (gz_blks g) es) /\
    d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) /\
    (code= -1 \/ (code=0 /\ gz_skip h=0)) /\ GzReadSAUW2.rd_f2sA h dx /\ handle mf dx libx p h /\
    rw_cells image mf (top-144) (GzipGetsRetryEntryAU.outer F FB p n junk s9) /\
    rw_cells image m io [CB 32769 old] /\ rw_cells image mf io [CB 32769 old] /\
    (exists f0,pre D 15 L R start st d (lb++la) lib fk ret sp thread f0 lo limit /\ handle start d lib p g /\
      GzRdOpsNrLeafPfAU.nrl_geoA 144 top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R 144 top) /\
    GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es /\
    (forall t,d_alloc_n dx+t<2^31 -> pre D t L Rx mf sx dx (lb++la) libx fk ret sp thread fc lo limit /\ pin mf thread).

Theorem run D child F FB R d st m c p g n fc ms :
  GzipFetchIndexedAU.specification resv (child-144) -> GzipFetchLayoutAU.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 144<child<=D-144 -> (child-144) mod 8=0 -> GzStackDepthsSA.GZERROR_STACK_SA<=child-144 ->
  0<p<2^64 -> gz_mode g=GZ_READ -> 0<gz_skip g -> 1<=n<=32768 -> GzipGetcInvokeAU.conditions g ->
  GzReadSAUW2.rd_f2sA g d -> GzBoundS.gz_bndU g -> d_alloc_n d+15<2^31 ->
  GzipGetsSeekEntryAU.reached resv D F FB R d st m c p g n fc ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift (gzgets_siteP_prefix.skl fuel (sf g) g) d) st
    (returned D F FB R d st m c p g n) ms.
Proof.
  intros fetch layout fits align diagnostic pointer mode pending width conditions files [low bounded] budget
    (la & lib & er & junk & s9 & start & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr &
      -> & opened & orig & pre0 & pinned & hand & saved & size & topw & edits & wm & old & before & array).
  set (top:=ac_s1 F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  set (L:=ac_L F) in *. set (lo:=ac_lo F) in *. set (limit:=ac_ab F) in *.
  set (slots:=GzipGetsRetryEntryAU.outer F FB p n junk s9) in *.
  pose proof saved as (_ & (cells & stack & valid & geometry & area) & _).
  assert (parent:pre D 15 L R start st d lb lib fk ret (wz top) thread fc lo limit).
  { destruct pre0 as [machine (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
    exact (conj machine (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj budget tail)))))))))). }
  pose proof (GzipSkipLayoutNativeAU.call resv child (proj1 fits) diagnostic align fetch) as skip.
  rewrite <-topw in stack |- * at 1.
  eapply (N.call resv D 15 child L R start st d lb lib fk ret (wz top) (wz (ac_gp F)) thread fc lo limit p g fuel (sf g));
    try solve [assumption|lia|unfold GzBoundS.GZ_STEP;lia].
  { unfold GzReadSAUW2C.GZSKIP_TICKS_WAU;lia. }
  intros code h gh es dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx fcx mf libx
    execution log relation events costs tick fresh survivors outcome count schedule config counted child_post lkeep bkeep file_h post_handle.
  rewrite topw in child_post |- *.
  assert (even:child mod 8=0).
  { replace child with ((child-144)+144) by ring;rewrite Z.add_mod by lia;rewrite align;reflexivity. }
  pose proof (B.frame resv D 15 child L R Rx start st d lb lib fk ret (wz top) thread fc lo limit p g sx dx mf libx fcx n slots) as restore.
  cbv zeta in restore;rewrite topw in restore. destruct (restore ltac:(change (0<child<=D-144);lia) even size ltac:(lia) parent pinned cells hand child_post schedule config ltac:(lia))
    as (saves & outer & agrees & next).
  assert (prefix:GzReadSAU.buf_bytesA io [] start) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_io_proof.rw_cells_CB_prefixA start io 0 32769 old array).
  assert (small:Z.of_nat (length (@nil Z))<=32768) by (change (0<=32768);lia).
  lazymatch goal with |- returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?last =>
    pose proof (B.read_buffer_local start mf ([],old) (agrees last outer) (conj small (conj prefix array))) as framed end.
  exists la,lib,er,start,libx,junk,s9,old,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx,es.
  exact (conj eq_refl (conj opened (conj edits (conj wm (conj orig (conj outer (conj lkeep (conj bkeep (conj fresh (conj survivors
    (conj relation (conj schedule (conj config (conj count (conj outcome (conj file_h (conj post_handle
      (conj saves (conj before (conj (proj2 (proj2 framed)) (conj (ex_intro _ fc (conj parent (conj hand (conj geometry area)))) (conj events next)))))))))))))))))))))).
Qed.
End Caller.

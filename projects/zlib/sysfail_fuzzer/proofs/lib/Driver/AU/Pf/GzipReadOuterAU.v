(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU GzReadSAUW2 GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadStaticAU GzipReadZeroContractAU GzipGetcInvokeAU
  GzipGetcReadTraceAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadCallFrameAU GzipReadWrapperAU GzipReadWrapperStatusAU
  GzipReadRegularAU GzipReadStaticCallAU GzipReadAfterAU GzRdOpsNrPfAU CharNativeRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc img AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc img (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).


Lemma enter D L R m st d lb lib fk lo B p g n f sf
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  let top:=bv_unsigned sp in let q:=top-80 in
  80<D -> 0<=n<=32768 -> 0<p<2^64 -> pre D tx L R m st d lb lib fk ra sp tp fc lo B ->
  sbufs_cellsA m -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 ->
  (GzReadM.gz_serious g && (gz_have g=?0))%bool=false ->
  (forall first u3, ATOP<=q -> munch [(q,top)] m first -> wmono img m first ->
    rw_cells img first q (GzipReadWrapperAU.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
    pre (D-80) tc L R first st d lb lib fk (pc 268) (wz q) tp fc lo B -> handle first d lib p g -> sbufs_cellsA first ->
    impl R (lift (GzipReadRegularAU.public n g f sf) d) st Q
      (MS (mkR (pc 268) (wz q) gp tp t0 t1 t2 (wz (-1)) (wz (p+120)) (wz p) (wz io) (wz n) u3 (wz 0)
       (wz (-5)) a6 a7 (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_read) fc None first (seg_rom img))) ->
  impl R (lift (GzipReadRegularAU.public n g f sf) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzread) fc None m (seg_rom img)).
Proof.
  intros top q deep width positive orig buffers hand mode idle route next.
  assert (wordp:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  destruct (GzRdOpsNrPfAU.nr_entryA (GzCallInstSAU.gzc_AHEAPA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) gd gi
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI) GzCallInstSAU.gzc_rt_shbase_lawA D
    GzReadPW2.GZREADX_TICKS_W 80 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand))
    (GzWriteIdlePfAU.gzwi_in_heap_app _ g lb lib (proj2 hand)))
    as (inv & stack & geo & allowed & apart & [null|[base gzfp]] & heap_range & floor & room & _);[lia|].
  destruct (GzipReadFieldsAU.status_fields m _ p g (proj1 (proj1 hand))) as (_ & block & md & _);rewrite mode in md.
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply GzipReadWrapperAU.enter with (p:=p) (lo:=lo);first [eassumption|lia]. }
  intros ms (first & -> & regs & st1 & mi1 & wm & changed).
  pose proof (proj1 (proj1 orig)) as hp. set (ret:=wz (AddrAUS.f_gzread+268)).
  destruct (GzipReadCallFrameAU.push_at resv D GzReadPW2.GZREADX_TICKS_W 80 ret GzReadPW2.GZREAD_TICKS_W L R m first st d lb lib fk
    ra sp tp fc lo B p g ltac:(lia) eq_refl eq_refl ltac:(unfold GzReadPW2.GZREADX_TICKS_W,GzReadPW2.GZREAD_TICKS_W;lia)
    orig hand buffers changed wm mi1 st1) as (entered & hand1 & buffers1).
  destruct (GzipReadFieldsAU.status_fields first _ p g (proj1 (proj1 hand1))) as (ranges & b1 & _ & err & ag & hv).
  pose proof (GzipReadFieldsAU.have_range g (proj1 (proj1 (proj2 (proj1 hand1)) mode))) as hwidth.
  pose proof (CharNativeRepresentationAU.footprint L R _ first d lb lib fk p g hand1 (proj1 (proj1 entered))) as gfp1.
  rewrite idle in ag.
  assert (destination:GzipReadWrapperStatusAU.destination (gz_err g) 0 (gz_have g)=196).
  { unfold GzReadM.gz_serious in route. change ZIface.Z_OK with 0 in route. change ZIface.Z_BUF_ERROR with (-5) in route.
    unfold GzipReadWrapperStatusAU.destination. destruct (gz_err g=?0),(gz_err g=?(-5)),(gz_have g=?0);cbn in route |- *;congruence. }
  eapply evtF_cut.
  { eapply GzipReadWrapperStatusAU.inspect with (err:=gz_err g)(again:=0)(have:=gz_have g);
      first [eassumption|exact (proj1 allowed)|exact (GzRdOpsWalkKitP.rdk_ranges_err _ ranges)|lia]. }
  intros ms (v3 & ->);rewrite destination. eapply evtF_cut.
  { eapply GzipReadWrapperStatusAU.call;first [eassumption|exact (proj1 allowed)|rewrite Shadow.signed_lit_small64 by lia;lia]. }
  intros ms (u3 & ->). apply evtF_done.
  eapply next;try eassumption. unfold q,top;lia.
Qed.

End ReadCall.

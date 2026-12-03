(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzRepsCA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAS.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadCallFrameA CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryInputA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation errdepth := GzStackDepthsSA.GZERROR_STACK_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadRejectModelA GzipFreadRejectWalkA
  GzipUngetcDiagnosticA GzipReadRetryFactsA GzipErrorResultA CharErrorStateA PublicWriteFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzRdOpsM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc img AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc img (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Local Notation message := GzRdOpsM.msg_fread_ovf.
Local Notation reportlink := (wz (AddrAS.f_gzfread+0x130)).
Local Notation pc off := (wz (AddrAS.f_gzfread+off)).
Local Notation errx d lib p g := (GzOpenSA.gz_error_xA (table d lib) p g).
Local Notation lift := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Ltac covered := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
Local Ltac law := first [solve [covered]|solve [split;covered]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].
Lemma unchanged D T L R st d m lb lib fk ra sp tp fc lo B X :
  0<D -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  post D sp tp L R lb lib fk X lo m st d m lib fc B R.
Proof.
  intros deep entry. pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  apply (@GzDpostSeqA.gz_call_post_wrA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)
    ltac:(apply C.gzc_aheap_wrA;try law) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI)
    ltac:(apply C.gzc_rauxv_wrA;try law) ltac:(apply C.gzc_sched_wrA;try law) ltac:(apply C.gzc_rt_wrA;try law)
    ltac:(apply C.gzc_glob_wrA;try law) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA
    ltac:(apply C.gzc_sys_wrA;try law) ltac:(apply C.gzc_errno_wrA;try law)
    D T L R m m st d lb lib fk ra sp tp fc lo B lo X [] entry ltac:(lia) (munch_refl _ _) (wmono_refl _ _)
    (Forall_nil _) valid stack).
Qed.
Theorem reject D L R m st d lb lib fk lo B p g size items
    (link sp gp tp t0 t1 t2 dest a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  errdepth<=D -> 0<size<2^64 -> 0<=items<2^64 -> 2^64<=size*items -> 0<p<2^64 ->
  pre D ticks L R m st d lb lib fk reportlink sp tp fc lo B -> GzipRuntimePinA.pin img loc m tp ->
  handle m d lib p g -> gz_mode g=GZ_READ -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall h dx sx Rx u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 fr' fc' mf lib' ra,
    post D sp tp L R lb lib fk (errx d lib p g) lo m sx dx mf lib' fc' B Rx ->
    GzCallA.gz_bkeepA d dx lib (errx d lib p g) -> GzCallA.gz_lkeepA d dx lib lib' ->
    GzipReadRetryFactsA.fresh d dx -> handle mf dx lib' p h ->
    evtF img Rx (Q (GzipFreadRejectModelA.empty h,dx) sx Rx)
      (MS (mkR ra sp gp tp u0 u1 u2 (wz (p+120)) (wz (shadow_of (p+120))) v0 v1 v2 v3 v4 v5 v6 v7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr' (pc 0x158) fc' None mf (seg_rom img))) ->
  impl R (lift (GzipFreadRejectModelA.reject g) d) st Q
    (MS (mkR link sp gp tp t0 t1 t2 (wz (p+120)) (wz (shadow_of (p+120))) dest (wz size) (wz items) (wz p) a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0xf4) fc None m (seg_rom img)).
Proof.
  intros deep sw iw high ptr entry pin hand mode wf finish.
  pose proof entry as [(heap & _ & unique & _ & _ & sys & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & imgfp & _) & _) (_ & align & _ & _ & _ & _ & _ & low & budget & _)].
  destruct (GzipReadCallFrameA.status_fields m _ p g (proj1 (proj1 hand))) as (ranges & block & _ & cell & _).
  pose proof (CharNativeRepresentationA.footprint L R _ m d lb lib fk p g hand heap) as hfp.
  pose proof (GzRdOpsWalkKitP.rdk_ranges_err g ranges) as er.
  apply A_zallocA.implMDA_prefix. eapply GzipFreadRejectWalkA.route;try solve [eassumption|lia].
  - intros good. assert (normal:GzReadM.gz_serious g=false).
    { unfold GzReadM.gz_serious. destruct good as [zero|buf];rewrite zero || rewrite buf;reflexivity. }
    eapply GzipFreadRejectModelA.report;[exact normal|].
    apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply ImplAKit.implMDA_mono.
    { eapply (GzipReadRetryFactsA.outcome resv _ _ _ m lib p);first [exact hand|exact mode|exact wf|exact low|
        unfold ticks in budget;lia|exact unique|intros txt same;injection same as <-;vm_compute;lia|idtac].
      eapply GzipUngetcDiagnosticA.diagnose_literal with (addr:=AddrAS.d_gzread____str__1);
          first [exact pin|exact (proj1 (proj1 hand))|exact (proj2 hand)|exact (GzReadM.gz_rhinv_path g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))|
              apply wa_unsigned;lia|lia|reflexivity|solve [change (gz_s32 (-2));unfold gz_s32;lia]|discriminate|apply Z.leb_le;reflexivity|idtac].
        + unfold RoLitSA.gz_ro_lits. repeat first [left;reflexivity|right].
        + intros a hit. destruct (PublicWriteFrameA.w0_errx_blkA gd gi _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit)
            as (k & member & range).
          pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallA.to_ablockS k) heap
            ltac:(apply in_or_app;left;apply in_map,in_or_app;right;exact member)) as above.
          exact (Z.le_trans _ _ _ above (proj1 range)).
        + exact (GzipReadRetryInputA.restrict resv D ticks errdepth GzOpenS.GZERROR_TICKS L R m st d lb lib fk reportlink reportlink
            sp tp fc lo B ltac:(split;[unfold errdepth;lia|exact deep]) ltac:(unfold ticks,GzOpenS.GZERROR_TICKS;lia) eq_refl entry). }
    intros [h dx] sx Rx ms (raw & fresh & b & shape). cbn [fst snd] in *.
    destruct raw as (fr' & fc' & _ & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
      mf & lib' & -> & last & blocks & kept & rep & owned & _).
    replace (ret_pc reportlink) with reportlink by (apply bv_eq;vm_compute;reflexivity).
    assert (full:post D sp tp L R lb lib fk (errx d lib p g) lo m sx dx mf lib' fc' B Rx).
    { eapply CharErrorStateA.extend with (D:=D)(T:=ticks)(inner:=errdepth);first [exact entry|exact last|
         split;[unfold errdepth;lia|exact deep]|unfold errdepth;Z.div_mod_to_equations;lia|idtac].
      intros a hit. eapply PublicWriteFrameA.w0_errx_blkA;[exact (proj1 (proj1 hand))|apply GzWriteIdlePfA.gzwi_in_heap_app;exact (proj2 hand)|exact hit]. }
    assert (hand':handle mf dx lib' p h).
    { split;[split;[exact rep|]|exact owned]. subst h.
      destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & cp).
      split.
      - intros _. split;[apply GzReadFacts.rhinv_error_m;[exact rh|cbn;tauto]|]. destruct b;exact (conj wq (conj ui (conj wb cp))).
      - intro write;destruct b;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate. }
    eapply evtF_cut;[apply GzipFreadRejectWalkA.after_report;[|apply eq_refl]|].
    + eapply AFpZone.rng_fpk;[exact (proj1 (proj1 full))|exact imgfp|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
    + intros ms <-. eapply finish; eassumption.
  - intros nz np. assert (serious:GzReadM.gz_serious g=true).
    { unfold GzReadM.gz_serious. rewrite (proj2 (Z.eqb_neq _ _) nz),(proj2 (Z.eqb_neq _ _) np);reflexivity. }
    unfold GzipFreadRejectModelA.reject. rewrite serious.
    apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ d st Q _)).
    apply ImplAKit.implMDA_ret. eapply finish;first [exact hand|eapply unchanged;[unfold errdepth in deep;lia|exact entry]|idtac].
    + intros;now left.
    + intros b e k _ _ mapped; eapply bmapA_In;exact mapped.
    + intros b e found;now left.
Qed.
End ReadCall.

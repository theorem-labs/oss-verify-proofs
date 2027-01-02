(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcStoredModel GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA LibRepFullA GzRepsCA GzRdOpsKSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA GzRhinvCA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcNativeFiledA GzipUngetcStoredA
  GzipGetcReadTraceA GzipGetcCallerA GzipGetcIdleA SA_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzUngetcRunS GzReadM GzRdSFuel GzipUngetcTail GzipUngetcRetryModel GzBoundS GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzRdOpsP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA LayoutA ShadowA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzDpostMonoA GzReadSAW2 ZliftSKitA GzRdOpsKSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcBufferedFiledA GzipUngetcNestedSkipA GzipUngetcStoreA
  GzipUngetcSeekActionA GzipUngetcSeekRestA GzipUngetcLookActionA GzipUngetcRetryReturnA
  GzipGetcInvokeA GzipGetsFetchFrameA GzRdOpsNrLeafPfA GzipFetchLayoutA GzipFetchIndexedA GzipRuntimePinA GzipUngetcServiceSiteA GzUngetcWalkA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkSeekA SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AciLocaleSA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module C := GzCallInstSA.
Module W := GzReadSAW2.
Module Service := GzipUngetcServiceSiteA.
Module Seek := GzipUngetcSeekActionA.
Module Nested := GzipUngetcNestedSkipA.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipUngetcNativeFiledA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation pre := GzipGetcCallerA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation go := (Service.link Service.Retry).
Local Notation depth := Seek.depth.
Local Notation ticks := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation sf := GzRdSFuel.GZ_RD_SFUEL.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma zero_pre D L R m st d lb lib fk ra sp tp fc lo B :
  pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> pre resv D 0 L R m st d lb lib fk ra sp tp fc lo B.
Proof.
  intros [base (ptr & align & even & round & limit & locale & sched & first & bound & rest)].
  refine (conj base (conj ptr (conj align (conj even (conj round (conj limit (conj locale (conj sched (conj first (conj _ rest)))))))))).
  unfold GzRdOpsP.GZUNGETC_TICKS_W in bound;lia.
Qed.
Theorem finish F FB R d s m c la lib fc0 p g ch low s8 s9 s10 s11 Rx mm dx sx libx h fcx
  t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  GzipFetchIndexedA.specification resv Seek.child -> GzipFetchLayoutA.required (ac_L F) (win F FB) ->
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno(d_t d))) ->
  pre resv depth ticks (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc0 (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> gz_mode g=GZ_READ -> d_steps d<=65536 -> GzBoundS.gz_runU (d_steps d-1) g ->
  gz_pos h+gz_skip h<=gz_pos g+gz_skip g -> 0<=gz_skip h<2^63 -> GzipUngetcTail.space h -> GzipGetcInvokeA.conditions h ->
  GzBoundS.gz_bndU h -> W.rd_f2sA h dx -> d_alloc_n dx+ticks+7<2^31 ->
  0<p<2^64 -> -1<=ch<=256 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-192 -> p+248<=ac_s1 F-192 ->
  GzRdOpsNrLeafPfA.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfA.nrl_fpA R 192 (ac_s1 F) ->
  GzipGetsFetchFrameA.tracked depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 (wz(ac_s1 F)) thread R m d lib g Rx mm sx dx libx h ->
  pre resv depth ticks (ac_L F) Rx mm sx dx (ac_lb F++la) libx (win F FB) ret (wz(ac_s1 F)) thread fcx (ac_lo F) (ac_ab F) ->
  GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA mm thread -> handle mm dx libx p h ->
  rw_cells image mm (ac_s1 F + -192) (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11) -> rw_cells image mm (ac_s1 F + -112) [C8(wz(p+120))] -> rw_cells image mm (ac_s1 F + -128) [C8(wz(shadow_of p+15))] ->
  impl Rx (lift resv (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) dx) sx (File.returned F FB R d s m c p g ch s9 s10 s11)
    (MS (mkR go (wz(ac_s1 F + -192)) (wz(ac_gp F)) thread t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) (wz(V_A F)) (wz(p+72)) (wz(shadow_of p+9)) (wz ch) s8 s9 s10 s11 t3 t4 t5 t6)
      fr go fcx None mm (seg_rom image)).
Proof.
  intros native layout opened original old mode0 steps bounds reach amount space conditions bounded files budget ptr width top heap_stack apart geo foot
    history before pinned new slots saved_error saved_shadow.
  pose proof history as [(otherfc & recorded) (blocks & listed & self & members & counter)].
  pose proof (proj2 before) as (_ & _ & _ & frm & _).
  assert (outer:post depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (fp d lib p g) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact (conj (proj1 recorded) (conj frm (proj2 (proj2 recorded))))|].
    intros a [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (kept:GzCallA.gz_bkeepA d dx lib (fp d lib p g)).
  { intros b e named;destruct (blocks b e named) as [same|changed];[now left|right].
    intros k found key a inside;destruct (changed k found key a inside) as [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  pose proof (proj1 outer) as (growth & valid & whole & _);rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -192)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -192) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfA.nrl_fpA Rx 192 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 original) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 ptr) outer new) as (hblock & area & skip_cell).
  destruct (Z.eq_dec (gz_skip h) 0) as [zero|pending].
  2: {
    pose proof (zero_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before) as current0.
    pose proof (zero_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ original) as original0.
    apply SA_A37_proof.implMDA_prefix37. eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=gz_skip h);
      [exact (proj1 ptr)|lia|exact valid|exact (proj1 foot1)|exact hblock|exact area|exact skip_cell|intros;lia|].
    intros _. apply ExecF.evtF_done.
    eapply (Nested.enter resv F FB la R s m d c lib g fc0 p ch low s8 s9 s10 s11 Rx mm sx dx libx h fcx go);
      try solve [eassumption|exact eq_refl|exact (proj1 space)|exact (proj1 (proj2 space))|lia].
  }
  rewrite zero in skip_cell. destruct (Z_lt_dec ch 0) as [negative|nonnegative].
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0
      (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) (-1,h) dx sx _ _).
    { intros;unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp;rewrite zero,Z.eqb_refl;unfold GzUngetcRunS.ug_tail;cbn;now rewrite (proj2 (Z.ltb_lt _ _) negative). }
    eapply GzipUngetcRetryReturnA.reject;[lia|exact (proj1 ptr)|exact top|exact valid|exact below|exact geo|exact foot1|exact hblock|exact area|exact skip_cell|exact slots|].
    intros b1 b2;apply ExecF.evtF_done. exists la,lib,libx,mm,fcx,fr,ret,t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,(wz ch).
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|]. split;[exact old|].
    split;[lia|]. split;[now rewrite mode0,(proj1 space)|]. exact (conj new (conj listed outer)).
  - assert (ch_nonnegative:0<=ch) by lia.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0
      (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcRetryModel.after_clear;assumption. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) ch_nonnegative).
    eapply GzipUngetcRetryReturnA.buffered;[lia|exact (proj1 ptr)|exact valid|exact (proj1 foot1)|exact hblock|exact area|exact skip_cell|].
    pose proof (proj1 (proj2 (proj1 new)) (proj1 space)) as (rh & wide_read & ui & wb & copy).
    assert (hinv:GzRdOpsKSA.rdo_hpreKA h).
    { split;[exact rh|]. split;[exact (GzRdWBridge.gz_rdW_of_oi h wide_read ui wb)|].
      split;[exact (GzipGetcInvokeA.msgok mm dx libx p h new)|]. exact (conj copy (conj (proj1 conditions) (conj (proj2 conditions) bounded))). }
    assert (all_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) h ((ac_lb F++la)++libx)).
    { destruct (proj2 new) as (ids & all & separate);split;[exact ids|];split;[|exact separate].
      intros b member;destruct (all b member) as (k & at_k & in_lib);exists k;split;[exact at_k|apply in_or_app;now right]. }
    pose proof (GzipUngetcStoreA.push resv depth (ac_L F) Rx mm sx dx (ac_lb F++la) libx
      (win F FB) (ac_lo F) (ac_ab F) h ch p low ret (wz(ac_s1 F)) (wz(ac_gp F)) thread (wz(ac_sp F)) (wz(ac_s1 F))
      (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11 (Service.link Service.Retry) t0 t1 t2 (wz ch) (wz 0) a1 a2 a3 a4 a5 a6 a7
      (wz(p+112)) (wz(p+72)) (wz(Z.shiftr p 3+SHB+9)) (wz ch) s8 (wz(Z.shiftr p 3+SHB+14)) s10 s11 t3 t4 t5 fr fcx
      ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) (proj1 ptr) ltac:(lia) before (proj1 (proj1 new)) all_heap hinv space
      ltac:(rewrite spword;exact slots) ltac:(rewrite spword;exact saved_error)) as run.
    rewrite spword in run;unfold GzipBufferedUngetc.result in run;rewrite (proj2 (Z.ltb_ge ch 0) ch_nonnegative) in run.
    eapply ExecF.evtF_mono;[exact run|].
    intros result (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & final & -> & put & _ & now & _).
    eapply (GzipUngetcBufferedFiledA.returned resv depth ticks ticks F FB R Rx m mm final s sx d dx c la lib libx fc0 fcx p g h ch);
      try eassumption;unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia.
Qed.
End Return.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcStoredModel GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU LibRepFullA GzRepsCAU GzRdOpsKSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcNativeFiledAU GzipUngetcStoredAU
  GzipGetcReadTraceAU GzipGetcCallerAU GzipGetcIdleAU SAU_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzUngetcRunS GzReadM GzRdSFuel GzipUngetcTail GzipUngetcRetryModel GzBoundS GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzRdOpsP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU LayoutA ShadowA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzDpostMonoAU GzReadSAUW2 ZliftSKitA GzRdOpsKSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedFiledAU GzipUngetcNestedSkipAU GzipUngetcStoreAU
  GzipUngetcSeekActionAU GzipUngetcSeekRestAU GzipUngetcLookActionAU GzipUngetcRetryReturnAU
  GzipGetcInvokeAU GzipGetsFetchFrameAU GzRdOpsNrLeafPfAU GzipFetchLayoutAU GzipFetchIndexedAU GzipRuntimePinAU DriverAstrUngetcServiceSiteAU GzipUngetcRoomReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipLayoutEntryAU BufferContractAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AciLocaleSAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module C := GzCallInstSAU.
Module W := GzReadSAUW2.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Seek := GzipUngetcSeekActionAU.
Module Nested := GzipUngetcNestedSkipAU.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipUngetcNativeFiledAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation go := (Service.link Service.Retry).
Local Notation depth := Seek.depth.
Local Notation ticks := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation sf := GzRdSFuel.GZ_RD_SFUEL.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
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
Theorem finish F FB R d s m c la lib fc0 p g ch low s8 s9 s10  Rx mm dx sx libx h fcx
  t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  GzipSkipLayoutEntryAU.indexed resv Seek.child -> GzipFetchLayoutAU.required (ac_L F) (win F FB) ->
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno(d_t d))) ->
  pre resv depth ticks (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc0 (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> gz_mode g=GZ_READ -> d_steps d<=65536 -> GzBoundS.gz_runU (d_steps d-1) g ->
  gz_pos h+gz_skip h<=gz_pos g+gz_skip g -> 0<=gz_skip h<2^63 -> GzipUngetcTail.space h -> GzipGetcInvokeAU.conditions h ->
  GzBoundS.gz_bndU h -> W.rd_f2sA h dx -> d_alloc_n dx+ticks+7<2^31 ->
  0<p<2^64 -> -1<=ch<=256 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  GzipGetsFetchFrameAU.tracked depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 (wz(ac_s1 F)) thread R m d lib g Rx mm sx dx libx h ->
  pre resv depth ticks (ac_L F) Rx mm sx dx (ac_lb F++la) libx (win F FB) ret (wz(ac_s1 F)) thread fcx (ac_lo F) (ac_ab F) ->
  GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU mm thread -> handle mm dx libx p h ->
  rw_cells image mm (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))) -> 
  impl Rx (lift resv (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) dx) sx (File.returned F FB R d s m c p g ch s9 s10 )
    (MS (mkR go (wz(ac_s1 F + -64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
      fr go fcx None mm (seg_rom image)).
Proof.
  intros native layout opened original old mode0 steps bounds reach amount space conditions bounded files budget ptr width top heap_stack apart geo foot
    history before pinned new slots .
  pose proof history as [(otherfc & recorded) (blocks & listed & self & members & counter)].
  pose proof (proj2 before) as (_ & _ & _ & frm & _).
  assert (outer:post depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (fp d lib p g) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact (conj (proj1 recorded) (conj frm (proj2 (proj2 recorded))))|].
    intros a [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (kept:GzCallAU.gz_bkeepA d dx lib (fp d lib p g)).
  { intros b e named;destruct (blocks b e named) as [same|changed];[now left|right].
    intros k found key a inside;destruct (changed k found key a inside) as [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  pose proof (proj1 outer) as (growth & valid & whole & _);rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -64)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -64) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 original) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 ptr) outer new) as (hblock & area & skip_cell).
  destruct (Z.eq_dec (gz_skip h) 0) as [zero|pending].
  2: {
    pose proof (proj1 (proj2 (proj1 new)) (proj1 space)) as (read & wq & ui & wb & _).
    assert (input:GzReadSkipW.INVW h) by exact (conj (conj read (GzipGetcInvokeAU.msgok mm dx libx p h new)) (conj wb (conj wq ui))).
    eapply (GzipUngetcSeekRestAU.bind resv Rx fuel (sf h) ch h dx sx (Nested.returned resv F FB la R m d lib p g ch low s8 s9 s10));
      [exact (proj1 (proj2 files))|exact input|lia| |].
    - apply BufferContractAU.implMDA_prefix37. eapply GzipUngetcRetryReturnAU.pending with (skipped:=gz_skip h);
        [exact (proj1 ptr)|lia|exact valid|exact (proj1 foot1)|exact hblock|exact area|exact skip_cell|].
      intros b1 b2;apply ExecF.evtF_done.
      eapply (Nested.run resv F FB la R m s d lib g fc0 Rx mm sx dx libx h fcx p ch low s8 s9 s10 (sf h));
        try solve [eassumption|exact (proj1 space)|exact (proj1 (proj2 space))|lia].
      exact (proj1 (proj1 (proj2 (proj1 old)) mode0)).
    - intros [code v] dy sy Ry my state.
      eapply (Nested.finish resv F FB la R m s d c lib g fc0 p ch low s8 s9 s10 code v dy sy Ry my);eassumption.
  }
  rewrite zero in skip_cell. destruct (Z_lt_dec ch 0) as [negative|nonnegative].
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0
      (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) (-1,h) dx sx _ _).
    { intros;unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp;rewrite zero,Z.eqb_refl;unfold GzUngetcRunS.ug_tail;cbn;now rewrite (proj2 (Z.ltb_lt _ _) negative). }
    eapply GzipUngetcRetryReturnAU.reject;[lia|exact (proj1 ptr)|exact top|exact valid|exact below|exact geo|exact foot1|exact hblock|exact area|exact skip_cell|exact slots|].
    intros b1 b2;apply ExecF.evtF_done. exists la,lib,libx,mm,fcx,fr,ret,t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|]. split;[exact old|].
    split;[lia|]. split;[now rewrite mode0,(proj1 space)|]. exact (conj new (conj listed outer)).
  - assert (ch_nonnegative:0<=ch) by lia.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0
      (GzUngetcRunS.ug_after_ac (sf h) fuel ch h) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcRetryModel.after_clear;assumption. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) ch_nonnegative).
    eapply GzipUngetcRetryReturnAU.buffered;[lia|exact (proj1 ptr)|exact valid|exact (proj1 foot1)|exact hblock|exact area|exact skip_cell|].
    intros y1 y2.
    eapply (GzipUngetcStoreAU.push resv depth F FB Rx dx sx mm la libx h p ch low);
      try solve [eassumption|lia].
    intros final i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 now put.
    eapply (GzipUngetcBufferedFiledAU.returned resv depth ticks ticks F FB R Rx m mm final s sx d dx c la lib libx fc0 fcx p g h ch);
      try eassumption;unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia.
Qed.
End Return.

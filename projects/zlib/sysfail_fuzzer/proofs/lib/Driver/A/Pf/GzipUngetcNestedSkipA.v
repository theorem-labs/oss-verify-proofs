(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem ZBridge Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS ZHooksS GzipUngetcStoredModel GzipBufferedUngetc GzipUngetcOperation
  GzReadM GzBoundS GzGrowS_proof GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcStoreA GzipUngetcStoredA GzipReadRetryReportA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRdOpsKSA GzDpostMonoA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA ZliftSKitA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSeekReturnA GzipUngetcNativeFiledA GzipUngetcSeekActionA
  GzipUngetcServiceSiteA GzipGetsNativeFetchA GzipUngetcLookCallA GzipGetcReadTraceA GzipSkipCallStateA GzipUngetcSkipInvokeA GzSkipWalkA GzipUngetcSkipSetupA SA_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzStackDepthsSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
Module Seek := GzipUngetcSeekActionA.
Module File := GzipUngetcNativeFiledA.
Module Service := GzipUngetcServiceSiteA.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Module W := GzSkipWalkA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation fp_of d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsFetchFrameA GzipGetsSkipTraceA GzipRuntimePinA GzipUngetcBufferedFiledA GzipGetcCallerA GzipUngetcChainA GzipGetcIdleA GzipUngetcNestedFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
Module H := GzipGetsFetchFrameA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pin m := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m thread).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation top F := (wz(ac_s1 F)).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation regs F FB p ch s8 s9 s10 s11 := [C8 s11;C8 s10;C8 s9;C8 s8;C8(wz ch);C8(wz p);C8(wz(FB+224));C8(wz(V_A F));
  C8(wz(shadow_of FB));C8(wz FB);C8(top F);C8(wz(ac_sp F));C8 ret].
Local Notation spill F FB p ch low s8 s9 s10 s11 := (GzSkipWalkA.gua_spillA (GzipUngetcSkipSetupA.slot low 0) p (wz ch)++regs F FB p ch s8 s9 s10 s11).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzUngetcCutsA GzipUngetcSeekRestA SA_A37_proof.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (U.post C.gzc_glob_shzA).
Local Notation pre := (GzipGetcCallerA.pre resv).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation track F FB la R0 m0 d0 lib0 p g0 R m s d lib h :=
  (H.tracked Seek.depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 (top F) thread R0 m0 d0 lib0 g0 R m s d lib h).
Theorem finish F FB la R0 st0 m0 (d0:DS) c lib0 g0 fc0 p ch low s8 s9 s10 s11 R start s d lib g fc code h dx sx Rx last :
  M.MemInvAo lr hp AI (arm_ctxA F FB) R0 d0 st0 m0 c la lib0 (wz(zt_errno(d_t d0))) -> handle m0 d0 lib0 p g0 -> gz_mode g0=GZ_READ ->
  pre Seek.depth 0 (ac_L F) R0 m0 st0 d0 (ac_lb F++la) lib0 (win F FB) ret (top F) thread fc0 (ac_lo F) (ac_ab F) ->
  d_steps d0<=65536 -> GzBoundS.gz_runU (d_steps d0-1) g0 -> gz_pos g+gz_skip g<=gz_pos g0+gz_skip g0 ->
  0<p<2^64 -> -1<=ch<=256 -> 0<=ac_s1 F<2^64 -> d_alloc_n d+GzRdOpsP.GZUNGETC_TICKS_W+7<2^31 ->
  track F FB la R0 m0 d0 lib0 p g0 R start s d lib g -> pre Seek.depth 0 (ac_L F) R start s d (ac_lb F++la) lib (win F FB) ret (top F) thread fc (ac_lo F) (ac_ab F) ->
  handle start d lib p g -> pin start -> rw_cells image start (ac_s1 F + -192) (spill F FB p ch low s8 s9 s10 s11) ->
  GzipGetsSkipTraceA.result d g dx h -> (code=0 -> GzipUngetcTail.space h) ->
  GzipUngetcSkipInvokeA.returned Seek.child (ac_s1 F) (wz(ac_gp F)) (wz 0) (wz 0) (ac_L F) R (ac_lb F++la) lib (win F FB) (ac_lo F) (ac_ab F) p
    (spill F FB p ch low s8 s9 s10 s11) start d g ((code,h),dx) sx Rx last ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rx (lift (GzUngetcRunS.ug_tail ch (code,h)) dx) sx (File.returned_at Seek.depth F FB R0 d0 st0 m0 c p g0 ch s9 s10 s11) last.
Proof.
  intros opened old mode0 original steps bounds reach ptr range limit budget history parent hand pin0 slots allocation has_space
    (libx & ((inner & listed & maps & footprint & schedule & config & alloc) & rep & (ids & owned & unique) &
    invariant & lowpos & highpos & files & middle & gzblock & gzfoot & locale & ticks) & pc).
  assert (cases:(0<=ch /\ code=0) \/ (ch<0 \/ code=(-1))).
  { unfold GzipUngetcSkipInvokeA.pc_result in pc. destruct (code=?0) eqn:test.
    - apply Z.eqb_eq in test;destruct (Z_lt_dec ch 0);intuition lia.
    - right;right;exact (proj1 pc). }
  destruct invariant as (rh & (wb & wq & ui) & msg & copy & eof & stationary0 & _).
  assert (new:handle (ms_mem last) dx libx p h).
  { apply (GzipGetcReadTraceA.returned_handle dx libx (ms_mem last) p [] h);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (owned b hit) as (k & mapped & _).
    exists k;split;[exact mapped|now apply LibBlkMapA.bmapA_In in mapped]. }
  assert (weak:post Seek.child (wz(ac_s1 F-192)) thread (ac_L F) R (ac_lb F++la) lib (ac_fk(arm_ctxA F FB))
      (fun a=>fp_of d lib p g a \/ False) (ac_lo F) start sx dx (ms_mem last) libx (ms_fcsr last) (ac_ab F) Rx).
  { rewrite Z.max_l in inner by (unfold Seek.child,Seek.depth,GzStackDepthsSA.GZERROR_STACK_SA,ARM_STACK_A,SA_DS_FRAME;lia).
    destruct inner as [(a & b & v & k & e0 & f & j & i & x & l & cap & rt & [glob newpin] & rest) meta].
    split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e0 (conj f (conj j (conj i
      (conj x (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  lazymatch type of slots with rw_cells _ _ _ ?cells =>
    pose proof (GzipUngetcLookCallA.frame resv 192 Seek.depth Seek.child 0 (ac_L F) R Rx start s d (ac_lb F++la) lib
      (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) p g sx dx (ms_mem last) libx (ms_fcsr last) cells) as restore end.
  rewrite spword in restore. destruct (restore ltac:(lia) eq_refl ltac:(unfold Seek.child,Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia)
    eq_refl eq_refl parent hand slots weak) as [_ outer].
  destruct allocation as (fresh & survived & same_self & members & post_low & high & stationary & counter).
  pose proof (H.after_read Seek.depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 ret (top F) thread resv
    0 R0 m0 st0 d0 lib0 g0 fc0 original ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia)
    0 R start s d lib g ret fc Rx (ms_mem last) sx dx libx h (ms_fcsr last) history parent (proj2 hand) (proj2 new) outer listed fresh survived same_self members (proj1 counter)) as joined.
  pose proof joined as [(somefc & recorded) (prior_blocks & prior_list & same & carries & count)].
  assert (total:post Seek.depth (top F) thread (ac_L F) R0 (ac_lb F++la) lib0 (win F FB)
      (fp_of d0 lib0 p g0) (ac_lo F) m0 sx dx (ms_mem last) libx (ms_fcsr last) (ac_ab F) Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|
      exact (conj (proj1 recorded) (conj (proj1 (proj2 outer)) (proj2 (proj2 recorded))))|].
    intros a [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (kept:GzCallA.gz_bkeepA d0 dx lib0 (fp_of d0 lib0 p g0)).
  { intros b e named;destruct (prior_blocks b e named) as [sameentry|changed];[now left|right].
    intros k found key a inside;destruct (changed k found key a inside) as [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  destruct cases as [[nonnegative successful]|reject].
  { assert (space:GzipUngetcTail.space h) by exact (has_space successful).
    subst code.
    assert (with_io:post Seek.depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (ac_fk(arm_ctxA F FB))
      (fun a=>fp_of d lib p g a \/ GzReadP.in_buf AddrAS.d_sc_io 0 a) (ac_lo F) start sx dx (ms_mem last) libx (ms_fcsr last) (ac_ab F) Rx).
    { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|intros;now left]. }
    pose proof (proj1 (GzipReadRetryReportA.next_budget resv Seek.depth 0 GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx start
      (ms_mem last) s sx d dx (ac_lb F++la) lib libx (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) fc (ms_fcsr last) (ac_lo F)
      (ac_ab F) p g 0 ret eq_refl ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(lia) parent pin0 hand with_io
      schedule config (proj1 counter) ltac:(lia))) as before.
    assert (bounded:GzBoundS.gz_bndU h).
    { pose proof (proj1 (proj2 (proj1 old)) mode0) as (prior & _). pose proof space as (_ & _ & room).
      eapply (GzipUngetcStoredModel.bounded (d_steps d0) g0 h);try eassumption;lia. }
    assert (hinv:GzRdOpsKSA.rdo_hpreKA h).
    { exact (conj rh (conj (conj wb (conj wq ui)) (conj msg (conj copy (conj eof (conj stationary0 bounded)))))). }
    assert (all_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) h ((ac_lb F++la)++libx)).
    { destruct (proj2 new) as (idsx & all & apart). split;[exact idsx|];split;[|exact apart].
      intros b member. destruct (all b member) as (k & at_k & in_lib);exists k;split;[exact at_k|apply in_or_app;now right]. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (0,h)) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcTail.outcome;assumption. }
    eapply GzipUngetcSeekReturnA.buffered with (ch:=ch)(p:=p)(top:=ac_s1 F)(lo:=ac_lo F);[lia|exact limit|exact middle|exact pc|].
    intros link t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 fr saved0 spill0.
    pose proof (GzipUngetcStoreA.push resv Seek.depth (ac_L F) Rx (ms_mem last) sx dx (ac_lb F++la) libx
      (ac_fk(arm_ctxA F FB)) (ac_lo F) (ac_ab F) h ch p _
      ret (wz (ac_s1 F)) (wz (ac_gp F)) thread (wz (ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F))
      (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11 link t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11
      t3 t4 t5 fr (ms_fcsr last) ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) (proj1 ptr) ltac:(lia) before
      rep all_heap hinv space ltac:(rewrite spword;exact saved0) ltac:(rewrite spword;exact spill0)) as physical.
    rewrite spword in physical.
    unfold GzipBufferedUngetc.result in physical |- *;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative) in physical |- *.
    set (out:=GzipBufferedUngetc.pushed ch h) in *. eapply ExecF.evtF_mono;[exact physical|].
    intros result (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & final & -> & put & _ & now & _).
    eapply (GzipUngetcBufferedFiledA.returned resv Seek.depth 0 GzRdOpsP.GZUNGETC_TICKS_W F FB R0 Rx m0 (ms_mem last) final st0 sx d0 dx c la lib0 libx fc0 (ms_fcsr last) p g0 h ch);
      try eassumption;unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia. }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (code,h)) (-1,h) dx sx _ _).
  { unfold GzUngetcRunS.ug_tail;cbn [fst snd];destruct reject as [neg| ->];
      [rewrite (proj2 (Z.ltb_lt _ _) neg);destruct (code=?-1);reflexivity|rewrite Z.eqb_refl;reflexivity]. }
  eapply GzipUngetcSeekReturnA.reject;[exact range|exact reject|exact limit|reflexivity|exact middle|exact pc|].
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr. apply ExecF.evtF_done.
  exists la,lib0,libx,(ms_mem last),(ms_fcsr last),fr,ret,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact old|]. split;[lia|]. split;[rewrite mode0;exact (proj1 rh)|].
  exact (conj new (conj prior_list total)).
Qed.

Theorem enter F FB la R0 st0 m0 (d0:DS) c lib0 g0 fc0 p ch low s8 s9 s10 s11 R m s d lib g fc link
  t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u7 u8 u10 u11 t3 t4 t5 t6 fr :
  GzipFetchIndexedA.specification resv Seek.child -> GzipFetchLayoutA.required (ac_L F) (win F FB) -> bv_unsigned link mod 2=0 ->
  M.MemInvAo lr hp AI (arm_ctxA F FB) R0 d0 st0 m0 c la lib0 (wz(zt_errno(d_t d0))) -> handle m0 d0 lib0 p g0 -> gz_mode g0=GZ_READ ->
  pre Seek.depth 0 (ac_L F) R0 m0 st0 d0 (ac_lb F++la) lib0 (win F FB) ret (top F) thread fc0 (ac_lo F) (ac_ab F) ->
  d_steps d0<=65536 -> GzBoundS.gz_runU (d_steps d0-1) g0 -> gz_pos g+gz_skip g<=gz_pos g0+gz_skip g0 ->
  0<p<2^64 -> -1<=ch<=256 -> 0<=ac_s1 F<2^64 -> d_alloc_n d+GzRdOpsP.GZUNGETC_TICKS_W+7<2^31 ->
  track F FB la R0 m0 d0 lib0 p g0 R m s d lib g -> pre Seek.depth 0 (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (top F) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> pin m -> GzBoundS.gz_bndU g -> GzipGetcInvokeA.conditions g -> GzReadSAW2.rd_f2sA g d -> gz_mode g=GZ_READ ->
  0<gz_size g -> 0<gz_skip g -> gz_blkA m p -> gz_fpA R p -> mem_inv image m -> stk image m (ac_lo F) (ac_s1 F + -192) ->
  GzRdOpsNrLeafPfA.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfA.nrl_fpA R 192 (ac_s1 F) ->
  rw_cells image m (ac_s1 F + -192) (CB 88 low::regs F FB p ch s8 s9 s10 s11) ->
  rw_cells image m (ac_s1 F + -112) [C8(wz(p+120))] -> rw_cells image m (ac_s1 F + -128) [C8(wz(shadow_of p+15))] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift (GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch g) d) s
    (File.returned_at Seek.depth F FB R0 d0 st0 m0 c p g0 ch s9 s10 s11)
    (MS (mkR link (wz(ac_s1 F + -192)) (wz(ac_gp F)) thread t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz(Z.shiftr p 3)) (wz(p+112)) (wz(p+72)) (wz(shadow_of p+9)) u7 u8 (wz(shadow_of p+14)) u10 u11 t3 t4 t5 t6)
      fr (wz GzUngetcCutsA.GZUA_SKIP_SETUP) fc None m (seg_rom image)).
Proof.
  intros fetch layout even opened old old_mode original steps bounds reach ptr range limit budget history parent hand pinned bounded conditions files mode size pending block area valid short geometry region slots error shadow.
  assert (word:bv_unsigned (top F)=ac_s1 F) by (apply unsigned_lit;lia).
  apply SA_A37_proof.implMDA_prefix37. eapply (GzipUngetcSkipSetupA.run _ R (ac_s1 F) (ac_lo F) p m low
    ret (wz(ac_sp F)) (top F) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11);
    try solve [eassumption|exact (proj1 ptr)].
  intros start b0 b1 b2 changed writes shape middle.
  pose proof (GzipUngetcNestedFrameA.header resv Seek.depth 0 0 R0 m0 st0 d0 (ac_lb F++la) lib0 (win F FB) (ac_L F) ret (top F) thread fc0 (ac_lo F) (ac_ab F) p g0 R m s d lib g fc start (spill F FB p ch low s8 s9 s10 s11)) as restore.
  cbv zeta in restore;rewrite word in restore.
  destruct (restore ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) original history parent pinned hand block area eq_refl changed writes middle) as (joined & before & pin1 & live & ready).
  pose proof (proj1 (proj2 (proj1 live)) mode) as (rhi & wq & ui & wb & copy).
  pose proof (GzipGetcInvokeA.msgok start d lib p g live) as msg.
  assert (input:GzReadSkipW.INVW g) by exact (conj (conj rhi msg) (conj wb (conj wq ui))).
  pose proof (proj1 (proj2 files)) as wf. pose proof (proj2 before) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & [old_entries unique] & _).
  set (physical:=GzipUngetcSkipInvokeA.returned Seek.child (ac_s1 F) (wz(ac_gp F)) (wz 0) (wz 0) (ac_L F) R (ac_lb F++la) lib (win F FB) (ac_lo F) (ac_ab F) p
    (spill F FB p ch low s8 s9 s10 s11) start d g).
  set (with_space:=fun '((code,h),dx) sx Rx last=>(code=0 -> GzipUngetcTail.space h) /\ physical ((code,h),dx) sx Rx last).
  apply ExecF.evtF_done.
  eapply (GzipUngetcSeekRestA.bind resv R GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) ch g d s
    (fun '((code,h),dx) sx Rx last=>GzipGetsSkipTraceA.result d g dx h /\ with_space ((code,h),dx) sx Rx last));[exact wf|exact input|lia| |].
  - eapply (GzipGetsSkipTraceA.observe resv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) R start d lib p g s _ with_space).
    + exact bounded.
    + exact nonnegative.
    + unfold GzRdOpsP.GZUNGETC_TICKS_W in budget;lia.
    + exact old_entries.
    + exact unique.
    + exact live.
    + exact mode.
    + pose proof (GzReadM.gz_rhinv_want g rhi);lia.
    + exact (proj2 conditions).
    + exact files.
    + unfold with_space. eapply (Seek.observe_space resv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) R d g s _ physical);[exact input|exact wf|exact pending|exact size|].
    eapply (GzipUngetcLayoutInvokeA.run_from resv Seek.depth Seek.child p (ac_s1 F) (ac_lo F) (ac_ab F) g d s (ac_L F) R
      (ac_lb F++la) lib (win F FB) start (wz 0) (wz 0) ret link (wz(ac_gp F)) t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      (spill F FB p ch low s8 s9 s10 s11));try solve [eassumption|exact eq_refl|unfold GzRdOpsP.GZUNGETC_TICKS_W,Seek.child,Seek.depth,GzStackDepthsSA.GZERROR_STACK_SA,ARM_STACK_A,SA_DS_FRAME in *;lia].
  - intros [code h] dx sx Rx last (trace & space & exit).
    eapply (finish F FB la R0 st0 m0 d0 c lib0 g0 fc0 p ch low s8 s9 s10 s11 R start s d lib g fc code h dx sx Rx last);
      try eassumption;exact (proj1 middle).
Qed.
End Driver.

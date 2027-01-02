(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState Walk FP RunConst ZBridge Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU GzipGetcCallerAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS GzBoundS GzRdSFuel GzReadM GzRunFacts GzStateBlkA LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadSkipW GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAUW2 GzReadSAUW2C GzWriteSAU GzRepsCAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeSkipAU GzipGetsNativeFetchAU DriverAstrUngetcServiceSiteAU
  GzipRuntimePinAU GzipGetcIdleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame ZBridge.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Native := GzipGetsNativeSkipAU.
Module C := GzCallInstSAU.
Module W := GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGrowS_proof.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation go := (Service.link Service.Seek).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation program := gzgets_siteP_prefix.skl.
Local Notation time := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation slot_saves F FB low := (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (Qtop F)
  (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcSkipRoom GzipUngetcTail GzipUngetcSeekModel GzipUngetcStoredModel GzipGetsSkipResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipUngetcChainAU GzipUngetcSeekActionAU.
Module Frame := GzipGetsFetchFrameAU.
Module Seek := GzipUngetcSeekActionAU.
Local Notation depth := Seek.depth.
Local Notation child := Seek.child.
Local Notation fp_of d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcNativeFiledAU GzipUngetcStoreAU GzipUngetcSeekReturnAU GzipUngetcBufferedFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module File := GzipUngetcNativeFiledAU.
Section Native.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (GzipGetcCallerAU.pre resv).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation track F FB la R0 m0 d0 lib0 p g0 R m s d lib h :=
  (Frame.tracked depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 (Qtop F) thread R0 m0 d0 lib0 g0 R m s d lib h).

Definition returned F FB la R0 m0 d0 lib0 p g0 ch low s8 s9 s10 (result:(Z*gzst)*DS) sy Ry ms :=
  let '((code,v),dy):=result in
  exists liby t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fcy mf,
    ms=MS (mkR go (wz(ac_s1 F-64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120))
      (wz code) a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz(shadow_of p+15))
      (wz ch) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6) fr go fcy None mf (seg_rom psegsAUS) /\
    track F FB la R0 m0 d0 lib0 p g0 Ry mf sy dy liby v /\
    pre depth time (ac_L F) Ry mf sy dy (ac_lb F++la) liby (win F FB) ret (Qtop F) thread fcy (ac_lo F) (ac_ab F) /\
    handle mf dy liby p v /\ rw_cells psegsAUS mf (ac_s1 F + -64) (slot_saves F FB low) /\
    gz_mode v=GZ_READ /\ (code=(-1) \/ code=0) /\
    (code=0 -> GzipUngetcTail.space v /\ GzipGetcInvokeAU.conditions v /\ GzBoundS.gz_bndU v).

Theorem run F FB la R0 m0 st0 (d0:DS) lib0 g0 fc0 R m st (d:DS) lib h fc p ch low s8 s9 s10 turns
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  GzipSkipLayoutEntryAU.indexed resv child -> GzipFetchLayoutAU.required (ac_L F) (win F FB) -> 0<p<2^64 -> bv_unsigned (Qtop F)=ac_s1 F ->
  pre depth time (ac_L F) R0 m0 st0 d0 (ac_lb F++la) lib0 (win F FB) ret (Qtop F) thread fc0 (ac_lo F) (ac_ab F) ->
  GzReadM.gz_rhinv g0 -> d_steps d0<=65536 -> GzBoundS.gz_runU (d_steps d0-1) g0 ->
  gz_pos h+gz_skip h<=gz_pos g0+gz_skip g0 ->
  track F FB la R0 m0 d0 lib0 p g0 R m st d lib h ->
  pre depth time (ac_L F) R m st d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread -> handle m d lib p h ->
  mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (slot_saves F FB low) ->
  gz_mode h=GZ_READ -> 0<gz_size h -> 0<gz_skip h -> GzipGetcInvokeAU.conditions h -> W.rd_f2sA h d ->
  GzBoundS.gz_bndU h -> d_alloc_n d+time+7<2^31 -> (sf h<=turns)%nat ->
  impl R (lift (program fuel turns h) d) st (returned F FB la R0 m0 d0 lib0 p g0 ch low s8 s9 s10)
    (MS (mkR go (wz(ac_s1 F-64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120))
      (wz p) a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p)
      (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom psegsAUS)).
Proof.
  intros native layout ptr word initial original_read steps original_bound old_position history parent pin hand valid lower saved mode capacity pending conditions files bounded budget enough.
  pose proof (GzipGetcInvokeAU.msgok m d lib p h hand) as msg.
  destruct (proj1 (proj2 (proj1 hand)) mode) as (read & wq & ui & wb & copy).
  assert (input:GzReadSkipW.INVW h) by exact (conj (conj read msg) (conj wb (conj wq ui))).
  pose proof (proj1 (proj2 files)) as wf.
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & nonnegative & _)].
  pose proof bounded as [low_h high]. change (ac_s1 F + -64) with (ac_s1 F-64) in lower |- *.
  rewrite <-word in lower |- *. eapply (GzipSkipLayoutEntryAU.call_from resv 64 ltac:(lia) eq_refl go eq_refl depth time child (ac_L F) R m st d (ac_lb F++la)
    lib (win F FB) ret (Qtop F) (wz(ac_gp F)) thread fc (ac_lo F) (ac_ab F) p h fuel turns).
  - exact native.
  - exact layout.
  - unfold Seek.child,Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia.
  - unfold GzReadSAUW2C.GZSKIP_TICKS_WAU,time;lia.
  - exact parent.
  - exact valid.
  - exact lower.
  - exact pin.
  - exact hand.
  - exact ptr.
  - exact mode.
  - exact pending.
  - exact conditions.
  - exact low_h.
  - unfold GzBoundS.GZ_STEP;lia.
  - exact files.
  - lia.
  - exact enough.
  - intros code v gh es dy sy Ry i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fry fcy mf liby
      execution log relation events cost tick fresh survivors outcome count sch cfg clock child_post maps fixed files_v live.
    rewrite word in child_post |- *.
    destruct (Seek.frame resv F FB R Ry d st m la lib ret fc p h sy dy mf liby fcy (slot_saves F FB low) parent hand eq_refl word saved child_post)
      as [restored local].
    pose proof relation as (final_inv & order & self);cbn [snd] in final_inv,order,self.
    pose proof (GzipGetsSkipResult.tick_bound h code v) as cost_limit.
    assert (range:d_alloc_n d<=d_alloc_n dy<=d_alloc_n d+7) by lia.
    assert (members:forall b,In b (gz_blks v) -> In b (gz_blks h) \/ d_alloc_n d<=Z.of_N b).
    { intros b hit. pose proof (Permutation_in b order hit) as kept. destruct (GzRunFacts.gz_kept_incl es (gz_blks h) b kept) as [prior|born];
        [now left|right]. eapply GzLiftSeqP.gzl_granted_ge;[exact events|exact nonnegative|unfold time,GzRdOpsP.GZUNGETC_TICKS_W in *;lia|exact born]. }
    pose proof (proj1 local) as (_ & _ & _ & _ & _ & heap_tables & _).
    pose proof (Frame.kept depth time R (ac_L F) m st d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F)
      resv p h dy liby v parent hand heap_tables (proj2 live) self fresh survivors) as keeps.
    destruct (GzipUngetcChainAU.current resv depth time time (ac_L F) R Ry m mf st sy d dy (ac_lb F++la)
      lib liby (win F FB) ret (Qtop F) fc fcy (ac_lo F) (ac_ab F) p h v ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia) eq_refl parent pin hand local keeps maps self members sch cfg (proj1 range) ltac:(lia))
      as (_ & advanced & _).
    pose proof (Frame.after_read depth (ac_L F) (ac_lb F++la) (win F FB) (ac_lo F) (ac_ab F) p 0 ret (Qtop F) thread resv
      time R0 m0 st0 d0 lib0 g0 fc0 initial ltac:(unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia)
      time R m st d lib h ret fc Ry mf sy dy liby v fcy history parent (proj2 hand) (proj2 live) local maps fresh survivors self members (proj1 range)) as joined.
    unfold returned;cbv zeta. exists liby,i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,fry,fcy,mf.
    split;[reflexivity|]. split;[exact joined|]. split;[exact advanced|]. split;[exact live|]. split;[exact restored|].
    split;[exact (proj1 (proj1 (proj1 final_inv)))|]. split;[destruct outcome as [failed|[ok _]];tauto|].
    intros ->. pose proof (GzipUngetcSkipRoom.success fuel turns h (ZHooksS.gs0 d) 0 v gh input wf pending capacity execution final_inv eq_refl) as space.
    split;[exact space|]. split.
    + split;[eapply (GzipUngetcSeekModel.after_skip fuel turns h 0 v (ZHooksS.gs0 d) gh (proj1 conditions) execution (proj1 space))|].
      intros empty;pose proof (proj1 (proj2 space));lia.
    + pose proof (proj1 (GzGrowS_proof.rhinv_have h read)) as have.
      destruct (GzGrowS_proof.skip_loop_grow fuel turns h (ZHooksS.gs0 d) (0,v) gh (gz_pos h+gz_skip h)
        (proj1 input) (proj2 input) wf low_h (Z.le_refl _) ltac:(unfold GzBoundS.gz_sum,GzBoundS.GZ_BND in high;lia) execution) as (lower_v & pos_v & _).
      cbn [snd] in lower_v,pos_v. eapply (GzipUngetcStoredModel.bounded (d_steps d0) g0 v);
        [exact steps|exact original_bound|exact original_read|exact (proj1 (proj1 final_inv))|exact lower_v|lia|exact (proj2 (proj2 (proj2 space)))].
Qed.

Theorem finish F FB la R0 m0 st0 (d0:DS) c lib0 g0 fc0 p ch low s8 s9 s10 code v dy sy Ry ms :
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R0 d0 st0 m0 c la lib0 (wz(zt_errno(d_t d0))) ->
  pre depth time (ac_L F) R0 m0 st0 d0 (ac_lb F++la) lib0 (win F FB) ret (Qtop F) thread fc0 (ac_lo F) (ac_ab F) ->
  handle m0 d0 lib0 p g0 -> gz_mode g0=GZ_READ -> 0<p<2^64 -> -1<=ch<=256 -> 0<=ac_s1 F<2^64 ->
  ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 -> GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfAU.nrl_fpA R0 64 (ac_s1 F) -> returned F FB la R0 m0 d0 lib0 p g0 ch low s8 s9 s10 ((code,v),dy) sy Ry ms ->
  impl Ry (lift (GzUngetcRunS.ug_tail ch (code,v)) dy) sy (File.returned_at depth F FB R0 d0 st0 m0 c p g0 ch s9 s10) ms.
Proof.
  intros opened original old mode0 ptr width top heap_stack apart geo foot.
  intros (liby & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mf & -> &
    history & parent & live & slots & mode & cases & success).
  pose proof history as [(somefc & recorded) (blocks & listed & self & members & counter)].
  pose proof parent as [_ (_ & _ & _ & frm & _)].
  assert (outer:GzipGetcIdleAU.native_post depth (Qtop F) thread (ac_L F) R0 (ac_lb F++la) lib0 (win F FB)
      (fp_of d0 lib0 p g0) (ac_lo F) m0 sy dy mf liby fc (ac_ab F) Ry).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|
      exact (conj (proj1 recorded) (conj frm (proj2 (proj2 recorded))))|].
    intros a [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (kept_blocks:GzCallAU.gz_bkeepA d0 dy lib0 (fp_of d0 lib0 p g0)).
  { intros b e named;destruct (blocks b e named) as [same|changed];[now left|right].
    intros k found key a inside;destruct (changed k found key a inside) as [hit|empty];[exact hit|unfold GzReadP.in_buf in empty;lia]. }
  assert (word:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  pose proof (proj1 outer) as (growth & valid & whole & _);rewrite word in whole.
  assert (below:stk psegsAUS mf (ac_lo F) (ac_s1 F + -64)) by
    (apply (proj1 (stk_split psegsAUS mf _ (ac_s1 F + -64) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfAU.nrl_fpA Ry 64 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 original) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  assert (routes:(0<=ch /\ code=0) \/ (ch<0 \/ code=(-1))) by (destruct cases as [->| ->],(Z_lt_dec ch 0);intuition lia).
  destruct routes as [[character ->]|rejected].
  - destruct (success eq_refl) as (space & conds & bounded).
    destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p v (proj1 ptr) outer live) as (_ & area & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Ry _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (0,v)) (GzipBufferedUngetc.result ch v) dy sy _ _).
    { intros;apply GzipUngetcTail.outcome;assumption. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) character).
    eapply GzipUngetcSeekReturnAU.buffered;[lia|exact (proj1 foot1)|]. intros y1 y2.
    eapply (GzipUngetcStoreAU.push resv depth F FB Ry dy sy mf la liby v p ch low);try solve [eassumption|lia].
    intros final i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 now put.
    eapply (GzipUngetcBufferedFiledAU.returned resv depth time time F FB R0 Ry m0 mf final st0 sy d0 dy c la lib0 liby fc0 fc p g0 v ch);
      try eassumption;unfold Seek.depth,ARM_STACK_A,SAU_DS_FRAME;lia.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Ry _ ZHooksD.G0 (GzUngetcRunS.ug_tail ch (code,v)) (-1,v) dy sy _ _).
    { unfold GzUngetcRunS.ug_tail;cbn [fst snd];destruct rejected as [neg| ->];
      [rewrite (proj2 (Z.ltb_lt _ _) neg);destruct (code=?-1);reflexivity|rewrite Z.eqb_refl;reflexivity]. }
    eapply GzipUngetcSeekReturnAU.reject;[exact width|exact rejected|exact top|exact valid|exact below|exact geo|exact foot1|exact slots|].
    intros b1 b2;apply ExecF.evtF_done. exists la,lib0,liby,mf,fc,fr,ret,t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
    split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|]. split;[exact opened|]. split;[exact old|].
    split;[lia|]. split;[now rewrite mode,mode0|]. exact (conj live (conj listed outer)).
Qed.
End Native.

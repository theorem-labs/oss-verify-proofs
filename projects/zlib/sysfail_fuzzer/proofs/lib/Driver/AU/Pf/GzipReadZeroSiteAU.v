(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac MState Walk FP Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadIdleAU GzipReadOperationAU GzipReadCallAU GzipReadDriverAU GzipReadFiledAU GzRdOpsNrPfAU
  GzipGetcCallerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadWrapperStatusAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzOpenS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 LocPin0InstSAU PenvA GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU SAU_s0kit A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzipReadCallFrameAU GzipReadWrapperAU GzipReadNestedFrameAU
 GzipGetcIdleAU GzipGetcBufferedFrameAU GzipReadRetryWalkAU GzipRuntimePinAU GzipLocaleAU GzipGetcInvokeAU GzipGetcRetryAU GzipGetcRetryStateAU GzipGetcRetryComposeAU
 GzipReadRetryModelAU GzipReadRetryFactsAU GzipReadRetryZeroAU GzipReadFieldsAU GzipErrorResultAU PublicWriteFrameAU CharNativeRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Op := GzipReadOperationAU.
Module Call := GzipReadCallAU.
Module After := GzipReadFiledAU.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz (AddrAUS.f_dsl_step+9952)).
Module C := GzCallInstSAU.
Module Status := GzipReadWrapperStatusAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation AI := AInstanceFSAU.AI_SA.

Module Facts := GzipReadRetryFactsAU.
Module W := GzipReadRetryWalkAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Wr := GzipReadWrapperAU.
Module Leaf := GzRdOpsNrLeafPfAU.
Local Notation D := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation T := GzOpenS.GZERROR_TICKS.
Local Notation thread := (wz RATP_A).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation pinned := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation tab d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation touched d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem pending_zero : Op.zero_read resv (fun g=>gz_mode g=GZ_READ /\ gz_again g<>0).
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx ent g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned ln initial_fp fp mem frame fake inv frm kept effect cursor room alloc reserved kit steps run program src (mode & retry).
  pose proof src as (pos & slot & number & kind & payload & entry & selected_ptr).
  destruct (GzipGetcCallerAU.source F FB R d s m c idx ent g p mem inv src) as (la & lib & opened & hand).
  assert (budget:d_alloc_n d+T<2^31) by (unfold ARM_TICKS_MAX,T in *;lia).
  assert (fit:0<D+80<=ARM_STACK_A-SAU_DS_FRAME) by (unfold ARM_STACK_A,SAU_DS_FRAME,D;lia).
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc (D+80) T ok sp fp opened inv fit budget frm eq_refl reserved
    ltac:(exists m;split;[exact kit|apply ASpPresSAU.presFA_refl])) as (pre & _).
  eapply (After.join F FB R d m g p keep resv s c sv idx ent (D+80) la lib);
    try solve [eassumption|unfold ARM_TICKS_MAX in alloc;lia].
  apply After.reader_lift.
  set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *. set (top:=ac_s1 F) in *.
  set (q:=top-80). set (e:=zt_errno (d_t d)). set (cleared:=gz_error_m g 0 None None).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (After.Laws.LR_ZTINV_lawA_ok After.Zd.srep_defA After.Zi.srep_infA After.Zt.trepA After.Zt.tfpA gd gi
    GzRhinvCAU.gz_rhinvCA _ _ _ _ _ library) as target.
  assert (erange:-2^31<=e<2^31) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);unfold e in *;exact last || lia).
  assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m).
  { unfold After.Opened.MemInvAo in opened. tauto. }
  assert (buffers:sbufs_cellsA m) by (unfold After.Opened.MemInvAo in opened;tauto).
  assert (pin:pinned m thread).
  { apply GzipRuntimePinAU.make_pin.
    - exact (GzipLocaleAU.pin0_after (arm_ctxA F FB) (winArmSAU F FB) m m (ASpPresSAU.presFA_refl AI _ _ m) (proj1 kit)).
    - exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
    - exact (proj2 kit). }
  assert (lit:bv_unsigned (wz top)=top) by (apply wa_unsigned;pose proof ok as (_ & low & deep & high & ceil & _);
    pose proof (@ATOP_lo rc);unfold top,ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
  pose proof pre as [(heap & relation & unique & _ & ceiling & sysp & _ & _ & above & valid & rt & _ & _ & _ &
    (frameR & _ & img & _) & _) (_ & al & _ & _ & limit & _ & _ & alloc0 & _ & _ & ids & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (sys & stack & floor).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sys) as wf. pose proof GzRdOpsNrPfAU.atop_geoA as (highmem & below).
  rewrite lit in al,cap,ceiling,stack,floor. unfold GzCallAU.GZA_PAGE,D in above,floor.
  assert (geo:Leaf.nrl_geoA 80 top (ac_lo F)) by (unfold Leaf.nrl_geoA;intuition lia).
  assert (area:Leaf.nrl_fpA R 80 top) by (split;[exact img|eapply rng_sub;[exact frameR|lia|lia]]).
  assert (qu:bv_unsigned (wz q)=q) by (apply wa_unsigned;unfold q;lia).
  pose proof hand as [[rep [reader _]] owned]. destruct (reader mode) as (rh & wq & ui & wb & copy).
  assert (bool:gz_again g=1) by (destruct rh as (_ & _ & _ & _ & _ & _ & _ & _ & [ag|ag] & _);lia).
  destruct (GzipReadCallFrameAU.entry_fields (ac_L F) R _ lb lib fk m d p g heap hand) as (positive & md & _).
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (k0 & member0 & addr0 & size0).
  assert (listed0:In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact member0).
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap listed0) as (_ & _ & below_heap).
  change (LibBlkMapA.ab3_addr k0+LibBlkMapA.ab3_size k0<=ATOP) in below_heap. rewrite addr0 in below_heap.
  rewrite mode in md. destruct (GzipReadFieldsAU.status_fields m _ p g rep) as (_ & blk & _).
  pose proof (C.gzc_rt_shbase_lawA m rt) as base. pose proof (CharNativeRepresentationAU.footprint _ R _ m d lb lib fk p g hand heap) as gfp.
  unfold arm_regsSAU. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply Wr.enter with (p:=p)(lo:=ac_lo F);rewrite ?lit;try solve [eassumption|apply wa_unsigned;lia|left;lia|lia]. }
  intros ms (first & -> & saved & stack1 & valid1 & wm & writes). rewrite lit in saved,stack1,writes |- *. fold q in saved,stack1,writes |- *.
  destruct (GzipReadCallFrameAU.push_at resv (D+80) T 80 (pc 244) T (ac_L F) R m first s d lb lib fk ret (wz top) thread fc
    (ac_lo F) (ac_ab F) p g ltac:(unfold D;lia) eq_refl eq_refl ltac:(lia) pre hand buffers
    ltac:(now rewrite lit) wm valid1 ltac:(now rewrite lit)) as (child & present & _).
  rewrite lit in child. fold q in child. change (D+80-80) with D in child.
  assert (pin1:pinned first thread).
  { eapply (GzipRuntimePinAU.across_stack C.gzc_RATPA AciLocaleSAU.LOCP_SAU ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;num) m first q top pin).
    - change (ATOP<=q);unfold q;lia.
    - split;[exact wm|]. intros x away;apply writes;exact (conj away I). }
  pose proof (proj1 (proj1 child)) as heap1. pose proof (CharNativeRepresentationAU.footprint _ R _ first d lb lib fk p g present heap1) as hfp.
  destruct (GzipReadFieldsAU.status_fields first _ p g (proj1 (proj1 present))) as (ranges & blk1 & _ & er1 & ag1 & have1).
  eapply evtF_cut.
  { eapply Status.inspect;first [exact blk1|exact hfp|exact img|exact er1|exact ag1|exact have1|
      exact (GzRdOpsWalkKitP.rdk_ranges_err g ranges)|rewrite bool;lia|exact (GzipReadFieldsAU.have_range g rh)]. }
  intros ms (va & ->).
  assert (route:Status.destination (gz_err g) (gz_again g) (gz_have g)=196) by
    (unfold Status.destination;rewrite bool;change (negb (1=?0)) with true;rewrite Bool.orb_true_r;reflexivity).
  rewrite route. eapply evtF_cut;[eapply W.clear;first [eassumption|rewrite bool;lia]|]. intros ms ->. apply evtF_done.
  set (E:=fun r sx Rx mx=>fst r=cleared /\
    GzipErrorResultAU.result (pc 244) (wz q) (wz (ac_gp F)) thread (wz (-1)) (wz (p+120)) (wz (p+76)) (wz p) (wz SHB)
      (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) (wz io) (wz 0) (wz (FB+272)) (wz SHB) (wz (V_A F)) fr fc (ac_L F) R first d lb lib fk p g 0 [] (ac_lo F) (ac_ab F) r sx Rx mx /\
    d_sched32 (snd r)=d_sched32 d /\ d_cfg (snd r)=d_cfg d /\ d_alloc_n (snd r)=d_alloc_n d /\
    zt_sys (d_t (snd r))=zt_sys (d_t d) /\ zt_errno (d_t (snd r))=e).
  eapply (GzipReadRetryModelAU.zero resv R g d s _ (fun r sx Rx mx=> E r sx Rx mx /\ Facts.fresh d (snd r) /\
    exists b,fst r=gz_error_m g 0 None b));[exact mode|exact retry|apply (GzipGetcInvokeAU.msgok m d lib p g hand)|
    exact (GzReadM.gz_rhinv_path g rh)|exact wf| |].
  - eapply Facts.outcome with (m:=first)(lib:=lib)(p:=p);first [exact present|exact mode|exact wf|exact alloc0|
      exact budget|exact unique|intros txt impossible;discriminate|idtac].
    eapply GzipGetcRetryAU.clear_at;first [exact child|exact pin1|exact present|split;lia|exact mode|idtac].
    intros dx sx Rx mx call sch cfg ticks sys' errno'. exact (conj eq_refl (conj call (conj sch (conj cfg (conj ticks (conj sys' errno')))))).
  - intros h d1 s1 R1 ms1 [(same & first_call & sch & cfg & ticks & sys1 & errno1) [fresh1 _]].
    cbn [fst snd] in *. subst h.
    destruct first_call as (fr1 & fc1 & floats & i0 & i1 & i2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 &
      now & lib1 & -> & errpost & bk1 & keep1 & rep1 & own1 & lookup1).
    assert (align:(bv_unsigned (wz q)-D) mod 8=0) by (rewrite qu;unfold q,D;Z.div_mod_to_equations;lia).
    destruct (GzipGetcRetryStateAU.reenter resv D T D (ac_L F) R R1 first s d lb lib fk (pc 244) (wz q) thread fc
      (ac_lo F) (ac_ab F) p g s1 d1 now lib1 fc1 ltac:(unfold D;lia) align child pin1 mode present sch cfg ticks errpost rep1 own1)
      as (resume & pin' & updated & whole). fold cleared in updated.
    replace (ret_pc (pc 244)) with (pc 244) by (apply bv_eq;vm_compute;reflexivity).
    apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply Facts.outcome with (m:=now)(lib:=lib1)(p:=p).
      - exact updated.
      - exact mode.
      - now rewrite sys1.
      - now rewrite ticks.
      - now rewrite ticks.
      - exact (proj1 (proj2 (proj2 (proj1 resume)))).
      - intros txt same;injection same as <-;apply GzReadRunPf.strerror_short.
      - change (zt_errno (d_t d1)=e) in errno1. fold e. rewrite <-errno1.
        eapply GzipReadRetryZeroAU.read_and_report;first [exact resume|exact pin'|exact updated|split;lia|exact mode|rewrite errno1;exact erange|reflexivity|exact retry]. }
    intros [answer dx] sx Rx mx [last [fresh2 [allocation shape]]]. cbn [fst snd] in shape,fresh2.
    destruct last as (frx & fcx & _ & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
      final & libx & -> & errpost2 & _ & keep2 & repx & ownx & lookup2).
    replace (ret_pc (pc 384)) with (pc 384) by (apply bv_eq;vm_compute;reflexivity).
    set (X:=fun a=>touched d lib p g a \/ GzReadP.in_buf io 0 a).
    assert (second_post:GzipGetcIdleAU.native_post D (wz q) thread (ac_L F) R1 lb lib1 fk
      (fun a=>touched d1 lib1 p cleared a \/ GzReadP.in_buf io 0 a) (ac_lo F) now sx dx final libx fcx (ac_ab F) Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact errpost2|].
      intros a hit;left;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 own1)|exact hit]. }
    destruct (GzipGetcRetryComposeAU.compose_for resv D T (ac_L F) R R1 Rx first now final s s1 sx d d1 dx lb lib lib1 libx fk
      (pc 244) (wz q) thread fc fc1 fcx (ac_lo F) (ac_ab F) p g (GzReadP.in_buf io 0) child present whole keep1 lookup1 ticks
      second_post keep2 fresh2) as (combined & keep_b). fold X in combined.
    destruct (GzipReadNestedFrameAU.pop resv 80 (D+80) T (ac_L F) R Rx m first final s sx d dx lb lib libx fk ret
      (wz top) thread fc fcx (ac_lo F) (ac_ab F) (Wr.saved ret (wz (ac_sp F)) (wz top) (wz FB) (wz (shadow_of FB))
      (wz FB) (wz 2) (wz (Z.b2z keep)) (wz 0) (wz p)) p g 0 ltac:(unfold D;lia) eq_refl ltac:(lia) eq_refl pre hand
      ltac:(now rewrite lit) wm ltac:(now rewrite lit) ltac:(rewrite lit;exact combined)) as (restored & full).
    rewrite lit in restored. fold q in restored.
    pose proof errpost2 as [(fpk & final_inv & final_stk & _ & hpx & relx & _) _].
    pose proof full as [(pk & _) _]. rewrite qu in final_stk.
    assert (final_area:Leaf.nrl_fpA Rx 80 top).
    { split; eapply Zone.rng_fpk;[exact pk|exact img|apply Zone.zapart_img;unfold Base.AIMG_HI;lia|
        exact pk|exact (proj2 area)|apply Zone.zapart_atop;unfold q;lia]. }
    eapply evtF_cut;[eapply W.leave;exact (proj1 final_area)|]. intros ms ->.
    eapply evtF_mono;[eapply Wr.leave with (lo:=ac_lo F)(orig_ra:=ret)(len:=(-1));first [exact restored|exact final_stk|exact final_inv|exact geo|exact final_area|lia]|].
    intros ms [-> _]. exists u0,u1,u2,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,frx,fcx,final,libx.
    split;[reflexivity|]. split;[exact full|]. split;[exact keep_b|]. split;[exact ownx|].
    split.
    + intros x a old. destruct (bk1 x a old) as [survived|freed].
      * left;eapply lookup2;[exact survived|discriminate].
      * right;intros k member ptr y band;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 owned)|exact (freed k member ptr y band)].
    + assert (post_handle:GzReadSAUW2.rd_hpostW2A gd gi (fun _=>answer) p (-1,[]:list Z,answer) final (tab dx libx)).
      { split;[split;[exact repx|]|].
        - rewrite shape;apply GzReadFacts.rhinv_error_m;[exact (proj1 ((proj1 (proj2 (proj1 updated))) mode))|cbn;tauto].
        - rewrite shape;unfold gz_error_m;destruct allocation;exact (conj wq (conj ui copy)). }
      split;[exact post_handle|].
      assert (empty:rw_cells psegsAUS final io [CB 0 []]).
      { split;[split;[cbn;tauto|apply bytes_at_nil;split;num]|].
        unfold wr_at;split;[num|]. split;[num|]. intros j band;cbn in band;lia. }
      split;[exact empty|]. split;[|now exists []].
      apply (Facts.map (ac_L F) Rx sx final d dx lb lib libx fk g answer hpx relation relx ids owned ownx keep_b).
      intros x a hit. destruct (fresh2 x a hit) as [old|new];[apply fresh1;exact old|right;lia].
Qed.
Definition pending := Op.file_zero resv _ pending_zero.
Theorem zero : Op.zero_read resv (fun _=>True).
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room alloc reserved kit steps run program src _.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong],(Z.eq_dec (gz_again g) 0) as [idle|retry].
  all: first [eapply GzipReadIdleAU.zero; solve [eassumption|unfold GzipReadIdleAU.idle;auto]
             |eapply pending_zero;solve [eassumption|auto]].
Qed.
Definition call := Op.file_zero resv _ zero.
Theorem operation d : Op.zero_requests d -> Op.on_input resv d.
Proof. intros zero;apply (Op.operation resv _ call d zero);unfold Op.selected;auto. Qed.
Definition dispatch := GzipReadDriverAU.dispatch_on resv Op.zero_requests operation.
End Caller.

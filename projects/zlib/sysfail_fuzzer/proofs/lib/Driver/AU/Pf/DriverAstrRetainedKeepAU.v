(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedGrantControlAU DriverAstrRetainedOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BufferInput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferSourceAU BufferKeepWalkAU BufferPlacedAU BufferOutcomeAU BufferGrantControlAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA QueryStackAU DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Definition model {rc:runConstT} (file:bool) (resv:list (Z*Z)) kind bytes :=
  ZArmsD.keep_capD (amallocD resv) afreeD kind (Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.limit file)) bytes.
Section Keep.
 Context {rc:runConstT}.
 Variables (source:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.origin) (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:dstate AsanCtrl.aptr zt zobj) (m:mem) (c:vmc).
 Variables (kind:Z) (bytes:list Z) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation file := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.file source).
 #[local] Abbreviation cap := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.limit file).
 #[local] Abbreviation n := (zlength bytes).
 #[local] Abbreviation bs := (BufferInput.cut cap bytes).
 #[local] Abbreviation src := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.argument source).
 #[local] Abbreviation Q := (DriverAstrRetainedOutcomeAU.preserved F FB d m lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
 Theorem run_from (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc lr hp AI G R d s m c -> dinv d -> 0<zlength (d_prog d) -> dframeA F FB lo mid sv m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.located source m -> n<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity source -> bytes_at psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) (to_bytes bytes) -> kind=DslZlib.K_RAW \/ kind=DslZlib.K_ZBUF ->
  Forall (fun b=>0<=b<256) bytes -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (model file resv kind bytes d) s (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ Q r s' R' ms')
   (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz kind) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input2 file src n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input3 file n a3) a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.entry file)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros ctx top fake len fp closed di prog df loc extent input kinds values kit reserved ticks even f0.
  pose proof ctx as (_ & low & depth & height & ceiling & _ & _ & limit & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof fp as (rstack & _). pose proof (@ATOP_lo rc) as floor.
  assert (imgh:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=ATOP_MIN) by (apply Z.leb_le;vm_compute;reflexivity).
  destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) closed) as (LA & LBL & er & inv).
  pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  assert (below:stk psegsAUS m (ac_lo F) sp) by (apply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia)))).
  pose proof inv as (vat & rel & wf & _ & scratch & heap & _).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.find G R s m LA LBL source d loc scratch heap) as owned.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.bounds G R s m LA LBL source heap owned) as (source_low & source_high).
  assert (stack_keep:forall mx,munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     MemInvAc lr hp AI G R d s mx c /\ dframeA F FB lo mid sv mx /\ presFA AI G (winVA G) m mx).
  { intros mx mu mono good.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA G site) as vlow. change (V_A F+SAU_V_SIZE<=ac_lo F) in vlow.
    assert (v:VAT psegsAUS mx (V_A G) c).
    { unfold VAT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;[exact vat|exact mu|]. rewrite vcells_size. cbn [disjoint_from].
      split;[left;change (V_A F+648<=sp-48);unfold SAU_V_SIZE in vlow;lia|exact I]. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.arm_close_warmSA lr hp AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
       ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
       G R d d s m mx c c LA LBL er [(sp-48,sp)] (sp-48) site inv mu mono good) as (opened & kept);
       first [exact v|exact rel|exact wf|reflexivity|change (ac_lo F+4096<=sp-48);lia|change (sp-48<=ac_sp F);lia|idtac].
    - constructor;[right;change (sp-48<=sp-48 /\ sp<=ac_sp F);lia|constructor].
    - split;[apply MemInvAc_iff;now exists LA,LBL,er|]. split;[|exact kept].
      eapply rw_cells_transport;[exact df|exact mu|exact mono|]. cbn [disjoint_from]. split;[right;lia|exact I]. }
  assert (geo:0<=n<2^64) by (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity_bounds source);unfold zlength in *;lia).
  assert (cap_geo:0<cap<=65536) by (destruct file;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.limit;lia).
  unfold model. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.enter with (lo:=ac_lo F);
    first [exact geo|exact below|exact mi|lia|solve [eapply ExecF.rng_sub';[exact rstack|lia]]|idtac].
  - intros empty mx mu mono good _. destruct bytes as [|b rest];[|unfold zlength in empty;cbn in empty;lia].
    destruct (stack_keep mx mu mono good) as (mxinv & mxdf & pres).
    cbn [ZArmsD.keep_capD]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done.
    split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists ra,t0,t1,t2,(wz (V_A F)),(wz kind),(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input2 file src 0),(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input3 file 0 a3),a4,a5,a6,a7,t3,t4,t5,t6,FR,fc,mx,c.
    split;[reflexivity|];split;[exact f0|];split;[exact mxinv|];split;[exact mxdf|];split;[exact pres|].
    split;[apply mf_reflA;[unfold GzCloseM.GZCLOSE_TICKS_S;lia|exact (proj1 (proj2 (vw_cur _ (di_wf _ di))))]|exact di].
  - intros nonempty mx mu mono good _ saves. apply ExecF.evtF_done.
    destruct (stack_keep mx mu mono good) as (mxinv & mxdf & pres).
    destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) mxinv) as (la & lb & e & opened).
    pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep G _ m mx kit pres globals) as kit'.
    assert (size:zlength bs=Z.min n cap) by (apply BufferInput.length_cut;lia).
    assert (data:bytes_at psegsAUS mx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) (to_bytes bs)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD;[exact (BufferInput.prefix _ _ _ cap bytes input)|exact mu|].
      cbn [disjoint_from]. unfold to_bytes;rewrite length_map. fold (zlength bs).
      split;[left;lia|exact I]. }
    pose proof (BufferInput.valid cap bytes values) as valid.
    assert (shaped:((kind=DslZlib.K_RAW /\ obj_of_kind kind bs=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ obj_of_kind kind bs=ZO_zbuf bs))) by (destruct kinds as [k1|k2];subst kind;[left|right];split;reflexivity).
    destruct bytes as [|b rest];[contradiction nonempty;reflexivity|]. cbn [ZArmsD.keep_capD].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_bindD_cps. unfold DslPrimD.dsl_dup.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
    set (content:=b::rest) in *. assert (count:lengthN (BufferInput.cut cap content)=Z.to_N (zlength (BufferInput.cut cap content))) by (rewrite KitFacts.lengthN_length;unfold zlength;lia).
    fold (BufferInput.cut cap content). rewrite count,N.add_0_r. change (65536 <? 0)%N with false. rewrite Bool.orb_false_r,Bool.orb_diag.
    replace (65536 <? Z.to_N (zlength (BufferInput.cut cap content)))%N with false by (symmetry;apply N.ltb_ge;lia).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.implMDA_bindD_cps. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + rewrite <-size. eapply (DriverAstrRetainedGrantControlAU.run source resv F FB R s d m mx c kind (BufferInput.cut cap content) (obj_of_kind kind (BufferInput.cut cap content))
        lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc native);
        first [exact ctx|exact top|exact fake|exact len|exact fp|exact mxinv|exact di|exact prog|exact saves|exact mxdf|exact pres|lia|solve [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.located_keep source m mx sp);[lia|exact loc|exact mu|exact mono]]|exact data|exact shaped|exact valid|exact kit'|exact reserved|exact ticks|exact even|exact f0].
    + intros [ok dx] sx Rx ms ctl. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done.
      cbn [fst snd]. unfold DriverAstrRetainedGrantControlAU.after in ctl. cbn [fst snd] in ctl. destruct ok;[|exact ctl].
      rewrite DslPrimD.map_byte_of_id by exact valid. change (repeatN 0 0) with (@nil Z).
      rewrite app_nil_r. cbn [fst snd]. rewrite count. rewrite Z2N.id by lia. exact ctl.
 Qed.
End Keep.

Section Keep.
 Context {rc:runConstT}.
 Variables (file:bool) (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:dstate AsanCtrl.aptr zt zobj) (m:mem) (c:vmc).
 Variables (kind:Z) (bytes:list Z) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation cap := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.limit file).
 #[local] Abbreviation n := (zlength bytes).
 #[local] Abbreviation bs := (BufferInput.cut cap bytes).
 #[local] Abbreviation src := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io.
 #[local] Abbreviation Q := (DriverAstrRetainedOutcomeAU.returned F FB d m lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
 Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc lr hp AI G R d s m c -> dinv d -> 0<zlength (d_prog d) -> dframeA F FB lo mid sv m -> dfkA FB m ->
  n<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.size file -> bytes_at psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.ptr file) (to_bytes bytes) -> kind=DslZlib.K_RAW \/ kind=DslZlib.K_ZBUF ->
  Forall (fun b=>0<=b<256) bytes -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (model file resv kind bytes d) s (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ Q r s' R' ms')
   (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz kind) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input2 file src n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.input3 file n a3) a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.entry file)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros ctx top fake len fp closed di prog df fk extent data kinds values kit reserved ticks even f0.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - exact (run_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.Static file) resv F FB R s d m c kind bytes lo mid sv ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc native ctx top fake len fp closed di prog df I extent data kinds values kit reserved ticks even f0).
  - intros r sx Rx ms (grow & post). split;[exact grow|].
    exact (DriverAstrRetainedOutcomeAU.restore F FB d m lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R d s m c r sx Rx ms ctx fake closed eq_refl fk post).
 Qed.
End Keep.

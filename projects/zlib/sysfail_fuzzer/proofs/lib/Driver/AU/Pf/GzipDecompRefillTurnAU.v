(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzReadCP0 GzRunS GzRunFacts
 DslZlibS GzErrorS StrError SysState ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzOpenS GzDcL GzDcL0 GzDcL2 GzDcVS GzZrC5d SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA ZliftSKitA GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompRefillCallAU GzipGetcReadTraceAU
 GzipAvailDiagnosticFactsAU GzipGetsNativeFetchAU GzipGetcCallerAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Call:=GzipDecompRefillCallAU.
Module Steps:=Call.Steps. Module Walk:=Call.Walk. Module N:=Steps.N.
Module Blocks:=GzipGetsNativeFetchAU. Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation refill g:=(fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g).
Local Notation rest tgt f cap ret acc answer:=(fun hk=>ZIface.sbind (GzDcL0.drest hk f cap ret acc answer) (GzDcL0.dtail tgt)).
Local Notation finish tgt v acc h:=(fun _:ZHooksS.gzhooks ZHooksS.zgS=>GzDcL0.dtail tgt (v,acc,h)).

Definition current (d dx:DS) g h :=
  Blocks.fresh_blocks d dx /\ Blocks.kept_blocks d dx g /\
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) /\
  DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+GzReadP.GZAVAIL_TICKS_S /\
  DState.d_alloc_n dx+GzOpenS.GZERROR_TICKS<2^31 /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t dx)) /\
  GzReadRun.gz_rinvE h /\ GzReadRun.gz_rdW h /\ gz_self h=gz_self g /\ GzDcVS.skj_eq h g /\ gz_how h=gz_how g.

Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run tgt TB f D L R m st d lb lib fk ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    top lo B p g cap mid previous acc saved (Q:(Z*list Z*gzst)*DS->ModelA.PStateA->footprint->machine_state->Prop) :
  let q:=top-160 in
  let arrived:=Call.returned resv D L R m d lb lib fk gp tp top lo B p g cap mid (wz previous) saved in
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  pre resv D GzReadP.GZAVAIL_TICKS_S L R m st d lb lib fk Steps.link (wz q) tp fc lo B -> pin m tp ->
  N.nrl_geoA 160 top lo -> N.nrl_fpA R 160 top -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 -> 0<p<2^64 ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) ->
  GzReadM.gz_rinv g -> GzReadRun.gz_rdW g -> 0<gz_size g -> gz_how g<>COPY -> gz_avail_in g=0 ->
  GzDcL.AOK tgt f (GzDcL2.LOOPOKc TB f) cap previous acc g (ZHooksS.gs0 d) ->
  (forall code h gs dx sx Rx ms value,arrived code h gs ((code,h),dx) sx Rx ms -> current d dx g h ->
    ((code= -1 /\ value=gz_err h) \/ (code=0 /\ gz_avail_in h=0 /\ gz_again h<>0 /\ value=previous)) ->
    gz_s32 value -> impl Rx (lift (finish tgt value acc h) dx) sx Q ms) ->
  (forall h gs dx sx Rx ms,arrived 0 h gs ((0,h),dx) sx Rx ms -> current d dx g h ->
    gz_avail_in h=0 -> gz_again h=0 ->
    impl Rx (lift (rest tgt f cap previous acc (0,h)) dx) sx Q ms) ->
  (forall h gs dx sx Rx ms,arrived 0 h gs ((0,h),dx) sx Rx ms -> current d dx g h ->
    0<gz_avail_in h<2^31 -> GzDcL.IOK tgt f (GzDcL2.LOOPOKc TB f) cap previous acc h (ZHooksS.gs0 dx) ->
    impl Rx (lift (GzDcL.dprogS tgt f cap previous acc h) dx) sx Q ms) ->
  impl R (lift (GzDcL.dprogS tgt f cap previous acc g) d) st Q
    (Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+192) p cap mid (wz previous) ra gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros q arrived deep entry pinned geo cover ceiling saved0 saved_size ptr physical owned [rh no_output] wd size nc empty
    (code & h & tk & sy & err & log & value2 & tk2 & sy2 & err2 & log2 & oracle & after & codes & previous_range & active & _ & initial_ticks & next_ticks &
      es & replay & events & cost & membership & tick & wf) terminal eof positive.
  set (ghost:=ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy err log).
  cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg] in *.
  rewrite app_nil_r in replay. fold ghost in oracle.
  pose proof entry as [(_ & _ & unique & _ & _ & sys & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & (ids & _) & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as before_wf.
  assert (tk_exact:tk=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { rewrite tick;unfold GzRunFacts.gz_tick_end;apply ZLiftFacts.ticks_eq;lia. }
  pose proof (GzDcVS.gz_avail_skj StrError.strerror_m _ g _ _ _ oracle) as same.
  pose proof (GzReadCP0.gz_avail_how StrError.strerror_m _ g _ _ _ oracle) as how.
  destruct (GzReadRunPf.gz_avail_runW g (conj rh (GzipAvailDiagnosticFactsAU.msgok _ _ _ _ physical)) wd size (ZHooksS.gs0 d) before_wf)
    as (v & gs & es' & execution & _ & _ & _ & _ & _ & _ & _ & _ & _ & (rhinv & _ & self) & newwd).
  rewrite oracle in execution;injection execution as <- <-. cbn [snd] in rhinv,self,newwd,how,same.
  assert (newrd:GzReadRun.gz_rinvE h).
  { split;[split;[exact (proj1 rhinv)|rewrite (proj2 (proj2 (proj2 same)));exact no_output]|exact (proj2 rhinv)]. }
  assert (linked:forall b,In b (gz_blks h)->In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b).
  { intros b used;apply (Permutation_in _ membership) in used;eapply (GzZrC5d.kept_fresh es);[exact nonnegative|lia|exact events|exact used]. }
  pose proof (Call.call resv D L R m st d lb lib fk ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    top lo B p g cap mid (wz previous) saved code h ghost deep entry pinned geo cover ceiling saved0 saved_size ltac:(lia)
    physical owned rh (proj1 (proj2 wd)) (proj2 (proj2 wd)) (proj1 wd) size nc empty oracle codes ltac:(unfold ghost;cbn;lia)) as call.
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (refill g) d (code,h) ghost (gz_blks g) oracle
    ltac:(unfold ghost;cbn [ZHooksS.gs_log];now rewrite replay,rev_involutive) nonnegative
    ltac:(unfold ghost;cbn [ZHooksS.gs_log];rewrite replay,rev_involutive;lia) unique) as fresh.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (refill g) d (code,h) ghost (gz_blks g) oracle
    ltac:(unfold ghost;cbn [ZHooksS.gs_log];now rewrite replay,rev_involutive) nonnegative
    ltac:(unfold ghost;cbn [ZHooksS.gs_log];rewrite replay,rev_involutive;lia) unique (proj1 (Forall_forall _ _) ids)) as kept.
  pose proof (GzipGetcReadTraceAU.observe R (lift (refill g)) d st _ _ (fun _ dx=>Blocks.fresh_blocks d dx) fresh call) as step1.
  pose proof (GzipGetcReadTraceAU.observe R (lift (refill g)) d st _ _ (fun _ dx=>Blocks.kept_blocks d dx g) kept step1) as step2.
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
     (fun hk=>ZIface.sbind ((refill g) hk) (fun pair=>(rest tgt f cap previous acc pair) hk))).
  { unfold GzDcL.dprogS. rewrite GzDcL0.dloop_S,empty. cbn [Z.eqb]. unfold ZIface.sbind;rewrite oracle;reflexivity. }
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (refill g)
     (fun pair=>rest tgt f cap previous acc pair) d (code,h) tk sy err log value2 tk2 sy2 err2 log2 st _ Q _
     oracle after step2).
  intros dx sx Rx ms [[reached fresh1] kept1]. cbn [snd] in fresh1,kept1. pose proof reached as (_ & sched & cfg & count & system & errno_ & live).
  change (DState.d_alloc_n dx=tk) in count. change (DslZlibS.zt_sys (DState.d_t dx)=sy) in system.
  change (DslZlibS.zt_errno (DState.d_t dx)=err) in errno_.
  assert (facts:current d dx g h).
  { refine (conj fresh1 (conj kept1 (conj linked (conj _ (conj _ (conj _ (conj newrd (conj newwd (conj self (conj same how)))))))))).
    - lia.
    - lia.
    - now rewrite system. }
  destruct codes as [->| ->].
  - eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 (finish tgt (gz_err h) acc h));
      [rewrite GzDcL0.drest_fail;reflexivity|].
    eapply (terminal (-1) h ghost dx sx Rx ms);[exact reached|exact facts|now left|].
    destruct live as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mx & libx & _ & _ & _ & _ & repr & _).
    pose proof (proj1 (proj1 repr)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & ranges & _).
    unfold gz_ranges in ranges;tauto.
  - destruct (Z.eq_dec (gz_avail_in h) 0) as [empty1|pending].
    + destruct (Z.eq_dec (gz_again h) 0) as [none|again];[exact (eof h ghost dx sx Rx ms reached facts empty1 none)|].
      eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 (finish tgt previous acc h)).
      * rewrite (GzDcL0.drest_eof _ f cap previous acc 0 h ltac:(lia) empty1),(proj2 (Z.eqb_neq _ _) again);reflexivity.
      * eapply (terminal 0 h ghost dx sx Rx ms);[exact reached|exact facts|right;auto|exact previous_range].
    + destruct (active eq_refl pending) as [count0 iok].
      assert (ghost1:ZHooksS.gs0 dx=ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy err []).
      { unfold ZHooksS.gs0;now rewrite count,sched,cfg,system,errno_. }
      rewrite <-ghost1 in iok.
      eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 (GzDcL.dprogS tgt f cap previous acc h)).
      * unfold GzDcL.dprogS;rewrite GzDcL0.dloop_S,(proj2 (Z.eqb_neq _ _) pending);reflexivity.
      * exact (positive h ghost dx sx Rx ms reached facts count0 iok).
Qed.
End Turn.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipFreshStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDecompWalkPfA GzRdOpsNrLeafPfA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzDecompWalkPfA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzipDecompDiagnosticModel GzErrorS GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDcL0 GzDcK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzRepsCA RoLitSA ZliftTblA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompDiagnosticCallA GzipAvailFrameA GzipRuntimePinA GzipInflateMessagesA.
Module Error:=GzipDecompDiagnosticCallA.
Module Model:=GzipDecompDiagnosticModel.
Module N:=GzRdOpsNrLeafPfA.
Module Impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation pre:=GzipAvailFrameA.pre.
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation budget:=GzOpenS.GZERROR_TICKS.
Definition memory rv:=rv=?Z_MEM_ERROR.
Definition site rv:=if memory rv then 536 else 392.
Definition status rv (mid:word):=if memory rv then wz rv else mid.
Definition message_addr rv:=if memory rv then AddrAS.d_gzread____str__5 else AddrAS.d_gzread____str__4.
Definition reports rv:=rv=Z_STREAM_ERROR \/ rv=Z_NEED_DICT \/ rv=Z_MEM_ERROR.

Section Report.
Context {rc:runConstT} (resv:list (Z*Z)) (L:alayout) (R:footprint) (m:mem) (s:PStateA) (d:DSA)
   (lb lib:list ablk3) (fk:list ablock) (p cap SP lo B:Z) (gp tp:word)
   (fr:bvmap 5 word) (fc:bv 32) (saved:list cell).
Variables (ra mid t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Local Notation sp:=(wz (SP + -144)).
Local Notation table:=(bmapA (DState.d_blocks d) lib).
Local Notation physical g:=(GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m table p g).
Local Notation owned g:=(GzStateBlkA.gz_in_heapA table g (lb++lib)).
Local Notation pin:=(GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation start rv:=(Walk.gdc_at_msA (AddrAS.f_gz_decomp+268) p cap mid (wz rv) ra gp tp t0 t1 t2
  a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).

Theorem message tgt f acc g ans D (keep:bool) (site addr:Z) (current:word) (Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop) :
  let rv:=GzDcL0.drc ans in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in
  Model.reports rv h -> Error.returns keep site -> In (addr,Model.message ans) GzipInflateMessagesA.rows ->
  evtF psegsAS R (fun ms=>ms=Walk.gdc_at_msA AddrAS.f_gz_error p cap current (wz rv)
     (Error.link site) gp tp t0 t1 t2 (wz p) (wz (Model.code rv)) (wz addr) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP) (start rv) ->
  depth<=D -> pre resv D budget L R m s d lb lib fk (Error.link site) sp tp fc lo B ->
  pin -> N.nrl_geoA 144 SP lo -> N.nrl_fpA R 144 SP -> SP<=al_top L -> rw_cells psegsAS m (SP + -144) saved ->
  Z.of_nat (cells_size saved)=144 -> 0<p<2^64 -> physical h -> owned h -> GzReadRunPf.dinv (GzDcL0.dg2c g ans) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall updated gs ds ps Rx final,
    Error.returned keep site D L R m d lb lib fk gp tp SP lo B p h cap current (wz rv) saved
      updated gs (updated,ds) ps Rx final ->
    Impl.implMDA Rx (lift (fun _=>GzDcL0.dtail tgt (rv,next,updated)) ds) ps Q final) ->
  Impl.implMDA R (lift (fun hk=>sbind (GzDcL0.dafter hk f cap acc g ans) (GzDcL0.dtail tgt)) d) s Q (start rv).
Proof.
  intros rv h next statuses allowed row path fits entry pinned geo frame ceiling before width pointer hand live model wf finish.
  pose proof (Model.handle acc g ans model) as ((rh & msgok) & size & rdw).
  pose proof (Model.oracle h ans (ZHooksS.gs0 d) msgok (GzReadM.gz_rhinv_path _ rh) wf)
    as (updated & [tk sched cfg sy err log] & oracle & schedule & config).
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in schedule,config;subst sched cfg.
  set (error:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk h (Model.code rv) (Some (Model.message ans))).
  set (tail:=fun (out:gzst) (_:ZHooksS.gzhooks ZHooksS.zgS)=>GzDcL0.dtail tgt (rv,next,out)).
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>sbind (error hk) (fun out=>tail out hk))).
  { rewrite (Model.model _ f cap acc g ans statuses).
    unfold error,tail,sbind;cbv beta. unfold rv,h,next. rewrite !oracle;reflexivity. }
  assert (pure:exists answer, forall gh,tail updated (ZHooksS.hooksS ZHooksD.G0) gh=Prog.MRet (answer,gh)).
  { destruct tgt;unfold tail;eexists;intro gh;first [rewrite GzDcK.dtail_out|rewrite GzDcK.dtail_user];reflexivity. }
  destruct pure as [answer pure].
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 error tail d
    updated tk sy err log answer tk sy err [] s (Error.returned keep site D L R m d lb lib fk gp tp SP lo B p h cap
      current (wz rv) saved updated (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy err log)) Q _).
  - exact oracle.
  - intro l;apply pure.
  - assert (callee:Impl.implMDA R (lift error d) s
    (Error.returned keep site D L R m d lb lib fk gp tp SP lo B p h cap current (wz rv)
      saved updated (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy err log))
    (Walk.gdc_at_msA AddrAS.f_gz_error p cap current (wz rv) (Error.link site) gp tp t0 t1 t2
      (wz p) (wz (Model.code rv)) (wz addr) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP)).
    { apply (Error.call_message resv keep site (Model.code rv) addr (Model.message ans));try assumption.
      - destruct (GzipInflateMessagesA.bounds _ _ row) as [_ [lo' hi']];lia.
      - unfold Model.code,gz_s32;destruct (rv=?Z_MEM_ERROR),(rv=?Z_DATA_ERROR);vm_compute;intuition discriminate.
      - unfold Model.code;destruct (rv=?Z_MEM_ERROR),(rv=?Z_DATA_ERROR);reflexivity.
      - unfold Model.code;destruct (rv=?Z_MEM_ERROR),(rv=?Z_DATA_ERROR);GzGrowS_proof.inE. }
    unfold Impl.implMDA. eapply ITreeAU2.implF_evtF with (P:=fun ms=>ms=
      Walk.gdc_at_msA AddrAS.f_gz_error p cap current (wz rv) (Error.link site) gp tp t0 t1 t2
        (wz p) (wz (Model.code rv)) (wz addr) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
    + exact path.
    + intros ms ->;exact callee.
  - intros ds ps Rx final actual;eapply finish;exact actual.
Qed.

Theorem run tgt f acc g ans D (Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop) :
  let rv:=GzDcL0.drc ans in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in
  reports rv -> depth<=D -> pre resv D budget L R m s d lb lib fk (Error.link (site rv)) sp tp fc lo B ->
  pin -> N.nrl_geoA 144 SP lo -> N.nrl_fpA R 144 SP -> SP<=al_top L -> rw_cells psegsAS m (SP + -144) saved ->
  Z.of_nat (cells_size saved)=144 -> 0<p<2^64 -> physical h -> owned h -> GzReadRunPf.dinv (GzDcL0.dg2c g ans) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall updated gs ds ps Rx final,
    Error.returned (memory rv) (site rv) D L R m d lb lib fk gp tp SP lo B p h cap (status rv mid) (wz rv) saved
      updated gs (updated,ds) ps Rx final ->
    Impl.implMDA Rx (lift (fun _=>GzDcL0.dtail tgt (rv,next,updated)) ds) ps Q final) ->
  Impl.implMDA R (lift (fun hk=>sbind (GzDcL0.dafter hk f cap acc g ans) (GzDcL0.dtail tgt)) d) s Q (start rv).
Proof.
  intros rv h next statuses fits entry pinned geo frame ceiling before width pointer hand live model wf finish.
  apply (message tgt f acc g ans D (memory rv) (site rv) (message_addr rv) (status rv mid) Q);try assumption.
  - unfold Model.reports;fold rv. destruct statuses as [a|[a|a]];tauto.
  - destruct statuses as [->|[->| ->]];first [left;reflexivity|right;reflexivity].
  - apply GzipInflateMessagesA.literal;unfold message_addr,memory,Model.message;fold rv.
    destruct statuses as [->|[->| ->]];unfold RoLitSA.gz_ro_lits;repeat first [left;reflexivity|right].
  - fold rv. destruct statuses as [->|[->| ->]];
      first [eapply (Walk.gz_decomp_res_stream_walkA mid ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
          fr fc m p cap _ R SP frame);solve [left;reflexivity|right;reflexivity]|
          exact (Walk.gz_decomp_res_mem_walkA mid ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap R SP frame)].
Qed.
End Report.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRunPf GzipDecompDiagnosticModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzStateP Pf.GzqRepCellsP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzRepsCA GzCallInstSA RoLitSA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompDataWalkA GzipDecompReportA GzipDecompDiagnosticCallA
   GzipInflateMessagesA GzipAvailFrameA GzipRuntimePinA GzipLookReturnedA GzipDecompJunkA.
Module Data:=GzipDecompDataWalkA.
Module Report:=GzipDecompReportA.
Module Error:=GzipDecompDiagnosticCallA.
Module Msg:=GzipInflateMessagesA.
Module Model:=GzipDecompDiagnosticModel.
Module Junk:=GzipDecompJunkA.
Module N:=GzRdOpsNrLeafPfA.
Module C:=GzCallInstSA.
Module Impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation segs:=psegsAS.
Local Notation pre:=GzipAvailFrameA.pre.
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation budget:=GzOpenS.GZERROR_TICKS.

Lemma fields m table p h z st :
  rep m table p h -> gz_mode h=GZ_READ -> gz_strm h=GzInf z st ->
  gz_s32 (gz_junk h) /\ rw_cells segs m (p+68) [C4 (wz (gz_junk h))] /\
  exists raw, rw_cells segs m (p+184) [C8 (wz raw)] /\
  ((zs_msg z=MSG_NULL /\ raw=0) \/ (zs_msg z<>MSG_NULL /\ In (raw,ZApiMisc.zmsg (zs_msg z)) Msg.rows)).
Proof.
  intros (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & r1 & r2 &
    _ & cells & _ & _ & _ & _ & ranges & (_ & _ & _ & _ & _ & engine) & _) reading stream.
  split;[unfold gz_ranges in ranges;tauto|]. split.
  - pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 12 1 cells) as flag.
    change (rw_cells segs m (p+68) [C4 (wz (GzStateP.pick (GzStateP.gz_rd h) (gz_junk h) jk))]) in flag.
    unfold GzStateP.pick,GzStateP.gz_rd in flag;now rewrite reading,Z.eqb_refl in flag.
  - unfold GzStateA.gz_strm_okA in engine;rewrite stream in engine.
    destruct engine as (HA & st' & seq & S & W & hdr & zs & _).
    destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & (raw & ok & at_msg) & _).
    exists raw;split.
    + replace (p+184) with (p+136+AddrAS.o_z_stream__msg) by (change AddrAS.o_z_stream__msg with 48;lia);exact at_msg.
    + destruct ok as [none|[id present]];[now left|right;split;[unfold MSG_NULL;lia|now apply Msg.row]].
Qed.

Section Data.
Context {rc:runConstT} (resv:list (Z*Z)) (L:alayout) (R:footprint) (m:mem) (s:PStateA) (d:DSA)
   (lb lib:list ablk3) (fk:list ablock) (p cap SP lo B:Z) (gp tp:word) (fr:bvmap 5 word) (fc:bv 32).
Variables (ra mid t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Variables (junk:list byte) (link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word).
Local Notation saved:=(Walk.gdc_spillA junk p++Walk.gdc_savedA v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 link).
Local Notation sp:=(wz (SP + -144)).
Local Notation table:=(bmapA (DState.d_blocks d) lib).
Local Notation pin:=(GzipRuntimePinA.pin segs AciLocaleSA.LOCP_SA m tp).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation start rv:=(Walk.gdc_at_msA (AddrAS.f_gz_decomp+268) p cap mid (wz rv) ra gp tp t0 t1 t2
  a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).

Theorem run tgt f acc g ans D (Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop) :
  let rv:=GzDcL0.drc ans in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in
  rv=Z_DATA_ERROR -> gz_junk h<>1 -> depth<=D ->
  pre resv D budget L R m s d lb lib fk (Error.link 600) sp tp fc lo B ->
  pin -> N.nrl_geoA 144 SP lo -> N.nrl_fpA R 144 SP -> SP<=al_top L -> rw_cells segs m (SP + -144) saved ->
  0<p<2^64 -> rep m table p h -> GzStateBlkA.gz_in_heapA table h (lb++lib) -> GzReadRunPf.dinv (GzDcL0.dg2c g ans) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall updated gs ds ps Rx final,
    Error.returned true 600 D L R m d lb lib fk gp tp SP lo B p h cap (wz rv) (wz rv) saved
      updated gs (updated,ds) ps Rx final ->
    Impl.implMDA Rx (lift (fun _=>GzDcL0.dtail tgt (rv,next,updated)) ds) ps Q final) ->
  Impl.implMDA R (lift (fun hk=>sbind (GzDcL0.dafter hk f cap acc g ans) (GzDcL0.dtail tgt)) d) s Q (start rv).
Proof.
  intros rv h next data active fits entry pinned geo frame ceiling before pointer hand live model wf finish.
  pose proof (Model.handle acc g ans model) as ((rh & _) & _).
  pose proof entry as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & image_ok & _) _].
  destruct (GzipLookReturnedA.fields L R m _ _ lb lib fk p h hp hand rh) as (block & hfp & below & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & free).
  pose proof geo as (gap & align & upper & high & _).
  rewrite (Mem.wa_unsigned (SP + -144) ltac:(unfold HIGHMEM_LO in high;lia)) in stack.
  change (ATOP+4096<=lo) in floor.
  destruct (fields _ _ _ _ _ _ hand (proj1 rh) (GzDcL0.dg2_strm acc g ans))
    as (signed & flag & raw & at_msg & meaning).
  assert (apart:p+248<=SP-144) by lia.
  assert (inputs:Data.gdc_data_preA p (gz_junk h) m R SP lo saved).
  { exact (conj signed (conj flag (conj block (conj (conj before (conj stack (conj image_ok (conj geo frame))))
       (conj (or_introl apart) hfp))))). }
  set (id:=zs_msg (zr_strm (snd (fst ans)))) in *.
  set (addr:=if id=?MSG_NULL then AddrAS.d_gzread____str__6 else raw).
  assert (messages:In (addr,Model.message ans) Msg.rows).
  { unfold addr,Model.message;fold rv id;rewrite data. cbn beta.
    destruct meaning as [[nil _]|[nonnull found]].
    - rewrite nil,Z.eqb_refl;apply Msg.literal;unfold RoLitSA.gz_ro_lits;repeat first [left;reflexivity|right].
    - rewrite (proj2 (Z.eqb_neq _ _) nonnull);exact found. }
  eapply Report.message with (keep:=true)(site:=600)(addr:=addr)(current:=wz rv);try eassumption.
  - unfold Model.reports;fold h rv;tauto.
  - now right.
  - fold rv;rewrite data. unfold Model.code,addr.
    eapply evtF_cut.
    + exact (Walk.gz_decomp_res_data_walkA mid ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap R SP frame).
    + intros ms (b1 & ->). destruct meaning as [[nil ->]|[nonnull found]].
      * rewrite nil,Z.eqb_refl. exact (Data.gz_decomp_data_lit_walkA mid ra gp tp t0 t1 t2 a0 b1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
          fr fc m p cap (gz_junk h) R SP lo junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 inputs active at_msg).
      * rewrite (proj2 (Z.eqb_neq _ _) nonnull).
        apply (Data.gz_decomp_data_msg_walkA mid ra gp tp t0 t1 t2 a0 b1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
          fr fc m p cap (gz_junk h) raw R SP lo junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 inputs active at_msg).
        destruct (Msg.bounds _ _ found) as [_ [pos end_]];unfold SHB in end_;lia.
  - reflexivity.
Qed.
Theorem trailing tgt f acc g ans D T (Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop) :
  let rv:=GzDcL0.drc ans in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in
  rv=Z_DATA_ERROR -> gz_junk h=1 ->
  pre resv D T L R m s d lb lib fk ra sp tp fc lo B ->
  N.nrl_geoA 144 SP lo -> N.nrl_fpA R 144 SP -> rw_cells segs m (SP + -144) saved ->
  rep m table p h -> GzStateBlkA.gz_in_heapA table h (lb++lib) -> GzReadRunPf.dinv (GzDcL0.dg2c g ans) ->
  (forall mx x y,
    rw_cells segs mx (SP + -144) saved -> rep mx table p (Junk.stopped h) ->
    munch (Junk.changes p) m mx -> wmono segs m mx -> mem_inv segs mx -> stk segs mx lo (SP + -144) ->
    Impl.implMDA R (lift (fun _=>GzDcL0.dtail tgt (Z_OK,next,Junk.stopped h)) d) s Q
      (Walk.gdc_at_msA (AddrAS.f_gz_decomp+644) p cap (wz 0) (wz rv) ra gp tp t0 t1 t2
        x y a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx SP)) ->
  Impl.implMDA R (lift (fun hk=>sbind (GzDcL0.dafter hk f cap acc g ans) (GzDcL0.dtail tgt)) d) s Q (start rv).
Proof.
  intros rv h next data is_junk entry geo frame before hand live model finish.
  pose proof (Model.handle acc g ans model) as ((rh & _) & _).
  pose proof entry as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & image_ok & _) _].
  destruct (GzipLookReturnedA.fields L R m _ _ lb lib fk p h hp hand rh)
    as (block & hfp & below & how & avail & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & _).
  pose proof geo as (gap & align & upper & high & _).
  rewrite (Mem.wa_unsigned (SP + -144) ltac:(unfold HIGHMEM_LO in high;lia)) in stack.
  change (ATOP+4096<=lo) in floor.
  destruct (fields _ _ _ _ _ _ hand (proj1 rh) (GzDcL0.dg2_strm acc g ans)) as (_ & flag & _).
  rewrite is_junk in flag.
  assert (inputs:Walk.gdc_data_preA p 1 m R SP lo saved).
  { split;[lia|]. split;[exact flag|]. split;[exact block|].
    split;[exact (conj before (conj stack (conj image_ok (conj geo frame))))|]. split;[left;lia|exact hfp]. }
  assert (eof:exists v,rw_cells segs m (p+88) [C4 (wz v)]).
  { destruct hand as (? & ? & ? & ? & ? & ? & ? & ? & ef & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _).
    exists (GzStateP.pick (GzStateP.gz_rd h) (gz_eof h) ef);exact (GzqRepCellsP.rw_cells_slice segs m p _ 16 1 cells). }
  destruct eof as [ef at_eof].
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun _=>GzDcL0.dtail tgt (Z_OK,next,Junk.stopped h))).
  { rewrite (GzDcL0.dafter_junk _ f cap acc g ans data is_junk);reflexivity. }
  rewrite data in finish |- *. unfold Impl.implMDA. eapply ITreeAU2.implF_evtF.
  - eapply evtF_cut.
    + exact (Walk.gz_decomp_res_data_walkA mid ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap R SP frame).
    + intros ms (u & ->). exact (Walk.gz_decomp_data_copy_walkA mid ra gp tp t0 t1 t2 a0 u a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
        fr fc m p cap (gz_avail_in h) ef (gz_how h) R SP lo junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 inputs avail at_eof how).
  - intros ms (x & y & mx & -> & saved' & empty & eof & look & writes & valid & stack' & mono).
    apply finish;try assumption.
    eapply Junk.stop;[exact hp|exact hand|apply (Error.restrict_to_lib d lib h lb);exact live|exact (proj1 rh)|exact writes|exact mono|exact empty|exact eof|exact look].
Qed.
End Data.

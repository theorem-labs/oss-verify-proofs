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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzipDecompLoopModel GzipLiftReturn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzDcL GzDcL2 GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzStateA ZliftTblA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompPendingA GzipDecompAdvanceA.
Module Pending := GzipDecompPendingA.
Module Advance := GzipDecompAdvanceA.
Module F := Advance.F.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation segs:=psegsAS.
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

Section Iteration.
Context {rc:runConstT} (resv:list (Z*Z)) (L:alayout) (R:footprint) (d:DSA) (s:PStateA)
  (LB LBL:list ablk3) (FK:list ablock) (m:mem).
Variables (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 last t3 t4 t5 t6:word)
  (FR:bvmap 5 word) (fc:bv 32) (SP p lo B base:Z) (g:gzst) (acc:list Z)
  (junk:list byte) (link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word).
Local Notation sp:=(wz (SP + -144)).
Local Notation ret:=(wz (AddrAS.f_gz_decomp+232)).
Local Notation used:=(zlength acc).
Local Notation had:=(2*gz_size g).
Local Notation old:=(bmapA (DState.d_blocks d) LBL).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation frame:=(Walk.gdc_spillA junk p++Walk.gdc_savedA v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 link).
Local Notation arrived:=(Advance.dispatch_post L R d LB LBL FK m gp tp s3 SP p lo B base g junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).

Theorem run (from_head:bool) tgt TB f previous D T (Q:(Z*list Z*gzst)*DSA->PStateA->footprint->machine_state->Prop) :
  Native.INFZ_STACK_A<=D -> 1<=T -> F.pre resv D T L R m s d LB LBL FK ret sp tp fc lo B ->
  In [AMALLOC_PC] (al_U L) -> In [AMALLOC_PC; GZI_UPW_MRA_SA; AddrAS.f_gz_decomp+232] (al_U L) -> Pending.Occupancy.sm_free L FK 0 ->
  Advance.N.nrl_geoA 144 SP lo -> Advance.N.nrl_fpA R 144 SP ->
  rep m old p g -> GzStateBlkA.gz_in_heapA old g (LB++LBL) ->
  GzReadM.gz_rinv g -> GzReadRun.gz_rdW g -> 0<gz_avail_in g ->
  rw_cells segs m (SP + -144) frame -> rw_cells segs m base [CB (length acc) (Stdio.to_bytes acc)] ->
  (exists bo oo k, gz_out g=Some (bo,oo) /\ old bo=Some k /\ LibBlkMapA.ab3_addr k=base) ->
  rw_cells segs m (p+160) [C8 (wz (base+used))] -> rw_cells segs m (p+168) [C4 (wz (had-used))] ->
  GzDcL.IOK tgt f (GzDcL2.LOOPOKc TB f) had previous acc g (ZHooksS.gs0 d) ->
  (forall ans ds ps Rx final,
    let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in let rv:=GzDcL0.drc ans in
    let room:=had-zlength next in
    DState.d_alloc_n ds+GzOpenS.GZERROR_TICKS<2^31 -> GzReadRunPf.dinv (GzDcL0.dg2c g ans) -> In rv [0;1;2;-2;-3;-4;-5] ->
    (rv<>Z_STREAM_ERROR -> rv<>Z_NEED_DICT -> rv<>Z_MEM_ERROR -> rv<>Z_DATA_ERROR ->
     room<>0 -> rv<>Z_STREAM_END -> GzipDecompLoopModel.ready TB f h ds had rv next) ->
    arrived D ds ps Rx h next room rv final ->
    Impl.implMDA Rx (lift (fun hk=>sbind (GzDcL0.dafter hk f had acc g ans) (GzDcL0.dtail tgt)) ds) ps Q final) ->
  Impl.implMDA R (lift (GzDcL.dprogS tgt f had previous acc g) d) s Q
    (GzipFreshDecompA.input_start from_head p had s3 last ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc m SP).
Proof.
  intros depth ticks entry singleton row free geo cover physical owned rinv (wb & wq & ui) positive saved bytes
     (bo & oo & k & out & mapped & base_eq) cursor capacity
     (z & ist & [[ist' zr] hd] & tk & sy & err & log & value2 & tk2 & sy2 & err2 & log2 & stream & oracle & rest &
      dinv & consumed & status & size & room & tick1 & tick2 & left & again) continue.
  set (ans:=((ist',zr),hd)) in *.
  set (infl:=fun (hk:ZHooksS.gzhooks ZHooksS.zgS)=>InflateHead.inflate_hm ivar_16 (ZHooksS.gh_z hk) ist
       (mkZCall (GzReadM.gz_in_bytes g) (had-used) z) 0 gz_header_zero).
  set (tail:=fun a (hk:ZHooksS.gzhooks ZHooksS.zgS)=>sbind (GzDcL0.dafter hk f had acc g a) (GzDcL0.dtail tgt)).
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>sbind (infl hk) (fun a=>tail a hk))).
  { unfold GzDcL.dprogS. rewrite GzDcL0.dloop_S, (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)).
    cbn [sbind sret Prog.mbind]. rewrite (GzDcL0.drest_infl _ f had previous acc 0 g z ist ltac:(lia) ltac:(lia) stream).
    unfold infl,tail,sbind;cbv beta;cbn [fst snd]. fold (zlength acc). change Z_NO_FLUSH with 0.
    rewrite !oracle. reflexivity. }
  assert (destination:exists b o obj,gz_out g=Some (b,o) /\ old b=Some obj /\
    rw_cells segs m (p+160) [C8 (wz (LibBlkMapA.ab3_addr obj+used))] /\ rw_cells segs m (p+168) [C4 (wz (had-used))]).
  { exists bo,oo,k;now rewrite base_eq. }
  destruct (Pending.run_from resv L R d s LB LBL FK m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 last t3 t4 t5 t6
    FR fc SP p lo B used g z ist from_head D T depth ticks entry singleton row free geo cover physical owned rinv wq ui wb stream
    positive ltac:(unfold zlength in *;lia) destination) as (inp & address & locations & native).
  assert (same:address=base).
  { destruct locations as (_bi & _in & b & o & _ki & ko & _off & _ & match_out & _ & match_obj & _ & _ & atbase & _).
    rewrite out in match_out;injection match_out as <- <-. rewrite mapped in match_obj;injection match_obj as <-.
    exact (eq_trans atbase base_eq). }
  subst address.
  pose proof (GzipLiftReturn.returned segs _ _ (ModelA.amallocD resv) ModelA.afreeD R ZHooksD.G0 infl d ans
    tk sy err log s _ _ oracle native) as precise.
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 infl tail d
     ans tk sy err log value2 tk2 sy2 err2 log2 s _ Q _ oracle rest precise).
  intros ds ps Rx ms (returned & exact_state).
  assert (native_depth:0<Native.INFZ_STACK_A) by (vm_compute;congruence).
  assert (nonnegative:0<=D) by lia.
  unfold Impl.implMDA. eapply ITreeAU2.implF_evtF.
  - eapply (Advance.run resv L R d s LB LBL FK m gp tp s3 last SP p lo B inp base g z ist acc junk link
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 D T fc ist' zr hd ds ps Rx ms);
      try assumption.
  - intros final arrived_now.
    change (ZHooksS.gs0 ds=ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy err []) in exact_state.
    injection exact_state as alloc sched cfg system errno.
    apply (continue ans ds ps Rx final ltac:(lia) dinv status);[|exact arrived_now].
    intros stream_ok dict memerr data room_left more. apply (again (GzipDecompLoopModel.plain ds));assumption.
Qed.
End Iteration.

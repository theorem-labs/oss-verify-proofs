(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzReadRunPf GzipDecompLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS GzDcL0 GzDcL GzDcL2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompIterationAU GzipDecompRefillContinueAU.
Import ListNotations. Local Open Scope Z_scope.
Module Continue:=GzipDecompRefillContinueAU. Module Turn:=Continue.Turn. Module Call:=Turn.Call. Module Steps:=Call.Steps.
Module Iter:=GzipDecompIterationAU. Module Walk:=Call.Walk.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation used acc:=(Z.of_nat (length acc)).
Lemma capacity {rc:runConstT} m table p g bo oo k :
  GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m table p g ->
  GzReadM.gz_rhinv g -> gz_out g=Some (bo,oo) -> table bo=Some k -> 2*gz_size g<=ab3_size k.
Proof.
  intros physical (_ & _ & [(sz & _ & absent)|(sz & bi & ii & bo' & oo' & _ & _ & actual & width)] & _) present mapped.
  - congruence.
  - rewrite present in actual;injection actual as <- <-.
    destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & buf & _) & _).
    assert (on:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
    destruct (buf on) as [_ output]. unfold GzLeafStateAU.buf_okA in output;rewrite present in output.
    destruct output as ((obj & find & _ & enough) & _). rewrite mapped in find;injection find as <-;lia.
Qed.

Section Inflation.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (junk:list byte) (link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word).
Local Notation saved p:=(Walk.gdc_spillAU junk p++Walk.gdc_savedAU v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 link).
Theorem run tgt TB f D L R m d lb lib fk gp tp top lo B p g mid previous base acc h gs dx sx Rx ms
    (Q:(Z*list Z*gzst)*DS->ModelA.PStateA->footprint->machine_state->Prop) :
  let cap:=2*gz_size g in
  Iter.Native.INFZ_STACK_A<=D -> In [Base.AMALLOC_PC] (Base.al_U L) ->
  In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) -> Iter.Pending.Occupancy.sm_free L fk 0 ->
  Steps.N.nrl_geoA 160 top lo ->
  Call.returned resv D L R m d lb lib fk gp tp top lo B p g cap mid (wz previous) (saved p) 0 h gs ((0,h),dx) sx Rx ms ->
  Turn.current d dx g h -> 0<gz_avail_in h<2^31 -> GzDcL.IOK tgt f (GzDcL2.LOOPOKc TB f) cap previous acc h (ZHooksS.gs0 dx) ->
  (exists bo oo k,gz_out g=Some (bo,oo) /\ bmapA (DState.d_blocks d) lib bo=Some k /\ ab3_addr k=base) -> rw_cells img m base [CB (length acc) (Stdio.to_bytes acc)] ->
  rw_cells img m (p+160) [C8 (wz (base+used acc))] -> rw_cells img m (p+168) [C4 (wz (cap-used acc))] ->
  (forall mx libx fc' ans ds ps R' final,
    let h':=GzDcL0.dg2 acc h ans in let next:=GzDcL0.dacc acc ans in let rv:=GzDcL0.drc ans in let room:=cap-used next in
    Call.carried resv D L R m d lb lib fk tp top lo B p g (saved p) 0 h sx dx Rx mx libx fc' ->
    DState.d_alloc_n ds+GzOpenS.GZERROR_TICKS<2^31 -> GzReadRunPf.dinv (GzDcL0.dg2c h ans) -> In rv [0;1;2;-2;-3;-4;-5] ->
    (rv<>ZIface.Z_STREAM_ERROR -> rv<>ZIface.Z_NEED_DICT -> rv<>ZIface.Z_MEM_ERROR -> rv<>ZIface.Z_DATA_ERROR ->
      room<>0 -> rv<>ZIface.Z_STREAM_END -> GzipDecompLoopModel.ready TB f h' ds cap rv next) ->
    Iter.Advance.dispatch_post L Rx dx lb libx fk mx gp tp mid top p lo B base h junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      D ds ps R' h' next room rv final ->
    impl R' (lift resv (fun hk=>ZIface.sbind (GzDcL0.dafter hk f cap acc h ans) (GzDcL0.dtail tgt)) ds) ps Q final) ->
  impl Rx (lift resv (GzDcL.dprogS tgt f cap previous acc h) dx) sx Q ms.
Proof.
  intros cap depth singleton row free geo
    (_ & _ & _ & _ & _ & _ & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & lx & cut & resources)
    facts positive iok dest held cursor room finish.
  destruct dest as (bo & oo & obj & out & mapped & base_eq).
  pose proof facts as (_ & _ & _ & _ & tick & _ & rinv & rdw & _ & (size & _ & out_eq & _) & _).
  pose proof resources as (_ & _ & owned & hand & maps & _ & _ & frame & cover & again).
  assert (new_out:gz_out h=Some (bo,oo)) by now rewrite out_eq.
  assert (new_map:bmapA (DState.d_blocks dx) lx bo=Some obj)
    by now rewrite (maps bo (Continue.output_block _ _ _ out) (Continue.output_block _ _ _ new_out)).
  pose proof (capacity _ _ p h _ _ _ (proj1 (proj1 hand)) (proj1 (proj1 rinv)) new_out new_map) as bound.
  pose proof iok as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fits & _).
  destruct (Continue.output resv D L R m d lb lib fk tp top lo B p g (saved p) 0 h sx dx Rx mx lx fc base acc cap
    resources facts ltac:(exists bo,oo,obj;repeat split;try assumption;unfold cap in fits;lia) held cursor room)
    as (_ & bytes' & cursor' & room').
  destruct (again (wz (AddrAUS.f_gz_decomp+252)) 1 eq_refl tick) as [entry pin].
  assert (cap_eq:cap=2*gz_size h) by (unfold cap;now rewrite size).
  rewrite cap_eq in iok,room',finish |- *.
  unfold Steps.reached in cut;cbv zeta in cut;rewrite (proj2 (Z.eqb_neq (gz_avail_in h) 0) ltac:(lia)) in cut.
  cbn [Z.eqb] in cut. rewrite cap_eq in cut;subst ms.
  eapply (Iter.run resv L Rx dx sx lb lx fk mx Steps.link gp tp u0 u1 u2 (wz p) (wz 0) b2 b3 b4 b5 b6 b7 mid (wz previous)
    u3 u4 u5 u6 fr fc top p lo B base h acc junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 false tgt TB f previous D 1 Q).
  all: try assumption.
  - lia.
  - exact (proj1 (proj1 hand)).
  - exact (proj1 rinv).
  - lia.
  - exists bo,oo,obj;auto.
  - intros ans ds ps R' final; cbv zeta; intros budget valid status next arrived.
    exact (finish mx lx fc ans ds ps R' final resources budget valid status next arrived).
Qed.
End Inflation.

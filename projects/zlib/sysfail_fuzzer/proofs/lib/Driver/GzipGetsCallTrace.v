(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsResult GzReadM GzRdSFuel GzBytesS SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsRunSF GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg AddrAS GzWriteSA GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsLineA GzipGetsOneModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg AddrAUS GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsLineAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Local Ltac reader message :=
  intros mode [[rep [read _]] [ids _]];
  destruct (read mode) as (rh & window & ui & wb & _);
  do 18 destruct rep as [? rep];
  destruct rep as (_ & _ & _ & _ & _ & _ & ranges & rest & _);
  split;[split|exact (GzBytesS.gz_ranges_bytes _ ranges)];
  [split;[exact (proj1 (stdpp.base.NoDup_ListNoDup _) ids)|];split;[now left|];split|
   intros _;exact (conj window (conj ui wb))];
  [destruct rh as (_ & _ & [[_ arrays]|[size _]] & _);[auto|lia]|
   destruct rest as (_ & _ & _ & msg & _);intro error;unfold message in msg;destruct (gz_msg _) eqn:kind;
   [reflexivity|cbn in msg;destruct msg as [other _];congruence]].

Lemma asan_reader m d lib p g : gz_mode g=GZ_READ ->
  GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d lib p g ->
  GzRdDinvS.rd_entry g /\ gz_bytes_ok g.
Proof. reader GzStateA.msg_okA. Qed.

Lemma combined_reader m d lib p g : gz_mode g=GZ_READ ->
  GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA m d lib p g ->
  GzRdDinvS.rd_entry g /\ gz_bytes_ok g.
Proof. reader GzStateAU.msg_okA. Qed.

Definition result n out h := match out with
  | None=>True
  | Some raw=>gz_skip h=0 /\ exists bytes,raw=bytes++[0] /\ GzipGetsResult.line bytes /\
      (bytes=[] -> n=1) /\ Forall (fun x=>0<=x<256) bytes /\ Z.of_nat (length raw)<=n
  end.

Definition replay {rc:runConstT} resv gh (out:option (list Z)*gzst) : MD PStateA AsanCtrl.aptr zt zobj _ :=
  bindD (ZHooksD.replayD (amallocD resv) afreeD (rev (ZHooksS.gs_log gh))) (fun _=>
  bindD (modifyD (fun d=>sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys gh)) (ZHooksS.gs_errno gh)))
    (ZHooksS.gs_tick gh))) (fun _=>retD out)).

Theorem model {rc:runConstT} resv (d:DS) g n :
  GzRdDinvS.rd_entry g -> gz_bytes_ok g -> SysState.sys_wf (zt_sys (d_t d)) -> 0<=n ->
  exists out h gh, result n out h /\ forall s, SA_A43_proof.mGG43 resv n g d s=replay resv gh (out,h) d s.
Proof.
  intros entry bytes wf width.
  destruct (GzGetsRunSF.gzgets_runSF_closed g n (GzRdSFuel.GZ_RD_SFUEL g) entry bytes width) as [j run].
  destruct (run (ZHooksS.gs0 d) wf) as ([out h] & gh & log & trace & _ & _ & _ & _ & _ & _ & _ & _ & _ & shape).
  exists out,h,gh. split.
  - destruct out as [raw|];[|exact I].
    destruct (GzipGetsResult.success ZHooksD.G0 GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL
      n g _ raw h gh trace) as (cleared & data & end0 & newline & one).
    destruct (shape raw eq_refl) as (payload & tail0 & octets & bound).
    rewrite end0 in tail0;apply app_inv_tail in tail0;subst payload. split;[exact cleared|].
    exists data;tauto.
  - intro s. unfold SA_A43_proof.mGG43,ZHooksS.zliftS;cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd].
    rewrite trace;reflexivity.
Qed.



Theorem selected {rc:runConstT} resv sc (d:DS) i e g b dx :
  fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) ->
  GzipGetsOneModelA.Input.length_arg d=(b,dx) -> GzRdDinvS.rd_entry g -> gz_bytes_ok g ->
  SysState.sys_wf (zt_sys (d_t dx)) ->
  exists out h gh, result (Z.of_N b) out h /\ forall s,
    ZArmsModelSA.ZSTEPSA resv sc 43%N d s=
      bindD (replay resv gh (out,h)) (GzipGetsCallModel.after_call (Z.of_N b) i (h_n e)) dx s.
Proof.
  intros pick payload length_arg entry bytes wf.
  destruct (model resv dx g (Z.of_N b) entry bytes wf ltac:(lia)) as (out & h & gh & shape & call).
  exists out,h,gh;split;[exact shape|]. intro s.
  rewrite (GzipGetsCallModel.selected_model resv sc d s i e g b dx pick payload length_arg).
  unfold bindD,mbind;now rewrite call.
Qed.

Local Lemma raw_facts n raw h : result n (Some raw) h -> n<=32768 ->
  In 0 raw /\ Forall (fun x=>0<=x<256) raw /\ zlength raw<=32768.
Proof.
  intros (_ & bs & -> & _ & _ & octets & width) upper. split;[apply in_or_app;right;now left|].
  split;[apply Forall_app;split;[exact octets|constructor;[lia|constructor]]|unfold zlength;lia].
Qed.

Lemma asan_line m out h n : result n out h -> n<=32768 ->
  (forall raw,out=Some raw -> bytes_at DASImg.psegsAS m AddrAS.d_sc_io (to_bytes raw)) -> GzipGetsLineA.line m out.
Proof.
  destruct out as [raw|];[|easy]. intros shape limit data.
  destruct (raw_facts _ _ _ shape limit) as (nul & octets & width).
  exact (conj nul (conj octets (conj width (data raw eq_refl)))).
Qed.

Lemma combined_line m out h n : result n out h -> n<=32768 ->
  (forall raw,out=Some raw -> bytes_at DAUSImg.psegsAUS m AddrAUS.d_sc_io (to_bytes raw)) -> GzipGetsLineAU.line m out.
Proof.
  destruct out as [raw|];[|easy]. intros shape limit data.
  destruct (raw_facts _ _ _ shape limit) as (nul & octets & width).
  exact (conj nul (conj octets (conj width (data raw eq_refl)))).
Qed.

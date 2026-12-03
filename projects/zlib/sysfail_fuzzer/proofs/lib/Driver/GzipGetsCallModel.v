(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneModelA GzipGetcInvokeA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).
Local Open Scope Z_scope.

Definition after_call len i serial (result:option (list Z)*gzst) : MDA Z :=
  let '(out,g):=result in
  bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore i K_GZ (ZO_gz g) serial) (fun _=>
    bindD (SA_A43_proof.mNT43 len (match out with None=>1 | Some _=>0 end) (GzqS.gz_errnum g) (GzqS.gzeof_m g)) (fun _=>
    match out with None=>retD DSL_LIBERR | Some bytes=>bindD (SA_A43_proof.mRP43 bytes) (fun _=>retD DSL_OK) end)).

Lemma selected_model {rc:runConstT} resv sc (d:DS) s i e g b dx :
  fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> GzipGetsOneModelA.Input.length_arg d=(b,dx) ->
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=
    bindD (SA_A43_proof.mGG43 resv (Z.of_N b) g) (after_call (Z.of_N b) i (h_n e)) dx s.
Proof.
  intros chosen payload arg. pose proof (proj1 (GzipGetsOneModelA.selector d)) as next.
  assert (pick:GzipGetsOneModelA.Calc.hgetDA K_GZ d=(Some (i,e),GzipGetsOneModelA.Input.next d))
    by (destruct (GzipGetsOneModelA.Calc.hgetDA K_GZ d);cbn [fst snd] in chosen,next;congruence).
  change (GzGetsArmS.op_gz_gets (amallocD resv) afreeD psa_so set_so_psa d s=
    bindD (SA_A43_proof.mGG43 resv (Z.of_N b) g) (after_call (Z.of_N b) i (h_n e)) dx s).
  unfold GzGetsArmS.op_gz_gets,bindD,mbind. rewrite GzipGetsOneModelA.Calc.dsl_hget_runA,pick.
  cbn [mret ITree.ebind ITree.bind fst snd]. rewrite GzipGetsOneModelA.Calc.dsl_bounded_runA.
  fold (GzipGetsOneModelA.Input.length_arg d). rewrite arg. cbn [mret ITree.ebind ITree.bind fst snd]. now rewrite payload.
Qed.


Lemma reached_reader (d:DS) i e g : DriverGzipFrames.slots (d_h d) -> GzipGetsCases.remaining d ->
  fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) ->
  gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\ 0<gz_want g.
Proof.
  intros [eof size] (j & f & h & chosen & stored & nonzero & allowed & _) picked payload.
  rewrite picked in chosen;injection chosen as <- <-. rewrite payload in stored;injection stored as <-.
  assert (read:gz_mode g=GZ_READ) by
    (destruct (Z.eq_dec (gz_mode g) GZ_READ);[assumption|exfalso;apply allowed;now left]).
  pose proof (proj2 (GzipGetsOneModelA.selector d)) as table;rewrite picked in table.
  destruct table as [_ selected]. rewrite <-selected in payload.
  destruct (size i g payload read) as [fresh want].
  exact (conj read (conj (conj (eof i g payload read) fresh) want)).
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Decidable.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzGetsM GzipGetsFileLoop GzipReadAtSkipBufferModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCases GzipGetsRejectedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof GzipReadOperationA GzipGetsNullOperationA
  GzipGetsOneOperationA GzipGetsOneModelA GzipGetsBufferedModelA GzipGetsBufferedOperationA GzipGetsBufferedDispatchA
  GzipGetsFileLoopOperationA GzipGetsFileLoopDispatchA GzipGetsBufferedFileDispatchA GzipGetsSkipFileDispatchA
  GzipGetsSkipBufferedDispatchA GzipGetsSkipOneDispatchA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation arg d := (GzipGetsOneModelA.Input.length_arg d).
Local Notation pick d := (fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)).

Local Ltac match_handle pick payload chosen value :=
  rewrite pick in chosen;injection chosen as <- <-;rewrite payload in value;injection value as <-.

Local Lemma completion result : decidable (exists line final next errno,result=GzipGetsFileLoop.Done line final next errno).
Proof.
  destruct result as [line final next errno| |];[left;exists line,final,next,errno;reflexivity|right|right];
    intros (? & ? & ? & ? & bad);discriminate.
Qed.

Local Lemma empty_case (d:DS) i e g : pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> decidable (GzipGetsFileLoopOperationA.selected d).
Proof.
  intros chosen payload. unfold GzipGetsFileLoopOperationA.selected. destruct (arg d) as [b dx].
  set (n:=Z.of_N b). set (result:=GzipGetsFileLoop.collect (Z.to_nat (n-1)) (n-1) [] g (zt_sys (d_t dx))).
  assert (active:decidable (1<n /\ GzipGetsFileLoop.ready g)) by (unfold GzipGetsFileLoop.ready;GzipGetsCases.decide_fields).
  destruct (dec_and _ _ active (completion result)) as [[[wide ready] done]|other].
  - left;exists i,e,g. exact (conj chosen (conj payload (conj wide (conj ready done)))).
  - right;intros (j & f & h & selected & value & wide & ready & done).
    match_handle chosen payload selected value;exact (other (conj (conj wide ready) done)).
Qed.

Local Lemma selected_case case (d:DS) i e g :
  pick d=Some (i,e) -> h_p e=Some (ZO_gz g) ->
  (forall n dx, decidable (exists line final next errno,case n g dx line final next errno)) ->
  decidable (GzipGetsFileLoopOperationA.selected_for case d).
Proof.
  intros chosen payload decide. unfold GzipGetsFileLoopOperationA.selected_for. destruct (arg d) as [b dx].
  assert (width:decidable (1<Z.of_N b)) by GzipGetsCases.decide_fields.
  destruct (dec_and _ _ width (decide (Z.of_N b) dx)) as [[wide (line & final & next & errno & result)]|other].
  - left;exists i,e,g,line,final,next,errno. exact (conj chosen (conj payload (conj wide result))).
  - right;intros (j & f & h & line & final & next & errno & sel & value & wide & result).
    match_handle chosen payload sel value;apply other;split;[exact wide|now exists line,final,next,errno].
Qed.

Local Lemma selected_result guard result case :
  decidable guard ->
  (forall line final next errno,case line final next errno <-> guard /\ result=GzipGetsFileLoop.Done line final next errno) ->
  decidable (exists line final next errno,case line final next errno).
Proof.
  intros test eqn. destruct (dec_and _ _ test (completion result)) as [[active (line & final & next & errno & done)]|other].
  - left;exists line,final,next,errno. apply eqn;auto.
  - right;intros (line & final & next & errno & found). apply eqn in found as [active done].
    apply other;split;[exact active|now exists line,final,next,errno].
Qed.

Local Lemma occupied_result n g dx :
  decidable (exists line final next errno,GzipGetsBufferedFileDispatchA.refills n g dx line final next errno).
Proof.
  set (left:=n-1). set (prefix:=GzipBufferedGets.chunk g left). set (drained:=GzGetsM.gz_x_consume (gz_have g) g).
  apply (selected_result (GzipBufferedGets.accepted g /\ 0<gz_have g<left /\ GzGetsM.eol_index prefix 0=None /\ GzipGetsFileLoop.ready drained)
    (GzipGetsFileLoop.collect (Nat.pred (Z.to_nat left)) (left-gz_have g) prefix drained (zt_sys (d_t dx))) (GzipGetsBufferedFileDispatchA.refills n g dx)).
  - assert (miss:decidable (GzGetsM.eol_index prefix 0=None)) by
      (destruct (GzGetsM.eol_index prefix 0);[right;discriminate|now left]).
    repeat apply dec_and;first [exact miss|apply GzipGetsCases.accepted|unfold GzipGetsFileLoop.ready;GzipGetsCases.decide_fields].
  - intros. unfold GzipGetsBufferedFileDispatchA.refills. fold left prefix drained;tauto.
Qed.

Local Lemma occupied_case (d:DS) i e g : pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> decidable (GzipGetsBufferedFileDispatchA.selected d).
Proof. intros chosen payload. apply (selected_case _ d i e g chosen payload). intros;apply occupied_result. Qed.

Local Lemma skipped_case (d:DS) i e g : pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> decidable (GzipGetsSkipFileDispatchA.selected d).
Proof.
  intros chosen payload. apply (selected_case _ d i e g chosen payload). intros n dx.
  set (h:=GzipReadAtSkipBufferModel.skipped g).
  assert (allowed:decidable (0<gz_skip g<=gz_have g /\ gz_again g=0)) by GzipGetsCases.decide_fields.
  set (result:=GzipGetsFileLoop.collect (Z.to_nat (n-1)) (n-1) [] h (zt_sys (d_t dx))).
  assert (supply:decidable (exists line final next errno,if gz_have h=?0 then
    GzipGetsFileLoop.ready h /\ result=GzipGetsFileLoop.Done line final next errno else GzipGetsBufferedFileDispatchA.refills n h dx line final next errno)).
  { destruct (gz_have h=?0);[|apply occupied_result].
    eapply (selected_result (GzipGetsFileLoop.ready h) result);[unfold GzipGetsFileLoop.ready;GzipGetsCases.decide_fields|intros;tauto]. }
  unfold GzipGetsSkipFileDispatchA.refills. fold h result.
  destruct (dec_and _ _ allowed supply) as [[[covered again] (line & final & next & errno & run)]|no].
  - left;exists line,final,next,errno;exact (conj covered (conj again run)).
  - right;intros (line & final & next & errno & covered & again & run).
    apply no;split;[exact (conj covered again)|now exists line,final,next,errno].
Qed.

Local Lemma skip_line_case (d:DS) i e g : pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> decidable (GzipGetsSkipBufferedDispatchA.selected d).
Proof.
  intros chosen payload. apply (selected_case _ d i e g chosen payload). intros n dx.
  set (h:=GzipReadAtSkipBufferModel.skipped g).
  assert (test:decidable (gz_again g=0 /\ 0<gz_skip g<gz_have g /\
    (n-1<=gz_have h \/ In 10 (GzipBufferedGets.chunk h (n-1))))) by GzipGetsCases.decide_fields.
  unfold GzipGetsSkipBufferedDispatchA.buffered;fold h. destruct test as [(again & short & stop)|no].
  - left;exists (GzipGetsBufferedModelA.contents n h),(GzipGetsBufferedModelA.after n h),(zt_sys (d_t dx)),(zt_errno (d_t dx));auto 8.
  - right;intros (line & final & next & errno & again & short & stop & _);exact (no (conj again (conj short stop))).
Qed.

Local Lemma skip_one_case (d:DS) i e g :
  pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> decidable (GzipGetsSkipOneDispatchA.selected d).
Proof.
  intros chosen payload. unfold GzipGetsSkipOneDispatchA.selected.
  destruct (N.eq_dec (fst (arg d)) 1) as [one|other];[|right;intros [bad _];contradiction].
  assert (fields:decidable (gz_mode g=GZ_READ /\ gz_again g=0 /\ 0<gz_skip g<=gz_have g))
    by GzipGetsCases.decide_fields.
  destruct fields as [ok|no].
  - left;split;[exact one|exists i,e,g;exact (conj chosen (conj payload ok))].
  - right;intros [_ (j & f & h & selected & value & ok)].
    match_handle chosen payload selected value;exact (no ok).
Qed.

Definition outside_loop d := GzipGetsCases.remaining d /\
  ~GzipGetsFileLoopOperationA.selected d /\ ~GzipGetsBufferedFileDispatchA.selected d /\
  ~GzipGetsSkipFileDispatchA.selected d /\ ~GzipGetsSkipBufferedDispatchA.selected d /\
  ~GzipGetsSkipOneDispatchA.selected d.

Local Lemma file_cases {rc:runConstT} resv d (later:GzipGetsCases.remaining d)
    (rest:outside_loop d -> GzipReadOperationA.at_input resv 43%N d) :
  GzipReadOperationA.at_input resv 43%N d.
Proof.
  pose proof later as (i & e & g & chosen & value & _).
  destruct (empty_case d i e g chosen value) as [done|empty];[exact (GzipGetsFileLoopDispatchA.operation resv d done)|].
  destruct (occupied_case d i e g chosen value) as [done|occupied];[exact (GzipGetsBufferedFileDispatchA.operation resv d done)|].
  destruct (skipped_case d i e g chosen value) as [done|skip];[exact (GzipGetsSkipFileDispatchA.operation resv d done)|].
  destruct (skip_line_case d i e g chosen value) as [done|line];[exact (GzipGetsSkipBufferedDispatchA.operation resv d done)|].
  destruct (skip_one_case d i e g chosen value) as [done|one];[exact (GzipGetsSkipOneDispatchA.operation resv d done)|].
  exact (rest (conj later (conj empty (conj occupied (conj skip (conj line one)))))).
Qed.

Theorem remaining_at {rc:runConstT} resv d
    (rest:outside_loop d -> GzipReadOperationA.at_input resv 43%N d) :
  GzipReadOperationA.at_input resv 43%N d.
Proof.
  intros F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top blk fp mem len frame fake inv room bits reserved gp0 tp0 frm cap gz kit.
  destruct (GzipGetsCases.cases d ltac:(GzipGetsCases.type_selected mem
    constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)))
    as [(item & early)|[one|[buffer|later]]].
  - eapply (SA_A37_proof.implMDA_ext37 R _ (GzipGetsRejectedDispatch.early_result d item)).
    + intro;apply (GzipGetsRejectedDispatch.early_equation resv AddrAS.d_sc_io d item);first [exact early|exact inv|apply cap;lia].
    + eapply (GzipGetsNullOperationA.run resv d item early);eassumption.
  - eapply (GzipGetsOneOperationA.operation resv F FB R d);first [eassumption|exact (conj gz one)].
  - eapply (GzipGetsBufferedOperationA.operation resv (GzipGetsBufferedDispatchA.callee resv) d buffer);eassumption.
  - eapply (file_cases resv d later rest);eassumption.
Qed.

Theorem remaining_loop {rc:runConstT} resv
    (rest:forall d,outside_loop d -> GzipReadOperationA.at_input resv 43%N d) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.operation resv 43%N.
Proof. intros F FB R d. exact (remaining_at resv d (rest d) F FB R). Qed.

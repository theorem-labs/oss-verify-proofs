(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Decidable.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOneModelA GzipGetsFilePostA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsCallModel GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsPublicEntryAU DriverAstrGetsContextAU GzipGetsLineAU
  DriverAstrScopedOperationAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsOperandsA GzipGetsBufferedModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU
  DriverAstrOperationsAU DriverAstrRepAU DriverAstrHandleAU DriverAstrBoundedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsRejectedDispatch GzipGetsCases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRejected.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNullOperationAU GzipGetsNullReturnAU DriverAstrGetsOneAU DriverAstrGetsBufferedAU GzipGetsBufferedDispatchAU GzipPrintfPreservationAU.
Local Open Scope Z_scope.

Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pick d := (fst (ArmKitM1SA.hgetDA K_GZ d)).

Definition on_input (d:dstate AsanCtrl.aptr zt zobj) : Prop :=
  ltac:(let T:=eval hnf in (DriverAstrOperationsAU.at_dispatch resv 43%N) in
    lazymatch T with forall F FB R dx,@?rest F FB R dx => exact (forall F FB R,rest F FB R d) end).

Local Lemma library_frame : GzipGetsNullReturnAU.library_frame DriverAstrRepAU.rep.
Proof.
  intros F R d s m c cells. apply DriverAstrRepAU.cells in cells as [old valid]. split;[exact old|].
  intros Rx dx sx mx cx after keep. apply DriverAstrRepAU.cells. exact (conj after (keep valid)).
Qed.

Theorem early d item : GzipGetsRejectedDispatch.early d item -> on_input d.
Proof.
  intros selected F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mc len (frame & _ & _) fake inv room bits res gp0 tp0 form cap (gzip & _) kit.
  eapply (BufferContractAU.implMDA_ext37 R _ (GzipGetsRejectedDispatch.early_result d item)).
  - intro;apply (GzipGetsRejectedDispatch.early_equation resv AddrAUS.d_sc_io d item);first [apply cap;lia|assumption].
  - eapply (GzipGetsNullOperationAU.run_for DriverAstrRepAU.rep DriverAstrHandleAU.get DriverAstrBoundedAU.read library_frame resv d item selected);eassumption.
Qed.

Theorem missing d : pick d=None -> on_input d.
Proof. apply (early d None). Qed.

Definition selected_read (d:dstate AsanCtrl.aptr zt zobj) :=
  exists i e g,pick d=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
    fst (GzipGetsOperandsA.length_arg d)<>0%N /\ ~GzipGetsRejected.rejected g.

Theorem remaining_early (read:forall d,selected_read d -> on_input d) : DriverAstrOperationsAU.at_dispatch resv 43%N.
Proof.
  intros F FB R d. destruct (pick d) as [[i entry]|] eqn:found;[|exact (missing d found F FB R)].
  intros s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv room bits res gp0 tp0 form cap gzip kit.
  assert (typed:forall e,In e (d_h d) -> h_kind e=K_GZ -> exists g,h_p e=Some (ZO_gz g))
    by (GzipGetsCases.type_selected mem constr:(DriverAstrRepAU.kinds)).
  destruct (GzipGetsCases.selected_in d i entry found) as (inside & kind).
  destruct (typed entry inside kind) as (g & payload).
  destruct (N.eq_dec (fst (GzipGetsOperandsA.length_arg d)) 0%N) as [zero|positive].
  - eapply (early d (Some g));try eassumption. exists i,entry;repeat split;auto. left;rewrite zero;reflexivity.
  - assert (guard:decidable (GzipGetsRejected.rejected g)) by (unfold GzipGetsRejected.rejected;GzipGetsCases.decide_fields).
    destruct guard as [reject|accepted].
    + eapply (early d (Some g));try eassumption. exists i,entry;repeat split;auto. now right.
    + eapply (read d);try eassumption. exists i,entry,g;auto.
Qed.

Theorem one d : GzipGetsCases.one d -> on_input d.
Proof.
  intros accepted F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len (stack & _ & _) fake inv room bits res gp0 tp0 form cap (gzip & _) kit.
  eapply (DriverAstrGetsOneAU.operation resv d accepted);eassumption.
Qed.

Theorem remaining_one (read:forall d,selected_read d -> ~GzipGetsCases.one d -> on_input d) :
  DriverAstrOperationsAU.at_dispatch resv 43%N.
Proof.
  apply remaining_early. intros d selected. destruct selected as (i & e & g & found & payload & size & allowed).
  destruct (N.eq_dec (fst (GzipGetsOperandsA.length_arg d)) 1%N) as [single|more].
  - destruct (GzipGetsCases.accepted g) as [ready|outside].
    + apply one. split;[exact single|]. intros j f h choice value.
      rewrite found in choice;injection choice as <- <-. rewrite payload in value;injection value as <-. exact ready.
    + apply read;[exists i,e,g;auto|]. intros [_ fits]. exact (outside (fits i e g found payload)).
  - apply read;[exists i,e,g;auto|]. intros [single _];contradiction.
Qed.

Local Lemma buffered_callee : DriverAstrGetsBufferedAU.callee resv.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms ctx (fp & mem & real & fake) room slot kind value ready len form runtime call.
  apply DriverAstrRepAU.cells in mem as [ordinary format].
  eapply evtF_mono.
  - exact (GzipGetsBufferedDispatchAU.callee_with_frame resv F FB R d0 d s m c sv i e g p n fc ms
      ctx (conj fp (conj ordinary (conj real fake))) room slot kind value ready len form runtime call).
  - intros last ((cx & mx & s9 & s10 & (fx & cells & saved & faked) & inv & sel & kept & line & ret) & heap & mono & writes).
    assert (same:ms_mem last=mx).
    { unfold BufferContractAU.ret37 in ret. repeat lazymatch type of ret with ex _ => let x:=fresh in destruct ret as [x ret] end. now rewrite ret. }
    rewrite same in writes,mono.
    exists cx,mx,s9,s10. split;[|exact (conj inv (conj sel (conj kept (conj line ret))))].
    split;[exact fx|]. split;[|exact (conj saved faked)]. apply DriverAstrRepAU.cells;split;[exact cells|].
    eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono| |exact format].
    destruct ctx as (ok & top & _). pose proof ok as (_ & low & depth & _). pose proof (@ATOP_lo rc).
    assert (image:AddrAUS.d_sc_astr+40001<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
    assert (above:AddrAUS.d_sc_astr+40001<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
    assert (apart:AddrAUS.d_sc_io+32769<=AddrAUS.d_sc_astr \/ AddrAUS.d_sc_astr+40001<=AddrAUS.d_sc_io)
      by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
    unfold ARM_STACK_A,SAU_DS_FRAME in depth,top;cbn [disjoint_from fst snd];intuition lia.
Qed.

Theorem buffered d : GzipGetsBufferedModelA.selected d -> on_input d.
Proof.
  intros accepted F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len (stack & _ & _) fake inv room bits res gp0 tp0 form cap (gzip & _) kit.
  eapply (DriverAstrGetsBufferedAU.operation resv buffered_callee d accepted);eassumption.
Qed.

Theorem remaining_buffered (read:forall d,GzipGetsCases.remaining d -> on_input d) :
  DriverAstrOperationsAU.at_dispatch resv 43%N.
Proof.
  apply remaining_one. intros d (i & e & g & found & value & positive & allowed) more.
  set (n:=Z.of_N (fst (GzipGetsOperandsA.length_arg d))).
  destruct (GzipGetsCases.available n g) as [ready|short].
  - apply buffered. exists i,e,g;auto.
  - apply read. exists i,e,g;split;[exact found|]. split;[exact value|]. split;[lia|].
    split;[exact allowed|]. split;[|exact short]. intros [single accepted]. apply more. split;[unfold n in single;lia|].
    intros j f h choice data. rewrite found in choice;injection choice as <- <-.
    rewrite value in data;injection data as <-. exact accepted.
Qed.

Theorem remaining (live:forall d,pick d<>None -> on_input d) : DriverAstrOperationsAU.at_dispatch resv 43%N.
Proof.
  apply remaining_early. intros d (i & entry & g & found & _). apply live;congruence.
Qed.
 
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation rep := DriverAstrRepAU.rep.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation state := (GzipGetsPublicEntryAU.state_for rep).
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Definition call_return F FB R d0 m sv i serial p len (r:(option (list Z)*gzst)*DS) sy Ry ms :=
  let '((out,g),dy):=r in let filed:=SA_A43_proof.hs43 dy i g serial in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Ry /\ exists c my k fc s9 s10,
    state F FB Ry filed sy my c sv /\ SA_A43_proof.room43 d0 k filed /\ 0<=k<=60 /\
    SA_A43_proof.gzslot43 filed c i g p /\ (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m my /\ GzipGetsLineAU.line my out /\ frm0 fc /\
    BufferContractAU.ret37 F FB (wz 2) DriverAstrGetsContextAU.SA43_RET_GETS
      (wz (match out with None=>0 | Some _=>AddrAUS.d_sc_io end))
      (wz len) (wz p) (wz (FB+208)) s9 s10 (wz (V_A F)) fc my ms.

Definition call_for (domain:DS->gzst->Prop) := forall F FB R d0 d s m c sv i e g p b fc ms,
  domain d0 g -> GzipGetsOperandsA.length_arg d0=(b,d) ->
  pick d0=Some (i,e) -> h_p e=Some (ZO_gz g) -> h_kind e=K_GZ ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> state F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  SA_A43_proof.hslot43 d c i e p -> GzBoundS.gz_runU (d_steps d-1) g -> 0<Z.of_N b<=32768 -> frm0 fc ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx /\
             presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx m) -> GzipGetsPublicEntryAU.callsite F FB p (Z.of_N b) fc m ms ->
  implMDA R (SA_A43_proof.mGG43 resv (Z.of_N b) g d) s (call_return F FB R d0 m sv i (h_n e) p (Z.of_N b)) ms.

Definition pending_call := call_for (fun d _=>GzipGetsCases.remaining d).
Definition reached_call := call_for (fun d g=>GzipGetsCases.remaining d /\ gz_mode g=GZ_READ /\
  GzipGetcInvokeAU.conditions g /\ 0<gz_want g).

Lemma reached_from_pending (call:pending_call) : reached_call.
Proof.
  intros F FB R d0 d s m c sv i e g p b fc ms [outside _].
  exact (call F FB R d0 d s m c sv i e g p b fc ms outside).
Qed.

Local Lemma from_call_for domain (gets:call_for domain) d :
  (forall i e g, pick d=Some (i,e) -> h_p e=Some (ZO_gz g) -> domain d g) ->
  GzipGetsCases.remaining d -> on_input d.
Proof.
  intros selected outside F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) saved (real & _ & _) fake inv room bits reserved -> -> form cap (gzip & _) kit.
  pose proof outside as (i & e & g & chosen & payload & positive & _).
  destruct (GzipGetsOperandsA.length_arg d) as [b dx] eqn:args. cbn [fst] in positive.
  assert (ctx:DriverAstrGetsContextAU.ctx resv F FB sv) by exact (conj ok (conj top (conj block (conj saved reserved)))).
  assert (st:state F FB R d s m c sv) by exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid real)) fake))).
  assert (room0:SA_A43_proof.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply BufferContractAU.implMDA_prefix37. eapply evtF_cut.
  { eapply (GzipGetsPublicEntryAU.enter_for rep DriverAstrHandleAU.get DriverAstrBoundedAU.read);eassumption. }
  intros ms prefix. unfold GzipGetsPublicEntryAU.exit_for in prefix;rewrite args,chosen in prefix.
  destruct prefix as (cx & fx & mx & formx & roomx & statex & keep & width & p & slot & site).
  pose proof (proj2 (GzipGetsOneModelA.selector d)) as entry;rewrite chosen in entry. destruct entry as [index original].
  pose proof (proj2 (GzipGetsFilePostA.entry_bound d dx i g roomx index ltac:(now rewrite original))) as bound.
  apply evtF_done. eapply (BufferContractAU.implMDA_ext37 R _
    (bindD (SA_A43_proof.mGG43 resv (Z.of_N b) g) (GzipGetsCallModel.after_call (Z.of_N b) i (h_n e)) dx)).
  { intro sy;rewrite GzipModel.capped_step by (first [lia|apply cap;lia]). now apply GzipGetsCallModel.selected_model. }
  eapply BufferContractAU.implMDA_bindD37.
  { exact (gets F FB R d dx s mx cx sv i e g p b fx ms (selected i e g chosen payload) args chosen payload (GzipGetsOneModelA.selected_kind d i e chosen)
      ctx statex roomx slot bound ltac:(lia) formx (ex_intro _ m (conj kit keep)) site). }
  intros [out last] dy sy Ry next (growth & cy & my & k & fy & r9 & r10 & statey & space & ticks & handle & mode & kept & line & formed & ret).
  assert (preserved:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m my) by (eapply ASpPresSAU.presFA_trans;eassumption).
  destruct out as [bytes|];cbn [GzipGetsCallModel.after_call bindD mbind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore modifyD mret ITree.ebind ITree.bind fst snd] in ret |- *.
  - eapply DriverAstrGetsOneAU.success with (first:=my)(cx:=cy)(k:=k)(idx:=i)(p:=p)(raw:=bytes);
      first [eassumption|lia].
  - eapply (GzipGetsNullReturnAU.returned_for rep library_frame) with (mx:=my)(c:=cy)(k:=k)(idx:=i)(p:=p);
      first [eassumption|lia].
Qed.
Theorem from_call (gets:pending_call) d : GzipGetsCases.remaining d -> on_input d.
Proof. intros outside. eapply from_call_for; [exact gets|intros;exact outside|exact outside]. Qed.

Theorem from_reached_call (gets:reached_call) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv [room table] bits reserved gp0 tp0 form cap gzip kit.
  destruct (GzipGetsCases.cases d ltac:(GzipGetsCases.type_selected mem constr:(DriverAstrRepAU.kinds)))
    as [(item & start)|[single|[line|outside]]].
  - eapply (early d item start);eassumption.
  - eapply (one d single);eassumption.
  - eapply (buffered d line);eassumption.
  - eapply (from_call_for _ gets d);try eassumption.
    intros i e g picked payload. split;[exact outside|].
    exact (GzipGetsCallModel.reached_reader d i e g table outside picked payload).
Qed.
End Driver.

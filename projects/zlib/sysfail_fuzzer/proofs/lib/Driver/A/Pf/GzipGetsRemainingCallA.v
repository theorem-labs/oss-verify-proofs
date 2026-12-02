(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzBoundS DriverGzipFrames SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverRuntimeKitA DriverScopedOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel GzipGetsCallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof SA_A43_walk
  GzipGetsCasesA GzipGetsPublicEntryA GzipGetsFilePostA GzipGetsOneModelA GzipGetsLineA
  GzipGetsNullReturnA GzipGetsOneOperationA GzipReadOperationA GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).

Definition returned {rc:runConstT} F FB R d0 m sv i serial p len
    (r:(option (list Z)*gzst)*DS) sy Ry ms :=
  let '((out,g),dy):=r in let filed:=SA_A43_proof.hs43 dy i g serial in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R Ry /\ exists c my k fc s9 s10 s11,
    SA_A43_proof.st43c lr hp AI F FB Ry filed sy my c sv /\ SA_A43_proof.room43 d0 k filed /\ 0<=k<=60 /\
    SA_A43_proof.gzslot43 filed c i g p /\ (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) /\
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m my /\ GzipGetsLineA.line my out /\ frm0 fc /\
    SA_A43_proof.ret43 F FB (wz 2) SA_A43_walk.SA43_RET_GETS (wz (match out with None=>0 | Some _=>AddrAS.d_sc_io end))
      (wz p) (wz (FB+208)) (wz len) s9 s10 s11 fc my ms.

Definition call_for {rc:runConstT} resv (domain:DS->gzst->Prop) := forall F FB R d0 d s m c sv i e g p b fc ms,
  domain d0 g -> GzipGetsOneModelA.Input.length_arg d0=(b,d) ->
  fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d0)=Some (i,e) -> h_p e=Some (ZO_gz g) -> h_kind e=K_GZ ->
  SA_A43_proof.ctx43 resv F FB sv -> SA_A43_proof.st43c lr hp AI F FB R d s m c sv -> SA_A43_proof.room43 d0 0 d ->
  SA_A43_proof.hslot43 d c i e p -> GzBoundS.gz_runU (d_steps d-1) g -> 0<Z.of_N b<=32768 -> frm0 fc ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit mx /\
             presFA AI (arm_ctxA F FB) (winArmSA F FB) mx m) -> GzipGetsPublicEntryA.callsite F FB p (Z.of_N b) fc m ms ->
  implMDA R (SA_A43_proof.mGG43 resv (Z.of_N b) g d) s (returned F FB R d0 m sv i (h_n e) p (Z.of_N b)) ms.

Definition call {rc:runConstT} resv := call_for resv (fun d _=>GzipGetsCasesA.outside_loop d).
Definition reached_call {rc:runConstT} resv := call_for resv (fun d g=>GzipGetsCasesA.outside_loop d /\
  gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\ 0<gz_want g).

Lemma reached_from_call {rc:runConstT} resv (native:call resv) : reached_call resv.
Proof.
  intros F FB R d0 d s m c sv i e g p b fc ms [outside _].
  exact (native F FB R d0 d s m c sv i e g p b fc ms outside).
Qed.

Definition files (d:DS) := SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

Definition reached_files {rc:runConstT} resv := call_for resv (fun d g=>GzipGetsCasesA.outside_loop d /\
  gz_mode g=GZ_READ /\ GzipGetcInvokeA.conditions g /\ 0<gz_want g /\ files d).

Local Lemma on_input_for {rc:runConstT} resv domain (gets:call_for resv domain) d :
  (files d -> forall i e g, fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> domain d g) ->
  GzipGetsCasesA.outside_loop d ->
  GzipReadOperationA.at_input resv 43%N d.
Proof.
  intros active outside F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) saved real fake inv room bits reserved -> -> form cap gzip kit.
  pose proof (proj1 outside) as (i & e & g & chosen & payload & positive & _).
  destruct (GzipGetsOneModelA.Input.length_arg d) as [b dx] eqn:args. cbn [fst] in positive.
  assert (ctx:SA_A43_proof.ctx43 resv F FB sv) by exact (conj ok (conj top (conj block (conj saved reserved)))).
  assert (st:SA_A43_proof.st43 lr hp AI F FB R d s m sv) by (exists c;exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid real)) fake)))).
  assert (room0:SA_A43_proof.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply SA_A43_proof.implMDA_prefix43. eapply evtF_cut;[eapply GzipGetsPublicEntryA.enter;eassumption|].
  intros ms prefix. unfold GzipGetsPublicEntryA.exit in prefix;rewrite args,chosen in prefix.
  destruct prefix as (cx & fx & mx & formx & roomx & statex & keep & width & p & slot & site).
  pose proof (proj2 (GzipGetsOneModelA.selector d)) as selected;rewrite chosen in selected. destruct selected as [index original].
  pose proof (proj2 (GzipGetsFilePostA.entry_bound d dx i g roomx index ltac:(now rewrite original))) as bound.
  apply evtF_done. eapply (SA_A37_proof.implMDA_ext37 R _
    (bindD (SA_A43_proof.mGG43 resv (Z.of_N b) g) (GzipGetsCallModel.after_call (Z.of_N b) i (h_n e)) dx)).
  { intro sy;rewrite GzipModel.capped_step by (first [lia|apply cap;lia]). now apply GzipGetsCallModel.selected_model. }
  eapply SA_A43_proof.implMDA_bindD43.
  { apply (gets F FB R d dx s mx cx sv i e g p b fx ms (active (cap ltac:(lia)) i e g chosen payload) args chosen payload (GzipGetsOneModelA.selected_kind d i e chosen)
      ctx statex roomx slot bound ltac:(lia) formx (ex_intro _ m (conj kit keep)) site). }
  intros [out last] dy sy Ry next (growth & cy & my & k & fy & r9 & r10 & r11 & state & space & ticks & handle & mode & kept & line & formed & ret).
  assert (preserved:presFA AI (arm_ctxA F FB) (winArmSA F FB) m my) by (eapply SA_A43_proof.presFA_trans43;eassumption).
  destruct out as [bytes|];cbn [GzipGetsCallModel.after_call bindD mbind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore modifyD mret ITree.ebind ITree.bind fst snd] in ret |- *.
  - eapply GzipGetsOneOperationA.success with (mx:=my)(cx:=cy)(k:=k)(i:=i)(p:=p)(raw:=bytes);
      first [eassumption|lia].
  - eapply GzipGetsNullReturnA.returned with (mx:=my)(c:=cy)(k:=k)(idx:=i)(p:=p);
      first [eassumption|lia].
Qed.

Theorem on_input {rc:runConstT} resv (gets:call resv) d : GzipGetsCasesA.outside_loop d ->
  GzipReadOperationA.at_input resv 43%N d.
Proof. intros outside. eapply on_input_for;[exact gets|intros;exact outside|exact outside]. Qed.

Theorem at_reached_files {rc:runConstT} resv (gets:reached_files resv) :
  DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ok top block fp mem len frame fake inv [room table]
    bits reserved gp0 tp0 form cap gzip kit.
  assert (rest:GzipGetsCasesA.outside_loop d -> GzipReadOperationA.at_input resv 43%N d).
  { intro outside. apply (on_input_for resv _ gets d);[|exact outside].
    intros file i e g picked payload. destruct (GzipGetsCallModel.reached_reader d i e g table (proj1 outside) picked payload) as (mode & condition & positive).
    exact (conj outside (conj mode (conj condition (conj positive file)))). }
  eapply (GzipGetsCasesA.remaining_at resv d rest);first [eassumption|exact (proj1 kit)].
Qed.

Theorem at_reached {rc:runConstT} resv (gets:reached_call resv) :
  DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 43%N.
Proof.
  apply at_reached_files. intros F FB R d0 d s m c sv i e g p b fc ms (out & mode & cond & want & _).
  exact (gets F FB R d0 d s m c sv i e g p b fc ms (conj out (conj mode (conj cond want)))).
Qed.

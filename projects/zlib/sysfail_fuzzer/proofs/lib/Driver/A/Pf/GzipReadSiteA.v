(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRdOpsM GzReadFuel StrError GzErrorS GzRdSFuel GzReadM
   GzBoundS SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_walk SA_A39_steps SA_A39_model SA_A39_proof GzipReadDriverA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA DriverOperationsA ArmKitM1SA ArmKitSimSA ArmKit25SA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadOperationA.
Import SA_A39_walk SA_A39_model.
Module Row := SA_A39_proof.
Section Caller.
Context {rc:runConstT}.
Definition call (resv:list (Z*Z)) (cases:Z->gzst->Prop) : Prop :=
forall (F : actxA) (FB : Z) (RNG : ExecF.footprint) (d0 : DS) (s : PStateA) (m0 m : mem) (c0 : vmc)
      (sv : list word) (slot : N) (e : DslState.handle zobj) (g : gzst) (pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    Row.ctx39 resv F FB sv -> dinv d0 -> arm_roomA d0 -> gz_roomSA d0 -> Row.fcap39 d0 -> d_nbits d0 = 0 ->
    Row.st39c lr hp AI F FB RNG (rd39_d4 d0) s m (rd39_c3 c0 (to_bytes (d_prog d0))) sv ->
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
    Row.gzf39 hp d0 c0 slot e g pv ->
    DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m -> frm0 fc ->
    ShadowGzipHandle.source (rd39_d4 d0) (rd39_c3 c0 (to_bytes (d_prog d0))) slot e g pv ->
    0 <= Z.of_N (rd39_b d0) <= 32768 -> d_pc d0 <= d_fe d0 -> cases (Z.of_N (rd39_b d0)) g ->
    impl RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A39_steps.rd39_mRD resv (Z.of_N (rd39_b d0)) g (rd39_d4 d0)) s
      (fun x s' RNG' ms' => Row.rd_post39 lr hp AI F FB RNG d0 m0 sv slot (DslState.h_n e) pv s6 (wz (Z.of_N (rd39_b d0))) s10 s11
                              (fst x) (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA39_RET_READ) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz SA39_SCIO)
             (wz (Z.of_N (rd39_b d0))) a3 a4 a5 a6 a7 s6 (wz pv) (wz (Z.of_N (rd39_b d0))) (wz (FB + 272)) s10 s11
             t3 t4 t5 t6)
          FR (wz AddrAS.f_gzread) fc None m (seg_rom psegsAS)).
Lemma handles d : d_h (rd39_d4 d)=d_h d.
Proof.
  destruct (rd39_prstep3 d) as (pc & r & step & _).
  assert (h:d_h (rd39_d3 d)=d_h d) by (rewrite step,ArmKit25SA.upd_pr_h;reflexivity).
  unfold rd39_d4,ArmKitSimSA.flagDA,ArmKitSimSA.flag_fillA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
  destruct (d_nbits (rd39_d3 d)=?0), (d_fe (rd39_d3 d)<=?d_pc (rd39_d3 d));exact h.
Qed.
Lemma request_bound d : 0<=Z.of_N (rd39_b d)<=32768.
Proof.
  unfold rd39_b,ArmKitM1SA.boundedDA. destruct (ArmKitM1SA.u16DA (rd39_d2 d)) as [v state].
  change (0<=Z.of_N (Z.to_N v mod 32769)<=32768).
  pose proof (N.mod_upper_bound (Z.to_N v) 32769 ltac:(discriminate));lia.
Qed.
Lemma source F FB R d s m c sv slot e g p :
  dinv d -> Row.st39c lr hp AI F FB R (rd39_d4 d) s m (rd39_c3 c (to_bytes (d_prog d))) sv ->
  Row.gzf39 hp d c slot e g p ->
  ShadowGzipHandle.source (rd39_d4 d) (rd39_c3 c (to_bytes (d_prog d))) slot e g p.
Proof.
  intros inv (_ & mem & _) (_ & entry & slot_ok & payload & _ & pos & word).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff in mem as (la & lib & err & opened).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (di_wf _ inv) as wf.
  assert (member:In e (d_h (rd39_d4 d))) by
    (rewrite handles,entry,KitFacts.nthN_nth;apply nth_In;rewrite (vw_h_len _ wf);lia).
  pose proof (GzipReadDriverA.HandleLaws.LR_KINDS_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full
    _ _ _ _ _ e library member) as (_ & _ & _ & _ & _ & _ & kind & _).
  rewrite handles in member. pose proof (proj1 (Forall_forall _ _) (vw_h _ wf) e member) as [_ size].
  split;[exact pos|]. split;[exact slot_ok|]. split;[exact size|]. split;[apply kind;eauto|]. split;[exact payload|].
  split;[rewrite handles;exact (eq_sym entry)|].
  rewrite word. unfold pws,ArmKitM1SA.pword. rewrite KitFacts.nthN_nth.
  rewrite <- (map_nth (fun x:Z*Z*Z=>snd (fst x)) (mv_h (rd39_c3 c (to_bytes (d_prog d)))) (0,0,0) (N.to_nat slot)).
  unfold rd39_c3,rd39_c2,rd39_c1,flag_vmc. destruct c;reflexivity.
Qed.
Definition accesses (d : DS) (cases : Z -> gzst -> Prop) : Prop :=
  match GzRdArmsS.gz_of (rd39_w d) with
  | Some (_, _, g) => cases (Z.of_N (rd39_b d)) g
  | None => True
  end.

Lemma selected_handle d slot e :
  rd39_w d = Some (slot, e) -> e = DslBytes.nthN slot (d_h d) DslState.h_empty.
Proof.
  unfold rd39_w,ArmKitM1SA.hgetDA.
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA ?n d] =>
    pose proof (ArmKitM1SA.choiceD_prstep n d) as update;
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA n d) as [start d1]
  end.
  destruct update as (pc & rng & step & _). cbn [snd] in step.
  lazymatch goal with |- context [match ?scan with Some _ => _ | None => _ end] => destruct scan end;
    cbn [fst];intros selected;[injection selected as <- <-|discriminate].
  rewrite step,ArmKit25SA.upd_pr_h;reflexivity.
Qed.

Definition call_at (resv:list (Z*Z)) (cases:Z->gzst->Prop) (d : DS) : Prop.
Proof.
  let s := eval hnf in (call resv cases) in
  lazymatch s with
  | forall F FB R dx, @?rest F FB R dx => exact (forall F FB R, rest F FB R d)
  end.
Defined.

Theorem operation_on_at resv cases d (read : call_at resv cases d) :
  accesses d cases -> GzipReadOperationA.on_input resv d.
Proof.
  intro covered. apply GzipReadDriverA.operation_at.
  intros F FB R s m0 m c sv slot e g p t0 t1 t2 a3 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 fr fc
    ctx inv room gzroom cap bits state kept found kit loc form.
  eapply read;try eassumption.
  - eapply source;eassumption.
  - apply request_bound.
  - exact (proj1 (proj1 room)).
  - destruct found as (selected & _ & _ & payload & _). unfold accesses,GzRdArmsS.gz_of in covered.
    now rewrite selected,payload in covered.
Qed.

Theorem operation_on resv cases (read : call resv cases) d :
  accesses d cases -> GzipReadOperationA.on_input resv d.
Proof. apply operation_on_at. intros F FB R;exact (read F FB R d). Qed.

Theorem operation resv : call resv (fun _ _=>True) -> DriverOperationsA.operation resv 39%N.
Proof.
  intros read F FB R d. apply (operation_on resv _ read d).
  unfold accesses. destruct (GzRdArmsS.gz_of (rd39_w d)) as [[[slot n] g]|];exact I.
Qed.
End Caller.

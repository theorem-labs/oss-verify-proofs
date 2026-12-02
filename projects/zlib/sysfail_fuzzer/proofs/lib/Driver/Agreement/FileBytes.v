(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk FileCalls FileLeaves RepeatSystem GzipPositionInputs GzipPositionLogic.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr zt zobj).
#[local] Abbreviation md := (MD PStateA aptr zt zobj).
#[local] Abbreviation sok d := (SysOkD.sys_ok (zt_sys (d_t d))).
Definition state (d : ds) := BudKeepC.SB d /\ sok d /\ okg d.
Lemma stable : BudKeepC.tri state.
Proof. intros d d' [[Hb Hp] [W O]] Eh Et Ep. split.
  - unfold BudKeepC.SB. rewrite Eh, Ep. auto.
  - split; [now rewrite Et|exact (okg_eqh _ _ Eh O)]. Qed.
Lemma kept {A} (m : md A) : BudKeepC.KT m -> dT state m (fun _ => state).
Proof. apply BudKeepC.dT_KT, stable. Qed.
Lemma done_ko {A} (m : md A) : KW SysOkD.sys_ok m -> dT state m (fun _ d => sok d).
Proof. intros H. eapply dT_conseq; [exact H|intros d [_ P]; exact P|intros a d [S _]; exact S]. Qed.
Lemma take cap : dT state (@dsl_take PStateA aptr zt zobj Lz cap) (fun bs d => state d /\ bytes_ok bs).
Proof. apply BudKeepC.dT_and; [apply kept, GzipPositionInputs.KT_take_ru|].
  eapply dT_conseq; [apply BudKeepC.dT_take_val|intros d [[_ P] _]; exact P|intros bs d [B _]; exact B]. Qed.
Lemma fill n : dT state (@dsl_fill PStateA aptr zt zobj n) (fun bs d => state d /\ bytes_ok bs).
Proof. apply BudKeepC.dT_and.
  - apply kept. unfold dsl_fill. apply BudKeepC.KT_pure. intros d. destruct (fill_bytes _ _ _) as [b x]. destruct d. repeat split; reflexivity.
  - eapply dT_conseq; [eapply BudKeepC.dT_fill_val|intros d H; exact H|intros bs d [B _]; exact B]. Qed.
Lemma slot_bytes (d : ds) i e o : BudKeepC.SB d -> nthN i (d_h d) h_empty = e -> h_p e = Some o -> bytes_ok (zobj_bytes o).
Proof. intros [H _] E O. destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [L|L].
  - rewrite nthN_nth in E. pose proof (proj1 (Forall_forall _ _) H e ltac:(rewrite <- E; apply nth_In, L)) as B.
    destruct o; cbn; try constructor; apply B; [left|right]; exact O.
  - rewrite nthN_nth, nth_overflow in E by exact L. subst e. discriminate.
Qed.
Section Files.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (sc : Z).
  Lemma leaf k : dT state (DriverWalk.arm resv sc k) (fun _ d => sok d) -> FileLeaves.keeps_file resv sc k.
  Proof. intros H X. eapply dT_conseq; [exact H|intros d (C & _ & W & _)|auto].
    split; [exact (conj (MokCapsSA.cp_bytes _ _ _ C) (MokCapsSA.cp_prog _ _ _ C))|]. split; [exact W|].
    apply RepeatSystem.closable. exact (MokCapsSA.cp_okh _ _ _ C). Qed.
  Lemma plan : FileLeaves.keeps_file resv sc 28%N.
  Proof. apply leaf. change (DriverWalk.arm resv sc 28%N) with (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa).
    unfold SysArmsS.op_sys_plan. eapply dT_bind; [apply kept, BudKeepC.KT_choice|intros k].
    eapply dT_bind; [apply take|intros bs]. apply GzipPositionLogic.dT_pre_constR. intros B.
    apply done_ko, FileCalls.get. intros t [W A]. apply KW_bind; [apply FileCalls.put|intros].
    - split; [apply SysWfSysS.sysm_plan_wfS; try lia; assumption|apply SysAbsentOk.sysm_plan_absent_ok, A].
    - FileCalls.report. FileCalls.skip.
  Qed.
  Lemma file_set : FileLeaves.keeps_file resv sc 29%N.
  Proof. apply leaf. change (DriverWalk.arm resv sc 29%N) with (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa).
    unfold SysArmsS.op_file_set. eapply dT_bind; [apply kept, BudKeepC.KT_choice|intros src].
    eapply dT_bind with (R:=fun po d => state d /\ forall p, po=Some p -> bytes_ok p).
    - destruct (src =? 0)%N; [|destruct (src =? 1)%N].
      + eapply dT_bind; [apply take|intros e]. apply dT_ret. intros d [S B]. split; [exact S|intros p E; now injection E as <-].
      + eapply dT_bind; [apply kept, BudKeepC.KT_bounded|intros n]. destruct (n =? 0)%N.
        * apply dT_ret. intros d S. split; [exact S|intros p E; injection E as <-; constructor].
        * eapply dT_bind; [apply fill|intros bs]. apply dT_ret. intros d [S B]. split; [exact S|intros p E; now injection E as <-].
      + eapply dT_bind; [apply (BudKeepC.dT_hget_e state _ stable)|intros w]. apply dT_ret. intros d [S At].
        split; [exact S|intros p P]. destruct w as [[i e]|]; [|discriminate]. destruct (h_p e) as [o|] eqn:O; [|discriminate].
        injection P as <-. apply bytes_ok_ltakeN. exact (slot_bytes d i e o (proj1 S) At O).
    - intros po. apply GzipPositionLogic.dT_pre_constR. intros B. apply done_ko. destruct po as [p|]; [|FileCalls.skip].
      apply FileCalls.get. intros t [W A]. destruct (SysState.sysm_file_set _ _ _ _) as [r sy] eqn:E.
      apply KW_bind; [apply FileCalls.put|intros].
      + split; [eapply SysWfSysS.sysm_file_set_wfS; [exact E|exact W|lia|exact (B p eq_refl)]
                |eapply SysAbsentOk.sysm_file_set_absent_ok; eassumption].
      + destruct (negb (r =? 0)); [FileCalls.skip|FileCalls.note; FileCalls.skip].
  Qed.
End Files.

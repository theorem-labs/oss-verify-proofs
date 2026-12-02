(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfOpsD SysOkD SysWfKillD SysOkKillD ZArmsD GzRunsKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS SysWfSysSA SysWfSysS SysOkGzBA GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FileLeaves DriverWalk.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr zt zobj).
#[local] Abbreviation md := (MD PStateA aptr zt zobj).
#[local] Abbreviation ko := (KW SysOkD.sys_ok (St:=PStateA) (ptr:=aptr)).
#[local] Abbreviation sok t := (SysOkD.sys_ok (zt_sys t)).
Lemma get {A} (k : zt -> md A) : (forall t, sok t -> ko (k t)) -> ko (bindD tget k).
Proof. intros H. unfold tget. eapply dT_bind with (R:=fun t d => t=d_t d /\ sok t /\ okg d).
  - apply dT_pure. intros d [W O]. exact (conj eq_refl (conj W O)).
  - intros t d st [-> [W O]]. exact (H (d_t d) W d st (conj W O)).
Qed.
Lemma put t : sok t -> ko (tput t).
Proof. intros W. unfold tput, DslPrimD.modify. apply dT_modify. intros d [_ O]. destruct d. exact (conj W O). Qed.
Ltac skip := apply KW_ret.
Ltac frame A := apply KW_bind; [apply KW_of_KHS, A|intros ?].
Ltac note := unfold znote; frame (@KHS_note PStateA aptr).
Ltac report := unfold zreport; frame (@KHS_report PStateA aptr).
Section Files.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (sc : Z).
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation term := (DriverWalk.arm resv sc).
  #[local] Abbreviation KILL := (z_killS (zkillD_def dm afreeD) (zkillD_inf dm afreeD) (zkillD_gz dm afreeD)).
  Lemma file_handle kind o n : (forall g, o <> ZO_gz g) -> ko (dsl_hput Lz KILL kind (Some o) n).
  Proof. intros N. eapply SysWfKillD.KW_hput; [apply SysOkKillD.KW_zkill_gz_okD|].
    intros g E. injection E as E. exfalso. exact (N g E). Qed.
  Lemma kept_bytes kind cap bs : ko (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD dm afreeD kind cap bs).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD. destruct bs; [skip|].
    eapply KW_bind; [apply KW_of_KHS, KHS_dup|intros [p|]]; [|skip].
    eapply KW_bind; [apply file_handle; intros g; unfold obj_of_kind; destruct (_ =? _); discriminate|intros; skip].
  Qed.
  Lemma file_get : ko (term 30%N).
  Proof. change (term 30%N) with (@SysArmsS.op_file_get PStateA aptr dm afreeD psa_so set_so_psa).
    unfold SysArmsS.op_file_get. frame (@KHS_choice PStateA aptr). apply get. intros t W.
    cbv zeta. destruct (SysState.sysm_file_get _ _ _) as [r bs]. note. report.
    apply KW_bind; [apply kept_bytes|intros; skip].
  Qed.
  Lemma unlink : ko (term 31%N).
  Proof. change (term 31%N) with (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa).
    unfold SysArmsS.op_file_unlink. apply get. intros t [W A]. destruct (SysState.sysm_unlink _) as [r s] eqn:E.
    apply KW_bind; [apply put; split; [eapply SysWfSysS.sysm_unlink_wfS|eapply SysAbsentOk.sysm_unlink_absent_ok]; eassumption|intros].
    note. skip.
  Qed.
  Lemma stat : ko (term 32%N).
  Proof. change (term 32%N) with (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa). unfold SysArmsS.op_sys_stat.
    apply get. intros t W. cbv zeta. note. skip.
  Qed.
  Lemma fd_open : ko (term 33%N).
  Proof. change (term 33%N) with (@SysArmsS.op_fd_open PStateA aptr dm afreeD psa_so set_so_psa). unfold SysArmsS.op_fd_open.
    frame (@KHS_choice PStateA aptr). frame (@KHS_u8 PStateA aptr). apply get. intros t [W A]. cbv zeta.
    destruct (SysState.sysm_open _ _ _) as [[r err] s] eqn:E.
    apply KW_bind; [apply put; split; [eapply SysWfSysS.sysm_open_wfS|eapply SysAbsentOk.sysm_open_absent_ok]; eassumption|intros].
    note. destruct (r <? 0); [skip|]. apply KW_bind; [apply file_handle; discriminate|intros; skip].
  Qed.
  Lemma forget fd : ko (modify (fun d : ds => sd_h d (forget_fd fd (d_h d)))).
  Proof. unfold DslPrimD.modify. apply dT_modify. intros d [W O]. split; [exact W|].
    intros i g E. cbn [d_h sd_h] in E. unfold forget_fd in E.
    destruct (GzRunsKeepD.ru_forget_first_nth K_FD (same_fd fd) (d_h d) i) as [H|H]; rewrite H in E; [apply (O i), E|discriminate].
  Qed.
  Lemma fd_close : ko (term 34%N).
  Proof. change (term 34%N) with (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa). unfold SysArmsS.op_fd_close.
    eapply KW_bind; [apply KW_of_KHS, KHS_hget|intros [[i e]|]]; [|skip]. destruct (h_p e) as [o|]; [|skip].
    cbv zeta. apply get. intros t [W A]. destruct (SysState.sysm_close _ _ _) as [[r err] s] eqn:E.
    apply KW_bind; [apply put; split; [eapply SysWfSysS.sysm_close_wfS|eapply SysAbsentOk.sysm_close_absent_ok]; eassumption|intros].
    apply KW_bind; [apply forget|intros]. note. skip.
  Qed.
  Lemma fixed k : SysWfSysSA.TKA (term k) -> FileLeaves.keeps_file resv sc k.
  Proof. intros T X d st (_ & _ & W & _). eapply Keeps.tall_mono; [exact (T (d_t d) d st eq_refl)|].
    intros [[a d'] st'] E. cbn [fst snd] in *. now rewrite E. Qed.
  Lemma tell : FileLeaves.keeps_file resv sc 52%N.
  Proof. apply fixed, SysOkGzBA.TK_52A. Qed.
  Lemma eof : FileLeaves.keeps_file resv sc 54%N.
  Proof. apply fixed, SysOkGzBA.TK_54A. Qed.
  Lemma error : FileLeaves.keeps_file resv sc 57%N.
  Proof. apply fixed, SysOkGzBA.TK_57A. Qed.
End Files.

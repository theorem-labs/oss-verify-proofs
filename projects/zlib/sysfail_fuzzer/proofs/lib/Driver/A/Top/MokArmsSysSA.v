(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState DslZlibDS DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokLogicFdsSA MokPrimSA MokTickKitSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkKeep59A.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require DinvSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS28_34.

Section ArmsSysSA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Notation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Notation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Notation LOGOK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK).
  #[local] Notation dspecT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT NMAX).
  #[local] Notation DINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Notation CAPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS.
  #[local] Notation flaws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK).
  #[local] Notation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io).
  #[local] Notation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS).
  #[local] Notation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).
  #[local] Notation KS_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KS_SA.
   
  #[local] Notation SOKPRE d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA d).
  Hypothesis IOR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis HREQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ROOM REQOK.
  Hypothesis HAR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ARENA REQOK.
   
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).

  Lemma zstep28_eq : ZSTEP 28%N = @SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma zstep31_eq : ZSTEP 31%N = @SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma zstep32_eq : ZSTEP 32%N = @SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma zstep29_eq : ZSTEP 29%N = @SysArmsS.op_file_set PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma zstep34_eq : ZSTEP 34%N = @SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.

  #[local] Notation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation DB := (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

  Lemma vstable_True : MokPrimSA.vstable (fun _ : DState.dstate aptr ZT ZOBJ => True).
  Proof. intros d d' ? ?. exact I. Qed.

  Lemma VMP_op28 : VMP (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa).
  Proof. unfold SysArmsS.op_sys_plan; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_choice| intros ?]); (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_take| intros ?]); (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget| intros ?]); (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tput| intros ?]); (apply MokPrimSA.VMP_bind; [(apply MokPrimSA.VMP_report; assumption)| intros ?]). (apply MokPrimSA.VMP_ret'). Qed.

  Lemma VMP_op31 : VMP (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa).
  Proof.
    unfold SysArmsS.op_file_unlink; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget| intros ?]).
    match goal with |- context [SysState.sysm_unlink ?a] => destruct (SysState.sysm_unlink a) as [r s'] end.
    (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tput| intros ?]); (apply MokPrimSA.VMP_bind; [(apply MokPrimSA.VMP_note; assumption)| intros ?]). (apply MokPrimSA.VMP_ret').
  Qed.

  Lemma VMP_op32 : VMP (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa).
  Proof. unfold SysArmsS.op_sys_stat; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. cbv zeta. (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget| intros ?]); (apply MokPrimSA.VMP_bind; [(apply MokPrimSA.VMP_note; assumption)| intros ?]). (apply MokPrimSA.VMP_ret'). Qed.

  Lemma VMP_op29 : VMP (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa).
  Proof.
    unfold SysArmsS.op_file_set; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_choice| intros ?]).
    apply MokPrimSA.VMP_bind.
    { destruct (_ =? 0)%N; [(apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_take| intros ?]); (apply MokPrimSA.VMP_ret')|].
      destruct (_ =? 1)%N; [apply MokPrimSA.VMP_bind; [(apply MokPrimSA.VMP_bounded)| intros ?; destruct (_ =? 0)%N; [(apply MokPrimSA.VMP_ret')| (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_fill| intros ?]); (apply MokPrimSA.VMP_ret')]]|].
      (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_hget| intros ?]); (apply MokPrimSA.VMP_ret'). }
    intros [p|]; [|(apply MokPrimSA.VMP_ret')].
    (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget| intros ?]).
    match goal with |- context [SysState.sysm_file_set ?a ?b ?c ?e] => destruct (SysState.sysm_file_set a b c e) as [r s'] end.
    (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tput| intros ?]). destruct (negb _); [(apply MokPrimSA.VMP_ret')| (apply MokPrimSA.VMP_bind; [(apply MokPrimSA.VMP_note; assumption)| intros ?]); (apply MokPrimSA.VMP_ret')].
  Qed.

  Lemma ACCT_of_VMP : forall (m : DslMonad.MD PStateA aptr ZT ZOBJ Z) Xdrv kb k, VMP m ->
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA k <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           m (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros m Xdrv kb k Hm. pose proof (MokPrimSA.KS_SA_le k) as [HK0 _].
    eapply MokLogicSA.dspecT_conseq; [exact (Hm Xdrv kb (KS_SA k) _ vstable_True)| |].
    - intros d s mo RNG A kk (HD & ? & H1 & H2 & ?). split; [exact HD| split; [exact I| split; assumption]].
    - intros x d s mo RNG A kk (HD & ? & H1 & H2). split; [exact HD| lia].
  Qed.

  Lemma ACCT_SA_28 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 28%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 28%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. intros Xdrv kb. rewrite zstep28_eq. exact (ACCT_of_VMP _ Xdrv kb 28%N VMP_op28). Qed.
  Lemma ACCT_SA_29 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 29%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 29%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. intros Xdrv kb. rewrite zstep29_eq. exact (ACCT_of_VMP _ Xdrv kb 29%N VMP_op29). Qed.
  Lemma ACCT_SA_31 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 31%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 31%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. intros Xdrv kb. rewrite zstep31_eq. exact (ACCT_of_VMP _ Xdrv kb 31%N VMP_op31). Qed.
  Lemma ACCT_SA_32 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 32%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 32%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. intros Xdrv kb. rewrite zstep32_eq. exact (ACCT_of_VMP _ Xdrv kb 32%N VMP_op32). Qed.

  Lemma TK_op28 : MokTickKitSA.TK (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa) 0.
  Proof. unfold SysArmsS.op_sys_plan; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_choice| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_take| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tput| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_report| intros ?]). (apply MokTickKitSA.TK_ret'). Qed.
  Lemma TK_op31 : MokTickKitSA.TK (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa) 0.
  Proof.
    unfold SysArmsS.op_file_unlink; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros ?]).
    match goal with |- context [SysState.sysm_unlink ?a] => destruct (SysState.sysm_unlink a) as [r s'] end.
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tput| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros ?]). (apply MokTickKitSA.TK_ret').
  Qed.
  Lemma TK_op32 : MokTickKitSA.TK (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa) 0.
  Proof. unfold SysArmsS.op_sys_stat; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. cbv zeta. (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros ?]); (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros ?]). (apply MokTickKitSA.TK_ret'). Qed.
  Lemma TK_op29 : MokTickKitSA.TK (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa) 0.
  Proof.
    unfold SysArmsS.op_file_set; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_choice| intros ?]).
    apply MokTickKitSA.TK_bind0.
    { destruct (_ =? 0)%N; [(apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_take| intros ?]); (apply MokTickKitSA.TK_ret')|].
      destruct (_ =? 1)%N; [apply MokTickKitSA.TK_bind0; [(apply MokTickKitSA.TK_bounded)| intros ?; destruct (_ =? 0)%N; [(apply MokTickKitSA.TK_ret')| (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_fill| intros ?]); (apply MokTickKitSA.TK_ret')]]|].
      (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_hget| intros ?]); (apply MokTickKitSA.TK_ret'). }
    intros [p|]; [|(apply MokTickKitSA.TK_ret')].
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros ?]).
    match goal with |- context [SysState.sysm_file_set ?a ?b ?c ?e] => destruct (SysState.sysm_file_set a b c e) as [r s'] end.
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tput| intros ?]). destruct (negb _); [(apply MokTickKitSA.TK_ret')| (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros ?]); (apply MokTickKitSA.TK_ret')].
  Qed.

  Lemma TICK_of_TK0 : forall k, MokTickKitSA.TK (ZSTEP k) 0 ->
    MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP k.
  Proof. intros k Hk. eapply MokTickKitSA.TICK_T_of_TK; [apply MokTickKitSA.TKP_of_TK; exact Hk| lia]. Qed.

  Lemma TICK_SA_28 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 28%N.
  Proof. apply TICK_of_TK0. rewrite zstep28_eq. exact TK_op28. Qed.
  Lemma TICK_SA_29 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 29%N.
  Proof. apply TICK_of_TK0. rewrite zstep29_eq. exact TK_op29. Qed.
  Lemma TICK_SA_31 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 31%N.
  Proof. apply TICK_of_TK0. rewrite zstep31_eq. exact TK_op31. Qed.
  Lemma TICK_SA_32 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 32%N.
  Proof. apply TICK_of_TK0. rewrite zstep32_eq. exact TK_op32. Qed.
  Lemma zstep34_eq' : ZSTEP 34%N = @SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma VMP_DBtrue : forall {X} (m : DslMonad.MD PStateA aptr ZT ZOBJ X), VMP m ->
    forall Xdrv kb c, dspecT (DB Xdrv kb c (fun _ => True)) m (fun _ => DB Xdrv kb c (fun _ => True)).
  Proof. intros X m Hm Xdrv kb c. exact (Hm Xdrv kb c _ vstable_True). Qed.

  Lemma DB_forget : forall Xdrv kb c pfd,
    dspecT (DB Xdrv kb c (fun _ => True))
           (DslMonad.modifyD (fun d : DState.dstate aptr ZT ZOBJ => sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.forget_fd pfd (d_h d))))
           (fun _ => DB Xdrv kb c (fun _ => True)).
  Proof.
    intros Xdrv kb c pfd. apply MokLogicSA.dspecT_modify. intros d s mo RNG A k (HD & ? & H1 & H2).
    split; [eapply MokPrimSA.DINV_acct; exact HD|].
    split; [eapply MokPrimSA.DINV_blocks; [exact HD| reflexivity| reflexivity]| split; [exact I| split; assumption]].
  Qed.

  Lemma DBT_op34 : forall Xdrv kb c,
    dspecT (DB Xdrv kb c (fun _ => True)) (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa) (fun _ => DB Xdrv kb c (fun _ => True)).
  Proof.
    intros Xdrv kb c. unfold SysArmsS.op_fd_close; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; try unfold DslPrimD.modify.
    eapply MokLogicSA.dspecT_bind; [apply VMP_DBtrue; (apply MokPrimSA.VMP_hget)| intros w].
    destruct w as [[sl e]|]; [|apply VMP_DBtrue; (apply MokPrimSA.VMP_ret')].
    destruct (h_p e) as [o|]; [|apply VMP_DBtrue; (apply MokPrimSA.VMP_ret')]. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMP_DBtrue; (apply MokPrimSA.VMP_tget)| intros t].
    match goal with |- context [SysState.sysm_close ?a ?b ?c] => destruct (SysState.sysm_close a b c) as [[r e'] s'] end. cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMP_DBtrue; (apply MokPrimSA.VMP_tput)| intros ?].
    eapply MokLogicSA.dspecT_bind; [apply DB_forget| intros ?].
    eapply MokLogicSA.dspecT_bind; [apply VMP_DBtrue; (apply MokPrimSA.VMP_note; assumption)| intros ?].
    apply VMP_DBtrue; (apply MokPrimSA.VMP_ret').
  Qed.

  Lemma ACCT_SA_34 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 34%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 34%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. rewrite zstep34_eq'. pose proof (MokPrimSA.KS_SA_le 34%N) as [HK0 _].
    eapply MokLogicSA.dspecT_conseq; [exact (DBT_op34 Xdrv kb (KS_SA 34%N))| |].
    - intros d s mo RNG A kk (HD & ? & H1 & H2 & ?). split; [exact HD| split; [exact I| split; assumption]].
    - intros x d s mo RNG A kk (HD & ? & H1 & H2). split; [exact HD| lia].
  Qed.

  Lemma TK_op34 : MokTickKitSA.TK (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa) 0.
  Proof.
    unfold SysArmsS.op_fd_close; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    apply MokTickKitSA.TK_bind0; [(apply MokTickKitSA.TK_hget)| intros w].
    destruct w as [[sl e]|]; [|(apply MokTickKitSA.TK_ret')]. destruct (h_p e) as [o|]; [|(apply MokTickKitSA.TK_ret')]. cbv zeta.
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros ?]).
    match goal with |- context [SysState.sysm_close ?a ?b ?c] => destruct (SysState.sysm_close a b c) as [[r e'] s'] end. cbv beta iota zeta.
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tput| intros ?]).
    apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_modify'; intros d; reflexivity| intros ?].
    (apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros ?]). (apply MokTickKitSA.TK_ret').
  Qed.

  Lemma TICK_SA_34 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 34%N.
  Proof. apply TICK_of_TK0. rewrite zstep34_eq'. exact TK_op34. Qed.

  Lemma file_get_primary : AsanCtrl.is_primary (16 + Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma primary_upto : forall n, 0 <= n <= 16 + Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX ->
    AsanCtrl.is_primary n = true.
  Proof.
    intros n Hn. change (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX) with 16384 in Hn.
    assert (Hz : AsanCtrl.rz_size n <= 512).
    { unfold AsanCtrl.rz_size, AsanCtrl.rz_log.
      repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
        rewrite ?Z.leb_le, ?Z.leb_gt in *; first [lia | (apply Z.leb_le; reflexivity)]. }
    assert (Hr : (Z.max n 8 + 8 - 1) / 8 * 8 <= Z.max n 8 + 7).
    { pose proof (Z.mul_div_le (Z.max n 8 + 8 - 1) 8 ltac:(lia)) as Hm. lia. }
    unfold AsanCtrl.is_primary, AsanCtrl.needed0, AsanCtrl.rounded_size, AsanCtrl.rup, AsanCtrl.K_MAX_SIZE.
    apply Z.leb_le. lia.
  Qed.

  Lemma kinc_upto : forall n, 0 <= n <= 16 + Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX ->
    MokLogicSA.kinc n = 0.
  Proof. intros n Hn. unfold MokLogicSA.kinc, MokInvSA.kinc. rewrite (primary_upto n Hn). reflexivity. Qed.

  Lemma AMR_S : MokLogicSA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof. apply MokLogicFdsSA.amalloc_rule_of_fds. exact AMRF. Qed.
  Lemma ltakeN_lengthN_le : forall {A} (n : N) (l : list A), (DslBytes.lengthN (DslBytes.ltakeN n l) <= n)%N.
  Proof.
    intros A n l. revert n. induction l as [|x t IH]; intros n; unfold DslBytes.ltakeN; cbn [DslBytes.lsplitN].
    - cbn [fst DslBytes.lengthN]. lia.
    - destruct (n =? 0)%N eqn:E; [cbn [fst DslBytes.lengthN]; lia|].
      specialize (IH (N.pred n)). unfold DslBytes.ltakeN in IH. revert IH.
      destruct (DslBytes.lsplitN (N.pred n) t) as [a b]. cbn [fst DslBytes.lengthN]. intros IH.
      apply N.eqb_neq in E. lia.
  Qed.
  Ltac side30 HF := first
    [ exact AMR_S | assumption
    | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia)
    | (eapply MokPrimSA.alaws_WTA; eapply MokPrimSA.flaws_alaws; exact HF)
    | (eapply MokPrimSA.flaws_alaws; exact HF) ].
  Lemma keep_cap_DB : forall kind p Xdrv kb c F k d00, 0 <= c -> flaws Xdrv F -> kind <> 0 ->
    k + MokPrimSA.KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
    dspecT (DB Xdrv kb (c + MokPrimSA.KGZ_KS) (fun d => F d /\ MokPrimSA.WTA k d00 d))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD (amallocD RESV) afreeD kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX p)
           (fun _ => DB Xdrv kb c (fun d => F d /\ MokPrimSA.WTA (k + MokPrimSA.KGZ_TK) d00 d)).
  Proof.
    intros kind p Xdrv kb c F k d00 Hc HF Hk Hbd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD.
    destruct p as [|b0 p0].
    { cbv beta iota zeta. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      eapply MokPrimSA.DB_up; [|exact HB]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    cbv beta iota zeta.
    pose proof (ltakeN_lengthN_le OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.FILE_GET_MAX (b0 :: p0)) as Hlen.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r d s mo RNG A kk =>
        DB Xdrv kb (c + MokPrimSA.KGZ_KS) (fun d => F d /\ MokPrimSA.WTA k d00 d) d s mo RNG A kk /\
        forall bs, r = Some bs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok bs).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
      match goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      { apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
        split; [eapply MokPrimSA.DB_acct; exact HB| split; [exact HB| intros bs E; discriminate]]. }
      eapply MokLogicSA.dspecT_bind with
        (Q1 := fun _ => DB Xdrv kb (c + MokPrimSA.KGZ_KS) (fun d => F d /\ MokPrimSA.WTA k d00 d)).
      - eapply MokLogicSA.dspecT_conseq;
          [ (eapply MokPrimSA.zalloc_DBa with (Xdrv := Xdrv) (kb := kb) (c := c + MokPrimSA.KGZ_KS)
                                              (F := fun d => F d /\ MokPrimSA.WTA k d00 d)); side30 HF | |].
        + intros d s mo RNG A kk HB. eapply MokPrimSA.DB_weak; [|exact HB].
          match goal with |- context [DSL_ARENA_HDR ?L] =>
            assert (E16 : DSL_ARENA_HDR L = 16%N) by reflexivity; rewrite E16 end.
          rewrite kinc_upto; [lia|]. lia.
        + intros x d s mo RNG A kk HB. exact HB.
      - intros ok. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
        split; [eapply MokPrimSA.DB_acct; exact HB| split; [exact HB|]].
        intros bs E. destruct ok; [|discriminate]. injection E as E. subst bs.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.map_byte_of_bytes|].
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.repeatN_repeat.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_repeat. lia. }
    intros q. cbv beta.
    destruct q as [bs|].
    2: { apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk [HB ?].
         split; [eapply MokPrimSA.DB_acct; exact HB|].
         eapply MokPrimSA.DB_up; [|exact HB]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    apply MokPrimSA.dspecT_pure_r. intros Hbs. specialize (Hbs bs eq_refl).
    eapply MokLogicSA.dspecT_bind;
      [ apply (MokPrimSA.hput_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK RPR _ kind _ _ Xdrv kb c F k d00 Hc HF);
          [ unfold MokPrimSA.libp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.obj_of_kind;
            match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity
          | exact Hk
          | apply MokPrimSA.hbytes_obj_of_kind; exact Hbs
          | exact Hbd ]
      |].
    intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
    split; [eapply MokPrimSA.DB_acct; exact HB| exact HB].
  Qed.
  Lemma TK_keep_cap : forall kind cap p,
    MokTickKitSA.TKP (fun d : DState.dstate aptr ZT ZOBJ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD (amallocD RESV) afreeD kind cap p) MokPrimSA.KGZ_TK.
  Proof.
    intros kind cap p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD.
    destruct p as [|b0 p0].
    { apply MokTickKitSA.TKP_of_TK. eapply MokTickKitSA.TK_mono with (n := 0);
        [apply MokTickKitSA.TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    cbv beta iota zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.KEEPS_dup| apply MokTickKitSA.TK_dup| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros q. cbv beta.
    destruct q as [bs|].
    2: { apply MokTickKitSA.TKP_of_TK. eapply MokTickKitSA.TK_mono with (n := 0);
           [apply MokTickKitSA.TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    eapply MokTickKitSA.TKP_bind_r with (n1 := MokPrimSA.KGZ_TK) (n2 := 0) (n := MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.TK_hput| intros ?; apply MokTickKitSA.TK_ret'| lia| lia].
  Qed.
  Lemma zstep30_eq : ZSTEP 30%N = @SysArmsS.op_file_get PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma zstep33_eq : ZSTEP 33%N = @SysArmsS.op_fd_open PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma VMPF : forall {X} (m : DslMonad.MD PStateA aptr ZT ZOBJ X), VMP m ->
    forall Xdrv kb c (F : DState.dstate aptr ZT ZOBJ -> Prop), MokPrimSA.vstable F ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros X m Hm Xdrv kb c F HV. exact (Hm Xdrv kb c F HV). Qed.
  Lemma CAPSW_vm : forall Xdrv k d00, MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA k d00 d).
  Proof.
    intros Xdrv k d00. apply MokPrimSA.vstable_and; [eapply MokPrimSA.fl_vm; exact (FL Xdrv)| apply MokPrimSA.WTA_vm].
  Qed.
  Lemma TKB_room : 0 + MokPrimSA.KGZ_TK <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
  Qed.
  Lemma DBT_op30 : forall Xdrv kb d00,
    dspecT (DB Xdrv kb MokPrimSA.KGZ_KS (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@SysArmsS.op_file_get PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa)
           (fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA (0 + MokPrimSA.KGZ_TK) d00 d)).
  Proof.
    intros Xdrv kb d00. pose proof (CAPSW_vm Xdrv 0 d00) as HV.
    unfold SysArmsS.op_file_get; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_choice)| exact HV]| intros ch]. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_tget)| exact HV]| intros t]. cbv zeta.
    match goal with |- context [SysState.sysm_file_get ?a ?b ?c] => destruct (SysState.sysm_file_get a b c) as [r bs] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_note; assumption)| exact HV]| intros ?].
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_report; assumption)| exact HV]| intros ?].
    eapply MokLogicSA.dspecT_bind.
    - eapply MokLogicSA.dspecT_conseq;
        [ (eapply keep_cap_DB with (Xdrv := Xdrv) (kb := kb) (c := 0) (F := CAPS Xdrv) (k := 0) (d00 := d00));
            [lia| exact (FL Xdrv)| destruct (ch =? 0)%N; intros Hc; vm_compute in Hc; discriminate Hc| exact TKB_room]
        | |].
      + intros d s mo RNG A kk HB. eapply MokPrimSA.DB_weak; [|exact HB]. lia.
      + intros x d s mo RNG A kk HB. exact HB.
    - intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
      split; [eapply MokPrimSA.DB_acct; exact HB| exact HB].
  Qed.
  Lemma ACCT_SA_30 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 30%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 30%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. rewrite zstep30_eq.
    assert (HKS : MokPrimSA.KGZ_KS <= KS_SA 30%N) by (apply Z.leb_le; vm_compute; reflexivity).
    apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq; [exact (DBT_op30 Xdrv kb d0)| |].
    - intros d s mo RNG A kk (-> & HD & HC & H1 & H2 & H3 & H4 & ?).
      split; [exact HD| split; [split; [exact HC| apply MokPrimSA.WTA_start; unfold MokPrimSA.HR; lia]| split; lia]].
    - intros x d s mo RNG A kk (HD & ? & H1 & H2). split; [exact HD| lia].
  Qed.
  Lemma DBT_op33 : forall Xdrv kb d00,
    dspecT (DB Xdrv kb MokPrimSA.KGZ_KS (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@SysArmsS.op_fd_open PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa)
           (fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA (0 + MokPrimSA.KGZ_TK) d00 d)).
  Proof.
    intros Xdrv kb d00. pose proof (CAPSW_vm Xdrv 0 d00) as HV.
    unfold SysArmsS.op_fd_open; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_choice)| exact HV]| intros acc].
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_u8)| exact HV]| intros b]. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_tget)| exact HV]| intros t].
    match goal with |- context [SysState.sysm_open ?a ?b ?c] => destruct (SysState.sysm_open a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_tput)| exact HV]| intros ?].
    eapply MokLogicSA.dspecT_bind; [apply VMPF; [(apply MokPrimSA.VMP_note; assumption)| exact HV]| intros ?].
    destruct (r <? 0).
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      eapply MokPrimSA.DB_up; [|exact HB]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia. }
    eapply MokLogicSA.dspecT_bind.
    - eapply MokLogicSA.dspecT_conseq;
        [ apply (MokPrimSA.hput_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK RPR _ _ _ _ Xdrv kb 0 (CAPS Xdrv) 0 d00
                     ltac:(lia) (FL Xdrv));
            [ reflexivity
            | intros Hc; vm_compute in Hc; discriminate Hc
            | intros bs0 [E|E]; cbn [h_p] in E; discriminate E
            | exact TKB_room ]
        | |].
      + intros d s mo RNG A kk HB. eapply MokPrimSA.DB_weak; [|exact HB]. lia.
      + intros x d s mo RNG A kk HB. exact HB.
    - intros ?. apply MokLogicSA.dspecT_ret. intros d s mo RNG A kk HB.
      split; [eapply MokPrimSA.DB_acct; exact HB| exact HB].
  Qed.
  Lemma ACCT_SA_33 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 33%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d /\ SOKPRE d)
           (ZSTEP 33%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. rewrite zstep33_eq.
    assert (HKS : MokPrimSA.KGZ_KS <= KS_SA 33%N) by (apply Z.leb_le; vm_compute; reflexivity).
    apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq; [exact (DBT_op33 Xdrv kb d0)| |].
    - intros d s mo RNG A kk (-> & HD & HC & H1 & H2 & H3 & H4 & ?).
      split; [exact HD| split; [split; [exact HC| apply MokPrimSA.WTA_start; unfold MokPrimSA.HR; lia]| split; lia]].
    - intros x d s mo RNG A kk (HD & ? & H1 & H2). split; [exact HD| lia].
  Qed.
  Lemma TKP_op30 :
    MokTickKitSA.TKP (fun d : DState.dstate aptr ZT ZOBJ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
                     (@SysArmsS.op_file_get PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa) MokPrimSA.KGZ_TK.
  Proof.
    assert (HV : MokPrimSA.vstable (fun d : DState.dstate aptr ZT ZOBJ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))).
    { intros d d' Ho (_ & _ & _ & Hh & _ & _). cbv beta in *. rewrite Hh. exact Ho. }
    unfold SysArmsS.op_file_get; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_choice _ _ HV)| apply MokTickKitSA.TK_choice| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros ch. cbv zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_tget _ HV)| apply MokTickKitSA.TK_tget| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros t. cbv zeta.
    match goal with |- context [SysState.sysm_file_get ?a ?b ?c] => destruct (SysState.sysm_file_get a b c) as [r bs] end.
    cbv beta iota zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_note _ _ _ HV)| apply MokTickKitSA.TK_note| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros ?.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_report _ _ _ _ _ HV)| apply MokTickKitSA.TK_report| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros ?.
    eapply MokTickKitSA.TKP_bind_r with (n1 := MokPrimSA.KGZ_TK) (n2 := 0) (n := MokPrimSA.KGZ_TK);
      [apply TK_keep_cap| intros ?; apply MokTickKitSA.TK_ret'| lia| lia].
  Qed.
  Lemma TICK_SA_30 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 30%N.
  Proof.
    eapply MokTickKitSA.TICK_T_of_TK with (n := MokPrimSA.KGZ_TK).
    - rewrite zstep30_eq. eapply MokTickKitSA.TKP_mono with (n := MokPrimSA.KGZ_TK); [intros d [Ho ?]; exact Ho| exact TKP_op30| lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.
  Qed.
  Lemma TKP_op33 :
    MokTickKitSA.TKP (fun d : DState.dstate aptr ZT ZOBJ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
                     (@SysArmsS.op_fd_open PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa) MokPrimSA.KGZ_TK.
  Proof.
    assert (HV : MokPrimSA.vstable (fun d : DState.dstate aptr ZT ZOBJ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))).
    { intros d d' Ho (_ & _ & _ & Hh & _ & _). cbv beta in *. rewrite Hh. exact Ho. }
    unfold SysArmsS.op_fd_open; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_choice _ _ HV)| apply MokTickKitSA.TK_choice| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros acc.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_u8 _ HV)| apply MokTickKitSA.TK_u8| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros b. cbv zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_tget _ HV)| apply MokTickKitSA.TK_tget| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros t.
    match goal with |- context [SysState.sysm_open ?a ?b ?c] => destruct (SysState.sysm_open a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_tput _ _ HV)| apply MokTickKitSA.TK_tput| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros ?.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := MokPrimSA.KGZ_TK) (n := MokPrimSA.KGZ_TK);
      [exact (MokTickKitSA.VMPt_note _ _ _ HV)| apply MokTickKitSA.TK_note| |
       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros ?.
    destruct (r <? 0).
    { apply MokTickKitSA.TKP_of_TK. eapply MokTickKitSA.TK_mono with (n := 0);
        [apply MokTickKitSA.TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    eapply MokTickKitSA.TKP_bind_r with (n1 := MokPrimSA.KGZ_TK) (n2 := 0) (n := MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.TK_hput| intros ?; apply MokTickKitSA.TK_ret'| lia| lia].
  Qed.
  Lemma TICK_SA_33 : MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 33%N.
  Proof.
    eapply MokTickKitSA.TICK_T_of_TK with (n := MokPrimSA.KGZ_TK).
    - rewrite zstep33_eq. eapply MokTickKitSA.TKP_mono with (n := MokPrimSA.KGZ_TK); [intros d [Ho ?]; exact Ho| exact TKP_op33| lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.
  Qed.

  Lemma VMPt_op28 : MokTickKitSA.VMPt (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa).
  Proof.
    unfold SysArmsS.op_sys_plan; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_choice| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_take| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tget| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tput| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_report| intros ?]). (apply MokTickKitSA.VMPt_ret').
  Qed.
  Lemma VMPt_op31 : MokTickKitSA.VMPt (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa).
  Proof.
    unfold SysArmsS.op_file_unlink; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tget| intros ?]).
    match goal with |- context [SysState.sysm_unlink ?a] => destruct (SysState.sysm_unlink a) as [r s'] end.
    (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tput| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_note| intros ?]). (apply MokTickKitSA.VMPt_ret').
  Qed.
  Lemma VMPt_op32 : MokTickKitSA.VMPt (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa).
  Proof. unfold SysArmsS.op_sys_stat; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. cbv zeta. (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tget| intros ?]); (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_note| intros ?]). (apply MokTickKitSA.VMPt_ret'). Qed.
  Lemma VMPt_op29 : MokTickKitSA.VMPt (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa).
  Proof.
    unfold SysArmsS.op_file_set; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_choice| intros ?]).
    apply MokTickKitSA.VMPt_bind.
    { destruct (_ =? 0)%N; [(apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_take| intros ?]); (apply MokTickKitSA.VMPt_ret')|].
      destruct (_ =? 1)%N; [apply MokTickKitSA.VMPt_bind; [(apply MokTickKitSA.VMPt_bounded)| intros ?; destruct (_ =? 0)%N; [(apply MokTickKitSA.VMPt_ret')| (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_fill| intros ?]); (apply MokTickKitSA.VMPt_ret')]]|].
      (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_hget| intros ?]); (apply MokTickKitSA.VMPt_ret'). }
    intros [p|]; [|(apply MokTickKitSA.VMPt_ret')].
    (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tget| intros ?]).
    match goal with |- context [SysState.sysm_file_set ?a ?b ?c ?e] => destruct (SysState.sysm_file_set a b c e) as [r s'] end.
    (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_tput| intros ?]). destruct (negb _); [(apply MokTickKitSA.VMPt_ret')| (apply MokTickKitSA.VMPt_bind; [apply MokTickKitSA.VMPt_note| intros ?]); (apply MokTickKitSA.VMPt_ret')].
  Qed.

  Lemma CAPS_of_VMPt : forall (m : DslMonad.MD PStateA aptr ZT ZOBJ Z), MokTickKitSA.VMPt m ->
    forall Xdrv d s, CAPS Xdrv d -> Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (m d s).
  Proof. intros m Hm Xdrv d s HC. exact (Hm (CAPS Xdrv) (MokTickKitSA.CAPS_vstable Xdrv) d s HC). Qed.
  Lemma CAPS_SA_28 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 28%N d s).
  Proof. intros Xdrv d s HC ? ? ? ?. rewrite zstep28_eq. exact (CAPS_of_VMPt _ VMPt_op28 Xdrv d s HC). Qed.
  Lemma CAPS_SA_29 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 29%N d s).
  Proof. intros Xdrv d s HC ? ? ? ?. rewrite zstep29_eq. exact (CAPS_of_VMPt _ VMPt_op29 Xdrv d s HC). Qed.
  Lemma CAPS_SA_31 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 31%N d s).
  Proof. intros Xdrv d s HC ? ? ? ?. rewrite zstep31_eq. exact (CAPS_of_VMPt _ VMPt_op31 Xdrv d s HC). Qed.
  Lemma CAPS_SA_32 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 32%N d s).
  Proof. intros Xdrv d s HC ? ? ? ?. rewrite zstep32_eq. exact (CAPS_of_VMPt _ VMPt_op32 Xdrv d s HC). Qed.

  #[local] Notation SOKPOST := (fun p : (Z * DState.dstate aptr ZT ZOBJ) * PStateA =>
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p)) /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t (snd (fst p))))).
  Ltac sysok_arm ek dk sk :=
    intros Xdrv d s _ HS _; rewrite ek;
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA in HS;
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.tall_andS;
    [ first [ exact (dk d s (proj1 HS)) | exact (dk RESV d s (proj1 HS)) ]
    | first [ exact (sk d s HS) | exact (sk RESV d s HS) ] ].
  Lemma SYSOK_SA_28 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 28%N d s).
  Proof. sysok_arm zstep28_eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_28A
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_28A. Qed.
  Lemma SYSOK_SA_29 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 29%N d s).
  Proof. sysok_arm zstep29_eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_29A
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_29A. Qed.
  Lemma SYSOK_SA_30 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 30%N d s).
  Proof. sysok_arm zstep30_eq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_30A RESV
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf)
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_30A. Qed.
  Lemma SYSOK_SA_31 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 31%N d s).
  Proof. sysok_arm zstep31_eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_31A
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_31A. Qed.
  Lemma SYSOK_SA_32 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 32%N d s).
  Proof. sysok_arm zstep32_eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_32A
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_32A. Qed.
  Lemma SYSOK_SA_33 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 33%N d s).
  Proof. sysok_arm zstep33_eq (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_33A RESV
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf)
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_33A. Qed.
  Lemma SYSOK_SA_34 : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d -> FSZ d -> Keeps.tall SOKPOST (ZSTEP 34%N d s).
  Proof. sysok_arm zstep34_eq OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.ad_step_34A
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.keeps_sysok_34A. Qed.
  Lemma CAPS_forget_fd : forall Xdrv pfd (d : DState.dstate aptr ZT ZOBJ), CAPS Xdrv d ->
    CAPS Xdrv (sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.forget_fd pfd (d_h d))).
  Proof.
    intros Xdrv pfd d HC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.forget_fd.
    match goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.forget_first ?k ?sm ?hs] =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS28_34.forget_first_cases k sm hs)
        as [E|(n & o & Hn & H1 & H2 & H3)] end.
    - rewrite E. destruct d. exact HC.
    - rewrite H3.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CLR_ok Xdrv [] d (N.of_nat n) HC) as C.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.slotA,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.setA in C.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth, Nat2N.id in C.
      rewrite H1 in C.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.same_fd in H2.
      destruct o; cbv beta iota in H2; try discriminate H2.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks_nonlib in C by reflexivity.
      exact C.
  Qed.
  Lemma KEEPS_CAPS_op34 : forall Xdrv, MokTickKitSA.KEEPS (CAPS Xdrv) (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa).
  Proof.
    intros Xdrv. pose proof (MokTickKitSA.CAPS_vstable Xdrv) as HV.
    assert (KV : forall X (m : DslMonad.MD PStateA aptr ZT ZOBJ X), MokTickKitSA.VMPt m -> MokTickKitSA.KEEPS (CAPS Xdrv) m)
      by (intros X m Hm; exact (Hm _ HV)).
    unfold SysArmsS.op_fd_close; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; try unfold DslPrimD.modify.
    apply MokTickKitSA.KEEPS_bind; [apply KV; (apply MokTickKitSA.VMPt_hget)| intros w].
    destruct w as [[sl e]|]; [|apply KV; (apply MokTickKitSA.VMPt_ret')].
    destruct (h_p e) as [o|]; [|apply KV; (apply MokTickKitSA.VMPt_ret')]. cbv zeta.
    apply MokTickKitSA.KEEPS_bind; [apply KV; (apply MokTickKitSA.VMPt_tget)| intros t].
    match goal with |- context [SysState.sysm_close ?a ?b ?c] => destruct (SysState.sysm_close a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    apply MokTickKitSA.KEEPS_bind; [apply KV; (apply MokTickKitSA.VMPt_tput)| intros ?].
    apply MokTickKitSA.KEEPS_bind; [apply MokTickKitSA.KEEPS_modify; intros d HC; exact (CAPS_forget_fd Xdrv _ d HC)| intros ?].
    apply MokTickKitSA.KEEPS_bind; [apply KV; (apply MokTickKitSA.VMPt_note)| intros ?].
    apply KV; (apply MokTickKitSA.VMPt_ret').
  Qed.
  Lemma CAPS_SA_34 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 34%N d s).
  Proof. intros Xdrv d s HC ? ? ? ?. rewrite zstep34_eq. exact (KEEPS_CAPS_op34 Xdrv d s HC). Qed.
  Ltac obr := first [ apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret ].
  Ltac obr0 := apply (MokTickKitSA.OB_mono _ 0); [obr | lia].
  Ltac obmod := first [ (apply MokTickKitSA.OB_modify'; intros ?; reflexivity) | (apply MokTickKitSA.OB_modify; intros ?; reflexivity) ].
  Lemma OB_op28 : MokTickKitSA.OB (@SysArmsS.op_sys_plan PStateA aptr psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_sys_plan.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice| intros k].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_take| intros e].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tput| intros _].
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_zreport| intros _; obr0| lia].
  Qed.

  Lemma OB_op29 : MokTickKitSA.OB (@SysArmsS.op_file_set PStateA aptr psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_file_set.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice| intros src].
    apply MokTickKitSA.OB_bind_l.
    { destruct (src =? 0)%N.
      - apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_take| intros e; obr].
      - destruct (src =? 1)%N.
        + apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_bounded| intros n].
          destruct (n =? 0)%N; [obr| apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_fill| intros bs; obr]].
        + apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_hget| intros w; obr]. }
    intros po. destruct po as [p|]; cbv beta iota zeta; [|obr0].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t].
    match goal with |- context [SysState.sysm_file_set ?a ?b ?c ?e] => destruct (SysState.sysm_file_set a b c e) as [r s'] end.
    cbv beta iota zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tput| intros _].
    destruct (negb (r =? 0)); [obr0|].
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _; obr0| lia].
  Qed.
  Lemma OB_op30 : MokTickKitSA.OB (@SysArmsS.op_file_get PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_file_get.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice| intros c]. cbv zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t]. cbv zeta.
    match goal with |- context [SysState.sysm_file_get ?a ?b ?c] => destruct (SysState.sysm_file_get a b c) as [x bs] end.
    cbv beta iota zeta.
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _| lia].
    apply (MokTickKitSA.OB_bind _ _ 1 0 1); [apply MokTickKitSA.OB_zreport| intros _| lia].
    apply MokTickKitSA.OB_bind_l; [| intros _; obr].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD.
    destruct bs as [|b0 bs0]; [obr|]. cbv zeta.
    apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_dup| intros q].
    destruct q as [bs'|]; [apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_hput| intros _; obr]| obr].
  Qed.
  Lemma OB_op31 : MokTickKitSA.OB (@SysArmsS.op_file_unlink PStateA aptr psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_file_unlink.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t].
    match goal with |- context [SysState.sysm_unlink ?a] => destruct (SysState.sysm_unlink a) as [r s'] end.
    cbv beta iota zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tput| intros _].
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _; obr0| lia].
  Qed.
  Lemma OB_op32 : MokTickKitSA.OB (@SysArmsS.op_sys_stat PStateA aptr psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_sys_stat.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t]. cbv zeta.
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _; obr0| lia].
  Qed.
  Lemma OB_op33 : MokTickKitSA.OB (@SysArmsS.op_fd_open PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_fd_open.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice| intros acc].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_u8| intros b]. cbv zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t].
    match goal with |- context [SysState.sysm_open ?a ?b ?c] => destruct (SysState.sysm_open a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tput| intros _]. cbv zeta.
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _| lia].
    destruct (r <? 0); [obr0|].
    apply (MokTickKitSA.OB_mono _ 0); [apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_hput| intros _; obr]| lia].
  Qed.
  Lemma OB_op34 : MokTickKitSA.OB (@SysArmsS.op_fd_close PStateA aptr psa_so set_so_psa) 2.
  Proof.
    unfold SysArmsS.op_fd_close.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_hget| intros w].
    destruct w as [[sl e]|]; cbv beta iota zeta; [|obr0].
    destruct (h_p e) as [o|]; cbv beta iota zeta; [|obr0].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tget| intros t].
    match goal with |- context [SysState.sysm_close ?a ?b ?c] => destruct (SysState.sysm_close a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_tput| intros _]. cbv zeta.
    apply MokTickKitSA.OB_bind_l; [obmod| intros _].
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| intros _; obr0| lia].
  Qed.
  Lemma OUTB_SA_28 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 28%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep28_eq; exact OB_op28| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_29 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 29%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep29_eq; exact OB_op29| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_30 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 30%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep30_eq; exact OB_op30| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_31 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 31%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep31_eq; exact OB_op31| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_32 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 32%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep32_eq; exact OB_op32| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_33 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 33%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep33_eq; exact OB_op33| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.
  Lemma OUTB_SA_34 : MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d /\ SOKPRE d) ZSTEP 34%N.
  Proof. apply (MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
    [rewrite zstep34_eq; exact OB_op34| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia]. Qed.

  Lemma HR_vstable : MokPrimSA.vstable MokPrimSA.HR.
  Proof. intros d d' Hh V. unfold MokPrimSA.HR in *. unfold MokPrimSA.vmeq in V. decompose [and] V. lia. Qed.
  Lemma CHR_vstable : forall Xdrv, MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.HR d).
  Proof. intros Xdrv. apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact HR_vstable]. Qed.
  Lemma KV2 : forall Xdrv X (m : DslMonad.MD PStateA aptr ZT ZOBJ X), MokTickKitSA.VMPt m ->
    MokTickKitSA.KEEPS2 (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) m.
  Proof. intros Xdrv X m Hm. exact (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ m) (Hm _ (CHR_vstable Xdrv))). Qed.
  Lemma hput_CHR : forall Xdrv L kind p n,
    MokPrimSA.libp p = false -> kind <> 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
    MokTickKitSA.KEEPS2 (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) (CAPS Xdrv)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput L (MokPrimSA.KILLD_SA RESV) kind p n).
  Proof.
    intros Xdrv L kind p n Hl Hk Hb.
    apply (MokTickKitSA.KEEPS2_conseq
             (fun d => CAPS Xdrv d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31) _ (CAPS Xdrv) _).
    - intros d (Hc & R0 & R1). split; [exact Hc| split; [exact R0|]].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
    - intros d Hd. exact Hd.
    - apply (MokTickKitSA.KEEPS2_hput_fl RESV REQOK LOGOK Xdrv); [exact (FL Xdrv)| exact Hl| exact Hk| exact Hb].
  Qed.
  Lemma keep_cap_CHR : forall Xdrv kind cap p, kind <> 0 ->
    MokTickKitSA.KEEPS2 (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) (CAPS Xdrv)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD (amallocD RESV) afreeD kind cap p).
  Proof.
    intros Xdrv kind cap p Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keep_capD.
    destruct p as [|b0 p0].
    { apply MokTickKitSA.KEEPS2_ret'. intros d [Hc _]. exact Hc. }
    cbv beta iota zeta.
    eapply MokTickKitSA.KEEPSR_bind;
      [exact (MokTickKitSA.KEEPSR_dup_fl RESV REQOK LOGOK Xdrv (CAPS Xdrv) (fun t => 0 <= t /\ t + 64 < 2 ^ 31) _ _ (FL Xdrv))|].
    intros q. destruct q as [bs|].
    - apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv)).
      + intros d s [[Hc HP] Hb]. pose proof (Hb bs eq_refl) as Ebs.
        refine (hput_CHR Xdrv _ kind _ _ _ Hk _ d s (conj Hc HP)).
        * unfold MokPrimSA.libp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.obj_of_kind.
          match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
        * apply MokPrimSA.hbytes_obj_of_kind. rewrite Ebs.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
            [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.map_byte_of_bytes|].
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.repeatN_repeat.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_repeat. lia.
      + intros _. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
    - apply MokTickKitSA.KEEPS2_ret'. intros d [[Hc _] _]. exact Hc.
  Qed.
  Lemma KEEPS2_CAPS_op30 : forall Xdrv, MokTickKitSA.KEEPS2 (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) (CAPS Xdrv)
      (@SysArmsS.op_file_get PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa).
  Proof.
    intros Xdrv. unfold SysArmsS.op_file_get; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_choice| intros c]. cbv zeta.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_tget| intros t]. cbv zeta.
    match goal with |- context [SysState.sysm_file_get ?a ?b ?c] => destruct (SysState.sysm_file_get a b c) as [r bs] end.
    cbv beta iota zeta.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_note| intros ?].
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_report| intros ?].
    apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv)); [| intros _; apply MokTickKitSA.KEEPS2_ret'; intros d Hd; exact Hd].
    apply keep_cap_CHR. match goal with |- (if ?b then _ else _) <> 0 => destruct b end; intros Hc; vm_compute in Hc; discriminate Hc.
  Qed.
  Lemma KEEPS2_CAPS_op33 : forall Xdrv, MokTickKitSA.KEEPS2 (fun d => CAPS Xdrv d /\ MokPrimSA.HR d) (CAPS Xdrv)
      (@SysArmsS.op_fd_open PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa).
  Proof.
    intros Xdrv. unfold SysArmsS.op_fd_open; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_choice| intros acc].
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_u8| intros b]. cbv zeta.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_tget| intros t].
    match goal with |- context [SysState.sysm_open ?a ?b ?c] => destruct (SysState.sysm_open a b c) as [[r e'] s'] end.
    cbv beta iota zeta.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_tput| intros ?].
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ MokPrimSA.HR d)); [apply KV2; apply MokTickKitSA.VMPt_note| intros ?].
    destruct (r <? 0).
    - apply MokTickKitSA.KEEPS2_ret'. intros d [Hc _]. exact Hc.
    - apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv)).
      + apply hput_CHR; [reflexivity| intros Hc; vm_compute in Hc; discriminate Hc| intros bs0 [E|E]; cbn [h_p] in E; discriminate E].
      + intros _. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.
  Lemma CAPS_SA_30 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 30%N d s).
  Proof. intros Xdrv d s HC H0 H1 ? ?. rewrite zstep30_eq. exact (KEEPS2_CAPS_op30 Xdrv d s (conj HC (conj H0 H1))). Qed.
  Lemma CAPS_SA_33 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d -> SOKPRE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 33%N d s).
  Proof. intros Xdrv d s HC H0 H1 ? ?. rewrite zstep33_eq. exact (KEEPS2_CAPS_op33 Xdrv d s (conj HC (conj H0 H1))). Qed.
End ArmsSysSA.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS GzStateS GzBufferWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunNoWf GzOpenM GzDopenM GzDopenRun GzDopenRunO
  GzDopenRunS GzOpenRunNoWf GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsKitSA MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzqRun GzReadM GzReadFacts GzRdPreProofs GzWriteRun
  GzWriteGrowthPf GzPathS GzCloseRunS GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmSpecSA DinvLiftA SysOkD SysOkDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInvSA.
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

Section ArmsAllSA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable sc : Z.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Abbreviation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Abbreviation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Abbreviation LOGOK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK).
  #[local] Abbreviation dspecT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT NMAX).
  #[local] Abbreviation DINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Abbreviation CAPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS.
  #[local] Abbreviation flaws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK).
  #[local] Abbreviation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                sc).
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS).
  #[local] Abbreviation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).
  #[local] Abbreviation KS_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KS_SA.
  
  Hypothesis IOR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis HREQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ROOM REQOK.
  Hypothesis HAR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ARENA REQOK.
  
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  #[local] Abbreviation DS := (dstate aptr ZT ZOBJ).

  #[local] Abbreviation DSG := (dstate aptr ZT ZOBJ).
  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Definition gzarm_PT {X} (m : DslMonad.MD PStateA aptr ZT ZOBJ X) : Prop :=
    forall Xdrv kb c, dspecT (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA Xdrv kb c (fun _ => True)) m
                             (fun _ => MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA Xdrv kb c (fun _ => True)).

  Lemma gzarm_PT_of_VMP : forall {X} (m : DslMonad.MD PStateA aptr ZT ZOBJ X), VMP m -> gzarm_PT m.
  Proof. intros X m Hv Xdrv kb c. apply (Hv Xdrv kb c (fun _ => True)). intros ? ? ? ?. exact I. Qed.

  Lemma gzarm_PT_bind : forall {X Y} (m : DslMonad.MD PStateA aptr ZT ZOBJ X) (f : X -> DslMonad.MD PStateA aptr ZT ZOBJ Y),
    gzarm_PT m -> (forall x, gzarm_PT (f x)) -> gzarm_PT (bindD m f).
  Proof.
    intros X Y m f Hm Hf Xdrv kb c. eapply MokLogicSA.dspecT_bind; [apply (Hm Xdrv kb c)|].
    intros x. apply (Hf x Xdrv kb c).
  Qed.

  Lemma gzarm_PT_modify_h : forall (f : DSG -> DSG),
    (forall d, d_arena (f d) = d_arena d) -> (forall d, d_blocks (f d) = d_blocks d) ->
    gzarm_PT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof.
    intros f Ha Hb Xdrv kb c. apply MokLogicSA.dspecT_modify.
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [eapply MokPrimSA.DINV_acct; exact HD|].
    cbv beta. split; [eapply MokPrimSA.DINV_blocks; [exact HD| apply Ha| apply Hb]|].
    split; [exact I| split; assumption].
  Qed.

  Lemma gzarm_ACCT_of_PT : forall k, gzarm_PT (ZSTEP k) -> forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA k <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP k)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros k Hp Xdrv kb. eapply MokLogicSA.dspecT_conseq; [apply (Hp Xdrv kb 0)| |].
    - intros d s mo RNG A kk (HD & _ & Hk & Hb & _). pose proof (MokPrimSA.KS_SA_le k) as Hks.
      split; [exact HD|]. split; [exact I| lia].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

  Local Ltac pt_step :=
    first [ apply gzarm_PT_of_VMP;
            first [ apply MokPrimSA.VMP_ret' | apply MokPrimSA.VMP_ret | apply MokPrimSA.VMP_hget | apply MokPrimSA.VMP_choice
                  | apply (MokPrimSA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
                  | apply (MokPrimSA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so) ]
          | apply gzarm_PT_bind; [ | intros ? ]
          | apply gzarm_PT_modify_h; intros ?; reflexivity
          | match goal with |- gzarm_PT (match ?x with _ => _ end) => destruct x end
          | progress cbv beta zeta ].

  Local Ltac tk_step :=
    first [ apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret | apply MokTickKitSA.TK_hget | apply MokTickKitSA.TK_choice
          | apply MokTickKitSA.TK_note | apply MokTickKitSA.TK_report
          | apply MokTickKitSA.TK_modify'; intros ?; reflexivity
          | apply MokTickKitSA.TK_bind0; [ | intros ? ]
          | match goal with |- MokTickKitSA.TK (match ?x with _ => _ end) _ => destruct x end
          | progress cbv beta zeta ].

  Lemma gzarm_step_37 : ZSTEP 37%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma gzarm_step_52 : ZSTEP 52%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_tell PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma gzarm_step_54 : ZSTEP 54%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_eof PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma gzarm_step_57 : ZSTEP 57%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_error PStateA aptr psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma gzarm_PT_37 : gzarm_PT (ZSTEP 37%N).
  Proof. rewrite gzarm_step_37. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer. try unfold znote. cbv zeta. repeat pt_step. Qed.
  Lemma gzarm_PT_52 : gzarm_PT (ZSTEP 52%N).
  Proof.
    rewrite gzarm_step_52. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_tell, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat pt_step.
  Qed.
  Lemma gzarm_PT_54 : gzarm_PT (ZSTEP 54%N).
  Proof.
    rewrite gzarm_step_54. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_eof, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat pt_step.
  Qed.
  Lemma gzarm_PT_57 : gzarm_PT (ZSTEP 57%N).
  Proof.
    rewrite gzarm_step_57. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_error, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. try unfold zreport. cbv zeta.
    repeat pt_step.
  Qed.

  Lemma gzarm_TK_37 : MokTickKitSA.TK (ZSTEP 37%N) 0.
  Proof. rewrite gzarm_step_37. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer. try unfold znote. cbv zeta. repeat tk_step. Qed.
  Lemma gzarm_TK_52 : MokTickKitSA.TK (ZSTEP 52%N) 0.
  Proof.
    rewrite gzarm_step_52. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_tell, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat tk_step.
  Qed.
  Lemma gzarm_TK_54 : MokTickKitSA.TK (ZSTEP 54%N) 0.
  Proof.
    rewrite gzarm_step_54. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_eof, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat tk_step.
  Qed.
  Lemma gzarm_TK_57 : MokTickKitSA.TK (ZSTEP 57%N) 0.
  Proof.
    rewrite gzarm_step_57. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_error, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. try unfold zreport. cbv zeta.
    repeat tk_step.
  Qed.

  Local Ltac vmpt_step :=
    first [ apply MokTickKitSA.VMPt_ret' | apply MokTickKitSA.VMPt_ret | apply MokTickKitSA.VMPt_hget | apply MokTickKitSA.VMPt_choice
          | apply MokTickKitSA.VMPt_note | apply MokTickKitSA.VMPt_report
          | apply MokTickKitSA.VMPt_bind; [ | intros ? ]
          | match goal with |- MokTickKitSA.VMPt (match ?x with _ => _ end) => destruct x end
          | progress cbv beta zeta ].

  Lemma gzarm_VMPt_52 : MokTickKitSA.VMPt (ZSTEP 52%N).
  Proof.
    rewrite gzarm_step_52. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_tell, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat vmpt_step.
  Qed.
  Lemma gzarm_VMPt_54 : MokTickKitSA.VMPt (ZSTEP 54%N).
  Proof.
    rewrite gzarm_step_54. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_eof, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. cbv zeta. repeat vmpt_step.
  Qed.
  Lemma gzarm_VMPt_57 : MokTickKitSA.VMPt (ZSTEP 57%N).
  Proof.
    rewrite gzarm_step_57. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_error, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle. try unfold znote. try unfold zreport. cbv zeta.
    repeat vmpt_step.
  Qed.

  Lemma gzarm_CAPS_of_VMPt : forall k, MokTickKitSA.VMPt (ZSTEP k) ->
    forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP k d s).
  Proof. intros k Hv Xdrv d s HC _ _ _. exact (Hv (CAPS Xdrv) (MokTickKitSA.CAPS_vstable Xdrv) d s HC). Qed.

  Lemma hget_res : forall (F : dstate aptr ZT ZOBJ -> Prop) L kind,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ forall slot e, r = Some (slot, e) -> nthN slot (d_h d) h_empty = e)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L kind).
  Proof.
    intros F L kind HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
    apply (MokTickKitSA.KEEPSR_bind2 F F).
    - apply MokTickKitSA.KEEPS_KEEPS2. exact (MokTickKitSA.VMPt_choice _ F HF).
    - intros start d s Hd. unfold pureD, mret. cbn.
      match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [slot0|] end;
        cbn; split.
      + exact Hd.
      + intros sl e E. inversion E. reflexivity.
      + exact Hd.
      + intros sl e E. discriminate E.
  Qed.

  Lemma gzbs_range : forall sel,
    nthN sel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 65536
    \/ 2147483648 <= nthN sel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0.
  Proof.
    intros sel. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth.
    assert (HF : Forall (fun x => x <= 65536 \/ 2147483648 <= x)
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES.
      repeat (apply Forall_cons; [lia |]). apply Forall_nil. }
    destruct (nth_in_or_default (N.to_nat sel) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0)
      as [Hin | Heq].
    - rewrite Forall_forall in HF. exact (HF _ Hin).
    - rewrite Heq. left. lia.
  Qed.

  Lemma caps37_store : forall Xdrv (d : dstate aptr ZT ZOBJ) slot e g sel r g',
    CAPS Xdrv d -> nthN slot (d_h d) h_empty = e ->
    h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m g
      (nthN sel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0) = (r, g') ->
    CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
      {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ;
         h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g'); h_n := h_n e |})).
  Proof.
    intros Xdrv d slot e g sel r g' HC Hs Ep Eb.
    pose proof (gzbs_range sel) as Hsz.
    set (sz := nthN sel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0) in *.
    
    pose proof Hs as Hs'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in Hs'.
    assert (Hl : (N.to_nat slot < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hlt | Hge]; [exact Hlt |].
      exfalso. rewrite nth_overflow in Hs' by exact Hge. rewrite <- Hs' in Ep. unfold h_empty in Ep. discriminate Ep. }
    assert (Hi : (N.to_nat slot < 16)%nat).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.cp_h _ _ _ HC) as [H16 _]. lia. }
    
    assert (HOI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.cp_okh _ _ _ HC) as O.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH in O. rewrite Forall_forall in O.
      assert (Hin : In e (d_h d)) by (rewrite <- Hs'; apply nth_In; exact Hl).
      pose proof (O e Hin) as Oe. cbv beta in Oe. rewrite Ep in Oe. exact Oe. }
    
    assert (HG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g')
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g'
                    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m in Eb. cbv zeta in Eb. revert Eb.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_rc
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g) sz =? 0) eqn:Er;
        intros Eb; injection Eb as Er0 Eg; subst g'.
      - apply Z.eqb_eq in Er. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_rc in Er. revert Er.
        destruct (negb ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g
                          =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE)
                        || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g
                          =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ)));
          [intros Hx; discriminate Hx |].
        destruct (2 ^ 31 <=? sz) eqn:E31; [intros Hx; discriminate Hx |].
        destruct (negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g =? 0)) eqn:Es;
          [intros Hx; discriminate Hx |].
        intros _.
        apply negb_false_iff, Z.eqb_eq in Es.
        change (2 ^ 31) with 2147483648 in E31. apply Z.leb_gt in E31.
        assert (Hv : 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_want sz <= 65536).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_want.
          destruct (8 <? sz) eqn:E8; [apply Z.ltb_lt in E8; lia | lia]. }
        split; [| reflexivity].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz.
        destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) HOI) as (ND & HM & EM).
        split; [exact ND |]. split; [| exact EM].
        destruct HM as [(HR & RH & HWQ & HUI & HWB & HCP & HSZ) | (HW & WK & HHV)].
        + left. split; [exact HR |]. split.
          * apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferWantS.gz_rhinv_set_want; [exact RH | exact Hv].
          * exact (conj HWQ (conj HUI (conj HWB (conj HCP HSZ)))).
        + right. split; [exact HW |].
          split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferWantS.gz_wokw_set_want; [exact WK | exact Es | exact Hv] | exact HHV].
      - split; [exact HOI | reflexivity]. }
    destruct HG as [HOI' HB].
    set (e' := {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ;
                  h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g'); h_n := h_n e |}).
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.SET_ok Xdrv [] [] d slot e' HC Hi _ _ _ _).
    - intros Hk. vm_compute in Hk. discriminate Hk.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.okh1. exact HOI'.
    - intros bs [E | E]; discriminate E.
    - assert (E1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p e')
                   = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks
                       (h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.slotA slot d))).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.slotA. rewrite Hs, Ep. exact HB. }
      rewrite E1. apply Permutation_refl.
  Qed.

  Lemma caps37_walk : forall Xdrv, MokTickKitSA.KEEPS (CAPS Xdrv)
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer PStateA aptr psa_so set_so_psa).
  Proof.
    intros Xdrv. apply MokTickKitSA.KEEPS_KEEPS2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_buffer. cbv beta.
    apply (MokTickKitSA.KEEPSR_bind (CAPS Xdrv) (CAPS Xdrv)
             (fun w d => CAPS Xdrv d /\ forall slot e, w = Some (slot, e) -> nthN slot (d_h d) h_empty = e)).
    { apply hget_res. apply MokTickKitSA.CAPS_vstable. }
    intros w. destruct w as [[slot e]|].
    - 
      assert (HV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable
                     (fun d => CAPS Xdrv d /\ nthN slot (d_h d) h_empty = e)).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable. intros d d' [HC Hs] Hv.
        split; [exact (MokTickKitSA.CAPS_vstable Xdrv d d' HC Hv)|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq in Hv.
        destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hs. }
      apply (MokTickKitSA.KEEPS2_conseq (fun d => CAPS Xdrv d /\ nthN slot (d_h d) h_empty = e) _ (CAPS Xdrv) (CAPS Xdrv)).
      { intros d Hd. cbv beta in Hd. destruct Hd as [HC Hs]. exact (conj HC (Hs slot e eq_refl)). }
      { intros d Hd. exact Hd. }
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ nthN slot (d_h d) h_empty = e) _).
      { apply MokTickKitSA.KEEPS_KEEPS2. exact (MokTickKitSA.VMPt_choice _ _ HV). }
      intros sel. cbv beta iota zeta.
      destruct (h_p e) as [[] |] eqn:Ep; cbv beta iota zeta;
        try (lazymatch goal with
             | |- MokTickKitSA.KEEPS2 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) =>
                 apply MokTickKitSA.KEEPS2_ret'; intros d [HC _]; exact HC
             | |- MokTickKitSA.KEEPS2 _ _ (retD _) =>
                 apply MokTickKitSA.KEEPS2_ret; intros d [HC _]; exact HC
             end).
      
      match goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m ?g ?sz] =>
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m g sz) as [r g'] eqn:Eb end.
      cbv beta iota zeta.
      apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv) _).
      + apply MokTickKitSA.KEEPS2_modify'. intros d [HC Hs]. cbv beta.
        eapply caps37_store; eassumption.
      + intros u. apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv) _).
        * apply MokTickKitSA.KEEPS_KEEPS2.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
          exact (MokTickKitSA.VMPt_note _ _ (CAPS Xdrv) (MokTickKitSA.CAPS_vstable Xdrv)).
        * intros u'. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
    - 
      apply (MokTickKitSA.KEEPS2_conseq (CAPS Xdrv) _ (CAPS Xdrv) (CAPS Xdrv)).
      { intros d Hd. cbv beta in Hd. exact (proj1 Hd). }
      { intros d Hd. exact Hd. }
      apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv) _).
      { apply MokTickKitSA.KEEPS_KEEPS2. exact (MokTickKitSA.VMPt_choice _ _ (MokTickKitSA.CAPS_vstable Xdrv)). }
      intros sel. cbv beta iota zeta. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.

Lemma sbind_ret36 : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s b s',
  ZIface.sbind m k s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m k s b s' Hq. unfold ZIface.sbind in Hq. destruct (m s) as [[a s1]| | |] eqn:E; cbn in Hq; try discriminate Hq.
  exists a, s1. split; [reflexivity| exact Hq].
Qed.

Lemma gzdopen_opened : forall garb fd mode gh g gh',
  GzDopenM.gzdopen_m (ZHooksS.hooksS garb) fd mode gh = Prog.MRet (Some g, gh') ->
  exists self pblk path gm fd' start, g = GzStateS.gz_opened self pblk path gm fd' start.
Proof.
  intros garb fd mode gh g gh' Hq. unfold GzDopenM.gzdopen_m in Hq.
  destruct (fd <? 0); [cbv [ZIface.sret] in Hq; discriminate Hq|].
  apply sbind_ret36 in Hq as (r & s1 & _ & Hq). destruct r as [[pb ?]|]; [| cbv [ZIface.sret] in Hq; discriminate Hq].
  apply sbind_ret36 in Hq as (og & s2 & E & Hq). apply sbind_ret36 in Hq as (u & s3 & _ & Hq).
  cbv [ZIface.sret] in Hq. injection Hq as -> _.
  destruct (GzDopenRunS.gz_open_m_opened garb _ _ _ _ _ _ E) as (gm & fd' & start & ->).
  do 6 eexists. reflexivity.
Qed.

Lemma gz_opened_OI : forall self pblk path gm fd start,
  List.NoDup (GzStateS.gz_blks (GzStateS.gz_opened self pblk path gm fd start)) ->
  GzOpenRunNoWf.gz_open_ok (GzStateS.gz_opened self pblk path gm fd start) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz (GzStateS.gz_opened self pblk path gm fd start)).
Proof.
  intros self pblk path gm fd start ND (HM & _ & HE).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz _)).
  split; [exact ND|]. split; [| exact HE].
  unfold GzStateS.gz_opened in HM |- *. cbv zeta in HM |- *.
  destruct (GzStateS.gm_mode gm =? GzStateS.GZ_READ) eqn:Erd;
    cbn [GzStateS.gz_mode GzStateS.gz_strm GzStateS.gz_in GzStateS.gz_how GzStateS.gz_again GzStateS.gz_size
         GzStateS.gz_avail_in GzStateS.gz_have] in HM |- *.
  - left. destruct HM as [[_ Hr]|[HW _]]; [| exfalso; unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HW; discriminate HW].
    split; [reflexivity|]. split; [exact Hr|].
    split; [intros z st E; discriminate E|].
    split; [intros z st E; discriminate E|].
    split; [split; [intros z st E; discriminate E| exact I]|].
    split; [intros _; reflexivity|].
    intros _. split; reflexivity.
  - right. destruct HM as [[HR _]|[_ Hw]]; [exfalso; unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HR; discriminate HR|].
    split; [reflexivity|]. split; [exact Hw| reflexivity].
Qed.

  Lemma keeps_extras : forall (F : DS -> Prop), MokPrimSA.vstable F -> forall k,
    MokTickKitSA.KEEPS2 F F (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD PStateA aptr k).
  Proof.
    intros F HF k. induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD].
    - first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d Hd. exact Hd.
    - apply (MokTickKitSA.KEEPS2_bind _ F);
        [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HF|]. intros c.
      apply (MokTickKitSA.KEEPS2_bind _ F); [exact IH|]. intros t.
      first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d Hd. exact Hd.
  Qed.

  Lemma caps36 : forall Xdrv,
    MokTickKitSA.KEEPS2 (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) (MokCapsSA.CAPS Xdrv)
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa).
  Proof.
    intros Xdrv.
    assert (HG : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d))
      by (apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact MokPrimSA.HR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros src.
    
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)).
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]].
      - apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
          [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_hget; exact HG|]. intros w.
        apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
      - apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
          [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros c.
        apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
      - apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
      - apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
          [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros c.
        apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd. }
    intros fdo. destruct fdo as [fd|]; [| apply MokTickKitSA.KEEPS2_ret'; intros d [Hc _]; exact Hc].
    
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros b.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros nx.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [exact (keeps_extras _ HG _)|]. intros xs.
      first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d Hd. exact Hd. }
    intros [mode rw]. cbv beta iota.
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun r d' => exists kept, GzOpenRunNoWf.open_Ro [] r kept
              /\ (forall g, r = Some g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))
              /\ MokCapsSA.capsp Xdrv kept d' /\ 0 <= d_alloc_n d' /\ d_alloc_n d' + MokPrimSA.KGZ_TK < 2 ^ 31).
    { apply (MokGzLiftSA.KEEPSR_zliftS RESV). intros d0 a gh [Hc [Hh0 Hh1]] E ps Hlen.
      pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                    (GzDopenRunO.gzdopen_run_o ZHooksD.G0 fd mode) eq_refl E) as Hrun.
      destruct (MokGzLiftSA.GZRUN_P REQOK HREQ Xdrv [] [] d0 _ GzDopenRun.GZDOPEN_TICKS _ a gh Hc
                  ltac:(cbn [app length]; unfold GzDopenRun.GZDOPEN_TICKS; lia) ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
                  Hh0 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) Hrun) as (_ & _ & HT & HK).
      destruct (HK ps Hlen) as [HR HC]. cbn [app] in HC.
      exists (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh))). split; [exact HR|]. split.
      - intros g Eg. subst a. destruct HR as [_ HS]. destruct (HS g eq_refl) as [Ek Hok].
        rewrite Ek in HC. pose proof (MokGzLiftSA.capsp_nodup _ _ _ HC) as ND. cbn [app] in ND.
        destruct (gzdopen_opened ZHooksD.G0 fd mode _ g gh E) as (self & pblk & path & gm & fd' & start & Eg').
        subst g. exact (gz_opened_OI self pblk path gm fd' start ND Hok).
      - split; [exact HC|].
        change (d_alloc_n (MokPrimSA.zliftS_post d0 (rev (ZHooksS.gs_log gh)) ps gh)) with (ZHooksS.gs_tick gh).
        rewrite MokPrimSA.KGZ_TK_run. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
        unfold GzDopenRun.GZDOPEN_TICKS in HT. lia. }
    intros r. cbv beta. apply MokGzLiftSA.KEEPS2_ex. intros kept.
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => (MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)
                      /\ (GzOpenRunNoWf.open_Ro [] r kept
                          /\ (forall g, r = Some g ->
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))))
      (F2 := MokCapsSA.CAPS Xdrv).
    { intros d (H1 & H2 & H3 & H4 & H5). split; [split; [exact H3| split; assumption]| split; assumption]. }
    { intros d Hd. exact Hd. }
    apply MokGzLiftSA.k2_pure_r. intros [HO HOI].
    assert (HG1 : MokPrimSA.vstable
                    (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)).
    { intros d d' (Hc & R0 & R1) Hv. destruct Hv as (Ha & Hl & Hb & Hh & Hn & Hp). split.
      - apply (MokCapsSA.CAPS_VM_ok Xdrv kept d d' Hc Hh Hb Ha Hl); [rewrite Hn; apply Z.le_refl| exact Hp].
      - rewrite Hn. split; assumption. }
    
    apply (MokTickKitSA.KEEPS2_bind _
             (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact HG1|]. intros _.
    destruct r as [g|].
    - 
      destruct HO as [_ HS]. destruct (HS g eq_refl) as [Ek _]. cbn [app] in Ek.
      apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
        [| intros _; apply MokTickKitSA.KEEPS2_ret'; intros d Hd; exact Hd].
      eapply (MokGzLiftSA.KEEPS2_hput_lib RESV REQOK HREQ HAR); [reflexivity| | reflexivity| | exact (HOI g eq_refl)].
      + rewrite Ek. apply Permutation_refl.
      + cbv. discriminate.
    - 
      destruct HO as [HN _]. pose proof (HN eq_refl) as HP. apply Permutation_sym, Permutation_nil in HP. subst kept.
      apply MokTickKitSA.KEEPS2_ret'. intros d [Hc _]. exact Hc.
  Qed.

  Lemma gzarm_step_36 : ZSTEP 36%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen PStateA aptr
                                       (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma CAPS_SA_36 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 36%N d s).
  Proof. intros Xdrv d s HC H0 H1 _. rewrite gzarm_step_36. exact (caps36 Xdrv d s (conj HC (conj H0 H1))). Qed.

  Lemma OKHd_vstable : MokPrimSA.vstable (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).
  Proof. intros d d' Hd (_ & _ & _ & Hh & _ & _). cbv beta in *. rewrite Hh. exact Hd. Qed.

  Lemma tk_extras : forall k, MokTickKitSA.TK (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD PStateA aptr k) 0.
  Proof.
    intros k. induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD];
      [repeat tk_step| repeat (first [exact IH| tk_step])].
  Qed.

  Local Ltac kh_step HO :=
    first [ apply MokTickKitSA.KEEPS_ret' | apply MokTickKitSA.KEEPS_ret
          | apply MokTickKitSA.VMPt_choice; exact HO | apply MokTickKitSA.VMPt_hget; exact HO
          | apply MokTickKitSA.VMPt_note; exact HO
          | apply MokTickKitSA.KEEPS_bind; [ | intros ? ]
          | progress cbv beta iota zeta
          | match goal with |- MokTickKitSA.KEEPS _ (match ?x with _ => _ end) => destruct x end ].

  Lemma tk36 : MokTickKitSA.TKP (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa)
      (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK).
  Proof.
    pose proof OKHd_vstable as HO.
    assert (HK : 0 <= MokPrimSA.KGZ_TK)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
    assert (HD : 0 <= GzDopenRun.GZDOPEN_TICKS) by (unfold GzDopenRun.GZDOPEN_TICKS; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK)
             (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK));
      [apply MokTickKitSA.VMPt_choice; exact HO| apply MokTickKitSA.TK_choice| | lia| lia]. intros src.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK)
             (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK));
      [ destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta; repeat kh_step HO
      | destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]]; cbv beta iota zeta; repeat tk_step
      | | lia| lia]. intros fdo.
    destruct fdo as [fd|];
      [| apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| lia]].
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK)
             (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK)); [ | | | lia| lia].
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      repeat (first [apply (proj2 (MokTickKitSA.KEEPS_KEEPS2 _ _)); exact (keeps_extras _ HO _)| kh_step HO]). }
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      repeat (first [apply tk_extras| tk_step]). }
    intros [mode rw]. cbv beta iota.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ GzDopenRun.GZDOPEN_TICKS MokPrimSA.KGZ_TK
             (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK));
      [ apply (MokGzLiftSA.KEEPS_zliftS_okh RESV)
      | apply (MokGzLiftSA.TK_zliftS_run RESV);
        exact (MokGzLiftSA.tickrun_of_runL_nowf _ _ _ _ _ (GzDopenRunO.gzdopen_run_o ZHooksD.G0 fd mode))
      | | exact HK| lia]. intros r.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 MokPrimSA.KGZ_TK MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.VMPt_note; exact HO| apply MokTickKitSA.TK_note| | exact HK| lia]. intros _.
    destruct r as [g|].
    - 
      apply (MokTickKitSA.TKP_bind_r _ _ _ MokPrimSA.KGZ_TK 0 MokPrimSA.KGZ_TK);
        [apply MokTickKitSA.TK_hput| intros _; apply MokTickKitSA.TK_ret'| lia| lia].
    - apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| exact HK].
  Qed.

  Lemma TICK_SA_36 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 36%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 36%N (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_TK)).
    - rewrite gzarm_step_36. eapply MokTickKitSA.TKP_mono; [| exact tk36| lia]. intros d Hd. exact (proj1 Hd).
    - unfold GzDopenRun.GZDOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
  Qed.

  #[local] Abbreviation DBm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Ltac gz_side := first [ exact IOR | exact RPR | exact OWNA_so
                              | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.amalloc_rule_of_fds
                                         NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF) ].
  Local Ltac gz_kz := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S,
                        GzDopenRun.GZDOPEN_TICKS in *; lia.

  Lemma vmp_extras : forall k, VMP (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD PStateA aptr k).
  Proof.
    intros k. induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD].
    - first [apply MokPrimSA.VMP_ret' | apply MokPrimSA.VMP_ret].
    - apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_choice| intros c].
      apply MokPrimSA.VMP_bind; [exact IH| intros t].
      first [apply MokPrimSA.VMP_ret' | apply MokPrimSA.VMP_ret].
  Qed.

  Definition acct36_frame (Xdrv : list (aptr * Z)) (d00 : DS) (r : option GzStateS.gzst) (d : DS) : Prop :=
    (forall g, r = Some g -> MokCapsSA.capsp Xdrv (GzStateS.gz_blks g) d
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))
    /\ MokPrimSA.WTA GzDopenRun.GZDOPEN_TICKS d00 d.

  Lemma acct36_frame_vm : forall Xdrv d00 r, MokPrimSA.vstable (acct36_frame Xdrv d00 r).
  Proof.
    intros Xdrv d00 r d d' [HF Hw] Hv. split; [| exact (MokPrimSA.WTA_vm _ _ _ _ Hw Hv)].
    intros g Eg. destruct (HF g Eg) as [Hc Ho]. split; [| exact Ho].
    destruct Hv as (Ha & Hl & Hb & Hh & Hn & Hp).
    apply (MokCapsSA.CAPS_VM_ok Xdrv (GzStateS.gz_blks g) d d' Hc Hh Hb Ha Hl); [rewrite Hn; apply Z.le_refl| exact Hp].
  Qed.

  Lemma acct36_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_KS) (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen PStateA aptr (amallocD RESV) afreeD
              psa_so set_so_psa)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.op_gz_dopen.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros src.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_KS)
                                                         (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { destruct (src =? 0)%N; [| destruct (src =? 1)%N; [| destruct (src =? 2)%N]].
      - eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_hget; first [exact Hv0| gz_side]|]. intros w.
        eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
      - eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros c.
        eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
      - eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
      - eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros c.
        eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd]. }
    intros fdo. destruct fdo as [fd|]; [| eapply MokPrimSA.ret_frame; [gz_kz| intros d _; exact I]].
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb (GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_KS)
                                                         (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros b.
      eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros nx.
      eapply MokLogicSA.dspecT_bind; [eapply vmp_extras; first [exact Hv0| gz_side]|]. intros xs.
      eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd]. }
    intros [mode rw]. cbv beta iota.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r => DBm Xdrv kb MokPrimSA.KGZ_KS (acct36_frame Xdrv d00 r)).
    { apply MokPrimSA.dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq.
      { eapply MokPrimSA.zliftS_DBR with
          (LOGOK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
          (Xdrv := Xdrv) (kb := kb) (c := MokPrimSA.KGZ_KS) (n := GzDopenRun.GZDOPEN_TICKS) (d0 := d0)
          (Pd := CAPS Xdrv d0 /\ MokPrimSA.WTA 0 d00 d0) (F' := acct36_frame Xdrv d00).
        all: try gz_side.
        all: try gz_kz.
        intros [Hc Hw] a gh E.
        assert (Hr0 : 0 <= d_alloc_n d0 /\ d_alloc_n d0 + 64 < 2 ^ 31)
          by (unfold MokPrimSA.WTA, MokPrimSA.HR in Hw; destruct Hw as (Ha & (Hr0 & Hr1) & _); split; lia).
        destruct Hr0 as [Hh0 Hh1].
        pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                      (GzDopenRunO.gzdopen_run_o ZHooksD.G0 fd mode) eq_refl E) as Hrun.
        destruct (MokGzLiftSA.GZRUN_P REQOK HREQ Xdrv [] [] d0 _ GzDopenRun.GZDOPEN_TICKS _ a gh Hc
                    ltac:(cbn [app length]; unfold GzDopenRun.GZDOPEN_TICKS; lia) ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia)
                    Hh0 ltac:(unfold GzDopenRun.GZDOPEN_TICKS; lia) Hrun) as (HLo & HLn & HT & HK).
        split; [exact HLo|]. split; [exact HLn|]. intros ps Hlen.
        destruct (HK ps Hlen) as [HR HC]. cbn [app] in HC.
        split.
        - intros g Eg. subst a. destruct HR as [_ HS]. destruct (HS g eq_refl) as [Ek Hok].
          rewrite Ek in HC. cbn [app] in HC. split; [exact HC|].
          pose proof (MokGzLiftSA.capsp_nodup _ _ _ HC) as ND.
          destruct (gzdopen_opened ZHooksD.G0 fd mode _ g gh E) as (self & pblk & path & gm & fd' & start & Eg').
          subst g. exact (gz_opened_OI self pblk path gm fd' start ND Hok).
        - unfold MokPrimSA.WTA in *.
          change (d_alloc_n (MokPrimSA.zliftS_post d0 (rev (ZHooksS.gs_log gh)) ps gh)) with (ZHooksS.gs_tick gh).
          destruct Hw as (Ha & Hr & _).
          split; [unfold GzDopenRun.GZDOPEN_TICKS in *; lia| split; [exact Hr| unfold GzDopenRun.GZDOPEN_TICKS; lia]]. }
      { intros d s mo RNG A kk (-> & HD & [Hc Hw] & Hk & Hkb).
        split; [reflexivity|]. split; [split; [exact Hc| exact Hw]|]. split; [exact HD|]. split; [lia| exact Hkb]. }
      { intros x d s mo RNG A kk H0. exact H0. } }
    intros r.
    
    eapply MokLogicSA.dspecT_bind;
      [eapply MokPrimSA.VMP_note; first [exact (acct36_frame_vm Xdrv d00 r)| gz_side]|]. intros ?. cbv beta.
    destruct r as [g|].
    - 
      assert (HFg : flaws Xdrv (MokCapsSA.capsp Xdrv (GzStateS.gz_blks g))).
      { eapply MokGzLiftSA.flaws_kept with (o := DslZlibS.ZO_gz g); first [exact HAR| exact HREQ| apply Permutation_refl]. }
      eapply MokLogicSA.dspecT_bind.
      { eapply MokLogicSA.dspecT_conseq.
        { eapply MokPrimSA.hput_lib_DB with
            (Xdrv := Xdrv) (kb := kb) (c := 0) (F := MokCapsSA.capsp Xdrv (GzStateS.gz_blks g)) (G := fun _ _ => True)
            (k := GzDopenRun.GZDOPEN_TICKS) (d00 := d00).
          all: try exact HFg.
          all: try (intros; exact I).
          all: try gz_kz.
          all: try gz_side. }
        { intros d s mo RNG A kk (HD & [HF Hw] & Hk & Hkb). destruct (HF g eq_refl) as [Hc _].
          split; [exact HD|]. split; [split; [exact Hc| exact Hw]|]. split; [lia| exact Hkb]. }
        { intros x d s mo RNG A kk H0. exact H0. } }
      intros ?. eapply MokPrimSA.ret_frame; [lia| intros d _; exact I].
    - eapply MokPrimSA.ret_frame; [gz_kz| intros d _; exact I].
  Qed.

  Lemma ACCT_SA_36 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 36%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 36%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 36%N = GzDopenRun.GZDOPEN_TICKS + MokPrimSA.KGZ_KS) by reflexivity.
    rewrite gzarm_step_36.
    eapply MokLogicSA.dspecT_conseq; [exact (acct36_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1 & _).
      split; [exact HD|].
      split; [split; [exact HC| apply MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

  Lemma ACCT_SA_37 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 37%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 37%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. exact (gzarm_ACCT_of_PT 37%N gzarm_PT_37). Qed.
  Lemma CAPS_SA_37 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 37%N d s).
  Proof. intros Xdrv d s HC _ _ _. rewrite gzarm_step_37. exact (caps37_walk Xdrv d s HC). Qed.
  Lemma TICK_SA_37 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 37%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 37%N 0); [apply MokTickKitSA.TKP_of_TK; exact gzarm_TK_37 | lia].
  Qed.

  Lemma ACCT_SA_52 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 52%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 52%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. exact (gzarm_ACCT_of_PT 52%N gzarm_PT_52). Qed.
  Lemma CAPS_SA_52 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 52%N d s).
  Proof. exact (gzarm_CAPS_of_VMPt 52%N gzarm_VMPt_52). Qed.
  Lemma TICK_SA_52 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 52%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 52%N 0); [apply MokTickKitSA.TKP_of_TK; exact gzarm_TK_52 | lia].
  Qed.

  Lemma ACCT_SA_54 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 54%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 54%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. exact (gzarm_ACCT_of_PT 54%N gzarm_PT_54). Qed.
  Lemma CAPS_SA_54 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 54%N d s).
  Proof. exact (gzarm_CAPS_of_VMPt 54%N gzarm_VMPt_54). Qed.
  Lemma TICK_SA_54 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 54%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 54%N 0); [apply MokTickKitSA.TKP_of_TK; exact gzarm_TK_54 | lia].
  Qed.

  Lemma ACCT_SA_57 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 57%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 57%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof. exact (gzarm_ACCT_of_PT 57%N gzarm_PT_57). Qed.
  Lemma CAPS_SA_57 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 57%N d s).
  Proof. exact (gzarm_CAPS_of_VMPt 57%N gzarm_VMPt_57). Qed.
  Lemma TICK_SA_57 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 57%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 57%N 0); [apply MokTickKitSA.TKP_of_TK; exact gzarm_TK_57 | lia].
  Qed.

  Lemma run53 : forall fd g, GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0
      (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk fd 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
      (GzStateS.gz_blks g) (fun _ kept => kept = GzStateS.gz_blks g).
  Proof.
    intros fd g.
    apply (GzRunNoWf.gz_runL_bind00_nowf ZHooksD.G0 _ (fun o _ => ZIface.sret (GzqS.gzoffset_m g o)) _
             (fun _ kept => kept = GzStateS.gz_blks g)).
    - apply GzOpenRunNoWf.gz_runL_lseek_nowf. intros r. reflexivity.
    - intros a kept Hk. apply GzRunNoWf.gz_runL_ret_nowf; [lia| lia| exact Hk].
  Qed.

  Lemma rhinv_set_eof0 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzStateS.gz_set_eof 0 g).
  Proof.
    intros g H0. unfold GzReadM.gz_rhinv in H0 |- *.
    destruct H0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj (or_introl eq_refl)
            (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
  Qed.

  Lemma clearerr_OI : forall g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g) ->
    List.NoDup (GzStateS.gz_blks (GzqS.gz_clearerr_m g)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz (GzqS.gz_clearerr_m g)).
  Proof.
    intros g HO. unfold GzqS.gz_clearerr_m.
    destruct (GzqS.gz_valid g) eqn:GV; intros ND; [| exact HO].
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g)) in HO as (ND0 & HM & HE).
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz _)).
    split; [exact ND|]. split; [| intros _; reflexivity].
    destruct HM as [(HR & Hr & HQ & HU & HB & HC & HS) | (HW & WK & HV)].
    - assert (ER : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = true) by (rewrite HR; apply Z.eqb_refl).
      unfold GzqS.gz_clearerr_eof. rewrite ER. cbv beta iota. left.
      split; [exact HR|]. split.
      + apply GzReadFacts.rhinv_error_m; [| left; reflexivity].
        apply GzRdPreProofs.pp_rhinv_past0. apply rhinv_set_eof0. exact Hr.
      + exact (conj HQ (conj HU (conj HB (conj HC HS)))).
    - assert (EW : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (rewrite HW; reflexivity).
      unfold GzqS.gz_clearerr_eof. rewrite EW. cbv beta iota. right.
      split; [exact HW|]. split; [exact (GzWriteGrowthPf.wokw_err_ok g WK)| exact HV].
  Qed.

  Lemma caps53 : forall Xdrv,
    MokTickKitSA.KEEPS2 (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) (MokCapsSA.CAPS Xdrv)
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa).
  Proof.
    intros Xdrv.
    assert (HG : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d))
      by (apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact MokPrimSA.HR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun h d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)
             /\ forall slot n g, h = Some (slot, n, g) -> h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)).
    { eapply MokGzLiftSA.KEEPSR_bindR; [exact (MokGzLiftSA.KEEPSR_hget _ _ _ HG)|]. intros w. cbv beta.
      destruct w as [[slot e]|].
      - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|];
          first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]; intros d [Hd Hs]; (split; [exact Hd|]);
          intros slot' n' g' E; try discriminate E.
        injection E as <- <- <-. rewrite (Hs slot e eq_refl). exact Ep.
      - first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]. intros d [Hd _]. split; [exact Hd|].
        intros slot' n' g' E. discriminate E. }
    intros h. destruct h as [[[slot n] g]|]; [| apply MokTickKitSA.KEEPS2_ret'; intros d [[Hc _] _]; exact Hc].
    cbv beta iota.
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g))
      (F2 := MokCapsSA.CAPS Xdrv).
    { intros d [Hd Hs]. split; [exact Hd| exact (Hs slot n g eq_refl)]. }
    { intros d Hd. exact Hd. }
    
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv)).
    { destruct (GzqS.gz_valid g).
      - eapply (MokGzLiftSA.KEEPS2_gzslot_same RESV REQOK HREQ Xdrv slot g _ 0 (fun _ kept => kept = GzStateS.gz_blks g)).
        + lia.
        + intros a kept ->. apply Permutation_refl.
        + intros d [[Hc [Hh0 Hh1]] Hs]. split; [exact Hc|]. split; [exact Hs|]. split; [exact Hh0|]. split; [lia|].
          intros a gh E.
          exact (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d) _ _ (run53 (GzStateS.gz_fd g) g) eq_refl E).
      - first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d [[Hc _] _]. exact Hc. }
    intros r.
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact (MokTickKitSA.CAPS_vstable Xdrv)|].
    intros _. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.

  Lemma caps56 : forall Xdrv,
    MokTickKitSA.KEEPS2 (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) (MokCapsSA.CAPS Xdrv)
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa).
  Proof.
    intros Xdrv.
    assert (HG : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d))
      by (apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact MokPrimSA.HR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun h d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)
             /\ forall slot n g, h = Some (slot, n, g) -> h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)).
    { eapply MokGzLiftSA.KEEPSR_bindR; [exact (MokGzLiftSA.KEEPSR_hget _ _ _ HG)|]. intros w. cbv beta.
      destruct w as [[slot e]|].
      - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|];
          first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]; intros d [Hd Hs]; (split; [exact Hd|]);
          intros slot' n' g' E; try discriminate E.
        injection E as <- <- <-. rewrite (Hs slot e eq_refl). exact Ep.
      - first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]. intros d [Hd _]. split; [exact Hd|].
        intros slot' n' g' E. discriminate E. }
    intros h. destruct h as [[[slot n] g]|];
      [| first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros d [[Hc _] _]; exact Hc].
    cbv beta iota.
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g))
      (F2 := MokCapsSA.CAPS Xdrv).
    { intros d [Hd Hs]. split; [exact Hd| exact (Hs slot n g eq_refl)]. }
    { intros d Hd. exact Hd. }
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun g1 d' => (exists kept, Permutation (GzStateS.gz_blks g1) kept
                                       /\ MokCapsSA.capsp Xdrv kept (MokPrimSA.hclr slot d'))
              /\ (N.to_nat slot < 16)%nat
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g1)).
    { apply (MokGzLiftSA.KEEPSR_zliftS RESV). intros d0 a gh [[Hc [Hh0 Hh1]] Hs] E ps Hlen.
      destruct (MokCapsKitSA.slot_in _ _ _ _ _ Hc Hs) as [Hi Ho].
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) Ho) as (_ & _ & HE).
      pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                    (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) HE (Permutation_refl _)) eq_refl E)
        as Hrun.
      destruct (MokGzLiftSA.GZRUN_SLOT REQOK HREQ Xdrv d0 slot g _ 0 _ a gh Hc Hs ltac:(lia) Hh0 ltac:(lia) Hrun)
        as (_ & _ & _ & HK).
      destruct (HK ps Hlen) as [[HP Ea] HC].
      split; [exists (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh))); split; [exact HP| exact HC]|].
      split; [exact Hi|].
      subst a. apply clearerr_OI; [exact Ho|].
      exact (Permutation_NoDup (Permutation_sym HP) (MokGzLiftSA.capsp_nodup _ _ _ HC)). }
    intros g1. cbv beta.
    
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv)).
    { apply MokTickKitSA.KEEPS2_modify'. intros d [[kept [HP HC]] [Hi HO1]].
      exact (MokGzLiftSA.gz_store_caps Xdrv kept d slot g1 n HC Hi HP HO1). }
    intros _.
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact (MokTickKitSA.CAPS_vstable Xdrv)|].
    intros _. first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d Hd. exact Hd.
  Qed.

  Lemma gzarm_step_53 : ZSTEP 53%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset PStateA aptr
                                       (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.
  Lemma gzarm_step_56 : ZSTEP 56%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr PStateA aptr
                                       (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma CAPS_SA_53 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 53%N d s).
  Proof. intros Xdrv d s HC H0 H1 _. rewrite gzarm_step_53. exact (caps53 Xdrv d s (conj HC (conj H0 H1))). Qed.

  Lemma CAPS_SA_56 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 56%N d s).
  Proof. intros Xdrv d s HC H0 H1 _. rewrite gzarm_step_56. exact (caps56 Xdrv d s (conj HC (conj H0 H1))). Qed.

  Lemma gzarm_TK_53 : MokTickKitSA.TK (ZSTEP 53%N) 0.
  Proof.
    rewrite gzarm_step_53.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_hget| intros w]| intros h].
    - destruct w as [[slot e]|]; cbv beta iota; [destruct (h_p e) as [o|]; [destruct o|]; cbv beta iota|];
        apply MokTickKitSA.TK_ret'.
    - destruct h as [[[slot n] g]|]; cbv beta iota; [| apply MokTickKitSA.TK_ret'].
      apply MokTickKitSA.TK_bind0;
        [| intros r; apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros _; apply MokTickKitSA.TK_ret']].
      destruct (GzqS.gz_valid g); [| apply MokTickKitSA.TK_ret'].
      apply (MokGzLiftSA.TK_zliftS_run RESV).
      exact (MokGzLiftSA.tickrun_of_runL_nowf _ _ _ _ _ (run53 (GzStateS.gz_fd g) g)).
  Qed.

  Lemma TICK_SA_53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 53%N.
  Proof. apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 53%N 0); [apply MokTickKitSA.TKP_of_TK; exact gzarm_TK_53 | lia]. Qed.

  Lemma TKP_bind_R : forall (PRE : DS -> Prop) {X Y} (Q : X -> DS -> Prop) (m : DslMonad.MD PStateA aptr ZT ZOBJ X)
      (f : X -> DslMonad.MD PStateA aptr ZT ZOBJ Y) n1 n2 n,
    MokTickKitSA.KEEPSR PRE Q m -> MokTickKitSA.TK m n1 -> (forall x, MokTickKitSA.TKP (Q x) (f x) n2) -> 0 <= n2 ->
    n1 + n2 <= n -> MokTickKitSA.TKP PRE (bindD m f) n.
  Proof.
    intros PRE X Y Q m f n1 n2 n Hk Hm Hf Hn2 Hn d s H0 H1 HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (MokTickKitSA.tall_conj _ _ _ (Hk d s HP) (Hm d s H0 ltac:(lia)))|].
    intros p [Hp1 Hp2]. cbv beta in Hp1, Hp2.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p) ltac:(lia) ltac:(lia) Hp1)|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

  Lemma tk56 : MokTickKitSA.TKP (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa) 0.
  Proof.
    pose proof OKHd_vstable as HO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    apply (TKP_bind_R _ (fun h d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)
                              /\ forall slot n g, h = Some (slot, n, g) ->
                                   h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) _ _ 0 0 0);
      [ | | | lia| lia].
    { eapply MokGzLiftSA.KEEPSR_bindR; [exact (MokGzLiftSA.KEEPSR_hget _ _ _ HO)|]. intros w. cbv beta.
      destruct w as [[slot e]|].
      - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|];
          first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]; intros d [Hd Hs]; (split; [exact Hd|]);
          intros slot' n' g' E; try discriminate E.
        injection E as <- <- <-. rewrite (Hs slot e eq_refl). exact Ep.
      - first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret]. intros d [Hd _]. split; [exact Hd|].
        intros slot' n' g' E. discriminate E. }
    { apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_hget| intros w].
      destruct w as [[slot e]|]; cbv beta iota; [destruct (h_p e) as [o|]; [destruct o|]; cbv beta iota|];
        apply MokTickKitSA.TK_ret'. }
    intros h. destruct h as [[[slot n] g]|]; cbv beta iota;
      [| apply MokTickKitSA.TKP_of_TK; apply MokTickKitSA.TK_ret'].
    apply (MokTickKitSA.TKP_bind_r _ _ _ 0 0 0); [| intros g1| lia| lia].
    - intros d s H0 H1 [HOd Hs].
      pose proof (MokPrimSA.okh_slot_OI _ slot _ HOd (Hs slot n g eq_refl)) as Ho.
      pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) Ho) as (_ & _ & HE).
      exact (MokGzLiftSA.TK_zliftS_run RESV _ 0
               (MokGzLiftSA.tickrun_of_runL_nowf _ _ _ _ _
                  (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) HE (Permutation_refl _))) d s H0 H1).
    - apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_hstore| intros _].
      apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros _; apply MokTickKitSA.TK_ret'].
  Qed.

  Lemma TICK_SA_56 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 56%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 56%N 0).
    - rewrite gzarm_step_56. eapply MokTickKitSA.TKP_mono; [| exact tk56| lia]. intros d Hd. exact (proj1 Hd).
    - lia.
  Qed.

  Lemma hget_slot_DB : forall L kind Xdrv kb c (F : DS -> Prop), MokPrimSA.vstable F ->
    dspecT (DBm Xdrv kb c F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L kind)
           (fun w d s mo RNG A k => DBm Xdrv kb c F d s mo RNG A k
                                    /\ forall slot e, w = Some (slot, e) -> nthN slot (d_h d) h_empty = e).
  Proof.
    intros L kind Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact HF| gz_side]|]. intros start.
    apply MokPrimSA.dspecT_pure. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|]. cbv beta.
    match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [slot0|] end;
      cbn [fst snd]; (split; [exact HB|]).
    - intros sl e E. inversion E. reflexivity.
    - intros sl e E. discriminate E.
  Qed.

  Local Ltac acct_handle Hv :=
    eapply MokLogicSA.dspecT_bind; [apply (hget_slot_DB _ _ _ _ _ _ Hv)|]; intros w; cbv beta;
    destruct w as [[slot e]|]; cbv beta iota;
    [ destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|]; cbv beta iota;
      apply MokLogicSA.dspecT_ret; intros d s mo RNG A k [HB Hs]; (split; [eapply MokPrimSA.DB_acct; exact HB|]);
      (split; [exact HB|]); intros slot' n' g' E; try discriminate E;
      injection E as <- <- <-; rewrite (Hs slot e eq_refl); exact Ep
    | apply MokLogicSA.dspecT_ret; intros d s mo RNG A k [HB _]; (split; [eapply MokPrimSA.DB_acct; exact HB|]);
      (split; [exact HB|]); intros slot' n' g' E; discriminate E ].

  Lemma acct53_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset PStateA aptr (amallocD RESV) afreeD
              psa_so set_so_psa)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_offset,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun h d s mo RNG A k =>
      DBm Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d) d s mo RNG A k
      /\ forall slot n g, h = Some (slot, n, g) -> h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)).
    { acct_handle Hv0. }
    intros h. destruct h as [[[slot n] g]|]; cbv beta iota.
    2: { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _]. split; [eapply MokPrimSA.DB_acct; exact HB|].
         destruct HB as (HD & _ & Hk & Hkb). split; [exact HD| split; [exact I| split; [lia| exact Hkb]]]. }
    
    eapply MokLogicSA.dspecT_conseq with
      (P := DBm Xdrv kb 0 (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                                    /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)));
      [| intros d s mo RNG A k [(HD & HF & Hk & Hkb) Hs];
         split; [exact HD| split; [split; [exact HF| exact (Hs slot n g eq_refl)]| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb 0 (fun _ => True)).
    { destruct (GzqS.gz_valid g); [| eapply MokPrimSA.ret_frame; [lia| intros d _; exact I]].
      apply MokPrimSA.dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq.
      { eapply MokPrimSA.zliftS_DBR with
          (LOGOK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
          (Xdrv := Xdrv) (kb := kb) (c := 0) (n := 0) (d0 := d0)
          (Pd := (CAPS Xdrv d0 /\ MokPrimSA.WTA 0 d00 d0) /\ h_p (nthN slot (d_h d0) h_empty) = Some (DslZlibS.ZO_gz g))
          (F' := fun _ _ => True).
        all: try gz_side.
        all: try lia.
        intros [[Hc Hw] Hs] a gh E.
        assert (Hr0 : 0 <= d_alloc_n d0 /\ d_alloc_n d0 + 64 < 2 ^ 31)
          by (unfold MokPrimSA.WTA, MokPrimSA.HR in Hw; destruct Hw as (Ha & (Hr0 & Hr1) & _); split; lia).
        destruct Hr0 as [Hh0 Hh1].
        pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _ (run53 (GzStateS.gz_fd g) g) eq_refl E)
          as Hrun.
        destruct (MokGzLiftSA.GZRUN_SLOT REQOK HREQ Xdrv d0 slot g _ 0 _ a gh Hc Hs ltac:(lia) Hh0 ltac:(lia) Hrun)
          as (HLo & HLn & _ & _).
        split; [exact HLo|]. split; [exact HLn|]. intros ps _. exact I. }
      { intros d s mo RNG A k (-> & HD & HF & Hk & Hkb).
        split; [reflexivity|]. split; [exact HF|]. split; [exact HD|]. split; [lia| exact Hkb]. }
      { intros x d s mo RNG A k H0. exact H0. } }
    intros r.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_note; first [intros ? ? _ _; exact I| gz_side]|]. intros ?. cbv beta.
    eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
  Qed.

  Lemma acct56_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr PStateA aptr (amallocD RESV) afreeD
              psa_so set_so_psa)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.op_gz_clearerr,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun h d s mo RNG A k =>
      DBm Xdrv kb 0 (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d) d s mo RNG A k
      /\ forall slot n g, h = Some (slot, n, g) -> h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)).
    { acct_handle Hv0. }
    intros h. destruct h as [[[slot n] g]|]; cbv beta iota.
    2: { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _]. split; [eapply MokPrimSA.DB_acct; exact HB|].
         destruct HB as (HD & _ & Hk & Hkb). split; [exact HD| split; [exact I| split; [lia| exact Hkb]]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := DBm Xdrv kb 0 (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                                    /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)));
      [| intros d s mo RNG A k [(HD & HF & Hk & Hkb) Hs];
         split; [exact HD| split; [split; [exact HF| exact (Hs slot n g eq_refl)]| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb 0 (fun _ => True)).
    { apply MokPrimSA.dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq.
      { eapply MokPrimSA.zliftS_DBR with
          (LOGOK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
          (Xdrv := Xdrv) (kb := kb) (c := 0) (n := 0) (d0 := d0)
          (Pd := (CAPS Xdrv d0 /\ MokPrimSA.WTA 0 d00 d0) /\ h_p (nthN slot (d_h d0) h_empty) = Some (DslZlibS.ZO_gz g))
          (F' := fun _ _ => True).
        all: try gz_side.
        all: try lia.
        intros [[Hc Hw] Hs] a gh E.
        assert (Hr0 : 0 <= d_alloc_n d0 /\ d_alloc_n d0 + 64 < 2 ^ 31)
          by (unfold MokPrimSA.WTA, MokPrimSA.HR in Hw; destruct Hw as (Ha & (Hr0 & Hr1) & _); split; lia).
        destruct Hr0 as [Hh0 Hh1].
        destruct (MokCapsKitSA.slot_in _ _ _ _ _ Hc Hs) as [Hi Ho].
        pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) Ho) as (_ & _ & HE).
        pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                      (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) HE (Permutation_refl _)) eq_refl E)
          as Hrun.
        destruct (MokGzLiftSA.GZRUN_SLOT REQOK HREQ Xdrv d0 slot g _ 0 _ a gh Hc Hs ltac:(lia) Hh0 ltac:(lia) Hrun)
          as (HLo & HLn & _ & _).
        split; [exact HLo|]. split; [exact HLn|]. intros ps _. exact I. }
      { intros d s mo RNG A k (-> & HD & HF & Hk & Hkb).
        split; [reflexivity|]. split; [exact HF|]. split; [exact HD|]. split; [lia| exact Hkb]. }
      { intros x d s mo RNG A k H0. exact H0. } }
    intros g1.
    
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
    eapply MokLogicSA.dspecT_bind; [eapply gzarm_PT_modify_h; intros ?; reflexivity|]. intros ?. cbv beta.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_note; first [intros ? ? _ _; exact I| gz_side]|]. intros ?. cbv beta.
    eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
  Qed.

  Lemma ACCT_SA_53 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 53%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 53%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 53%N = 0) by reflexivity.
    rewrite gzarm_step_53.
    eapply MokLogicSA.dspecT_conseq; [exact (acct53_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1 & _).
      split; [exact HD|].
      split; [split; [exact HC| apply MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

  Lemma ACCT_SA_56 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 56%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 56%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 56%N = 0) by reflexivity.
    rewrite gzarm_step_56.
    eapply MokLogicSA.dspecT_conseq; [exact (acct56_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1 & _).
      split; [exact HD|].
      split; [split; [exact HC| apply MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

  #[local] Abbreviation OKHn := (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).
  
  #[local] Abbreviation Lz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz.

  Lemma KEEPSR_pure_k : forall (F : DS -> Prop) {X} (Q : X -> DS -> Prop) (f : DS -> X * DS),
    (forall d, F d -> Q (fst (f d)) (snd (f d))) -> MokTickKitSA.KEEPSR F Q (pureD f).
  Proof. intros F X Q f Hf d s Hd. unfold pureD, mret. cbn. exact (Hf d Hd). Qed.

  Lemma KEEPSR_pure_r : forall (A0 : DS -> Prop) (Pp : Prop) {X} (Q : X -> DS -> Prop) (m : DslMonad.MD PStateA aptr ZT ZOBJ X),
    (Pp -> MokTickKitSA.KEEPSR A0 Q m) -> MokTickKitSA.KEEPSR (fun d => A0 d /\ Pp) Q m.
  Proof. intros A0 Pp X Q m Hm d s [Ha Hp]. exact (Hm Hp d s Ha). Qed.

  Lemma TKP_pure_r : forall (A0 : DS -> Prop) (Pp : Prop) {X} (m : DslMonad.MD PStateA aptr ZT ZOBJ X) n,
    (Pp -> MokTickKitSA.TKP A0 m n) -> MokTickKitSA.TKP (fun d => A0 d /\ Pp) m n.
  Proof. intros A0 Pp X m n Hm d s H0 H1 [Ha Hp]. exact (Hm Hp d s H0 H1 Ha). Qed.

  Lemma bounded_le : forall L cap x,
    ((Z.to_N x mod ((if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap) + 1)) <= cap)%N.
  Proof.
    intros L cap x. destruct (DSL_BUF_MAX L <? cap)%N eqn:E.
    - apply N.ltb_lt in E. pose proof (N.mod_lt (Z.to_N x) (DSL_BUF_MAX L + 1) ltac:(lia)) as Hm. lia.
    - pose proof (N.mod_lt (Z.to_N x) (cap + 1) ltac:(lia)) as Hm. lia.
  Qed.

  Lemma KEEPSR_bounded : forall (F : DS -> Prop) L cap, MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ (r <= cap)%N)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L cap).
  Proof.
    intros F L cap HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded.
    eapply MokGzLiftSA.KEEPSR_bindR with (Q1 := fun _ d => F d); [exact (MokTickKitSA.VMPt_u16 F HF)|].
    intros x. cbv zeta. first [apply MokTickKitSA.KEEPSR_ret' | apply MokTickKitSA.KEEPSR_ret].
    intros d Hd. split; [exact Hd| apply bounded_le].
  Qed.

  Lemma zslice_len : forall lo w l, 0 <= w -> (length (zslice lo (lo + w) l) <= Z.to_nat w)%nat.
  Proof. intros lo w l Hw. unfold zslice. rewrite length_firstn. replace (lo + w - lo) with w by lia. lia. Qed.

  Lemma take_w_bound : forall A (want cap : N), (want <= cap)%N ->
    0 <= (if (if A <? Z.of_N want then A else Z.of_N want) <? 0 then 0 else (if A <? Z.of_N want then A else Z.of_N want))
    /\ (Z.to_nat ((if (if A <? Z.of_N want then A else Z.of_N want) <? 0 then 0
                   else (if A <? Z.of_N want then A else Z.of_N want))%Z) <= N.to_nat cap)%nat.
  Proof.
    intros A want cap Hw.
    destruct (A <? Z.of_N want) eqn:E1; [apply Z.ltb_lt in E1| apply Z.ltb_ge in E1].
    - destruct (A <? 0) eqn:E2; [apply Z.ltb_lt in E2| apply Z.ltb_ge in E2]; split; lia.
    - destruct (Z.of_N want <? 0) eqn:E2; [apply Z.ltb_lt in E2| apply Z.ltb_ge in E2]; split; lia.
  Qed.

  Lemma KEEPSR_take_len : forall (F : DS -> Prop) L cap, MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ (length r <= N.to_nat cap)%nat)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L cap).
  Proof.
    intros F L cap HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    eapply MokGzLiftSA.KEEPSR_bindR; [exact (KEEPSR_bounded F L cap HF)|]. intros want. cbv beta.
    apply KEEPSR_pure_k. intros d [Hd Hw]. cbv beta zeta. cbn [fst snd].
    pose proof (take_w_bound (d_fe d - d_pc d) want cap Hw) as [W0 W1].
    split.
    - apply (HF d); [exact Hd|]. unfold MokPrimSA.vmeq. destruct d. cbn. repeat split; reflexivity.
    - eapply Nat.le_trans; [apply zslice_len; exact W0| exact W1].
  Qed.

  Lemma KEEPSR_cstr_caps : forall Xdrv (P : Z -> Prop), MokPrimSA.vstable (fun d => CAPS Xdrv d /\ P (d_alloc_n d)) ->
    MokTickKitSA.KEEPSR (fun d => CAPS Xdrv d /\ P (d_alloc_n d))
      (fun q d => (CAPS Xdrv d /\ P (d_alloc_n d)) /\ forall l, q = Some l -> (length l <= 256)%nat)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz 255).
  Proof.
    intros Xdrv P HV. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    eapply MokGzLiftSA.KEEPSR_bindR; [exact (KEEPSR_take_len _ Lz 255 HV)|]. intros p. cbv beta.
    apply KEEPSR_pure_r. intros Hp. change (N.to_nat 255) with 255%nat in Hp.
    eapply MokTickKitSA.KEEPSR_conseq;
      [| | exact (MokTickKitSA.KEEPSR_dup_fl RESV REQOK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
                    Xdrv (CAPS Xdrv) P p 1 (FL Xdrv))].
    - intros d Hd. exact Hd.
    - intros q d [Hd Hq]. split; [exact Hd|]. intros l El. rewrite (Hq l El). rewrite length_app, length_map. change (length p + 1 <= 256)%nat. lia.
  Qed.

  Lemma KEEPSR_dup_okh : forall p extra,
    MokTickKitSA.KEEPSR OKHn
      (fun q d => OKHn d /\ forall bs, q = Some bs -> bs = map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.byte_of p
                                                        ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.repeatN extra 0)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz p extra).
  Proof.
    intros p extra. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- MokTickKitSA.KEEPSR _ _ (if ?b then _ else _) => destruct b end.
    - apply MokTickKitSA.KEEPSR_ret'. intros d Hd. cbv beta. split; [exact Hd| intros bs E; discriminate].
    - apply (MokTickKitSA.KEEPSR_bind2 _ OKHn); [exact (MokTickKitSA.KEEPS_zalloc RESV _)|].
      intros ok. apply MokTickKitSA.KEEPSR_ret'. intros d Hd. cbv beta. split; [exact Hd|].
      intros bs E. destruct ok; cbv beta iota in E; [injection E as E; symmetry; exact E| discriminate].
  Qed.

  Lemma KEEPSR_cstr_okh :
    MokTickKitSA.KEEPSR OKHn (fun q d => OKHn d /\ forall l, q = Some l -> (length l <= 256)%nat)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz 255).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    eapply MokGzLiftSA.KEEPSR_bindR; [exact (KEEPSR_take_len _ Lz 255 OKHd_vstable)|]. intros p. cbv beta.
    apply KEEPSR_pure_r. intros Hp. change (N.to_nat 255) with 255%nat in Hp.
    eapply MokTickKitSA.KEEPSR_conseq; [| | exact (KEEPSR_dup_okh p 1)].
    - intros d Hd. exact Hd.
    - intros q d [Hd Hq]. split; [exact Hd|]. intros l El. rewrite (Hq l El). rewrite length_app, length_map. change (length p + 1 <= 256)%nat. lia.
  Qed.

  Lemma TK_cstr : MokTickKitSA.TK
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz 255) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_take| intros p; apply MokTickKitSA.TK_dup].
  Qed.

  Lemma gzopen_opened : forall garb path mode gh g gh',
    GzOpenM.gzopen_m (ZHooksS.hooksS garb) path mode gh = Prog.MRet (Some g, gh') ->
    exists self pblk path' gm fd' start, g = GzStateS.gz_opened self pblk path' gm fd' start.
  Proof.
    intros garb path mode gh g gh' Hq. unfold GzOpenM.gzopen_m in Hq.
    destruct (GzDopenRunS.gz_open_m_opened garb _ _ _ _ _ _ Hq) as (gm & fd' & start & ->).
    do 6 eexists. reflexivity.
  Qed.

  Lemma path_ok35 : forall l, (length l <= 256)%nat ->
    Z.of_nat (length (firstn (DeflateApi2.zstrlen l) l)) <= GzPathS.GZ_PATH_MAX.
  Proof. intros l Hl. rewrite length_firstn. unfold GzPathS.GZ_PATH_MAX. lia. Qed.

  Lemma caps35 : forall Xdrv,
    MokTickKitSA.KEEPS2 (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) (MokCapsSA.CAPS Xdrv)
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa).
  Proof.
    intros Xdrv.
    assert (HG : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d))
      by (apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact MokPrimSA.HR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun q d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ forall l, q = Some l -> (length l <= 256)%nat).
    { exact (KEEPSR_cstr_caps Xdrv (fun t => 0 <= t /\ t + 64 < 2 ^ 31) HG). }
    intros pc. destruct pc as [l|]; cbv beta iota;
      [| first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros d [[Hc _] _]; exact Hc].
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ (length l <= 256)%nat) (F2 := MokCapsSA.CAPS Xdrv).
    { intros d [Hd Hl]. split; [exact Hd| exact (Hl l eq_refl)]. }
    { intros d Hd. exact Hd. }
    apply MokGzLiftSA.k2_pure_r. intros Hl.
    
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros b.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros nx.
      apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d));
        [exact (keeps_extras _ HG _)|]. intros xs.
      first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d Hd. exact Hd. }
    intros [mode rw]. cbv beta iota.
    
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun r d' => exists kept, GzOpenRunNoWf.open_Ro [] r kept
              /\ (forall g, r = Some g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))
              /\ MokCapsSA.capsp Xdrv kept d' /\ 0 <= d_alloc_n d' /\ d_alloc_n d' + MokPrimSA.KGZ_TK < 2 ^ 31).
    { apply (MokGzLiftSA.KEEPSR_zliftS RESV). intros d0 a gh [Hc [Hh0 Hh1]] E ps Hlen.
      pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                    (GzOpenRunNoWf.gz_open_runL ZHooksD.G0 [] _ (-1) mode (path_ok35 l Hl)) eq_refl E) as Hrun.
      destruct (MokGzLiftSA.GZRUN_P REQOK HREQ Xdrv [] [] d0 _ GzOpenRunNoWf.GZOPEN_TICKS _ a gh Hc
                  ltac:(cbn [app length]; unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
                  ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
                  Hh0 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia) Hrun) as (_ & _ & HT & HK).
      destruct (HK ps Hlen) as [HR HC]. cbn [app] in HC.
      exists (GzRunS.gz_kept [] (rev (ZHooksS.gs_log gh))). split; [exact HR|]. split.
      - intros g Eg. subst a. destruct HR as [_ HS]. destruct (HS g eq_refl) as [Ek Hok].
        rewrite Ek in HC. pose proof (MokGzLiftSA.capsp_nodup _ _ _ HC) as ND. cbn [app] in ND.
        destruct (gzopen_opened ZHooksD.G0 _ mode _ g gh E) as (self & pblk & path' & gm & fd' & start & Eg').
        subst g. exact (gz_opened_OI self pblk path' gm fd' start ND Hok).
      - split; [exact HC|].
        change (d_alloc_n (MokPrimSA.zliftS_post d0 (rev (ZHooksS.gs_log gh)) ps gh)) with (ZHooksS.gs_tick gh).
        rewrite MokPrimSA.KGZ_TK_run. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
        unfold GzOpenRunNoWf.GZOPEN_TICKS in HT. lia. }
    intros r. cbv beta. apply MokGzLiftSA.KEEPS2_ex. intros kept.
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => (MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)
                      /\ (GzOpenRunNoWf.open_Ro [] r kept
                          /\ (forall g, r = Some g ->
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))))
      (F2 := MokCapsSA.CAPS Xdrv).
    { intros d (H1 & H2 & H3 & H4 & H5). split; [split; [exact H3| split; assumption]| split; assumption]. }
    { intros d Hd. exact Hd. }
    apply MokGzLiftSA.k2_pure_r. intros [HO HOI].
    assert (HG1 : MokPrimSA.vstable
                    (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)).
    { intros d d' (Hc & R0 & R1) Hv. destruct Hv as (Ha & Hl0 & Hb & Hh & Hn & Hp). split.
      - apply (MokCapsSA.CAPS_VM_ok Xdrv kept d d' Hc Hh Hb Ha Hl0); [rewrite Hn; apply Z.le_refl| exact Hp].
      - rewrite Hn. split; assumption. }
    
    apply (MokTickKitSA.KEEPS2_bind _
             (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_tget; exact HG1|]. intros t.
    apply (MokTickKitSA.KEEPS2_bind _
             (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact HG1|]. intros _.
    destruct r as [g|].
    - 
      destruct HO as [_ HS]. destruct (HS g eq_refl) as [Ek _]. cbn [app] in Ek.
      apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
        [| intros _; apply MokTickKitSA.KEEPS2_ret'; intros d Hd; exact Hd].
      eapply (MokGzLiftSA.KEEPS2_hput_lib RESV REQOK HREQ HAR); [reflexivity| | reflexivity| | exact (HOI g eq_refl)].
      + rewrite Ek. apply Permutation_refl.
      + cbv. discriminate.
    - 
      destruct HO as [HN _]. pose proof (HN eq_refl) as HP. apply Permutation_sym, Permutation_nil in HP. subst kept.
      apply MokTickKitSA.KEEPS2_ret'. intros d [Hc _]. exact Hc.
  Qed.

  Lemma gzarm_step_35 : ZSTEP 35%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open PStateA aptr
                                       (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma CAPS_SA_35 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 35%N d s).
  Proof. intros Xdrv d s HC H0 H1 _. rewrite gzarm_step_35. exact (caps35 Xdrv d s (conj HC (conj H0 H1))). Qed.

  Lemma tk35 : MokTickKitSA.TKP OKHn
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa)
      (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK).
  Proof.
    pose proof OKHd_vstable as HO.
    assert (HK : 0 <= MokPrimSA.KGZ_TK)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
    assert (HD : 0 <= GzOpenRunNoWf.GZOPEN_TICKS) by (unfold GzOpenRunNoWf.GZOPEN_TICKS; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    apply (TKP_bind_R _ (fun q d => OKHn d /\ forall l, q = Some l -> (length l <= 256)%nat) _ _ 0
             (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK) (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK));
      [exact KEEPSR_cstr_okh| exact TK_cstr| | lia| lia]. intros pc.
    destruct pc as [l|]; cbv beta iota;
      [| apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| lia]].
    eapply MokTickKitSA.TKP_mono with (Q := fun d => OKHn d /\ (length l <= 256)%nat)
                                      (n := GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK);
      [intros d [Hd Hl]; split; [exact Hd| exact (Hl l eq_refl)]| | lia].
    apply TKP_pure_r. intros Hl.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK)
             (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK)); [ | | | lia| lia].
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      repeat (first [apply (proj2 (MokTickKitSA.KEEPS_KEEPS2 _ _)); exact (keeps_extras _ HO _)| kh_step HO]). }
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      repeat (first [apply tk_extras| tk_step]). }
    intros [mode rw]. cbv beta iota.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ GzOpenRunNoWf.GZOPEN_TICKS MokPrimSA.KGZ_TK
             (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK));
      [ apply (MokGzLiftSA.KEEPS_zliftS_okh RESV)
      | apply (MokGzLiftSA.TK_zliftS_run RESV);
        exact (MokGzLiftSA.tickrun_of_runL_nowf _ _ _ _ _
                 (GzOpenRunNoWf.gz_open_runL ZHooksD.G0 [] _ (-1) mode (path_ok35 l Hl)))
      | | exact HK| lia]. intros r.
    
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 MokPrimSA.KGZ_TK MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.VMPt_tget; exact HO| apply MokTickKitSA.TK_tget| | exact HK| lia]. intros t.
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 MokPrimSA.KGZ_TK MokPrimSA.KGZ_TK);
      [apply MokTickKitSA.VMPt_note; exact HO| apply MokTickKitSA.TK_note| | exact HK| lia]. intros _.
    destruct r as [g|].
    - apply (MokTickKitSA.TKP_bind_r _ _ _ MokPrimSA.KGZ_TK 0 MokPrimSA.KGZ_TK);
        [apply MokTickKitSA.TK_hput| intros _; apply MokTickKitSA.TK_ret'| lia| lia].
    - apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| exact HK].
  Qed.

  Lemma TICK_SA_35 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 35%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 35%N (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_TK)).
    - rewrite gzarm_step_35. eapply MokTickKitSA.TKP_mono; [| exact tk35| lia]. intros d Hd. exact (proj1 Hd).
    - unfold GzOpenRunNoWf.GZOPEN_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
  Qed.

  Lemma kinc_small : forall j, (j <= 256)%nat -> MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + N.of_nat j)) = 0.
  Proof.
    intros j Hj. unfold MokLogicSA.kinc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokInvSA.kinc.
    do 257 (destruct j as [|j]; [vm_compute; reflexivity|]). lia.
  Qed.

  Lemma kinc_dup0 : forall (p : list Z), (length p <= 255)%nat ->
    MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + (lengthN p + 1))) = 0.
  Proof.
    intros p Hp. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.lengthN_length.
    replace (N.of_nat (length p) + 1)%N with (N.of_nat (S (length p))) by lia.
    apply kinc_small. lia.
  Qed.

  Lemma bounded_res_DB : forall L cap Xdrv kb c (F : DS -> Prop), MokPrimSA.vstable F ->
    dspecT (DBm Xdrv kb c F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L cap)
           (fun r d s mo RNG A k => DBm Xdrv kb c F d s mo RNG A k /\ (r <= cap)%N).
  Proof.
    intros L cap Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_u16; first [exact HF| gz_side]|]. intros x. cbv zeta.
    apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
    split; [exact HB| apply bounded_le].
  Qed.

  Lemma take_len_DB : forall L cap Xdrv kb c (F : DS -> Prop), MokPrimSA.vstable F ->
    dspecT (DBm Xdrv kb c F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) L cap)
           (fun r d s mo RNG A k => DBm Xdrv kb c F d s mo RNG A k /\ (length r <= N.to_nat cap)%nat).
  Proof.
    intros L cap Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    eapply MokLogicSA.dspecT_bind; [exact (bounded_res_DB L cap Xdrv kb c F HF)|]. intros want. cbv beta.
    apply MokPrimSA.dspecT_pure_r. intros Hw.
    apply MokPrimSA.dspecT_pure. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
    cbv beta zeta. cbn [fst snd].
    pose proof (take_w_bound (d_fe d - d_pc d) want cap Hw) as [W0 W1].
    split.
    - eapply MokPrimSA.DB_vm; [exact HF| exact HB|]. unfold MokPrimSA.vmeq. destruct d. cbn. repeat split; reflexivity.
    - eapply Nat.le_trans; [apply zslice_len; exact W0| exact W1].
  Qed.

  Lemma dup_DB0 : forall (p : list Z) Xdrv kb c d00, 0 <= c -> (length p <= 255)%nat ->
    dspecT (DBm Xdrv kb c (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz p 1)
           (fun q d s mo RNG A k => DBm Xdrv kb c (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d) d s mo RNG A k
                                    /\ forall l, q = Some l -> (length l <= 256)%nat).
  Proof.
    intros p Xdrv kb c d00 Hc Hp. pose proof (kinc_dup0 p Hp) as K0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
      split; [exact HB| intros l E; discriminate E]. }
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb c (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    - eapply MokLogicSA.dspecT_conseq.
      { eapply MokPrimSA.zalloc_DBa with (n := (lengthN p + 1)%N) (Xdrv := Xdrv) (kb := kb) (c := c)
          (F := fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d).
        all: first [ exact Hc
                   | (apply MokPrimSA.alaws_WTA; eapply MokPrimSA.flaws_alaws; exact (FL Xdrv))
                   | gz_side ]. }
      { intros d s mo RNG A k HB. rewrite K0, Z.add_0_r. exact HB. }
      { intros x d s mo RNG A k H0. exact H0. }
    - intros ok. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
      split; [exact HB|]. intros l E. destruct ok; cbv beta iota in E; [| discriminate E].
      injection E as <-. rewrite length_app, length_map. change (length p + 1 <= 256)%nat. lia.
  Qed.

  Lemma cstr_DB0 : forall Xdrv kb c d00, 0 <= c ->
    dspecT (DBm Xdrv kb c (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=ZT) (H:=ZOBJ) (amallocD RESV) Lz 255)
           (fun q d s mo RNG A k => DBm Xdrv kb c (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d) d s mo RNG A k
                                    /\ forall l, q = Some l -> (length l <= 256)%nat).
  Proof.
    intros Xdrv kb c d00 Hc.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    eapply MokLogicSA.dspecT_bind; [exact (take_len_DB Lz 255 Xdrv kb c _ Hv0)|]. intros p. cbv beta.
    apply MokPrimSA.dspecT_pure_r. intros Hp. change (N.to_nat 255) with 255%nat in Hp.
    exact (dup_DB0 p Xdrv kb c d00 Hc Hp).
  Qed.

  Definition acct35_frame (Xdrv : list (aptr * Z)) (d00 : DS) (r : option GzStateS.gzst) (d : DS) : Prop :=
    (forall g, r = Some g -> MokCapsSA.capsp Xdrv (GzStateS.gz_blks g) d
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g))
    /\ MokPrimSA.WTA GzOpenRunNoWf.GZOPEN_TICKS d00 d.

  Lemma acct35_frame_vm : forall Xdrv d00 r, MokPrimSA.vstable (acct35_frame Xdrv d00 r).
  Proof.
    intros Xdrv d00 r d d' [HF Hw] Hv. split; [| exact (MokPrimSA.WTA_vm _ _ _ _ Hw Hv)].
    intros g Eg. destruct (HF g Eg) as [Hc Ho]. split; [| exact Ho].
    destruct Hv as (Ha & Hl & Hb & Hh & Hn & Hp).
    apply (MokCapsSA.CAPS_VM_ok Xdrv (GzStateS.gz_blks g) d d' Hc Hh Hb Ha Hl); [rewrite Hn; apply Z.le_refl| exact Hp].
  Qed.

  Lemma acct35_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_KS) (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open PStateA aptr (amallocD RESV) afreeD
              psa_so set_so_psa)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    assert (HK : 0 <= MokPrimSA.KGZ_KS) by gz_kz.
    assert (HD : 0 <= GzOpenRunNoWf.GZOPEN_TICKS) by (unfold GzOpenRunNoWf.GZOPEN_TICKS; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzOpenArmS.op_gz_open.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokLogicSA.dspecT_bind; [exact (cstr_DB0 Xdrv kb (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_KS) d00 ltac:(lia))|].
    intros pc. destruct pc as [l|]; cbv beta iota.
    2: { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _]. split; [eapply MokPrimSA.DB_acct; exact HB|].
         destruct HB as (HDi & _ & Hk & Hkb). split; [exact HDi| split; [exact I| split; [lia| exact Hkb]]]. }
    apply MokPrimSA.dspecT_pure_r. intros Hl. specialize (Hl l eq_refl).
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb (GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_KS)
                                                         (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD. cbv zeta.
      eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros b.
      eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv0| gz_side]|]. intros nx.
      eapply MokLogicSA.dspecT_bind; [eapply vmp_extras; first [exact Hv0| gz_side]|]. intros xs.
      eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd]. }
    intros [mode rw]. cbv beta iota.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r => DBm Xdrv kb MokPrimSA.KGZ_KS (acct35_frame Xdrv d00 r)).
    { apply MokPrimSA.dspecT_pt. intros d0.
      eapply MokLogicSA.dspecT_conseq.
      { eapply MokPrimSA.zliftS_DBR with
          (LOGOK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
          (Xdrv := Xdrv) (kb := kb) (c := MokPrimSA.KGZ_KS) (n := GzOpenRunNoWf.GZOPEN_TICKS) (d0 := d0)
          (Pd := CAPS Xdrv d0 /\ MokPrimSA.WTA 0 d00 d0) (F' := acct35_frame Xdrv d00).
        all: try gz_side.
        all: try gz_kz.
        intros [Hc Hw] a gh E.
        assert (Hr0 : 0 <= d_alloc_n d0 /\ d_alloc_n d0 + 64 < 2 ^ 31)
          by (unfold MokPrimSA.WTA, MokPrimSA.HR in Hw; destruct Hw as (Ha & (Hr0 & Hr1) & _); split; lia).
        destruct Hr0 as [Hh0 Hh1].
        pose proof (MokGzLiftSA.runat_of_runL_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _
                      (GzOpenRunNoWf.gz_open_runL ZHooksD.G0 [] _ (-1) mode (path_ok35 l Hl)) eq_refl E) as Hrun.
        destruct (MokGzLiftSA.GZRUN_P REQOK HREQ Xdrv [] [] d0 _ GzOpenRunNoWf.GZOPEN_TICKS _ a gh Hc
                    ltac:(cbn [app length]; unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
                    ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia)
                    Hh0 ltac:(unfold GzOpenRunNoWf.GZOPEN_TICKS; lia) Hrun) as (HLo & HLn & HT & HK0).
        split; [exact HLo|]. split; [exact HLn|]. intros ps Hlen.
        destruct (HK0 ps Hlen) as [HR HC]. cbn [app] in HC.
        split.
        - intros g Eg. subst a. destruct HR as [_ HS]. destruct (HS g eq_refl) as [Ek Hok].
          rewrite Ek in HC. cbn [app] in HC. split; [exact HC|].
          pose proof (MokGzLiftSA.capsp_nodup _ _ _ HC) as ND.
          destruct (gzopen_opened ZHooksD.G0 _ mode _ g gh E) as (self & pblk & path' & gm & fd' & start & Eg').
          subst g. exact (gz_opened_OI self pblk path' gm fd' start ND Hok).
        - unfold MokPrimSA.WTA in *.
          change (d_alloc_n (MokPrimSA.zliftS_post d0 (rev (ZHooksS.gs_log gh)) ps gh)) with (ZHooksS.gs_tick gh).
          destruct Hw as (Ha & Hr & _).
          split; [unfold GzOpenRunNoWf.GZOPEN_TICKS in *; lia| split; [exact Hr| unfold GzOpenRunNoWf.GZOPEN_TICKS; lia]]. }
      { intros d s mo RNG A k (-> & HDi & [Hc Hw] & Hk & Hkb).
        split; [reflexivity|]. split; [split; [exact Hc| exact Hw]|]. split; [exact HDi|]. split; [lia| exact Hkb]. }
      { intros x d s mo RNG A k H0. exact H0. } }
    intros r.
    
    eapply MokLogicSA.dspecT_bind;
      [eapply MokPrimSA.VMP_tget; first [exact (acct35_frame_vm Xdrv d00 r)| gz_side]|]. intros t.
    eapply MokLogicSA.dspecT_bind;
      [eapply MokPrimSA.VMP_note; first [exact (acct35_frame_vm Xdrv d00 r)| gz_side]|]. intros ?. cbv beta.
    destruct r as [g|].
    - 
      assert (HFg : flaws Xdrv (MokCapsSA.capsp Xdrv (GzStateS.gz_blks g))).
      { eapply MokGzLiftSA.flaws_kept with (o := DslZlibS.ZO_gz g); first [exact HAR| exact HREQ| apply Permutation_refl]. }
      eapply MokLogicSA.dspecT_bind.
      { eapply MokLogicSA.dspecT_conseq.
        { eapply MokPrimSA.hput_lib_DB with
            (Xdrv := Xdrv) (kb := kb) (c := 0) (F := MokCapsSA.capsp Xdrv (GzStateS.gz_blks g)) (G := fun _ _ => True)
            (k := GzOpenRunNoWf.GZOPEN_TICKS) (d00 := d00).
          all: try exact HFg.
          all: try (intros; exact I).
          all: try lia.
          all: try (unfold GzOpenRunNoWf.GZOPEN_TICKS; gz_kz).
          all: try gz_side. }
        { intros d s mo RNG A k (HDi & [HF Hw] & Hk & Hkb). destruct (HF g eq_refl) as [Hc _].
          split; [exact HDi|]. split; [split; [exact Hc| exact Hw]|]. split; [lia| exact Hkb]. }
        { intros x d s mo RNG A k H0. exact H0. } }
      intros ?. eapply MokPrimSA.ret_frame; [lia| intros d _; exact I].
    - eapply MokPrimSA.ret_frame; [gz_kz| intros d _; exact I].
  Qed.

  Lemma ACCT_SA_35 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 35%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 35%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 35%N = GzOpenRunNoWf.GZOPEN_TICKS + MokPrimSA.KGZ_KS) by reflexivity.
    rewrite gzarm_step_35.
    eapply MokLogicSA.dspecT_conseq; [exact (acct35_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1 & _).
      split; [exact HD|].
      split; [split; [exact HC| apply MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

  Lemma gzclose_m_r : forall {G} (hk : ZHooksS.gzhooks G) g, GzStateS.gz_mode g = GzStateS.GZ_READ ->
    GzCloseM.gzclose_m hk g = GzCloseM.gzclose_r_m hk g.
  Proof. intros G hk g Hm. unfold GzCloseM.gzclose_m. rewrite Hm. reflexivity. Qed.

  Lemma gzclose_m_w : forall {G} (hk : ZHooksS.gzhooks G) g, GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
    GzCloseM.gzclose_m hk g = GzCloseM.gzclose_w_m hk g.
  Proof. intros G hk g Hm. unfold GzCloseM.gzclose_m. rewrite Hm. reflexivity. Qed.

  Lemma run58_m : forall g, GzCloseRunS.gzclose_ok g ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g)
      (GzStateS.gz_blks g) (fun _ kept => kept = []).
  Proof. intros g OK. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK). Qed.

  Lemma run58_r : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_READ ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_r_m hk g)
      (GzStateS.gz_blks g) (fun _ kept => kept = []).
  Proof.
    intros g OK Hm gh L0. destruct (run58_m g OK gh L0) as (a & gh' & E & R).
    exists a, gh'. split; [| exact R]. cbv beta in E |- *. rewrite <- (gzclose_m_r _ g Hm). exact E.
  Qed.

  Lemma run58_w : forall g, GzCloseRunS.gzclose_ok g -> GzStateS.gz_mode g = GzStateS.GZ_WRITE ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g)
      (GzStateS.gz_blks g) (fun _ kept => kept = []).
  Proof.
    intros g OK Hm gh L0. destruct (run58_m g OK gh L0) as (a & gh' & E & R).
    exists a, gh'. split; [| exact R]. cbv beta in E |- *. rewrite <- (gzclose_m_w _ g Hm). exact E.
  Qed.

  Lemma slot_in_h : forall (hs : list (handle ZOBJ)) slot g, h_p (nthN slot hs h_empty) = Some (DslZlibS.ZO_gz g) ->
    In (nthN slot hs h_empty) hs.
  Proof.
    intros hs slot g E. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in *.
    destruct (Nat.lt_ge_cases (N.to_nat slot) (length hs)) as [Hi|Hi]; [apply nth_In; exact Hi|].
    rewrite nth_overflow in E by exact Hi. discriminate E.
  Qed.

  Lemma KEEPSR_choice3 : forall (F : DS -> Prop), MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun v d => F d /\ (v < 3)%N)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) 3).
  Proof.
    intros F HF. eapply MokTickKitSA.KEEPSR_conseq; [intros d Hd; exact Hd| | exact (MokGzLiftSA.KEEPSR_choice F 3 HF)].
    intros v d [Hd Hv]. split; [exact Hd| apply Hv; discriminate].
  Qed.

  Lemma lift58_caps : forall Xdrv slot g (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Z),
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 m (GzStateS.gz_blks g) (fun _ kept => kept = []) ->
    MokTickKitSA.KEEPSR
      (fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g))
      (fun _ d' => MokCapsSA.CAPS Xdrv (MokPrimSA.hclr slot d'))
      (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 m).
  Proof.
    intros Xdrv slot g m Hrun0. apply (MokGzLiftSA.KEEPSR_zliftS RESV). intros d0 a gh [[Hc [Hh0 Hh1]] Hs] E ps Hlen.
    pose proof (MokGzLiftSA.runat_of_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _ Hrun0 eq_refl E) as Hrun.
    destruct (MokGzLiftSA.GZRUN_SLOT REQOK HREQ Xdrv d0 slot g _ GzCloseM.GZCLOSE_TICKS_S _ a gh Hc Hs
                ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) Hh0 ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) Hrun)
      as (_ & _ & _ & HK).
    destruct (HK ps Hlen) as [HR HC]. rewrite HR in HC. exact HC.
  Qed.

  Local Ltac tail58_caps Xdrv :=
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_tget; exact (MokTickKitSA.CAPS_vstable Xdrv)|];
    intros ?;
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact (MokTickKitSA.CAPS_vstable Xdrv)|];
    intros ?;
    first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros ? Hd; exact Hd.

  Local Ltac closed58_caps Xdrv slot g RUN :=
    eapply MokTickKitSA.KEEPSR_bind with (Q := fun _ d' => MokCapsSA.CAPS Xdrv (MokPrimSA.hclr slot d'));
      [exact (lift58_caps Xdrv slot g _ RUN)|];
    intros ?;
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv)); [apply MokTickKitSA.KEEPS2_modify'; intros ? Hd; exact Hd|];
    intros ?; tail58_caps Xdrv.

  Local Ltac open58_caps Xdrv :=
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros ? [[Hc _] _]; exact Hc|];
    intros ?;
    apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros ? Hd; exact Hd|];
    intros ?; tail58_caps Xdrv.

  Local Ltac const58 :=
    cbv beta iota delta [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_call
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_closes
                         N.eqb Pos.eqb Z.eqb orb andb GzStateS.GZ_READ GzStateS.GZ_WRITE DslZlibS.GZ_R DslZlibS.GZ_W].

  Lemma caps58 : forall Xdrv,
    MokTickKitSA.KEEPS2
      (fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE d)
      (MokCapsSA.CAPS Xdrv)
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa).
  Proof.
    intros Xdrv.
    assert (HG : MokPrimSA.vstable
                   (fun d => (MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d)
                             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE d)).
    { apply MokPrimSA.vstable_and; [apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| exact MokPrimSA.HR_vm]|].
      intros d d' Hd (_ & _ & _ & Hh & _ & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE in *.
      rewrite Hh. exact Hd. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokTickKitSA.KEEPSR_bind; [exact (MokGzLiftSA.KEEPSR_hget _ _ _ HG)|]. intros w. cbv beta.
    eapply MokTickKitSA.KEEPSR_bind; [apply KEEPSR_choice3|].
    { apply MokPrimSA.vstable_and; [exact HG|].
      intros d d' Hd (_ & _ & _ & Hh & _ & _) slot0 e0 E0. rewrite Hh. exact (Hd slot0 e0 E0). }
    intros v. cbv beta.
    destruct w as [[slot e]|]; cbv beta iota.
    2: { first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]. intros d [[[[Hc _] _] _] _]. exact Hc. }
    destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|]; cbv beta iota;
      try (first [apply MokTickKitSA.KEEPS2_ret' | apply MokTickKitSA.KEEPS2_ret]; intros d [[[[Hc _] _] _] _]; exact Hc).
    
    eapply MokTickKitSA.KEEPS2_conseq with
      (F1 := fun d => ((MokCapsSA.CAPS Xdrv d /\ MokPrimSA.HR d) /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g))
                      /\ ((v < 3)%N /\ GzCloseRunS.gzclose_ok g
                          /\ ((GzStateS.gz_mode g = GzStateS.GZ_READ /\ h_n e = DslZlibS.GZ_R)
                              \/ (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ h_n e = DslZlibS.GZ_W))))
      (F2 := MokCapsSA.CAPS Xdrv).
    { intros d [[[[Hc Hr] HM] Hs] Hv]. pose proof (Hs slot e eq_refl) as He.
      assert (Hsl : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite He; exact Ep).
      split; [split; [split; assumption| exact Hsl]|].
      split; [exact Hv|]. split; [exact (MokPrimSA.okh_gzclose_ok _ slot g (MokCapsSA.cp_okh _ _ _ Hc) Hsl)|].
      rewrite <- He. exact (HM _ g (slot_in_h _ slot g Hsl) Hsl). }
    { intros d Hd. exact Hd. }
    apply MokGzLiftSA.k2_pure_r. intros (Hv & OK & HSM).
    assert (Ev : v = 0%N \/ v = 1%N \/ v = 2%N) by lia.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_call,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_closes.
    destruct HSM as [[Hm Hn] | [Hm Hn]]; rewrite Hn; rewrite Hm;
      destruct Ev as [-> | [-> | ->]]; const58.
    - closed58_caps Xdrv slot g (run58_m g OK).
    - closed58_caps Xdrv slot g (run58_r g OK Hm).
    - open58_caps Xdrv.
    - closed58_caps Xdrv slot g (run58_m g OK).
    - open58_caps Xdrv.
    - closed58_caps Xdrv slot g (run58_w g OK Hm).
  Qed.

  Lemma gzarm_step_58 : ZSTEP 58%N = @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close PStateA aptr
                                       (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. reflexivity. Qed.

  Lemma CAPS_SA_58 : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 -> FSZ d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE d ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (ZSTEP 58%N d s).
  Proof.
    intros Xdrv d s HC H0 H1 _ HM. rewrite gzarm_step_58. exact (caps58 Xdrv d s (conj (conj HC (conj H0 H1)) HM)).
  Qed.

  Lemma tk58 : MokTickKitSA.TKP OKHn
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close PStateA aptr (amallocD RESV) afreeD
         psa_so set_so_psa) MokPrimSA.KGZ_TK.
  Proof.
    pose proof OKHd_vstable as HO.
    assert (HK : 0 <= MokPrimSA.KGZ_TK)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    apply (TKP_bind_R _ (fun w d => OKHn d /\ forall slot e, w = Some (slot, e) -> nthN slot (d_h d) h_empty = e) _ _
             0 MokPrimSA.KGZ_TK MokPrimSA.KGZ_TK);
      [exact (MokGzLiftSA.KEEPSR_hget _ _ _ HO)| apply MokTickKitSA.TK_hget| | exact HK| lia]. intros w. cbv beta.
    apply (MokTickKitSA.TKP_bind_l _ _ _ 0 MokPrimSA.KGZ_TK MokPrimSA.KGZ_TK); [ | apply MokTickKitSA.TK_choice| | exact HK| lia].
    { apply MokTickKitSA.VMPt_choice. apply MokPrimSA.vstable_and; [exact HO|].
      intros d d' Hd (_ & _ & _ & Hh & _ & _) slot0 e0 E0. rewrite Hh. exact (Hd slot0 e0 E0). }
    intros v.
    destruct w as [[slot e]|]; cbv beta iota;
      [| apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| exact HK]].
    destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|]; cbv beta iota;
      try (apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0); [apply MokTickKitSA.TK_ret'| exact HK]).
    apply (MokTickKitSA.TKP_bind_r _ _ _ MokPrimSA.KGZ_TK 0 MokPrimSA.KGZ_TK); [| intros r| lia| lia].
    - intros d s H0 H1 [HOd Hs].
      assert (Hsl : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite (Hs slot e eq_refl); exact Ep).
      pose proof (MokPrimSA.okh_gzclose_ok _ slot g HOd Hsl) as OK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_call.
      destruct (v =? 0)%N; [| destruct (v =? 1)%N].
      + exact (MokGzLiftSA.TK_zliftS_run RESV _ _ (MokGzLiftSA.tickrun_of_nowf _ _ _ _ _ (run58_m g OK)) d s H0 H1).
      + destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:Em.
        * apply Z.eqb_eq in Em.
          exact (MokGzLiftSA.TK_zliftS_run RESV _ _ (MokGzLiftSA.tickrun_of_nowf _ _ _ _ _ (run58_r g OK Em)) d s H0 H1).
        * exact ((MokTickKitSA.TK_mono _ 0 _ (MokTickKitSA.TK_ret' _) HK) d s H0 H1).
      + destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) eqn:Em.
        * apply Z.eqb_eq in Em.
          exact (MokGzLiftSA.TK_zliftS_run RESV _ _ (MokGzLiftSA.tickrun_of_nowf _ _ _ _ _ (run58_w g OK Em)) d s H0 H1).
        * exact ((MokTickKitSA.TK_mono _ 0 _ (MokTickKitSA.TK_ret' _) HK) d s H0 H1).
    - apply MokTickKitSA.TK_bind0;
        [destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_closes v (h_n e));
           [apply MokTickKitSA.TK_modify'; intros d; reflexivity| apply MokTickKitSA.TK_ret']| intros _].
      apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_tget| intros t].
      apply MokTickKitSA.TK_bind0; [apply MokTickKitSA.TK_note| intros _; apply MokTickKitSA.TK_ret'].
  Qed.

  Lemma TICK_SA_58 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ FSZ d) ZSTEP 58%N.
  Proof.
    apply (MokTickKitSA.TICK_T_of_TK _ ZSTEP 58%N MokPrimSA.KGZ_TK).
    - rewrite gzarm_step_58. eapply MokTickKitSA.TKP_mono; [| exact tk58| lia]. intros d Hd. exact (proj1 Hd).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S. lia.
  Qed.

  Lemma dspecT_from_pre : forall {X} (P : DS -> MokLogicSA.tassn) (Pp : Prop) (m : DslMonad.MD PStateA aptr ZT ZOBJ X) Q,
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros X P Pp m Q HP Hm d s mo RNG A k Hd. exact (Hm (HP d s mo RNG A k Hd) d s mo RNG A k Hd). Qed.

  Lemma lift58_DB : forall Xdrv kb slot g d00 (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Z),
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 m (GzStateS.gz_blks g) (fun _ kept => kept = []) ->
    dspecT (DBm Xdrv kb MokPrimSA.KGZ_KS (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                                                   /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)))
           (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 m)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb slot g d00 m Hrun0. apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq.
    { eapply MokPrimSA.zliftS_DBR with
        (LOGOK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK)
        (Xdrv := Xdrv) (kb := kb) (c := 0) (n := GzCloseM.GZCLOSE_TICKS_S) (d0 := d0)
        (Pd := (CAPS Xdrv d0 /\ MokPrimSA.WTA 0 d00 d0) /\ h_p (nthN slot (d_h d0) h_empty) = Some (DslZlibS.ZO_gz g))
        (F' := fun _ _ => True).
      all: try gz_side.
      all: try lia.
      intros [[Hc Hw] Hs] a gh E.
      assert (Hr0 : 0 <= d_alloc_n d0 /\ d_alloc_n d0 + 64 < 2 ^ 31)
        by (unfold MokPrimSA.WTA, MokPrimSA.HR in Hw; destruct Hw as (Ha & (Hr0 & Hr1) & _); split; lia).
      destruct Hr0 as [Hh0 Hh1].
      pose proof (MokGzLiftSA.runat_of_nowf _ _ _ _ _ (ZHooksS.gs0 d0) _ _ Hrun0 eq_refl E) as Hrun.
      destruct (MokGzLiftSA.GZRUN_SLOT REQOK HREQ Xdrv d0 slot g _ GzCloseM.GZCLOSE_TICKS_S _ a gh Hc Hs
                  ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) Hh0 ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) Hrun)
        as (HLo & HLn & _ & _).
      split; [exact HLo|]. split; [exact HLn|]. intros ps _. exact I. }
    { intros d s mo RNG A k (-> & HDi & HF & Hk & Hkb).
      split; [reflexivity|]. split; [exact HF|]. split; [exact HDi|]. split; [| exact Hkb].
      rewrite MokPrimSA.KGZ_TK_run in Hk. lia. }
    { intros x d s mo RNG A k H0. exact H0. }
  Qed.

  Lemma acct58_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb MokPrimSA.KGZ_KS (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d))
           (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close PStateA aptr (amallocD RESV) afreeD
              psa_so set_so_psa)
           (fun _ => DBm Xdrv kb 0 (fun _ => True)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : MokPrimSA.vstable (fun d => CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)).
    { apply MokPrimSA.vstable_and; [exact (MokTickKitSA.CAPS_vstable Xdrv)| apply MokPrimSA.WTA_vm]. }
    assert (HK : 0 <= MokPrimSA.KGZ_KS) by gz_kz.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.op_gz_close.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
    cbv zeta.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun w => DBm Xdrv kb MokPrimSA.KGZ_KS
      (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                /\ forall slot e, w = Some (slot, e) -> nthN slot (d_h d) h_empty = e)).
    { eapply MokLogicSA.dspecT_conseq;
        [apply (hget_slot_DB _ _ Xdrv kb MokPrimSA.KGZ_KS _ Hv0)| intros d s mo RNG A k HB; exact HB|].
      intros w d s mo RNG A k [(HDi & HF & Hk & Hkb) Hs].
      split; [exact HDi|]. split; [split; [exact HF| exact Hs]| split; assumption]. }
    intros w.
    assert (Hv1 : MokPrimSA.vstable (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                                              /\ forall slot e, w = Some (slot, e) -> nthN slot (d_h d) h_empty = e)).
    { apply MokPrimSA.vstable_and; [exact Hv0|].
      intros d d' Hd (_ & _ & _ & Hh & _ & _) slot0 e0 E0. rewrite Hh. exact (Hd slot0 e0 E0). }
    
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; first [exact Hv1| gz_side]|]. intros v.
    destruct w as [[slot e]|]; cbv beta iota.
    2: { eapply MokPrimSA.ret_frame; [lia| intros d _; exact I]. }
    destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|]; cbv beta iota;
      try (eapply MokPrimSA.ret_frame; [lia| intros d _; exact I]).
    
    eapply MokLogicSA.dspecT_conseq with
      (P := DBm Xdrv kb MokPrimSA.KGZ_KS (fun d => (CAPS Xdrv d /\ MokPrimSA.WTA 0 d00 d)
                                                   /\ h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)));
      [| intros d s mo RNG A k (HDi & [HF Hs] & Hk & Hkb);
         split; [exact HDi| split; [split; [exact HF| rewrite (Hs slot e eq_refl); exact Ep]| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply (dspecT_from_pre _ (GzCloseRunS.gzclose_ok g)).
    { intros d s mo RNG A k (HDi & [[Hc _] Hsl] & _).
      exact (MokPrimSA.okh_gzclose_ok _ slot g (MokCapsSA.cp_okh _ _ _ Hc) Hsl). }
    intros OK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_call.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb 0 (fun _ => True)).
    { destruct (v =? 0)%N; [| destruct (v =? 1)%N].
      - exact (lift58_DB Xdrv kb slot g d00 _ (run58_m g OK)).
      - destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:Em.
        + apply Z.eqb_eq in Em. exact (lift58_DB Xdrv kb slot g d00 _ (run58_r g OK Em)).
        + eapply MokPrimSA.ret_frame; [lia| intros d _; exact I].
      - destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) eqn:Em.
        + apply Z.eqb_eq in Em. exact (lift58_DB Xdrv kb slot g d00 _ (run58_w g OK Em)).
        + eapply MokPrimSA.ret_frame; [lia| intros d _; exact I]. }
    intros r.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DBm Xdrv kb 0 (fun _ => True)).
    { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCloseArmS.gzc_closes v (h_n e));
        [eapply gzarm_PT_modify_h; intros ?; reflexivity| eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd]]. }
    intros ?. cbv beta.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_tget; first [intros ? ? _ _; exact I| gz_side]|]. intros t.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_note; first [intros ? ? _ _; exact I| gz_side]|]. intros ?. cbv beta.
    eapply MokPrimSA.ret_frame; [lia| intros d Hd; exact Hd].
  Qed.

  Lemma ACCT_SA_58 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 58%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31 /\ FSZ d)
           (ZSTEP 58%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 58%N = MokPrimSA.KGZ_KS) by reflexivity.
    rewrite gzarm_step_58.
    eapply MokLogicSA.dspecT_conseq; [exact (acct58_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1 & _).
      split; [exact HD|].
      split; [split; [exact HC| apply MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

End ArmsAllSA.

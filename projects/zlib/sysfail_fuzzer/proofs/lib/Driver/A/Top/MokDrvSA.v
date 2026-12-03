(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState DslZlibDS DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokRunSA MokRunBSA MokReadAllSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicFdsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Section DrvA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables sc stage : Z.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Abbreviation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Abbreviation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> dstate aptr ZT ZOBJ -> list ZHooksD.zev -> Prop.
  #[local] Abbreviation mspecT := (MokLogicSA.mspecT NMAX).
  #[local] Abbreviation dspecT := (MokLogicSA.dspecT NMAX).
  #[local] Abbreviation INV := (MokLogicSA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation DINV := (MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Abbreviation IKP := (MokPrimSA.IKP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation CAPS := MokCapsSA.CAPS.
  #[local] Abbreviation loop_caps X d := (CAPS X d /\ ZtInvU.GZ_SLOT_MODE d).
  #[local] Abbreviation system_ok d := (SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))).
  #[local] Abbreviation frame_caps X d := (loop_caps X d /\ system_ok d).
  #[local] Abbreviation flaws := (MokPrimSA.flaws REQOK LOGOK).
  #[local] Abbreviation DMAL := (amallocD RESV).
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
  #[local] Abbreviation KS_SA := MokRunSA.KS_SA.
  #[local] Abbreviation KSMAX_SA := MokRunSA.KSMAX_SA.
  #[local] Abbreviation TEAR_KS := MokRunBSA.TEAR_KS.
  #[local] Abbreviation IOS := (Driver.io_S psa_so set_so_psa).
  Definition run := DslZlibDSA.runD_zlibSA RESV ZSTEP (ZArmsModelSA.ZKDA RESV) (ZArmsModelSA.ZKIA RESV) (ZArmsModelSA.ZKGA RESV)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS.
  Definition main argv := DriverD.main_modelD IOS DMAL afreeD stage run argv.
  Definition program argv : Monad.M PStateA Empty_set := Monad.mbind (main argv) (fun c => Driver.exit_model IOS c).
  Hypothesis IOR : MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : MokLogicFdsSA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Lemma AMR : MokLogicSA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof. exact (MokLogicFdsSA.amalloc_rule_of_fds NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF). Qed.
  Hypothesis RPR : MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : MokLogicFdsSA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Lemma HFR : MokLogicSA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof. exact (MokLogicFdsSA.afree_rule_of_fds NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA HFRF). Qed.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  
  Variable rank : Z -> list (handle ZOBJ) -> Prop.
  Hypothesis rank_mono : forall t u h, t <= u -> rank t h -> rank u h.
  Hypothesis rank_empty : forall t, rank t (repeatN (DSL_HANDLES DslZlib.Lz) h_empty).
  #[local] Abbreviation graded := (MokRunSA.indexed NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (fun X d => frame_caps X d) rank).
  Hypothesis library_step : forall k, (k < 59)%N -> k <> 27%N ->
    graded (ZSTEP k) (KS_SA k) (fun d => (28 <= k)%N -> FSZ d).
  Hypothesis mutate_step : graded (dtD_step TGT 27%N) (KS_SA 27%N) (fun _ => True).

  
  Hypothesis CAPS_OKH : forall Xdrv d, CAPS Xdrv d -> RSimD.OKH (d_h d).
  Definition rd_post (kb : Z) : @Driver.rd_result aptr -> MokLogicSA.tassn := fun r s mo RNG A k =>
    k <= kb /\ kb <= K_SEC /\
    match r with
    | Driver.RdExit => exists X, INV X s mo RNG A k
    | Driver.RdDone buf content => exists j, (j <= 10)%nat /\ INV [(buf, 65536 * 2 ^ Z.of_nat j)] s mo RNG A k
                                   /\ Forall (fun b => 0 <= b < 256) content
    end.
  Hypothesis REQ_DRV : REQOK [] 65536 /\ forall b j, (j < 10)%nat ->
    REQOK [(b, 65536 * 2 ^ Z.of_nat j)] (65536 * 2 ^ Z.of_nat (S j)).
  Lemma RA_T : forall path kb,
    mspecT (fun s mo RNG A k => (INV [] s mo RNG A k /\ k + 11 <= kb /\ kb <= K_SEC) /\ MokLogicFdsSA.OPENG path mo)
           (Driver.read_all IOS DMAL afreeD stage path) (rd_post kb).
  Proof.
    intros path kb.
    exact (MokReadAllSA.read_all_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMRF HFRF OWNA_perm REQ_DRV
             stage path kb).
  Qed.
  
  Definition COSTM : Z := 11 + 4 * (KSMAX_SA * 65536 + TEAR_KS).
  Hypothesis HK : COSTM <= K_SEC.
  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k HI. eapply MokLogicSA.INV_acct. exact HI. Qed.
  Lemma mspecT_ex {X J} (P : J -> MokLogicSA.tassn) (m : Monad.M PStateA X) Q :
    (forall j, mspecT (P j) m Q) -> mspecT (fun s mo RNG A k => exists j, P j s mo RNG A k) m Q.
  Proof. intros Hm s mo RNG A k (j & Hj). exact (Hm j s mo RNG A k Hj). Qed.
  Lemma mspecT_pure {X} (Pp : Prop) (P : MokLogicSA.tassn) (m : Monad.M PStateA X) Q :
    (Pp -> mspecT P m Q) -> mspecT (fun s mo RNG A k => Pp /\ P s mo RNG A k) m Q.
  Proof. intros Hm s mo RNG A k [Hp HP]. exact (Hm Hp s mo RNG A k HP). Qed.
  Lemma IKP_T {Y} (m : Monad.M PStateA Y) X (G : Z -> Prop) : IKP m ->
    mspecT (fun s mo RNG A k => INV X s mo RNG A k /\ G k) m (fun _ s mo RNG A k => INV X s mo RNG A k /\ G k).
  Proof. intros Hm. exact (Hm X G). Qed.
  Lemma afree_T : forall Y p n (R : Z -> Prop),
    mspecT (fun s mo RNG A k => INV ((p, n) :: Y) s mo RNG A k /\ R k) (afreeD p)
           (fun _ s mo RNG A k => INV Y s mo RNG A k /\ R k).
  Proof.
    intros Y p n R s mo RNG A k [HI HR].
    pose proof (HFR Y p n (psa_so s) k s mo RNG A k (conj HI (conj eq_refl eq_refl))) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros q RNG' A' mo' _ (k' & Hk & HI' & _ & Hk0). exists k'. split; [exact Hk|]. split; [exact HI'| subst k'; exact HR].
  Qed.
  Lemma IKP_pieces : forall ps buf, IKP (stderr_pieces (St:=PStateA) buf ps).
  Proof.
    induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply MokPrimSA.IKP_ret|].
    lazymatch goal with |- context [if ?b then _ else _] => destruct b end; [| apply IH].
    apply MokPrimSA.IKP_bind; [eapply MokPrimSA.IKP_stdio_write; eassumption| intros u; apply IH].
  Qed.
  Lemma IKP_diag : forall d, IKP (Driver.io_diag IOS d).
  Proof.
    intros d. cbn [Driver.io_diag Driver.io_S]. unfold Driver.s_diag.
    destruct d;
      first [ unfold stderr_fprintf; apply MokPrimSA.IKP_bind; [apply IKP_pieces| intros buf; eapply MokPrimSA.IKP_stdio_write; eassumption]
            | unfold stderr_fwrite; lazymatch goal with |- context [if ?b then _ else _] => destruct b end;
              [eapply MokPrimSA.IKP_stdio_write; eassumption| apply MokPrimSA.IKP_ret] ].
  Qed.
  Lemma diag_free_T : forall dm buf cap (G : Z -> Prop) (r : Z),
    mspecT (fun s mo RNG A k => INV [(buf, cap)] s mo RNG A k /\ G k)
           (mbind (Driver.io_diag IOS dm) (fun _ => mbind (afreeD buf) (fun _ => mret r)))
           (fun _ s mo RNG A k => INV [] s mo RNG A k /\ G k).
  Proof.
    intros dm buf cap G r. eapply MokLogicSA.mspecT_bind; [apply IKP_T, IKP_diag| intros u].
    eapply MokLogicSA.mspecT_bind; [apply (afree_T [] buf cap G)| intros u'].
    apply MokLogicSA.mspecT_ret. intros s mo RNG A k [HI HG]. split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.
  Lemma Forall_skipn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
  Proof. intros A P n l HF. revert n. induction HF as [|x l Hx Hl IH]; intros [|n]; cbn; try constructor; auto. Qed.
  Theorem main_T : forall argv kb,
    mspecT (fun s mo RNG A k => (INV [] s mo RNG A k /\ k + COSTM <= kb /\ kb <= K_SEC) /\ MokLogicFdsSA.OPENG (nth 1 argv []) mo)
           (main argv)
           (fun _ s mo RNG A k => (exists X, INV X s mo RNG A k) /\ k <= kb /\ kb <= K_SEC).
  Proof.
    intros argv kb. unfold main, DriverD.main_modelD, COSTM.
    assert (KS38 : KSMAX_SA = 38) by reflexivity. assert (TC : TEAR_KS = 66560) by reflexivity.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb]; [| intros s mo RNG A k ((_ & _ & H2) & _); lia].
    destruct (negb (Z.of_nat (length argv) =? 2)).
    { eapply MokLogicSA.mspecT_conseq; [| intros s mo RNG A k (HP & _); exact HP| intros r s mo RNG A k HQ; exact HQ].
      eapply MokLogicSA.mspecT_bind; [apply (IKP_T _ [] (fun k => k + (11 + 4 * (KSMAX_SA * 65536 + TEAR_KS)) <= kb /\ kb <= K_SEC)), IKP_diag|].
      intros u. apply MokLogicSA.mspecT_ret. intros s mo RNG A k (HI & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists []; exact HI| split; lia]]. }
    eapply MokLogicSA.mspecT_bind;
      [eapply MokLogicSA.mspecT_conseq; [apply (RA_T (nth 1 argv []) (kb - 4 * (KSMAX_SA * 65536 + TEAR_KS)))| |]|].
    { intros s mo RNG A k ((HI & Hk1 & Hk2) & HG). split; [split; [exact HI| split; lia]| exact HG]. }
    { intros r s mo RNG A k Hr. exact Hr. }
    intros ra. destruct ra as [|buf content].
    { apply MokLogicSA.mspecT_ret. intros s mo RNG A k (Hk1 & Hk2 & X & HI).
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists X; exact HI| split; lia]]. }
    eapply MokLogicSA.mspecT_conseq with (P := fun s mo RNG A k => exists j, ((j <= 10)%nat /\ Forall (fun b => 0 <= b < 256) content)
                                                /\ (INV [(buf, 65536 * 2 ^ Z.of_nat j)] s mo RNG A k
                                                    /\ (k + 4 * (KSMAX_SA * 65536 + TEAR_KS) <= kb /\ kb <= K_SEC)));
      [| intros s mo RNG A k (Hk1 & Hk2 & j & Hj & HI & Hb); exists j; split; [split; assumption| split; [exact HI| split; lia]]
       | intros r s mo RNG A k Hr; exact Hr].
    apply mspecT_ex. intros j. apply mspecT_pure. intros [Hj Hb]. cbv zeta.
    lazymatch goal with |- MokLogicSA.mspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply MokLogicSA.mspecT_conseq; [apply (diag_free_T _ buf (65536 * 2 ^ Z.of_nat j) (fun k => k + 4 * (KSMAX_SA * 65536 + TEAR_KS) <= kb /\ kb <= K_SEC) 2)| |].
      - intros s mo RNG A k HP. exact HP.
      - intros r s mo RNG A k (HI & Hk1 & Hk2). split; [exists []; exact HI| split; lia]. }
    lazymatch goal with |- MokLogicSA.mspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply MokLogicSA.mspecT_conseq; [apply (diag_free_T _ buf (65536 * 2 ^ Z.of_nat j) (fun k => k + 4 * (KSMAX_SA * 65536 + TEAR_KS) <= kb /\ kb <= K_SEC) 2)| |].
      - intros s mo RNG A k HP. exact HP.
      - intros r s mo RNG A k (HI & Hk1 & Hk2). split; [exists []; exact HI| split; lia]. }
    eapply MokLogicSA.mspecT_bind.
    { unfold run,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.runD_zlibS,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.runD_zlibS_e.
      eapply MokLogicSA.mspecT_conseq;
        [apply (MokRunBSA.target_run_T NMAX RESV sc B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS
                  IOR AMR RPR HFR OWNA_so OWNA_perm FL rank rank_mono rank_empty library_step mutate_step
                  _ _ _ [(buf, 65536 * 2 ^ Z.of_nat j)] kb 0);
           [lia| | unfold DriverD.hdr_payload; apply Forall_skipn; exact Hb]| |].
      - exists buf, j. split; [reflexivity| exact Hj].
      - intros s mo RNG A k (HI & Hk1 & Hk2). split; [exact HI| split; lia].
      - intros r s mo RNG A k HP. exact HP. }
    intros [status n].
    eapply MokLogicSA.mspecT_bind; [apply (afree_T [] buf _ (fun k => k + 0 <= kb /\ kb <= K_SEC))| intros u].
    apply MokLogicSA.mspecT_ret. intros s mo RNG A k (HI & Hk1 & Hk2).
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists []; exact HI| split; lia]].
  Qed.
  Theorem DRV_T : forall argv s0 (Q : Empty_set -> MokLogicSA.tassn),
    mspecT (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ MokLogicFdsSA.OPENG (nth 1 argv []) mo)
           (program argv) Q.
  Proof.
    intros argv s0 Q. unfold program.
    eapply MokLogicSA.mspecT_bind; [eapply MokLogicSA.mspecT_conseq; [apply (main_T argv K_SEC)| |]|].
    - intros s mo RNG A k ((_ & HI & ->) & HG). split; [split; [exact HI| split; [unfold COSTM in *; lia| lia]]| exact HG].
    - intros r s mo RNG A k HP. exact HP.
    - intros code. eapply MokLogicSA.mspecT_conseq with
        (P := fun s mo RNG A k => exists X, INV X s mo RNG A k /\ (k <= K_SEC /\ K_SEC <= K_SEC))
        (Q := fun _ _ _ _ _ _ => True);
        [| intros s mo RNG A k ((X & HI) & Hk); exists X; split; [exact HI| exact Hk]| intros [] ].
      apply mspecT_ex. intros X.
      eapply MokLogicSA.mspecT_conseq;
        [apply (IKP_T _ X (fun k => k <= K_SEC /\ K_SEC <= K_SEC)); eapply MokRunSA.IKP_exit; eassumption
        | intros s mo RNG A k HP; exact HP| intros r s mo RNG A k _; exact I].
  Qed.
End DrvA.

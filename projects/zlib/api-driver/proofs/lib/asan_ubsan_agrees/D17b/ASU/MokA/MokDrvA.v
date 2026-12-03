From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokRunA MokRunB MokReadAllA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicFdsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Section DrvA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> dstate aptr zt zobj -> list ZHooksD.zev -> Prop.
  #[local] Notation mspecT := (D17b.ASU.MokA.MokLogicA.mspecT NMAX).
  #[local] Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation IKP := (D17b.ASU.MokA.MokPrimA.IKP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation IOS := (Driver.io_S psa_so set_so_psa).
  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : D17b.ASU.MokA.MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Lemma AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof. exact (D17b.ASU.MokA.MokLogicFdsA.amalloc_rule_of_fds NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF). Qed.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : D17b.ASU.MokA.MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Lemma HFR : D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof. exact (D17b.ASU.MokA.MokLogicFdsA.afree_rule_of_fds NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA HFRF). Qed.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Hypothesis ARMS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP k.
  Hypothesis TICKS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP k.
  Definition rd_post (kb : Z) : @Driver.rd_result aptr -> D17b.ASU.MokA.MokLogicA.tassn := fun r s mo RNG A k =>
    k <= kb /\ kb <= K_SEC /\
    match r with
    | Driver.RdExit => exists X, INV X s mo RNG A k
    | Driver.RdDone buf content => exists j, (j <= 10)%nat /\ INV [(buf, 65536 * 2 ^ Z.of_nat j)] s mo RNG A k
                                   /\ Forall (fun b => 0 <= b < 256) content
    end.
  Hypothesis REQ_DRV : REQOK [] 65536 /\ forall b j, (j < 10)%nat ->
    REQOK [(b, 65536 * 2 ^ Z.of_nat j)] (65536 * 2 ^ Z.of_nat (S j)).
  Lemma RA_T : forall path kb,
    mspecT (fun s mo RNG A k => (INV [] s mo RNG A k /\ k + 11 <= kb /\ kb <= K_SEC) /\ D17b.ASU.MokA.MokLogicFdsA.OPENG path mo)
           (Driver.read_all IOS DMAL afreeD D17b.DUAU.Tr2.Sp.A_mainStmt.A_READ_STAGE path) (rd_post kb).
  Proof.
    intros path kb.
    exact (D17b.ASU.MokA.MokReadAllA.read_all_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMRF HFRF OWNA_perm REQ_DRV
             D17b.DUAU.Tr2.Sp.A_mainStmt.A_READ_STAGE path kb).
  Qed.
  Definition COSTM : Z := 11 + 4 * (8 * 65536).
  Hypothesis HK : COSTM <= K_SEC.
  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k HI. eapply D17b.ASU.MokA.MokLogicA.INV_acct. exact HI. Qed.
  Lemma mspecT_ex {X J} (P : J -> D17b.ASU.MokA.MokLogicA.tassn) (m : Monad.M PStateA X) Q :
    (forall j, mspecT (P j) m Q) -> mspecT (fun s mo RNG A k => exists j, P j s mo RNG A k) m Q.
  Proof. intros Hm s mo RNG A k (j & Hj). exact (Hm j s mo RNG A k Hj). Qed.
  Lemma mspecT_pure {X} (Pp : Prop) (P : D17b.ASU.MokA.MokLogicA.tassn) (m : Monad.M PStateA X) Q :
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
    induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply D17b.ASU.MokA.MokPrimA.IKP_ret|].
    lazymatch goal with |- context [if ?b then _ else _] => destruct b end; [| apply IH].
    apply D17b.ASU.MokA.MokPrimA.IKP_bind; [eapply D17b.ASU.MokA.MokPrimA.IKP_stdio_write; eassumption| intros u; apply IH].
  Qed.
  Lemma IKP_diag : forall d, IKP (Driver.io_diag IOS d).
  Proof.
    intros d. cbn [Driver.io_diag Driver.io_S]. unfold Driver.s_diag.
    destruct d;
      first [ unfold stderr_fprintf; apply D17b.ASU.MokA.MokPrimA.IKP_bind; [apply IKP_pieces| intros buf; eapply D17b.ASU.MokA.MokPrimA.IKP_stdio_write; eassumption]
            | unfold stderr_fwrite; lazymatch goal with |- context [if ?b then _ else _] => destruct b end;
              [eapply D17b.ASU.MokA.MokPrimA.IKP_stdio_write; eassumption| apply D17b.ASU.MokA.MokPrimA.IKP_ret] ].
  Qed.
  Lemma diag_free_T : forall dm buf cap (G : Z -> Prop) (r : Z),
    mspecT (fun s mo RNG A k => INV [(buf, cap)] s mo RNG A k /\ G k)
           (mbind (Driver.io_diag IOS dm) (fun _ => mbind (afreeD buf) (fun _ => mret r)))
           (fun _ s mo RNG A k => INV [] s mo RNG A k /\ G k).
  Proof.
    intros dm buf cap G r. eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [apply IKP_T, IKP_diag| intros u].
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [apply (afree_T [] buf cap G)| intros u'].
    apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k [HI HG]. split; [exact (INV_acct _ _ _ _ _ _ HI)| split; assumption].
  Qed.
  Lemma Forall_skipn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
  Proof. intros A P n l HF. revert n. induction HF as [|x l Hx Hl IH]; intros [|n]; cbn; try constructor; auto. Qed.
  Theorem main_T : forall argv kb,
    mspecT (fun s mo RNG A k => (INV [] s mo RNG A k /\ k + COSTM <= kb /\ kb <= K_SEC) /\ D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 argv []) mo)
           (D17b.DUAU.Tr2.Sp.A_mainStmt.amain_modelA RESV ZSTEP (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI argv)
           (fun _ s mo RNG A k => (exists X, INV X s mo RNG A k) /\ k <= kb /\ kb <= K_SEC).
  Proof using rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR AMRF RPR HFRF OWNA_so OWNA_perm FL ARMS TICKS REQ_DRV.
    intros argv kb. unfold D17b.DUAU.Tr2.Sp.A_mainStmt.amain_modelA, DriverD.main_modelD, COSTM.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb]; [| intros s mo RNG A k ((_ & _ & H2) & _); lia].
    destruct (negb (Z.of_nat (length argv) =? 2)).
    { eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [| intros s mo RNG A k (HP & _); exact HP| intros r s mo RNG A k HQ; exact HQ].
      eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [apply (IKP_T _ [] (fun k => k + (11 + 4 * (8 * 65536)) <= kb /\ kb <= K_SEC)), IKP_diag|].
      intros u. apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k (HI & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists []; exact HI| split; lia]]. }
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind;
      [eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [apply (RA_T (nth 1 argv []) (kb - 4 * (8 * 65536)))| |]|].
    { intros s mo RNG A k ((HI & Hk1 & Hk2) & HG). split; [split; [exact HI| split; lia]| exact HG]. }
    { intros r s mo RNG A k Hr. exact Hr. }
    intros ra. destruct ra as [|buf content].
    { apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k (Hk1 & Hk2 & X & HI).
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists X; exact HI| split; lia]]. }
    eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq with (P := fun s mo RNG A k => exists j, ((j <= 10)%nat /\ Forall (fun b => 0 <= b < 256) content)
                                                /\ (INV [(buf, 65536 * 2 ^ Z.of_nat j)] s mo RNG A k
                                                    /\ (k + 4 * (8 * 65536) <= kb /\ kb <= K_SEC)));
      [| intros s mo RNG A k (Hk1 & Hk2 & j & Hj & HI & Hb); exists j; split; [split; assumption| split; [exact HI| split; lia]]
       | intros r s mo RNG A k Hr; exact Hr].
    apply mspecT_ex. intros j. apply mspecT_pure. intros [Hj Hb]. cbv zeta.
    lazymatch goal with |- D17b.ASU.MokA.MokLogicA.mspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [apply (diag_free_T _ buf (65536 * 2 ^ Z.of_nat j) (fun k => k + 4 * (8 * 65536) <= kb /\ kb <= K_SEC) 2)| |].
      - intros s mo RNG A k HP. exact HP.
      - intros r s mo RNG A k (HI & Hk1 & Hk2). split; [exists []; exact HI| split; lia]. }
    lazymatch goal with |- D17b.ASU.MokA.MokLogicA.mspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [apply (diag_free_T _ buf (65536 * 2 ^ Z.of_nat j) (fun k => k + 4 * (8 * 65536) <= kb /\ kb <= K_SEC) 2)| |].
      - intros s mo RNG A k HP. exact HP.
      - intros r s mo RNG A k (HI & Hk1 & Hk2). split; [exists []; exact HI| split; lia]. }
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind.
    { unfold runD_zlibA, runD_zlib.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq;
        [apply (D17b.ASU.MokA.MokRunB.target_run_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI
                  IOR AMR RPR HFR OWNA_so OWNA_perm FL ARMS TICKS _ _ _ [(buf, 65536 * 2 ^ Z.of_nat j)] kb 0);
           [lia| | unfold DriverD.hdr_payload; apply Forall_skipn; exact Hb]| |].
      - exists buf, j. split; [reflexivity| exact Hj].
      - intros s mo RNG A k (HI & Hk1 & Hk2). split; [exact HI| split; lia].
      - intros r s mo RNG A k HP. exact HP. }
    intros [status n].
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [apply (afree_T [] buf _ (fun k => k + 0 <= kb /\ kb <= K_SEC))| intros u].
    apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k (HI & Hk1 & Hk2).
    split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists []; exact HI| split; lia]].
  Qed.
  Theorem DRV_T : forall argv s0 (Q : Empty_set -> D17b.ASU.MokA.MokLogicA.tassn),
    mspecT (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 argv []) mo) (D17b.ASU.AsanTopDefs.progA RESV argv) Q.
  Proof using rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK IOR AMRF RPR HFRF OWNA_so OWNA_perm FL ARMS TICKS REQ_DRV HK.
    intros argv s0 Q. unfold D17b.ASU.AsanTopDefs.progA.
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind; [eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq; [apply (main_T argv K_SEC)| |]|].
    - intros s mo RNG A k ((_ & HI & ->) & HG). split; [split; [exact HI| split; [unfold COSTM in *; lia| lia]]| exact HG].
    - intros r s mo RNG A k HP. exact HP.
    - intros code. eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq with
        (P := fun s mo RNG A k => exists X, INV X s mo RNG A k /\ (k <= K_SEC /\ K_SEC <= K_SEC))
        (Q := fun _ _ _ _ _ _ => True);
        [| intros s mo RNG A k ((X & HI) & Hk); exists X; split; [exact HI| exact Hk]| intros [] ].
      apply mspecT_ex. intros X.
      eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq;
        [apply (IKP_T _ X (fun k => k <= K_SEC /\ K_SEC <= K_SEC)); eapply D17b.ASU.MokA.MokRunA.IKP_exit; eassumption
        | intros s mo RNG A k HP; exact HP| intros r s mo RNG A k _; exact I].
  Qed.
End DrvA.

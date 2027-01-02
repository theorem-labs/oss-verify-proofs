(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameState RepeatSystem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfKillD SysOkKillD.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokTickSA MokTickKitSA MokRunSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require TeardownState TeardownWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
#[local] Abbreviation Lz := DslZlib.Lz.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RunB.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable sc : Z.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Abbreviation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Abbreviation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> dstate aptr ZT ZOBJ -> list ZHooksD.zev -> Prop.
  Variables (zser_def : ZT -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : ZT -> Z -> zstrm -> inflate_state -> list Z)
            (zser_gz : ZT -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> list Z)
            (zser_fd : ZT -> Z -> list Z).

  #[local] Abbreviation DS := (dstate aptr ZT ZOBJ).
  #[local] Abbreviation MD := (DslMonad.MD PStateA aptr ZT ZOBJ).
  #[local] Abbreviation mspecT := (MokLogicSA.mspecT NMAX).
  #[local] Abbreviation dspecT := (MokLogicSA.dspecT NMAX).
  #[local] Abbreviation INV := (MokLogicSA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation DINV := (MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Abbreviation DB := (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation CAPS := MokCapsSA.CAPS.
  #[local] Abbreviation loop_caps X d := (CAPS X d /\ ZtInvU.GZ_SLOT_MODE d).
  #[local] Abbreviation system_ok d := (SysOkD.sys_ok (DslZlibS.zt_sys (d_t d))).
  #[local] Abbreviation frame_caps X d := (loop_caps X d /\ system_ok d).
  #[local] Abbreviation flaws := (MokPrimSA.flaws REQOK LOGOK).
  #[local] Abbreviation DMAL := (amallocD RESV).
  #[local] Abbreviation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                sc).
  #[local] Abbreviation KILLD := (MokPrimSA.KILLD_SA RESV).
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).
  #[local] Abbreviation KS_SA := MokRunSA.KS_SA.
  #[local] Abbreviation KSMAX_SA := MokRunSA.KSMAX_SA.

  Hypothesis IOR : MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicSA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFR : MokLogicSA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Ltac vmeq_tac := unfold MokPrimSA.vmeq; repeat split; reflexivity.
  
  Variable rank : Z -> list (handle ZOBJ) -> Prop.
  Hypothesis rank_mono : forall t u h, t <= u -> rank t h -> rank u h.
  Hypothesis rank_empty : forall t, rank t (repeatN (DSL_HANDLES Lz) h_empty).
  #[local] Abbreviation graded := (MokRunSA.indexed NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (fun X d => frame_caps X d) rank).
  Hypothesis library_step : forall k, (k < 59)%N -> k <> 27%N ->
    graded (ZSTEP k) (KS_SA k) (fun d => (28 <= k)%N -> FSZ d).
  Hypothesis mutate_step : graded (dtD_step TGT 27%N) (KS_SA 27%N) (fun _ => True).

  
  Hypothesis CAPS_OKH : forall Xdrv d, CAPS Xdrv d -> RSimD.OKH (d_h d).

  Definition TEAR_KS : Z := 66560.
  Definition TEAR_TK : Z := 66560.
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply MokPrimSA.DB_acct. exact HB. Qed.
  Lemma DB_weak : forall Xdrv kb c c' F d s mo RNG A k, c' <= c -> DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F d s mo RNG A k.
  Proof. intros Xdrv kb c c' F d s mo RNG A k Hc HB. eapply MokPrimSA.DB_weak; [exact Hc| exact HB]. Qed.
  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k HI. eapply MokLogicSA.INV_acct. exact HI. Qed.
  Lemma CAPS_vm : forall Xdrv, MokPrimSA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. destruct (FL Xdrv) as [Hv _ _ _ _ _]. exact Hv. Qed.
  Lemma VMP_at {X} (m : MD X) F Xdrv kb c : VMP m -> MokPrimSA.vstable F ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros Hm HF. exact (Hm Xdrv kb c F HF). Qed.
  #[local] Abbreviation noblk := TeardownState.noblk.
  Lemma slots_nil_F : forall h, Forall noblk h -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h = [].
  Proof.
    intros h HF. induction HF as [|e t He Ht IH]; [reflexivity|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in *. cbn [flat_map]. unfold TeardownState.noblk in He. rewrite He, IH. reflexivity.
  Qed.
  Lemma Forall_repeatN_aux : forall (P : handle ZOBJ -> Prop) k acc, P h_empty -> Forall P acc ->
    Forall P (repeatN_aux k h_empty acc).
  Proof. intros P k; induction k as [|k IH]; intros acc Hp Ha; cbn [repeatN_aux]; [exact Ha| apply IH; [exact Hp| constructor; assumption]]. Qed.
  Lemma Forall_repeatN : forall (P : handle ZOBJ -> Prop) n, P h_empty -> Forall P (repeatN n h_empty).
  Proof. intros P n Hp. unfold repeatN. apply Forall_repeatN_aux; [exact Hp| constructor]. Qed.
  Lemma caps_reset : forall Xdrv d, CAPS Xdrv d -> CAPS Xdrv (sd_live (sd_arena d []) 0).
  Proof.
    intros Xdrv d C. destruct C as [S O Sz I Pg By Hh Ar Dv].
    constructor; cbn [d_blocks d_h d_arena d_live d_alloc_n d_prog sd_arena sd_live]; try assumption.
    split; [constructor| split; [reflexivity| lia]].
  Qed.
  Lemma caps_fresh0 : forall Xdrv config payload repeats terse sm out sched an ac t,
    (exists b j, Xdrv = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat) ->
    Forall (fun b => 0 <= b < 256) payload -> 0 <= an ->
    CAPS Xdrv (fresh_dstate TGT config payload repeats terse sm out sched an ac [] t).
  Proof.
    intros Xdrv config payload repeats terse sm out sched an ac t Hdrv Hp Han. unfold MokCapsSA.CAPS.
    constructor; unfold fresh_dstate; cbn [d_blocks d_h d_arena d_live d_alloc_n d_prog map].
    - rewrite slots_nil_F; [constructor| apply Forall_repeatN; reflexivity].
    - unfold RSimD.OKH. apply Forall_repeatN. exact I.
    - constructor.
    - split; [constructor| split; [constructor| exact Han]].
    - exact Hp.
    - apply Forall_repeatN. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok_empty.
    - split; [reflexivity| apply Forall_repeatN; intros _; reflexivity].
    - split; [constructor| split; [reflexivity| lia]].
    - exact Hdrv.
  Qed.
  Definition FT (Xdrv : list (aptr * Z)) (d : DS) : Prop := CAPS Xdrv d /\ d_blocks d = [].
  Definition FE (Xdrv : list (aptr * Z)) (d : DS) : Prop := CAPS Xdrv d /\ d_blocks d = [] /\ d_arena d = [].
  Lemma FT_vm : forall Xdrv, MokPrimSA.vstable (FT Xdrv).
  Proof.
    intros Xdrv d d' [HC Hb] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (_ & _ & Hb' & _). rewrite Hb'. exact Hb.
  Qed.
  Lemma FE_vm : forall Xdrv, MokPrimSA.vstable (FE Xdrv).
  Proof.
    intros Xdrv d d' (HC & Hb & Ha) Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (Ha' & _ & Hb' & _). rewrite Hb', Ha'. split; assumption.
  Qed.
  Definition TKB (t : Z) (d : DS) : Prop := 0 <= d_alloc_n d <= t.
  Lemma TKB_vm : forall t, MokPrimSA.vstable (TKB t).
  Proof. intros t d d' Ht (_ & _ & _ & _ & Hn & _). unfold TKB in *. rewrite Hn. exact Ht. Qed.
  #[local] Abbreviation FCt := (MokRunSA.FCt (fun X d => loop_caps X d)).
  #[local] Abbreviation stateFC := (MokRunSA.ranked (fun X d => frame_caps X d) rank).
  Definition FTt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := FT Xdrv d /\ TKB t d.
  Definition FEt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := FE Xdrv d /\ TKB t d.
  Lemma FTt_vm : forall Xdrv t, MokPrimSA.vstable (FTt Xdrv t).
  Proof. intros Xdrv t. exact (MokPrimSA.vstable_and _ _ (FT_vm Xdrv) (TKB_vm t)). Qed.
  Lemma FEt_vm : forall Xdrv t, MokPrimSA.vstable (FEt Xdrv t).
  Proof. intros Xdrv t. exact (MokPrimSA.vstable_and _ _ (FE_vm Xdrv) (TKB_vm t)). Qed.
  Lemma loop_caps_vm X : MokPrimSA.vstable (fun d => loop_caps X d).
  Proof.
    intros d d' [C M] E. split; [exact (CAPS_vm X _ _ C E)|].
    destruct E as (_ & _ & _ & Eh & _). unfold ZtInvU.GZ_SLOT_MODE in *. rewrite Eh. exact M.
  Qed.
  Lemma frame_caps_stable X : FrameState.stable (fun d => frame_caps X d).
  Proof. intros d d' [C S] E W. split; [exact (loop_caps_vm X _ _ C E)|now rewrite W]. Qed.
  Lemma FCt_vm X t : MokPrimSA.vstable (FCt X t).
  Proof. apply MokPrimSA.vstable_and; [apply loop_caps_vm|apply TKB_vm]. Qed.

  Lemma teardown_Tt : forall Xdrv kb c t, 0 <= c -> t + TEAR_TK < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + TEAR_KS) (FCt Xdrv t)) (teardownD TGT)
      (fun _ => DB Xdrv kb c (FTt Xdrv (t + TEAR_TK))).
  Proof.
    intros Xdrv kb c t Hc Ht. eapply MokLogicSA.dspecT_conseq; [exact (TeardownWalk.teardown NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK
      RPR FL Xdrv TGT eq_refl eq_refl kb c t Hc Ht)| |].
    - intros d s mo R A k (HD & ((HC & _) & N) & HB). exact (conj HD (conj (conj HC N) HB)).
    - intros; assumption.
  Qed.
  Lemma afree_T : forall Y p n (R : Z -> Prop),
    mspecT (fun s mo RNG A k => INV ((p, n) :: Y) s mo RNG A k /\ R k) (afreeD p)
           (fun _ s mo RNG A k => INV Y s mo RNG A k /\ R k).
  Proof.
    intros Y p n R s mo RNG A k [HI HR].
    pose proof (HFR Y p n (psa_so s) k s mo RNG A k (conj HI (conj eq_refl eq_refl))) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros q RNG' A' mo' _ (k' & Hk & HI' & _ & Hk0). exists k'. split; [exact Hk|]. split; [exact HI'| subst k'; exact HR].
  Qed.
  Lemma free_blocks_T : forall bs Xdrv (B : list (aptr * Z)) (R : DS -> Z -> Prop),
    dspecT (fun d s mo RNG A k => (exists X, Permutation X (Xdrv ++ bs ++ B) /\ INV X s mo RNG A k) /\ R d k)
           (free_blocksD afreeD bs)
           (fun _ d s mo RNG A k => (exists X, Permutation X (Xdrv ++ B) /\ INV X s mo RNG A k) /\ R d k).
  Proof.
    induction bs as [|[p n] bs IH]; intros Xdrv B R; cbn [free_blocksD].
    - apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [(X & HX & HI) HR].
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists X; split; [exact HX| exact HI]| exact HR]].
    - eapply MokLogicSA.dspecT_bind; [| intros u; apply IH].
      eapply MokLogicSA.dspecT_liftP with
        (Pm := fun d s mo RNG A k => INV ((p, n) :: Xdrv ++ bs ++ B) s mo RNG A k /\ R d k)
        (Qm := fun d (u : unit) s mo RNG A k => INV (Xdrv ++ bs ++ B) s mo RNG A k /\ R d k).
      + intros d. apply (afree_T (Xdrv ++ bs ++ B) p n (R d)).
      + intros d s mo RNG A k [(X & HX & HI) HR]. split; [| exact HR].
        eapply MokLogicSA.INV_perm; [exact OWNA_perm| | exact HI].
        eapply perm_trans; [exact HX|]. cbn [app]. apply Permutation_sym, Permutation_middle.
      + intros d u s mo RNG A k [HI HR].
        split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists (Xdrv ++ bs ++ B); split; [apply Permutation_refl| exact HI]| exact HR]].
  Qed.
  Definition RA (Xdrv : list (aptr * Z)) (kb c : Z) (F : DS -> Prop) : DS -> MokLogicSA.tassn := fun d s mo RNG A k =>
    (exists X, Permutation X (Xdrv ++ map snd (d_blocks d)) /\ INV X s mo RNG A k) /\ F d /\ k + c <= kb /\ kb <= K_SEC.
  Lemma release_T : forall Xdrv kb c F,
    dspecT (DB Xdrv kb c F) (arena_releaseD afreeD) (fun _ => RA Xdrv kb c F).
  Proof.
    intros Xdrv kb c F. unfold arena_releaseD.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k => d = d0 /\ DB Xdrv kb c F d s mo RNG A k).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]]. }
    intros d0. eapply MokLogicSA.dspecT_conseq;
      [apply (free_blocks_T (d_arena d0) Xdrv (map snd (d_blocks d0)) (fun d k => d = d0 /\ F d /\ k + c <= kb /\ kb <= K_SEC))| |].
    - intros d s mo RNG A k (-> & (X & HX & HI) & Hf & Hk1 & Hk2).
      split; [exists X; split; [exact HX| exact HI]| split; [reflexivity| split; [exact Hf| split; assumption]]].
    - intros x d s mo RNG A k ((X & HX & HI) & -> & Hf & Hk1 & Hk2).
      split; [exists X; split; [exact HX| exact HI]| split; [exact Hf| split; assumption]].
  Qed.
  Lemma summary_T : forall rep Xdrv kb c t,
    dspecT (RA Xdrv kb c (FTt Xdrv t)) (summaryD psa_so set_so_psa TGT rep) (fun _ => DB Xdrv kb c (FEt Xdrv t)).
  Proof.
    intros rep Xdrv kb c t. unfold summaryD.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (FEt Xdrv t)).
    { apply MokLogicSA.dspecT_modify. intros d s mo RNG A k ((X & HX & HI) & ((HC & Hb) & Ht) & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)|].
      split; [exists X; split; [exact HX| exact HI]|].
      split; [split; [split; [apply caps_reset; exact HC| split; [exact Hb| reflexivity]]| exact Ht]| split; assumption]. }
    intros u. apply VMP_at; [| apply FEt_vm].
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get| intros d]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.emit_raw.
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_modify'; intros d'; vmeq_tac| intros u'].
    eapply MokPrimSA.VMP_emit; eassumption.
  Qed.
  Lemma VMP_unreached_step : VMP (unreached_stepD (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof.
    unfold unreached_stepD. apply MokPrimSA.VMP_bind; [apply MokRunSA.VMP_frame_hdr| intros raw].
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get| intros d]. cbv zeta.
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_modify'; intros d'; vmeq_tac| intros u]. apply MokPrimSA.VMP_ret'.
  Qed.
  Lemma VMP_unreached_loop : forall fuel n, VMP (unreached_loopD (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) fuel n).
  Proof.
    induction fuel as [|f IH]; intros n; cbn [unreached_loopD];
      (apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get| intros d]);
      (lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [| apply MokPrimSA.VMP_ret']).
    - intros Xdrv kb c F HF. apply MokLogicSA.dspecT_unr. intros d' s mo RNG A k HB. exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - apply MokPrimSA.VMP_bind; [apply VMP_unreached_step| intros hit]. apply IH.
  Qed.
  Lemma VMP_unreached : VMP (dsl_unreachedD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_unreachedD. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get| intros d].
    lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [apply MokPrimSA.VMP_ret'|].
    apply MokPrimSA.VMP_bind; [apply VMP_unreached_loop| intros n].
    lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [apply MokPrimSA.VMP_ret'|].
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_modify'; intros d'; vmeq_tac| intros u].
    apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get| intros d'].
    eapply MokRunSA.VMP_vnote0; eassumption.
  Qed.
  Lemma zalloc_G : forall n Xdrv kb c F (G : DS -> Prop), 0 <= c -> flaws Xdrv F ->
    (forall p d, G d -> G (MokPrimSA.zpush Lz n p d)) ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d s mo RNG A k /\ G d)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=ZT) (H:=ZOBJ) DMAL Lz n)
           (fun _ d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ G d).
  Proof.
    intros n Xdrv kb c F G Hc HF HG. destruct HF as [Fv Fa Fc Fp Fkd Fki].
    pose proof (MokPrimSA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))) as Hki.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply MokPrimSA.dspecT_false; intros d s mo RNG A k ((_ & _ & _ & H2) & _); lia].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k =>
      G d0 /\ (d = d0 /\ DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k [HB Hg].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact Hg| split; [reflexivity| exact HB]]]. }
    intros d0. apply MokPrimSA.dspecT_pure_pre. intros Hg0. cbv beta.
    destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [eapply DB_weak; [|exact HB]; lia| exact Hg0]. }
    cbv zeta.
    destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2.
    { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [eapply DB_weak; [|exact HB]; lia| exact Hg0]. }
    apply N.ltb_ge in E1. apply N.ltb_ge in E2.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (MokPrimSA.zpush Lz n p d0) s mo RNG A k).
    - eapply MokLogicSA.dspecT_liftP with
        (Pm := fun d s mo RNG A k =>
                 d = d0 /\ DB Xdrv kb (c + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)
        (Qm := fun d r s mo RNG A k => d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (MokPrimSA.zpush Lz n p d0) s mo RNG A k).
      + intros d s mo RNG A k [-> ((X & HX & HI) & Hf & Hk1 & Hk2)].
        destruct (Fa n 0%N d0 X Hf HX E1 E2) as [HR _].
        pose proof (AMR X (Z.of_N (DSL_ARENA_HDR Lz + n)) (kb - c) (psa_so s) HR s mo RNG A k) as HA.
        eapply tsafeQ_epost_mono; [apply HA; split; [exact HI| split; [reflexivity| split; lia]]|].
        intros p RNG' A' mo' _ (k' & Hk & p0 & Hp & HI' & Hk' & Hso). exists k'. split; [exact Hk|].
        split; [reflexivity|]. exists p0. split; [exact Hp|].
        destruct (Fa n p0 d0 X Hf HX E1 E2) as [_ Hf'].
        split; [| split; [exact Hf'| split; lia]].
        exists ((p0, Z.of_N (DSL_ARENA_HDR Lz + n)) :: X). split; [| exact HI'].
        unfold MokLogicSA.dblocks in HX |- *. unfold MokPrimSA.zpush. cbn [d_arena d_blocks sd_arena_calls sd_live sd_arena].
        apply Permutation_cons_app. exact HX.
      + intros d s mo RNG A k H0. exact H0.
      + intros d r s mo RNG A k [Hd Hq]. split; [|split; [exact Hd| exact Hq]].
        destruct Hq as (p & _ & HB). exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - intros r. destruct r as [p|].
      + eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ G d).
        * apply MokLogicSA.dspecT_modify. intros d s mo RNG A k [-> (p1 & Hp & HB)]. injection Hp as <-.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| exact (HG p d0 Hg0)]].
        * intros u. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB Hg].
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; assumption].
      + apply MokLogicSA.dspecT_unr. intros d s mo RNG A k [_ (p1 & Hp & _)]. discriminate.
  Qed.
  Lemma zalloc_sc : forall n Xdrv kb c (G : DS -> Prop), 0 <= c -> MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n)) = 0 ->
    (forall p d, G d -> G (MokPrimSA.zpush Lz n p d)) ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=ZT) (H:=ZOBJ) DMAL Lz n)
           (fun _ d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d).
  Proof.
    intros n Xdrv kb c G Hc Hk HG. eapply MokLogicSA.dspecT_conseq; [apply (zalloc_G n Xdrv kb c (CAPS Xdrv) G Hc (FL Xdrv) HG)| |].
    - intros d s mo RNG A k [HB Hg]. rewrite Hk, Z.add_0_r. split; assumption.
    - intros x d s mo RNG A k H0. exact H0.
  Qed.
  Lemma rinit_T : forall config payload repeats terse sm Xdrv kb c t, 0 <= c -> Forall (fun b => 0 <= b < 256) payload ->
    dspecT (fun d s mo R A n => DB Xdrv kb c (FEt Xdrv t) d s mo R A n /\ system_ok d) (rinitD TGT config payload repeats terse sm)
           (fun _ d s mo RNG A k => DB Xdrv kb c (stateFC Xdrv t) d s mo RNG A k /\ d_step_max d = sm /\ d_budget d = 0).
  Proof.
    intros config payload repeats terse sm Xdrv kb c t Hc Hp. unfold rinitD.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k => d = d0 /\ (DB Xdrv kb c (FEt Xdrv t) d s mo RNG A k /\ system_ok d)).
    { apply MokLogicSA.dspecT_get. intros d s mo RNG A k [HB S0].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact (conj HB S0)]]. }
    intros d0.
    set (G := fun d : DS => (d_step_max d = sm /\ d_budget d = 0) /\ TKB t d /\ ZtInvU.GZ_SLOT_MODE d /\ system_ok d /\ rank t (d_h d)).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d).
    { eapply MokLogicSA.dspecT_modify. intros d s mo RNG A k [-> [HB S0]].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. destruct HB as (HD & ((HC & Hb & Ha) & Ht) & Hk1 & Hk2).
      split; [| split; [split; reflexivity|split; [exact Ht|split; [apply ZtInvGzU.GZ_SLOT_MODE_begun; apply Forall_repeatN; reflexivity|split; [exact S0|apply rank_empty]]]]].
      split; [eapply MokPrimSA.DINV_blocks; [exact HD| cbn [fresh_dstate d_arena]; rewrite Ha; reflexivity| reflexivity]|].
      split; [| split; assumption].
      rewrite Hb. apply caps_fresh0; [exact (MokCapsSA.cp_drv _ _ _ HC)| exact Hp| exact (proj1 Ht)]. }
    intros u. cbn [dtD_begin DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e]. unfold DslZlibDS.z_beginS.
    eapply MokLogicSA.dspecT_bind;
      [apply (zalloc_sc DslZlib.SC_IN Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros a.
    eapply MokLogicSA.dspecT_bind;
      [apply (zalloc_sc DslZlib.SC_OUT Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros b.
    eapply MokLogicSA.dspecT_bind;
      [apply (zalloc_sc DslZlib.SC_DICT Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros c'.
    eapply MokLogicSA.dspecT_bind;
      [apply (zalloc_sc DslZlib.SC_WIN Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros w. eapply MokLogicSA.dspecT_bind with (Q1 := fun old d s mo R A k => (DB Xdrv kb c (CAPS Xdrv) d s mo R A k /\ G d) /\ SysOkD.sys_ok (DslZlibS.zt_sys old)).
    { unfold DslPrimD.tget. apply MokPrimSA.dspecT_pure. intros d s mo RNG A k [HB HG]. split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|split; [exact (conj HB HG)|exact (proj1 (proj2 (proj2 (proj2 HG))))]]. }
    intros old. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. apply MokLogicSA.dspecT_modify. intros d s mo RNG A k [[HB (Hg & Ht & M & _ & Rank)] S0].
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
    destruct HB as (HD & HC & H1 & H2).
    assert (HB2 : DB Xdrv kb c (FCt Xdrv t) d s mo RNG A k)
      by (split; [exact HD| split; [split; [exact (conj HC M)| exact Ht]| split; assumption]]).
    split; [| exact Hg].
    lazymatch goal with |- DB _ _ _ _ ?d' _ _ _ _ _ =>
      assert (QB : DB Xdrv kb c (FCt Xdrv t) d' s mo RNG A k)
        by (eapply MokPrimSA.DB_vm; [exact (FCt_vm Xdrv t)|exact HB2|vmeq_tac])
    end.
    destruct QB as (D' & [C' T'] & B). split; [exact D'|]. split; [split; [split; [split; [exact C'|apply SysOkD.sysok_reset, S0]|exact T']|exact Rank]|exact B].
  Qed.
  Lemma rbody_T : forall rep Xdrv kb c t, 0 <= c -> t + (64 * 65536 + TEAR_TK) < 2 ^ 31 ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb (c + (KSMAX_SA * 65536 + TEAR_KS)) (stateFC Xdrv t) d s mo RNG A k
                                  /\ 0 <= d_step_max d - d_budget d <= 65536)
           (rbodyD afreeD psa_so set_so_psa TGT rep) (fun _ d s mo R A n => DB Xdrv kb c (FEt Xdrv (t + (64 * 65536 + TEAR_TK))) d s mo R A n /\ system_ok d).
    
  Proof.
    intros rep Xdrv kb c t Hc Ht.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply MokPrimSA.dspecT_false; intros d s mo RNG A k ((_ & _ & _ & H2) & _); lia].
    unfold rbodyD.
    set (FUEL := KSMAX_SA * 65536 + TEAR_KS).
    assert (NK : KSMAX_SA = 38) by reflexivity.
    assert (TC : TEAR_KS = 66560) by reflexivity.
    assert (TT : TEAR_TK = 66560) by reflexivity.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun d0 d s mo R A k =>
      (0 <= d_step_max d0 - d_budget d0 <= 65536) /\ DB Xdrv kb (c + FUEL) (stateFC Xdrv t) d s mo R A k).
    { apply MokLogicSA.dspecT_get. intros d s mo R A k [HB Hs].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (conj Hs HB)]. }
    intros d0. apply MokPrimSA.dspecT_pure_pre. intros Hs.
    set (fuel := Z.to_nat (d_step_max d0 - d_budget d0)).
    assert (Ef : Z.of_nat fuel = d_step_max d0 - d_budget d0) by (unfold fuel; apply Z2Nat.id; lia).
    set (t1 := t + 64 * 65536).
    set (cu := c + FUEL - KSMAX_SA * Z.of_nat fuel).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo R A n => DB Xdrv kb (c + TEAR_KS) (FCt Xdrv t1) d s mo R A n /\
        (system_ok d /\ SysWfKeepD.okg d)).
    { eapply MokLogicSA.dspecT_conseq.
      - apply (MokRunSA.run_frames_T NMAX RESV sc B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (fun X d => frame_caps X d)
          zser_def zser_inf zser_gz zser_fd IOR OWNA_so frame_caps_stable rank rank_mono library_step mutate_step fuel Xdrv kb cu t); subst cu FUEL; lia.
      - intros d s mo R A k HB. replace (cu + KSMAX_SA * Z.of_nat fuel) with (c + FUEL) by (unfold cu; lia). exact HB.
      - intros x d s mo R A k (HD & [([HC W] & N) _] & B).
        split; [|split; [exact W|apply RepeatSystem.closable; exact (MokCapsSA.cp_okh _ _ _ (proj1 HC))]].
        split; [exact HD|]. split; [split; [exact HC|unfold t1; lia]|unfold cu, FUEL in B; lia]. }
    intros u. apply RepeatSystem.attach.
    2: { apply RepeatSystem.tail.
         - apply (SysWfKillD.KW_hclear (amallocD RESV) afreeD SysOkD.sys_ok
                    (SysOkKillD.KW_zkill_gz_okD (amallocD RESV) afreeD)).
         - apply RepeatSystem.end_hook. }
    eapply MokLogicSA.dspecT_bind; [exact (VMP_at _ (FCt Xdrv t1) Xdrv kb (c+TEAR_KS) VMP_unreached (FCt_vm Xdrv t1))|intros u1].
    eapply MokLogicSA.dspecT_bind; [exact (teardown_Tt Xdrv kb c t1 Hc ltac:(unfold t1; lia))|intros u2].
    eapply MokLogicSA.dspecT_bind.
    { apply VMP_at; [|apply FTt_vm]. cbn [dtD_end DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
      unfold DslZlibDS.z_endS. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget|intros; apply MokPrimSA.VMP_tput]. }
    intros u3. eapply MokLogicSA.dspecT_bind; [exact (release_T Xdrv kb c (FTt Xdrv (t1 + TEAR_TK)))|intros u4].
    eapply MokLogicSA.dspecT_bind; [exact (summary_T rep Xdrv kb c (t1 + TEAR_TK))|intros u5].
    replace (t + (64 * 65536 + TEAR_TK)) with (t1 + TEAR_TK) by (unfold t1; lia).
    apply VMP_at; [|apply FEt_vm]. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_get|intros; apply MokPrimSA.VMP_ret'].
  Qed.
  Lemma run_repeats_T : forall k rep config payload repeats terse sm status af Xdrv kb c t,
    0 <= c -> 0 <= sm <= 65536 -> Forall (fun b => 0 <= b < 256) payload ->
    t + Z.of_nat k * (64 * 65536 + TEAR_TK) < 2 ^ 31 ->
    dspecT (fun d s mo R A n => DB Xdrv kb (c + Z.of_nat k * (KSMAX_SA * 65536 + TEAR_KS)) (FEt Xdrv t) d s mo R A n /\ system_ok d)
           (run_repeatsD afreeD psa_so set_so_psa TGT k rep config payload repeats terse sm status af)
           (fun _ => DB Xdrv kb c (FEt Xdrv (t + Z.of_nat k * (64 * 65536 + TEAR_TK)))).
    
  Proof.
    induction k as [|k IH]; intros rep config payload repeats terse sm status af Xdrv kb c t Hc Hsm Hp Ht;
      cbn [run_repeatsD]; try pose proof (eq_refl : KSMAX_SA = 38); try pose proof (eq_refl : TEAR_KS = 66560); try pose proof (eq_refl : TEAR_TK = 66560).
    - eapply MokLogicSA.dspecT_conseq; [apply (VMP_at _ (FEt Xdrv t) Xdrv kb c); [apply MokPrimSA.VMP_ret'| apply FEt_vm]| |].
      + intros d s mo RNG A k [HB _]. eapply DB_weak; [| exact HB]. lia.
      + intros x d s mo RNG A k HB. replace (t + Z.of_nat 0 * (64 * 65536 + TEAR_TK)) with t by lia. exact HB.
    - eapply MokLogicSA.dspecT_bind.
      { apply (rinit_T config payload repeats terse sm Xdrv kb (c + Z.of_nat (S k) * (KSMAX_SA * 65536 + TEAR_KS)) t); [lia| exact Hp]. }
      intros u. eapply MokLogicSA.dspecT_bind.
      { eapply MokLogicSA.dspecT_conseq; [apply (rbody_T rep Xdrv kb (c + Z.of_nat k * (KSMAX_SA * 65536 + TEAR_KS)) t); [lia| lia]| |].
        - intros d s mo RNG A k0 (HB & Hs & Hb). split.
          + eapply DB_weak; [| exact HB]. rewrite Nat2Z.inj_succ. lia.
          + rewrite Hs, Hb. lia.
        - intros x d s mo RNG A k0 HB. exact HB. }
      intros fs. destruct fs as [failed saw].
      eapply MokLogicSA.dspecT_conseq; [apply (IH _ config payload repeats terse sm _ _ Xdrv kb c (t + (64 * 65536 + TEAR_TK))); [exact Hc| exact Hsm| exact Hp| lia]| |].
      + intros d s mo RNG A k0 HB. exact HB.
      + intros x d s mo RNG A k0 HB. rewrite Nat2Z.inj_succ.
        replace (t + Z.succ (Z.of_nat k) * (64 * 65536 + TEAR_TK)) with (t + (64 * 65536 + TEAR_TK) + Z.of_nat k * (64 * 65536 + TEAR_TK)) by lia. exact HB.
  Qed.
  Lemma step_max_le : forall c0, 0 <= Z.shiftl (Z.of_N (DSL_STEPS (dtD_limits TGT))) (2 * ((c0 / 8) mod 4)) <= 65536.
  Proof.
    intros c0. change (Z.of_N (DSL_STEPS (dtD_limits TGT))) with 1024.
    pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hb.
    rewrite Z.shiftl_mul_pow2 by lia.
    assert (2 ^ (2 * ((c0 / 8) mod 4)) <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia).
    assert (0 < 2 ^ (2 * ((c0 / 8) mod 4))) by (apply Z.pow_pos_nonneg; lia).
    change (2 ^ 6) with 64 in *. lia.
  Qed.
  Lemma repeats_le : forall c0, Z.of_nat (Z.to_nat (1 + c0 mod 4)) <= 4.
  Proof. intros c0. pose proof (Z.mod_pos_bound c0 4 ltac:(lia)). rewrite Z2Nat.id by lia. lia. Qed.
  Lemma dspecT_at {X} (P : DS -> MokLogicSA.tassn) (m : MD X) Q :
    dspecT P m Q -> forall d, mspecT (P d) (m d) (fun r => Q (fst r) (snd r)).
  Proof. intros Hm d. exact (Hm d). Qed.
  Theorem target_run_T : forall bitmap config payload Xdrv kb c, 0 <= c ->
    (exists b j, Xdrv = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat) ->
    Forall (fun b => 0 <= b < 256) payload ->
    mspecT (fun s mo RNG A k => INV Xdrv s mo RNG A k /\ k + (c + 4 * (KSMAX_SA * 65536 + TEAR_KS)) <= kb /\ kb <= K_SEC)
           (target_runD afreeD psa_so set_so_psa TGT bitmap config payload)
           (fun _ s mo RNG A k => INV Xdrv s mo RNG A k /\ k + c <= kb /\ kb <= K_SEC).
    
  Proof.
    intros bitmap config payload Xdrv kb c Hc Hdrv Hp. unfold target_runD. cbv zeta.
    pose proof (repeats_le (nth 0 config 0)) as Hrep.
    assert (KS38 : KSMAX_SA = 38) by reflexivity. assert (TC : TEAR_KS = 66560) by reflexivity. assert (TT : TEAR_TK = 66560) by reflexivity.
    eapply MokLogicSA.mspecT_bind.
    - eapply MokLogicSA.mspecT_conseq;
        [apply (dspecT_at _ _ _ (run_repeats_T (Z.to_nat (1 + nth 0 config 0 mod 4)) 0 config payload _ _ _ 0 false Xdrv kb c 0 Hc (step_max_le _) Hp ltac:(rewrite TT; lia)))| |].
      + intros s mo RNG A k (HI & Hk1 & Hk2).
        split; [|apply SysOkD.spine_sysok_init]. split; [exists Xdrv; split; [| exact HI]|].
        * unfold MokLogicSA.dblocks. cbn [init_dstate fresh_dstate d_arena d_blocks map app]. rewrite app_nil_r. apply Permutation_refl.
        * split; [split; [split; [apply caps_fresh0; [exact Hdrv| exact Hp| lia]| split; reflexivity]| unfold TKB; cbn; lia]|].
          split; [rewrite KS38, TC in *; lia| exact Hk2].
      + intros x s mo RNG A k HB. exact HB.
    - intros [r d]. apply MokLogicSA.mspecT_ret. intros s mo RNG A k ((X & HX & HI) & ((HC & Hb & Ha) & _) & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)|]. split; [| split; assumption].
      eapply MokLogicSA.INV_perm; [exact OWNA_perm| | exact HI].
      unfold MokLogicSA.dblocks in HX. cbn [snd] in Ha, Hb, HX. rewrite Ha, Hb in HX. cbn [map app] in HX.
      rewrite app_nil_r in HX. exact HX.
  Qed.
End RunB.

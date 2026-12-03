(*                      (MokTopA driver walk, part 2, DEV                  ): target_runD at zlib_targetD over
   amallocD RESV / afreeD, on        's kit, MokLogicA r6 and          's concrete CAPS (MokCapsA r2).
   - teardown_T: the kind-ordered clears, then the 16-slot clear: every slot ends free, so CAPS gives d_blocks = [];
     teardown_Tt: the same with the tick bound kept (TK_teardown from        's D17b.ASU.MokA.MokTickKitA.TK_hclear);
   - release_T / summary_T: the arena blocks freed (AFREE_RULE), then "arena = NULL; live = 0" and the summary line;
   - rinit_T: fresh_dstate (CAPS from the empty blocks, the payload's bytes) and z_beginD's four scratch blocks (all
     primary: kinc 0);
   - rbody_T / run_repeats_T: one repeat from DB (c + 8 * 65536) (its step_max - budget <= 65536 frames), the tick bound
     growing by 64 x 65536; k repeats;
   - target_run_T: target_runD from INV Xdrv and k + (c + 4 * 8 * 65536) <= kb, to INV Xdrv and k + c <= kb (the tick
     bound over the run: 4 x 65536 x 64 < 2^31 from 0).
   Section hypotheses: the kit's IO_RULE / AMALLOC_RULE / REPLAY_RULE / OWNA_so, AFREE_RULE and OWNA_perm (MokLogicA's
   Replay ones), FL (       's MokCapsKitA.flaws_CAPS gives it from MokCapsA's laws), ARMS and TICKS (every arm's ARM_T
   8 and TICK_T). zalloc_G is the kit's zalloc_DB with a second frame that only the arena push must keep (step_max /
   budget are not vmeq-stable). r2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokTickA MokTickKitA MokRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD RSimD ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Keeps.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RunB.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Variable LOGOK : list (aptr * Z) -> dstate aptr zt zobj -> list ZHooksD.zev -> Prop.
  Variables (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z).

  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Notation mspecT := (D17b.ASU.MokA.MokLogicA.mspecT NMAX).
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation KILLD := (z_killD (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)).
  #[local] Notation TGT := (zlib_targetD DMAL psa_so set_so_psa ZSTEP (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)
                               zser_def zser_inf).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFR : D17b.ASU.MokA.MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Hypothesis ARMS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP k.
  Hypothesis TICKS : forall k, (k < 28)%N -> D17b.ASU.MokA.MokLogicA.TICK_T ZSTEP k.

  Ltac vmeq_tac := unfold D17b.ASU.MokA.MokPrimA.vmeq; repeat split; reflexivity.

  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_acct. exact HB. Qed.
  Lemma DB_weak : forall Xdrv kb c c' F d s mo RNG A k, c' <= c -> DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F d s mo RNG A k.
  Proof. intros Xdrv kb c c' F d s mo RNG A k Hc HB. eapply D17b.ASU.MokA.MokPrimA.DB_weak; [exact Hc| exact HB]. Qed.
  Lemma INV_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k HI. eapply D17b.ASU.MokA.MokLogicA.INV_acct. exact HI. Qed.
  Lemma CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. destruct (FL Xdrv) as [Hv _ _ _ _ _]. exact Hv. Qed.

  Lemma VMP_at {X} (m : MD X) F Xdrv kb c : VMP m -> D17b.ASU.MokA.MokPrimA.vstable F ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros Hm HF. exact (Hm Xdrv kb c F HF). Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** list facts: slots, repeatN *)
  Lemma Forall_nthN : forall {A} (P : A -> Prop) l i dflt, Forall P l -> P dflt -> P (nthN i l dflt).
  Proof.
    intros A P l. induction l as [|x t IH]; intros i dflt HF Hd; cbn [nthN]; [exact Hd|].
    inversion HF as [|? ? Hx Ht]; subst. destruct (i =? 0)%N; [exact Hx| apply IH; assumption].
  Qed.

  Definition noblk (e : handle zobj) : Prop := LibInvD.obj_blks (h_p e) = [].

  Lemma noblk_set : forall l i v j, noblk v -> noblk (nthN j l h_empty) -> noblk (nthN j (set_nthN i l v) h_empty).
  Proof.
    induction l as [|x t IH]; intros i v j Hv Hj; cbn [set_nthN]; [exact Hj|].
    revert Hj. cbn [nthN]. destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; intros Hj;
      first [exact Hv| exact Hj| apply IH; assumption].
  Qed.

  Lemma slots_nil : forall h, (forall j, (j < N.of_nat (length h))%N -> noblk (nthN j h h_empty)) ->
    LibInvD.slots_blks h = [].
  Proof.
    induction h as [|e t IH]; intros Hj; [reflexivity|].
    unfold LibInvD.slots_blks in *. cbn [flat_map].
    assert (E0 : noblk e).
    { specialize (Hj 0%N). cbn [nthN N.eqb] in Hj. apply Hj. cbn [length]. lia. }
    unfold noblk in E0. rewrite E0. cbn [app]. apply IH. intros j Hjl.
    specialize (Hj (N.succ j)). cbn [nthN] in Hj.
    replace ((N.succ j =? 0)%N) with false in Hj by (symmetry; apply N.eqb_neq; lia).
    rewrite N.pred_succ in Hj. apply Hj. cbn [length]. lia.
  Qed.

  Lemma slots_nil_F : forall h, Forall noblk h -> LibInvD.slots_blks h = [].
  Proof.
    intros h HF. induction HF as [|e t He Ht IH]; [reflexivity|].
    unfold LibInvD.slots_blks in *. cbn [flat_map]. unfold noblk in He. rewrite He, IH. reflexivity.
  Qed.

  Lemma Forall_repeatN_aux : forall (P : handle zobj -> Prop) k acc, P h_empty -> Forall P acc ->
    Forall P (repeatN_aux k h_empty acc).
  Proof. intros P k; induction k as [|k IH]; intros acc Hp Ha; cbn [repeatN_aux]; [exact Ha| apply IH; [exact Hp| constructor; assumption]]. Qed.
  Lemma Forall_repeatN : forall (P : handle zobj -> Prop) n, P h_empty -> Forall P (repeatN n h_empty).
  Proof. intros P n Hp. unfold repeatN. apply Forall_repeatN_aux; [exact Hp| constructor]. Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** CAPS at the VM's resets: the summary's arena reset, a repeat's fresh state (its blocks empty) *)
  Lemma caps_reset : forall Xdrv d, CAPS Xdrv d -> CAPS Xdrv (sd_live (sd_arena d []) 0).
  Proof.
    intros Xdrv d C. destruct C as [S O Sz I Pg By Hh Ar Dv].
    constructor; cbn [d_blocks d_h d_arena d_live d_alloc_n d_prog sd_arena sd_live]; try assumption.
    split; [constructor| split; [reflexivity| lia]].
  Qed.

  (** r1 (MokCapsA r2): the fresh state's program is the payload (bytes), its counter is the old one (not negative) *)
  Lemma caps_fresh0 : forall Xdrv config payload repeats terse sm out sched an ac t,
    (exists b j, Xdrv = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat) ->
    Forall (fun b => 0 <= b < 256) payload -> 0 <= an ->
    CAPS Xdrv (fresh_dstate TGT config payload repeats terse sm out sched an ac [] t).
  Proof.
    intros Xdrv config payload repeats terse sm out sched an ac t Hdrv Hp Han. unfold D17b.ASU.MokA.MokCapsA.CAPS.
    constructor; unfold fresh_dstate; cbn [d_blocks d_h d_arena d_live d_alloc_n d_prog map].
    - rewrite slots_nil_F; [constructor| apply Forall_repeatN; reflexivity].
    - unfold RSimD.OKH. apply Forall_repeatN. exact I.
    - constructor.
    - split; [constructor| split; [constructor| exact Han]].
    - exact Hp.
    - apply Forall_repeatN. exact ArmSpec.hbytes_ok_empty.
    - split; [reflexivity| apply Forall_repeatN; intros _; reflexivity].
    - split; [constructor| split; [reflexivity| lia]].
    - exact Hdrv.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** frames over CAPS: a second fact kept by every slot / arena / replay change the kit's atoms make *)
  Lemma flaws_conj : forall Xdrv F (G : DS -> Prop), flaws Xdrv F -> D17b.ASU.MokA.MokPrimA.vstable G ->
    (forall n p d, G d -> G (D17b.ASU.MokA.MokPrimA.zpush Lz n p d)) ->
    (forall d i e, G d -> D17b.ASU.MokA.MokPrimA.libp (h_p e) = false -> G (sd_h d (set_nthN i (d_h d) e))) ->
    (forall d log ps t, G d -> G (D17b.ASU.MokA.MokPrimA.rplay d log ps t)) ->
    flaws Xdrv (fun d => F d /\ G d).
  Proof.
    intros Xdrv F G HF HGv HGz HGs HGr. destruct HF as [Fv Fa Fc Fp Fkd Fki]. constructor.
    - intros d d' [H1 H2] Hv. split; [exact (Fv _ _ H1 Hv)| exact (HGv _ _ H2 Hv)].
    - intros n p d X [H1 H2] HX Hn Hl. destruct (Fa n p d X H1 HX Hn Hl) as [HR HF'].
      split; [exact HR| split; [exact HF'| exact (HGz _ _ _ H2)]].
    - intros d i [H1 H2] Hl. split; [exact (Fc d i H1 Hl)| exact (HGs d i h_empty H2 eq_refl)].
    - intros d i e [H1 H2] Hk Hl He Hb. split; [exact (Fp d i e H1 Hk Hl He Hb)| exact (HGs d i e H2 Hl)].
    - intros d i z ds a g [H1 H2] Hp Hr. destruct (Fkd d i z ds a g H1 Hp Hr) as [HL HF'].
      split; [exact HL|]. intros ps Hlen. split; [exact (HF' ps Hlen)| apply HGr; exact (HGs d i h_empty H2 eq_refl)].
    - intros d i z st a g [H1 H2] Hp Hr. destruct (Fki d i z st a g H1 Hp Hr) as [HL HF'].
      split; [exact HL|]. intros ps Hlen. split; [exact (HF' ps Hlen)| apply HGr; exact (HGs d i h_empty H2 eq_refl)].
  Qed.

  (** slots below i hold no library block *)
  Definition GC (i : N) (d : DS) : Prop := forall j, (j < i)%N -> noblk (nthN j (d_h d) h_empty).
  Definition FC (Xdrv : list (aptr * Z)) (i : N) (d : DS) : Prop := CAPS Xdrv d /\ GC i d.

  Lemma GC_vm : forall i, D17b.ASU.MokA.MokPrimA.vstable (GC i).
  Proof. intros i d d' HG (_ & _ & _ & Hh & _) j Hj. rewrite Hh. exact (HG j Hj). Qed.

  Lemma GC_set : forall i d k e, GC i d -> D17b.ASU.MokA.MokPrimA.libp (h_p e) = false -> GC i (sd_h d (set_nthN k (d_h d) e)).
  Proof.
    intros i d k e HG Hl j Hj. cbn [d_h sd_h]. apply noblk_set; [| exact (HG j Hj)].
    unfold noblk. destruct (h_p e) as [[bs|bs|z ds|z st]|]; cbn in Hl |- *; try reflexivity; discriminate Hl.
  Qed.

  Lemma flaws_FC : forall Xdrv i, flaws Xdrv (FC Xdrv i).
  Proof.
    intros Xdrv i. unfold FC. apply flaws_conj; [exact (FL Xdrv)| apply GC_vm| | |].
    - intros n p d HG. exact HG.
    - intros d k e HG Hl. exact (GC_set i d k e HG Hl).
    - intros d log ps t HG. exact HG.
  Qed.
  Lemma FC_vm : forall Xdrv i, D17b.ASU.MokA.MokPrimA.vstable (FC Xdrv i).
  Proof. intros Xdrv i. destruct (flaws_FC Xdrv i) as [Hv _ _ _ _ _]. exact Hv. Qed.

  Lemma GC_succ : forall Xdrv i d, CAPS Xdrv d -> GC i d -> h_kind (nthN i (d_h d) h_empty) = 0 -> GC (N.succ i) d.
  Proof.
    intros Xdrv i d C HG Hk j Hj. destruct (N.lt_ge_cases j i) as [Hl|Hge]; [exact (HG j Hl)|].
    assert (j = i) as -> by lia.
    destruct C as [_ _ _ _ _ _ [_ HF] _ _].
    pose proof (Forall_nthN _ (d_h d) i h_empty HF (fun _ => eq_refl)) as E. cbv beta in E.
    unfold noblk. rewrite (E Hk). reflexivity.
  Qed.

  Lemma GC_blocks : forall Xdrv d, CAPS Xdrv d -> GC 16 d -> d_blocks d = [].
  Proof.
    intros Xdrv d C HG. destruct C as [S _ _ _ _ _ [H16 _] _ _].
    assert (E : LibInvD.slots_blks (d_h d) = []).
    { apply slots_nil. rewrite H16. exact HG. }
    rewrite E in S. cbn [app] in S. apply Permutation_sym, Permutation_nil in S. apply map_eq_nil in S. exact S.
  Qed.

  (** the frames after the clears, after the arena reset *)
  Definition FT (Xdrv : list (aptr * Z)) (d : DS) : Prop := CAPS Xdrv d /\ d_blocks d = [].
  Definition FE (Xdrv : list (aptr * Z)) (d : DS) : Prop := CAPS Xdrv d /\ d_blocks d = [] /\ d_arena d = [].
  Lemma FT_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (FT Xdrv).
  Proof.
    intros Xdrv d d' [HC Hb] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (_ & _ & Hb' & _). rewrite Hb'. exact Hb.
  Qed.
  Lemma FE_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (FE Xdrv).
  Proof.
    intros Xdrv d d' (HC & Hb & Ha) Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (Ha' & _ & Hb' & _). rewrite Hb', Ha'. split; assumption.
  Qed.

  (** r1: the tick counter's bound t (r6's headroom), on top of a frame *)
  Definition TKB (t : Z) (d : DS) : Prop := 0 <= d_alloc_n d <= t.
  Lemma TKB_vm : forall t, D17b.ASU.MokA.MokPrimA.vstable (TKB t).
  Proof. intros t d d' Ht (_ & _ & _ & _ & Hn & _). unfold TKB in *. rewrite Hn. exact Ht. Qed.
  #[local] Notation FCt := (D17b.ASU.MokA.MokRunA.FCt CAPS).
  Definition FTt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := FT Xdrv d /\ TKB t d.
  Definition FEt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := FE Xdrv d /\ TKB t d.
  Lemma FTt_vm : forall Xdrv t, D17b.ASU.MokA.MokPrimA.vstable (FTt Xdrv t).
  Proof. intros Xdrv t. exact (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (FT_vm Xdrv) (TKB_vm t)). Qed.
  Lemma FEt_vm : forall Xdrv t, D17b.ASU.MokA.MokPrimA.vstable (FEt Xdrv t).
  Proof. intros Xdrv t. exact (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (FE_vm Xdrv) (TKB_vm t)). Qed.
  Lemma FCt_vm : forall Xdrv t, D17b.ASU.MokA.MokPrimA.vstable (FCt Xdrv t).
  Proof.
    intros Xdrv t d d' [HC Ht] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct Hv as (_ & _ & _ & _ & Hn & _). rewrite Hn. exact Ht.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** steps that keep DB at the frame CAPS Xdrv *)
  Definition KP {X} (m : MD X) : Prop :=
    forall Xdrv kb c, 0 <= c -> dspecT (DB Xdrv kb c (CAPS Xdrv)) m (fun _ => DB Xdrv kb c (CAPS Xdrv)).
  Lemma KP_vmp {X} (m : MD X) : VMP m -> KP m.
  Proof. intros Hm Xdrv kb c Hc. exact (Hm Xdrv kb c _ (CAPS_vm Xdrv)). Qed.
  Lemma KP_bind {X Y} (m : MD X) (f : X -> MD Y) : KP m -> (forall x, KP (f x)) -> KP (bindD m f).
  Proof.
    intros Hm Hf Xdrv kb c Hc. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (Hm Xdrv kb c Hc)| intros x; exact (Hf x Xdrv kb c Hc)].
  Qed.
  Lemma KP_mrep_aux : forall {A} k i (f : N -> MD A) acc, (forall i, KP (f i)) -> KP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux k i f acc).
  Proof.
    intros A k; induction k as [|k IH]; intros i f acc Hf; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux].
    - apply KP_vmp, D17b.ASU.MokA.MokPrimA.VMP_ret'.
    - apply KP_bind; [apply Hf| intros y; apply IH; exact Hf].
  Qed.
  Lemma KP_hclear : forall slot, KP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD slot).
  Proof. intros slot Xdrv kb c Hc. eapply D17b.ASU.MokA.MokPrimA.hclear_DB'; first [exact (FL Xdrv)| eassumption]. Qed.

  Lemma hclear_K : forall slot Xdrv kb c F d0, 0 <= c -> flaws Xdrv F ->
    dspecT (fun d s mo RNG A k => d = d0 /\ DB Xdrv kb c F d s mo RNG A k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD slot)
           (fun _ => DB Xdrv kb c (fun d' => F d' /\ h_kind (nthN slot (d_h d') h_empty) = 0)).
  Proof. intros slot Xdrv kb c F d0 Hc HF. eapply D17b.ASU.MokA.MokPrimA.hclear_DB; eassumption. Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** teardown: the kind-ordered clears keep CAPS; the 16-slot clear leaves every slot free, so no library block *)
  Lemma KP_clear_kinds : forall k, KP (clear_kinds_descD TGT k).
  Proof.
    induction k as [|k IH]; cbn [clear_kinds_descD]; [apply KP_vmp, D17b.ASU.MokA.MokPrimA.VMP_ret'|].
    apply KP_bind; [| intros u; exact IH].
    unfold clear_kindD. apply KP_bind; [| intros l; apply KP_vmp, D17b.ASU.MokA.MokPrimA.VMP_ret'].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. apply KP_mrep_aux. intros i. apply KP_bind; [apply KP_vmp, D17b.ASU.MokA.MokRunA.VMP_handle_at| intros e].
    lazymatch goal with |- KP (if ?b then _ else _) => destruct b end;
      [cbn [dtD_kill zlib_targetD]; apply KP_hclear| apply KP_vmp, D17b.ASU.MokA.MokPrimA.VMP_ret'].
  Qed.

  Lemma clear_all_aux : forall k i acc Xdrv kb c, 0 <= c ->
    dspecT (DB Xdrv kb c (FC Xdrv i)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux k i (fun i => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILLD i) acc)
           (fun _ => DB Xdrv kb c (FC Xdrv (i + N.of_nat k))).
  Proof.
    induction k as [|k IH]; intros i acc Xdrv kb c Hc; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (Q := fun _ => DB Xdrv kb c (FC Xdrv i));
        [apply VMP_at; [apply D17b.ASU.MokA.MokPrimA.VMP_ret'| apply FC_vm]| intros d s mo RNG A k HB; exact HB|].
      intros x d s mo RNG A k HB. replace (i + N.of_nat 0)%N with i by lia. exact HB.
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
      + apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0. apply (hclear_K i Xdrv kb c (FC Xdrv i) d0 Hc (flaws_FC Xdrv i)).
      + intros y. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (IH (N.succ i) (y :: acc) Xdrv kb c Hc)| |].
        * intros d s mo RNG A k0 (HD & ((HC & HG) & Hk0) & Hb).
          split; [exact HD| split; [split; [exact HC| exact (GC_succ Xdrv i d HC HG Hk0)]| exact Hb]].
        * intros x d s mo RNG A k0 HB. replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia. exact HB.
  Qed.

  Lemma teardown_T : forall Xdrv kb c, 0 <= c ->
    dspecT (DB Xdrv kb c (CAPS Xdrv)) (teardownD TGT) (fun _ => DB Xdrv kb c (FT Xdrv)).
  Proof.
    intros Xdrv kb c Hc. unfold teardownD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (KP_clear_kinds _ Xdrv kb c Hc)| intros u].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (FC Xdrv 16)).
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. cbn [dtD_kill zlib_targetD].
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (clear_all_aux _ 0 [] Xdrv kb c Hc)| |].
      + intros d s mo RNG A k (HD & HC & Hb). split; [exact HD| split; [split; [exact HC| intros j Hj; lia]| exact Hb]].
      + intros x d s mo RNG A k HB. exact HB.
    - intros l. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
      destruct HB as (HD & (HC & HG) & Hb). split; [exact HD| split; [split; [exact HC| exact (GC_blocks Xdrv d HC HG)]| exact Hb]].
  Qed.

  (** r1: the teardown keeps the tick counter:        's TK combinators (MokTickKitA: TK_hclear, the kills' destructors
      run frees only) *)
  Lemma TK_mrep_aux : forall {A} k i (f : N -> MD A) acc, (forall i, D17b.ASU.MokA.MokTickKitA.TK (f i) 0) ->
    D17b.ASU.MokA.MokTickKitA.TK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux k i f acc) 0.
  Proof.
    intros A k; induction k as [|k IH]; intros i f acc Hf; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]; [apply D17b.ASU.MokA.MokTickKitA.TK_ret'|].
    apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [apply Hf| intros y; apply IH; exact Hf].
  Qed.
  Lemma TK_clear_kinds : forall k, D17b.ASU.MokA.MokTickKitA.TK (clear_kinds_descD TGT k) 0.
  Proof.
    induction k as [|k IH]; cbn [clear_kinds_descD]; [apply D17b.ASU.MokA.MokTickKitA.TK_ret'|].
    apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [| intros u; exact IH].
    unfold clear_kindD. apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [| intros l; apply D17b.ASU.MokA.MokTickKitA.TK_ret'].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. apply TK_mrep_aux. intros i. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at.
    apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [apply D17b.ASU.MokA.MokTickKitA.TK_pure; intros d; reflexivity| intros e].
    lazymatch goal with |- D17b.ASU.MokA.MokTickKitA.TK (if ?b then _ else _) _ => destruct b end;
      [cbn [dtD_kill zlib_targetD]; apply (D17b.ASU.MokA.MokTickKitA.TK_hclear RESV)| apply D17b.ASU.MokA.MokTickKitA.TK_ret'].
  Qed.
  Lemma TK_teardown : D17b.ASU.MokA.MokTickKitA.TK (teardownD TGT) 0.
  Proof.
    unfold teardownD. apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [apply TK_clear_kinds| intros u].
    apply D17b.ASU.MokA.MokTickKitA.TK_bind0; [| intros l; apply D17b.ASU.MokA.MokTickKitA.TK_ret'].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. cbn [dtD_kill zlib_targetD]. apply TK_mrep_aux. intros i. apply (D17b.ASU.MokA.MokTickKitA.TK_hclear RESV).
  Qed.

  (** r1: with the tick bound, joined by        's D17b.ASU.MokA.MokTickA.dspecT_tall *)
  Lemma teardown_Tt : forall Xdrv kb c t, 0 <= c -> t < 2 ^ 31 ->
    dspecT (DB Xdrv kb c (FCt Xdrv t)) (teardownD TGT) (fun _ => DB Xdrv kb c (FTt Xdrv t)).
  Proof.
    intros Xdrv kb c t Hc Ht31. apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := fun d s mo RNG A k => TKB t d0 /\ (d = d0 /\
                                                (DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ TKB t d)));
      [| intros d s mo RNG A k (-> & HD & (HC & Ht) & H1 & H2);
         split; [exact Ht| split; [reflexivity| split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Ht]]]
       | intros x d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros Ht.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokTickA.dspecT_tall NMAX (teardownD TGT) (fun d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ TKB t d)
                (fun _ => DB Xdrv kb c (FT Xdrv))
                (fun d p => d_alloc_n d <= d_alloc_n (snd p) <= d_alloc_n d + 0))
      | intros d s mo RNG A k HP; exact HP |].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact (teardown_T Xdrv kb c Hc)| intros d s mo RNG A k [HB _]; exact HB| intros x d s mo RNG A k HB; exact HB].
    - intros d s mo RNG A k (_ & Hd). unfold TKB in Hd. apply TK_teardown; lia.
    - intros x d s mo RNG A k ((HD & Hf & H1 & H2) & Hn). cbn [snd] in Hn.
      split; [exact HD| split; [split; [exact Hf| unfold TKB in Ht |- *; lia]| split; assumption]].
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** the arena release (AFREE_RULE per block, newest first) and the summary *)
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
    - apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [(X & HX & HI) HR].
      split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists X; split; [exact HX| exact HI]| exact HR]].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [| intros u; apply IH].
      eapply D17b.ASU.MokA.MokLogicA.dspecT_liftP with
        (Pm := fun d s mo RNG A k => INV ((p, n) :: Xdrv ++ bs ++ B) s mo RNG A k /\ R d k)
        (Qm := fun d (u : unit) s mo RNG A k => INV (Xdrv ++ bs ++ B) s mo RNG A k /\ R d k).
      + intros d. apply (afree_T (Xdrv ++ bs ++ B) p n (R d)).
      + intros d s mo RNG A k [(X & HX & HI) HR]. split; [| exact HR].
        eapply D17b.ASU.MokA.MokLogicA.INV_perm; [exact OWNA_perm| | exact HI].
        eapply perm_trans; [exact HX|]. cbn [app]. apply Permutation_sym, Permutation_middle.
      + intros d u s mo RNG A k [HI HR].
        split; [exact (INV_acct _ _ _ _ _ _ HI)| split; [exists (Xdrv ++ bs ++ B); split; [apply Permutation_refl| exact HI]| exact HR]].
  Qed.

  (** DB with the arena blocks gone from the owned set (the arena field itself is reset by the summary) *)
  Definition RA (Xdrv : list (aptr * Z)) (kb c : Z) (F : DS -> Prop) : DS -> D17b.ASU.MokA.MokLogicA.tassn := fun d s mo RNG A k =>
    (exists X, Permutation X (Xdrv ++ map snd (d_blocks d)) /\ INV X s mo RNG A k) /\ F d /\ k + c <= kb /\ kb <= K_SEC.

  Lemma release_T : forall Xdrv kb c F,
    dspecT (DB Xdrv kb c F) (arena_releaseD afreeD) (fun _ => RA Xdrv kb c F).
  Proof.
    intros Xdrv kb c F. unfold arena_releaseD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k => d = d0 /\ DB Xdrv kb c F d s mo RNG A k).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]]. }
    intros d0. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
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
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (FEt Xdrv t)).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k ((X & HX & HI) & ((HC & Hb) & Ht) & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)|].
      split; [exists X; split; [exact HX| exact HI]|].
      split; [split; [split; [apply caps_reset; exact HC| split; [exact Hb| reflexivity]]| exact Ht]| split; assumption]. }
    intros u. apply VMP_at; [| apply FEt_vm].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.emit_raw.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_modify'; intros d'; vmeq_tac| intros u'].
    eapply D17b.ASU.MokA.MokPrimA.VMP_emit; eassumption.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** the unreached scan: VM-private *)
  Lemma VMP_unreached_step : VMP (unreached_stepD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)).
  Proof.
    unfold unreached_stepD. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokRunA.VMP_frame_hdr| intros raw].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d]. cbv zeta.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_modify'; intros d'; vmeq_tac| intros u]. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.

  Lemma VMP_unreached_loop : forall fuel n, VMP (unreached_loopD (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) fuel n).
  Proof.
    induction fuel as [|f IH]; intros n; cbn [unreached_loopD];
      (apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d]);
      (lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [| apply D17b.ASU.MokA.MokPrimA.VMP_ret']).
    - intros Xdrv kb c F HF. apply D17b.ASU.MokA.MokLogicA.dspecT_unr. intros d' s mo RNG A k HB. exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply VMP_unreached_step| intros hit]. apply IH.
  Qed.

  Lemma VMP_unreached : VMP (dsl_unreachedD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_unreachedD. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d].
    lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [apply D17b.ASU.MokA.MokPrimA.VMP_ret'|].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply VMP_unreached_loop| intros n].
    lazymatch goal with |- VMP (if ?b then _ else _) => destruct b end; [apply D17b.ASU.MokA.MokPrimA.VMP_ret'|].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_modify'; intros d'; vmeq_tac| intros u].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d'].
    eapply D17b.ASU.MokA.MokRunA.VMP_vnote0; eassumption.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** the repeat's re-initialisation: dsl_zalloc with a frame the arena push keeps *)
  Lemma zalloc_G : forall n Xdrv kb c F (G : DS -> Prop), 0 <= c -> flaws Xdrv F ->
    (forall p d, G d -> G (D17b.ASU.MokA.MokPrimA.zpush Lz n p d)) ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d s mo RNG A k /\ G d)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) DMAL Lz n)
           (fun _ d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ G d).
  Proof.
    intros n Xdrv kb c F G Hc HF HG. destruct HF as [Fv Fa Fc Fp Fkd Fki].
    pose proof (D17b.ASU.MokA.MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))) as Hki.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply D17b.ASU.MokA.MokPrimA.dspecT_false; intros d s mo RNG A k ((_ & _ & _ & H2) & _); lia].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k =>
      G d0 /\ (d = d0 /\ DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k [HB Hg].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact Hg| split; [reflexivity| exact HB]]]. }
    intros d0. apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros Hg0. cbv beta.
    destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [eapply DB_weak; [|exact HB]; lia| exact Hg0]. }
    cbv zeta.
    destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2.
    { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. split; [eapply DB_weak; [|exact HB]; lia| exact Hg0]. }
    apply N.ltb_ge in E1. apply N.ltb_ge in E2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (D17b.ASU.MokA.MokPrimA.zpush Lz n p d0) s mo RNG A k).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_liftP with
        (Pm := fun d s mo RNG A k =>
                 d = d0 /\ DB Xdrv kb (c + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n))) F d0 s mo RNG A k)
        (Qm := fun d r s mo RNG A k => d = d0 /\ exists p, r = Some p /\ DB Xdrv kb c F (D17b.ASU.MokA.MokPrimA.zpush Lz n p d0) s mo RNG A k).
      + intros d s mo RNG A k [-> ((X & HX & HI) & Hf & Hk1 & Hk2)].
        destruct (Fa n 0%N d0 X Hf HX E1 E2) as [HR _].
        pose proof (AMR X (Z.of_N (DSL_ARENA_HDR Lz + n)) (kb - c) (psa_so s) HR s mo RNG A k) as HA.
        eapply tsafeQ_epost_mono; [apply HA; split; [exact HI| split; [reflexivity| split; lia]]|].
        intros p RNG' A' mo' _ (k' & Hk & p0 & Hp & HI' & Hk' & Hso). exists k'. split; [exact Hk|].
        split; [reflexivity|]. exists p0. split; [exact Hp|].
        destruct (Fa n p0 d0 X Hf HX E1 E2) as [_ Hf'].
        split; [| split; [exact Hf'| split; lia]].
        exists ((p0, Z.of_N (DSL_ARENA_HDR Lz + n)) :: X). split; [| exact HI'].
        unfold D17b.ASU.MokA.MokLogicA.dblocks in HX |- *. unfold D17b.ASU.MokA.MokPrimA.zpush. cbn [d_arena d_blocks sd_arena_calls sd_live sd_arena].
        apply Permutation_cons_app. exact HX.
      + intros d s mo RNG A k H0. exact H0.
      + intros d r s mo RNG A k [Hd Hq]. split; [|split; [exact Hd| exact Hq]].
        destruct Hq as (p & _ & HB). exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB).
    - intros r. destruct r as [p|].
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\ G d).
        * apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [-> (p1 & Hp & HB)]. injection Hp as <-.
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact HB| exact (HG p d0 Hg0)]].
        * intros u. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB Hg].
          split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; assumption].
      + apply D17b.ASU.MokA.MokLogicA.dspecT_unr. intros d s mo RNG A k [_ (p1 & Hp & _)]. discriminate.
  Qed.

  Lemma zalloc_sc : forall n Xdrv kb c (G : DS -> Prop), 0 <= c -> D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + n)) = 0 ->
    (forall p d, G d -> G (D17b.ASU.MokA.MokPrimA.zpush Lz n p d)) ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) DMAL Lz n)
           (fun _ d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d).
  Proof.
    intros n Xdrv kb c G Hc Hk HG. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (zalloc_G n Xdrv kb c (CAPS Xdrv) G Hc (FL Xdrv) HG)| |].
    - intros d s mo RNG A k [HB Hg]. rewrite Hk, Z.add_0_r. split; assumption.
    - intros x d s mo RNG A k H0. exact H0.
  Qed.

  (** r1: the payload is bytes (CAPS r2's cp_prog at fresh_dstate); the tick bound t is kept *)
  Lemma rinit_T : forall config payload repeats terse sm Xdrv kb c t, 0 <= c -> Forall (fun b => 0 <= b < 256) payload ->
    dspecT (DB Xdrv kb c (FEt Xdrv t)) (rinitD TGT config payload repeats terse sm)
           (fun _ d s mo RNG A k => DB Xdrv kb c (FCt Xdrv t) d s mo RNG A k /\ d_step_max d = sm /\ d_budget d = 0).
  Proof.
    intros config payload repeats terse sm Xdrv kb c t Hc Hp. unfold rinitD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k => d = d0 /\ DB Xdrv kb c (FEt Xdrv t) d s mo RNG A k).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k HB.
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]]. }
    intros d0.
    set (G := fun d : DS => (d_step_max d = sm /\ d_budget d = 0) /\ TKB t d).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ d s mo RNG A k => DB Xdrv kb c (CAPS Xdrv) d s mo RNG A k /\ G d).
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [-> HB].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|]. destruct HB as (HD & ((HC & Hb & Ha) & Ht) & Hk1 & Hk2).
      split; [| split; [split; reflexivity| exact Ht]].
      split; [eapply D17b.ASU.MokA.MokPrimA.DINV_blocks; [exact HD| cbn [fresh_dstate d_arena]; rewrite Ha; reflexivity| reflexivity]|].
      split; [| split; assumption].
      rewrite Hb. apply caps_fresh0; [exact (D17b.ASU.MokA.MokCapsA.cp_drv _ _ _ HC)| exact Hp| exact (proj1 Ht)]. }
    intros u. cbn [dtD_begin zlib_targetD]. unfold z_beginD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (zalloc_sc SC_IN Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros a.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (zalloc_sc SC_OUT Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros b.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (zalloc_sc SC_DICT Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros c'.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (zalloc_sc SC_WIN Xdrv kb c G Hc); [vm_compute; reflexivity| intros p d Hg; exact Hg]|].
    intros w. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply D17b.ASU.MokA.MokLogicA.dspecT_modify. intros d s mo RNG A k [HB (Hg & Ht)].
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
    destruct HB as (HD & HC & H1 & H2).
    assert (HB2 : DB Xdrv kb c (FCt Xdrv t) d s mo RNG A k)
      by (split; [exact HD| split; [split; [exact HC| exact Ht]| split; assumption]]).
    split; [| exact Hg].
    eapply D17b.ASU.MokA.MokPrimA.DB_vm; [exact (FCt_vm Xdrv t)| exact HB2| vmeq_tac].
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** one repeat's body, k repeats; r1: the tick bound grows by 64 a frame *)
  Lemma rbody_T : forall rep Xdrv kb c t, 0 <= c -> t + 64 * 65536 < 2 ^ 31 ->
    dspecT (fun d s mo RNG A k => DB Xdrv kb (c + 8 * 65536) (FCt Xdrv t) d s mo RNG A k
                                  /\ 0 <= d_step_max d - d_budget d <= 65536)
           (rbodyD afreeD psa_so set_so_psa TGT rep) (fun _ => DB Xdrv kb c (FEt Xdrv (t + 64 * 65536))).
  Proof.
    intros rep Xdrv kb c t Hc Ht.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| apply D17b.ASU.MokA.MokPrimA.dspecT_false; intros d s mo RNG A k ((_ & _ & _ & H2) & _); lia].
    unfold rbodyD.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun d0 d s mo RNG A k =>
      (0 <= d_step_max d0 - d_budget d0 <= 65536) /\ DB Xdrv kb (c + 8 * 65536) (FCt Xdrv t) d s mo RNG A k).
    { apply D17b.ASU.MokA.MokLogicA.dspecT_get. intros d s mo RNG A k [HB Hs].
      split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| split; [exact Hs| exact HB]]. }
    intros d0. apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros Hs.
    set (T1 := t + 64 * 65536).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (FCt Xdrv T1)).
    { pose proof (Z2Nat.id (d_step_max d0 - d_budget d0) ltac:(lia)) as Ef.
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [apply (D17b.ASU.MokA.MokRunA.run_frames_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS zser_def zser_inf IOR OWNA_so
                  CAPS_vm ARMS TICKS (Z.to_nat (d_step_max d0 - d_budget d0)) Xdrv kb
                  (c + 8 * 65536 - 8 * Z.of_nat (Z.to_nat (d_step_max d0 - d_budget d0))) t); [lia| exact Hkb| lia]| |].
      - intros d s mo RNG A k HB.
        replace (c + 8 * 65536 - 8 * Z.of_nat (Z.to_nat (d_step_max d0 - d_budget d0))
                 + 8 * Z.of_nat (Z.to_nat (d_step_max d0 - d_budget d0))) with (c + 8 * 65536) by lia.
        exact HB.
      - intros x d s mo RNG A k (HD & (HC & Hn) & H1 & H2).
        split; [exact HD| split; [split; [exact HC| subst T1; lia]| split; lia]]. }
    intros u.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (VMP_at _ (FCt Xdrv T1) Xdrv kb c VMP_unreached (FCt_vm Xdrv T1))| intros u1].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (teardown_Tt Xdrv kb c T1 Hc ltac:(subst T1; lia))| intros u2].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply VMP_at; [| apply FTt_vm]. cbn [dtD_end zlib_targetD]. unfold z_endD. apply D17b.ASU.MokA.MokPrimA.VMP_tput. }
    intros u3.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (release_T Xdrv kb c (FTt Xdrv T1))| intros u4].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (summary_T rep Xdrv kb c T1)| intros u5].
    apply VMP_at; [| apply FEt_vm].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_get| intros d1]. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.

  Lemma run_repeats_T : forall k rep config payload repeats terse sm status af Xdrv kb c t,
    0 <= c -> 0 <= sm <= 65536 -> Forall (fun b => 0 <= b < 256) payload ->
    t + Z.of_nat k * (64 * 65536) < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + Z.of_nat k * (8 * 65536)) (FEt Xdrv t))
           (run_repeatsD afreeD psa_so set_so_psa TGT k rep config payload repeats terse sm status af)
           (fun _ => DB Xdrv kb c (FEt Xdrv (t + Z.of_nat k * (64 * 65536)))).
  Proof.
    induction k as [|k IH]; intros rep config payload repeats terse sm status af Xdrv kb c t Hc Hsm Hp Ht;
      cbn [run_repeatsD].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (VMP_at _ (FEt Xdrv t) Xdrv kb c); [apply D17b.ASU.MokA.MokPrimA.VMP_ret'| apply FEt_vm]| |].
      + intros d s mo RNG A k HB. eapply DB_weak; [| exact HB]. lia.
      + intros x d s mo RNG A k HB. replace (t + Z.of_nat 0 * (64 * 65536)) with t by lia. exact HB.
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
      { apply (rinit_T config payload repeats terse sm Xdrv kb (c + Z.of_nat (S k) * (8 * 65536)) t); [lia| exact Hp]. }
      intros u. eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
      { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (rbody_T rep Xdrv kb (c + Z.of_nat k * (8 * 65536)) t); [lia| lia]| |].
        - intros d s mo RNG A k0 (HB & Hs & Hb). split.
          + eapply DB_weak; [| exact HB]. rewrite Nat2Z.inj_succ. lia.
          + rewrite Hs, Hb. lia.
        - intros x d s mo RNG A k0 HB. exact HB. }
      intros fs. destruct fs as [failed saw].
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (IH _ config payload repeats terse sm _ _ Xdrv kb c (t + 64 * 65536)); [exact Hc| exact Hsm| exact Hp| lia]| |].
      + intros d s mo RNG A k0 HB. exact HB.
      + intros x d s mo RNG A k0 HB. rewrite Nat2Z.inj_succ.
        replace (t + Z.succ (Z.of_nat k) * (64 * 65536)) with (t + 64 * 65536 + Z.of_nat k * (64 * 65536)) by lia. exact HB.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** target_runD *)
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

  Lemma dspecT_at {X} (P : DS -> D17b.ASU.MokA.MokLogicA.tassn) (m : MD X) Q :
    dspecT P m Q -> forall d, mspecT (P d) (m d) (fun r => Q (fst r) (snd r)).
  Proof. intros Hm d. exact (Hm d). Qed.

  Theorem target_run_T : forall bitmap config payload Xdrv kb c, 0 <= c ->
    (exists b j, Xdrv = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat) ->
    Forall (fun b => 0 <= b < 256) payload ->
    mspecT (fun s mo RNG A k => INV Xdrv s mo RNG A k /\ k + (c + 4 * (8 * 65536)) <= kb /\ kb <= K_SEC)
           (target_runD afreeD psa_so set_so_psa TGT bitmap config payload)
           (fun _ s mo RNG A k => INV Xdrv s mo RNG A k /\ k + c <= kb /\ kb <= K_SEC).
  Proof.
    intros bitmap config payload Xdrv kb c Hc Hdrv Hp. unfold target_runD. cbv zeta.
    pose proof (repeats_le (nth 0 config 0)) as Hrep.
    eapply D17b.ASU.MokA.MokLogicA.mspecT_bind.
    - eapply D17b.ASU.MokA.MokLogicA.mspecT_conseq;
        [apply (dspecT_at _ _ _ (run_repeats_T (Z.to_nat (1 + nth 0 config 0 mod 4)) 0 config payload _ _ _ 0 false Xdrv kb c 0 Hc (step_max_le _) Hp ltac:(lia)))| |].
      + intros s mo RNG A k (HI & Hk1 & Hk2).
        split; [exists Xdrv; split; [| exact HI]|].
        * unfold D17b.ASU.MokA.MokLogicA.dblocks. cbn [init_dstate fresh_dstate d_arena d_blocks map app]. rewrite app_nil_r. apply Permutation_refl.
        * split; [split; [split; [apply caps_fresh0; [exact Hdrv| exact Hp| lia]| split; reflexivity]| unfold TKB; cbn; lia]|].
          split; [lia| exact Hk2].
      + intros x s mo RNG A k HB. exact HB.
    - intros [r d]. apply D17b.ASU.MokA.MokLogicA.mspecT_ret. intros s mo RNG A k ((X & HX & HI) & ((HC & Hb & Ha) & _) & Hk1 & Hk2).
      split; [exact (INV_acct _ _ _ _ _ _ HI)|]. split; [| split; assumption].
      eapply D17b.ASU.MokA.MokLogicA.INV_perm; [exact OWNA_perm| | exact HI].
      unfold D17b.ASU.MokA.MokLogicA.dblocks in HX. cbn [snd] in Ha, Hb, HX. rewrite Ha, Hb in HX. cbn [map app] in HX.
      rewrite app_nil_r in HX. exact HX.
  Qed.
End RunB.

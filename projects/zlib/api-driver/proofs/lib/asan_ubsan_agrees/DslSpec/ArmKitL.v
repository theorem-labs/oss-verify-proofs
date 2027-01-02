(* [comment removed for export]

 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts SpinePure LiveD SpineFactsL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** The graded frame of an arm's partial walk *)
(* ===================================================================== *)
Record mfL (k : Z) (d d' : DS) : Prop := mkMfL {
  mfL_prog : d_prog d' = d_prog d;  mfL_cfg : d_cfg d' = d_cfg d;  mfL_op_off : d_op_off d' = d_op_off d;  mfL_fe : d_fe d' = d_fe d;
  mfL_repeats : d_repeats d' = d_repeats d;  mfL_terse : d_terse d' = d_terse d;  mfL_step_max : d_step_max d' = d_step_max d;
  mfL_budget : d_budget d' = d_budget d;  mfL_steps : d_steps d' = d_steps d;  mfL_n_ok : d_n_ok d' = d_n_ok d;
  mfL_n_liberr : d_n_liberr d' = d_n_liberr d;  mfL_n_skip : d_n_skip d' = d_n_skip d;  mfL_saw : d_saw_liberr d' = d_saw_liberr d;
  mfL_last_rc : d_last_rc d' = d_last_rc d;  mfL_n_chk : d_n_chk d' = d_n_chk d;  mfL_n_fail : d_n_fail d' = d_n_fail d;
  mfL_failed : d_failed d' = d_failed d;  mfL_alloc_base : d_alloc_base d' = d_alloc_base d;  mfL_sched32 : d_sched32 d' = d_sched32 d;
  mfL_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k;   (* graded like the line count: an allocating entry point ticks the schedule (ZLiftKit) *)
  mfL_pc : d_pc d <= d_pc d' <= d_fe d;
  mfL_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  mfL_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  mfL_out : exists new, d_out d' = new ++ d_out d;
  mfL_arena : exists new, d_arena d' = new ++ d_arena d;
  mfL_arena_calls : (d_arena_calls d <= d_arena_calls d')%N }.

Lemma mfL_refl : forall k d, 0 <= k -> d_pc d <= d_fe d -> mfL k d d.
Proof. intros k d Hk Hpc. constructor; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mfL_trans : forall k1 k2 d d' d'', mfL k1 d d' -> mfL k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mfL (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B Hk1 Hk2. destruct A, B. constructor; try congruence; try lia.
  - destruct mfL_out0 as [n1 E1], mfL_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfL_arena0 as [n1 E1], mfL_arena1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Lemma mfL_mono : forall k k' d d', mfL k d d' -> k <= k' -> mfL k' d d'.
Proof. intros k k' d d' A Hk. destruct A; constructor; auto; lia. Qed.

Lemma mfL_arm_frame : forall k d d', mfL k d d' -> 239 * k <= ARM_OUT_MAX -> arm_frame d d'.
Proof. intros k d d' A Hk. unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hk. destruct A; constructor; auto; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX; lia. Qed.

Section Kit.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).

  (** the walk's post: invariants kept, graded frame from the arm's entry state *)
  Definition MPL (k : Z) (d0 : DS) (d' : DS) : Prop := dinv d' /\ libinv d' /\ mfL k d0 d'.
  #[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).

  Ltac libvm Hl := eapply (li_vm _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].

  Lemma bind_mf : forall {A B} (m : MDP A) (g : A -> MDP B) X k1 k2 (d0 : DS),
    dspecL (atQ X d0) m (ST X k1 d0) ->
    (forall a d1, MPL k1 d0 d1 -> dspecL (atQ X d1) (g a) (ST X k2 d1)) ->
    0 <= k1 -> 0 <= k2 ->
    dspecL (atQ X d0) (bindD m g) (ST X (k1 + k2) d0).
  Proof.
    intros A B m g X k1 k2 d0 Hm Hg Hk1 Hk2. eapply bind_stQ; [exact Hm|]. intros a d1 M1.
    eapply stQ_weaken; [apply Hg; exact M1|]. intros d (D2 & L2 & F2). destruct M1 as (D1 & L1 & F1).
    split; [exact D2|]. split; [exact L2|]. eapply mfL_trans; eauto.
  Qed.

  Lemma weaken_mf : forall {A} (m : MDP A) X k k' (d0 : DS),
    dspecL (atQ X d0) m (ST X k d0) -> k <= k' -> dspecL (atQ X d0) m (ST X k' d0).
  Proof. intros A m X k k' d0 Hm Hk. eapply stQ_weaken; [exact Hm|]. intros d (D & L & F). split; [exact D|]. split; [exact L|]. eapply mfL_mono; eauto. Qed.

  Lemma ret_mf : forall {A} (a : A) X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (ret a) (ST X 0 d0).
  Proof. intros A a X d0 Hd Hl Hpc. eapply resQ_stQ; [apply ret_Q|]. split; [exact Hd|]. split; [exact Hl| apply mfL_refl; lia]. Qed.

  (** dsl_u8 with its value: a byte *)
  Lemma dsl_u8_mfv : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_u8 PState bptr zt zobj) (stQv X (fun b d' => 0 <= b < 256 /\ MPL 0 d0 d')).
  Proof.
    intros X d0 Hd Hl Hpc. unfold dsl_u8. eapply resQ_stQv; [apply pure_Q; cbn [fst snd]; destruct (d_fe d0 <=? d_pc d0); reflexivity|].
    cbn [fst snd]. pose proof (di_wf _ Hd) as W.
    unfold stQv, MPL. destruct (Z.leb_spec (d_fe d0) (d_pc d0)) as [Hge|Hlt]; cbn [fst snd].
    - split; [lia|]. split; [exact Hd|]. split; [exact Hl| apply mfL_refl; lia].
    - split; [apply znth_range; exact (vw_prog _ W)|]. split; [| split; [libvm Hl|]].
      + destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.
  Lemma dsl_u8_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@dsl_u8 PState bptr zt zobj) (ST X 0 d0).
  Proof. intros X d0 Hd Hl Hpc. eapply dspecL_post; [apply dsl_u8_mfv; auto|]. intros a d s mo [[_ M] G]. split; [exact M| exact G]. Qed.

  Lemma MPL_pc : forall k d0 d, MPL k d0 d -> d_pc d <= d_fe d.
  Proof. intros k d0 d (_ & _ & F). destruct F. lia. Qed.

  Lemma dsl_u16_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@dsl_u16 PState bptr zt zobj) (ST X 0 d0).
  Proof.
    intros X d0 Hd Hl Hpc. unfold dsl_u16.
    eapply (bind_mf _ _ X 0 0); [apply dsl_u8_mf; auto| | lia| lia]. intros a d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply (bind_mf _ _ X 0 0); [apply dsl_u8_mf; auto| | lia| lia]. intros b d2 M2. pose proof (MPL_pc _ _ _ M2) as P2. destruct M2 as (D2 & L2 & F2).
    apply ret_mf; auto.
  Qed.

  Lemma dsl_choice_mf : forall X (d0 : DS) n, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@dsl_choice PState bptr zt zobj n) (ST X 0 d0).
  Proof.
    intros X d0 n Hd Hl Hpc. unfold dsl_choice.
    eapply (bind_mf _ _ X 0 0); [apply dsl_u8_mf; auto| | lia| lia]. intros b d1 (D1 & L1 & F1). apply ret_mf; auto. destruct F1; lia.
  Qed.
  (** ... with its value: below [n] (for n <> 0) *)
  Lemma dsl_choice_mfv : forall X (d0 : DS) n, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_choice PState bptr zt zobj n) (stQv X (fun c d' => (n <> 0%N -> (c < n)%N) /\ MPL 0 d0 d')).
  Proof.
    intros X d0 n Hd Hl Hpc. unfold dsl_choice.
    eapply (bind_stQ _ _ X _ (MPL 0 d0)); [apply dsl_u8_mf; auto|]. intros b d1 M1.
    eapply resQ_stQv; [apply ret_Q|]. split; [| exact M1].
    intros Hn. destruct (N.eqb_spec n 0) as [->|Hne]; [congruence|]. apply N.mod_upper_bound. exact Hne.
  Qed.

  Lemma dsl_flag_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@dsl_flag PState bptr zt zobj) (ST X 0 d0).
  Proof.
    intros X d0 Hd Hl Hpc. unfold dsl_flag. eapply bind_Q; [apply getD_Q|].
    eapply (bind_stQ _ _ X _ (fun d1 => MPL 0 d0 d1 /\ 1 <= d_nbits d1 <= 8)).
    - destruct (Z.eqb_spec (d_nbits d0) 0) as [E0|NE]; cbv iota.
      + eapply bind_stQv; [apply dsl_u8_mfv; auto|]. intros b d1 (Hb & D1 & L1 & F1).
        eapply resQ_stQ; [apply modify_Q; reflexivity|].
        split; [split; [| split; [libvm L1| eapply mfL_mono; [eapply (mfL_trans 0 0); [exact F1| | lia| lia]; destruct F1; constructor; cbn; auto; try lia; exists []; reflexivity| lia]]]| cbn; lia].
        destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + eapply resQ_stQ; [apply ret_Q|]. pose proof (vw_nbits _ (di_wf _ Hd)).
        split; [split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]| lia].
    - intros [] d1 ((D1 & L1 & F1) & Hnb). eapply resQ_stQ; [apply pure_Q; reflexivity|]. cbn [fst snd].
      pose proof (di_wf _ D1) as W1. pose proof (vw_bits _ W1) as HB.
      assert (HS : 0 <= Z.shiftr (d_bits d1) 1 < 256) by (rewrite Z.shiftr_div_pow2 by lia; change (2^1) with 2; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
      split; [| split; [libvm L1| eapply mfL_mono; [eapply (mfL_trans 0 0); [exact F1| | lia| lia]; destruct F1; constructor; cbn; auto; try lia; exists []; reflexivity| lia]]].
      destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  Qed.
  (** dsl_hget: a choice byte then a pure scan; the found entry (if any) is a table entry or the empty one *)
  Lemma dsl_hget_mfv : forall X (d0 : DS) kind, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_hget Lz kind)
           (stQv X (fun g d' => MPL 0 d0 d' /\ forall slot e, g = Some (slot, e) ->
                                0 <= h_n e < 2^64 /\ forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o))).
  Proof.
    intros X d0 kind Hd Hl Hpc. unfold dsl_hget.
    eapply bind_stQ; [apply dsl_choice_mf; auto|]. intros start d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply resQ_stQv; [apply pure_Q; cbn [fst snd]; destruct (hscan _ _ _ _ _ _); reflexivity|]. cbn [fst snd].
    assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64
                              /\ forall o, h_p (nthN slot (d_h d1) h_empty) = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
    { intros slot. rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| ->]; [| cbn; split; [lia| intros o E; discriminate E]].
      split; [exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin))|].
      intros o E. pose proof (proj1 (Forall_forall _ _) (di_bytes _ D1) _ Hin) as HB. unfold hbytes_ok in HB. rewrite E in HB.
      destruct o as [bs|bs|z ds|z st]; cbn; [apply HB; left; reflexivity| apply HB; right; reflexivity| constructor| constructor]. }
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. inversion E; subst. apply HE.
    - split; [split; [exact D1| split; [exact L1| exact F1]]|]. intros slot' e E. discriminate.
  Qed.

  (** dsl_dup: maybe one arena request; the copy's CONTENT is irrelevant here *)
  Lemma dsl_dup_mf : forall X (d0 : DS) p extra, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_dup raw_malloc Lz p extra) (ST X 0 d0).
  Proof.
    intros X d0 p extra Hd Hl Hpc. unfold dsl_dup.
    destruct (_ || _ || _)%bool; [apply ret_mf; auto|].
    eapply (bind_mf _ _ X 0 0); [| intros; apply ret_mf; [| | eapply MPL_pc; eassumption]; destruct H as (D & L & _); assumption| lia| lia].
    eapply (dsl_zalloc_stQ zstepD zkill_def zkill_inf libinv AM); [exact Hd| exact Hl|].
    intros d' Hd' [->|[q ->]].
    - split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]].
    - split; [exact Hd'|]. split; [eapply (libinv_zalloc_push zstepD zkill_def zkill_inf libinv AM); exact Hl|].
      unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
  Qed.

  (** ... with its value: the copy, if any, IS the bytes plus the zero padding *)
  Lemma dsl_dup_mfv : forall X (d0 : DS) p extra, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (dsl_dup raw_malloc Lz p extra)
           (stQv X (fun q d' => MPL 0 d0 d' /\ forall bs, q = Some bs -> bs = map byte_of p ++ repeatN extra 0)).
  Proof.
    intros X d0 p extra Hd Hl Hpc. unfold dsl_dup.
    destruct (_ || _ || _)%bool.
    { eapply resQ_stQv; [apply ret_Q|]. split; [split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]| intros bs E; discriminate E]. }
    eapply (bind_stQ _ _ X _ (MPL 0 d0)).
    - eapply (dsl_zalloc_stQ zstepD zkill_def zkill_inf libinv AM); [exact Hd| exact Hl|]. intros d' Hd' [->|[q ->]].
      + split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]].
      + split; [exact Hd'|]. split; [eapply (libinv_zalloc_push zstepD zkill_def zkill_inf libinv AM); exact Hl|].
        unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
    - intros ok d1 M1. eapply resQ_stQv; [apply ret_Q|]. split; [exact M1|]. intros bs E. destruct ok; [injection E as <-; reflexivity| discriminate E].
  Qed.

  Lemma dsl_fill_mfv : forall X (d0 : DS) n, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_fill PState bptr zt zobj n) (stQv X (fun bs d' => (Forall (fun b => 0 <= b < 256) bs /\ length bs = N.to_nat n) /\ MPL 0 d0 d')).
  Proof.
    intros X d0 n Hd Hl Hpc. unfold dsl_fill.
    eapply resQ_stQv; [apply pure_Q; cbn [fst snd]; destruct (fill_bytes _ _ _); reflexivity|]. cbv beta.
    pose proof (fill_bytes_rng (N.to_nat n) (d_rng d0) [] (vw_rng _ (di_wf _ Hd))) as HR.
    pose proof (fill_bytes_ok (N.to_nat n) (d_rng d0) (@nil DslBytes.byte) (Forall_nil _)) as HB.
    pose proof (fill_bytes_len (N.to_nat n) (d_rng d0) (@nil DslBytes.byte)) as HBL.
    destruct (fill_bytes (N.to_nat n) (d_rng d0) []) as [bs x]. cbn [fst snd length] in *.
    split; [split; [exact HB| rewrite Nat.add_0_r in HBL; exact HBL]|].
    split; [| split; [libvm Hl| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
    destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  Qed.
  Lemma dsl_fill_mf : forall X (d0 : DS) n, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_fill PState bptr zt zobj n) (ST X 0 d0).
  Proof. intros X d0 n Hd Hl Hpc. eapply dspecL_post; [apply dsl_fill_mfv; auto|]. intros a d s mo [[_ M] G]. split; [exact M| exact G]. Qed.

  (** a noted line: out_bytes, digest, maybe the chunk; one line of frame *)
  Lemma note_mf : forall (d0 : DS) line, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> d_out_bytes d0 + 239 < 2^63 ->
    MPL 1 d0 (vnote_upd Lz true line d0).
  Proof.
    intros d0 line Hd Hl Hpc Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof Lz_line_239 as H239.
    assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
    pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (vw_digest _ (di_wf _ Hd))) as HF.
    assert (HL : libinv (vnote_upd Lz true line d0)).
    { eapply (li_vm _ _ _ _ AM); [exact Hl| ..]; unfold vnote_upd; destruct (d_terse d0); [reflexivity| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)); reflexivity..]. }
    split; [| split; [exact HL|]].
    - unfold vnote_upd. destruct Hd as [W L A H00 HBY HID]. destruct W.
      destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
      all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
    - unfold vnote_upd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
      destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
        constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity.
  Qed.

  Lemma dsl_note_mf : forall X (d0 : DS) line, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> d_out_bytes d0 + 239 < 2^63 ->
    dspecL (atQ X d0) (dsl_note ps_so set_so_ps Lz line) (ST X 1 d0).
  Proof.
    intros X d0 line Hd Hl Hpc Hob. unfold dsl_note. eapply resQ_stQ; [apply dsl_vnote_v_L|]. apply note_mf; auto.
  Qed.

  (** dsl_hput of a NON-library payload: choice, dsl_hclear (maybe a destructor), the store *)
  Lemma dsl_hput_mf : forall X (d0 : DS) kind o n, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    lib_payload (Some o) = false -> 1 <= kind <= 64 -> 0 <= n < 2^64 -> Forall (fun b => 0 <= b < 256) (zobj_bytes o) ->
    dspecL (atQ X d0) (dsl_hput Lz KILL kind (Some o) n) (ST X 0 d0).
  Proof.
    intros X d0 kind o n Hd Hl Hpc Hlp Hk Hn Hb. unfold dsl_hput.
    eapply (bind_mf _ _ X 0 0); [apply dsl_choice_mf; auto| | lia| lia]. intros slot d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply (bind_stQ _ _ X _ (fun d2 => MPL 0 d1 d2 /\ nthN slot (d_h d2) h_empty = h_empty)).
    - eapply stQ_weaken; [apply (dsl_hclear_L zstepD zkill_def zkill_inf libinv AM); [exact D1| exact L1]|].
      intros d2 [[D2 L2] HR]. pose proof (hclear_rel_slots slot d1 d2 HR) as (S1 & S2 & S3).
      split; [| exact S1]. split; [exact D2|]. split; [exact L2|].
      destruct HR as [[_ ->]|[_ [E _]]]; [apply mfL_refl; lia|]. rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
    - intros [] d2 [(D2 & L2 & F2) HE].
      eapply (stQ_weaken _ X _ (MPL 0 d2)).
      2:{ intros d (D & L & F). split; [exact D| split; [exact L| replace 0 with (0 + 0) by lia; eapply mfL_trans; [exact F2| exact F| lia| lia]]]. }
      eapply (bind_mf _ _ X 0 0); [| intros; apply ret_mf; [| | eapply MPL_pc; eassumption]; destruct H as (D & L & _); assumption| lia| lia].
      eapply resQ_stQ; [apply modify_Q; reflexivity|]. split; [| split].
      + apply dinv_set_h; [exact D2| rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D2))| | |].
        * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D2))| cbn; lia].
        * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D2)| cbn; intros; lia].
        * rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D2)| intros bs [E|E]; injection E as E2; subst o; exact Hb].
      + apply (li_put _ _ _ _ AM); [exact L2| exact HE| exact Hlp| cbn; lia].
      + pose proof (mfL_pc _ _ _ F2). pose proof (mfL_fe _ _ _ F2). destruct d2; constructor; cbn in *; try reflexivity; try lia. all: try (exists []; reflexivity).
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** more cursor / statics atoms (the concrete arms of DslSpec/ZArmsD call them) *)
  (* ----------------------------------------------------------------- *)
  Lemma dsl_u32_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@dsl_u32 PState bptr zt zobj) (ST X 0 d0).
  Proof.
    intros X d0 Hd Hl Hpc. unfold dsl_u32.
    eapply (bind_mf _ _ X 0 0); [apply dsl_u16_mf; auto| | lia| lia]. intros a d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply (bind_mf _ _ X 0 0); [apply dsl_u16_mf; auto| | lia| lia]. intros b d2 M2. pose proof (MPL_pc _ _ _ M2) as P2. destruct M2 as (D2 & L2 & F2).
    apply ret_mf; auto.
  Qed.

  Lemma dsl_bounded_mf : forall X (d0 : DS) cap, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_bounded PState bptr zt zobj Lz cap) (ST X 0 d0).
  Proof.
    intros X d0 cap Hd Hl Hpc. unfold dsl_bounded.
    eapply (bind_mf _ _ X 0 0); [apply dsl_u16_mf; auto| | lia| lia]. intros a d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    apply ret_mf; auto.
  Qed.
  (** with its value: the bound holds *)
  Lemma dsl_bounded_mfv : forall X (d0 : DS) cap, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_bounded PState bptr zt zobj Lz cap) (stQv X (fun n d' => (n <= cap)%N /\ MPL 0 d0 d')).
  Proof.
    intros X d0 cap Hd Hl Hpc. unfold dsl_bounded.
    eapply (bind_stQv _ _ X _ (fun _ d1 => MPL 0 d0 d1)); [eapply dspecL_post; [apply dsl_u16_mf; auto| intros a d s mo [M G]; split; [exact M| exact G]]|].
    intros a d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply resQ_stQv; [apply ret_Q|]. split; [| split; [exact D1| split; [exact L1| exact F1]]].
    match goal with |- (Z.to_N a mod (?c + 1) <= cap)%N => pose proof (N.mod_upper_bound (Z.to_N a) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
  Qed.

  Lemma dsl_take_mf : forall X (d0 : DS) cap, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_take PState bptr zt zobj Lz cap) (ST X 0 d0).
  Proof.
    intros X d0 cap Hd Hl Hpc. unfold dsl_take.
    eapply (bind_mf _ _ X 0 0); [apply dsl_bounded_mf; auto| | lia| lia]. intros want d1 M1. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply resQ_stQ; [apply pure_Q; reflexivity|]. cbn [fst snd].
    pose proof (di_wf _ D1) as W1. destruct (vw_cur _ W1) as (C1 & C2 & C3).
    set (w := if d_fe d1 - d_pc d1 <? Z.of_N want then d_fe d1 - d_pc d1 else Z.of_N want).
    set (w' := if w <? 0 then 0 else w).
    assert (Hw : 0 <= w' <= d_fe d1 - d_pc d1) by (subst w' w; destruct (Z.ltb_spec (d_fe d1 - d_pc d1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d1 - d_pc d1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
    clearbody w'. split; [| split; [libvm L1|]].
    - destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    - destruct d1; constructor; cbn in *; auto; try lia; exists []; reflexivity.
  Qed.

  (** ... with its value: a slice of the program (bytes), at most [cap] long *)
  Lemma dsl_take_mfv : forall X (d0 : DS) cap, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@dsl_take PState bptr zt zobj Lz cap)
           (stQv X (fun bs d' => (Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat) /\ MPL 0 d0 d')).
  Proof.
    intros X d0 cap Hd Hl Hpc. unfold dsl_take.
    eapply (bind_stQv _ _ X _ (fun want d1 => (want <= cap)%N /\ MPL 0 d0 d1)); [apply dsl_bounded_mfv; auto|].
    intros want d1 [Hw M1]. pose proof (MPL_pc _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
    eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd].
    pose proof (di_wf _ D1) as W1. destruct (vw_cur _ W1) as (C1 & C2 & C3).
    set (w := if d_fe d1 - d_pc d1 <? Z.of_N want then d_fe d1 - d_pc d1 else Z.of_N want).
    set (w' := if w <? 0 then 0 else w).
    assert (Hw' : 0 <= w' <= d_fe d1 - d_pc d1 /\ w' <= Z.of_N want) by (subst w' w; destruct (Z.ltb_spec (d_fe d1 - d_pc d1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d1 - d_pc d1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
    clearbody w'. split.
    - split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact (vw_prog _ W1)|].
      unfold zslice. rewrite length_firstn. lia.
    - assert (M' : MPL 0 d1 (sd_pc d1 (d_pc d1 + w'))).
      { split; [| split; [libvm L1|]].
        - destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
        - destruct d1; constructor; cbn in *; auto; try lia; exists []; reflexivity. }
      destruct M' as (D' & L' & F'). split; [exact D'|]. split; [exact L'|]. replace 0 with (0 + 0) by lia. eapply mfL_trans; [exact F1| exact F'| lia| lia].
  Qed.

  (** the project statics: read (value = d_t d0), write (libinv must tolerate the new statics: the caller shows it) *)
  Lemma tget_mfv : forall X (d0 : DS), dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d0 /\ MPL 0 d0 d')).
  Proof.
    intros X d0 Hd Hl Hpc. unfold tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd].
    split; [reflexivity|]. split; [exact Hd|]. split; [exact Hl| apply mfL_refl; lia].
  Qed.
  Lemma tput_mf : forall X (d0 : DS) t, dinv d0 -> libinv (sd_t d0 t) -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@tput PState bptr zt zobj t) (ST X 0 d0).
  Proof.
    intros X d0 t Hd Hl Hpc. unfold tput. eapply resQ_stQ; [apply modify_Q; reflexivity|].
    split; [| split; [exact Hl| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
    destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  Qed.

  (** the uniform step of an arm walk: a [ST X 0] atom under the running [MPL k d0] *)
  Lemma step_mf : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MPL k d0 d1 ->
    (forall d, dinv d -> libinv d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (ST X 0 d)) ->
    (forall a d2, MPL k d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD m g) Q.
  Proof.
    intros A B m g X k d0 d1 Q M1 Hm Hg. destruct M1 as (D1 & L1 & F1).
    eapply bind_stQ; [apply Hm; [exact D1| exact L1| destruct F1; lia]|]. intros a d2 (D2 & L2 & F2).
    apply Hg. split; [exact D2|]. split; [exact L2|]. replace k with (k + 0) by lia. eapply mfL_trans; [exact F1| exact F2| | lia]. destruct F1; lia.
  Qed.
  (** the same with a value fact from the atom *)
  Lemma stepv_mf : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> assn PState),
    MPL k d0 d1 ->
    (forall d, dinv d -> libinv d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (stQv X (fun a d' => V a /\ MPL 0 d d'))) ->
    (forall a d2, V a -> MPL k d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD m g) Q.
  Proof.
    intros A B m g X k d0 d1 V Q M1 Hm Hg. destruct M1 as (D1 & L1 & F1).
    eapply bind_stQv; [apply Hm; [exact D1| exact L1| destruct F1; lia]|]. intros a d2 [Va (D2 & L2 & F2)].
    apply Hg; [exact Va|]. split; [exact D2|]. split; [exact L2|]. replace k with (k + 0) by lia. eapply mfL_trans; [exact F1| exact F2| | lia]. destruct F1; lia.
  Qed.
  (** a note line under the running frame: needs the output headroom of [arm_room] for line k+1 *)
  (** a graded block (j lines/ticks) under the running frame *)
  Lemma stepk_mf : forall {A B} (m : MDP A) (g : A -> MDP B) X k j (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> 0 <= j ->
    dspecL (atQ X d1) m (ST X j d1) ->
    (forall a d2, MPL (k + j) d0 d2 -> dspecL (atQ X d2) (g a) Q) ->
    dspecL (atQ X d1) (bindD m g) Q.
  Proof.
    intros A B m g X k j d0 d1 Q (D1 & L1 & F1) Hk Hj Hm Hg.
    eapply bind_stQ; [exact Hm|]. intros a d2 (D2 & L2 & F2).
    apply Hg. split; [exact D2|]. split; [exact L2|]. eapply mfL_trans; [exact F1| exact F2| exact Hk| exact Hj].
  Qed.
  Lemma note_step_mf : forall {B} (g : unit -> MDP B) X k (d0 d1 : DS) line (Q : B -> DS -> assn PState),
    MPL k d0 d1 -> 0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
    (forall d2, MPL (k + 1) d0 d2 -> dspecL (atQ X d2) (g tt) Q) ->
    dspecL (atQ X d1) (bindD (dsl_note ps_so set_so_ps Lz line) g) Q.
  Proof.
    intros B g X k d0 d1 line Q (D1 & L1 & F1) Hk Hob Hg.
    eapply bind_stQ; [apply dsl_note_mf; [exact D1| exact L1| destruct F1; lia| destruct F1; lia]|].
    intros [] d2 (D2 & L2 & F2). apply Hg. split; [exact D2|]. split; [exact L2|]. eapply mfL_trans; [exact F1| exact F2| lia| lia].
  Qed.
  (** the final [ret rc] *)
  Lemma ret_rc_mf : forall X k K (d0 d1 : DS) (rc : Z), MPL k d0 d1 -> k <= K -> 0 <= rc <= 2 ->
    dspecL (atQ X d1) (ret rc) (stQv X (fun rc d' => MPL K d0 d' /\ 0 <= rc <= 2)).
  Proof.
    intros X k K d0 d1 rc (D & L & F) Hk Hrc. eapply resQ_stQv; [apply ret_Q|]. split; [| exact Hrc]. split; [exact D|]. split; [exact L| eapply mfL_mono; [exact F| lia]].
  Qed.
End Kit.

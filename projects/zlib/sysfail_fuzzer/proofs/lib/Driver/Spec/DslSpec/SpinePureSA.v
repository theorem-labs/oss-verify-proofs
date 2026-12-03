(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PStateA aptrA zt zobj).



Definition vnote_updA (L : dsl_limits) (fold : bool) (line : list Z) (d : DS) : DS :=
  let l := note_clip L line in
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d + n)) (l :: d_out d).
Definition zalloc_pushA (L : dsl_limits) (n : N) (p : aptrA) (d : DS) : DS :=
  let total := Z.of_N (DSL_ARENA_HDR L + n)%N in
  sd_arena_calls (sd_live (sd_arena d ((p, total) :: d_arena d)) (d_live d + total)) (N.succ (d_arena_calls d)).
Definition zalloc_okA (L : dsl_limits) (n : N) (d : DS) : bool :=
  negb (DSL_BUF_MAX L <? n)%N && negb (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N.

Section SpinePure.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis LI_VM : forall d d' : DS, libinv d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    libinv d'.
  Hypothesis LI_EMPTY : forall d : DS, libinv d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) ->
    d_blocks d = [].
  Hypothesis LI_INIT : forall d : DS, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] ->
    libinv d.

  Definition dinv2 (d : DS) : Prop := dinv d /\ libinv d.

  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation KILL := (@z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).
  Implicit Types (d : DS).

  Lemma Forall_set_nth {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
  Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.

  Lemma vm_wf_set_h : forall d hs, vm_wf d -> length hs = 16%nat ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
  Proof. intros d hs W L F. destruct W; constructor; cbn; auto. Qed.

  Lemma dinv_set_h : forall d hs, dinv d -> length hs = 16%nat ->
    Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall (fun e => h_kind e = 0 -> e = h_empty) hs ->
    Forall hbytes_ok hs -> dinv (sd_h d hs).
  Proof. intros d hs [W L A H00 HBY HID] Lh F F0 FB. constructor; cbn; auto. apply vm_wf_set_h; auto. Qed.

  Lemma dinv_clear_slot : forall d slot, dinv d -> dinv (hclr slot d).
  Proof.
    intros d slot Hd. unfold hclr. apply dinv_set_h; [exact Hd| | | |].
    - rewrite length_set_nthN. exact (vw_h_len _ (di_wf _ Hd)).
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ Hd))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ Hd)| reflexivity].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ Hd)| apply hbytes_ok_empty].
  Qed.

  Definition hclear_rel (slot : N) (d0 d' : DS) : Prop :=
    (nthN slot (d_h d0) h_empty = h_empty /\ d' = d0)
    \/ (h_kind (nthN slot (d_h d0) h_empty) <> 0 /\ (kill_frame (hclr slot d0) d' \/ kill_frame_gz (hclr slot d0) d')).

  Definition zt_keep (t t' : zt) : Prop :=
    zt_in_ok t' = zt_in_ok t /\ zt_out_ok t' = zt_out_ok t /\ zt_dict_ok t' = zt_dict_ok t /\ zt_win_ok t' = zt_win_ok t /\
    zt_win t' = zt_win t /\ zt_ihdr t' = zt_ihdr t /\ zt_next_hid t' = zt_next_hid t /\ zt_heads t' = zt_heads t /\
    zt_ibufs t' = zt_ibufs t.
  Lemma zt_keep_refl : forall t, zt_keep t t.
  Proof. intros t. repeat split. Qed.
  Lemma zt_keep_trans : forall t0 t1 t2, zt_keep t0 t1 -> zt_keep t1 t2 -> zt_keep t0 t2.
  Proof. intros t0 t1 t2 (A1 & B1 & C1 & D1 & E1 & F1 & G1 & H1 & I1) (A2 & B2 & C2 & D2 & E2 & F2 & G2 & H2 & I2). repeat split; congruence. Qed.

  Definition td_keep (k : Z) (d0 d : DS) : Prop :=
    d_alloc_n d0 <= d_alloc_n d <= d_alloc_n d0 + k /\ d_arena d = d_arena d0 /\ zt_keep (d_t d0) (d_t d).

  Lemma td_keep_refl : forall k d, 0 <= k -> td_keep k d d.
  Proof. intros k d Hk. split; [lia| split; [reflexivity| apply zt_keep_refl]]. Qed.
  Lemma td_keep_trans : forall k1 k2 d0 d1 d2, td_keep k1 d0 d1 -> td_keep k2 d1 d2 -> td_keep (k1 + k2) d0 d2.
  Proof.
    intros k1 k2 d0 d1 d2 (A1 & B1 & C1) (A2 & B2 & C2).
    split; [lia| split; [congruence| eapply zt_keep_trans; eassumption]].
  Qed.
  Lemma td_keep_mono : forall k k' d0 d, td_keep k d0 d -> k <= k' -> td_keep k' d0 d.
  Proof. intros k k' d0 d (A & B & C) Hk. split; [lia| split; assumption]. Qed.
  Lemma hclear_rel_keep : forall slot d0 d', hclear_rel slot d0 d' -> td_keep GZCLOSE_TICKS_S d0 d'.
  Proof.
    unfold GZCLOSE_TICKS_S. intros slot d0 d' [[_ ->]|[_ [[E _]|[E _ T]]]].
    - apply td_keep_refl. lia.
    - assert (HA : d_alloc_n d' = d_alloc_n d0) by (rewrite E; destruct d0; reflexivity).
      assert (HR : d_arena d' = d_arena d0) by (rewrite E; destruct d0; reflexivity).
      assert (HT : d_t d' = d_t d0) by (rewrite E; destruct d0; reflexivity).
      unfold td_keep. rewrite HA, HR, HT. split; [lia| split; [reflexivity| apply zt_keep_refl]].
    - assert (HH : d_alloc_n (hclr slot d0) = d_alloc_n d0) by (destruct d0; reflexivity).
      assert (HR : d_arena d' = d_arena d0) by (rewrite E; destruct d0; reflexivity).
      assert (HT : zt_keep (d_t d0) (d_t d')).
      { rewrite E. destruct d0. unfold zt_keep. repeat (split; [reflexivity|]). reflexivity. }
      rewrite HH in T. unfold GZCLOSE_TICKS_S in T. unfold td_keep. rewrite HR. split; [exact T| split; [reflexivity| exact HT]].
  Qed.

  Lemma hclear_rel_slots : forall slot d0 d', hclear_rel slot d0 d' ->
    nthN slot (d_h d') h_empty = h_empty /\ (forall j, j <> slot -> nthN j (d_h d') h_empty = nthN j (d_h d0) h_empty)
    /\ length (d_h d') = length (d_h d0).
  Proof.
    intros slot d0 d' H.
    assert (Hh : (nthN slot (d_h d0) h_empty = h_empty /\ d' = d0) \/ d_h d' = d_h (hclr slot d0)).
    { destruct H as [[E ->]|[_ [[E _]|[E _ _]]]]; [left; auto| right; rewrite E; destruct d0; reflexivity|
                                                   right; rewrite E; destruct d0; reflexivity]. }
    clear H. destruct Hh as [[E ->]|Hh]; [auto|]. rewrite Hh. destruct d0; cbn. rewrite !nthN_nth, set_nthN_set_nth.
    split; [| split; [intros j Hj; rewrite !nthN_nth| apply length_set_nth]].
    - destruct (Nat.ltb_spec (N.to_nat slot) (length d_h)) as [Hlt|Hge]; [apply nth_set_nth_same; exact Hlt| apply nth_overflow; rewrite length_set_nth; lia].
    - apply nth_set_nth_other. lia.
  Qed.

  Definition slots_empty (d : DS) : Prop := d_h d = repeatN (DSL_HANDLES Lz) h_empty.

  Lemma slots_empty_of : forall d, length (d_h d) = 16%nat -> (forall j, (j < 16)%N -> nthN j (d_h d) h_empty = h_empty) -> slots_empty d.
  Proof.
    intros d Hlen Hall. unfold slots_empty. rewrite repeatN_repeat. cbn [DSL_HANDLES Lz N.to_nat Pos.to_nat Pos.iter_op Nat.add].
    apply (nth_ext _ _ h_empty h_empty); [rewrite repeat_length; exact Hlen|]. intros n Hn.
    rewrite nth_repeat. specialize (Hall (N.of_nat n) ltac:(lia)). rewrite nthN_nth, Nat2N.id in Hall. exact Hall.
  Qed.

  Record vf (k c f : Z) (d d' : DS) : Prop := mkVf {
    vf_prog : d_prog d' = d_prog d;  vf_cfg : d_cfg d' = d_cfg d;  vf_op_off : d_op_off d' = d_op_off d;  vf_fe : d_fe d' = d_fe d;
    vf_repeats : d_repeats d' = d_repeats d;  vf_terse : d_terse d' = d_terse d;  vf_step_max : d_step_max d' = d_step_max d;
    vf_budget : d_budget d' = d_budget d;  vf_steps : d_steps d' = d_steps d;  vf_n_ok : d_n_ok d' = d_n_ok d;
    vf_n_liberr : d_n_liberr d' = d_n_liberr d;  vf_n_skip : d_n_skip d' = d_n_skip d;  vf_saw : d_saw_liberr d' = d_saw_liberr d;
    vf_last_rc : d_last_rc d' = d_last_rc d;  vf_alloc_base : d_alloc_base d' = d_alloc_base d;  vf_digest : d_digest d' = d_digest d;
    vf_rng : d_rng d' = d_rng d;  vf_arena : d_arena d' = d_arena d;  vf_live : d_live d' = d_live d;
    vf_arena_calls : d_arena_calls d' = d_arena_calls d;  vf_h : d_h d' = d_h d;  vf_blocks : d_blocks d' = d_blocks d;
    vf_bits : d_bits d' = d_bits d;  vf_nbits : d_nbits d' = d_nbits d;  vf_sched32 : d_sched32 d' = d_sched32 d;
    vf_alloc_n : d_alloc_n d' = d_alloc_n d;  vf_t : d_t d' = d_t d;
    vf_pc : d_pc d <= d_pc d' <= Z.max (d_pc d) (d_fe d);
    vf_n_chk : d_n_chk d <= d_n_chk d' <= d_n_chk d + c;  vf_n_fail : d_n_fail d <= d_n_fail d' <= d_n_fail d + f;
    vf_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
    vf_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
    vf_out : exists new, d_out d' = new ++ d_out d
  }.

  Lemma vf_refl : forall k c f d, 0 <= k -> 0 <= c -> 0 <= f -> vf k c f d d.
  Proof. intros k c f d Hk Hc Hf. constructor; try reflexivity; try lia. exists []; reflexivity. Qed.

  Lemma vf_trans : forall k1 c1 f1 k2 c2 f2 d d' d'', vf k1 c1 f1 d d' -> vf k2 c2 f2 d' d'' -> 0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
    vf (k1 + k2) (c1 + c2) (f1 + f2) d d''.
  Proof.
    intros k1 c1 f1 k2 c2 f2 d d' d'' A B Hk Hc Hf. destruct A, B. constructor; try congruence; try lia.
    destruct vf_out0 as [n1 E1], vf_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  Qed.

  Lemma vf_mono : forall k c f k' c' f' d d', vf k c f d d' -> k <= k' -> c <= c' -> f <= f' -> vf k' c' f' d d'.
  Proof. intros k c f k' c' f' d d' A Hk Hc Hf. destruct A; constructor; auto; lia. Qed.

  Lemma dinv_vf : forall k c f d d', dinv d -> vf k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
    d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
  Proof.
    intros k c f d d' [W L A H00 HBY HID] V Hk Hc Hf Ho Hn Hnf. destruct V. destruct W.
    constructor; [constructor| | | | |]; try congruence; try lia.
    all: rewrite ?vf_prog0, ?vf_op_off0, ?vf_fe0; lia.
  Qed.

  Lemma vnote_upd_vf : forall L line (d0 : DS), Z.of_N (N.pred (DSL_LINE_MAX L)) <= 239 -> Z.of_N (DSL_OUT_MAX L) <= 262144 ->
    vf 1 0 0 d0 (vnote_updA L false line d0).
  Proof.
    intros L line d0 HL HO. pose proof (zlength_note_clip L line) as Hn.
    assert (Hn0 : 0 <= zlength (note_clip L line)) by (unfold zlength; lia).
    unfold vnote_updA. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N].
    destruct d_terse; cbn -[note_clip Z.add Z.of_N].
    - constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
    - destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX L)) (d_out_written + zlength (note_clip L line))).
      + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. exists []; reflexivity.
      + constructor; cbn -[note_clip Z.add Z.of_N]; try reflexivity; try lia. eexists [_]; reflexivity.
  Qed.

  Lemma Lz_line_ok : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= PIECE_MAX.
  Proof. cbv. discriminate. Qed.
  Lemma Lz_line_239 : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= 239.
  Proof. cbv. discriminate. Qed.
  Lemma Lz_out_max : Z.of_N (DSL_OUT_MAX Lz) <= 262144.
  Proof. cbv. discriminate. Qed.

  Definition FRAME_OUT : Z := 239 * 81.
  Definition NB_MAX : Z := 2^30.

  Record LI (nb : Z) (d : DS) : Prop := mkLI {
    li_dinv : dinv d;
    li_lib : libinv d;
    li_nb : 0 <= nb <= NB_MAX;
    li_step_max : d_step_max d <= 65536;
    li_alloc_n : d_alloc_n d <= nb + ARM_TICKS_MAX * d_budget d;
    li_out_bytes : d_out_bytes d <= FRAME_OUT * d_budget d;
    li_n_chk : d_n_chk d <= d_budget d;
    li_n_fail : d_n_fail d <= d_budget d
  }.

  Ltac dinv_by Hd :=
    let W := fresh "W" in
    destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.

  Ltac libvm Hl := eapply LI_VM; [exact Hl| reflexivity| reflexivity| reflexivity].
  Lemma libinv_vf : forall k c f d d', libinv d -> vf k c f d d' -> libinv d'.
  Proof. intros k c f d d' Hl V. eapply LI_VM; [exact Hl| exact (vf_h _ _ _ _ _ V)| exact (vf_t _ _ _ _ _ V)| exact (vf_blocks _ _ _ _ _ V)]. Qed.

  Lemma dinv_hdr : forall d raw p fe, dinv d -> hdrZ (d_prog d) (d_pc d) = (raw, p, fe) -> 0 <= d_pc d < zlength (d_prog d) ->
    dinv (sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe) /\ 0 <= raw < 256.
  Proof.
    intros d raw p fe Hd E Hpc. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc (vw_prog _ (di_wf _ Hd))) as Hh. rewrite E in Hh.
    split; [| lia]. dinv_by Hd.
  Qed.

  Lemma dinv_bump : forall d, dinv d -> d_budget d < d_step_max d -> dinv (sd_budget (sd_nbits d 0) (d_budget d + 1)).
  Proof. intros d Hd Hb. dinv_by Hd. Qed.

  Lemma dinv_steps : forall d, dinv d -> d_steps d < d_budget d -> dinv (sd_steps d (d_steps d + 1)).
  Proof. intros d Hd Hb. dinv_by Hd. Qed.

  Lemma dinv_pcfe : forall d, dinv d -> dinv (sd_pc d (d_fe d)).
  Proof. intros d Hd. dinv_by Hd. Qed.

  Lemma norm_rc_cases : forall r, norm_rc r = 0 \/ norm_rc r = 1 \/ norm_rc r = 2.
  Proof. intros r. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); [subst; cbn; lia|]. destruct (Z.eqb_spec r 1); [subst; cbn; lia|]. cbn. lia. Qed.

  Definition account_fun (opn r : Z) (d : DS) : DS :=
    let last := norm_rc r in
    let d := sd_digest (sd_last_rc d last) (fnv_fold (d_digest d) [opn; last]) in
    if last =? DSL_OK then sd_n_ok d (d_n_ok d + 1)
    else if last =? DSL_LIBERR then sd_saw_liberr (sd_n_liberr d (d_n_liberr d + 1)) true
    else sd_n_skip d (d_n_skip d + 1).

  Definition fl_rel (opn : Z) (d3 d' : DS) : Prop :=
    exists rc d4, 0 <= rc <= 2 /\ dinv d4 /\ arm_frame d3 d4 /\ d' = account_fun opn rc d4.

  Definition td1_rel (k : Z) (i : N) (d d' : DS) : Prop :=
    if h_kind (nthN i (d_h d) h_empty) =? k then hclear_rel i d d' else d' = d.

  Lemma accountD_eq : forall opn r, @accountD PStateA aptrA zt zobj opn r = modify (account_fun opn r).
  Proof. reflexivity. Qed.

  Lemma dinv_account : forall d opn r, dinv d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    dinv (account_fun opn r d).
  Proof.
    intros d opn r Hd H1 H2 H3. unfold account_fun.
    pose proof (fnv_fold_range [opn; norm_rc r] (d_digest d) (vw_digest _ (di_wf _ Hd))) as Hdg.
    destruct (norm_rc_cases r) as [E|[E|E]]; rewrite E in *; cbn -[fnv_fold Z.add Z.lt Z.le Z.pow]; dinv_by Hd.
    all: apply fnv_step_range.
  Qed.

  Lemma account_frame : forall d opn r,
    let d' := account_fun opn r d in
    d_budget d' = d_budget d /\ d_step_max d' = d_step_max d /\ d_prog d' = d_prog d /\ d_alloc_n d' = d_alloc_n d
    /\ d_out_bytes d' = d_out_bytes d /\ d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_fe d' = d_fe d /\ d_pc d' = d_pc d.
  Proof.
    intros d opn r. unfold account_fun. destruct (norm_rc_cases r) as [E|[E|E]]; rewrite E; cbn -[fnv_fold]; destruct d; cbn; repeat split; reflexivity.
  Qed.

  Record inputs_ok (config payload : list Z) : Prop := mkInputsOk {
    io_cfg : Forall (fun b => 0 <= b < 256) config;  io_pay : Forall (fun b => 0 <= b < 256) payload;
    io_cfg_len : zlength config < 2^27;  io_pay_len : zlength payload < 2^27 }.

  Record ginv (nb : Z) (d : DS) : Prop := mkGinv {
    gi_lib : libinv d;
    gi_h : slots_empty d;
    gi_sched32 : 0 <= d_sched32 d < 2^32;
    gi_alloc_n : 0 <= d_alloc_n d <= nb;
    gi_nb : 0 <= nb /\ nb + 2^23 <= NB_MAX }.

  Lemma ginv_blocks : forall nb d, ginv nb d -> d_blocks d = [].
  Proof.
    intros nb d [GL GH _ _ _]. apply (LI_EMPTY d GL).
    unfold slots_empty in GH. rewrite GH, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity.
  Qed.

  Lemma lxor_byte_u64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 2^64.
  Proof.
    intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
    assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
    assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
    apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
  Qed.

  Lemma seed_of_range : forall c1, 0 <= c1 < 256 -> 0 <= seed_of c1 < 2^64.
  Proof.
    intros c1 Hc. unfold seed_of. pose proof (lxor_byte_u64 0x9E3779B97F4A7C15 c1 ltac:(lia) Hc).
    destruct (Z.lxor _ _ =? 0); lia.
  Qed.

  Lemma dinv_fresh : forall config payload repeats terse step_max out arena_calls t nb (d : DS),
    inputs_ok config payload -> 1 <= repeats <= 4 ->
    (step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536) -> ginv nb d ->
    d_blocks d = [] ->
    dinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) arena_calls (d_blocks d) t).
  Proof.
    intros config payload repeats terse step_max out arena_calls t nb d [C P CL PL] Hr Hs [GL GH GS GA GNB] HB0.
    pose proof (seed_of_range (nth 1 config 0)) as SR.
    assert (Hc1 : 0 <= nth 1 config 0 < 256).
    { destruct (nth_in_or_default 1 config 0) as [Hin| ->]; [| lia]. rewrite Forall_forall in C. apply C. exact Hin. }
    specialize (SR Hc1).
    unfold NB_MAX in GNB.
    constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    - unfold zlength. lia.
    - unfold DSL_NONE. lia.
    - unfold fnv_basis. lia.
    - rewrite repeatN_repeat, repeat_length. reflexivity.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. cbn. lia.
    - constructor.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He _. apply repeat_spec in He. exact He.
    - rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. apply hbytes_ok_empty.
    - rewrite HB0. apply ids_ok_nil.
  Qed.

  Lemma libinv_fresh : forall config payload repeats terse step_max out nb (d : DS), ginv nb d ->
    libinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)).
  Proof.
    intros config payload repeats terse step_max out nb d [GL GH GS GA GNB].
    eapply LI_VM; [exact GL| cbn; symmetry; exact GH| reflexivity| reflexivity].
  Qed.

  Lemma slots_empty_nolib : forall d, slots_empty d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d).
  Proof. intros d E. rewrite E, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. Qed.

  Lemma libinv_empty_t : forall d t, libinv d -> slots_empty d -> libinv (sd_t d t).
  Proof.
    intros d t Hl E. pose proof (slots_empty_nolib d E) as F.
    apply LI_INIT; [destruct d; exact F|]. destruct d; cbn. exact (LI_EMPTY _ Hl F).
  Qed.

  Lemma dinv_zalloc_push : forall (d : DS) n p, dinv d -> zalloc_okA Lz n d = true -> dinv (zalloc_pushA Lz n p d).
  Proof.
    intros d n p Hd Hok. unfold zalloc_okA in Hok. apply andb_prop in Hok. destruct Hok as [H1 H2].
    apply negb_true_iff in H1. apply negb_true_iff in H2. apply N.ltb_ge in H1. apply N.ltb_ge in H2. cbn in H1, H2.
    pose proof (vw_live _ (di_wf _ Hd)) as HL.
    unfold zalloc_pushA. cbn -[Z.add Z.of_N N.add].
    destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn -[Z.add Z.of_N N.add] in *; try assumption; try lia.
    - rewrite L. unfold arena_total. lia.
    - constructor; [cbn; lia| exact A].
  Qed.

  Lemma libinv_zalloc_push : forall d n p, libinv d -> libinv (zalloc_pushA Lz n p d).
  Proof. intros d n p Hl. unfold zalloc_pushA. libvm Hl. Qed.

  Definition rinit_post (nb : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) (d' : DS) : Prop :=
    LI nb d' /\ d_budget d' = 0 /\ d_step_max d' = step_max /\ d_prog d' = payload /\ d_cfg d' = config /\ d_repeats d' = repeats
    /\ d_terse d' = terse /\ loop_live d' = (0 <? zlength payload) && (0 <? step_max).

  Definition summary_state (rep : Z) (d0 : DS) : DS :=
    let d5 := sd_live (sd_arena d0 []) 0 in sd_out d5 (summary_lineD TGT rep d5 :: d_out d5).

  Lemma zlength_summary_lineD : forall rep d, zlength (summary_lineD TGT rep d) <= PIECE_MAX.
  Proof.
    intros rep d. unfold summary_lineD, zlength. cbn [dtD_limits dtD_name OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA zlib_targetS zlib_targetS_e].
    match goal with |- context [ltakeN ?n ?l] => pose proof (length_ltakeN_le n l) end.
    pose proof Lz_line_ok. unfold zlength in *. cbn [dtD_limits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA zlib_targetS zlib_targetS_e] in *. lia.
  Qed.

  Definition TD_TICKS_S : Z := 16384.
  Lemma TD_TICKS_ok : GZCLOSE_TICKS_S * (64 * 16 + 16) <= TD_TICKS_S.
  Proof. cbv. discriminate. Qed.

  Definition rbody_post (nb : Z) (d' : DS) : Prop :=
    dinv d' /\ libinv d' /\ slots_empty d' /\ d_arena d' = [] /\ d_alloc_n d' <= nb + ARM_TICKS_MAX * 65536 + TD_TICKS_S.

  Definition step_max_ok (step_max : Z) : Prop := step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536.

  Lemma ARM_TICKS_rep : ARM_TICKS_MAX * 65536 = 2^22.
  Proof. reflexivity. Qed.

  Lemma step_max_of_scale : forall c0, step_max_ok (Z.shiftl (Z.of_N (DSL_STEPS Lz)) (2 * ((c0 / 8) mod 4))).
  Proof.
    intros c0. unfold step_max_ok. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hm.
    assert (E : (c0/8) mod 4 = 0 \/ (c0/8) mod 4 = 1 \/ (c0/8) mod 4 = 2 \/ (c0/8) mod 4 = 3) by lia.
    destruct E as [E|[E|[E|E]]]; rewrite E; cbn; auto.
  Qed.

End SpinePure.

(*            ((e) the ASan spine, glue layer, r0 DRAFT,           ): the laws of ASpPure's functions and the glue's
   pure layer over the ASan D-state (pointer type AsanCtrl.aptr, ArmSpecA's dinv): the twin of                  's
   parts the glue uses, without the library invariant (the glue's is the trivial one, as SpineGlueU's LIT), of
   DslPrimDFacts' vnote_upd / zalloc_push / zalloc_ok, and of SpineGlueU's pure lemmas (l0_facts, vop_facts, fl_pre,
   fl_facts, pkeep). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslPrimDFacts DslRunDFacts VmRepA ArmSpecA DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** DslPrimDFacts' D-state functions over the ASan pointer type *)
(* ===================================================================== *)
(** the D-state after [dsl_vnote_v L fold line] *)
Definition vnote_updA (L : dsl_limits) (fold : bool) (line : list Z) (d : DS) : DS :=
  let l := note_clip L line in
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d + n)) (l :: d_out d).
(** the D-state after a GRANTED [dsl_zalloc L n] that returned block [p] *)
Definition zalloc_pushA (L : dsl_limits) (n : N) (p : aptrA) (d : DS) : DS :=
  let total := Z.of_N (DSL_ARENA_HDR L + n)%N in
  sd_arena_calls (sd_live (sd_arena d ((p, total) :: d_arena d)) (d_live d + total)) (N.succ (d_arena_calls d)).
(** whether the caps grant the request *)
Definition zalloc_okA (L : dsl_limits) (n : N) (d : DS) : bool :=
  negb (DSL_BUF_MAX L <? n)%N && negb (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N.

(* ===================================================================== *)
(** ** Slots *)
(* ===================================================================== *)
Lemma hclear_relA_slots : forall slot (d0 d' : DS), hclear_relA slot d0 d' ->
  nthN slot (d_h d') h_empty = h_empty /\ (forall j, j <> slot -> nthN j (d_h d') h_empty = nthN j (d_h d0) h_empty)
  /\ length (d_h d') = length (d_h d0).
Proof.
  intros slot d0 d' [[E ->]|[_ [E _]]]; [auto|]. rewrite E. destruct d0; cbn. rewrite !nthN_nth, set_nthN_set_nth.
  split; [| split; [intros j Hj; rewrite !nthN_nth| apply length_set_nth]].
  - destruct (Nat.ltb_spec (N.to_nat slot) (length d_h)) as [Hlt|Hge]; [apply nth_set_nth_same; exact Hlt| apply nth_overflow; rewrite length_set_nth; lia].
  - apply nth_set_nth_other. lia.
Qed.

(** after teardown every slot is the empty entry *)
Definition slots_emptyA (d : DS) : Prop := d_h d = repeatN (DSL_HANDLES Lz) h_empty.

Lemma slots_emptyA_of : forall d : DS, length (d_h d) = 16%nat -> (forall j, (j < 16)%N -> nthN j (d_h d) h_empty = h_empty) ->
  slots_emptyA d.
Proof.
  intros d Hlen Hall. unfold slots_emptyA. rewrite repeatN_repeat. cbn [DSL_HANDLES Lz N.to_nat Pos.to_nat Pos.iter_op Nat.add].
  apply (nth_ext _ _ h_empty h_empty); [rewrite repeat_length; exact Hlen|]. intros n Hn.
  rewrite nth_repeat. specialize (Hall (N.of_nat n) ltac:(lia)). rewrite nthN_nth, Nat2N.id in Hall. exact Hall.
Qed.

Lemma slots_emptyA_kinds : forall d : DS, slots_emptyA d -> Forall (fun e => h_kind e = 0) (d_h d).
Proof.
  intros d E. unfold slots_emptyA in E. rewrite E, repeatN_repeat. apply Forall_forall. intros e He.
  apply repeat_spec in He. subst e. reflexivity.
Qed.

(* ===================================================================== *)
(** ** The VM-frame relation *)
(* ===================================================================== *)
(** [vfA k c f d d']: from [d] to [d'] by cursor reads, at most [k] note lines, [c] n_chk bumps, [f] n_fail bumps *)
Record vfA (k c f : Z) (d d' : DS) : Prop := mkVfA {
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

Lemma vfA_refl : forall k c f d, 0 <= k -> 0 <= c -> 0 <= f -> vfA k c f d d.
Proof. intros k c f d Hk Hc Hf. constructor; try reflexivity; try lia. exists []; reflexivity. Qed.

Lemma vfA_trans : forall k1 c1 f1 k2 c2 f2 d d' d'', vfA k1 c1 f1 d d' -> vfA k2 c2 f2 d' d'' -> 0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
  vfA (k1 + k2) (c1 + c2) (f1 + f2) d d''.
Proof.
  intros k1 c1 f1 k2 c2 f2 d d' d'' A B Hk Hc Hf. destruct A, B. constructor; try congruence; try lia.
  destruct vf_out0 as [n1 E1], vf_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Lemma vfA_mono : forall k c f k' c' f' d d', vfA k c f d d' -> k <= k' -> c <= c' -> f <= f' -> vfA k' c' f' d d'.
Proof. intros k c f k' c' f' d d' A Hk Hc Hf. destruct A; constructor; auto; lia. Qed.

(** [dinv] along a VM frame: only headroom for the bumped counters is needed *)
Lemma dinv_vfA : forall k c f d d', dinv d -> vfA k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
  d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
Proof.
  intros k c f d d' [W L A H00 HBY HID] V Hk Hc Hf Ho Hn Hnf. destruct V. destruct W.
  constructor; [constructor| | | | |]; try congruence; try lia.
  all: rewrite ?vf_prog0, ?vf_op_off0, ?vf_fe0; lia.
Qed.

Lemma vnote_updA_vf : forall L line (d0 : DS), Z.of_N (N.pred (DSL_LINE_MAX L)) <= 239 -> Z.of_N (DSL_OUT_MAX L) <= 262144 ->
  vfA 1 0 0 d0 (vnote_updA L false line d0).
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

Lemma Lz_line_239A : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= 239.
Proof. cbv. discriminate. Qed.
Lemma Lz_out_maxA : Z.of_N (DSL_OUT_MAX Lz) <= 262144.
Proof. cbv. discriminate. Qed.

(* ===================================================================== *)
(** ** The loop invariant and one frame *)
(* ===================================================================== *)
Definition FRAME_OUT_A : Z := 239 * 81.     (** bytes one frame adds to out_bytes at most: 17 VM lines or 64 arm lines *)
Definition NB_MAX_A : Z := 2^30.            (** the schedule tick counter entering a repeat stays below this *)

(** what the glue knows at the loop head, beyond [dinv]: headroom accounting by the frame budget *)
Record LInvA (nb : Z) (d : DS) : Prop := mkLInvA {
  li_dinv : dinv d;
  li_nb : 0 <= nb <= NB_MAX_A;
  li_step_max : d_step_max d <= 65536;
  li_alloc_n : d_alloc_n d <= nb + ARM_TICKS_MAX * d_budget d;
  li_out_bytes : d_out_bytes d <= FRAME_OUT_A * d_budget d;
  li_n_chk : d_n_chk d <= d_budget d;
  li_n_fail : d_n_fail d <= d_budget d
}.

Ltac dinv_byA Hd :=
  let W := fresh "W" in
  destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.

Lemma dinv_hdrA : forall (d : DS) raw p fe, dinv d -> hdrZ (d_prog d) (d_pc d) = (raw, p, fe) -> 0 <= d_pc d < zlength (d_prog d) ->
  dinv (sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe) /\ 0 <= raw < 256.
Proof.
  intros d raw p fe Hd E Hpc. pose proof (hdrZ_pc (d_prog d) (d_pc d) Hpc (vw_prog _ (di_wf _ Hd))) as Hh. rewrite E in Hh.
  split; [| lia]. dinv_byA Hd.
Qed.

Lemma dinv_bumpA : forall d : DS, dinv d -> d_budget d < d_step_max d -> dinv (sd_budget (sd_nbits d 0) (d_budget d + 1)).
Proof. intros d Hd Hb. dinv_byA Hd. Qed.

Lemma dinv_stepsA : forall d : DS, dinv d -> d_steps d < d_budget d -> dinv (sd_steps d (d_steps d + 1)).
Proof. intros d Hd Hb. dinv_byA Hd. Qed.

Lemma dinv_pcfeA : forall d : DS, dinv d -> dinv (sd_pc d (d_fe d)).
Proof. intros d Hd. dinv_byA Hd. Qed.

Lemma norm_rc_casesA : forall r, norm_rc r = 0 \/ norm_rc r = 1 \/ norm_rc r = 2.
Proof.
  intros r. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); [subst; cbn; lia|].
  destruct (Z.eqb_spec r 1); [subst; cbn; lia|]. cbn. lia.
Qed.

Lemma accountD_eqA : forall opn r, @accountD PStateA aptrA DslZlib.zt DslZlib.zobj opn r = modify (account_funA opn r).
Proof. reflexivity. Qed.

Lemma dinv_accountA : forall (d : DS) opn r, dinv d ->
  d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
  dinv (account_funA opn r d).
Proof.
  intros d opn r Hd H1 H2 H3. unfold account_funA.
  pose proof (fnv_fold_range [opn; norm_rc r] (d_digest d) (vw_digest _ (di_wf _ Hd))) as Hdg.
  destruct (norm_rc_casesA r) as [E|[E|E]]; rewrite E in *; cbn -[fnv_fold Z.add Z.lt Z.le Z.pow]; dinv_byA Hd.
  all: apply fnv_step_range.
Qed.

Lemma account_frameA : forall (d : DS) opn r,
  let d' := account_funA opn r d in
  d_budget d' = d_budget d /\ d_step_max d' = d_step_max d /\ d_prog d' = d_prog d /\ d_alloc_n d' = d_alloc_n d
  /\ d_out_bytes d' = d_out_bytes d /\ d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_fe d' = d_fe d /\ d_pc d' = d_pc d.
Proof.
  intros d opn r. unfold account_funA. destruct (norm_rc_casesA r) as [E|[E|E]]; rewrite E; cbn -[fnv_fold]; destruct d; cbn;
    repeat split; reflexivity.
Qed.

Lemma l0_dA_eq : forall d, l0_dA d = (fst (hdr_dA d), sd_budget (sd_nbits (snd (hdr_dA d)) 0) (d_budget (snd (hdr_dA d)) + 1)).
Proof. intros d. unfold l0_dA. destruct (hdr_dA d); reflexivity. Qed.
Lemma hdr_dA_eq : forall d, hdr_dA d = (let '(raw, p, fe) := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe)).
Proof. reflexivity. Qed.

(** what the loop head establishes (pure) *)
Lemma l0_factsA : forall nb d, LInvA nb d -> loop_live d = true ->
  let raw := fst (l0_dA d) in let d2 := snd (l0_dA d) in
  0 <= raw < 256 /\ dinv d2 /\ vroomA d /\ vroomA d2
  /\ d_budget d2 = d_budget d + 1 /\ d_step_max d2 = d_step_max d /\ d_prog d2 = d_prog d /\ d_cfg d2 = d_cfg d
  /\ d_repeats d2 = d_repeats d /\ d_terse d2 = d_terse d /\ d_steps d2 = d_steps d /\ d_n_ok d2 = d_n_ok d
  /\ d_n_liberr d2 = d_n_liberr d /\ d_n_skip d2 = d_n_skip d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
  /\ d_n_chk d2 = d_n_chk d /\ d_n_fail d2 = d_n_fail d /\ d_h d2 = d_h d /\ d_t d2 = d_t d /\ d_blocks d2 = d_blocks d
  /\ d_arena d2 = d_arena d /\ d_sched32 d2 = d_sched32 d /\ d_pc d < d_pc d2 /\ d_pc d2 <= d_fe d2 <= zlength (d_prog d)
  /\ d_budget d < d_step_max d.
Proof.
  intros nb d HLI Hlive. destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  unfold loop_live in Hlive. apply andb_prop in Hlive. destruct Hlive as [Hpc Hbud]. apply Z.ltb_lt in Hpc. apply Z.ltb_lt in Hbud.
  pose proof (di_wf _ Hd) as W. pose proof (vw_cur _ W) as Hcur.
  rewrite l0_dA_eq. cbn [fst snd]. rewrite hdr_dA_eq.
  destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe] eqn:E.
  pose proof (dinv_hdrA d raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
  pose proof (hdrZ_pc (d_prog d) (d_pc d) ltac:(lia) (vw_prog _ W)) as Hh. rewrite E in Hh. cbn [fst snd].
  split; [exact Hraw|]. split; [apply dinv_bumpA; [exact Hd1| cbn; lia]|].
  destruct W. unfold vroomA, FRAME_OUT_A in *. cbn. repeat split; try reflexivity; try lia.
Qed.

(** after a VM frame: the loop invariant at pc := frame_end *)
Lemma vop_factsA : forall nb d d3, LInvA nb d -> loop_live d = true -> vfA 17 1 1 (snd (l0_dA d)) d3 ->
  LInvA nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d d3 HLI Hlive V. pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  assert (Hd3 : dinv d3).
  { eapply (dinv_vfA 17 1 1 _ d3 Hd2 V); try lia; unfold vroomA in Hvr2; lia. }
  destruct V. split; [| repeat split; cbn; congruence].
  constructor; cbn; unfold ARM_TICKS_MAX, FRAME_OUT_A in *; try lia. apply dinv_pcfeA. exact Hd3.
Qed.

(** a library frame's preconditions *)
Lemma fl_preA : forall nb d, LInvA nb d -> loop_live d = true ->
  let d2 := snd (l0_dA d) in
  d_steps d2 + 1 <= d_budget d2 /\ d_n_ok d2 < d_budget d2 /\ d_n_liberr d2 < d_budget d2 /\ d_n_skip d2 < d_budget d2
  /\ dinv (sd_steps d2 (d_steps d2 + 1)) /\ arm_room (sd_steps d2 (d_steps d2 + 1)).
Proof.
  intros nb d HLI Hlive. pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. destruct W. cbv zeta.
  assert (Hd3 : dinv (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1))) by (apply dinv_stepsA; [exact Hd2| lia]).
  unfold arm_room, ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, FRAME_OUT_A, NB_MAX_A in *. cbn.
  split; [lia| split; [lia| split; [lia| split; [lia| split; [exact Hd3| lia]]]]].
Qed.

(** ... and after it, the loop invariant at pc := frame_end *)
Lemma fl_factsA : forall nb d raw d3, LInvA nb d -> loop_live d = true ->
  fl_relA raw (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1)) d3 ->
  LInvA nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d raw d3 HLI Hlive (r & d4 & Hr & Hd4 & AF & ->).
  pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  pose proof (fl_preA nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct HLI as [Hd Hnb Hsm Han Hob Hnc Hnf].
  destruct AF. cbn in *.
  pose proof (account_frameA d4 raw r) as AFr. cbv zeta in AFr. destruct AFr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  assert (Hd5 : dinv (account_funA raw r d4)) by (apply dinv_accountA; [exact Hd4| lia| lia| lia]).
  split; [| rewrite ?C1, ?C2, ?C3; repeat split; try congruence].
  - constructor; cbn; rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; unfold ARM_TICKS_MAX, FRAME_OUT_A, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia.
    apply dinv_pcfeA. exact Hd5.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold account_funA. destruct (norm_rc_casesA r) as [En|[En|En]]; rewrite En; cbn; congruence.
Qed.

Lemma LInvA_nb_mono : forall nb nb' d, LInvA nb d -> nb <= nb' <= NB_MAX_A -> LInvA nb' d.
Proof. intros nb nb' d [A1 A2 A3 A4 A5 A6 A7] H. constructor; try assumption; lia. Qed.

(* ===================================================================== *)
(** ** What the post-loop part of a repeat keeps *)
(* ===================================================================== *)
Record pkeepA (d0 d : DS) : Prop := mkPkeepA {
  pk_alloc_n : d_alloc_n d = d_alloc_n d0;  pk_arena : d_arena d = d_arena d0;  pk_prog : d_prog d = d_prog d0;  pk_cfg : d_cfg d = d_cfg d0;
  pk_repeats : d_repeats d = d_repeats d0;  pk_terse : d_terse d = d_terse d0;  pk_step_max : d_step_max d = d_step_max d0;
  pk_sched32 : d_sched32 d = d_sched32 d0 }.
Lemma pkeepA_refl : forall d, pkeepA d d.  Proof. intros d; constructor; reflexivity. Qed.
Lemma pkeepA_trans : forall d0 d1 d2, pkeepA d0 d1 -> pkeepA d1 d2 -> pkeepA d0 d2.
Proof. intros d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence. Qed.

Lemma hclear_relA_pkeep : forall i d d', hclear_relA i d d' -> pkeepA d d' /\ length (d_h d') = length (d_h d)
  /\ nthN i (d_h d') h_empty = h_empty /\ (forall j, j <> i -> nthN j (d_h d') h_empty = nthN j (d_h d) h_empty).
Proof.
  intros i d d' HR. pose proof (hclear_relA_slots i d d' HR) as (S1 & S2 & S3).
  split; [| auto]. destruct HR as [[_ ->]|[_ [E _]]]; [apply pkeepA_refl|]. rewrite E. destruct d; constructor; reflexivity.
Qed.
Lemma td1_relA_pkeep : forall k i d d', td1_relA k i d d' -> pkeepA d d' /\ length (d_h d') = length (d_h d).
Proof.
  intros k i d d' HR. unfold td1_relA in HR. destruct (h_kind (nthN i (d_h d) h_empty) =? k).
  - pose proof (hclear_relA_pkeep i d d' HR) as (A & B & _). auto.
  - subst d'. split; [apply pkeepA_refl| reflexivity].
Qed.

Lemma dinv_sd_tA : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.

(* ===================================================================== *)
(** ** The repeat: init (fresh V + dsl_begin), body *)
(* ===================================================================== *)
(** what the caller of target_run guarantees about config and payload *)
Record inputs_okA (config payload : list Z) : Prop := mkInputsOkA {
  io_cfg : Forall (fun b => 0 <= b < 256) config;  io_pay : Forall (fun b => 0 <= b < 256) payload;
  io_cfg_len : zlength config < 2^27;  io_pay_len : zlength payload < 2^27 }.

Definition step_max_okA (step_max : Z) : Prop := step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536.

(** the process-global part of the D-invariant that crosses repeats *)
Record ginvA (nb : Z) (d : DS) : Prop := mkGinvA {
  gi_h : slots_emptyA d;
  gi_sched32 : 0 <= d_sched32 d < 2^32;
  gi_alloc_n : 0 <= d_alloc_n d <= nb;
  gi_nb : 0 <= nb /\ nb + 2^23 <= NB_MAX_A }.

Lemma lxor_byte_u64A : forall a b, 0 <= a < 2^64 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 64) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 64) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.

Lemma seed_of_rangeA : forall c1, 0 <= c1 < 256 -> 0 <= seed_of c1 < 2^64.
Proof.
  intros c1 Hc. unfold seed_of. pose proof (lxor_byte_u64A 0x9E3779B97F4A7C15 c1 ltac:(lia) Hc).
  destruct (Z.lxor _ _ =? 0); lia.
Qed.

(** an arena grant keeps the D-invariant *)
Lemma dinv_zalloc_pushA : forall (d : DS) n p, dinv d -> zalloc_okA Lz n d = true -> dinv (zalloc_pushA Lz n p d).
Proof.
  intros d n p Hd Hok. unfold zalloc_okA in Hok. apply andb_prop in Hok. destruct Hok as [H1 H2].
  apply negb_true_iff in H1. apply negb_true_iff in H2. apply N.ltb_ge in H1. apply N.ltb_ge in H2. cbn in H1, H2.
  pose proof (vw_live _ (di_wf _ Hd)) as HL.
  unfold zalloc_pushA. cbn -[Z.add Z.of_N N.add].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn -[Z.add Z.of_N N.add] in *; try assumption; try lia.
  - rewrite L. unfold arena_total. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** the repeat prologue's result *)
Definition rinit_postA (nb : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) (d' : DS) : Prop :=
  LInvA nb d' /\ d_budget d' = 0 /\ d_step_max d' = step_max /\ d_prog d' = payload /\ d_cfg d' = config /\ d_repeats d' = repeats
  /\ d_terse d' = terse /\ loop_live d' = (0 <? zlength payload) && (0 <? step_max).

Lemma step_max_of_scaleA : forall c0, step_max_okA (Z.shiftl (Z.of_N (DSL_STEPS Lz)) (2 * ((c0 / 8) mod 4))).
Proof.
  intros c0. unfold step_max_okA. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hm.
  assert (E : (c0/8) mod 4 = 0 \/ (c0/8) mod 4 = 1 \/ (c0/8) mod 4 = 2 \/ (c0/8) mod 4 = 3) by lia.
  destruct E as [E|[E|[E|E]]]; rewrite E; cbn; auto.
Qed.

Section PureL.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma dinv_freshA : forall config payload repeats terse step_max out arena_calls t nb (d : DS),
    inputs_okA config payload -> 1 <= repeats <= 4 -> step_max_okA step_max -> ginvA nb d -> d_blocks d = [] ->
    dinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) arena_calls (d_blocks d) t).
  Proof.
    intros config payload repeats terse step_max out arena_calls t nb d [C P CL PL] Hr Hs [GH GS GA GNB] HB0.
    unfold step_max_okA in Hs.
    pose proof (seed_of_rangeA (nth 1 config 0)) as SR.
    assert (Hc1 : 0 <= nth 1 config 0 < 256).
    { destruct (nth_in_or_default 1 config 0) as [Hin| ->]; [| lia]. rewrite Forall_forall in C. apply C. exact Hin. }
    specialize (SR Hc1).
    unfold NB_MAX_A in GNB.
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

  (** V.arena = NULL; V.live = 0; then the summary line *)
  Definition summary_stateA (rep : Z) (d0 : DS) : DS :=
    let d5 := sd_live (sd_arena d0 []) 0 in sd_out d5 (summary_lineD TGT rep d5 :: d_out d5).

  Lemma dinv_summaryA : forall rep d, dinv d -> dinv (summary_stateA rep d).
  Proof.
    intros rep d [W L A H00 HBY HID]. unfold summary_stateA. destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    all: constructor.
  Qed.
End PureL.

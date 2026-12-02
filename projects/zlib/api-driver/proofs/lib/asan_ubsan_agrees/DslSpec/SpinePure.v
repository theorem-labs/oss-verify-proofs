(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KLink KEv KEvP ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Section SpinePure.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD zkill_def zkill_inf libinv.
  (** op 27 (mutate) is CONCRETE ([op_mutateD]); its model contract has the shape of [am_specP] and is proved in
      DslSpec/MutateFacts.v from the [li_*]/[ak_*] fields — a hypothesis of this section until then *)
  Hypothesis H27 : forall (d : dstate bptr zt zobj) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).

  (** the standing invariant of the model passes: the VM's part and the library's *)
  Definition dinv2 (d : DS) : Prop := dinv d /\ libinv d.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).
  Implicit Types (d : DS).

  (** clearing a slot keeps the D-invariant *)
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

  (** what dsl_hclear does to the D-state: nothing (empty slot) or clear + the destructor's frees *)
  Definition hclear_rel (slot : N) (d0 d' : DS) : Prop :=
    (nthN slot (d_h d0) h_empty = h_empty /\ d' = d0)
    \/ (h_kind (nthN slot (d_h d0) h_empty) <> 0 /\ kill_frame (hclr slot d0) d').

  (** teardown: every step keeps [dinv], the arena and the schedule counter (the destructors only free library blocks);
      the VM-visible effect (slots cleared) is not needed by the model facts *)
  Definition td_keep (d0 d : DS) : Prop := d_alloc_n d = d_alloc_n d0 /\ d_arena d = d_arena d0 /\ d_t d = d_t d0.

  Lemma td_keep_refl : forall d, td_keep d d.
  Proof. intros d. repeat split; reflexivity. Qed.
  Lemma td_keep_trans : forall d0 d1 d2, td_keep d0 d1 -> td_keep d1 d2 -> td_keep d0 d2.
  Proof. intros d0 d1 d2 (A1 & B1 & C1) (A2 & B2 & C2). unfold td_keep. rewrite A2, B2, C2. auto. Qed.
  Lemma hclear_rel_keep : forall slot d0 d', hclear_rel slot d0 d' -> td_keep d0 d'.
  Proof.
    intros slot d0 d' [[_ ->]|[_ [E _]]]; [apply td_keep_refl|]. rewrite E. destruct d0; repeat split; reflexivity.
  Qed.
  (** ... and leaves slot [slot] empty, every other slot as it was *)
  Lemma hclear_rel_slots : forall slot d0 d', hclear_rel slot d0 d' ->
    nthN slot (d_h d') h_empty = h_empty /\ (forall j, j <> slot -> nthN j (d_h d') h_empty = nthN j (d_h d0) h_empty)
    /\ length (d_h d') = length (d_h d0).
  Proof.
    intros slot d0 d' [[E ->]|[_ [E _]]]; [auto|]. rewrite E. destruct d0; cbn. rewrite !nthN_nth, set_nthN_set_nth.
    split; [| split; [intros j Hj; rewrite !nthN_nth| apply length_set_nth]].
    - destruct (Nat.ltb_spec (N.to_nat slot) (length d_h)) as [Hlt|Hge]; [apply nth_set_nth_same; exact Hlt| apply nth_overflow; rewrite length_set_nth; lia].
    - apply nth_set_nth_other. lia.
  Qed.

  (** after teardown every slot is the empty entry *)
  Definition slots_empty (d : DS) : Prop := d_h d = repeatN (DSL_HANDLES Lz) h_empty.

  Lemma slots_empty_of : forall d, length (d_h d) = 16%nat -> (forall j, (j < 16)%N -> nthN j (d_h d) h_empty = h_empty) -> slots_empty d.
  Proof.
    intros d Hlen Hall. unfold slots_empty. rewrite repeatN_repeat. cbn [DSL_HANDLES Lz N.to_nat Pos.to_nat Pos.iter_op Nat.add].
    apply (nth_ext _ _ h_empty h_empty); [rewrite repeat_length; exact Hlen|]. intros n Hn.
    rewrite nth_repeat. specialize (Hall (N.of_nat n) ltac:(lia)). rewrite nthN_nth, Nat2N.id in Hall. exact Hall.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** VM-frame relation: what the VM's own code (reads, notes, check counters) does to the D-state *)
  (* ----------------------------------------------------------------- *)
  (** [vf k c f d d']: from [d] to [d'] by cursor reads, at most [k] note lines, at most [c] n_chk bumps, at most [f] n_fail bumps *)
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

  (** [dinv] along a VM frame: only headroom for the bumped counters is needed *)
  Lemma dinv_vf : forall k c f d d', dinv d -> vf k c f d d' -> 0 <= k -> 0 <= c -> 0 <= f ->
    d_out_bytes d + 239 * k < 2^63 -> d_n_chk d + c < 2^63 -> d_n_fail d + f < 2^63 -> dinv d'.
  Proof.
    intros k c f d d' [W L A H00 HBY HID] V Hk Hc Hf Ho Hn Hnf. destruct V. destruct W.
    constructor; [constructor| | | | |]; try congruence; try lia.
    all: rewrite ?vf_prog0, ?vf_op_off0, ?vf_fe0; lia.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** VM steps as [vf] triples *)
  (* ----------------------------------------------------------------- *)

  Lemma vf_dheld : forall k c f d d', vf k c f d d' -> dheld d' = dheld d.
  Proof. intros k c f d d' V. unfold dheld, held. rewrite (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V). reflexivity. Qed.
  Lemma vf_held : forall k c f d d', vf k c f d d' -> held d' = held d.
  Proof. intros k c f d d' V. unfold held. rewrite (vf_arena _ _ _ _ _ V), (vf_blocks _ _ _ _ _ V). reflexivity. Qed.

  Lemma vnote_upd_vf : forall L line (d0 : DS), Z.of_N (N.pred (DSL_LINE_MAX L)) <= 239 -> Z.of_N (DSL_OUT_MAX L) <= 262144 ->
    vf 1 0 0 d0 (vnote_upd L false line d0).
  Proof.
    intros L line d0 HL HO. pose proof (zlength_note_clip L line) as Hn.
    assert (Hn0 : 0 <= zlength (note_clip L line)) by (unfold zlength; lia).
    unfold vnote_upd. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N].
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

  (* ----------------------------------------------------------------- *)
  (** *** the loop invariant and one frame *)
  (* ----------------------------------------------------------------- *)
  Definition FRAME_OUT : Z := 239 * 81.     (** bytes one frame adds to out_bytes at most: 17 VM lines or 64 arm lines *)
  Definition NB_MAX : Z := 2^30.            (** the schedule tick counter entering a repeat stays below this *)

  (** what the glue knows at the loop head, beyond [dinv]: headroom accounting by the frame budget *)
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

  (** the library invariant is blind to the VM's own updates *)
  Ltac libvm Hl := eapply (li_vm _ _ _ _ AM); [exact Hl| reflexivity| reflexivity| reflexivity].
  Lemma libinv_vf : forall k c f d d', libinv d -> vf k c f d d' -> libinv d'.
  Proof. intros k c f d d' Hl V. eapply (li_vm _ _ _ _ AM); [exact Hl| exact (vf_h _ _ _ _ _ V)| exact (vf_t _ _ _ _ _ V)| exact (vf_blocks _ _ _ _ _ V)]. Qed.

  (** the frame header: op_off := pc, pc := after the header, fe := frame end *)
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

  (** the accounting block's effect as a function, and its invariant *)
  Definition account_fun (opn r : Z) (d : DS) : DS :=
    let last := norm_rc r in
    let d := sd_digest (sd_last_rc d last) (fnv_fold (d_digest d) [opn; last]) in
    if last =? DSL_OK then sd_n_ok d (d_n_ok d + 1)
    else if last =? DSL_LIBERR then sd_saw_liberr (sd_n_liberr d (d_n_liberr d + 1)) true
    else sd_n_skip d (d_n_skip d + 1).

  (** what the machine glue needs to know about a LIBRARY FRAME's result [d'] (su's frag_FL post; rl's arm_postP on P, where the
      arm's exit label is after the accounting block): some return code and some arm-shaped intermediate state, then the accounting *)
  Definition fl_rel (opn : Z) (d3 d' : DS) : Prop :=
    exists rc d4, 0 <= rc <= 2 /\ dinv d4 /\ arm_frame d3 d4 /\ d' = account_fun opn rc d4.
  (** ... and about one teardown iteration "if (h[i].kind == k) dsl_hclear(i)" (su's frag_TD1_body post; TD2_body's is [hclear_rel]) *)
  Definition td1_rel (k : Z) (i : N) (d d' : DS) : Prop :=
    if h_kind (nthN i (d_h d) h_empty) =? k then hclear_rel i d d' else d' = d.

  Lemma accountD_eq : forall opn r, @accountD PState bptr zt zobj opn r = modify (account_fun opn r).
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
    /\ d_out_bytes d' = d_out_bytes d /\ d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_fe d' = d_fe d /\ d_pc d' = d_pc d
    /\ dheld d' = dheld d /\ held d' = held d.
  Proof.
    intros d opn r. unfold account_fun. destruct (norm_rc_cases r) as [E|[E|E]]; rewrite E; cbn -[fnv_fold]; destruct d; cbn; repeat split; reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the repeat: init (fresh V + dsl_begin), body, the repeat loop *)
  (* ----------------------------------------------------------------- *)
  (** what the caller of target_run guarantees about config and payload (cli.c: input < 64 MiB, config_len < 2^15) *)
  Record inputs_ok (config payload : list Z) : Prop := mkInputsOk {
    io_cfg : Forall (fun b => 0 <= b < 256) config;  io_pay : Forall (fun b => 0 <= b < 256) payload;
    io_cfg_len : zlength config < 2^27;  io_pay_len : zlength payload < 2^27 }.

  (** the process-global part of the D-invariant that crosses repeats *)
  Record ginv (nb : Z) (d : DS) : Prop := mkGinv {
    gi_lib : libinv d;
    gi_h : slots_empty d;
    gi_sched32 : 0 <= d_sched32 d < 2^32;
    gi_alloc_n : 0 <= d_alloc_n d <= nb;
    gi_nb : 0 <= nb /\ nb + 2^23 <= NB_MAX }.
  (** at a repeat boundary the library holds no block *)
  Lemma ginv_blocks : forall nb d, ginv nb d -> d_blocks d = [].
  Proof.
    intros nb d [GL GH _ _ _]. apply (li_empty _ _ _ _ AM d GL).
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
    d_blocks d = [] ->   (*            (di_ids): no library block survives a teardown *)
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

  (** ... and the library invariant (the slot table is re-created equal, blocks and scratch state carry over) *)
  Lemma libinv_fresh : forall config payload repeats terse step_max out nb (d : DS), ginv nb d ->
    libinv (fresh_dstate TGT config payload repeats terse step_max out (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)).
  Proof.
    intros config payload repeats terse step_max out nb d [GL GH GS GA GNB].
    eapply (li_vm _ _ _ _ AM); [exact GL| cbn; symmetry; exact GH| reflexivity| reflexivity].
  Qed.

  Lemma slots_empty_nolib : forall d, slots_empty d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d).
  Proof. intros d E. rewrite E, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. Qed.

  (** with every slot empty the library holds nothing and any scratch state satisfies it *)
  Lemma libinv_empty_t : forall d t, libinv d -> slots_empty d -> libinv (sd_t d t).
  Proof.
    intros d t Hl E. pose proof (slots_empty_nolib d E) as F.
    apply (li_init _ _ _ _ AM); [destruct d; exact F|]. destruct d; cbn. exact (li_empty _ _ _ _ AM _ Hl F).
  Qed.

  (** an arena grant keeps the D-invariant (the VM's own blocks are within the caps by construction) *)
  Lemma dinv_zalloc_push : forall (d : DS) n p, dinv d -> zalloc_ok Lz n d = true -> dinv (zalloc_push Lz n p d).
  Proof.
    intros d n p Hd Hok. unfold zalloc_ok in Hok. apply andb_prop in Hok. destruct Hok as [H1 H2].
    apply negb_true_iff in H1. apply negb_true_iff in H2. apply N.ltb_ge in H1. apply N.ltb_ge in H2. cbn in H1, H2.
    pose proof (vw_live _ (di_wf _ Hd)) as HL.
    unfold zalloc_push. cbn -[Z.add Z.of_N N.add].
    destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn -[Z.add Z.of_N N.add] in *; try assumption; try lia.
    - rewrite L. unfold arena_total. lia.
    - constructor; [cbn; lia| exact A].
  Qed.

  Lemma libinv_zalloc_push : forall d n p, libinv d -> libinv (zalloc_push Lz n p d).
  Proof. intros d n p Hl. unfold zalloc_push. libvm Hl. Qed.

  (** the repeat prologue: V re-initialised from the globals, then dsl_begin's four scratch blocks *)
  Definition rinit_post (nb : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) (d' : DS) : Prop :=
    LI nb d' /\ d_budget d' = 0 /\ d_step_max d' = step_max /\ d_prog d' = payload /\ d_cfg d' = config /\ d_repeats d' = repeats
    /\ d_terse d' = terse /\ loop_live d' = (0 <? zlength payload) && (0 <? step_max).

  (** V.arena = NULL; V.live = 0; then the summary line (one fwrite of <= 239 bytes) — entered with the arena already freed *)
  Definition summary_state (rep : Z) (d0 : DS) : DS :=
    let d5 := sd_live (sd_arena d0 []) 0 in sd_out d5 (summary_lineD TGT rep d5 :: d_out d5).

  Lemma zlength_summary_lineD : forall rep d, zlength (summary_lineD TGT rep d) <= PIECE_MAX.
  Proof.
    intros rep d. unfold summary_lineD, zlength. cbn [dtD_limits dtD_name zlib_targetDP zlib_targetD].
    match goal with |- context [ltakeN ?n ?l] => pose proof (length_ltakeN_le n l) end.
    pose proof Lz_line_ok. unfold zlength in *. cbn [dtD_limits zlib_targetDP zlib_targetD] in *. lia.
  Qed.

  (** the rest of the repeat body *)
  Definition rbody_post (nb : Z) (d' : DS) : Prop :=
    dinv d' /\ libinv d' /\ slots_empty d' /\ d_arena d' = [] /\ d_alloc_n d' <= nb + ARM_TICKS_MAX * 65536.

  (** the repeat loop: [ginv] re-established at every repeat head, the tick allowance growing by 2^22 per repeat *)
  Definition step_max_ok (step_max : Z) : Prop := step_max = 1024 \/ step_max = 4096 \/ step_max = 16384 \/ step_max = 65536.

  Lemma ARM_TICKS_rep : ARM_TICKS_MAX * 65536 = 2^22.
  Proof. reflexivity. Qed.

  (** target_run as a whole, from the caller's blocks [X] (cli.c's input buffer): no leaf, every node safe, and at the end the
      library's leaked blocks (if any) plus [X] are what is held *)
  Lemma step_max_of_scale : forall c0, step_max_ok (Z.shiftl (Z.of_N (DSL_STEPS Lz)) (2 * ((c0 / 8) mod 4))).
  Proof.
    intros c0. unfold step_max_ok. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)) as Hm.
    assert (E : (c0/8) mod 4 = 0 \/ (c0/8) mod 4 = 1 \/ (c0/8) mod 4 = 2 \/ (c0/8) mod 4 = 3) by lia.
    destruct E as [E|[E|[E|E]]]; rewrite E; cbn; auto.
  Qed.

End SpinePure.

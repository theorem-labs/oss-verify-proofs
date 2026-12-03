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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio StepB RSim RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef.   (* J3 (e): OKH's per-stream invariant (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Ltac cbnp := cbn [Datatypes.fst Datatypes.snd].

Create HintDb rdmap discriminated.
(* ===================================================================== *)
(** ** The pointer map of a D-state and its projection laws *)
(* ===================================================================== *)
Definition dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : dstate B T H :=
  mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (map (fun b => (f (fst b), snd b)) (d_arena d)) (d_live d) (d_arena_calls d) (d_h d) (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (d_blocks d)) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).

Lemma d_prog_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_prog (dmap f d) = d_prog d. Proof. reflexivity. Qed.
Lemma d_pc_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_pc (dmap f d) = d_pc d. Proof. reflexivity. Qed.
Lemma d_op_off_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_op_off (dmap f d) = d_op_off d. Proof. reflexivity. Qed.
Lemma d_fe_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_fe (dmap f d) = d_fe d. Proof. reflexivity. Qed.
Lemma d_cfg_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_cfg (dmap f d) = d_cfg d. Proof. reflexivity. Qed.
Lemma d_repeats_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_repeats (dmap f d) = d_repeats d. Proof. reflexivity. Qed.
Lemma d_terse_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_terse (dmap f d) = d_terse d. Proof. reflexivity. Qed.
Lemma d_step_max_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_step_max (dmap f d) = d_step_max d. Proof. reflexivity. Qed.
Lemma d_budget_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_budget (dmap f d) = d_budget d. Proof. reflexivity. Qed.
Lemma d_steps_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_steps (dmap f d) = d_steps d. Proof. reflexivity. Qed.
Lemma d_n_ok_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_ok (dmap f d) = d_n_ok d. Proof. reflexivity. Qed.
Lemma d_n_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_liberr (dmap f d) = d_n_liberr d. Proof. reflexivity. Qed.
Lemma d_n_skip_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_skip (dmap f d) = d_n_skip d. Proof. reflexivity. Qed.
Lemma d_saw_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_saw_liberr (dmap f d) = d_saw_liberr d. Proof. reflexivity. Qed.
Lemma d_last_rc_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_last_rc (dmap f d) = d_last_rc d. Proof. reflexivity. Qed.
Lemma d_n_chk_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_chk (dmap f d) = d_n_chk d. Proof. reflexivity. Qed.
Lemma d_n_fail_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_fail (dmap f d) = d_n_fail d. Proof. reflexivity. Qed.
Lemma d_failed_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_failed (dmap f d) = d_failed d. Proof. reflexivity. Qed.
Lemma d_alloc_base_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_alloc_base (dmap f d) = d_alloc_base d. Proof. reflexivity. Qed.
Lemma d_out_bytes_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out_bytes (dmap f d) = d_out_bytes d. Proof. reflexivity. Qed.
Lemma d_out_written_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out_written (dmap f d) = d_out_written d. Proof. reflexivity. Qed.
Lemma d_digest_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_digest (dmap f d) = d_digest d. Proof. reflexivity. Qed.
Lemma d_out_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out (dmap f d) = d_out d. Proof. reflexivity. Qed.
Lemma d_rng_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_rng (dmap f d) = d_rng d. Proof. reflexivity. Qed.
Lemma d_live_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_live (dmap f d) = d_live d. Proof. reflexivity. Qed.
Lemma d_arena_calls_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_arena_calls (dmap f d) = d_arena_calls d. Proof. reflexivity. Qed.
Lemma d_h_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_h (dmap f d) = d_h d. Proof. reflexivity. Qed.
Lemma d_bits_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_bits (dmap f d) = d_bits d. Proof. reflexivity. Qed.
Lemma d_nbits_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_nbits (dmap f d) = d_nbits d. Proof. reflexivity. Qed.
Lemma d_sched32_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_sched32 (dmap f d) = d_sched32 d. Proof. reflexivity. Qed.
Lemma d_alloc_n_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_alloc_n (dmap f d) = d_alloc_n d. Proof. reflexivity. Qed.
Lemma d_t_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_t (dmap f d) = d_t d. Proof. reflexivity. Qed.
Lemma sd_prog_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_prog (dmap f d) x = dmap f (sd_prog d x). Proof. reflexivity. Qed.
Lemma sd_pc_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_pc (dmap f d) x = dmap f (sd_pc d x). Proof. reflexivity. Qed.
Lemma sd_op_off_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_op_off (dmap f d) x = dmap f (sd_op_off d x). Proof. reflexivity. Qed.
Lemma sd_fe_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_fe (dmap f d) x = dmap f (sd_fe d x). Proof. reflexivity. Qed.
Lemma sd_cfg_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_cfg (dmap f d) x = dmap f (sd_cfg d x). Proof. reflexivity. Qed.
Lemma sd_repeats_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_repeats (dmap f d) x = dmap f (sd_repeats d x). Proof. reflexivity. Qed.
Lemma sd_terse_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_terse (dmap f d) x = dmap f (sd_terse d x). Proof. reflexivity. Qed.
Lemma sd_step_max_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_step_max (dmap f d) x = dmap f (sd_step_max d x). Proof. reflexivity. Qed.
Lemma sd_budget_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_budget (dmap f d) x = dmap f (sd_budget d x). Proof. reflexivity. Qed.
Lemma sd_steps_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_steps (dmap f d) x = dmap f (sd_steps d x). Proof. reflexivity. Qed.
Lemma sd_n_ok_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_ok (dmap f d) x = dmap f (sd_n_ok d x). Proof. reflexivity. Qed.
Lemma sd_n_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_liberr (dmap f d) x = dmap f (sd_n_liberr d x). Proof. reflexivity. Qed.
Lemma sd_n_skip_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_skip (dmap f d) x = dmap f (sd_n_skip d x). Proof. reflexivity. Qed.
Lemma sd_saw_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_saw_liberr (dmap f d) x = dmap f (sd_saw_liberr d x). Proof. reflexivity. Qed.
Lemma sd_last_rc_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_last_rc (dmap f d) x = dmap f (sd_last_rc d x). Proof. reflexivity. Qed.
Lemma sd_n_chk_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_chk (dmap f d) x = dmap f (sd_n_chk d x). Proof. reflexivity. Qed.
Lemma sd_n_fail_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_fail (dmap f d) x = dmap f (sd_n_fail d x). Proof. reflexivity. Qed.
Lemma sd_failed_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_failed (dmap f d) x = dmap f (sd_failed d x). Proof. reflexivity. Qed.
Lemma sd_alloc_base_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_alloc_base (dmap f d) x = dmap f (sd_alloc_base d x). Proof. reflexivity. Qed.
Lemma sd_out_bytes_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out_bytes (dmap f d) x = dmap f (sd_out_bytes d x). Proof. reflexivity. Qed.
Lemma sd_out_written_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out_written (dmap f d) x = dmap f (sd_out_written d x). Proof. reflexivity. Qed.
Lemma sd_digest_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_digest (dmap f d) x = dmap f (sd_digest d x). Proof. reflexivity. Qed.
Lemma sd_out_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out (dmap f d) x = dmap f (sd_out d x). Proof. reflexivity. Qed.
Lemma sd_rng_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_rng (dmap f d) x = dmap f (sd_rng d x). Proof. reflexivity. Qed.
Lemma sd_live_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_live (dmap f d) x = dmap f (sd_live d x). Proof. reflexivity. Qed.
Lemma sd_arena_calls_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_arena_calls (dmap f d) x = dmap f (sd_arena_calls d x). Proof. reflexivity. Qed.
Lemma sd_h_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_h (dmap f d) x = dmap f (sd_h d x). Proof. reflexivity. Qed.
Lemma sd_bits_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_bits (dmap f d) x = dmap f (sd_bits d x). Proof. reflexivity. Qed.
Lemma sd_nbits_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_nbits (dmap f d) x = dmap f (sd_nbits d x). Proof. reflexivity. Qed.
Lemma sd_sched32_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_sched32 (dmap f d) x = dmap f (sd_sched32 d x). Proof. reflexivity. Qed.
Lemma sd_alloc_n_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_alloc_n (dmap f d) x = dmap f (sd_alloc_n d x). Proof. reflexivity. Qed.
Lemma sd_t_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_t (dmap f d) x = dmap f (sd_t d x). Proof. reflexivity. Qed.
#[export] Hint Rewrite @d_prog_dmap @d_pc_dmap @d_op_off_dmap @d_fe_dmap @d_cfg_dmap @d_repeats_dmap @d_terse_dmap @d_step_max_dmap @d_budget_dmap @d_steps_dmap @d_n_ok_dmap @d_n_liberr_dmap @d_n_skip_dmap @d_saw_liberr_dmap @d_last_rc_dmap @d_n_chk_dmap @d_n_fail_dmap @d_failed_dmap @d_alloc_base_dmap @d_out_bytes_dmap @d_out_written_dmap @d_digest_dmap @d_out_dmap @d_rng_dmap @d_live_dmap @d_arena_calls_dmap @d_h_dmap @d_bits_dmap @d_nbits_dmap @d_sched32_dmap @d_alloc_n_dmap @d_t_dmap : rdmap.
#[export] Hint Rewrite @sd_prog_dmap @sd_pc_dmap @sd_op_off_dmap @sd_fe_dmap @sd_cfg_dmap @sd_repeats_dmap @sd_terse_dmap @sd_step_max_dmap @sd_budget_dmap @sd_steps_dmap @sd_n_ok_dmap @sd_n_liberr_dmap @sd_n_skip_dmap @sd_saw_liberr_dmap @sd_last_rc_dmap @sd_n_chk_dmap @sd_n_fail_dmap @sd_failed_dmap @sd_alloc_base_dmap @sd_out_bytes_dmap @sd_out_written_dmap @sd_digest_dmap @sd_out_dmap @sd_rng_dmap @sd_live_dmap @sd_arena_calls_dmap @sd_h_dmap @sd_bits_dmap @sd_nbits_dmap @sd_sched32_dmap @sd_alloc_n_dmap @sd_t_dmap : rdmap.

Lemma d_arena_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_arena (dmap f d) = map (fun b => (f (fst b), snd b)) (d_arena d).
Proof. reflexivity. Qed.
Lemma d_blocks_dmap {A B T H} (f : A -> B) (d : dstate A T H) :
  d_blocks (dmap f d) = map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (d_blocks d).
Proof. reflexivity. Qed.
#[export] Hint Rewrite @d_arena_dmap @d_blocks_dmap : rdmap.

(* ===================================================================== *)
(** ** The judgement *)
(* ===================================================================== *)
(** the request bound of the lockstep pass (            raised from RSimProg.REQMAX = 2^29-2^16 so that inflate's lazy window
    request 32 + (1 << wbits mod 2^32) passes with wbits unconstrained; PTotal.raw_malloc_STOT only needs n < 2^63 - 4097) *)
Definition REQMAXD : Z := 2^40.
Lemma REQMAX_le_D : REQMAX <= REQMAXD.  Proof. unfold REQMAX, REQMAXD. lia. Qed.

(** J3 (e): the library's request bound, ArmSpec.LIBREQ_MAX (not imported here; ZArmsFactsR.LIBREQ_D_eq ties the two) *)
Definition LIBREQ_D : Z := 8388640.

(** J3 (e) (the 10-30        RXcap       ;          's shape        and fit       ): THE CAPACITY LAWS, one record, passed
    explicitly. [RXcap X n]: a malloc pair of [n] over the held pairs [X] is within the second allocator's caps (OwnA r4's
    RXcap_A at the ASan instance). [CAP live A B E]: what a D-state's allocation fields allow (its live counter, its arena
    chain, the library's blocks) together with the caller's pairs [E]. [LROOM l c]: a library of [l] blocks has room for
    [c] more grants (the budget an arm's lockstep proof carries). All three are True at the U / P instance. *)
Record CapLaws {P1 P2 : Type} (RXcap : list (P1 * P2 * Z) -> Z -> Prop)
    (CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop)
    (LROOM : nat -> Z -> Prop) : Prop := mkCapLaws {
  (** the arena site: dsl.c's own two checks at a grant of [n] (dsl_zalloc's, verbatim: n <= DSL_BUF_MAX, live + header
      + n <= DSL_LIVE_MAX), at the zlib target's limits [Lz]; the grant keeps CAP; the release (arena := NULL; live := 0)
      keeps it *)
  cl_DH_arena : forall live A B E n, CAP live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
    (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N -> RXcap (A ++ map snd B ++ E) (Z.of_N (DSL_ARENA_HDR Lz + n));
  cl_CAP_push : forall live A B E pq n, CAP live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
    (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
    CAP (live + Z.of_N (DSL_ARENA_HDR Lz + n)) ((pq, Z.of_N (DSL_ARENA_HDR Lz + n)) :: A) B E;
  cl_CAP_release : forall live A B E, CAP live A B E -> CAP 0 [] B E;
  (** the library site (ZArmsFactsR's replay): a zlib grant of [req] bytes with room for one more block; the grant
      joins the library; a library that loses blocks keeps CAP *)
  cl_DH_lib : forall live A B E req, CAP live A B E -> LROOM (length B) 1 -> 1 <= req <= LIBREQ_D ->
    RXcap (A ++ map snd B ++ E) req;
  cl_CAP_lpush : forall live A B E b pq req, CAP live A B E -> LROOM (length B) 1 -> 1 <= req <= LIBREQ_D ->
    CAP live A ((b, (pq, req)) :: B) E;
  cl_CAP_sub : forall live A B B' E, incl (map snd B') (map snd B) -> (length B' <= length B)%nat ->
    CAP live A B E -> CAP live A B' E;
  (** the room: fewer grants, more blocks for one grant, fewer blocks *)
  cl_LROOM_mono : forall l c c', 0 <= c' <= c -> LROOM l c -> LROOM l c';
  cl_LROOM_push : forall l c, 0 <= c -> LROOM l (1 + c) -> LROOM (S l) c;
  cl_LROOM_rem : forall l l' c, (l' <= l)%nat -> LROOM l c -> LROOM l' c
}.
Arguments cl_DH_arena {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_push {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_release {P1 P2 RXcap CAP LROOM}.
Arguments cl_DH_lib {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_lpush {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_sub {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_mono {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_push {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_rem {P1 P2 RXcap CAP LROOM}.

(** J3 (e) (c), the value-fact route (                       ): every handle's zlib object satisfies the per-stream
    invariant OIdef.OI_D (a deflate state's legality and sizes; an inflate state's mode and window bits). The arm
    interface's one extra premise, given at every arm boundary by (d) from side 1's libinv, in the same conjunction as the
    library count; an arm reads it through want_def / want_inf's result *)
Definition OKH (hs : list (handle zobj)) : Prop :=
  Forall (fun e => match h_p e with Some o => OIdef.OI_D o | None => True end) hs.
(** J3 (e) (c) / (d): the library grants one arm may make, the room the arm interface field asks (          FIT       ,
    condition (ii): every arm cites this name; arm 12, def_copy = want_def + deflateCopy, is the largest at 10). The ASan
    instance shows LIB_CAP + ARM_ROOM <= LIBB once, with its CapLaws *)
Definition ARM_ROOM : Z := 10.

Section RSimD.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
(** the stdout lenses *)
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Hypothesis get_set1 : forall v s, get1 (set1 v s) = v.
Hypothesis set_set1 : forall v w s, set1 v (set1 w s) = set1 v s.
Hypothesis set_get1 : forall s, set1 (get1 s) s = s.
Hypothesis get_set2 : forall v s, get2 (set2 v s) = v.
Hypothesis set_set2 : forall v w s, set2 v (set2 w s) = set2 v s.
Hypothesis set_get2 : forall s, set2 (get2 s) s = s.
(** the allocators *)
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
(** the block-pair-indexed relation and its laws *)
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(**            (set-15, patches 13x / 14x / 17x end the run on refusal): an exit in lockstep needs the two models running,
    with the same fd tables and file systems (Spec/RSimProg.exit_node_sim's [Rmodels], model invariants dropped) *)
Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.   (*         m_fsys (       sp1's FdNodes) *)

#[local] Abbreviation rsim := (rsim step1 step2 nexit nexit Phi1 Phi2).
#[local] Abbreviation rsimeq := (rsimeq step1 step2 Phi1 Phi2).

(** a malloc pair: never refused on either side (the global facts [Phi] make both allocators total), the pair joins [X] *)
Definition QM (X : list (P1 * P2 * Z)) (n : Z) (r1 : option P1) (r2 : option P2) : rel S1 S2 :=
  match r1, r2 with
  | Some p, Some q => RX ((p, q, n) :: X)
  | _, _ => fun _ _ _ _ => False
  end.
(** J3 (e): the capacity side of the allocators (the record [CapLaws] above): HM asks [RXcap], RW carries [CAP] *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim (RX X) (malloc1 n) (malloc2 n) (QM X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

(* ------------------------------------------------------------------- *)
(** *** D-level: the paired witness *)
Section Generic.
Context {T H : Type}.
#[local] Abbreviation W := (dstate (P1 * P2) T H).
#[local] Abbreviation D1 := (dstate P1 T H).
#[local] Abbreviation D2 := (dstate P2 T H).
#[local] Abbreviation MD1 := (MD S1 P1 T H).
#[local] Abbreviation MD2 := (MD S2 P2 T H).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

(** the paired blocks a D-state holds: the arena chain, then the library's blocks *)
Definition wblocks w : list (P1 * P2 * Z) := d_arena w ++ map snd (d_blocks w).
(** J3 (e): the allocation fields CAP reads *)
Definition wfields w : Z * list (P1 * P2 * Z) * list (N * (P1 * P2 * Z)) := (d_live w, d_arena w, d_blocks w).
(** the relation at a D-level cut: the VM's pairs, then the caller's ([E]: cli.c's input buffer); J3 (e): and CAP *)
Definition RW E w : rel S1 S2 :=
  fun s1 mo1 s2 mo2 => RX (wblocks w ++ E) s1 mo1 s2 mo2 /\ CAP (d_live w) (d_arena w) (d_blocks w) E.
Lemma RW_fields E w w' s1 mo1 s2 mo2 : wfields w' = wfields w -> RW E w s1 mo1 s2 mo2 -> RW E w' s1 mo1 s2 mo2.
Proof.
  unfold wfields, RW, wblocks. intros HFe [HR HC]. injection HFe as E1 E2 E3. rewrite E1, E2, E3. split; assumption.
Qed.

Definition QW {A1 A2} E (QA : W -> A1 -> A2 -> Prop) : A1 * D1 -> A2 * D2 -> rel S1 S2 :=
  fun r1 r2 s1 mo1 s2 mo2 => exists w', QA w' (fst r1) (fst r2) /\ snd r1 = dmap fst w' /\ snd r2 = dmap snd w' /\ RW E w' s1 mo1 s2 mo2.
Definition eqA {A} : W -> A -> A -> Prop := fun _ a1 a2 => a1 = a2.

Definition RSDat {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop :=
  rsim (RW E w) (m1 (dmap fst w)) (m2 (dmap snd w)) (QW E QA).
Definition RSDg {A1 A2} (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop := forall E w, RSDat E w m1 m2 QA.
Definition RSD {A} (m1 : MD1 A) (m2 : MD2 A) : Prop := RSDg m1 m2 eqA.

(* ------------------------------------------------------------------- *)
(** *** Structural rules *)
Lemma RSDat_post {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA QA' : W -> A1 -> A2 -> Prop) :
  RSDat E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> QA' w' a1 a2) -> RSDat E w m1 m2 QA'.
Proof.
  intros Hm HQ. eapply rsim_post; [exact Hm|]. intros [a1 d1] [a2 d2] ? ? ? ? (w' & H1 & H2 & H3 & H4). exists w'. auto.
Qed.

(** [rsim] only looks at the two computations pointwise in the start state *)
Lemma rsim_extm {A B} (R : rel S1 S2) (m1 m1' : Monad.M S1 A) (m2 m2' : Monad.M S2 B) Q :
  (forall s, m1 s = m1' s) -> (forall s, m2 s = m2' s) -> rsim R m1' m2' Q -> rsim R m1 m2 Q.
Proof.
  intros E1 E2 [H12 H21]. split.
  - intros sa moa sb mob HR Ga Gb. rewrite E1, E2 in *. exact (H12 sa moa sb mob HR Ga Gb).
  - intros sb mob sa moa HR Gb Ga. rewrite E1, E2 in *. exact (H21 sb mob sa moa HR Gb Ga).
Qed.

Lemma RSDat_ret {A} E w (a : A) : RSDat E w (retD a) (retD a) eqA.
Proof. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [reflexivity| reflexivity| reflexivity| exact HR]. Qed.
Lemma RSD_ret {A} (a : A) : RSD (retD a) (retD a).
Proof. intros E w. apply RSDat_ret. Qed.
Lemma RSD_ret' {A} (a : A) : RSD (ret a) (ret a).
Proof. intros E w. apply RSDat_ret. Qed.

Lemma RSDat_retg {A1 A2} E w (a1 : A1) (a2 : A2) (QA : W -> A1 -> A2 -> Prop) : QA w a1 a2 -> RSDat E w (retD a1) (retD a2) QA.
Proof. intros HQ. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [exact HQ| reflexivity| reflexivity| exact HR]. Qed.

Lemma RSDat_unr {A1 A2} E w (QA : W -> A1 -> A2 -> Prop) : RSDat E w (unrD (A:=A1)) (unrD (A:=A2)) QA.
Proof. apply rsim_munr. Qed.
Lemma RSD_unr {A} : RSD (unrD (A:=A)) (unrD (A:=A)).
Proof. intros E w. apply RSDat_unr. Qed.

Lemma RSDat_bind {A1 A2 B1 B2} E w (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDat E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> RSDat E w' (k1 a1) (k2 a2) QB) ->
  RSDat E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm Hk. unfold RSDat, bindD. eapply rsim_bind; [exact Hm|]. intros [a1 d1] [a2 d2]. unfold QW. cbnp.
  apply rsim_exI. intros w'. apply rsim_pure. intros HQ. apply rsim_pure. intros ->. apply rsim_pure. intros ->. exact (Hk _ _ _ HQ).
Qed.
Lemma RSD_bind {A B} (m1 : MD1 A) (m2 : MD2 A) (k1 : A -> MD1 B) (k2 : A -> MD2 B) :
  RSD m1 m2 -> (forall a, RSD (k1 a) (k2 a)) -> RSD (bindD m1 k1) (bindD m2 k2).
Proof. intros Hm Hk E w. eapply RSDat_bind; [apply Hm|]. intros w' a1 a2 <-. apply Hk. Qed.
(** the uniform chain step: an [eqA] first half, then the same continuation argument *)
Lemma RSDat_bind_eq {A B1 B2} E w (m1 : MD1 A) (m2 : MD2 A) (k1 : A -> MD1 B1) (k2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 eqA -> (forall w' a, RSDat E w' (k1 a) (k2 a) QB) -> RSDat E w (bindD m1 k1) (bindD m2 k2) QB.
Proof. intros Hm Hk. eapply RSDat_bind; [exact Hm|]. intros w' a1 a2 <-. apply Hk. Qed.

(** reading the D-state: the continuations see the two projections of the witness *)
Lemma RSDat_getD_bind {B1 B2} E w (k1 : D1 -> MD1 B1) (k2 : D2 -> MD2 B2) QB :
  RSDat E w (k1 (dmap fst w)) (k2 (dmap snd w)) QB -> RSDat E w (bindD getD k1) (bindD getD k2) QB.
Proof.
  intros Hk. eapply (RSDat_bind E w getD getD k1 k2 (fun w' d1 d2 => w' = w /\ d1 = dmap fst w /\ d2 = dmap snd w)).
  - apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| exact HR].
  - intros w' d1 d2 (-> & -> & ->). exact Hk.
Qed.

(* [comment removed for export]
 *)
Lemma RSDat_pureG {A} E w (m1 : MD1 A) (m2 : MD2 A) (mw : MD unit (P1 * P2) T H A) (r : A * W) :
  mw w tt = Ret (Ok (r, tt)) ->
  m1 (dmap fst w) = mret (fst r, dmap fst (snd r)) -> m2 (dmap snd w) = mret (fst r, dmap snd (snd r)) ->
  wfields (snd r) = wfields w ->
  RSDat E w m1 m2 eqA.
Proof.
  intros _ H1 H2 HB. unfold RSDat. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists (snd r). cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(** an action of the underlying program monads, related with [RW] kept *)
Lemma RSDat_liftP {A1 A2} E w (ma : Monad.M S1 A1) (mb : Monad.M S2 A2) (QA : W -> A1 -> A2 -> Prop) :
  rsim (RW E w) ma mb (fun a b s1 mo1 s2 mo2 => QA w a b /\ RW E w s1 mo1 s2 mo2) ->
  RSDat E w (liftP ma) (liftP mb) QA.
Proof.
  intros Hab. unfold RSDat, liftP. eapply rsim_bind; [exact Hab|]. intros a b. apply rsim_pure. intros HQ.
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. auto.
Qed.

Lemma RSDat_if {A1 A2} (b : bool) E w (m1 m1' : MD1 A1) (m2 m2' : MD2 A2) QA :
  (b = true -> RSDat E w m1 m2 QA) -> (b = false -> RSDat E w m1' m2' QA) ->
  RSDat E w (if b then m1 else m1') (if b then m2 else m2') QA.
Proof. intros H1 H2. destruct b; auto. Qed.


(** an INLINE setter composition / pure step (no branching on the state): the witness is read off the first equation after
    the projection laws put [F1 (dmap fst w)] in the form [dmap fst w'] *)
Lemma RSDat_modify_ext E w (F1 : D1 -> D1) (F2 : D2 -> D2) (w' : W) :
  F1 (dmap fst w) = dmap fst w' -> F2 (dmap snd w) = dmap snd w' -> wfields w' = wfields w ->
  RSDat E w (modifyD F1) (modifyD F2) eqA.
Proof.
  intros H1 H2 HB. unfold RSDat, modifyD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.
Lemma RSDat_pure_ext {A} E w (f1 : D1 -> A * D1) (f2 : D2 -> A * D2) (a : A) (w' : W) :
  f1 (dmap fst w) = (a, dmap fst w') -> f2 (dmap snd w) = (a, dmap snd w') -> wfields w' = wfields w ->
  RSDat E w (pureD f1) (pureD f2) eqA.
Proof.
  intros H1 H2 HB. unfold RSDat, pureD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.
Lemma RSDat_put_ext E w (d1 : D1) (d2 : D2) (w' : W) :
  d1 = dmap fst w' -> d2 = dmap snd w' -> wfields w' = wfields w -> RSDat E w (putD d1) (putD d2) eqA.
Proof.
  intros -> -> HB. unfold RSDat, putD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(** J3 (e): a put that moves the allocation fields, given how [RW] goes across *)
Lemma RSDat_put_gen E w (d1 : D1) (d2 : D2) (w' : W) :
  d1 = dmap fst w' -> d2 = dmap snd w' -> (forall s1 mo1 s2 mo2, RW E w s1 mo1 s2 mo2 -> RW E w' s1 mo1 s2 mo2) ->
  RSDat E w (putD d1) (putD d2) eqA.
Proof.
  intros -> -> HT. unfold RSDat, putD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (HT _ _ _ _ HR).
Qed.

(** the OPENED form of a pure step (after [unfold RSDat; cbv]; case analysis on the shared scrutinees already done) *)
Lemma RSDat_mret {A} E w (a : A) (w' : W) :
  wfields w' = wfields w -> rsim (RW E w) (mret (a, dmap fst w')) (mret (a, dmap snd w')) (QW E eqA).
Proof.
  intros HB. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(* ------------------------------------------------------------------- *)
(** *** J3 (e) (d): THE CONJUNCTION with side 1's own logic (                          writes it,           fits; FIT
            conjoined at the FRAME, with side 1's invariant threaded through the VM loop). A lockstep step whose side-1
    paths all end in a fact keeps that fact in its post: rsim relates side 1's paths to side 2's in both directions, so
    every result it relates is a side-1 path's result *)
Lemma rsim_conj1 {A B} (R : rel S1 S2) (m1 : Monad.M S1 A) (m2 : Monad.M S2 B) (Q : A -> B -> rel S1 S2)
    (P : A -> S1 -> Model -> Prop) :
  rsim R m1 m2 Q ->
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 ->
     forall tr a s1' mo1', tpath step1 (m1 s1) mo1 tr (Ok (a, s1')) mo1' -> P a s1' mo1') ->
  rsim R m1 m2 (fun a b s1 mo1 s2 mo2 => Q a b s1 mo1 s2 mo2 /\ P a s1 mo1).
Proof.
  intros [H12 H21] HP. split.
  - intros s1 mo1 s2 mo2 HR G1 G2. destruct (H12 s1 mo1 s2 mo2 HR G1 G2) as [HPa HE]. split; [| exact HE].
    intros tr ra mo1' Hp. destruct (HPa tr ra mo1' Hp) as (rb & mo2' & Hpb & HRes). exists rb, mo2'. split; [exact Hpb|].
    destruct ra as [|[a s1']], rb as [|[b s2']]; cbn in HRes |- *; try contradiction; try exact I.
    split; [exact HRes| exact (HP s1 mo1 s2 mo2 HR G1 tr a s1' mo1' Hp)].
  - intros s2 mo2 s1 mo1 HR G2 G1. destruct (H21 s2 mo2 s1 mo1 HR G2 G1) as [HPb HE]. split; [| exact HE].
    intros tr rb mo2' Hp. destruct (HPb tr rb mo2' Hp) as (ra & mo1' & Hpa & HRes). exists ra, mo1'. split; [exact Hpa|].
    destruct rb as [|[b s2']], ra as [|[a s1']]; cbn in HRes |- *; try contradiction; try exact I.
    unfold RSim.flQ, RSim.fl in *. split; [exact HRes| exact (HP s1 mo1 s2 mo2 HR G1 tr a s1' mo1' Hpa)].
Qed.

(** side 1's paths of [m] from [d], [s] (under hsim's global facts) all end in [Q] *)
Definition PATHS1 {A} (m : MD1 A) (d : D1) (s : S1) (mo : Model) (Q : A -> D1 -> S1 -> Model -> Prop) : Prop :=
  tglob step1 Phi1 (m d s) mo -> forall tr a d' s' mo', tpath step1 (m d s) mo tr (Ok ((a, d'), s')) mo' -> Q a d' s' mo'.

(** ... at the D level: a fact of side 1's result and D-state *)
Lemma RSDat_conj1 {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) (I : A1 -> D1 -> Prop) :
  RSDat E w m1 m2 QA ->
  (forall s1 mo1 s2 mo2, RW E w s1 mo1 s2 mo2 -> PATHS1 m1 (dmap fst w) s1 mo1 (fun a d' _ _ => I a d')) ->
  RSDat E w m1 m2 (fun w' a1 a2 => QA w' a1 a2 /\ I a1 (dmap fst w')).
Proof.
  intros Hm HI. unfold RSDat in *.
  eapply rsim_post; [apply (rsim_conj1 _ _ _ _ (fun r s1 mo1 => I (fst r) (snd r)) Hm)|].
  - intros s1 mo1 s2 mo2 HR G1 tr [a d1'] s1' mo1' Hp. exact (HI s1 mo1 s2 mo2 HR G1 tr a d1' s1' mo1' Hp).
  - intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 [(w' & HQ & H1 & H2 & HRW) HIa]. exists w'. cbn [Datatypes.fst Datatypes.snd] in *.
    subst d1. splits; [exact HQ| exact HIa| reflexivity| exact H2| exact HRW].
Qed.

(** THE JUDGEMENT WITH A SIDE-1 INVARIANT [I] at the start (side 1's D-state and machine state): the VM loop's layers *)
Definition RSDatI {A1 A2} (I : D1 -> S1 -> Model -> Prop) E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop :=
  rsim (fun s1 mo1 s2 mo2 => RW E w s1 mo1 s2 mo2 /\ I (dmap fst w) s1 mo1) (m1 (dmap fst w)) (m2 (dmap snd w)) (QW E QA).
Lemma RSDatI_of {A1 A2} I E w (m1 : MD1 A1) (m2 : MD2 A2) QA : RSDat E w m1 m2 QA -> RSDatI I E w m1 m2 QA.
Proof. intros Hm. unfold RSDatI. eapply rsim_pre; [exact Hm|]. intros s1 mo1 s2 mo2 [HR _]. exact HR. Qed.
Lemma RSDatI_weaken {A1 A2} (I I' : D1 -> S1 -> Model -> Prop) E w (m1 : MD1 A1) (m2 : MD2 A2) QA :
  (forall d s mo, I d s mo -> I' d s mo) -> RSDatI I' E w m1 m2 QA -> RSDatI I E w m1 m2 QA.
Proof. intros HI Hm. unfold RSDatI in *. eapply rsim_pre; [exact Hm|]. intros s1 mo1 s2 mo2 [HR HJ]. exact (conj HR (HI _ _ _ HJ)). Qed.
Lemma RSDatI_getD_bind {B1 B2} I E w (k1 : D1 -> MD1 B1) (k2 : D2 -> MD2 B2) QB :
  RSDatI I E w (k1 (dmap fst w)) (k2 (dmap snd w)) QB -> RSDatI I E w (bindD getD k1) (bindD getD k2) QB.
Proof.
  intros Hk. unfold RSDatI in *.
  apply (rsim_extm _ _ (k1 (dmap fst w) (dmap fst w)) _ (k2 (dmap snd w) (dmap snd w))); [intros s; reflexivity| intros s; reflexivity| exact Hk].
Qed.
(** a pure fact the invariant gives may be used before the step *)
Lemma RSDatI_pure {A1 A2} I E w (m1 : MD1 A1) (m2 : MD2 A2) QA (P : Prop) :
  (forall s1 mo1, I (dmap fst w) s1 mo1 -> P) -> (P -> RSDatI I E w m1 m2 QA) -> RSDatI I E w m1 m2 QA.
Proof.
  intros HP Hm. unfold RSDatI in *. apply rsim_pointwise. intros s1 mo1 s2 mo2 [HR HI].
  eapply rsim_pre; [exact (Hm (HP s1 mo1 HI))|]. intros s1' mo1' s2' mo2' (-> & -> & -> & ->). exact (conj HR HI).
Qed.
(** THE BIND THAT CONJOINS: the first step's side-1 paths carry the invariant over to its continuation *)
Lemma RSDatI_bind_conj {A1 A2 B1 B2} (I : D1 -> S1 -> Model -> Prop) (I' : D1 -> S1 -> Model -> Prop) E w
    (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDatI I E w m1 m2 QA ->
  (forall s1 mo1, I (dmap fst w) s1 mo1 -> PATHS1 m1 (dmap fst w) s1 mo1 (fun _ d' s' mo' => I' d' s' mo')) ->
  (forall w' a1 a2, QA w' a1 a2 -> RSDatI I' E w' (k1 a1) (k2 a2) QB) ->
  RSDatI I E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm HP Hk. unfold RSDatI, bindD.
  eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => QW E QA r1 r2 s1 mo1 s2 mo2 /\ I' (snd r1) s1 mo1).
  - apply (rsim_conj1 _ _ _ _ (fun r s mo => I' (snd r) s mo) Hm).
    intros s1 mo1 s2 mo2 [_ HI] G1 tr [a d'] s' mo' Hp. exact (HP s1 mo1 HI G1 tr a d' s' mo' Hp).
  - intros [a1 d1] [a2 d2].
    eapply rsim_pre with (R := fun s1 mo1 s2 mo2 => exists w',
        (QA w' a1 a2 /\ d1 = dmap fst w' /\ d2 = dmap snd w') /\ (RW E w' s1 mo1 s2 mo2 /\ I' (dmap fst w') s1 mo1)).
    + apply rsim_exI. intros w'. apply rsim_pure. intros (HQ & -> & ->). exact (Hk w' a1 a2 HQ).
    + intros s1 mo1 s2 mo2 [(w' & HQ & H1 & H2 & HR) HI]. cbn [Datatypes.fst Datatypes.snd] in H1. cbn [Datatypes.fst Datatypes.snd] in H2. cbn [Datatypes.fst Datatypes.snd] in HI. cbn [Datatypes.fst Datatypes.snd] in HQ.
      exists w'. subst d1 d2. split; [split; [exact HQ| split; reflexivity]| exact (conj HR HI)].
Qed.
(** the plain bind: the continuation needs no invariant *)
Lemma RSDatI_bind_drop {A1 A2 B1 B2} (I : D1 -> S1 -> Model -> Prop) E w
    (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDatI I E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> RSDat E w' (k1 a1) (k2 a2) QB) ->
  RSDatI I E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm Hk. eapply (RSDatI_bind_conj I (fun _ _ _ => True)); [exact Hm| intros s1 mo1 _ _ tr a d' s' mo' _; exact Logic.I|].
  intros w' a1 a2 HQ. apply RSDatI_of. exact (Hk w' a1 a2 HQ).
Qed.

(** a pure step / a setter composition that keeps a fact [P] of the witness (rpure's / RSDat_modify_ext's, with [P]) *)
Lemma RSDat_pureG_P {A} E w (m1 : MD1 A) (m2 : MD2 A) (mw : MD unit (P1 * P2) T H A) (r : A * W) (P : W -> Prop) :
  mw w tt = Ret (Ok (r, tt)) ->
  m1 (dmap fst w) = mret (fst r, dmap fst (snd r)) -> m2 (dmap snd w) = mret (fst r, dmap snd (snd r)) ->
  wfields (snd r) = wfields w -> P (snd r) ->
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ P w').
Proof.
  intros _ H1 H2 HB HP. unfold RSDat. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists (snd r). cbnp. splits; try reflexivity; [exact HP| exact (RW_fields E w _ _ _ _ _ HB HR)].
Qed.
Lemma RSDat_modify_P E w (F1 : D1 -> D1) (F2 : D2 -> D2) (w' : W) (P : W -> Prop) :
  F1 (dmap fst w) = dmap fst w' -> F2 (dmap snd w) = dmap snd w' -> wfields w' = wfields w -> P w' ->
  RSDat E w (modifyD F1) (modifyD F2) (fun w'' a1 a2 => a1 = a2 /\ P w'').
Proof.
  intros H1 H2 HB HP. unfold RSDat, modifyD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity; [exact HP| exact (RW_fields E w _ _ _ _ _ HB HR)].
Qed.

(** the witness after an arena grant *)
Definition wpush (p : P1) (q : P2) (total : Z) w : W :=
  sd_arena_calls (sd_live (sd_arena w ((p, q, total) :: d_arena w)) (d_live w + total)) (N.succ (d_arena_calls w)).
End Generic.

(* [comment removed for export] *)
Ltac rhead t := lazymatch t with ?f _ => rhead f | _ => t end.
Ltac rp_case := idtac; lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac rp_side := cbv beta zeta delta [pureD modifyD modify mret ret retD]; autorewrite with rdmap; repeat (progress rp_case); reflexivity.
Ltac rb_side := unfold wfields; cbnp; repeat (progress rp_case); cbnp; autorewrite with rdmap; reflexivity.
Ltac rpure mw := let h := rhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ mw); [reflexivity| rp_side| rp_side| rb_side].
Ltac rext_side := cbv beta zeta delta [modify]; autorewrite with rdmap; reflexivity.
Ltac ropen := unfold RSDat; cbv beta zeta delta [pureD modifyD modify putD ret retD]; autorewrite with rdmap;
              repeat (progress rp_case); apply RSDat_mret; rb_side.
Ltac rmodify := ropen.
Ltac rpurex := ropen.
(* ------------------------------------------------------------------- *)
(** *** DslPrimD: cursor, filler, schedule, handles (pure atoms) *)
Lemma fr_avail_R {T H : Type} : RSD (@fr_avail S1 P1 T H) (@fr_avail S2 P2 T H).
Proof. intros E w. rpure (@fr_avail unit (P1 * P2) T H). Qed.
Lemma get_cfg_R {T H : Type} : RSD (@get_cfg S1 P1 T H) (@get_cfg S2 P2 T H).
Proof. intros E w. rpure (@get_cfg unit (P1 * P2) T H). Qed.
Lemma dsl_u8_R {T H : Type} : RSD (@dsl_u8 S1 P1 T H) (@dsl_u8 S2 P2 T H).
Proof. intros E w. rpure (@dsl_u8 unit (P1 * P2) T H). Qed.
Lemma dsl_rand_R {T H : Type} : RSD (@dsl_rand S1 P1 T H) (@dsl_rand S2 P2 T H).
Proof. intros E w. rpure (@dsl_rand unit (P1 * P2) T H). Qed.
Lemma dsl_fill_R {T H : Type} n : RSD (@dsl_fill S1 P1 T H n) (@dsl_fill S2 P2 T H n).
Proof. intros E w. rpure (@dsl_fill unit (P1 * P2) T H n). Qed.
Lemma aef_alloc_deny_R {T H : Type} : RSD (@aef_alloc_deny S1 P1 T H) (@aef_alloc_deny S2 P2 T H).
Proof. intros E w. rpure (@aef_alloc_deny unit (P1 * P2) T H). Qed.
Lemma aef_alloc_count_R {T H : Type} : RSD (@aef_alloc_count S1 P1 T H) (@aef_alloc_count S2 P2 T H).
Proof. intros E w. rpure (@aef_alloc_count unit (P1 * P2) T H). Qed.
Lemma tget_R {T H : Type} : RSD (@tget S1 P1 T H) (@tget S2 P2 T H).
Proof. intros E w. rpure (@tget unit (P1 * P2) T H). Qed.
Lemma tput_R {T H : Type} t : RSD (@tput S1 P1 T H t) (@tput S2 P2 T H t).
Proof. intros E w. rpure (@tput unit (P1 * P2) T H t). Qed.
Lemma get_handles_R {T H : Type} : RSD (@get_handles S1 P1 T H) (@get_handles S2 P2 T H).
Proof. intros E w. rpure (@get_handles unit (P1 * P2) T H). Qed.
Lemma handle_at_R {T H : Type} i : RSD (@handle_at S1 P1 T H i) (@handle_at S2 P2 T H i).
Proof. intros E w. rpure (@handle_at unit (P1 * P2) T H i). Qed.
Lemma dsl_hset_R {T H : Type} kind is_old newp n : RSD (@dsl_hset S1 P1 T H kind is_old newp n) (@dsl_hset S2 P2 T H kind is_old newp n).
Proof. intros E w. rpure (@dsl_hset unit (P1 * P2) T H kind is_old newp n). Qed.
Lemma get_live_R {T H : Type} : RSD (@get_live S1 P1 T H) (@get_live S2 P2 T H).
Proof. intros E w. rpure (@get_live unit (P1 * P2) T H). Qed.
Lemma dsl_fold_R {T H : Type} bs : RSD (@dsl_fold S1 P1 T H bs) (@dsl_fold S2 P2 T H bs).
Proof. intros E w. rpure (@dsl_fold unit (P1 * P2) T H bs). Qed.

(** the chain tactic: binds, state reads, branches on shared values, atoms by head symbol *)
Ltac ratom_prim :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ (@fr_avail _ _ _ _) _ _ => apply fr_avail_R
  | |- RSDat _ _ (@get_cfg _ _ _ _) _ _ => apply get_cfg_R
  | |- RSDat _ _ (@dsl_u8 _ _ _ _) _ _ => apply dsl_u8_R
  | |- RSDat _ _ (@dsl_rand _ _ _ _) _ _ => apply dsl_rand_R
  | |- RSDat _ _ (@dsl_fill _ _ _ _ _) _ _ => apply dsl_fill_R
  | |- RSDat _ _ (@aef_alloc_deny _ _ _ _) _ _ => apply aef_alloc_deny_R
  | |- RSDat _ _ (@aef_alloc_count _ _ _ _) _ _ => apply aef_alloc_count_R
  | |- RSDat _ _ (@tget _ _ _ _) _ _ => apply tget_R
  | |- RSDat _ _ (@tput _ _ _ _ _) _ _ => apply tput_R
  | |- RSDat _ _ (@get_handles _ _ _ _) _ _ => apply get_handles_R
  | |- RSDat _ _ (@handle_at _ _ _ _ _) _ _ => apply handle_at_R
  | |- RSDat _ _ (@dsl_hset _ _ _ _ _ _ _ _) _ _ => apply dsl_hset_R
  | |- RSDat _ _ (@get_live _ _ _ _) _ _ => apply get_live_R
  | |- RSDat _ _ (@dsl_fold _ _ _ _ _) _ _ => apply dsl_fold_R
  | |- RSDat _ _ (ret _) (ret _) _ => apply RSDat_ret
  | |- RSDat _ _ (retD _) (retD _) _ => apply RSDat_ret
  | |- RSDat _ _ unrD unrD _ => apply RSDat_unr
  | |- RSDat _ _ (modify _) (modify _) _ => rmodify
  | |- RSDat _ _ (modifyD _) (modifyD _) _ => rmodify
  | |- RSDat _ _ (pureD _) (pureD _) _ => rpurex
  | |- RSDat _ _ (putD _) (putD _) _ => eapply RSDat_put_ext; [rext_side| rext_side| rb_side]
  end.
(*                        (               , P2 base speed;          's lead; proof-only): the chain's rdmap rewrite only
   when the goal holds a dmap. Every rdmap lemma's left side is a projection or a setter OF a dmap (l.112-120, 736), so
   on a goal without one the rewrite does nothing, but it walked the whole goal 68 times at every chain step
   (vop_checkD_R: 130 calls, 97.7% of its 36.6 s) *)
Ltac rdmap_if := lazymatch goal with |- context [dmap _ _] => autorewrite with rdmap | |- _ => idtac end.
Ltac rchain_with atom :=
  cbv beta; rdmap_if;
  lazymatch goal with
  | |- RSDat _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; rchain_with atom
  | |- RSDat _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; rchain_with atom
  | |- RSDat _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [rchain_with atom| intros ? ?; rchain_with atom]
  | |- RSDat _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [rchain_with atom| intros ? ?; rchain_with atom]
  | |- RSDat _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; rchain_with atom
  | |- RSDat _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; rchain_with atom
  | |- _ => atom
  end.
Ltac rsolve_with atom := intros ?E0 ?w0; rchain_with atom.

Lemma dsl_u16_R {T H : Type} : RSD (@dsl_u16 S1 P1 T H) (@dsl_u16 S2 P2 T H).
Proof. unfold dsl_u16. rsolve_with ratom_prim. Qed.
Ltac ratom2 := idtac; lazymatch goal with |- RSDat _ _ (@dsl_u16 _ _ _ _) _ _ => apply dsl_u16_R | |- _ => ratom_prim end.
Lemma dsl_u32_R {T H : Type} : RSD (@dsl_u32 S1 P1 T H) (@dsl_u32 S2 P2 T H).
Proof. unfold dsl_u32. rsolve_with ratom2. Qed.
Ltac ratom3 := idtac; lazymatch goal with |- RSDat _ _ (@dsl_u32 _ _ _ _) _ _ => apply dsl_u32_R | |- _ => ratom2 end.
Lemma dsl_u64_R {T H : Type} : RSD (@dsl_u64 S1 P1 T H) (@dsl_u64 S2 P2 T H).
Proof. unfold dsl_u64. rsolve_with ratom3. Qed.
Lemma dsl_flag_R {T H : Type} : RSD (@dsl_flag S1 P1 T H) (@dsl_flag S2 P2 T H).
Proof. unfold dsl_flag. rsolve_with ratom_prim. Qed.
Lemma dsl_choice_R {T H : Type} n : RSD (@dsl_choice S1 P1 T H n) (@dsl_choice S2 P2 T H n).
Proof. unfold dsl_choice. rsolve_with ratom_prim. Qed.
Lemma dsl_bounded_R {T H : Type} L cap : RSD (@dsl_bounded S1 P1 T H L cap) (@dsl_bounded S2 P2 T H L cap).
Proof. unfold dsl_bounded. rsolve_with ratom2. Qed.
Ltac ratom4 := idtac; lazymatch goal with
  | |- RSDat _ _ (@dsl_bounded _ _ _ _ _ _) _ _ => apply dsl_bounded_R
  | |- RSDat _ _ (@dsl_choice _ _ _ _ _) _ _ => apply dsl_choice_R
  | |- RSDat _ _ (@dsl_flag _ _ _ _) _ _ => apply dsl_flag_R
  | |- RSDat _ _ (@dsl_u64 _ _ _ _) _ _ => apply dsl_u64_R
  | |- _ => ratom3 end.
Lemma dsl_take_R {T H : Type} L cap : RSD (@dsl_take S1 P1 T H L cap) (@dsl_take S2 P2 T H L cap).
Proof. unfold dsl_take. rsolve_with ratom4. Qed.
Lemma dsl_hget_R {T H : Type} L kind : RSD (@dsl_hget S1 P1 T H L kind) (@dsl_hget S2 P2 T H L kind).
Proof. unfold dsl_hget. rsolve_with ratom4. Qed.

(* ------------------------------------------------------------------- *)
(** *** DslPrimD: output (the stdout model in lockstep: Spec/RSimProg [stdout_fwritex_sim]) *)
Lemma RW_get {T H : Type} E (w : dstate (P1 * P2) T H) s1 mo1 s2 mo2 : RW E w s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Proof. intros [HR _]. exact (HXget _ _ _ _ _ HR). Qed.
Lemma RW_set {T H : Type} E (w : dstate (P1 * P2) T H) s1 mo1 s2 mo2 v : RW E w s1 mo1 s2 mo2 -> RW E w (set1 v s1) mo1 (set2 v s2) mo2.
Proof. intros [HR HC]. split; [exact (HXset _ _ _ _ _ _ HR)| exact HC]. Qed.

Lemma emitD_R {T H : Type} bs : RSD (emitD get1 set1 (T:=T) (H:=H) bs) (emitD get2 set2 bs).
Proof.
  intros E w. unfold emitD. apply RSDat_liftP.
  eapply rsim_post; [apply (stdout_fwritex_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
                             (RW E w) (RW_get E w) (RW_set E w))|].
  intros [] [] ? ? ? ? [_ HR]. split; [reflexivity| exact HR].
Qed.
Lemma dsl_vnote_v_R {T H : Type} L fold line : RSD (dsl_vnote_v get1 set1 (T:=T) (H:=H) L fold line) (dsl_vnote_v get2 set2 L fold line).
Proof. unfold dsl_vnote_v. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (emitD _ _ _) _ _ => apply emitD_R | |- _ => ratom_prim end). Qed.
Lemma dsl_note_R {T H : Type} L line : RSD (dsl_note get1 set1 (T:=T) (H:=H) L line) (dsl_note get2 set2 L line).
Proof. unfold dsl_note. apply dsl_vnote_v_R. Qed.
Lemma dsl_vnote_R {T H : Type} L line : RSD (dsl_vnote get1 set1 (T:=T) (H:=H) L line) (dsl_vnote get2 set2 L line).
Proof. unfold dsl_vnote. apply dsl_vnote_v_R. Qed.
Lemma dsl_report_R {T H : Type} L what rc bs : RSD (dsl_report get1 set1 (T:=T) (H:=H) L what rc bs) (dsl_report get2 set2 L what rc bs).
Proof. unfold dsl_report. apply dsl_note_R. Qed.
Lemma emit_raw_R {T H : Type} bs : RSD (emit_raw get1 set1 (T:=T) (H:=H) bs) (emit_raw get2 set2 bs).
Proof. unfold emit_raw. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (emitD _ _ _) _ _ => apply emitD_R | |- _ => ratom_prim end). Qed.

(* ------------------------------------------------------------------- *)
(** *** DslPrimD: the arena — a malloc PAIR, then the push of the pair *)

Lemma dsl_zalloc_R {T H : Type} L n : Z.of_N (DSL_ARENA_HDR L) + Z.of_N (DSL_BUF_MAX L) <= REQMAXD -> L = Lz ->
  RSD (dsl_zalloc malloc1 (T:=T) (H:=H) L n) (dsl_zalloc malloc2 L n).
Proof.
  intros HL -> E w. unfold dsl_zalloc. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1; [apply RSDat_ret|].
  destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live w) + (DSL_ARENA_HDR Lz + n))%N eqn:E2; [apply RSDat_ret|].
  apply N.ltb_ge in E1. apply N.ltb_ge in E2.
  set (total := Z.of_N (DSL_ARENA_HDR Lz + n)).
  unfold RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
  eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
      snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
      match fst r1, fst r2 with
      | Some p, Some q => RW E (wpush p q total w) s1 mo1 s2 mo2
      | _, _ => False
      end).
  - (* J3 (e): the pair's capacity from CAP and dsl.c's two checks (DH_arena); the grant keeps CAP (CAP_push) *)
    eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HR HC]; exact (conj HC HR)].
    apply rsim_pure. intros HC.
    eapply rsim_bind.
    + apply (HM (wblocks w ++ E) total); [subst total; lia|].
      unfold wblocks. rewrite <- app_assoc. exact (CL.(cl_DH_arena) _ _ _ _ _ HC E1 E2).
    + intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbnp. split; [reflexivity|]. split; [reflexivity|].
      destruct r1 as [p|], r2 as [q|]; cbn [QM] in HQ; [| destruct HQ| destruct HQ| destruct HQ].
      split; [exact HQ|]. exact (CL.(cl_CAP_push) _ _ _ _ (p, q) _ HC E1 E2).
  - intros [r1 d1] [r2 d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
    destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_false].
    apply (rsim_extm _ _ (mret (true, dmap fst (wpush p q total w))) _ (mret (true, dmap snd (wpush p q total w))));
      [intros s; reflexivity| intros s; reflexivity|].
    apply (RSDat_mret E (wpush p q total w) true (wpush p q total w)). reflexivity.
Qed.

Ltac ratom_arena L HL HLz :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ (dsl_zalloc _ _ _) (dsl_zalloc _ _ _) _ => apply (dsl_zalloc_R L _ HL HLz)
    | |- RSDat _ _ (@dsl_take _ _ _ _ _ _) _ _ => apply dsl_take_R
    | |- RSDat _ _ (dsl_vnote_v _ _ _ _ _) (dsl_vnote_v _ _ _ _ _) _ => apply dsl_vnote_v_R
    | |- RSDat _ _ (dsl_note _ _ _ _) (dsl_note _ _ _ _) _ => apply dsl_note_R
    | |- RSDat _ _ (dsl_vnote _ _ _ _) (dsl_vnote _ _ _ _) _ => apply dsl_vnote_R
    | |- RSDat _ _ (dsl_report _ _ _ _ _ _) (dsl_report _ _ _ _ _ _) _ => apply dsl_report_R
    | |- RSDat _ _ (emit_raw _ _ _) (emit_raw _ _ _) _ => apply emit_raw_R
    | |- RSDat _ _ (emitD _ _ _) (emitD _ _ _) _ => apply emitD_R
    | |- RSDat _ _ (@dsl_hget _ _ _ _ _ _) _ _ => apply dsl_hget_R
    | |- _ => ratom4
    end.

Section WithLimits.
  Variable L : dsl_limits.
  Hypothesis HL : Z.of_N (DSL_ARENA_HDR L) + Z.of_N (DSL_BUF_MAX L) <= REQMAXD.
  Hypothesis HLz : L = Lz.   (* J3 (e): DH_arena is stated at the zlib target's limits *)
  Ltac ratom_arenaL := ratom_arena L HL HLz.

  Lemma dsl_dup_R {T H : Type} bs extra : RSD (dsl_dup malloc1 (T:=T) (H:=H) L bs extra) (dsl_dup malloc2 L bs extra).
  Proof. unfold dsl_dup. rsolve_with ratom_arenaL. Qed.
  Lemma dsl_cstr_R {T H : Type} cap : RSD (dsl_cstr malloc1 (T:=T) (H:=H) L cap) (dsl_cstr malloc2 L cap).
  Proof. unfold dsl_cstr. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (dsl_dup _ _ _ _) _ _ => apply dsl_dup_R | |- _ => ratom_arenaL end). Qed.
  Lemma dsl_buf_R {T H : Type} cap : RSD (dsl_buf malloc1 (T:=T) (H:=H) L cap) (dsl_buf malloc2 L cap).
  Proof. unfold dsl_buf. rsolve_with ratom_arenaL. Qed.

  (** the handles, relative to a destructor pair in the judgement *)
  Section WithKill.
    Context {T H : Type}.
    Variables (kill1 : Z -> option H -> Z -> MD S1 P1 T H unit) (kill2 : Z -> option H -> Z -> MD S2 P2 T H unit).
    Hypothesis HK : forall kind p n, RSD (kill1 kind p n) (kill2 kind p n).

    Ltac ratom_kill := idtac; lazymatch goal with |- RSDat _ _ (kill1 _ _ _) (kill2 _ _ _) _ => apply HK | |- _ => ratom_arenaL end.

    Lemma dsl_hclear_R slot : RSD (dsl_hclear kill1 slot) (dsl_hclear kill2 slot).
    Proof. unfold dsl_hclear. rsolve_with ratom_kill. Qed.
    Ltac ratom_hclear := idtac; lazymatch goal with |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply dsl_hclear_R | |- _ => ratom_kill end.
    Lemma dsl_hput_R kind p n : RSD (dsl_hput L kill1 kind p n) (dsl_hput L kill2 kind p n).
    Proof. unfold dsl_hput. rsolve_with ratom_hclear. Qed.
    Lemma dsl_hdrop_R kind : RSD (dsl_hdrop L kill1 kind) (dsl_hdrop L kill2 kind).
    Proof. unfold dsl_hdrop. rsolve_with ratom_hclear. Qed.
  End WithKill.
End WithLimits.

(* ------------------------------------------------------------------- *)
(** *** The kit's iterators in lockstep *)
Lemma mrep_aux_R {T H A : Type} (f1 : N -> MD S1 P1 T H A) (f2 : N -> MD S2 P2 T H A) :
  (forall i, RSD (f1 i) (f2 i)) -> forall k i acc, RSD (mrep_aux k i f1 acc) (mrep_aux k i f2 acc).
Proof.
  intros Hf k. induction k as [|k IH]; intros i acc E w; cbn [mrep_aux].
  - apply RSDat_ret.
  - eapply RSDat_bind_eq; [apply Hf|]. intros w' a. apply IH.
Qed.
Lemma mrep_R {T H A : Type} n (f1 : N -> MD S1 P1 T H A) (f2 : N -> MD S2 P2 T H A) : (forall i, RSD (f1 i) (f2 i)) -> RSD (mrep n f1) (mrep n f2).
Proof. intros Hf. unfold mrep. apply mrep_aux_R. exact Hf. Qed.
Lemma mfor_R {T H A B : Type} (l : list A) (f1 : A -> MD S1 P1 T H B) (f2 : A -> MD S2 P2 T H B) : (forall x, RSD (f1 x) (f2 x)) -> RSD (mfor l f1) (mfor l f2).
Proof.
  intros Hf. induction l as [|x l IH]; intros E w; cbn [mfor].
  - apply RSDat_ret.
  - eapply RSDat_bind_eq; [apply Hf|]. intros w' b. eapply RSDat_bind_eq; [apply IH|]. intros w'' bs. apply RSDat_ret.
Qed.

(* ===================================================================== *)
(** ** DslRunD in lockstep, over two targets with the SAME statics and pairwise-related actions *)
(* ===================================================================== *)
Lemma loop_live_dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : loop_live (dmap f d) = loop_live d.
Proof. reflexivity. Qed.
Lemma alloc_this_repeat_dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : alloc_this_repeat (dmap f d) = alloc_this_repeat d.
Proof. reflexivity. Qed.
Hint Rewrite @loop_live_dmap @alloc_this_repeat_dmap : rdmap.

Section VMR.
  Context {T H : Type}.
  #[local] Abbreviation W := (dstate (P1 * P2) T H).
  #[local] Abbreviation MD1 := (MD S1 P1 T H).
  #[local] Abbreviation MD2 := (MD S2 P2 T H).
  Implicit Types (w : W) (E : list (P1 * P2 * Z)).
  Variables (Lt : dsl_limits) (nm : list Z) (ops : N) (ini : T).
  Variables (b1 : MD1 unit) (b2 : MD2 unit) (e1 : MD1 unit) (e2 : MD2 unit) (st1 : N -> MD1 Z) (st2 : N -> MD2 Z).
  Variables (kl1 : Z -> option H -> Z -> MD1 unit) (kl2 : Z -> option H -> Z -> MD2 unit).
  Variables (sr1 : Z -> option H -> Z -> MD1 (option (list Z))) (sr2 : Z -> option H -> Z -> MD2 (option (list Z))).
  Hypothesis HLt : Z.of_N (DSL_ARENA_HDR Lt) + Z.of_N (DSL_BUF_MAX Lt) <= REQMAXD.
  Hypothesis HLtz : Lt = Lz.   (* J3 (e) *)
  Hypothesis Hops : ops <> 0%N.
  Hypothesis Hb : RSD b1 b2.
  Hypothesis He : RSD e1 e2.
  (** J3 (e) (d): a library step runs from a D-state with room and sound streams (the arm interface field; [PRE1] is the
      Zlib section's [LROOM .. ARM_ROOM /\ OKH ..] on side 1's projection), which reads only the blocks and the handles *)
  Variable PRE1 : dstate P1 T H -> Prop.
  Hypothesis PRE1_keep : forall d d', d_blocks d' = d_blocks d -> d_h d' = d_h d -> PRE1 d -> PRE1 d'.
  Hypothesis Hst : forall k, (k < ops)%N -> forall E w, PRE1 (dmap fst w) -> RSDat E w (st1 k) (st2 k) eqA.
  Hypothesis Hkl : forall kind p n, RSD (kl1 kind p n) (kl2 kind p n).
  Hypothesis Hsr : forall kind p n, RSD (sr1 kind p n) (sr2 kind p n).

  Definition tgt1 : DslTargetD S1 P1 T H := mkTargetD Lt nm ops ini b1 e1 st1 kl1 sr1.
  Definition tgt2 : DslTargetD S2 P2 T H := mkTargetD Lt nm ops ini b2 e2 st2 kl2 sr2.
  (** the witness target: only its statics are ever looked at *)
  Definition tgtW : DslTargetD unit (P1 * P2) T H :=
    mkTargetD Lt nm ops ini (ret tt) (ret tt) (fun _ => ret 0) (fun _ _ _ => ret tt) (fun _ _ _ => ret None).

  Ltac tcbn := cbn [dtD_limits dtD_name dtD_ops dtD_init dtD_begin dtD_end dtD_step dtD_kill dtD_serialize tgt1 tgt2 tgtW].

  Lemma frame_hdrD_R : RSD (@frame_hdrD S1 P1 T H) (@frame_hdrD S2 P2 T H).
  Proof. intros E w. rpure (@frame_hdrD unit (P1 * P2) T H). Qed.
  Lemma chk_enter_R : RSD (@chk_enter S1 P1 T H) (@chk_enter S2 P2 T H).
  Proof. intros E w. rpure (@chk_enter unit (P1 * P2) T H). Qed.
  Lemma chk_fail_R : RSD (@chk_fail S1 P1 T H) (@chk_fail S2 P2 T H).
  Proof. intros E w. rpure (@chk_fail unit (P1 * P2) T H). Qed.
  (*                        (P2 base speed; proof-only): rpure without the rdmap rewrite in its two side goals (5
     autorewrite calls were 98% of 2.07 s); every rdmap lemma holds by reflexivity, and accountD's branches test only
     [r], so the cases split alike on both sides and conversion closes each *)
  Ltac rp_sideC := cbv beta zeta delta [pureD modifyD modify mret ret retD]; repeat (progress rp_case); reflexivity.
  Ltac rpureC mw := let h := rhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ mw); [reflexivity| rp_sideC| rp_sideC| rb_side].
  Lemma accountD_R opn r : RSD (@accountD S1 P1 T H opn r) (@accountD S2 P2 T H opn r).
  Proof. intros E w. rpureC (@accountD unit (P1 * P2) T H opn r). Qed.
  Lemma unreached_stepD_R : RSD (@unreached_stepD S1 P1 T H) (@unreached_stepD S2 P2 T H).
  Proof.
    unfold unreached_stepD. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ frame_hdrD frame_hdrD _ => apply frame_hdrD_R | |- _ => ratom_prim end).
  Qed.

  Ltac ratom_vm :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ frame_hdrD frame_hdrD _ => apply frame_hdrD_R
    | |- RSDat _ _ chk_enter chk_enter _ => apply chk_enter_R
    | |- RSDat _ _ chk_fail chk_fail _ => apply chk_fail_R
    | |- RSDat _ _ (accountD _ _) (accountD _ _) _ => apply accountD_R
    | |- RSDat _ _ unreached_stepD unreached_stepD _ => apply unreached_stepD_R
    | |- RSDat _ _ (sr1 _ _ _) (sr2 _ _ _) _ => apply Hsr
    | |- RSDat _ _ (kl1 _ _ _) (kl2 _ _ _) _ => apply Hkl
    | |- RSDat _ _ b1 b2 _ => apply Hb
    | |- RSDat _ _ e1 e2 _ => apply He
    | |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply (dsl_hclear_R kl1 kl2 Hkl)
    | |- _ => ratom_arena Lt HLt HLtz
    end.
  Ltac rsolve_vm := intros ?E0 ?w0; tcbn; rchain_with ratom_vm.

  Lemma snap_slotD_R i : RSD (snap_slotD get1 set1 tgt1 i) (snap_slotD get2 set2 tgt2 i).
  Proof. unfold snap_slotD. rsolve_vm. Qed.
  Lemma dsl_snapD_R : RSD (dsl_snapD get1 set1 tgt1) (dsl_snapD get2 set2 tgt2).
  Proof.
    unfold dsl_snapD. intros E w; tcbn.
    rchain_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (mrep _ _) (mrep _ _) _ => apply mrep_R; intros; apply snap_slotD_R | |- _ => ratom_vm end).
  Qed.
  (*                        (P2 base speed; proof-only): rsolve_vm split into one sentence per vop sub-case (digest,
     count, last, live, slot, obj, alloc, unknown): rvsplit makes the chain's own case split on the sub-op tests and
     stops; each case is then the chain's continuation, as before *)
  Ltac rvsplit := cbv beta; rdmap_if;
    lazymatch goal with
    | |- RSDat _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; [| rvsplit]
    | |- _ => idtac
    end.
  Lemma vop_checkD_R sub : RSD (vop_checkD get1 set1 tgt1 sub) (vop_checkD get2 set2 tgt2 sub).
  Proof.
    unfold vop_checkD. intros ?E0 ?w0; tcbn. cbv beta; rdmap_if.
    eapply RSDat_bind_eq; [rchain_with ratom_vm| intros ? ?; rvsplit].
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
    1: rchain_with ratom_vm.
  Qed.
  Lemma dsl_vopD_R : RSD (dsl_vopD get1 set1 tgt1) (dsl_vopD get2 set2 tgt2).
  Proof.
    unfold dsl_vopD. intros E w; tcbn.
    rchain_with ltac:(idtac; lazymatch goal with
                      | |- RSDat _ _ (dsl_snapD _ _ _) (dsl_snapD _ _ _) _ => apply dsl_snapD_R
                      | |- RSDat _ _ (vop_checkD _ _ _ _) (vop_checkD _ _ _ _) _ => apply vop_checkD_R
                      | |- _ => ratom_vm end).
  Qed.

  Lemma unreached_loopD_R fuel : forall n, RSD (@unreached_loopD S1 P1 T H fuel n) (@unreached_loopD S2 P2 T H fuel n).
  Proof.
    induction fuel as [|fuel IH]; intros n E w; cbn [unreached_loopD]; apply RSDat_getD_bind; autorewrite with rdmap.
    - destruct (d_pc w <? zlength (d_prog w)); [apply RSDat_unr| apply RSDat_ret].
    - destruct (d_pc w <? zlength (d_prog w)); [| apply RSDat_ret].
      eapply RSDat_bind_eq; [apply unreached_stepD_R|]. intros w' hit. apply IH.
  Qed.
  Lemma dsl_unreachedD_R : RSD (dsl_unreachedD get1 set1 tgt1) (dsl_unreachedD get2 set2 tgt2).
  Proof.
    unfold dsl_unreachedD. intros E w; tcbn.
    rchain_with ltac:(idtac; lazymatch goal with
                      | |- RSDat _ _ (unreached_loopD _ _) (unreached_loopD _ _) _ => apply unreached_loopD_R
                      | |- _ => ratom_vm end).
  Qed.

  (** J3 (e) (d): one frame, from a D-state where a library step may run ([PRE1]): the frame's own prefix (header, budget,
      step count) keeps the blocks and the handles, so [PRE1] still holds at the library step *)
  Lemma frame_iterD_RP E w : PRE1 (dmap fst w) -> RSDat E w (frame_iterD get1 set1 tgt1) (frame_iterD get2 set2 tgt2) eqA.
  Proof.
    intros HP. unfold frame_iterD. tcbn.
    eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
    { unfold frame_hdrD. eapply (RSDat_pureG_P _ _ _ _ (@frame_hdrD unit (P1 * P2) T H)); [reflexivity| rp_side| rp_side| rb_side|].
      cbv beta. eapply PRE1_keep; [| | exact HP]; destruct (hdrZ (d_prog w) (d_pc w)) as [[? ?] ?]; reflexivity. }
    intros w1 raw1 raw2 [<- HP1].
    eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
    { apply (RSDat_modify_P E w1 _ _ (sd_budget (sd_nbits w1 0) (d_budget w1 + 1))); [rext_side| rext_side| rb_side|].
      cbv beta. eapply PRE1_keep; [| | exact HP1]; reflexivity. }
    intros w2 u1 u2 [_ HP2].
    eapply RSDat_bind_eq; [| intros w5 u5; ropen].
    destruct (raw1 =? DSL_OP_VM).
    - apply dsl_vopD_R.
    - eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
      { apply (RSDat_modify_P E w2 _ _ (sd_steps w2 (d_steps w2 + 1))); [rext_side| rext_side| rb_side|].
        cbv beta. eapply PRE1_keep; [| | exact HP2]; reflexivity. }
      intros w3 u3 u4 [_ HP3]. cbv zeta.
      eapply RSDat_bind_eq; [apply Hst; [apply N.mod_upper_bound; exact Hops| exact HP3]| intros w4 r; apply accountD_R].
  Qed.

  (** the frame loop with side 1's frame invariant [IF]: [IF] gives [PRE1] at every frame, and side 1's own logic keeps
      [IF] across a frame (the conjunction, RSDatI_bind_conj) *)
  Lemma run_framesD_RI (IF : dstate P1 T H -> S1 -> Model -> Prop)
      (Hpre : forall d s mo, IF d s mo -> PRE1 d)
      (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
               PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo')) fuel :
    forall E w, RSDatI IF E w (run_framesD get1 set1 tgt1 fuel) (run_framesD get2 set2 tgt2 fuel) eqA.
  Proof.
    induction fuel as [|fuel IH]; intros E w; cbn [run_framesD]; apply RSDatI_getD_bind; autorewrite with rdmap.
    - destruct (loop_live w); apply RSDatI_of; [apply RSDat_unr| apply RSDat_ret].
    - destruct (loop_live w) eqn:HL; [| apply RSDatI_of; apply RSDat_ret].
      apply (RSDatI_pure _ _ _ _ _ _ (PRE1 (dmap fst w))); [intros s1 mo1 HI; exact (Hpre _ _ _ HI)| intros HP].
      eapply RSDatI_bind_conj; [apply RSDatI_of; exact (frame_iterD_RP E w HP)| | intros w' u1 u2 _; apply IH].
      intros s1 mo1 HI. apply Hfr; [exact HI|]. rewrite loop_live_dmap. exact HL.
  Qed.

  Lemma clear_kindD_R k : RSD (clear_kindD tgt1 k) (clear_kindD tgt2 k).
  Proof.
    unfold clear_kindD. intros E w; tcbn.
    eapply RSDat_bind_eq; [| intros; apply RSDat_ret].
    apply mrep_R. intros i. rsolve_vm.
  Qed.
  Lemma clear_kinds_descD_R k : RSD (clear_kinds_descD tgt1 k) (clear_kinds_descD tgt2 k).
  Proof.
    induction k as [|k IH]; intros E w; cbn [clear_kinds_descD]; [apply RSDat_ret|].
    eapply RSDat_bind_eq; [apply clear_kindD_R|]. intros w' ?. apply IH.
  Qed.
  Lemma teardownD_R : RSD (teardownD tgt1) (teardownD tgt2).
  Proof.
    unfold teardownD. intros E w; tcbn.
    eapply RSDat_bind_eq; [apply clear_kinds_descD_R|]. intros w' ?.
    eapply RSDat_bind_eq; [| intros; apply RSDat_ret].
    apply mrep_R. intros i. apply (dsl_hclear_R kl1 kl2 Hkl).
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** arena release (free PAIRS, the D-state still listing the chain) followed by the summary (which empties it) *)
  Lemma free_blocksD_R E w : forall (A : list (P1 * P2 * Z)) (Xrest : list (P1 * P2 * Z)),
    rsim (RX (A ++ Xrest))
         (free_blocksD free1 (map (fun b => (fst (fst b), snd b)) A) (dmap fst w))
         (free_blocksD free2 (map (fun b => (snd (fst b), snd b)) A) (dmap snd w))
         (fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RX Xrest s1 mo1 s2 mo2).
  Proof.
    induction A as [|[[p q] n] A IH]; intros Xrest; cbn [free_blocksD map fst snd app].
    - apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbnp. auto.
    - unfold bindD at 1. unfold bindD at 1. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RX (A ++ Xrest) s1 mo1 s2 mo2).
      + eapply rsim_bind; [apply HF|]. intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbnp. auto.
      + intros [[] d1] [[] d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->. apply IH.
  Qed.

  (** the witness after "arena := NULL; live := 0" and the summary line consed *)
  Definition wsummary rep w : W :=
    let w1 := sd_live (sd_arena w []) 0 in sd_out w1 (summary_lineD tgtW rep w1 :: d_out w1).

  Lemma emitD_Rx E w bs : RSDat E w (emitD get1 set1 bs) (emitD get2 set2 bs) (fun w' a b => w' = w /\ a = b).
  Proof.
    unfold emitD. apply RSDat_liftP.
    eapply rsim_post; [apply (stdout_fwritex_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
                               (RW E w) (RW_get E w) (RW_set E w))|].
    intros [] [] ? ? ? ? [_ HR]. auto.
  Qed.

  Lemma release_summary_R {B1 B2} E w rep (K1 : unit -> MD1 B1) (K2 : unit -> MD2 B2) QB :
    (forall w', d_arena w' = [] -> RSDat E w' (K1 tt) (K2 tt) QB) ->
    RSDat E w (bindD (arena_releaseD free1) (fun _ => bindD (summaryD get1 set1 tgt1 rep) K1))
              (bindD (arena_releaseD free2) (fun _ => bindD (summaryD get2 set2 tgt2 rep) K2)) QB.
  Proof.
    intros HK. unfold RSDat. unfold bindD at 1. unfold bindD at 2.
    eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
                                   (RX (map snd (d_blocks w) ++ E) s1 mo1 s2 mo2 /\ CAP 0 [] (d_blocks w) E)).
    - apply (rsim_extm _ _ (free_blocksD free1 (map (fun b => (fst (fst b), snd b)) (d_arena w)) (dmap fst w))
                         _ (free_blocksD free2 (map (fun b => (snd (fst b), snd b)) (d_arena w)) (dmap snd w)));
        [intros s; reflexivity| intros s; reflexivity|].
      (* J3 (e): CAP after the release (CAP_release) *)
      eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HR HC]; exact (conj HC HR)].
      apply rsim_pure. intros HC.
      eapply rsim_post; [eapply rsim_pre; [apply (free_blocksD_R E w (d_arena w) (map snd (d_blocks w) ++ E))|]|].
      + intros s1 mo1 s2 mo2 HR. unfold wblocks in HR. rewrite <- app_assoc in HR. exact HR.
      + intros r1 r2 s1 mo1 s2 mo2 (H1 & H2 & HR). split; [exact H1|]. split; [exact H2|].
        split; [exact HR| exact (CL.(cl_CAP_release) _ _ _ _ HC)].
    - intros [[] d1] [[] d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
      (* "arena := NULL; live := 0", read V, cons the line: the D-state catches up with the relation; then emit, then K *)
      apply (rsim_extm _ _ (bindD (emitD get1 set1 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K1 (dmap fst (wsummary rep w)))
                         _ (bindD (emitD get2 set2 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K2 (dmap snd (wsummary rep w))));
        [intros s; reflexivity| intros s; reflexivity|].
      change (RSDat E (wsummary rep w) (bindD (emitD get1 set1 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K1)
                                      (bindD (emitD get2 set2 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K2) QB).
      eapply RSDat_bind; [apply emitD_Rx|]. intros w' [] [] [-> _]. apply HK. reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the repeat: re-initialisation (needs the chain EMPTY: the witness forgets it), body, the repeat loop, target_run *)
  Lemma rinitD_R E w config payload repeats terse step_max : d_arena w = [] ->
    RSDat E w (rinitD tgt1 config payload repeats terse step_max) (rinitD tgt2 config payload repeats terse step_max) eqA.
  Proof.
    intros HA. unfold rinitD. tcbn. apply RSDat_getD_bind.
    eapply RSDat_bind_eq; [| intros; apply Hb].
    eapply (RSDat_put_gen E w _ _ (fresh_dstate tgtW config payload repeats terse step_max (d_out w) (d_sched32 w) (d_alloc_n w) (d_arena_calls w) (d_blocks w) (d_t w)));
      [reflexivity| reflexivity|].
    (* J3 (e): live := 0 on an empty chain (CAP_release) *)
    intros s1 mo1 s2 mo2 [HR HC]. unfold wblocks in HR. rewrite HA in HR, HC.
    split; [exact HR| exact (CL.(cl_CAP_release) _ _ _ _ HC)].
  Qed.

  (** the repeat body from side 1's repeat-body invariant [IR] (which gives the frame invariant at the frames' entry) *)
  Lemma rbodyD_RI (IF IR : dstate P1 T H -> S1 -> Model -> Prop)
      (Hpre : forall d s mo, IF d s mo -> PRE1 d)
      (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
               PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo'))
      (Hentry : forall d s mo, IR d s mo -> IF d s mo) E w rep :
    RSDatI IR E w (rbodyD free1 get1 set1 tgt1 rep) (rbodyD free2 get2 set2 tgt2 rep) (fun w' r1 r2 => r1 = r2 /\ d_arena w' = []).
  Proof.
    unfold rbodyD. tcbn. apply RSDatI_getD_bind. autorewrite with rdmap.
    eapply RSDatI_bind_drop; [eapply RSDatI_weaken; [exact Hentry| apply (run_framesD_RI IF Hpre Hfr)]|]. intros w1 u1 u2 _.
    eapply RSDat_bind_eq; [apply dsl_unreachedD_R|]. intros w2 ?.
    eapply RSDat_bind_eq; [apply teardownD_R|]. intros w3 ?.
    eapply RSDat_bind_eq; [apply He|]. intros w4 ?.
    apply release_summary_R. intros w5 HA. apply RSDat_getD_bind. autorewrite with rdmap. apply RSDat_retg. split; [reflexivity| exact HA].
  Qed.

  (** the repeat parameters target_run derives from config[0] *)
  Definition rp_repeats (config : list Z) : Z := 1 + nth 0%nat config 0 mod 4.
  Definition rp_terse (config : list Z) : bool := Z.testbit (nth 0%nat config 0) 2.
  Definition rp_step_max (config : list Z) : Z := Z.shiftl (Z.of_N (DSL_STEPS Lt)) (2 * ((nth 0%nat config 0 / 8) mod 4)).

  (** THE SIDE-1 INVARIANT'S LAWS, one record (          FIT       , condition (i)): [IK k] at a repeat head with [k]
      repeats left, [IR k] after that head's re-initialisation, [IF] at every frame. Each law is a fact of every side-1
      path of one step (PATHS1), so it is discharged by side 1's own logic (the spine's rinitD_G / frame_iterD_G /
      rbodyD_G through EquivD.mspecP_glob_tpath); [il_pre] gives the library step its room and streams *)
  Record Inv1Laws (config payload : list Z) (IK IR : nat -> dstate P1 T H -> S1 -> Model -> Prop)
      (IF : dstate P1 T H -> S1 -> Model -> Prop) : Prop := mkInv1Laws {
    il_pre : forall d s mo, IF d s mo -> PRE1 d;
    il_frame : forall d s mo, IF d s mo -> loop_live d = true ->
      PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo');
    il_entry : forall k d s mo, IR k d s mo -> IF d s mo;
    il_init : forall k d s mo, IK (S k) d s mo ->
      PATHS1 (rinitD tgt1 config payload (rp_repeats config) (rp_terse config) (rp_step_max config)) d s mo
             (fun _ d' s' mo' => IR k d' s' mo');
    il_body : forall k rep d s mo, IR k d s mo ->
      PATHS1 (rbodyD free1 get1 set1 tgt1 rep) d s mo (fun _ d' s' mo' => IK k d' s' mo')
  }.

  Lemma run_repeatsD_RI config payload IK IR IF (IL : Inv1Laws config payload IK IR IF) k :
    forall rep status any_failed E w, d_arena w = [] ->
    RSDatI (IK k) E w
      (run_repeatsD free1 get1 set1 tgt1 k rep config payload (rp_repeats config) (rp_terse config) (rp_step_max config) status any_failed)
      (run_repeatsD free2 get2 set2 tgt2 k rep config payload (rp_repeats config) (rp_terse config) (rp_step_max config) status any_failed) eqA.
  Proof.
    destruct IL as [Hpre Hfr Hentry Hinit Hbody].
    induction k as [|k IH]; intros rep status any_failed E w HA; cbn [run_repeatsD].
    - apply RSDatI_of. apply RSDat_ret.
    - eapply RSDatI_bind_conj; [apply RSDatI_of; apply rinitD_R; exact HA| intros s1 mo1 HI; exact (Hinit k _ _ _ HI)|].
      intros w1 u1 u2 _.
      eapply RSDatI_bind_conj; [apply (rbodyD_RI IF (IR k) Hpre Hfr (Hentry k))| intros s1 mo1 HI; exact (Hbody k rep _ _ _ HI)|].
      intros w2 [f1 s1'] [f2 s2'] [E12 HA2]. injection E12 as <- <-. cbv beta iota. apply IH. exact HA2.
  Qed.

  (** THE D-LEVEL THEOREM: target_run in lockstep from the caller's pairs [E] and side 1's invariant at entry; the VM's
      leftover pairs (library leaks, if any) join them *)
  Theorem target_runD_RI E bitmap config payload IK IR IF (IL : Inv1Laws config payload IK IR IF) : CAP 0 [] [] E ->
    rsim (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\ IK (Z.to_nat (rp_repeats config)) (init_dstate tgt1 bitmap config payload) s1 mo1)
         (target_runD free1 get1 set1 tgt1 bitmap config payload) (target_runD free2 get2 set2 tgt2 bitmap config payload)
         (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
  Proof.
    intros HC0. unfold target_runD. tcbn. set (w0 := init_dstate tgtW bitmap config payload).
    change (init_dstate tgt1 bitmap config payload) with (dmap fst w0). change (init_dstate tgt2 bitmap config payload) with (dmap snd w0).
    eapply rsim_bind.
    - eapply rsim_pre; [apply (run_repeatsD_RI config payload IK IR IF IL _ _ _ _ E w0); reflexivity|].
      intros s1 mo1 s2 mo2 [HR HI]. split; [split; [exact HR| exact HC0]| exact HI].
    - intros [r1 d1] [r2 d2]. unfold QW. cbnp. apply rsim_exI. intros w'. apply rsim_pure. intros <-. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
      apply rsim_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. exists (wblocks w'). exact (proj1 HR).
  Qed.
End VMR.




(* ===================================================================== *)
(** ** DslZlibD in lockstep: op 27 concrete, the library arms and destructors as hypotheses of the judgement *)
(* ===================================================================== *)
Section Zlib.
  Variables (zstep1 : N -> MD S1 P1 zt zobj Z) (zstep2 : N -> MD S2 P2 zt zobj Z).
  Variables (zkd1 : zstrm -> deflate_state -> MD S1 P1 zt zobj unit) (zkd2 : zstrm -> deflate_state -> MD S2 P2 zt zobj unit).
  Variables (zki1 : zstrm -> inflate_state -> MD S1 P1 zt zobj unit) (zki2 : zstrm -> inflate_state -> MD S2 P2 zt zobj unit).
  Variables (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z).
  (** THE PREMISES M2 DISCHARGES (with the rules of this file): every library arm and both destructors run in lockstep with themselves *)
  (** J3 (e) (c) / (d): THE ARM INTERFACE FIELD — from room for ARM_ROOM library grants and sound streams (OKH) *)
  Hypothesis HA : forall k, (k < 28)%N -> k <> 27%N ->
    forall E w, LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> RSDat E w (zstep1 k) (zstep2 k) eqA.
  Hypothesis HKd : forall z ds, RSD (zkd1 z ds) (zkd2 z ds).
  Hypothesis HKi : forall z st, RSD (zki1 z st) (zki2 z st).

  Lemma Lz_req : Z.of_N (DSL_ARENA_HDR Lz) + Z.of_N (DSL_BUF_MAX Lz) <= REQMAXD.
  Proof. cbv. discriminate. Qed.
  Lemma ops28 : 28%N <> 0%N.  Proof. discriminate. Qed.

  #[local] Abbreviation KILL1 := (z_killD zkd1 zki1).
  #[local] Abbreviation KILL2 := (z_killD zkd2 zki2).

  Lemma z_killD_R kind p n : RSD (z_killD zkd1 zki1 kind p n) (z_killD zkd2 zki2 kind p n).
  Proof. unfold z_killD. destruct p as [[bs|bs|z ds|z st]|]; first [apply HKd| apply HKi| apply RSD_ret']. Qed.
  (**            (set-15, patches 13x / 14x / 17x): the driver's refusal in lockstep. Both sides flush stdout and exit
      with the same code ([HXmodels] for the exit node) *)
  Lemma refuseD_R {A1 A2} E w (QA : _ -> A1 -> A2 -> Prop) :
    RSDat E w (@refuseD S1 P1 get1 set1 A1) (@refuseD S2 P2 get2 set2 A2) QA.
  Proof.
    unfold refuseD. eapply RSDat_bind with (QA := fun _ (_ _ : Empty_set) => False); [| intros w' []].
    apply RSDat_liftP. unfold Driver.exit_model. eapply rsim_bind.
    - cbn [Driver.io_exit Driver.io_S].
      exact (stdout_exit_flush_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
               (RW E w) (RW_get E w) (RW_set E w)).
    - intros ? ?. apply rsim_pure. intros _.
      exact (exit_node_sim step1 step2 Phi1 Phi2 sub1 sub2 (fun _ => True) (fun _ => True) (RW E w)
               (fun s1 mo1 s2 mo2 HR => conj I (conj I (HXmodels _ _ _ _ _ (proj1 HR)))) _ _).
  Qed.

  Lemma z_serD_R kind p n :
    RSD (z_serD (St:=S1) (ptr:=P1) get1 set1 zser_def zser_inf kind p n) (z_serD (St:=S2) (ptr:=P2) get2 set2 zser_def zser_inf kind p n).
  Proof.
    unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; [rsolve_with ratom_prim| rsolve_with ratom_prim| | rsolve_with ratom_prim| rsolve_with ratom_prim].
    destruct (dslp_win13 ds); [intros E w; apply refuseD_R| rsolve_with ratom_prim].   (* patch 13x *)
  Qed.
  Lemma z_beginD_R : RSD (z_beginD malloc1) (z_beginD malloc2).
  Proof. unfold z_beginD. rsolve_with ltac:(ratom_arena Lz Lz_req (@eq_refl _ Lz)). Qed.
  Lemma z_endD_R : RSD (z_endD (St:=S1) (ptr:=P1)) (z_endD (St:=S2) (ptr:=P2)).
  Proof. unfold z_endD. apply tput_R. Qed.

  Ltac ratom_z :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ (znote _ _ _) (znote _ _ _) _ => unfold znote; apply dsl_note_R
    | |- RSDat _ _ (zreport _ _ _ _ _) (zreport _ _ _ _ _) _ => unfold zreport; apply dsl_report_R
    | |- RSDat _ _ (dsl_dup _ _ _ _) (dsl_dup _ _ _ _) _ => apply (dsl_dup_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_buf _ _ _) (dsl_buf _ _ _) _ => apply (dsl_buf_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_cstr _ _ _) (dsl_cstr _ _ _) _ => apply (dsl_cstr_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_hput _ _ _ _ _) (dsl_hput _ _ _ _ _) _ => apply (dsl_hput_R Lz KILL1 KILL2 z_killD_R)
    | |- RSDat _ _ (dsl_hdrop _ _ _) (dsl_hdrop _ _ _) _ => apply (dsl_hdrop_R Lz KILL1 KILL2 z_killD_R)
    | |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply (dsl_hclear_R KILL1 KILL2 z_killD_R)
    | |- _ => ratom_arena Lz Lz_req (@eq_refl _ Lz)
    end.

  (** op 27 [mutate]: driver-only, in lockstep by the rules alone *)
  Lemma op_mutateD_R : RSD (op_mutateD malloc1 get1 set1 zkd1 zki1) (op_mutateD malloc2 get2 set2 zkd2 zki2).
  Proof. unfold op_mutateD. rsolve_with ratom_z. Qed.

  (** J3 (e) (d): where a library step may run, on side 1's projection (VMR's PRE1 at this target) *)
  Definition PRE1z (d : dstate P1 zt zobj) : Prop := LROOM (length (d_blocks d)) ARM_ROOM /\ OKH (d_h d).
  Lemma PRE1z_keep : forall d d', d_blocks d' = d_blocks d -> d_h d' = d_h d -> PRE1z d -> PRE1z d'.
  Proof. intros d d' Hb Hh [H1 H2]. unfold PRE1z. rewrite Hb, Hh. exact (conj H1 H2). Qed.

  Lemma z_stepD_R k : (k < 28)%N -> forall E w, PRE1z (dmap fst w) ->
    RSDat E w (z_stepD malloc1 get1 set1 zstep1 zkd1 zki1 k) (z_stepD malloc2 get2 set2 zstep2 zkd2 zki2 k) eqA.
  Proof.
    intros Hk E w [HR HO]. unfold z_stepD. destruct (k =? 27)%N eqn:E27; [apply op_mutateD_R|].
    apply HA; [exact Hk| apply N.eqb_neq; exact E27| |].
    - rewrite d_blocks_dmap, length_map in HR. exact HR.
    - rewrite d_h_dmap in HO. exact HO.
  Qed.

  (** side 1's invariant laws at this target (VMR's Inv1Laws, the zlib target's components) *)
  Definition Inv1LawsZ (config payload : list Z) (IK IR : nat -> dstate P1 zt zobj -> S1 -> Model -> Prop)
      (IF : dstate P1 zt zobj -> S1 -> Model -> Prop) : Prop :=
    Inv1Laws Lz (dtD_name (zlib_targetD malloc1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf)) 28%N zt_init (z_beginD malloc1) (z_endD (St:=S1) (ptr:=P1)) (z_stepD malloc1 get1 set1 zstep1 zkd1 zki1)
             (z_killD zkd1 zki1) (z_serD get1 set1 zser_def zser_inf) PRE1z config payload IK IR IF.

  (** THE THEOREM OF THIS FILE: the zlib DSL's target_run in lockstep with itself over the two instances, from side 1's
      invariant at entry (J3 (e) (d)) *)
  Theorem runD_zlib_R E bitmap config payload IK IR IF (IL : Inv1LawsZ config payload IK IR IF) : CAP 0 [] [] E ->
    rsim (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\
            IK (Z.to_nat (rp_repeats config)) (init_dstate (zlib_targetD malloc1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf) bitmap config payload) s1 mo1)
         (runD_zlib malloc1 free1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf bitmap config payload)
         (runD_zlib malloc2 free2 get2 set2 zstep2 zkd2 zki2 zser_def zser_inf bitmap config payload)
         (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
  Proof.
    unfold runD_zlib, zlib_targetD.
    intros HC0. eapply target_runD_RI with (IL := IL);
      first [exact HC0| reflexivity| exact Lz_req| exact ops28| exact z_beginD_R| exact z_endD_R| exact PRE1z_keep| exact z_stepD_R
            | exact z_killD_R| exact z_serD_R].
  Qed.
End Zlib.
End RSimD.

(* ===================================================================== *)
(** ** The chain tactics, GLOBAL edition (Ltac does not survive sections): for the per-arm lockstep lemmas of DslSpec/ZArmsFactsR
    and M2's files.  Judgement patterns carry RSDat's five parameters; an atom's hypothesis premises (node-semantics laws, lens
    laws, malloc/free pairs) become goals closed by [eassumption] from the client's section context. *)
(* ===================================================================== *)
Ltac grhead t := lazymatch t with ?f _ => grhead f | _ => t end.
Ltac grp_case := idtac; lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac grp_side := cbv beta zeta delta [pureD modifyD modify mret ret retD]; autorewrite with rdmap; repeat (progress grp_case); reflexivity.
Ltac grb_side := unfold wfields; cbn [Datatypes.fst Datatypes.snd]; repeat (progress grp_case); cbn [Datatypes.fst Datatypes.snd]; autorewrite with rdmap; reflexivity.
Ltac grpure mw := let h := grhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ _ _ _ _ _ mw); [reflexivity| grp_side| grp_side| grb_side].
Ltac gropen := unfold RSDat; cbv beta zeta delta [pureD modifyD modify putD ret retD]; autorewrite with rdmap;
               repeat (progress grp_case); apply RSDat_mret; grb_side.
Ltac grext_side := cbv beta zeta delta [modify]; autorewrite with rdmap; reflexivity.
Ltac hyps := try eassumption; try reflexivity.
Ltac gratom_prim :=
  idtac;
  lazymatch goal with
  (*            (set-15): the refusal; the client's Section needs an [HXmodels] hypothesis *)
  | |- RSDat _ _ _ _ _ _ _ (@refuseD _ _ _ _ _) (@refuseD _ _ _ _ _) _ => eapply refuseD_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (@fr_avail _ _ _ _) _ _ => apply fr_avail_R
  | |- RSDat _ _ _ _ _ _ _ (@get_cfg _ _ _ _) _ _ => apply get_cfg_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u8 _ _ _ _) _ _ => apply dsl_u8_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u16 _ _ _ _) _ _ => apply dsl_u16_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u32 _ _ _ _) _ _ => apply dsl_u32_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u64 _ _ _ _) _ _ => apply dsl_u64_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_flag _ _ _ _) _ _ => apply dsl_flag_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_choice _ _ _ _ _) _ _ => apply dsl_choice_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_bounded _ _ _ _ _ _) _ _ => apply dsl_bounded_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_take _ _ _ _ _ _) _ _ => apply dsl_take_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_rand _ _ _ _) _ _ => apply dsl_rand_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_fill _ _ _ _ _) _ _ => apply dsl_fill_R
  | |- RSDat _ _ _ _ _ _ _ (@aef_alloc_deny _ _ _ _) _ _ => apply aef_alloc_deny_R
  | |- RSDat _ _ _ _ _ _ _ (@aef_alloc_count _ _ _ _) _ _ => apply aef_alloc_count_R
  | |- RSDat _ _ _ _ _ _ _ (@tget _ _ _ _) _ _ => apply tget_R
  | |- RSDat _ _ _ _ _ _ _ (@tput _ _ _ _ _) _ _ => apply tput_R
  | |- RSDat _ _ _ _ _ _ _ (@get_handles _ _ _ _) _ _ => apply get_handles_R
  | |- RSDat _ _ _ _ _ _ _ (@handle_at _ _ _ _ _) _ _ => apply handle_at_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_hset _ _ _ _ _ _ _ _) _ _ => apply dsl_hset_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_hget _ _ _ _ _ _) _ _ => apply dsl_hget_R
  | |- RSDat _ _ _ _ _ _ _ (@get_live _ _ _ _) _ _ => apply get_live_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_fold _ _ _ _ _) _ _ => apply dsl_fold_R
  | |- RSDat _ _ _ _ _ _ _ (dsl_zalloc _ _ _) (dsl_zalloc _ _ _) _ => eapply dsl_zalloc_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_dup _ _ _ _) (dsl_dup _ _ _ _) _ => eapply dsl_dup_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_buf _ _ _) (dsl_buf _ _ _) _ => eapply dsl_buf_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_cstr _ _ _) (dsl_cstr _ _ _) _ => eapply dsl_cstr_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_vnote_v _ _ _ _ _) (dsl_vnote_v _ _ _ _ _) _ => eapply dsl_vnote_v_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_note _ _ _ _) (dsl_note _ _ _ _) _ => eapply dsl_note_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_vnote _ _ _ _) (dsl_vnote _ _ _ _) _ => eapply dsl_vnote_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_report _ _ _ _ _ _) (dsl_report _ _ _ _ _ _) _ => eapply dsl_report_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (emit_raw _ _ _) (emit_raw _ _ _) _ => eapply emit_raw_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (emitD _ _ _) (emitD _ _ _) _ => eapply emitD_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (znote _ _ _) (znote _ _ _) _ => unfold znote; eapply dsl_note_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (zreport _ _ _ _ _) (zreport _ _ _ _ _) _ => unfold zreport; eapply dsl_report_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_ret
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_ret
  | |- RSDat _ _ _ _ _ _ _ unrD unrD _ => apply RSDat_unr
  | |- RSDat _ _ _ _ _ _ _ (modify _) (modify _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (modifyD _) (modifyD _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (pureD _) (pureD _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (putD _) (putD _) _ => eapply RSDat_put_ext; [grext_side| grext_side| grb_side]
  end.
Ltac grchain_with atom :=
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [grchain_with atom| intros ? ?; grchain_with atom]
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [grchain_with atom| intros ? ?; grchain_with atom]
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchain_with atom
  | |- _ => atom
  end.
(** [grsolve_with atom] on a goal [RSD .. m1 m2] *)
Ltac grsolve_with atom := intros ?E0 ?w0; grchain_with atom.

(* ===================================================================== *)
(** ** J3 (e) (c): THE ROOM an arm's library grants consume. [LROOM l c] (CapLaws): a library of [l] blocks has room for
    [c] more grants. An arm that makes library grants is proved from room [kin] at its start: every atom of its chain is
    either a zliftD whose grants are at most [K] per call (room [k] to room [k - K], ZArmsFactsR.zliftD_Rk) or a GENERIC
    atom, which keeps the room by the FRAME: run it at [CAPr k := CAP /\ LROOM (length B) k], [LROOMr k l c := LROOM l
    (c + k)], a pair that satisfies every CapLaws field ([CL_r]), so every RSimD lemma and every closed helper applies *)
(* ===================================================================== *)
Section Room.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Variable CL : CapLaws RXcap CAP LROOM.
Context {T H : Type}.
#[local] Abbreviation W := (dstate (P1 * P2) T H).
#[local] Abbreviation MD1 := (MD S1 P1 T H).
#[local] Abbreviation MD2 := (MD S2 P2 T H).
#[local] Abbreviation RSDat := (RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

Definition CAPr (k : Z) : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop :=
  fun live A B E => CAP live A B E /\ LROOM (length B) k.
Definition LROOMr (k : Z) : nat -> Z -> Prop := fun l c => LROOM l (c + k).

Lemma CL_r k : 0 <= k -> CapLaws RXcap (CAPr k) (LROOMr k).
Proof.
  intros Hk. unfold CAPr, LROOMr. split.
  - intros live A B E n [HC _] H1 H2. exact (CL.(cl_DH_arena) _ _ _ _ _ HC H1 H2).
  - intros live A B E pq n [HC HR] H1 H2. split; [exact (CL.(cl_CAP_push) _ _ _ _ pq _ HC H1 H2)| exact HR].
  - intros live A B E [HC HR]. split; [exact (CL.(cl_CAP_release) _ _ _ _ HC)| exact HR].
  - intros live A B E req [HC _] HR Hr. apply (CL.(cl_DH_lib) _ _ _ _ _ HC); [| exact Hr].
    eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros live A B E b pq req [HC _] HR Hr. split.
    + apply (CL.(cl_CAP_lpush) _ _ _ _ b pq req HC); [| exact Hr]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
    + cbn [length]. apply CL.(cl_LROOM_push); [lia|]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros live A B B' E Hi Hl [HC HR]. split; [exact (CL.(cl_CAP_sub) _ _ _ _ _ Hi Hl HC)| exact (CL.(cl_LROOM_rem) _ _ _ Hl HR)].
  - intros l c c' Hc HR. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros l c Hc HR. apply CL.(cl_LROOM_push); [lia|]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros l l' c Hl HR. exact (CL.(cl_LROOM_rem) _ _ _ Hl HR).
Qed.

(** THE FRAME: a step in lockstep at [CAPr k] keeps room [k] *)
Lemma RSDat_frame_eq {A} k E w (m1 : MD1 A) (m2 : MD2 A) :
  RSimD.RSDat (CAP:=CAPr k) step1 step2 Phi1 Phi2 RX E w m1 m2 eqA -> LROOM (length (d_blocks w)) k ->
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k).
Proof.
  intros Hm HR. unfold RSimD.RSDat in *. eapply rsim_pre.
  - eapply rsim_post; [exact Hm|]. intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 (w' & HQ & H1 & H2 & HX & HC & HR').
    exists w'. cbn [Datatypes.fst Datatypes.snd] in *. splits; [exact HQ| exact HR'| exact H1| exact H2| split; [exact HX| exact HC]].
  - intros s1 mo1 s2 mo2 [HX HC]. split; [exact HX| split; [exact HC| exact HR]].
Qed.

(** the chain's rules: an atom then its continuation (the room passes through); a compound left part whose continuation
    is carried in the post (no join point, so the room index never needs to be guessed); a last atom; the room's
    monotonicity *)
Lemma RSDat_bind_room {A B1 B2} k E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> RSDat E w' (f1 a) (f2 a) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 [<- HR]. exact (Hk w' a1 HR). Qed.
Lemma RSDat_bind_cps {A B1 B2} E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ RSDat E w' (f1 a1) (f2 a2) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 [_ Hk]. exact Hk. Qed.
Lemma RSDat_post_room {A} k E w (m1 : MD1 A) (m2 : MD2 A) (QB : W -> A -> A -> Prop) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> QB w' a a) -> RSDat E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 [<- HR]. exact (Hk w' a1 HR). Qed.
(** an arm's interface field from its room proof *)
Lemma RSDat_room_eqA {A} k E w (m1 : MD1 A) (m2 : MD2 A) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) -> RSDat E w m1 m2 eqA.
Proof. intros Hm. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 [Ha _]. exact Ha. Qed.

(* J3 (e) (d): rsim_conj1 / RSDat_conj1 live in Section RSimD (Generic), with the side-1-invariant judgement RSDatI *)

(** the VALUE-FACT route (                       ): an atom's post may also carry a fact [R] about its result, which the
    chain puts in context for the rest of the arm (R is absent, i.e. True, at every framed atom) *)
Lemma RSDat_bind_roomR {A B1 B2} k (R : A -> Prop) E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> RSDat E w' (f1 a) (f2 a) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa). exact (Hk w' a1 HR HRa). Qed.
Lemma RSDat_post_roomR {A} k (R : A -> Prop) E w (m1 : MD1 A) (m2 : MD2 A) (QB : W -> A -> A -> Prop) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> QB w' a a) -> RSDat E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa). exact (Hk w' a1 HR HRa). Qed.

Lemma Forall_nthN {A} (P : A -> Prop) (l : list A) n d : Forall P l -> P d -> P (nthN n l d).
Proof. intros HF Hd. revert n. induction HF as [|x l Hx Hl IH]; intros n; cbn; [exact Hd|]. destruct (n =? 0)%N; [exact Hx| apply IH]. Qed.

(** dsl_hget's hit IS an entry of the handle table (the cursor step leaves the table alone): a fact of every entry, and of
    the empty one, holds of it *)
Lemma dsl_hget_Rk L kind k E w (P : handle H -> Prop) :
  Forall P (d_h w) -> P h_empty -> LROOM (length (d_blocks w)) k ->
  RSDat E w (dsl_hget (St:=S1) (ptr:=P1) L kind) (dsl_hget (St:=S2) (ptr:=P2) L kind)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ match a1 with Some (_, e) => P e | None => True end).
Proof.
  intros HF HP HR. unfold dsl_hget, dsl_choice.
  eapply RSimD.RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ d_h w' = d_h w /\ d_blocks w' = d_blocks w).
  - eapply RSimD.RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ d_h w' = d_h w /\ d_blocks w' = d_blocks w).
    + unfold dsl_u8, RSimD.RSDat, pureD. autorewrite with rdmap.
      destruct (d_fe w <=? d_pc w); apply rsim_ret; intros s1 mo1 s2 mo2 HRW.
      * exists w. cbn [Datatypes.fst Datatypes.snd]. splits; reflexivity || exact HRW.
      * exists (sd_pc w (d_pc w + 1)). cbn [Datatypes.fst Datatypes.snd]. splits; try reflexivity.
        exact (RSimD.RW_fields RX E w _ _ _ _ _ eq_refl HRW).
    + intros w1 b1 b2 (<- & H1 & B1). apply RSimD.RSDat_retg. cbv beta. splits; [reflexivity| exact H1| exact B1].
  - intros w2 st1 st2 (<- & H2 & B2). unfold RSimD.RSDat, pureD. autorewrite with rdmap.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 st1 kind (d_h w2)) as [slot|]; apply rsim_ret; intros s1 mo1 s2 mo2 HRW;
      exists w2; cbn [Datatypes.fst Datatypes.snd]; splits; try reflexivity; try exact HRW.
    + rewrite B2. exact HR.
    + rewrite H2. apply Forall_nthN; [exact HF| exact HP].
    + rewrite B2. exact HR.
Qed.
End Room.

(** THE ROOM CHAIN. On a goal [RSDat E w m1 m2 QB] with a room hypothesis [LROOM (length (d_blocks w)) k] in context:
    [atomp] proves a budgeted atom's goal [RSDat E w a1 a2 (fun w' x1 x2 => x1 = x2 /\ LROOM .. ?k')] (or fails);
    every other atom is FRAMED: [fsetup k] poses the client's laws at [CAPr k] (at least [CL_r CL k _]) and [fatom] proves
    it at [CAPr k] exactly as [grchain_with] would. The leaves close the room by [cl_LROOM_mono] and lia. *)
Ltac gproom :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks ?w)) ?k' =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?k |- _ => eapply (cl_LROOM_mono CLh); [| exact HR]; lia
      end
  end.
(** the room of the goal's witness (for a budgeted atom's spec) *)
Ltac gproom_k :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with HR : L (length (d_blocks w)) ?k |- _ => constr:(k) end
  end.
Ltac gpframe fsetup fatom :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?k |- _ =>
          eapply (RSDat_frame_eq _ _ _ _ _ k); [fsetup k; grchain_with fatom| exact HR]
      end
  end.
(** a scrutinee that is not a variable keeps its equation (a value fact about it may need it at a leaf) *)
Ltac gpdestr x := first [is_var x; destruct x | destruct x eqn:?Heq].
(** [gpchainR atompR leafR atomp fsetup fatom]: [gpchain] with the VALUE-FACT route. [atompR] proves an atom's goal
    [RSDat E w a1 a2 (fun w' x1 x2 => x1 = x2 /\ LROOM .. ?k' /\ ?R x1)] (or fails); the chain then has [R a] in context;
    [leafR] closes the value fact a leaf owes when the goal's own post carries one *)
Ltac gpchainR atompR leafR atomp fsetup fatom :=
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainR atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainR atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafR atompR leafR atomp fsetup fatom])
  end
with gpleafR atompR leafR atomp fsetup fatom :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainR atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainR atompR leafR atomp fsetup fatom
  end
with gpatom atomp fsetup fatom := first [atomp | gpframe fsetup fatom].
(** no budgeted atom carries a value fact: the plain room chain *)
Ltac gpnoR := idtac; fail.
Ltac gpchain atomp fsetup fatom := gpchainR gpnoR gpnoR atomp fsetup fatom.

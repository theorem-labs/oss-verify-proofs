(* [comment removed for export]





































 *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(** ** Budgets (dsl.h "budgets"; the defaults -- no wasmedge-po override)     *)
(* ------------------------------------------------------------------------- *)

(** A project that #defines one of these lower instantiates [dsl_limits]
    accordingly; [dsl_defaults] is dsl.h's. *)
Record dsl_limits := {
  DSL_BUF_MAX  : N;   (* 64 KiB *)
  DSL_LIVE_MAX : N;   (* 4 MiB *)
  DSL_STEPS    : N;   (* 4096 *)
  DSL_HANDLES  : N;   (* 16 *)
  DSL_KIND_MAX : Z;   (* 64 *)
  DSL_OUT_MAX  : N;   (* 256 KiB *)
  DSL_LINE_MAX : N;   (* 240 *)
  DSL_SER_MAX  : N;   (* 4 MiB *)
  (** [sizeof(dsl_arena_hdr)]: a union of {two pointers} with long double,
      void*, uint64_t = 16 bytes on riscv64 LP64D (verified in the image:
      dsl_dup computes total = n + 16). *)
  DSL_ARENA_HDR : N
}.

Definition dsl_defaults : dsl_limits := {|
  DSL_BUF_MAX  := 65536;
  DSL_LIVE_MAX := 4194304;
  DSL_STEPS    := 4096;
  DSL_HANDLES  := 16;
  DSL_KIND_MAX := 64;
  DSL_OUT_MAX  := 262144;
  DSL_LINE_MAX := 240;
  DSL_SER_MAX  := 4194304;
  DSL_ARENA_HDR := 16 |}.

(** Operation results (dsl.h). *)
Definition DSL_OK     : Z := 0.
Definition DSL_LIBERR : Z := 1.
Definition DSL_SKIP   : Z := 2.
Definition DSL_NONE   : Z := 3.

(* ------------------------------------------------------------------------- *)
(** ** The environment oracle                                                 *)
(* ------------------------------------------------------------------------- *)

(** Everything in a run that is NOT a function of the input file.  dsl.h
    rule 4 leaves exactly one such thing inside the VM: whether the real
    allocator behind [                    ] refuses the arena a block
    ([env_arena k] = the k-th arena malloc of the PROCESS is refused).
    [env_chan c k] is a family of further boolean streams for a PROJECT
    model's own environment dependence (typically: channel 0 indexed by
    the schedule tick = "the library's i-th allocation fails for real").
    Under qemu with ample memory every stream is constantly [false]. *)
Record dsl_env := {
  env_arena : N -> bool;
  env_chan  : N -> N -> bool
}.

Definition env_never : dsl_env :=
  {| env_arena := fun _ => false; env_chan := fun _ _ => false |}.

(* ------------------------------------------------------------------------- *)
(** ** The state                                                              *)
(* ------------------------------------------------------------------------- *)

Record handle (H : Type) := { h_kind : Z; h_p : option H; h_n : Z }.
Arguments h_kind {H} _. Arguments h_p {H} _. Arguments h_n {H} _.

Definition h_empty {H} : handle H := {| h_kind := 0; h_p := None; h_n := 0 |}.

Record vm (T H : Type) := {
  (** the current frame's unread operand bytes: prog[pc..frame_end) *)
  v_fr : list byte;
  (** config, verbatim ([V->cfg], [V->cfg_len]) *)
  v_cfg : list byte;
  (** decoded mode *)
  v_repeats : N;
  v_terse : bool;
  v_step_max : N;
  (** accounting -- VM-private: a project op never writes these *)
  v_budget : N;
  v_steps : N;
  v_n_ok : N; v_n_liberr : N; v_n_skip : N;
  v_saw_liberr : bool;
  v_last_rc : Z;
  v_n_chk : N; v_n_fail : N;
  v_failed : bool;
  v_alloc_base : Z;       (* [unsigned]: the tick count at the top of this repeat *)
  (** output *)
  v_out_bytes : N;
  v_out_written : N;
  v_digest : Z;           (* uint64_t *)
  v_out : list (list byte);   (* emit_bytes calls of THIS PROCESS so far, most recent first *)
  (** filler *)
  v_rng : Z;              (* uint64_t *)
  (** arena: only the live byte count is observable (rule 3) *)
  v_live : N;
  (** handles: exactly DSL_HANDLES entries *)
  v_h : list (handle H);
  (** dsl_flag's reservoir *)
  v_bits : Z; v_nbits : N;
  (** process-global:                's schedule -- the header u32
      [          ] (armed by cli.c before target_run) and the tick
      counter [     ] (unsigned); the extension is [sched_ext v_cfg] *)
  v_sched32 : Z;
  v_alloc_n : Z;
  (** process-global: oracle and its consultation counters *)
  v_env : dsl_env;
  v_arena_calls : N;
  (** the project's own state (file-scope statics and V->scratch) *)
  v_t : T
}.

Arguments v_fr {T H} _.          Arguments v_cfg {T H} _.
Arguments v_repeats {T H} _.     Arguments v_terse {T H} _.
Arguments v_step_max {T H} _.    Arguments v_budget {T H} _.
Arguments v_steps {T H} _.       Arguments v_n_ok {T H} _.
Arguments v_n_liberr {T H} _.    Arguments v_n_skip {T H} _.
Arguments v_saw_liberr {T H} _.  Arguments v_last_rc {T H} _.
Arguments v_n_chk {T H} _.       Arguments v_n_fail {T H} _.
Arguments v_failed {T H} _.      Arguments v_alloc_base {T H} _.
Arguments v_out_bytes {T H} _.   Arguments v_out_written {T H} _.
Arguments v_digest {T H} _.      Arguments v_out {T H} _.
Arguments v_rng {T H} _.         Arguments v_live {T H} _.
Arguments v_h {T H} _.           Arguments v_bits {T H} _.
Arguments v_nbits {T H} _.       Arguments v_alloc_n {T H} _.
Arguments v_sched32 {T H} _.
Arguments v_env {T H} _.         Arguments v_arena_calls {T H} _.
Arguments v_t {T H} _.

(** Field update boilerplate (one setter per field a primitive writes). *)
Section Setters.
  Context {T H : Type}.
  Implicit Types (v : vm T H).

  Definition set_fr v (x : list byte) : vm T H := {| v_fr := x; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_bits v (b : Z) (nb : N) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := b; v_nbits := nb; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_rng v (x : Z) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := x; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_arena v (live calls : N) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := live; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := calls; v_t := v_t v |}.
  Definition set_out v (ob ow : N) (dg : Z) (out : list (list byte)) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := ob; v_out_written := ow; v_digest := dg; v_out := out; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_h v (x : list (handle H)) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := x; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_alloc_n v (x : Z) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := x; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
  Definition set_t v (x : T) : vm T H := {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := v_budget v; v_steps := v_steps v; v_n_ok := v_n_ok v; v_n_liberr := v_n_liberr v; v_n_skip := v_n_skip v; v_saw_liberr := v_saw_liberr v; v_last_rc := v_last_rc v; v_n_chk := v_n_chk v; v_n_fail := v_n_fail v; v_failed := v_failed v; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := x |}.
  (** The VM-private accounting block, written only by DslRun. *)
  Definition set_acct v (budget steps nok nerr nskip : N) (saw : bool) (last : Z) (nchk nfail : N) (failed : bool) : vm T H :=
    {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := budget; v_steps := steps; v_n_ok := nok; v_n_liberr := nerr; v_n_skip := nskip; v_saw_liberr := saw; v_last_rc := last; v_n_chk := nchk; v_n_fail := nfail; v_failed := failed; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
End Setters.

(* ------------------------------------------------------------------------- *)
(** ** The monad                                                              *)
(* ------------------------------------------------------------------------- *)

Definition M (T H A : Type) := vm T H -> A * vm T H.

Section Monad.
  Context {T H : Type}.

  Definition ret {A} (a : A) : M T H A := fun v => (a, v).
  Definition bind {A B} (m : M T H A) (f : A -> M T H B) : M T H B :=
    fun v => let '(a, v') := m v in f a v'.
  Definition get : M T H (vm T H) := fun v => (v, v).
  Definition put (v : vm T H) : M T H unit := fun _ => (tt, v).
  Definition modify (f : vm T H -> vm T H) : M T H unit := fun v => (tt, f v).
End Monad.

(** The levels are those of LinuxProcessSemantics.Monad's [sys_scope]
    notations, so a file may import both worlds. *)
Declare Scope dslm_scope.
Notation "x <- m ;; k" := (bind m (fun x => k))
  (at level 100, m at next level, k at level 200, right associativity) : dslm_scope.
Notation "m ;;; k" := (bind m (fun _ => k))
  (at level 100, k at level 200, right associativity) : dslm_scope.
Local Open Scope dslm_scope.

(** Iterate a monadic body over a list / a count (project helpers). *)
Section Iter.
  Context {T H : Type}.
  Fixpoint mfor {A B} (l : list A) (f : A -> M T H B) : M T H (list B) :=
    match l with
    | [] => ret []
    | x :: t => y <- f x ;; ys <- mfor t f ;; ret (y :: ys)
    end.
  Fixpoint mrep_aux {A} (k : nat) (i : N) (f : N -> M T H A) (acc : list A) : M T H (list A) :=
    match k with
    | O => ret (rev' acc)
    | S k' => y <- f i ;; mrep_aux k' (N.succ i) f (y :: acc)
    end.
  (** [f 0; f 1; ...; f (n-1)] in order, results in order. *)
  Definition mrep {A} (n : N) (f : N -> M T H A) : M T H (list A) := mrep_aux (N.to_nat n) 0 f [].
End Iter.

(* ------------------------------------------------------------------------- *)
(** ** The cursor: dsl_u8 .. dsl_bounded, dsl_take                            *)
(* ------------------------------------------------------------------------- *)

Section Cursor.
  Context {T H : Type}.
  Variable L : dsl_limits.
  Implicit Types (v : vm T H).

  (** dsl_u8: "if (V->pc >= V->frame_end) return 0; return V->prog[V->pc++];" *)
  Definition dsl_u8 : M T H Z := fun v =>
    match v_fr v with
    | [] => (0, v)
    | b :: t => (b, set_fr v t)
    end.

  (** dsl_u16: "a = dsl_u8(V), b = dsl_u8(V); return a | (b << 8);" -- two
      statements' worth of sequencing is explicit in C here (comma in a
      declaration is a sequence point). *)
  Definition dsl_u16 : M T H Z :=
    a <- dsl_u8 ;; b <- dsl_u8 ;; ret (a + 256 * b).

  (** dsl_u32: "a = dsl_u16(V); return a | (dsl_u16(V) << 16);" *)
  Definition dsl_u32 : M T H Z :=
    a <- dsl_u16 ;; b <- dsl_u16 ;; ret (a + 65536 * b).

  (** dsl_vop_u64 (the VM's; also the natural project u64 reader):
      "lo = dsl_u32(V); hi = dsl_u32(V); return lo | (hi << 32);" *)
  Definition dsl_u64 : M T H Z :=
    lo <- dsl_u32 ;; hi <- dsl_u32 ;; ret (lo + 4294967296 * hi).

  (** dsl_flag: "if (V->nbits == 0) { V->bits = dsl_u8(V); V->nbits = 8; }
      V->nbits--; b = bits & 1; bits >>= 1; return b;" *)
  Definition dsl_flag : M T H bool := fun v =>
    let '(v1, bits, nb) :=
      (if (v_nbits v =? 0)%N
       then let '(b, v') := dsl_u8 v in (v', b, 8%N)
       else (v, v_bits v, v_nbits v)) in
    (Z.odd bits, set_bits v1 (Z.shiftr bits 1) (N.pred nb)).

  (** dsl_choice: "b = dsl_u8(V); return n ? (b % n) : 0u;" *)
  Definition dsl_choice (n : N) : M T H N :=
    b <- dsl_u8 ;; ret (if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N).

  (** dsl_bounded: "v = dsl_u16(V); if (cap > DSL_BUF_MAX) cap = DSL_BUF_MAX;
      return v % (cap + 1);" *)
  Definition dsl_bounded (cap : N) : M T H N :=
    x <- dsl_u16 ;;
    let cap' := if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap in
    ret (Z.to_N x mod (cap' + 1))%N.

  (** dsl_take: "want = dsl_bounded(V, cap); if (pc >= frame_end) { *out_n
      = 0; return ""; } avail = frame_end - pc; if (want > avail) want =
      avail; p = prog + pc; pc += want; *out_n = want; return p;"
      The model returns the slice; its length is [*out_n]. *)
  Definition dsl_take (cap : N) : M T H (list byte) :=
    want <- dsl_bounded cap ;;
    fun v => let '(sl, rest) := lsplitN want (v_fr v) in (sl, set_fr v rest).

  (** How many operand bytes remain (dsl_expect_need's [frame_end - pc]). *)
  Definition fr_avail : M T H N := fun v => (lengthN (v_fr v), v).

  (** The config bytes ([V->cfg], [V->cfg_len]). *)
  Definition get_cfg : M T H (list byte) := fun v => (v_cfg v, v).
End Cursor.

(* ------------------------------------------------------------------------- *)
(** ** The filler: dsl_rand, dsl_fill                                         *)
(* ------------------------------------------------------------------------- *)

(** xorshift64 step then the multiply: "x ^= x >> 12; x ^= x << 25; x ^= x
    >> 27; V->rng = x; return x * 0x2545F4914F6CDD1DULL;" *)
Definition xorshift_next (x : Z) : Z :=
  let x1 := Z.lxor x (shr64 x 12) in
  let x2 := Z.lxor x1 (shl64 x1 25) in
  Z.lxor x2 (shr64 x2 27).

Definition rand_mult : Z := 0x2545F4914F6CDD1D.
(** [rand_mult mod 2^32]: dsl_fill keeps only bits 24..31 of the product,
    which depend on the low 32 bits of the operands alone ([fill_byte_spec]);
    the 32x32-bit product is ~4x cheaper under [vm_compute] than the
    64x64-bit one, and dsl_fill is the one place the model does tens of
    thousands of them (a 64 KiB dsl_buf). *)
Definition rand_mult_lo : Z := 0x4F6CDD1D.

(** "(unsigned char)(dsl_rand(V) >> 24)" given the UPDATED xorshift state
    [x'] (dsl_rand returns [x' * rand_mult] in uint64_t). *)
Definition fill_byte (x' : Z) : Z :=
  Z.land (Z.shiftr (m32 (m32 x' * rand_mult_lo)) 24) 255.

Lemma fill_byte_spec x' : fill_byte x' = (m64 (x' * rand_mult) / 2^24) mod 256.
Proof.
  unfold fill_byte. rewrite !m32_mod, m64_mod.
  unfold two32, two64. change 4294967296 with (2^32). change 18446744073709551616 with (2^64).
  replace rand_mult_lo with (rand_mult mod 2^32) by reflexivity.
  rewrite <- Z.mul_mod by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change 256 with (2^8).
  apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia.
    rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section Filler.
  Context {T H : Type}.

  Definition dsl_rand : M T H Z := fun v =>
    let x := xorshift_next (v_rng v) in
    (m64 (x * rand_mult), set_rng v x).

  (** dsl_fill: "q[i] = (unsigned char)(dsl_rand(V) >> 24)" for i < n.
      Pure form over the rng state, then the monadic wrapper. *)
  Fixpoint fill_bytes (k : nat) (x : Z) (acc : list byte) : list byte * Z :=
    match k with
    | O => (rev' acc, x)
    | S k' => let x' := xorshift_next x in
              fill_bytes k' x' (fill_byte x' :: acc)
    end.

  Definition dsl_fill (n : N) : M T H (list byte) := fun v =>
    let '(bs, x) := fill_bytes (N.to_nat n) (v_rng v) [] in (bs, set_rng v x).
End Filler.

(* ------------------------------------------------------------------------- *)
(** ** The arena: dsl_zalloc, dsl_dup, dsl_cstr, dsl_buf                      *)
(* ------------------------------------------------------------------------- *)

(** Rule 3 makes an arena block's ADDRESS unobservable; what the VM's
    behaviour depends on is only (a) whether the block was granted and (b)
    the live byte count.  A granted block is represented by its CONTENTS
    (a byte list the project keeps in its payload type if it wants). *)
Section Arena.
  Context {T H : Type}.
  Variable L : dsl_limits.

  (** dsl_zalloc n: "if (n > DSL_BUF_MAX) return NULL; total = 16 + n;
      if (live + total > DSL_LIVE_MAX) return NULL;
      h =                     (total); if (!h) return NULL; ... live += total;"
      Returns [true] iff granted.  The real malloc is consulted -- and the
      oracle's arena stream advanced -- only when both caps pass, exactly
      where C calls it. *)
  Definition dsl_zalloc (n : N) : M T H bool := fun v =>
    if (DSL_BUF_MAX L <? n)%N then (false, v)
    else let total := (DSL_ARENA_HDR L + n)%N in
         if (DSL_LIVE_MAX L <? v_live v + total)%N then (false, v)
         else let k := v_arena_calls v in
              if env_arena (v_env v) k
              then (false, set_arena v (v_live v) (N.succ k))
              else (true, set_arena v (v_live v + total)%N (N.succ k)).

  (** dsl_dup p n extra: "if (n > MAX || extra > MAX || n + extra > MAX)
      return NULL; q = dsl_zalloc(V, n + extra); ...; memcpy".  Returns the
      zero-padded copy, or None (=> the caller's DSL_SKIP). *)
  Definition dsl_dup (p : list byte) (extra : N) : M T H (option (list byte)) :=
    let n := lengthN p in
    if ((DSL_BUF_MAX L <? n) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? n + extra))%N%bool
    then ret None
    else ok <- dsl_zalloc (n + extra) ;;
         ret (if ok then Some (p ++ repeatN extra 0) else None).

  (** dsl_cstr cap: "p = dsl_take(V, cap, &n); return dsl_dup(V, p, n, 1);" *)
  Definition dsl_cstr (cap : N) : M T H (option (list byte)) :=
    p <- dsl_take L cap ;; dsl_dup p 1.

  (** dsl_buf cap: "n = dsl_bounded(V, cap); p = dsl_zalloc(V, n ? n : 1);
      if (!p) { *out_n = 0; return NULL; } if (n) dsl_fill(V, p, n);"
      Returns Some contents (length n; the n = 0 block is one zero byte the
      project never reads, represented as []) or None. *)
  Definition dsl_buf (cap : N) : M T H (option (list byte)) :=
    n <- dsl_bounded L cap ;;
    ok <- dsl_zalloc (if (n =? 0)%N then 1%N else n) ;;
    if ok then (bs <- dsl_fill n ;; ret (Some bs)) else ret None.

  Definition get_live : M T H N := fun v => (v_live v, v).
End Arena.

(* ------------------------------------------------------------------------- *)
(** ** The output: dsl_fold, dsl_vnote_v, dsl_note, dsl_vnote, dsl_report     *)
(* ------------------------------------------------------------------------- *)

Section Output.
  Context {T H : Type}.
  Variable L : dsl_limits.

  (** dsl_fold: the digest absorbs bytes. *)
  Definition dsl_fold (bs : list byte) : M T H unit := fun v =>
    (tt, set_out v (v_out_bytes v) (v_out_written v) (fnv_fold (v_digest v) bs) (v_out v)).

  (** dsl_vnote_v fold line: [line] is the FULLY FORMATTED vsnprintf result
      (the project model renders its own format string with DslBytes'
      fragments).  "n = r < 239 ? r : 239; out_bytes += n; if (fold)
      dsl_fold(line, n); if (terse) return; if (out_written + n >
      DSL_OUT_MAX) return; out_written += n; emit_bytes(line, n);"
      (vsnprintf cannot fail on these formats, so [r < 0] is not modelled.) *)
  Definition dsl_vnote_v (fold : bool) (line : list byte) : M T H unit := fun v =>
    let l := ltakeN (N.pred (DSL_LINE_MAX L)) line in
    let n := lengthN l in
    let ob := (v_out_bytes v + n)%N in
    let dg := if fold then fnv_fold (v_digest v) l else v_digest v in
    if v_terse v then (tt, set_out v ob (v_out_written v) dg (v_out v))
    else if (DSL_OUT_MAX L <? v_out_written v + n)%N
         then (tt, set_out v ob (v_out_written v) dg (v_out v))
         else (tt, set_out v ob (v_out_written v + n)%N dg (l :: v_out v)).

  (** dsl_note: a project's line, FOLDED. *)
  Definition dsl_note (line : list byte) : M T H unit := dsl_vnote_v true line.

  (** dsl_vnote: the VM's own line, NEVER folded. *)
  Definition dsl_vnote (line : list byte) : M T H unit := dsl_vnote_v false line.

  (** dsl_report what rc p n:
      dsl_note("%s rc=%d n=%lu h=%016llx\n", what, rc, n, fnv(p[0..n))). *)
  Definition report_line (what : list byte) (rc : Z) (p : list byte) : list byte :=
    what ++ s" rc=" ++ sdecZ rc ++ s" n=" ++ udecN (lengthN p)
         ++ s" h=" ++ hex16 (fnv64 p) ++ [10].

  Definition dsl_report (what : list byte) (rc : Z) (p : list byte) : M T H unit :=
    dsl_note (report_line what rc p).

  (** A raw [emit_bytes] outside dsl_vnote_v (only target_run's summary
      line uses this; exposed for DslRun). *)
  Definition emit_raw (bs : list byte) : M T H unit := fun v =>
    (tt, set_out v (v_out_bytes v) (v_out_written v) (v_digest v) (bs :: v_out v)).
End Output.

(* ------------------------------------------------------------------------- *)
(** ** The allocation-failure schedule (               ) and the oracle       *)
(* ------------------------------------------------------------------------- *)

Section Schedule.
  Context {T H : Type}.

  (**         i over (bits32, ext): "if (i < 32) return (bits32 >> i) & 1;
      k = (i-32) >> 3; j = (i-32) & 7; if (k >= ext_len) return 0;
      return (ext[k] >> j) & 1;"  with ext = the first min(config_len-2,
      4096) bytes of config[2..] (                , called by target_run). *)
  Definition sched_ext (cfg : list byte) : list byte :=
    match cfg with
    | _ :: _ :: e => ltakeN 4096 e
    | _ => []
    end.

  Definition allocinj_bit (bits32 : Z) (ext : list byte) (i : Z) : bool :=
    if i <? 32 then Z.testbit bits32 i
    else let k := Z.to_N ((i - 32) / 8) in
         let j := (i - 32) mod 8 in
         if (k <? lengthN ext)%N then Z.testbit (nthN k ext 0) j else false.

  (**                (armed: cli.c arms before target_run): "i =        ;
      return        (i);" -- ONE tick and its verdict. *)
  Definition allocinj_alloc_deny : M T H bool := fun v =>
    let i := v_alloc_n v in
    (allocinj_bit (v_sched32 v) (sched_ext (v_cfg v)) i, set_alloc_n v (m32 (i + 1))).

                         
  Definition allocinj_alloc_count : M T H Z := fun v => (v_alloc_n v, v).

  (** The project's window on the environment: consult stream [c] at
      index [k] (no state change; the project indexes it as it sees fit,
      typically by the tick it just took). *)
  Definition env_ask (c k : N) : M T H bool := fun v => (env_chan (v_env v) c k, v).

  (** Project state access.  (src/faultalloc.h's hook tier -- fa_malloc /
      fa_realloc = [fa_n++] then ONE [              ] -- keeps [fa_n] in
      the project's state [T]: see DslSelfTest's [fa_alloc].) *)
  Definition tget : M T H T := fun v => (v_t v, v).
  Definition tput (t : T) : M T H unit := fun v => (tt, set_t v t).
End Schedule.

(* ------------------------------------------------------------------------- *)
(** ** The handles: dsl_hclear, dsl_hput, dsl_hget, dsl_hdrop, dsl_hset       *)
(* ------------------------------------------------------------------------- *)

Section Handles.
  Context {T H : Type}.
  Variable L : dsl_limits.
  (** The project's destructor [dsl_kill(V, kind, p, n)]: may change the
      project's state (and, for a C++ project, nothing the VM sees); MUST
      NOT emit (dsl.h contract). *)
  Variable kill : Z -> option H -> Z -> M T H unit.

  Definition get_handles : M T H (list (handle H)) := fun v => (v_h v, v).
  Definition handle_at (slot : N) : M T H (handle H) := fun v => (nthN slot (v_h v) h_empty, v).

  (** dsl_hclear slot: "if (h[slot].kind != 0) { save; clear the slot;
      dsl_kill(V, kind, p, n); }" -- cleared BEFORE the destructor runs. *)
  Definition dsl_hclear (slot : N) : M T H unit := fun v =>
    let e := nthN slot (v_h v) h_empty in
    if h_kind e =? 0 then (tt, v)
    else kill (h_kind e) (h_p e) (h_n e) (set_h v (set_nthN slot (v_h v) h_empty)).

  (** dsl_hput kind p n: "slot = dsl_choice(V, DSL_HANDLES); dsl_hclear(V,
      slot); h[slot] = (kind, p, n); return slot;" *)
  Definition dsl_hput (kind : Z) (p : option H) (n : Z) : M T H N :=
    slot <- dsl_choice (DSL_HANDLES L) ;;
    dsl_hclear slot ;;;
    modify (fun v => set_h v (set_nthN slot (v_h v) {| h_kind := kind; h_p := p; h_n := n |})) ;;;
    ret slot.

  (** The circular scan shared by hget/hdrop: the first i in 0..HANDLES-1
      with h[(start+i) % HANDLES].kind == kind. *)
  Fixpoint hscan (k : nat) (i : N) (start : N) (kind : Z) (hs : list (handle H)) : option N :=
    match k with
    | O => None
    | S k' => let slot := ((start + i) mod DSL_HANDLES L)%N in
              if h_kind (nthN slot hs h_empty) =? kind then Some slot
              else hscan k' (N.succ i) start kind hs
    end.

  (** dsl_hget kind: "start = dsl_choice(V, DSL_HANDLES); scan; return p
      (and *out_n = n) or NULL".  The model also returns the slot found,
      which C code cannot see but a project MODEL may find convenient; a
      faithful transcription simply ignores it.  NB: [Some (slot, e)]
      means "the scan hit a slot of that kind", which is what sets
      [*out_n]; the C caller's [p != NULL] is [h_p e <> None] -- the two
      differ only for a project that stores a NULL payload or asks for
      kind 0 (an empty slot "matches" kind 0 and yields NULL). *)
  Definition dsl_hget (kind : Z) : M T H (option (N * handle H)) :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    fun v => match hscan (N.to_nat (DSL_HANDLES L)) 0 start kind (v_h v) with
             | None => (None, v)
             | Some slot => (Some (slot, nthN slot (v_h v) h_empty), v)
             end.

  (** dsl_hdrop kind: "start = dsl_choice; scan; if found { dsl_hclear;
      return 1; } return 0;" *)
  Definition dsl_hdrop (kind : Z) : M T H bool :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    fun v => match hscan (N.to_nat (DSL_HANDLES L)) 0 start kind (v_h v) with
             | None => (false, v)
             | Some slot => let '(_, v') := dsl_hclear slot v in (true, v')
             end.

  (** dsl_hset kind old newp n: "for i in slot order: if (h[i].kind == kind
      && h[i].p == old) { h[i].p = newp; h[i].n = n; return 1; } return 0;"
      Pointer identity [p == old] is the project's predicate [is_old]. *)
  Fixpoint hset_scan (hs : list (handle H)) (kind : Z) (is_old : option H -> bool)
           (newp : option H) (n : Z) : option (list (handle H)) :=
    match hs with
    | [] => None
    | e :: t => if (h_kind e =? kind) && is_old (h_p e)
                then Some ({| h_kind := kind; h_p := newp; h_n := n |} :: t)
                else match hset_scan t kind is_old newp n with
                     | None => None
                     | Some t' => Some (e :: t')
                     end
    end.

  Definition dsl_hset (kind : Z) (is_old : option H -> bool) (newp : option H) (n : Z) : M T H bool :=
    fun v => match hset_scan (v_h v) kind is_old newp n with
             | None => (false, v)
             | Some hs => (true, set_h v hs)
             end.
End Handles.

(* ------------------------------------------------------------------------- *)
(** ** The serializer: dsl_ser_*                                              *)
(* ------------------------------------------------------------------------- *)

(** A project's [dsl_serialize] builds the byte STREAM it would have sunk
    (the concatenation of every dsl_ser_* call's bytes, in order); the VM
    applies DSL_SER_MAX and the trailer ([ser_close]).  The sink has no
    other state, so this is exact: byte k of the stream is accepted iff
    k < DSL_SER_MAX, and [truncated] is set iff the stream is longer. *)

Definition ser_u8  (v : Z) : list byte := [v mod 256].
Definition ser_u32 (v : Z) : list byte := le_bytes 4 v.
Definition ser_u64 (v : Z) : list byte := le_bytes 8 v.
(** int64_t through (uint64_t): two's complement. *)
Definition ser_i64 (v : Z) : list byte := le_bytes 8 (m64 v).
(** A double is sunk as its IEEE-754 bit pattern; the project supplies the
    pattern (the model has no floats). *)
Definition ser_f64 (bits : Z) : list byte := le_bytes 8 bits.
(** "u32 length then the bytes; NULL is 0xFFFFFFFF, distinct from \"\"."
    [strlen] stops at the first NUL: the project passes the C string's
    bytes up to (excluding) its terminator. *)
Definition ser_str (sv : option (list byte)) : list byte :=
  match sv with
  | None => ser_u32 4294967295
  | Some bs => let n := Z.of_N (lengthN bs) in
               ser_u32 (if 4294967294 <? n then 4294967294 else n) ++ bs
  end.
Definition ser_tag (t : Z) : list byte := ser_u8 t.
Definition ser_bytes (bs : list byte) : list byte := bs.

Record ser_result := { sr_n : N; sr_h : Z; sr_trunc : bool }.

(** dsl_ser_init .. dsl_ser_bytes* .. dsl_ser_close over the whole stream:
    n = min(len, MAX); h = fnv(basis, first n bytes) then the trailer byte
    [truncated != 0] folded: "S->h ^= (truncated != 0); S->h *= prime". *)
Definition ser_close (L : dsl_limits) (stream : list byte) : ser_result :=
  let '(acc, rest) := lsplitN (DSL_SER_MAX L) stream in
  let trunc := match rest with [] => false | _ => true end in
  {| sr_n := lengthN acc;
     sr_h := fnv_step (fnv64 acc) (if trunc then 1 else 0);
     sr_trunc := trunc |}.

(* ------------------------------------------------------------------------- *)
(** ** What a project op returns to the dispatch loop                         *)
(* ------------------------------------------------------------------------- *)

(** How a process that ends INSIDE an op (or dsl_begin/dsl_end) ends:
    [d_status] is the exit status (>= 0: exit()/_Exit()) or minus the
    signal number (abort() = -6, a trap = -4/-11); [d_flushed] says whether
    stdio's stdout buffer was flushed before the end (exit() and an explicit
    fflush do; _Exit, abort and a fatal signal do not -- the bytes still in
    musl's 1024-byte stdout buffer are then never written); [d_stderr] is
    what the dying path wrote to fd 2. *)
Record death := { d_status : Z; d_flushed : bool; d_stderr : list byte }.

(** [SR_rc r]: dsl_step returned [r] (DSL_OK / DSL_LIBERR / anything else
    is normalised to DSL_SKIP by the loop, as in C).
    [SR_bad_alloc]: (C++ drivers compiled with exceptions only) a
    std::bad_alloc escaped dsl_step and was caught at the frame boundary by
                               ; the LOOP then notes
    "step: allocation refused (bad_alloc)" and takes DSL_LIBERR.
    [SR_die d]: the PROCESS ended inside the op (exit(), abort(), a trap,
    a driver's out-of-memory policy): no further frame, no teardown, no
    summary line. *)
Inductive step_result :=
  | SR_rc (r : Z)
  | SR_bad_alloc
  | SR_die (d : death).

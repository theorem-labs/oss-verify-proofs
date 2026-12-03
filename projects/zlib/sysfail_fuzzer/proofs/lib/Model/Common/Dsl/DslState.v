(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
 
 



Record dsl_limits := {
  DSL_BUF_MAX  : N;    
  DSL_LIVE_MAX : N;    
  DSL_STEPS    : N;    
  DSL_HANDLES  : N;    
  DSL_KIND_MAX : Z;    
  DSL_OUT_MAX  : N;    
  DSL_LINE_MAX : N;    
  DSL_SER_MAX  : N;    
  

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

 
Definition DSL_OK     : Z := 0.
Definition DSL_LIBERR : Z := 1.
Definition DSL_SKIP   : Z := 2.
Definition DSL_NONE   : Z := 3.

 
 
 



Record dsl_env := {
  env_arena : N -> bool;
  env_chan  : N -> N -> bool
}.

Definition env_never : dsl_env :=
  {| env_arena := fun _ => false; env_chan := fun _ _ => false |}.

 
 
 

Record handle (H : Type) := { h_kind : Z; h_p : option H; h_n : Z }.
Arguments h_kind {H} _. Arguments h_p {H} _. Arguments h_n {H} _.

Definition h_empty {H} : handle H := {| h_kind := 0; h_p := None; h_n := 0 |}.

Record vm (T H : Type) := {
   
  v_fr : list byte;
   
  v_cfg : list byte;
   
  v_repeats : N;
  v_terse : bool;
  v_step_max : N;
   
  v_budget : N;
  v_steps : N;
  v_n_ok : N; v_n_liberr : N; v_n_skip : N;
  v_saw_liberr : bool;
  v_last_rc : Z;
  v_n_chk : N; v_n_fail : N;
  v_failed : bool;
  v_alloc_base : Z;        
   
  v_out_bytes : N;
  v_out_written : N;
  v_digest : Z;            
  v_out : list (list byte);    
   
  v_rng : Z;               
   
  v_live : N;
   
  v_h : list (handle H);
   
  v_bits : Z; v_nbits : N;
  

  v_sched32 : Z;
  v_alloc_n : Z;
   
  v_env : dsl_env;
  v_arena_calls : N;
   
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
   
  Definition set_acct v (budget steps nok nerr nskip : N) (saw : bool) (last : Z) (nchk nfail : N) (failed : bool) : vm T H :=
    {| v_fr := v_fr v; v_cfg := v_cfg v; v_repeats := v_repeats v; v_terse := v_terse v; v_step_max := v_step_max v; v_budget := budget; v_steps := steps; v_n_ok := nok; v_n_liberr := nerr; v_n_skip := nskip; v_saw_liberr := saw; v_last_rc := last; v_n_chk := nchk; v_n_fail := nfail; v_failed := failed; v_alloc_base := v_alloc_base v; v_out_bytes := v_out_bytes v; v_out_written := v_out_written v; v_digest := v_digest v; v_out := v_out v; v_rng := v_rng v; v_live := v_live v; v_h := v_h v; v_bits := v_bits v; v_nbits := v_nbits v; v_sched32 := v_sched32 v; v_alloc_n := v_alloc_n v; v_env := v_env v; v_arena_calls := v_arena_calls v; v_t := v_t v |}.
End Setters.

 
 
 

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



Declare Scope dslm_scope.
Notation "x <- m ;; k" := (bind m (fun x => k))
  (at level 100, m at next level, k at level 200, right associativity) : dslm_scope.
Notation "m ;;; k" := (bind m (fun _ => k))
  (at level 100, k at level 200, right associativity) : dslm_scope.
Local Open Scope dslm_scope.

 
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
   
  Definition mrep {A} (n : N) (f : N -> M T H A) : M T H (list A) := mrep_aux (N.to_nat n) 0 f [].
End Iter.

 
 
 

Section Cursor.
  Context {T H : Type}.
  Variable L : dsl_limits.
  Implicit Types (v : vm T H).

   
  Definition dsl_u8 : M T H Z := fun v =>
    match v_fr v with
    | [] => (0, v)
    | b :: t => (b, set_fr v t)
    end.

  

  Definition dsl_u16 : M T H Z :=
    a <- dsl_u8 ;; b <- dsl_u8 ;; ret (a + 256 * b).

   
  Definition dsl_u32 : M T H Z :=
    a <- dsl_u16 ;; b <- dsl_u16 ;; ret (a + 65536 * b).

  

  Definition dsl_u64 : M T H Z :=
    lo <- dsl_u32 ;; hi <- dsl_u32 ;; ret (lo + 4294967296 * hi).

  

  Definition dsl_flag : M T H bool := fun v =>
    let '(v1, bits, nb) :=
      (if (v_nbits v =? 0)%N
       then let '(b, v') := dsl_u8 v in (v', b, 8%N)
       else (v, v_bits v, v_nbits v)) in
    (Z.odd bits, set_bits v1 (Z.shiftr bits 1) (N.pred nb)).

   
  Definition dsl_choice (n : N) : M T H N :=
    b <- dsl_u8 ;; ret (if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N).

  

  Definition dsl_bounded (cap : N) : M T H N :=
    x <- dsl_u16 ;;
    let cap' := if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap in
    ret (Z.to_N x mod (cap' + 1))%N.

  

  Definition dsl_take (cap : N) : M T H (list byte) :=
    want <- dsl_bounded cap ;;
    fun v => let '(sl, rest) := lsplitN want (v_fr v) in (sl, set_fr v rest).

   
  Definition fr_avail : M T H N := fun v => (lengthN (v_fr v), v).

   
  Definition get_cfg : M T H (list byte) := fun v => (v_cfg v, v).
End Cursor.

 
 
 



Definition xorshift_next (x : Z) : Z :=
  let x1 := Z.lxor x (shr64 x 12) in
  let x2 := Z.lxor x1 (shl64 x1 25) in
  Z.lxor x2 (shr64 x2 27).

Definition rand_mult : Z := 0x2545F4914F6CDD1D.


Definition rand_mult_lo : Z := 0x4F6CDD1D.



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

  

  Fixpoint fill_bytes (k : nat) (x : Z) (acc : list byte) : list byte * Z :=
    match k with
    | O => (rev' acc, x)
    | S k' => let x' := xorshift_next x in
              fill_bytes k' x' (fill_byte x' :: acc)
    end.

  Definition dsl_fill (n : N) : M T H (list byte) := fun v =>
    let '(bs, x) := fill_bytes (N.to_nat n) (v_rng v) [] in (bs, set_rng v x).
End Filler.

 
 
 



Section Arena.
  Context {T H : Type}.
  Variable L : dsl_limits.

  

  Definition dsl_zalloc (n : N) : M T H bool := fun v =>
    if (DSL_BUF_MAX L <? n)%N then (false, v)
    else let total := (DSL_ARENA_HDR L + n)%N in
         if (DSL_LIVE_MAX L <? v_live v + total)%N then (false, v)
         else let k := v_arena_calls v in
              if env_arena (v_env v) k
              then (false, set_arena v (v_live v) (N.succ k))
              else (true, set_arena v (v_live v + total)%N (N.succ k)).

  

  Definition dsl_dup (p : list byte) (extra : N) : M T H (option (list byte)) :=
    let n := lengthN p in
    if ((DSL_BUF_MAX L <? n) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? n + extra))%N%bool
    then ret None
    else ok <- dsl_zalloc (n + extra) ;;
         ret (if ok then Some (p ++ repeatN extra 0) else None).

   
  Definition dsl_cstr (cap : N) : M T H (option (list byte)) :=
    p <- dsl_take L cap ;; dsl_dup p 1.

  

  Definition dsl_buf (cap : N) : M T H (option (list byte)) :=
    n <- dsl_bounded L cap ;;
    ok <- dsl_zalloc (if (n =? 0)%N then 1%N else n) ;;
    if ok then (bs <- dsl_fill n ;; ret (Some bs)) else ret None.

  Definition get_live : M T H N := fun v => (v_live v, v).
End Arena.

 
 
 

Section Output.
  Context {T H : Type}.
  Variable L : dsl_limits.

   
  Definition dsl_fold (bs : list byte) : M T H unit := fun v =>
    (tt, set_out v (v_out_bytes v) (v_out_written v) (fnv_fold (v_digest v) bs) (v_out v)).

  

  Definition dsl_vnote_v (fold : bool) (line : list byte) : M T H unit := fun v =>
    let l := ltakeN (N.pred (DSL_LINE_MAX L)) line in
    let n := lengthN l in
    let ob := (v_out_bytes v + n)%N in
    let dg := if fold then fnv_fold (v_digest v) l else v_digest v in
    if v_terse v then (tt, set_out v ob (v_out_written v) dg (v_out v))
    else if (DSL_OUT_MAX L <? v_out_written v + n)%N
         then (tt, set_out v ob (v_out_written v) dg (v_out v))
         else (tt, set_out v ob (v_out_written v + n)%N dg (l :: v_out v)).

   
  Definition dsl_note (line : list byte) : M T H unit := dsl_vnote_v true line.

   
  Definition dsl_vnote (line : list byte) : M T H unit := dsl_vnote_v false line.

  

  Definition report_line (what : list byte) (rc : Z) (p : list byte) : list byte :=
    what ++ s" rc=" ++ sdecZ rc ++ s" n=" ++ udecN (lengthN p)
         ++ s" h=" ++ hex16 (fnv64 p) ++ [10].

  Definition dsl_report (what : list byte) (rc : Z) (p : list byte) : M T H unit :=
    dsl_note (report_line what rc p).

  

  Definition emit_raw (bs : list byte) : M T H unit := fun v =>
    (tt, set_out v (v_out_bytes v) (v_out_written v) (v_digest v) (bs :: v_out v)).
End Output.

 
 
 

Section Schedule.
  Context {T H : Type}.

  

  Definition sched_ext (cfg : list byte) : list byte :=
    match cfg with
    | _ :: _ :: e => ltakeN 4096 e
    | _ => []
    end.

  Definition aef_bit (bits32 : Z) (ext : list byte) (i : Z) : bool :=
    if i <? 32 then Z.testbit bits32 i
    else let k := Z.to_N ((i - 32) / 8) in
         let j := (i - 32) mod 8 in
         if (k <? lengthN ext)%N then Z.testbit (nthN k ext 0) j else false.

  

  Definition aef_alloc_deny : M T H bool := fun v =>
    let i := v_alloc_n v in
    (aef_bit (v_sched32 v) (sched_ext (v_cfg v)) i, set_alloc_n v (m32 (i + 1))).

   
  Definition aef_alloc_count : M T H Z := fun v => (v_alloc_n v, v).

  

  Definition env_ask (c k : N) : M T H bool := fun v => (env_chan (v_env v) c k, v).

  

  Definition tget : M T H T := fun v => (v_t v, v).
  Definition tput (t : T) : M T H unit := fun v => (tt, set_t v t).
End Schedule.

 
 
 

Section Handles.
  Context {T H : Type}.
  Variable L : dsl_limits.
  

  Variable kill : Z -> option H -> Z -> M T H unit.

  Definition get_handles : M T H (list (handle H)) := fun v => (v_h v, v).
  Definition handle_at (slot : N) : M T H (handle H) := fun v => (nthN slot (v_h v) h_empty, v).

  

  Definition dsl_hclear (slot : N) : M T H unit := fun v =>
    let e := nthN slot (v_h v) h_empty in
    if h_kind e =? 0 then (tt, v)
    else kill (h_kind e) (h_p e) (h_n e) (set_h v (set_nthN slot (v_h v) h_empty)).

  

  Definition dsl_hput (kind : Z) (p : option H) (n : Z) : M T H N :=
    slot <- dsl_choice (DSL_HANDLES L) ;;
    dsl_hclear slot ;;;
    modify (fun v => set_h v (set_nthN slot (v_h v) {| h_kind := kind; h_p := p; h_n := n |})) ;;;
    ret slot.

  

  Fixpoint hscan (k : nat) (i : N) (start : N) (kind : Z) (hs : list (handle H)) : option N :=
    match k with
    | O => None
    | S k' => let slot := ((start + i) mod DSL_HANDLES L)%N in
              if h_kind (nthN slot hs h_empty) =? kind then Some slot
              else hscan k' (N.succ i) start kind hs
    end.

  

  Definition dsl_hget (kind : Z) : M T H (option (N * handle H)) :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    fun v => match hscan (N.to_nat (DSL_HANDLES L)) 0 start kind (v_h v) with
             | None => (None, v)
             | Some slot => (Some (slot, nthN slot (v_h v) h_empty), v)
             end.

  

  Definition dsl_hdrop (kind : Z) : M T H bool :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    fun v => match hscan (N.to_nat (DSL_HANDLES L)) 0 start kind (v_h v) with
             | None => (false, v)
             | Some slot => let '(_, v') := dsl_hclear slot v in (true, v')
             end.

  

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

 
 
 




Definition ser_u8  (v : Z) : list byte := [v mod 256].
Definition ser_u32 (v : Z) : list byte := le_bytes 4 v.
Definition ser_u64 (v : Z) : list byte := le_bytes 8 v.
 
Definition ser_i64 (v : Z) : list byte := le_bytes 8 (m64 v).


Definition ser_f64 (bits : Z) : list byte := le_bytes 8 bits.


Definition ser_str (sv : option (list byte)) : list byte :=
  match sv with
  | None => ser_u32 4294967295
  | Some bs => let n := Z.of_N (lengthN bs) in
               ser_u32 (if 4294967294 <? n then 4294967294 else n) ++ bs
  end.
Definition ser_tag (t : Z) : list byte := ser_u8 t.
Definition ser_bytes (bs : list byte) : list byte := bs.

Record ser_result := { sr_n : N; sr_h : Z; sr_trunc : bool }.



Definition ser_close (L : dsl_limits) (stream : list byte) : ser_result :=
  let '(acc, rest) := lsplitN (DSL_SER_MAX L) stream in
  let trunc := match rest with [] => false | _ => true end in
  {| sr_n := lengthN acc;
     sr_h := fnv_step (fnv64 acc) (if trunc then 1 else 0);
     sr_trunc := trunc |}.

 
 
 



Record death := { d_status : Z; d_flushed : bool; d_stderr : list byte }.



Inductive step_result :=
  | SR_rc (r : Z)
  | SR_bad_alloc
  | SR_die (d : death).

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record dstate (ptr T H : Type) : Type := mkD {
  d_prog : list Z;    
  d_pc : Z;    
  d_op_off : Z;    
  d_fe : Z;    
  d_cfg : list Z;    
  d_repeats : Z;    
  d_terse : bool;    
  d_step_max : Z;    
  d_budget : Z;    
  d_steps : Z;    
  d_n_ok : Z;    
  d_n_liberr : Z;    
  d_n_skip : Z;    
  d_saw_liberr : bool;    
  d_last_rc : Z;    
  d_n_chk : Z;    
  d_n_fail : Z;    
  d_failed : bool;    
  d_alloc_base : Z;    
  d_out_bytes : Z;    
  d_out_written : Z;    
  d_digest : Z;    
  d_out : list (list Z);    
  d_rng : Z;    
  d_arena : list (ptr * Z);    
  d_live : Z;    
  d_arena_calls : N;    
  d_h : list (handle H);    
  d_blocks : list (N * (ptr * Z));    
  d_bits : Z;    
  d_nbits : Z;    
  d_sched32 : Z;    
  d_alloc_n : Z;    
  d_t : T    
}.

Arguments d_prog {ptr T H} _.
Arguments d_pc {ptr T H} _.
Arguments d_op_off {ptr T H} _.
Arguments d_fe {ptr T H} _.
Arguments d_cfg {ptr T H} _.
Arguments d_repeats {ptr T H} _.
Arguments d_terse {ptr T H} _.
Arguments d_step_max {ptr T H} _.
Arguments d_budget {ptr T H} _.
Arguments d_steps {ptr T H} _.
Arguments d_n_ok {ptr T H} _.
Arguments d_n_liberr {ptr T H} _.
Arguments d_n_skip {ptr T H} _.
Arguments d_saw_liberr {ptr T H} _.
Arguments d_last_rc {ptr T H} _.
Arguments d_n_chk {ptr T H} _.
Arguments d_n_fail {ptr T H} _.
Arguments d_failed {ptr T H} _.
Arguments d_alloc_base {ptr T H} _.
Arguments d_out_bytes {ptr T H} _.
Arguments d_out_written {ptr T H} _.
Arguments d_digest {ptr T H} _.
Arguments d_out {ptr T H} _.
Arguments d_rng {ptr T H} _.
Arguments d_arena {ptr T H} _.
Arguments d_live {ptr T H} _.
Arguments d_arena_calls {ptr T H} _.
Arguments d_h {ptr T H} _.
Arguments d_blocks {ptr T H} _.
Arguments d_bits {ptr T H} _.
Arguments d_nbits {ptr T H} _.
Arguments d_sched32 {ptr T H} _.
Arguments d_alloc_n {ptr T H} _.
Arguments d_t {ptr T H} _.
Arguments mkD {ptr T H} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.

 
Section Setters.
  Context {ptr T H : Type}.
  Implicit Types (d : dstate ptr T H).
  Definition sd_prog d (x : list Z) : dstate ptr T H := mkD x (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_pc d (x : Z) : dstate ptr T H := mkD (d_prog d) x (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_op_off d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) x (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_fe d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) x (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_cfg d (x : list Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) x (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_repeats d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) x (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_terse d (x : bool) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) x (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_step_max d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) x (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_budget d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) x (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_steps d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) x (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_n_ok d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) x (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_n_liberr d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) x (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_n_skip d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) x (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_saw_liberr d (x : bool) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) x (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_last_rc d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) x (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_n_chk d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) x (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_n_fail d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) x (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_failed d (x : bool) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) x (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_alloc_base d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) x (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_out_bytes d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) x (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_out_written d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) x (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_digest d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) x (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_out d (x : list (list Z)) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) x (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_rng d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) x (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_arena d (x : list (ptr * Z)) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) x (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_live d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) x (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_arena_calls d (x : N) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) x (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_h d (x : list (handle H)) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) x (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_blocks d (x : list (N * (ptr * Z))) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) x (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_bits d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) x (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_nbits d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) x (d_sched32 d) (d_alloc_n d) (d_t d).
  Definition sd_sched32 d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) x (d_alloc_n d) (d_t d).
  Definition sd_alloc_n d (x : Z) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) x (d_t d).
  Definition sd_t d (x : T) : dstate ptr T H := mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (d_arena d) (d_live d) (d_arena_calls d) (d_h d) (d_blocks d) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) x.
End Setters.



Definition zslice (lo hi : Z) (l : list Z) : list Z := firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) l).

Definition abs {ptr T H : Type} (d : dstate ptr T H) : vm T H :=
  {| v_fr := zslice (d_pc d) (d_fe d) (d_prog d); v_cfg := d_cfg d;
     v_repeats := Z.to_N (d_repeats d); v_terse := d_terse d; v_step_max := Z.to_N (d_step_max d);
     v_budget := Z.to_N (d_budget d); v_steps := Z.to_N (d_steps d);
     v_n_ok := Z.to_N (d_n_ok d); v_n_liberr := Z.to_N (d_n_liberr d); v_n_skip := Z.to_N (d_n_skip d);
     v_saw_liberr := d_saw_liberr d; v_last_rc := d_last_rc d;
     v_n_chk := Z.to_N (d_n_chk d); v_n_fail := Z.to_N (d_n_fail d); v_failed := d_failed d;
     v_alloc_base := d_alloc_base d;
     v_out_bytes := Z.to_N (d_out_bytes d); v_out_written := Z.to_N (d_out_written d); v_digest := d_digest d;
     v_out := d_out d; v_rng := d_rng d; v_live := Z.to_N (d_live d); v_h := d_h d;
     v_bits := d_bits d; v_nbits := Z.to_N (d_nbits d);
     v_sched32 := d_sched32 d; v_alloc_n := d_alloc_n d; v_env := env_never; v_arena_calls := d_arena_calls d;
     v_t := d_t d |}.

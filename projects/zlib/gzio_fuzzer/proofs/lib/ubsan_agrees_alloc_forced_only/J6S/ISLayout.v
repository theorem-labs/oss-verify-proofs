(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/ISLayout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 454 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ISLayout () := KReplay.lz_vm "##?%I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI1!sKG3!t[@1!u=<3addC!sa+4Init9Datatypes?andb_true_intro!sO<3orb!t1=le!sC=6of_natK!t$<nat!vE/!sE71!tf<4andb!sc<4bool!v}/!sF$5Logic3and01I!sA72eq00I!s{A0C4!ug&4Bool!s'$>or!vk/!tE82or02I!t_<!zM=6leb_le!tE+9micromega;ZifyClasses;rew_iff_rev!sQB5mkrelC!tY78!sh%fl!siB6mkapp2K!vc;1!sfB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!yY@0!y;=list01I!t25:ZM!t=,!wT$Proof!y2?!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#3z<!ur%1!sF<6option02!t3E3!wF<8B!ul&C!z7@CZ!sT$Checker_sound!sXA=!sX0C!z'<4find!#4R;1!{&@3!sD@1C;9OSSVerify6!|B$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3J6S8ISLayout3FXG9WithImage:l!s;$_gapC:!t;y:isl_!t5%".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.FPState}.
Record is_ptrs : Type := ISP { q_strm : Z; q_window : Z }.

Definition isl_SIZE : Z := 7176.
Definition codeptr_addr (LF DF S : Z) (c : codeptr) : Z :=
  match c with CDyn ofs => S + 1384 + 4 * ofs | CLenfix => LF | CDistfix => DF end.

Definition isl_layout : list (Z * nat) := [
  (0, 8%nat) ;
  (8, 4%nat) ;
  (12, 4%nat) ;
  (16, 4%nat) ;
  (24, 4%nat) ;
  (28, 4%nat) ;
  (32, 4%nat) ;
  (40, 8%nat) ;
  (48, 8%nat) ;
  (56, 8%nat) ;
  (68, 4%nat) ;
  (72, 4%nat) ;
  (76, 4%nat) ;
  (80, 4%nat) ;
  (88, 8%nat) ;
  (96, 8%nat) ;
  (104, 4%nat) ;
  (108, 4%nat) ;
  (112, 4%nat) ;
  (116, 4%nat) ;
  (120, 8%nat) ;
  (128, 8%nat) ;
  (136, 4%nat) ;
  (140, 4%nat) ;
  (144, 4%nat) ;
  (148, 4%nat) ;
  (152, 4%nat) ;
  (156, 4%nat) ;
  (160, 8%nat) ;
  (7160, 4%nat) ;
  (7164, 4%nat) ;
  (7168, 4%nat) ;
  (20, 4%nat) (* zlib 1.4: reqwrap *);
  (64, 4%nat) (* zlib 1.4: reqbits *)].

Definition isl_vals (LF DF : Z) (s : inflate_state) (p : is_ptrs) (S : Z) : list Z := [
  q_strm p ;
  is_mode s ;
  is_last s ;
  is_wrap s ;
  is_havedict s ;
  is_flags s ;
  is_dmax s ;
  is_check s ;
  is_total s ;
  is_head s ;
  is_wbits s ;
  is_wsize s ;
  is_whave s ;
  is_wnext s ;
  q_window p ;
  is_hold s ;
  is_bits s ;
  is_length s ;
  is_offset s ;
  is_extra s ;
  codeptr_addr LF DF S (is_lencode s) ;
  codeptr_addr LF DF S (is_distcode s) ;
  is_lenbits s ;
  is_distbits s ;
  is_ncode s ;
  is_nlen s ;
  is_ndist s ;
  is_have s ;
  S + 1384 + 4 * is_next s ;
  is_sane s ;
  is_back s ;
  is_was s ;
  6 (* zlib 1.4, gzio: reqwrap = wrap of gz_look's inflateInit2(strm, 15 + 16), i.e. 1 + 5 (flush's is 5) *);
  15 (* zlib 1.4: reqbits = windowBits 15 *)].

Lemma isl_layout_within : layout_within isl_layout isl_SIZE = true.
Proof. vm_compute. reflexivity. Qed.

Section WithImage.
Variable segs : list Segment.
Variables LF DF : Z.

Definition isl_scalars (mem : word -> option byte) (S : Z) (p : is_ptrs) (s : inflate_state) : Prop :=
  fields segs mem S isl_layout (isl_vals LF DF s p S).


Lemma isl_strm : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 0) 8 (q_strm p).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 0 0 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_mode : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 8) 4 (is_mode s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 1 8 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_last : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 12) 4 (is_last s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 2 12 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_wrap : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 16) 4 (is_wrap s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 3 16 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_havedict : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 24) 4 (is_havedict s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 4 24 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_flags : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 28) 4 (is_flags s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 5 28 4%nat _ H eq_refl eq_refl). Qed.


Lemma isl_check : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 40) 8 (is_check s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 7 40 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_total : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 48) 8 (is_total s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 8 48 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_head : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 56) 8 (is_head s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 9 56 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_wbits : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 68) 4 (is_wbits s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 10 68 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_wsize : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 72) 4 (is_wsize s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 11 72 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_whave : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 76) 4 (is_whave s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 12 76 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_wnext : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 80) 4 (is_wnext s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 13 80 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_window : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 88) 8 (q_window p).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 14 88 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_hold : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 96) 8 (is_hold s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 15 96 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_bits : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 104) 4 (is_bits s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 16 104 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_length : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 108) 4 (is_length s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 17 108 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_offset : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 112) 4 (is_offset s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 18 112 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_extra : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 116) 4 (is_extra s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 19 116 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_lencode : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 120) 8 (codeptr_addr LF DF S (is_lencode s)).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 20 120 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_distcode : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 128) 8 (codeptr_addr LF DF S (is_distcode s)).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 21 128 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_lenbits : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 136) 4 (is_lenbits s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 22 136 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_distbits : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 140) 4 (is_distbits s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 23 140 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_ncode : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 144) 4 (is_ncode s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 24 144 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_nlen : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 148) 4 (is_nlen s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 25 148 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_ndist : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 152) 4 (is_ndist s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 26 152 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_have : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 156) 4 (is_have s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 27 156 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_next : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 160) 8 (S + 1384 + 4 * is_next s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 28 160 8%nat _ H eq_refl eq_refl). Qed.

Lemma isl_sane : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 7160) 4 (is_sane s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 29 7160 4%nat _ H eq_refl eq_refl). Qed.

Lemma isl_back : forall mem S p s, isl_scalars mem S p s -> cell segs mem (S + 7164) 4 (is_back s).
Proof. intros mem S p s H. exact (fields_nth segs mem S _ _ 30 7164 4%nat _ H eq_refl eq_refl). Qed.



Lemma isl_upd_mode : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 8)) (Z_to_le_bytes 4 v)) S p (iset_mode s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 1 8 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_last : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 12)) (Z_to_le_bytes 4 v)) S p (iset_last s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 2 12 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_wrap : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 16)) (Z_to_le_bytes 4 v)) S p (iset_wrap s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 3 16 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_havedict : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 24)) (Z_to_le_bytes 4 v)) S p (iset_havedict s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 4 24 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_flags : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 28)) (Z_to_le_bytes 4 v)) S p (iset_flags s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 5 28 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_dmax : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 32)) (Z_to_le_bytes 4 v)) S p (iset_dmax s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 6 32 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_check : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 40)) (Z_to_le_bytes 8 v)) S p (iset_check s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 7 40 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_total : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 48)) (Z_to_le_bytes 8 v)) S p (iset_total s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 8 48 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_head : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 56)) (Z_to_le_bytes 8 v)) S p (iset_head s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 9 56 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.


Lemma isl_upd_wsize : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 72)) (Z_to_le_bytes 4 v)) S p (iset_wsize s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 11 72 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_whave : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 76)) (Z_to_le_bytes 4 v)) S p (iset_whave s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 12 76 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_wnext : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 80)) (Z_to_le_bytes 4 v)) S p (iset_wnext s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 13 80 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_window : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 88)) (Z_to_le_bytes 8 v)) S (ISP (q_strm p) v) s.
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 14 88 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_hold : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 96)) (Z_to_le_bytes 8 v)) S p (iset_hold s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 15 96 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_bits : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 104)) (Z_to_le_bytes 4 v)) S p (iset_bits s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 16 104 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_length : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 108)) (Z_to_le_bytes 4 v)) S p (iset_length s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 17 108 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_offset : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 112)) (Z_to_le_bytes 4 v)) S p (iset_offset s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 18 112 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_extra : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 116)) (Z_to_le_bytes 4 v)) S p (iset_extra s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 19 116 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_lencode : forall mem S p s (c : codeptr),
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 120)) (Z_to_le_bytes 8 (codeptr_addr LF DF S c))) S p (iset_lencode s c).
Proof.
  intros mem S p s c H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 20 120 8%nat (codeptr_addr LF DF S c) H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_distcode : forall mem S p s (c : codeptr),
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 128)) (Z_to_le_bytes 8 (codeptr_addr LF DF S c))) S p (iset_distcode s c).
Proof.
  intros mem S p s c H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 21 128 8%nat (codeptr_addr LF DF S c) H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_lenbits : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 136)) (Z_to_le_bytes 4 v)) S p (iset_lenbits s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 22 136 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_distbits : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 140)) (Z_to_le_bytes 4 v)) S p (iset_distbits s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 23 140 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_ncode : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 144)) (Z_to_le_bytes 4 v)) S p (iset_ncode s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 24 144 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_nlen : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 148)) (Z_to_le_bytes 4 v)) S p (iset_nlen s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 25 148 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_ndist : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 152)) (Z_to_le_bytes 4 v)) S p (iset_ndist s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 26 152 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_have : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 156)) (Z_to_le_bytes 4 v)) S p (iset_have s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 27 156 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_next : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384 + 4 * v))) S p (iset_next s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 28 160 8%nat (S + 1384 + 4 * v) H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_sane : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 7160)) (Z_to_le_bytes 4 v)) S p (iset_sane s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 29 7160 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_back : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 7164)) (Z_to_le_bytes 4 v)) S p (iset_back s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 30 7164 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Lemma isl_upd_was : forall mem S p s v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars (wbytes mem (zw (S + 7168)) (Z_to_le_bytes 4 v)) S p (iset_was s v).
Proof.
  intros mem S p s v H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 31 7168 4%nat v H eq_refl
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Fixpoint layout_gap (L : list (Z * nat)) (o : Z) (n : Z) : bool :=
  match L with
  | [] => true
  | (o', w') :: L' => ((o + n <=? o') || (o' + Z.of_nat w' <=? o)) && layout_gap L' o n
  end.

Lemma fields_write_gap : forall L mem Sb vs (o : Z) bs,
  fields segs mem Sb L vs -> layout_gap L o (Z.of_nat (length bs)) = true ->
  layout_within L isl_SIZE = true ->
  0 <= Sb -> Sb + isl_SIZE <= 2 ^ 64 -> 0 <= o -> o + Z.of_nat (length bs) <= isl_SIZE ->
  fields segs (wbytes mem (zw (Sb + o)) bs) Sb L vs.
Proof.
  induction L as [|[o' w'] L' IH]; intros mem Sb vs o bs Hf HG HW HS0 HS1 Ho Hon.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [layout_gap] in HG. apply andb_prop in HG as [HG HG'].
    cbn [layout_within] in HW. apply andb_prop in HW as [HW HW']. apply andb_prop in HW as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH mem Sb vs' o bs Hf' HG' HW' HS0 HS1 Ho Hon)].
    apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
    apply orb_prop in HG as [HG|HG]; apply Z.leb_le in HG; [right | left]; lia.
Qed.

Lemma isl_layout_gap : forall o n, 168 <= o -> 0 <= n -> o + n <= 7160 -> layout_gap isl_layout o n = true.  (* 1.4: arrays at 168 .. 7160 *)
Proof.
  ltac2:(KReplay.run1z (kr_t_ISLayout ()) [] "#%Uap%1p%2p%3p%4p%5p'2g0000S10Q10g000NS11g000jS12g001HS13Q!s%$g001mS14!s4$4!s7%2RS15O1O1S16O1S17O1!s$'S18f1O2Q!su$37S19!s5-US1:f3f2O2Q12Q!t0'!s}$!s%5!s>%!t5&;O1S1<O1S1=!t:/>!s1,?O2g0042S1@g004[S1Ag0058S1BQ1:f4f3O2S1CQ19O2S1DQ!s=$Q19g005US1Eg0065S1FQ!s%7g006T!t:,G!s1,HO1S1IO2S1Jf4O2S1KO2S1Lg0073S1MQ1A!t8$C!ug1!uL&NO1S1OO1S1PO2S1Q!tc'PQ1EQ1GO1S1RO2S1S!t%%TO2S1UQ!s|6!v=$VO1S1WO2S1X!so'WQ!sg%Y!sg%ZO2S1[!sg7!tS$\O1S1]O2S1^!sg']!sg&_!sg%`O2S1a!sg7!tK$bO1S1cO2S1d!sg'c!sg&e!sg%fO2S1gQ!v794!x`/hO1S1iO1S1jO1S1kO2S1l!s|'k!s|&m!s|%nO2S1o!s|7!uI$pO1S1qO2S1r!sg'q!sg&s!sg%tO2S1u!te:7O1S1vO1S1wO1S1xO2S1y!so'xQ!xl%z!so%{O2S1|!so7!v:$}O1S1~O2S20!sg'~!sg%21!sg$22O2S23!sg7jO1S24O1S25O2S26!sg&25!sg&7!sg%8O2S29!w$=OO1S2:!w&$2;O1S2<O2S2=!st'<!v7%2>!st%?O2S2@Q!{/<4Q!{'$2AO1S2B!s|%CO1S2DO2S2E!s|'D!s|&F!s|%GO2S2H!tr<!st%I!st%JO1S2KO2S2L!st'K!st&M!st%NO2S2O!st7wO1S2PO1S2QO2S2R!sg'Q!sg&!|f%2TO2S2U!u[@6O!#3|+2VO2S2W!ss'V!wF&X!ss%YO2S2Z!ss7}!sd%[O2S2\!sd'[!sd&]!sd%^O2S2_!tY=<!tT,`O2S2a!sn'`!uI&b!sn%cO2S2d!sn:!#6A%S2eO2S2f!si'e!si&g!si%hO2S2i!si6!zC%!zM$kO2S2!}L'2!}L&2!}L%2nO2S2o!zH=i!uB,pO2S2q!sn'p!sn&r!sn%sO2S2t!we@h!we/uO2S2v!ss'u!w#&w!ss%xO2S2y!ss:pO1S2z!sl%{O2S2|!sl'{!sl&}!sl%~O2S30!v:7;!sd$31O2S32!sd&31!uG%33!sd$3!s'$5!{e=:!uB+36O2S37!sn'6!sn&8!sn%9O2S3:!tT7C!sd%;O2S3<!sd';!sd&=!sd%>O2S3?!tT=B!tT,@O2S3A!sn'@!sn&B!sn%CO2S3D!tT7J!sd%EO2S3F!sd'E!sd&G!sd%HO2S3I!tT=I!tT,JO2S3K!sn'J!sn&L!sn%MO2S3N!tT7P!sd%OO2S3P!sd'O!x>%3Q!sd%!sp$S!sd1?O2S3T!sW&1?!t=$!sT%UO2S3V!{?=!#?|+3WO2S3!#<}&3W!sk-YO2S3Z!{<=!s%'2j!st'!sz'[O2S3!#3G&3[!sz-]O2S3^!sz4vO1S3_O2S3`!s\'_!v\&a!s_%bO2S3c!s_32zO1S3dO2S3e!s_'d!s_&f!s_%gO2S3hg007QS3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;g0081S4<g008LS4=g008fS4>Q1LQ3iO3Q4=Q4>Q4;!s4$g009FS4?Q1DQ1Kg009hS4@!sJ&1D!sX/1K!s4%!#G{&:B!s?'Bf1f0O2!sE&1f2f!u-$ApB1000Q11!sF%S4!sX-!sJ$!sX$!sL%S4CQ4A!sF,!#Gm$!sF,g00:]!sn%f0n20010!s#$12!s-%0i201mpB0120i211n!s1$1S4D!u#%Q4CpB1120!s+$1S4Ef0Q1Jf5g00;=S4FQ11!s6$O2!s0$:Q19Q1PO2S4Gf5O2g00;hS4H!st&11Q10f0i221x!t8$!s\%!v9&<MQ4BO1i231y!sD$3!sJ%S4IQ1JQ4Gg00<kS4J!st'!s%/:!t$$!s{'!s19:!t9+=QS4K!s1&k!s<+>NQ1:!vL%O4O2!v5%!v0'L!uQ$9Q!s^$Q19O2Q1IQ1Pg00?2S4Mg00?WS4N!tb-E!s%$!tZ84N!so'Ef0O1!t;&2S4OQ1HQ1P!sD'!vi$PO<S4QOBf5f5!s?%f!{5$RO<!u/%@6S4Sg00@VS4TO1g00ABS4UQ!s3'bS4VQ10!yw%Wg00B@S4XQ10!sE$B^S4Yg00CBS4Z!s;'CmS4[g00DLS4\Q4\g00DlS4]g00ELS4^Q!sQ&Q4[Q!sG$Q!sB$F0S4_!tc%F[S4`!u;$8!xw$G>S4ag00GeS4b!s>$!u;$cO4g00HHS4dO7S4eg00HhS4fQ4\O1Q!t79Q!t2'IJS4gQ10Q!t8&9O2!s1'!vX$hO3Q4aQ4cO4Q4dO7O8g00Im!sz,]O2S4ig00JOf0f2Q4KQ4>Q3iO2S4j!|f%g00KAf0!|h+dg00Km!t=%f1O3O4S4ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xd$7!sr$1Q18!~N%lQ11Q4Gf!y+$100!}3%7f0f6f4O2S4mi287__arith!sv$8O4O3i291H!s5$9O3O3Q1@Q1UQ4:Q4<!#3#&U!#4z/:!s4&?Q1QQ1TQ!#4p+Q!#4p/T!s4&DQ!~]%Sf5Q!~X&S!~X/PQ12!#Ip$4nO2S4o!sC$!~[3!~V,4IQ1SQ4oQ!~0_4L!tG$PQ4PQ1RQ4nQ4MQ!}<LOQ1G!sZ$!||$4nO2O<S4p!|y'!|o%Q4S!|X$Q!|`&Q4WQ!|L&Q4Y!z^9eQ!{$GQ!z{&h!zs&!vV%q!zs4Q4iQ4k!yr%!yf%!y]%!yU,!yK&o!yK3Q4m!y8,!y32[Q49!y3-[!y309!y3,XQ1Z!y3-X!y30Z!y32Y!y3,Y!y3/W!uS&r!y'FYQ4r!y'dW!tB$!#6D$WO2!y3'!xJ~!xJ9`!tP+!xG_r!xGOaQ48!xG-a!xG08!xG,^Q1`!xG-^!xG0`!xG2_!xG,_!xG/]!xG&s!xGF_Q4s!xGd]!tB$!xG%]!xG~!xGI]!xGbs!xGOgQ47!xG-g!xG07!xG,dQ1f!xG-d!xG0f!xG2e!xG,e!xG/c!xG&t!xGFeQ4t!xGdc!tB$!xG%c!xG~!xGIc!xGbt!xGOoQ46!xG-o!xG06!xG,lQ1n!xG-l!xG0n!xG2m!xG,m!xG/k!xG&u!xGFmQ4u!xGdk!tB$!xG%k!xG~!xGIk!xGbu!xGOuQ45!xG-u!xG05!xG,rQ1t!xG-r!xG0t!xG2s!xG,s!xG/q!xG&v!xGFsQ4v!xGdq!tB$!xG%q!xG~!xGIq!xGbv!xGO|Q44!xG-|!xG04!xG,yQ1{!xG-y!xG0{!xG2z!xG,z!xG/x!#L=%w!xGFzQ4w!xGdxQ1x!xG'x!#RH&Q!#Q:+!xG~!xG6xO2Q!#O15!xGLw!xGN23Q43!xG,23!xG0!s4'?Q20Q22!xG,20!sN/22!xG121!xG+21!xG/~!xG&x!xGE21Q4x!xGd~Q1~!xG'~!xG~!xGI~!xGbx!xGO9Q42!xG-9!xG02!xG,6Q28!xG-6!xG08!xG27!xG,7!xG-25!xG&y!xGF7Q4y!xGc25Q2!#[b%Q25!xG~!xGH!tP$!xG_y!xGO@Q41!xG-@!xG01!xG,=Q2?!xG-=!xG0?!xG2>!xG,>!xG/<!#<R%z!xGF>Q4z!xGd<!tB$!xG%<!#<R~!#<RF!tP$!#<R^z!xGOHQ40!xG-H!xG00!xG,EQ2G!xG-E!xG0G!xG2F!xG,F!xG/D!xG&{!xGFFQ4{!xGdD!tB$!xG%D!xG~!xGID!xGb{!xGOOQ3~!xG-O!ww/3~!xG,LQ2N!xG-!#qA/2N!xG2M!xG,M!xG/K!xG&|!xGFMQ4|!xGdK!tB$!xG%K!xG~!xGIK!xGb|!xGOUQ3}!xG-!#h>/3}!xG,RQ2!#h>,2R!xG0!#h>12!#h>+2!#h>-2Q!xG&}!xGFSQ4}!xGdQ!tB$!xG%Q!xG~!xGIQ!xGb}!xGOZQ3|!xG-Z!xG0|!xG,WQ2Y!xG-W!xG0Y!xG2X!xG,X!xG/V!#As%~!xGFXQ4~!xGdVQ2V!xG'V!#As~!#AsGV!#Asa~!xGO_Q3{!xG-_!xG0{!xG,\Q2^!xG-\!xG0^!xG2]!xG,]!xG/[!xG%50!xGF]Q50!xGd[Q2[!xG'[!xG~!xGI[!xGa50!xGOdQ3z!xG-!#g&/3z!xG,aQ2c!xG-!#mC/2c!xG2b!xG,b!xG/`!#71$51!xGFbQ51!xGd`!tB$!xG%`!#71~!#71G`!#71`51!xGOiQ3y!xG-i!xG0y!xG,fQ2h!xG-f!xG0h!xG2g!xG,g!xG/e!xG&2!xGFgQ52!xGde!tB$!xG%e!xG~!xGIe!xGb2!xGOoQ3x!xG-!#ls/3x!xG,lQ2!#ls,2!#ls/2!#ls12!#ls+2!#ls-2!#ls%53!xGFmQ53!xGdk!tB$!xG%!#ls~!#lsG2!#lsa53!xGOtQ3w!xG-t!xG0w!xG,qQ2s!xG-q!xG0s!xG2r!xG,r!xG/p!xG&4!xGFrQ54!xGdp!tB$!xG%p!xG~!xGIp!xGb4!xGOyQ3v!xG-!#lK/3v!xG,vQ2x!xG-v!xG0x!xG2w!xG,w!xG/u!#As%5!xGFwQ55!xGduQ2u!xG'u!#As~!#AsGu!#Asa5!xGN30Q3u!xG,3!#lK/3u!xG,|Q2~!xG-!#rd/2~!xG2}!xG,}!xG/{!xG&6!xGF}Q56!xGd{Q2{!xG'{!xG~!xGI{!xGb6!xGO5Q3t!xG-5!xG0!#7?&?Q32Q34!xG,32!sN04!xG133!xG+33!xG-31!#71%7!xGE33Q57!xGc31!tB$!xG$31!#71~!#71F!tP$!#71^7!xGO:Q3s!xG-:!ww0s!xG,7Q39!xG-7!sN09!xG28!xG,8!xG/6!xG&8!xGF8Q58!xGd6!tB$!xG%6!xG~!xGI6!xGb8!xGO?Q3r!xG-?!ww0r!xG,<Q3>!xG-<!sN0>!xG2=!xG,=!xG/;!xG&9!xGF=Q59!xGd;!tB$!xG%;!xG~!xGI;!xGb9!xGODQ3q!xG-!$^4/3q!xG,AQ3C!xG-A!sN0C!xG2B!xG,B!xG/@!xG&:!xGFBQ5:!xGd@!tB$!xG%@!xG~!xGI@!xGb:!xGOIQ3p!xG-I!ww0p!xG,FQ3H!xG-F!sN0H!xG2G!xG,G!xG/E!xG&;!xGFGQ5;!xGdE!tB$!xG%E!xG~!xGIE!xGb;!xGONQ3o!xG-N!ww0o!xG,KQ3M!xG-K!sN0M!xG2L!xG,L!xG/J!xG&<!xGFLQ5<!xGdJ!tB$!xG%J!xG~!xGIJ!xGb<!xGOSQ3n!xG-S!ww0n!xG,PQ3R!xG-P!sN0R!xG2Q!xG,Q!xG/O!#L]%=!xGFQQ5=!xGdOQ3O!xG'O!#L]~!#L]F!tP$!#L]^=!xGOVQ3m!xG-V!ww0m!xG,TQ3Ug00LLS5>!sE'T!sS0U!xL11:f5f4O2S5?Q1?!wZ&!v`2g00Lf!s>$VQ10f2O2f1g00MD!vF$O4S5@!w$D!vuFcQ!$l}%!%:a%2O3S5A!v}$!w8$1?O2!w,&S5B!wx+5B!w;Ci2:4__x!$pi$:Q!ze,:f0f1O2!$}d$5C!s:&1f2O2S5D!s=$!wg/!s+$:f0f5f6f!tl$E!ww&!wu3ZQ3l!wu-!#|T0l!wu,XQ3YQ!wp,!$e$/3!#|T15?Q3W!wg9Q!wGE!vO-!wR@!w7/3W!w7+!w%C!vy0!vh%5D!sg$!v_5Q!vU<^Q3k!vU-!$bf/3k!vU,\Q3]!vU-!#zb/3]!vU5[!vU~!vU6[!vUc[!vUQcQ3j!vU-c!v,0j!vU,`Q3b!#8D,`!sN0b!#8D1a!#8D+a!#8D-_!#=e%F!#8DEaQ5F!#8Dc_!tB$!#8D$_!#=e~!#=eG_!#=eaF!#8DNhQ3i!xG-h!ww0i!xG,eQ3g!xG-e!sN0g!xG2f!xG,f!xG/d!xG&G!xGFfQ5G!xGdd!tB$!xG%d!xG~!xGId!xGbG!xGK4jO4O3!s&~!s&L!y8%g00Mbg00OOf4f3O!$X$$ei2;2H!#;x$;i2<2H!%$1$<i2=2H!x7%=!s+$1i2>1o!s1$>o").
Qed.

Lemma isl_scalars_write_arrays : forall mem S p s (o : Z) bs,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  168 <= o -> o + Z.of_nat (length bs) <= 7160 ->
  isl_scalars (wbytes mem (zw (S + o)) bs) S p s.
Proof.
  intros mem S p s o bs H HS0 HS1 Ho Hon. unfold isl_scalars in *.
  apply fields_write_gap; try (unfold isl_SIZE in *; lia); [exact H | | exact isl_layout_within].
  apply isl_layout_gap; lia.
Qed.

Lemma isl_scalars_lens_cell : forall mem S p s i v,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 -> 0 <= i < 320 ->
  isl_scalars (wbytes mem (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 v)) S p s.
Proof.
  intros mem S p s i v H HS0 HS1 Hi. rewrite <- Z.add_assoc.
  apply isl_scalars_write_arrays; rewrite ?length_Z_to_le_bytes; try assumption; cbn; lia.
Qed.



Lemma isl_scalars_frame : forall mem S p s (b : Z) bs,
  isl_scalars mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (S + isl_SIZE <= b \/ b + Z.of_nat (length bs) <= S) ->
  isl_scalars (wbytes mem (zw b) bs) S p s.
Proof.
  intros mem S p s b bs H HS0 HS1 Hb0 Hb1 Hd.
  exact (fields_write_other segs mem S _ _ isl_SIZE b bs H isl_layout_within HS0 HS1 Hb0 Hb1 Hd).
Qed.

Lemma isl_scalars_agree : forall F mem mem' S p s,
  isl_scalars mem S p s -> agree_out F mem mem' -> disj_franges F S isl_SIZE ->
  0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars mem' S p s.
Proof.
  intros F mem mem' S p s H Hag Hd HS0 HS1.
  exact (fields_agree_out segs F mem mem' S _ _ isl_SIZE H isl_layout_within Hag Hd HS0 HS1).
Qed.

End WithImage.
End FXG.

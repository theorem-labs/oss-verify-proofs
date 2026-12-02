(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_infl_a_codelens.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 60 of its 82 lines of code are new or changed and 3621 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Section A_DIST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition DECJk (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (wr : iregs -> iregs) (r : iregs) (p : codeptr) (index need : Z -> Z) (pcj : Z)
    (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31))
                  /\ ILOOPh RT X (mkW s c (wr r1)) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31)) /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition PC_DIST_L1 : Z := 0xa1ce0.
Definition PC_DIST_P1 : Z := 0xa1d5c.
Definition PC_DIST_J1 : Z := 0xa1dcc.

Definition dist_Q1 (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)) in
  h12 q = wz (code_w e) /\ h28 q = wz (code_w e ≫ 8) /\ h29 q = wz (code_bits e)
  /\ h14 q = wz (ir_bits r1) /\ h17 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1)
  /\ h30 q = wz (ir_have r1) /\ h5 q = wz (ir_have r1) /\ h6 q = wz (8 * ir_have r1)
  /\ h7 q = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h15 q = wz (cp_addr haII (ix_L X) (is_distcode s)) /\ h16 q = wz 1 /\ h1 q = wz (ix_Fr X).

Definition PC_DIST_T : Z := 0xa1fc0.
Definition PC_DIST_J2 : Z := 0xa1f70.
Definition PC_DIST_P2 : Z := 0xa1ed4.

Definition dist_QT (X : ictx) (here : Z) (rt : iregs) (q : iscrh) : Prop :=
  h12 q = wz (code_w here) /\ h13 q = wz (code_op here) /\ h25 q = wz (code_bits here) /\ h26 q = wz (code_w here ≫ 8)
  /\ h14 q = wz (ir_bits rt) /\ h23 q = wz (ir_hold rt) /\ h19 q = wz (ir_have rt) /\ h1 q = wz (ix_Fr X).

Lemma rw_cells_c8_cb8 : forall (m : mem) A pre w post,
  rw_cells bsegs m A (pre ++ C8 w :: post) -> rw_cells bsegs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recast m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [apply length_le8| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.

(* the pinned slot is 320 at 1.4 B, the frame's cell 40 (1.3.1: 328, cell 41) *)
Ltac frame_recast328 FRM :=
  lazymatch type of FRM with rw_cells bsegs ?m ?A ?CS =>
    lazymatch eval cbn [nth_error] in (nth_error CS 40) with Some (C8 ?w) =>
      let H := fresh "FRM'" in
      assert (H : rw_cells bsegs m A (firstn 40 CS ++ CB 8 (le8 w) :: skipn 41 CS)) by (apply rw_cells_c8_cb8; exact FRM);
      cbn [firstn skipn app] in H; clear FRM; rename H into FRM
    end end.

Definition dist_Q2 (X : ictx) (s : inflate_state) (last : Z) (r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2)) in
  h12 q = wz (code_w e) /\ h26 q = wz (code_w e ≫ 8) /\ h25 q = wz (code_bits e)
  /\ h22 q = wz (ir_bits r2) /\ h23 q = wz (ir_hold r2) /\ h19 q = wz (ir_have r2)
  /\ h14 q = wz (ir_bits r1) /\ h31 q = wz (code_bits last + ir_bits r1 - ir_bits r2)
  /\ h29 q = wz (code_bits last) /\ h28 q = wz (code_w last ≫ 8) /\ h1 q = wz (ix_Fr X).

Local Ltac gc_at Gc MU :=
  lazymatch type of MU with munch ?W ?ma ?mb =>
    let H := fresh "Gc1" in
    pose proof Gc as H; apply (icodes_munch bsegs ma mb _ _ W) in H; [| exact MU| cbn [disjoint_from]; slia] end.

End A_DIST.

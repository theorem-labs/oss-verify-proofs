(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtFsTblA — g-residue            (asan r6's lock receipt,           /       ): the image's three tables
      stay addressable across segment 1f's writes, from r6's handed-out post alone.

    Segment 1f (UA_rt_arm_s1f's [lfa_arm_s1f_b]) writes the fake frame's header [FF, FF + 24), its 196 shadow bytes
    [shad FF, shad FF + 196) and the locals [S1 + 56, S1 + 88).  The tail then checks the tables' shadow (sha_tables).
    The shadow byte of every image address misses all three writes when FF lies outside the image (r6's (b)) and
    outside the shadow of user space (r6's (c)), and the image's shadow lies below lo <= S1.  r5's post said neither,
    so a fake frame placed over the tables' shadow bytes was allowed. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2KitA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** the shadow byte of an image address misses segment 1f's three writes *)
Lemma img_sh_1f : forall FF S1 lo x,
  (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF) ->
  (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF) ->
  rta_img_lo <= x < rta_img_hi -> shad x < lo -> lo <= S1 ->
  disjoint_from [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)] (shad x) 1.
Proof.
  intros FF S1 lo x HB HC HX HS HL.
  unfold rta_ff_size, rta_img_lo, rta_img_hi in *.
  assert (A0 : shad 0 + 0x2000 <= shad x) by (clear - HX; unfold shad; Z.div_mod_to_equations; lia).
  assert (A1 : shad x + 1 <= shad 0 + (symaddr (Symbols.Asan.Sec.s_relro_padding + 0x4d0)%Z)) by (clear - HX; unfold shad; Z.div_mod_to_equations; lia).
  assert (A2 : shad 0 + (symaddr (Symbols.Asan.Sec.s_relro_padding + 0x4d0)%Z) <= shad UTOP) by (unfold shad, UTOP; Z.div_mod_to_equations; lia).
  assert (A3 : FF + 1568 <= 0x10000 -> shad FF + 196 <= shad 0 + 0x2000)
    by (clear; intros H; unfold shad; Z.div_mod_to_equations; lia).
  assert (A4 : 0x5fc000 <= FF -> shad 0 + (symaddr (Symbols.Asan.Sec.s_relro_padding + 0x4d0)%Z) <= shad FF)
    by (clear; intros H; unfold shad; Z.div_mod_to_equations; lia).
  cbn [disjoint_from].
  split; [| split; [| split; [| exact I]]].
  - destruct HC as [H|H]; lia.
  - destruct HB as [H|H]; [specialize (A3 H)| specialize (A4 H)]; lia.
  - lia.
Qed.

(** sha_tables survives segment 1f *)
Theorem sha_tables_1f : forall (m m' : mem) FF S1 lo,
  sha_tables m -> munch [(FF, FF + 24); (shad FF, shad FF + 196); (S1 + 56, S1 + 88)] m m' ->
  (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF) -> (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF) ->
  shad (rta_strategy_tbl + 19) < lo -> lo <= S1 -> sha_tables m'.
Proof.
  intros m m' FF S1 lo (T1 & T2 & T3) MU HB HC HS HL.
  assert (K : forall T, rta_dflush_tbl <= T -> T + 20 <= rta_strategy_tbl + 20 -> acc psegs m T 20 ->
                        acc psegs m' T 20).
  { intros T H1 H2 HA. eapply acc_munch; [exact MU| | exact HA]. intros i Hi.
    assert (M : shad (T + i) <= shad (rta_strategy_tbl + 19))
      by (unfold shad; apply Z.add_le_mono_r; apply Z.div_le_mono; lia).
    apply (img_sh_1f FF S1 lo (T + i) HB HC); [| lia| exact HL].
    unfold rta_img_lo, rta_img_hi, rta_strategy_tbl, rta_dflush_tbl in *. lia. }
  split; [| split].
  - apply K; [unfold rta_strategy_tbl, rta_dflush_tbl; lia| lia| exact T1].
  - apply K; [lia| unfold rta_strategy_tbl, rta_dflush_tbl; lia| exact T2].
  - apply K; [unfold rta_iflush_tbl, rta_dflush_tbl; lia| unfold rta_iflush_tbl, rta_strategy_tbl; lia| exact T3].
Qed.

(* SPDX-License-Identifier: MIT *)
(** * GzR.GlkAny14 — any handle's head as [RLook.glk_hd]

    [RLook.glk_hd_of] recasts a read handle's model head (junk and again as words).  1.4's reading API entries
    (gzread, gzfread, gzgetc, gzungetc) test the mode word first and refuse a handle that is not reading, whose
    junk bytes are no model word.  [glk_hd_any] recasts any handle's head: again is [g_again g] in every mode
    ([GzRel.pad0_14]), junk is the word its four bytes hold. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit GiCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import RLook.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma glk_hd_any : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells psegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  exists jk, rw_cells psegs m A (glk_hd have nxt pos mode fd path size want inp outp direct jk how (g_again g) start eof
                                  past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (glk_pad0_split g p L) in H, W.
  destruct (glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4 in H, W.
  set (B := if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) in H, W.
  assert (LB : length B = 4%nat) by (unfold B; destruct (g_mode g =? GZ_READ); [apply le4_length14| exact L2]).
  exists (bv_unsigned (le_bytes_to_word B)).
  eapply gi_cells_recast; [exact H| |].
  - unfold glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd. cbn [cells_bytes cbytes]. rewrite Z_to_bv_bv_unsigned, (gi_le4_bytes B LB). reflexivity.
Qed.

Arguments glk_hd_any {ptr DS IS} g {m A have nxt pos mode fd path size want inp outp direct how start eof past level
                      strategy reset skip seek err msg p pad1} _.

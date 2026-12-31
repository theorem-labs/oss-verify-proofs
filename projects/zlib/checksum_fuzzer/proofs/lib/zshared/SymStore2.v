(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the cell matches of StoreFast.transport_chunks_with and Tac.transport_chunks used by a rule that moves cells at section-variable addresses past every store by their range facts, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StoreFast.v (lines 253-258, 286-288: transport_chunks_with_sc, transport_chunks_with); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines 638-642, 714: transport_chunks_orig, transport_chunks), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: transport_chunks_with_sym2 calls transport_chunks_with_body of Lib/StoreFast.v in
   place of a copy of its text; comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* SymStore2.v (shared walk): a rule for the cells at section-variable addresses, for every store, on both of the
   library's store paths.
   In a walk of one build a store moves each cell fact at a literal address past it by computation (tr_lit). In a shared
   walk such a cell is at [Y + k], Y a section variable with a range fact ZRG [65536 <= Y /\ Y + margin <= hi].  The
   kept facts of Lib/Tac.v (chunk_apart) move it too, with lia once for each pair of chunks, on hypotheses chosen from
   the whole context.  The rules below come first: after one tlia for each X, their lia sees only the few facts named
   here.
   - A store of n bytes at [a = X + d] with X not a ZRG variable: the fact [hi + 64 KiB <= X] (the stack) or
     [X + 4 KiB <= 64 KiB \/ hi <= X] (a mapping, a thread) by tlia once per X and kept; if tlia fails, a marker
     [zno X] so that it is not tried again.
     Then [a + n <= 64 KiB \/ hi <= a], and each ZRG cell by lia on its range fact and that alone.
   - A store at [X + d] with X a ZRG variable (a runtime cell in the image): each cell at another ZRG variable by
     lia on the two range facts and the order facts ([P + c <= Q]); a cell at X itself is left to the library's
     same-base rule (tr_sb).
   Cells this does not move go on to the library's rules.  [transport_chunks_with_sym2]: StoreFast's path
   (zsfast stores); [transport_chunks_sym2]: Tac.transport_chunks's (store_done, mem_after_store). *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymStore.
Open Scope Z_scope.

Definition zno (x : Z) : Prop := True.

Ltac is_zrg Y := is_var Y; lazymatch goal with _ : (65536 <= Y /\ Y + _ <= _)%Z |- _ => idtac end.

(* the kept fact, by tlia once, or the marker zno X; never fails.  At the stack (X = bv_unsigned r, stores below
   the base) hi + 64 KiB <= X; elsewhere X + 4 KiB <= 65536 \/ hi <= X (a thread: iclr, below or above the
   image; a mapping: its ablk fact gives AIMG_HI <= X and no more) *)
Ltac zrg_ims X hi :=
  lazymatch goal with
  | _ : (hi + 65536 <= X)%Z |- _ => idtac
  | _ : (X + 4096 <= 65536 \/ hi <= X)%Z |- _ => idtac
  | _ : zno X |- _ => idtac
  | _ => first [ lazymatch X with bv_unsigned _ =>
                   let IMS := fresh "dIMS" in assert (IMS : (hi + 65536 <= X)%Z) by tlia end
               | lazymatch X with bv_unsigned _ => fail | _ =>
                   let IMS := fresh "dIMS" in assert (IMS : (X + 4096 <= 65536 \/ hi <= X)%Z) by tlia end
               | let N := fresh "dZNO" in assert (N : zno X) by exact I ]
  end.

(* lia on the range facts ZR, ZRX and the order facts: these into the goal, the rest cleared *)
Ltac zord_lia ZR ZRX :=
  repeat (once (match goal with H : (?P + _ <= ?Q)%Z |- _ => is_var P; is_var Q; revert H end));
  clear - ZR ZRX; intros; Stdlib.micromega.Lia.lia.

(* each cell fact at a ZRG variable Y: [frw H A2 cs2] / [fro H A2 cs2] move it, with the disjointness as the second
   goal, proved by [side Y ZR] *)
Ltac zrg_cells segs m frw fro side :=
  repeat match goal with
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      let Y := leftmost A2 in is_var Y;
      lazymatch goal with ZR : (65536 <= Y /\ Y + _ <= _)%Z |- _ =>
        frw H A2 cs2; [ | simpl_sizes_goal; side Y ZR ]
      end
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      let Y := leftmost A2 in is_var Y;
      lazymatch goal with ZR : (65536 <= Y /\ Y + _ <= _)%Z |- _ =>
        fro H A2 cs2; [ | simpl_sizes_goal; side Y ZR ]
      end
  end.

(* n: the store's size, a literal *)
Ltac zrg_move segs m a n frw fro :=
  let X := leftmost a in
  tryif is_zrg X then
    lazymatch goal with ZRX : (65536 <= X /\ X + _ <= _)%Z |- _ =>
      zrg_cells segs m frw fro ltac:(fun Y ZR => tryif constr_eq Y X then fail else zord_lia ZR ZRX)
    end
  else
    let hi := zrg_cell_hi m in
    zrg_ims X hi;
    let go IMS :=
      let IM := fresh "dIM" in
      assert (IM : (a + n <= 65536 \/ hi <= a)%Z) by (clear - IMS; Stdlib.micromega.Lia.lia);
      zrg_cells segs m frw fro ltac:(fun Y ZR => clear - ZR IM; Stdlib.micromega.Lia.lia);
      clear IM in
    try lazymatch goal with
    | IMS : (hi + 65536 <= X)%Z |- _ => go IMS
    | IMS : (X + 4096 <= 65536 \/ hi <= X)%Z |- _ => go IMS
    end.

(** StoreFast's path: its transport_chunks_with after zrg_move. *)
Ltac transport_chunks_with_sym2 segs m a bs n Hn Ha Hl :=
  try zrg_move segs m a n
        ltac:(fun H A2 cs2 => apply (rw_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H)
        ltac:(fun H A2 cs2 => apply (ro_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H);
  transport_chunks_with_body segs m a bs n Hn Ha Hl.

(** Tac's path: Tac.transport_chunks word for word, zrg_move before transport_chunks_sc. *)
Ltac zrg_sc segs m a bs SC X b :=
  try (let n := len_term bs in
       zrg_move segs m a n
        ltac:(fun H A2 cs2 => apply (rw_cells_frame_h segs m a bs X b A2 cs2 SC) in H)
        ltac:(fun H A2 cs2 => apply (ro_cells_frame_h segs m a bs X b A2 cs2 SC) in H)).

Ltac transport_chunks_sym2 segs m a bs :=
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => zrg_sc segs m a bs SC X b; transport_chunks_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => zrg_sc segs m a bs SC X b; transport_chunks_sc segs m a bs SC X b)
                                ltac:(transport_chunks_orig segs m a bs)
  end.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzUW.UW_DA_Stmt — the U twins of GzDA.DA_Stmt's arm statements (U-B2 row 14, learnings-courier,           )
(* reloc_lits: moved to the unpatched link (f8-gzio-ubsan) *)

    [tr_align_stmt], [deflate_huff_stmtg] and [deflate_rle_stmtg] are the plain lineage's statements (GzDA.DA_Stmt)
    on gzio's patched UBSan link: [usegs] for [psegs], U's kit modules, the UBSan link's addresses.  As in the plain
    statements, the huff and rle arms carry no [ds_wrap] premise: gzsetparams reaches them on gzip streams, so their
    walks call fill_window at wrap 2 ([GzUW.UW_defl_iface.fill_window_stmtgW]).  The bounds are the plain ones (frame
    at most 128, then _tr_flush_block's 512).  The widened path and [deflate_in_stmtg4] follow when row 13's
    DeflTop3 twin is stated. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit
  ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.GzUW.UW_Hf_fe Ubsan.GzUW.UW_Rl_fe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** ** _tr_align (trees.c), a leaf *)

Definition Z_TR_ALIGN : Z := 0x1ee84.



(** ** deflate_huff and deflate_rle, in the shape of U's [deflate_fast_stmtg] (no wrap premise) *)

Definition Z_DEFLATE_HUFF : Z := 0x1bab0.
Definition Z_DEFLATE_RLE : Z := 0x1be28.

Definition Z_HUFF_STACK : Z := 128 + 512.
Definition Z_RLE_STACK : Z := 128 + 512.

(** block_start in range at each trip's start and after its fill (                     ), as U's deflate_slow has
    [Z_defl_iface.sbs_ok]: fill_window's statement asks it at the call, and UBSan's FLUSH_BLOCK guards
    [(long)strstart - block_start] and [window + (unsigned)block_start] (deflate_rle         ..        , the tail's
    flushes at         /        ; deflate_huff's flush sites alike).  The plain code has neither guard, so the plain
    statements have no such premise. *)
Definition bs_rng (s : deflate_state) : Prop := - 2 ^ 62 <= ds_block_start s < 2 ^ 62.

Fixpoint hbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => bs_rng s /\ bs_rng (fst (hu_fill s flush))
           /\ match snd (deflate_huff_body s flush) with
              | LCont => hbs_ok f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

Fixpoint rbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => bs_rng s /\ bs_rng (fst (rl_fill s flush))
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rbs_ok f (fst (deflate_rle_body s flush)) flush
              | _ => True
              end
  end.

(** [huff_fe] / [rle_fe] (port-design-2's GzUW.UW_Hf_fe,                 's GzUW.UW_Rl_fe; team            ): the
    [fb_entry] facts of each flush site, the twins of deflate_fast_stmtg's [fast_fe], since the U lineage closes
    _tr_flush_block only as [tr_flush_block_stmtE] (UBSan's checks on the tree frequencies need them). *)





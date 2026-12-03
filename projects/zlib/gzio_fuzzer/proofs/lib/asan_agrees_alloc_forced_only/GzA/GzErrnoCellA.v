(* SPDX-License-Identifier: MIT *)
(** * GzA.GzErrnoCellA — musl's errno cell is a 4-byte cell in every memory

    [GzLibContractsA.errno_cellA m] (4 bytes at TP_A - 164) holds for EVERY memory [m]: the cell lies in the image's
    writable static TLS block ([HandoffImage.seg_rw_errno]), so each of its bytes reads (the image's byte, or the
    memory's) and is writable ([HandoffImage.seg_rw_ok_sound]).  A caller that must hand errno's cell to a 1.4 read
    contract (gz_load stores 0 into errno) takes it from here. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require D_defs HandoffImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA GzLibContractsA.
Local Open Scope Z_scope.

Lemma errno_cellA_any : forall m : word -> option byte, errno_cellA m.
Proof.
  intros m. destruct (HandoffImage.seg_rw_ok_sound asegs D_defs.ERRNO_A 4 HandoffImage.seg_rw_errno m) as [Wr St].
  destruct (HandoffImage.stk_bytes asegs m D_defs.ERRNO_A 4 St) as (bs & Hl & Hb).
  destruct (HandoffImage.cells_c4_of asegs m D_defs.ERRNO_A bs Hl Hb) as (v & Hc).
  exists v. assert (E : TP_A - 164 = D_defs.ERRNO_A) by reflexivity. rewrite E. split; [exact Hc| exact Wr].
Qed.

(** The same at D_defs' name for the cell (the harness's hcells form). *)
Lemma errno_cell_any : forall m : word -> option byte, exists v, rw_cells asegs m D_defs.ERRNO_A [Cells.C4 v].
Proof.
  intros m. destruct (errno_cellA_any m) as [v Hv]. exists v.
  assert (E : TP_A - 164 = D_defs.ERRNO_A) by reflexivity. rewrite <- E. exact Hv.
Qed.

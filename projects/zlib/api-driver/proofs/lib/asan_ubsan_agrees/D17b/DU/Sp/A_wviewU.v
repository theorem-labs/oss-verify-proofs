(*                    (         's placement of       , offer (a); a DRAFT in        's trial tree th4, UNREAD by a
   reviewer): a home that builds for the memory-cell lemmas of Orig/DU/Sp/A_keepC.v that the U library cites, so that the
   library stops Requiring A_keepC (which Requires the arm texts A10_push and U_infpush for two statements of its own).
   The UBSan twin of           's                        (                      ). Moved byte for byte from A_keepC
   (db56557a l.52-82), under the same names: le8_of_bytesK, rw_cb_of_wview, rw_C8_of_wview. Its users re-point
   `A_keepC.` -> `A_wviewU.` (ZdCopySrcU, ZdCopyU, IbPost6); A_keepC Requires this text and drops its copies (one home). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.   (* bytes_le_to_Z_range *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).   (* as A_keepC *)

Lemma le8_of_bytesK : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.

Lemma rw_cb_of_wview : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrU.img_lo \/ AddrU.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

Lemma rw_C8_of_wview : forall (m : mem) A, 0 <= A -> A + 8 <= 2^64 -> (A + 8 <= AddrU.img_lo \/ AddrU.img_hi <= A) ->
  (forall a, A <= a < A + 8 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C8 w].
Proof.
  intros m A H0 H1 HR W. destruct (rw_cb_of_wview m A 8 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite le8_of_bytesK by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

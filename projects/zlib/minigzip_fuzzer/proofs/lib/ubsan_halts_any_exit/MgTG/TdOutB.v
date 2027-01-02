(** * MgTG.TdOutB —         (minigzip (b), 2026-11-03): S3's [OUTB] (Mg3.MgS3J), closed

    [outb_ok : OUTB]: an S5 session from deflateInit2's state (level 0-9, strategy 0-Z_FIXED), its calls Z_NO_FLUSH
    or Z_FINISH with room, fed at most MG_MAXSIZE bytes, writes at most 23 + 12 * MG_MAXSIZE (= 12,582,935 <=
    4,294,967,290) bytes, every one a byte.  From MgTG.TdS5Bud ([s5_run_bud]: piece E's budget [GzDA.E_Inst.gd_E1];
    [s5_run_outb]: [GzDA.DA_PathBr.deflate_core_dinv]).  OUTB's [fin_tail] and [last codes Z_OK = Z_STREAM_END]
    premises are not used. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5Top.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdS5Bud.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem outb_ok : OUTB.
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hops _ E _ Hf.
  assert (Hq : dinvq (dinitG2_of Gj cs0 lv st)) by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
  assert (Hops' : Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops).
  { eapply Forall_impl; [| exact Hops]. intros o Ho. unfold S5Top.s5_op_ok in Ho. destruct Ho as (_ & H1 & H2).
    split; [lia| exact H2]. }
  assert (Hl : zlen (@nil Z) + zlen (s5_fed ops) < 2 ^ 31)
    by (change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE in Hf; lia).
  destruct (s5_run_bud ops (dinitG2_of Gj cs0 lv st) [] xe u codes outs Hq ltac:(rewrite s5_dinit_bud; lia) Hops' Hl E)
    as [H1 H2].
  rewrite s5_dinit_bud in H1. change (zlen (@nil Z)) with 0 in H1. pose proof (zlen_nn_b3 u).
  split.
  - unfold MG_MAXSIZE in Hf. lia.
  - exact (s5_run_outb ops (dinitG2_of Gj cs0 lv st) [] xe u codes outs Hq Hops' Hl E).
Qed.

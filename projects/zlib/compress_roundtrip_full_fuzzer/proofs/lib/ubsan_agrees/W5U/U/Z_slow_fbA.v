(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Z_slow_fbA.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe DeflateOverlay
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import FlushBlockModel RefDeflFast6.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
(* kr_t_Z_slow_fbA: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma fbo1_lit : forall X last, ds_lit_bufsize (fbo1 X last) = ds_lit_bufsize X.
Proof.
  intros X last. unfold fbo1. rewrite (k_tr_flush_block ds_lit_bufsize keeps_lit_bufsize).
  unfold tfb_X0. destruct (_ && _); [destruct X|]; reflexivity.
Qed.

Lemma fbo2_lit : forall X last, ds_lit_bufsize (fbo2 X last) = ds_lit_bufsize X.
Proof. intros X last. transitivity (ds_lit_bufsize (fbo1 X last)); [reflexivity | apply fbo1_lit]. Qed.

Lemma fbo_fp : forall X last, flush_block_only X last = flush_pending (fbo2 X last).
Proof. intros X last. unfold flush_block_only, fbo2, fbo1, fb_buf, fb_len. cbv zeta. reflexivity. Qed.

Lemma fbo2_facts : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (fbo2 X last) /\ ds_lit_bufsize (fbo2 X last) * 4 = 65536 /\ 0 <= cs_avail_out (ds_strm (fbo2 X last)) < 2^31
  /\ ds_strm (fbo2 X last) = ds_strm (fbo1 X last) /\ ds_strstart (fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros X last FOK LB RA.
  destruct (flush_ok_fbo X last FOK LB) as (_ & _ & _ & _ & _ & _ & _ & BI2 & PB & P31 & PO & POL & TO).
  destruct (tfb_keep X last) as (SS & _ & EO & EAO).
  assert (E4 : ds_lit_bufsize (fbo2 X last) * 4 = 65536) by (rewrite fbo2_lit, LB; reflexivity).
  assert (SA : ds_strm (fbo2 X last) = ds_strm (fbo1 X last)) by reflexivity.
  assert (SAV : cs_avail_out (ds_strm (fbo2 X last)) = cs_avail_out (ds_strm X)) by (rewrite SA; exact EAO).
  split.
  - unfold fp_ok. cbv zeta. rewrite E4. split; [exact BI2|].
    exact (conj P31 (conj PB (conj PO (conj POL TO)))).
  - split; [exact E4|].
    split; [rewrite SAV; exact RA|].
    split; [exact SA|].
    split; [exact SS | exact EO].
Qed.

Section SITE.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH.


End SITE.

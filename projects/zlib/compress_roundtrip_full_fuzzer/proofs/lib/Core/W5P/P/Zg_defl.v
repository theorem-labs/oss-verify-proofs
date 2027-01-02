(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5-carry r2 (unit-d): P/Zg_defl.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt bc295d14f0f61249379289c3cf516302 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_entry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_pend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_entry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ASMG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

Lemma defl_dispg : forall (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKH L flush rest0 lo r F fc me Q X) ->
  (ds_status X = 113 -> DK L flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xcc4)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DK L flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xccc)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKE L rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKB L flush rest0 lo r F fc me Q X.
Proof using L flush inp rest0 lo r F fc me CTX.
  intros Q X HST RAI KH K90 K98 KERR. unfold DKB. intros until m'. intros DI.
  unfold deflR.
  destruct HST as [E|[E|E]].
  - specialize (KH E). clear K90 K98 KERR. rewrite E. zs. zstep. closed_br.
    unfold DKH, deflR in KH. eapply KH. exact DI.
  - specialize (K90 E). clear KH K98 KERR. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs.
    unfold DK, deflR in K90. eapply K90. exact DI.
  - specialize (K98 E). specialize (KERR E). clear KH K90. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br.
    pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
    zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
    + unfold DK, deflR in K98. eapply (K98 ltac:(lia)). exact DI0.
    + eapply (defl_buferr L inp rest0 lo r F fc me CTX Q X (symaddr (Symbols.Plain.s_deflate + 0x1b8)%Z)); [right; right; reflexivity| exact DI0| apply KERR; lia].
Qed.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis EXIT : forall X rc, R = (X, rc) -> DKE L rest0 lo r F fc me Q (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.

End DEFLG.

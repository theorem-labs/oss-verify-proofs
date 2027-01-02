(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (unit-d,           ;           s2(c)):                             (a copy of        's                 ) over                 , md5                                  *)
(* [B14]                         DEV d1 (b9 red l.59): the walk over B 1.4's compressBound (       , 11 steps: the saturating sltu / neg / or after the sum, the same 11 instructions as the ASan 1.4 image), the proof body of           's        ASan text (a23 RtCBoundW         ); statement unchanged. *)
(** * ZL2W.RtCBoundWB — compressBound (       ) at the round-trip ASan image, WIDE (            ,           ;          
      FUZZJ (A1), the bound wrapper's source).  NEW.
    W5A/A/Z_cboundA.compressBound_proofA gives the result only for 1 <= n <= ZH_MAX (2^20); the K spec
    (RtM2DefsJKB.rta_bound_specJK) asks 0 <= n <= 2^28.  The code is the same 8 instructions: this is that walk with the
    result stated as the formula, for 0 <= n <= 2^28, and the memory unchanged.  (ZRepro.zr_compress_bound_agrees then
    equates the formula with the model's bound.) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.Deflate ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

(** zlib's compressBound formula *)
Definition cbound_f (n : Z) : Z := n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13.

Definition compressBound_stmtW : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (n : Z),
  0 <= n <= 2 ^ 28 -> a0 = wz n -> mem_inv RtImageB.rtb_psegs m ->
  evt RtImageB.rtb_psegs
    (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m (seg_rom RtImageB.rtb_psegs)
       /\ a0' = wz (cbound_f n))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_compressBound) fc None m (seg_rom RtImageB.rtb_psegs)).

Theorem compressBound_proofW : compressBound_stmtW.
Proof.
  unfold compressBound_stmtW. intros until n. intros Hn -> MI. unfold e_compressBound.
  do 11 zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  (* zlib 1.4: sltu / neg / or answer -1 on a wrapped sum; for n <= 2^28 the sum does not wrap *)
  unfold cbound_f.
  assert (S12 : 0 <= n ≫ 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= n ≫ 14) by (apply Z.shiftr_nonneg; lia).
  assert (S25 : 0 <= n ≫ 25) by (apply Z.shiftr_nonneg; lia).
  assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
  { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  rewrite (Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by lia.
  replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  change (0 + - Z.b2z false) with 0. rewrite Z.mod_0_l by lia. rewrite Z.lor_0_l.
  f_equal. ring.
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.Z_cboundR - the U twin (UBSan round-trip image RtImageU) of plain live                   (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(* unit-d            W5 M2-callees (d): compressBound's value for every 0 <= n < 2^30. W5P/P/Z_cbound's post
   (Zlib_iface.compressBound_post) gives it only for 1 <= n <= ZH_MAX = 2^20; the round-trip harness passes
   0 <= n <= 2^28 (RtM2Defs r1 rt_bound_spec). The walk is Z_cbound's 8 steps; only the post's range moves. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.Deflate ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Transparent the_zapi.

(*                     the entry of compressBound in the v6 UBSan image (Tgt_compress_roundtrip_full_fuzzer_ubsan)
   is compressBound+0, the callee pc of ZL2W/RtM2UDefs (RCBound). W5U/U/Zlib_iface.Z_COMPRESSBOUND is stale (in the
   v6 UBSan image it names inflate_fast+1088, not an entry); its cone is 291 files, so the walk names the entry here. *)
Definition Z_COMPRESSBOUND_U : Z := (symaddr Symbols.Ubsan.s_compressBound).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition compressBound_postR (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs)
    /\ a0 = MallocRep.wz (z_bound the_zapi n).

Definition compressBound_stmtR : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (n : Z),
  0 <= n < 2^30 -> a0 = MallocRep.wz n -> mem_inv usegs m ->
  evt usegs (compressBound_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (MallocRep.wz Z_COMPRESSBOUND_U) fc None m (seg_rom usegs)).

Theorem compressBound_proofR : compressBound_stmtR.
Proof.
  unfold compressBound_stmtR. intros until n. intros Hn -> MI. unfold Z_COMPRESSBOUND_U, MallocRep.wz.
  do 11 zstep.
  apply evt_done. unfold compressBound_postR. do 15 eexists. split; [reflexivity|].
  cbn [z_bound the_zapi zinst]. unfold compressBound_m, sat_bound64, MallocRep.wz.
  (* 1.4: sltu / neg / or answer -1 on a wrapped sum; under n < 2^30 the sum does not wrap (rt14's Z_cbound) *)
  assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
  { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
  replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  change (0 + - Z.b2z false) with 0. rewrite Z.mod_0_l by (cbn; lia). rewrite Z.lor_0_l.
  rewrite wrap64_id.
  2:{ rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  assert (S12 : 0 <= n ≫ 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= n ≫ 14) by (apply Z.shiftr_nonneg; lia).
  assert (S25 : 0 <= n ≫ 25) by (apply Z.shiftr_nonneg; lia).
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [exfalso; lia | f_equal; lia].
Qed.
End WithCeiling0.

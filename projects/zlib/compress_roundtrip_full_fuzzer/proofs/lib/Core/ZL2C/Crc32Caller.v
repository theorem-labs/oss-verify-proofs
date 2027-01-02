(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2C.Crc32Caller: crc32(crc, buf, len) on rt292 with the buffer either below the stack's low bound (as
    [Crc32Iface.crc32_call]) or at or above sp (in the caller's frame)

                            (              , row N6): inflate's gzip header checks (CRC2 / CRC4) pass a 2- or 4-byte
    buffer in inflate's own frame, at sp + 116 of the caller.  [crc32_stmt2] is [Crc32Iface.crc32_stmt] with the
    premise [B + len <= lo] widened to [B + len <= lo \/ sp <= B]; [crc32_call2] proves it as [crc32_call] does,
    from [S1.S0Fuzz_crc2.s0_crc32_2] (the walk with the buffer on either side of crc32's 80-byte frame).  The post is
    [crc32_call]'s: only [lo, sp) is written, so a buffer at or above sp is unchanged.  NEW file; nothing frozen
    changes. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2C.RtROSegs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.RegsFull.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Null
  ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.GzW.S1.PropExec
  ubsan_halts.GzW.S1.CatSim ubsan_halts.GzW.S1.Hoare ubsan_halts.GzW.S1.SeqExec ubsan_halts.GzW.S1.RefMemcpyLib
  ubsan_halts.GzW.S1.Frame ubsan_halts.GzW.S1.StoreOk ubsan_halts.GzW.S1.FuzzMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2C.S1.S0FuzzBase
  ubsan_halts.ZL2C.S1.S0FuzzIface ubsan_halts.ZL2C.S1.S0Fuzz_crc Core.ZL2C.S1.S0Fuzz_crc2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.GzW.S1.cks.CkXt
  ubsan_halts.GzW.S1.cks.CkModel ubsan_halts.GzW.S1.cks.CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Local Notation wz := (Z_to_bv 64).

(** [Crc32Iface.crc32_stmt] with the buffer below lo OR at or above sp *)
Definition crc32_stmt2 : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B lo : Z) (d : list byte),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at psegs m B d -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) -> bv_unsigned ra mod 2 = 0 ->
    evt psegs (crc32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom psegs)).

(** [Crc32Iface.crc32_call], text for text, over [S0Fuzz_crc2.s0_crc32_2] *)
Theorem crc32_call2 : crc32_stmt2.
Proof.
  intros until d. intros HC HB HBL HL BY MI STK LOSP SP63 BLO RAE.
  pose proof STK as (Hlo0 & Hhi & _).
  remember (bv_unsigned sp) as usp eqn:Eusp.
  remember (Z.of_nat (length d)) as len eqn:Elen.
  assert (Esp : sp = wz usp) by (subst usp; symmetry; apply Z_to_bv_bv_unsigned).
  set (R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6).
  assert (P1 : ubsan_halts.GzW.S1.PropExec.getr R0 1 = ra) by reflexivity.
  assert (P2 : ubsan_halts.GzW.S1.Hoare.ret_ok ra).
  { unfold ubsan_halts.GzW.S1.Hoare.ret_ok, ubsan_halts.GzW.S1.SeqExec.v_jalr, ubsan_halts.GzW.S1.PropExec.jalr_tgtZ.
    rewrite Z.add_0_r, (ubsan_halts.GzW.S1.Hoare.land_m2_even _ RAE).
    apply Z_to_bv_bv_unsigned. }
  assert (P3 : ubsan_halts.GzW.S1.PropExec.getr R0 2 = wz usp) by exact Esp.
  assert (P4 : ubsan_halts.GzW.S1.PropExec.getr R0 10 = wz crc) by reflexivity.
  assert (P5 : ubsan_halts.GzW.S1.PropExec.getr R0 11 = wz B) by reflexivity.
  assert (P6 : ubsan_halts.GzW.S1.PropExec.getr R0 12 = wz len) by reflexivity.
  assert (P7 : len mod 2 ^ 32 = len) by (apply Z.mod_small; lia).
  assert (P8 : ubsan_halts.ZL2C.S1.S0FuzzBase.img_ok m) by (apply img_ok_of_inv; exact MI).
  assert (P9 : forall i, 0 <= i < len -> exists b : byte, ubsan_halts.GzW.S1.PropExec.rdn psegs m (wz (B + i)) 1 = Some
    [b]).
  { intros i Hi. destruct BY as (_ & _ & BYi). specialize (BYi (Z.to_nat i) ltac:(lia)).
    destruct (nth_error d (Z.to_nat i)) as [b|] eqn:Eb; [| apply nth_error_None in Eb; lia].
    exists b. apply rdn1_mrd. rewrite <- BYi. unfold wa. f_equal. f_equal. lia. }
  destruct (@S0Fuzz_crc2.s0_crc32_2 (ubsan_halts.GzW.S1.PropExec.mkFP F fc) R0 m (seg_rom psegs) ra usp crc B len len P1
    P2 P3 P4 P5 P6
              ltac:(lia) P7 HC ltac:(lia) ltac:(lia) ltac:(lia) (store_ok_of_stk m lo usp STK LOSP)
              ltac:(lia) P8 P9)
    as (r & m' & RUN & R10 & KCS & FM).
  assert (RUN' : msteps psegs (MS R0 F (wz Z_CRC32) fc None m (seg_rom psegs)) (MS r F ra fc None m' (seg_rom psegs))).
  { assert (EPC : wz Z_CRC32 = ((symaddr Symbols.Plain.s_crc32)%bv : word)) by (apply bv_eq; reflexivity).
    rewrite EPC. exact (msteps_s1 _ _ RUN). }
  assert (FULL : rfull r) by (apply (msteps_rfull psegs _ _ RUN'); apply rfull_mkR).
  destruct (frame_post m m' lo usp FM STK LOSP MI) as (MU & WM & MI' & STK').
  exists (MS r F ra fc None m' (seg_rom psegs)). split; [exact RUN'|].
  unfold crc32_postS. rewrite <- Eusp.
  exists (reg_get r 5), (reg_get r 6), (reg_get r 7), (reg_get r 11), (reg_get r 12), (reg_get r 13), (reg_get r 14),
    (reg_get r 15), (reg_get r 16), (reg_get r 17), (reg_get r 28), (reg_get r 29), (reg_get r 30), (reg_get r 31), m'.
  split; [| split; [exact MU| split; [exact WM| split; [exact MI'| exact STK']]]].
  assert (K1 : reg_get r 1 = ra) by exact (KCS 1%bv ltac:(cbn; tauto)).
  assert (K2 : reg_get r 2 = sp) by exact (KCS 2%bv ltac:(cbn; tauto)).
  assert (K3 : reg_get r 3 = gp) by exact (KCS 3%bv ltac:(cbn; tauto)).
  assert (K4 : reg_get r 4 = tp) by exact (KCS 4%bv ltac:(cbn; tauto)).
  assert (K8 : reg_get r 8 = s0) by exact (KCS 8%bv ltac:(cbn; tauto)).
  assert (K9 : reg_get r 9 = s1) by exact (KCS 9%bv ltac:(cbn; tauto)).
  assert (K18 : reg_get r 18 = s2) by exact (KCS 18%bv ltac:(cbn; tauto)).
  assert (K19 : reg_get r 19 = s3) by exact (KCS 19%bv ltac:(cbn; tauto)).
  assert (K20 : reg_get r 20 = s4) by exact (KCS 20%bv ltac:(cbn; tauto)).
  assert (K21 : reg_get r 21 = s5) by exact (KCS 21%bv ltac:(cbn; tauto)).
  assert (K22 : reg_get r 22 = s6) by exact (KCS 22%bv ltac:(cbn; tauto)).
  assert (K23 : reg_get r 23 = s7) by exact (KCS 23%bv ltac:(cbn; tauto)).
  assert (K24 : reg_get r 24 = s8) by exact (KCS 24%bv ltac:(cbn; tauto)).
  assert (K25 : reg_get r 25 = s9) by exact (KCS 25%bv ltac:(cbn; tauto)).
  assert (K26 : reg_get r 26 = s10) by exact (KCS 26%bv ltac:(cbn; tauto)).
  assert (K27 : reg_get r 27 = s11) by exact (KCS 27%bv ltac:(cbn; tauto)).
  assert (K10 : reg_get r 10 = wz (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))).
  { change (reg_get r 10) with (ubsan_halts.GzW.S1.PropExec.getr r 10). rewrite R10. f_equal.
    change SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments with psegs.
    rewrite Elen, Nat2Z.id, (bytes_at_s1 d m B BY), ubsan_halts.GzW.S1.cks.CkMathCrc.crc32_z_model_spec by apply
      bytes_map.
    apply crc32_spec_upd. }
  rewrite (rfull_eta r FULL) at 1.
  rewrite K1, K2, K3, K4, K8, K9, K10, K18, K19, K20, K21, K22, K23, K24, K25, K26, K27.
  assert (RP : ret_pc ra = ra).
  { rewrite <- (Z_to_bv_bv_unsigned ra). apply ret_pc_even; [| exact RAE].
    pose proof (bv_unsigned_in_range 64 ra) as Hr. unfold bv_modulus in Hr. cbn in Hr. lia. }
  rewrite RP. reflexivity.
Qed.

(** [crc32_call2] with the model arguments first ([Crc32Iface.crc32_callZ]'s order) *)
Lemma crc32_callZ2 : forall (crc B lo : Z) (d : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at psegs m B d -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) -> bv_unsigned ra mod 2 = 0 ->
    evt psegs (crc32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom psegs)).
Proof. intros. eapply crc32_call2; eassumption. Qed.

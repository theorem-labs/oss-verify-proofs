(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA A_dnoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Segments.
  Variables (RNG : footprint) (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32).

  Variables (f q rsp v r off flag cx S QS : Z).
  Variables (old4 old6 old8 old10 old12 old14 old18 old20 : byte) (oldoff oldfl oldcx oldp oldq oldr : word).
  Lemma eof :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9bc))) sp gp tp t0 t1 t2 s0 s1 s4 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_gzeof)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9b4))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 2 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma eof_low :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9cc))) sp gp tp t0 t1 t2 s0 s1 s3 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9bc))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma eof_high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9d8))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9cc))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma tell :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9e0))) sp gp tp t0 t1 t2 s0 s1 s4 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_gztell)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9d8))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 2 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma tell_low :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9f0))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (bv_swrap 32 (bv_unsigned a0+0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9e0))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma tell_high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x9fc))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9f0))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma error :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa08))) sp gp tp t0 t1 t2 s0 s1 s4 s6 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_gzerror)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x9fc))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma error_low :
    0<=f ->
    f+192<2^64 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (f+96) [C4 (wz (v))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa1c))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (bv_swrap 32 (bv_unsigned (wz v)))) a2 a3 a4 a5 a6 a7 s2 s3 (wz (bv_swrap 32 (bv_unsigned (wz v)))) a0 (wz (f+96)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (f+96)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa08))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64);rewrite ?Z.land_ones by lia).
    apply evtF_done. reflexivity.
  Qed.

  Lemma error_high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa28))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s4) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa1c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma message :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa34))) sp gp tp t0 t1 t2 s0 s1 s3 s5 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_str)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa28))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma release :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    rng RNG (q) 24 ->
    rw_cells psegsAS m (q+12) [C1 old12] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb30))) fc None mn (seg_rom psegsAS)) /\
      munch [(q+12,q+13)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+12) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa34))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+12,q+13)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.

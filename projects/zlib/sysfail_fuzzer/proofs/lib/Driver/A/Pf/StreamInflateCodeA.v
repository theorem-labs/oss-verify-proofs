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
  Lemma mark :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x534))) sp gp tp t0 t1 t2 s0 s1 s4 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_inflateMark)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x52c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 2 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma low_word :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x544))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (bv_swrap 32 (bv_unsigned a0 + 0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x534))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma high_word :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x550))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x544))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma dictionary :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x568))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (AddrAS.d_ser_win)) s8 a3 a4 a5 a6 a7 s2 s3 s4 (wz (AddrAS.d_ser_win)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_inflateGetDictionary)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x550))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 6 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma release :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    rng RNG (q) 24 ->
    rw_cells psegsAS m (q+10) [C1 old10] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb30))) fc None mn (seg_rom psegsAS)) /\
      munch [(q+10,q+11)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+10) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x638))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+10,q+11)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.

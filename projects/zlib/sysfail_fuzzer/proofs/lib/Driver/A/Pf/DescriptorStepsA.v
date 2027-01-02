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
  Lemma entry :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    0<=f ->
    f+192<2^64 ->
    0<=rsp ->
    rsp+160<2^64 ->
    q+24<=f \/ f+192<=q ->
    q+24<=rsp \/ rsp+160<=q ->
    f+192<=rsp \/ rsp+160<=f ->
    rng RNG (q) 24 ->
    rng RNG (f) 192 ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (q+14) [C1 old14] ->
    rw_cells psegsAS m (f+112) [C8 oldoff] ->
    rw_cells psegsAS m (q+18) [C1 old18] ->
    rw_cells psegsAS m (f+144) [C4 oldfl] ->
    rw_cells psegsAS m (q+20) [C1 old20] ->
    rw_cells psegsAS m (f+160) [C4 oldcx] ->
    rw_cells psegsAS m (rsp+16) [C8 oldp] ->
    rw_cells psegsAS m (rsp+8) [C8 oldq] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x334))) sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (bv_swrap 32 (v mod 2^64 + 0))) (wz (f+112)) (wz (f+144)) (wz (f+160)) a4 a5 a6 a7 s2 s3 s4 (wz (v)) s6 s7 (wz (f+112)) (wz (bv_swrap 32 (v mod 2^64 + 0))) (wz (q)) (wz (f)) t3 t4 t5 t6) FR (wz (AddrAS.f_tramp_sysm_fd_info)) fc None mn (seg_rom psegsAS)) /\
      munch [(rsp+8,rsp+16);(rsp+16,rsp+24);(f+160,f+164);(q+20,q+21);(f+144,f+148);(q+18,q+19);(f+112,f+120);(q+14,q+15)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+14) [C1 (Z_to_bv 8 (0))] /\
      rw_cells psegsAS mn (f+112) [C8 (wz (0))] /\
      rw_cells psegsAS mn (q+18) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAS mn (f+144) [C4 (wz (0))] /\
      rw_cells psegsAS mn (q+20) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAS mn (f+160) [C4 (wz (0))] /\
      rw_cells psegsAS mn (rsp+16) [C8 (wz (f+144))] /\
      rw_cells psegsAS mn (rsp+8) [C8 (wz (f+160))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (v)) s6 s7 s8 s9 (wz (q)) (wz (f)) t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x2f4))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(rsp+8,rsp+16);(rsp+16,rsp+24);(f+160,f+164);(q+20,q+21);(f+144,f+148);(q+18,q+19);(f+112,f+120);(q+14,q+15)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 16 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma low :
    0<=f ->
    f+192<2^64 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (f+112) [C8 (wz (off))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa90))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (bv_swrap 32 (off mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (off)) s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (f+112)) s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa80))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia).
    apply evtF_done. reflexivity.
  Qed.

  Lemma high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xa9c))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed (wz off)) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (off)) s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (off)) s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa90))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia).
    apply evtF_done. reflexivity.
  Qed.

  Lemma flags :
    0<=rsp ->
    rsp+32<2^64 ->
    0<=f ->
    f+192<2^64 ->
    rng RNG (rsp) 32 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (rsp+16) [C8 (wz (f+144))] ->
    rw_cells psegsAS m (f+144) [C4 (wz (flag))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0xaac))) sp gp tp t0 t1 t2 s0 (wz (rsp)) s3 (wz (bv_swrap 32 (bv_unsigned (wz flag)))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xa9c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia).
    apply evtF_done. reflexivity.
  Qed.

  Lemma release :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    rng RNG (q) 24 ->
    rw_cells psegsAS m (q+14) [C1 old14] ->
    rw_cells psegsAS m (q+18) [C1 old18] ->
    rw_cells psegsAS m (q+20) [C1 old20] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb30))) fc None mn (seg_rom psegsAS)) /\
      munch [(q+20,q+21);(q+18,q+19);(q+14,q+15)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+14) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAS mn (q+18) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAS mn (q+20) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb1c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+20,q+21);(q+18,q+19);(q+14,q+15)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    try (change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.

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
  Lemma query :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x780))) sp gp tp t0 t1 t2 s0 s1 s4 s9 s8 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_deflatePending)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x770))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma pending_status :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x790))) sp gp tp t0 t1 t2 s0 s1 s3 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x780))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma pending_high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x79c))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x790))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma pending_value :
    0<=f ->
    f+192<2^64 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (f+32) [C4 (wz (v))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7a8))) sp gp tp t0 t1 t2 s0 s1 s3 (sx32 (wz v)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz (f+32)) s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz (f+32)) s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x79c))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma bits_value :
    0<=f ->
    f+192<2^64 ->
    rng RNG (f) 192 ->
    rw_cells psegsAS m (f+48) [C4 (wz (v))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7b8))) sp gp tp t0 t1 t2 s0 s1 s3 (sx32 (wz v)) a2 a3 a4 a5 a6 a7 s2 s3 s4 (sx32 (wz v)) s6 s7 (wz (f+48)) s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz (f+48)) s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7a8))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma bits_high :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7c4))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7b8))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma bound :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7d0))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (0)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_deflateBound)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7c4))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma low_word :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7e0))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (bv_swrap 32 (bv_unsigned a0 + 0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7d0))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma high_word :
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x7ec))) sp gp tp t0 t1 t2 s0 s1 s3 (wz (Z.shiftr (bv_signed s5) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_dsl_ser_u32)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7e0))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma dictionary :
    0<=rsp ->
    rsp+160<2^64 ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAS m (rsp+24) [C8 (wz (f+64))] ->
    evtF psegsAS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAS.f_dsl_serialize + 0x808))) sp gp tp t0 t1 t2 s0 (wz (rsp)) s4 (wz (AddrAS.d_ser_win)) (wz (f+64)) a3 a4 a5 a6 a7 s2 s3 (wz (f+64)) (wz (AddrAS.d_ser_win)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAS.f_deflateGetDictionary)) fc None m (seg_rom psegsAS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x7ec))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    do 7 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma release :
    mem_inv psegsAS m ->
    0<=q ->
    q+24<2^64 ->
    rng RNG (q) 24 ->
    rw_cells psegsAS m (q+4) [C1 old4] ->
    rw_cells psegsAS m (q+6) [C1 old6] ->
    rw_cells psegsAS m (q+8) [C1 old8] ->
    evtF psegsAS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) (wz (-8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0xb30))) fc None mn (seg_rom psegsAS)) /\
      munch [(q+8,q+9);(q+6,q+7);(q+4,q+5)] m mn /\
      wmono psegsAS m mn /\
      mem_inv psegsAS mn /\
      rw_cells psegsAS mn (q+4) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAS mn (q+6) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAS mn (q+8) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (q)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAS.f_dsl_serialize + 0x8dc))) fc None m (seg_rom psegsAS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+8,q+9);(q+6,q+7);(q+4,q+5)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 6 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.

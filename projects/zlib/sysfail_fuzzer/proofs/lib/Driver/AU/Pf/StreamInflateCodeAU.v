(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Segments.
  Variables (RNG : footprint) (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32).

  Variables (f q rsp v r off flag cx : Z).
  Lemma query :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x2f4))) sp gp tp t0 t1 t2 s0 s1 s5 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_inflateMark)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x2ec))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 2 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma low_word :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x304))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (v mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (v)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x2f4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma high_word :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x310))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (Z.shiftr (bv_signed s6) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x304))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma dictionary :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x324))) sp gp tp t0 t1 t2 s0 s1 s5 (wz (AddrAUS.d_ser_win)) s7 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_inflateGetDictionary)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x310))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma dictionary_error :
    v mod 2^64 <> 0 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (v)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x748))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (v)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x324))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    zstep. rewrite bv_eqb_Z. change (bv_unsigned (wz v)) with (v mod 2^64). change (bv_unsigned (wz 0)) with 0. rewrite (proj2 (Z.eqb_neq _ _) H).
    apply evtF_done. reflexivity.
  Qed.

  Lemma error_word :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x754))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x748))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma length_word :
    0<=f ->
    f+512<2^64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (f+176) [C4 (wz (v))] ->
    0<=v<=32768 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x33c))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (v)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (f+176)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (f+176)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x324))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    assert (WV:bv_swrap 32 (bv_unsigned (wz v)) = v) by (rewrite unsigned_lit by lia;apply bv_swrap_small;change (-2^31<=v<2^31);lia).
    zstep. change (negb (bv_eqb (wz 0) (wz 0))) with false;cbn iota. zstep. zstep. zstep.
    replace (sx32 (wz v)) with (wz v) by (change (wz v=wz(bv_swrap 32 (bv_unsigned(wz v))));rewrite WV;reflexivity).
    rewrite bv_ltu_Z,!unsigned_lit by lia. change ((32768 <? v)%Z) with (Z.ltb 32768 v). rewrite (proj2 (Z.ltb_ge 32768 v) ltac:(lia)). zstep. zstep.
    apply evtF_done. reflexivity.
  Qed.

  Lemma dictionary_bytes :
    0<=f ->
    f+512<2^64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (f+176) [C4 (wz (v))] ->
    0<=v<=32768 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x350))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (AddrAUS.d_ser_win)) (wz (v)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (f+176)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (f+176)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x33c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    replace (zx32 (wz v)) with (wz v) by
      (change (wz v=wz((bv_unsigned (wz v)) mod 2^32));rewrite unsigned_lit,Z.mod_small by lia;reflexivity).
    apply evtF_done. reflexivity.
  Qed.

  Lemma success_return :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x754))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x350))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 1 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. reflexivity.
  Qed.

  Lemma release :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+22) [C1 (Z_to_bv 8 (4))] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 (wz (0)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x784))) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+22,q+23)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+22) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x754))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+22,q+23)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

End Segments.

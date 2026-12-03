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
  Variables (q12 q14 q16 q18 q20 q22 oldtag:byte) (pend bits dlen : word).
  Lemma inflate_dispatch :
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG (fun ms => exists disp : word, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ((addr! (AddrAUS.f_dsl_serialize + 0x1bc)))) disp a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz ((addr! (AddrAUS.a_dsl_serialize_4 + 12)))) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x1bc))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (5)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (3)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x184))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    zstep. try if_false. do 7 zstep. apply evtF_done. eexists. reflexivity.
  Qed.

  Lemma inflate_locals :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    q+64<=f \/ f+512<=q ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (q+22) [C1 q22] ->
    rw_cells psegsAUS m (f+176) [C4 dlen] ->
    rw_cells psegsAUS m (q+12) [C1 q12] ->
    rw_cells psegsAUS m (f+96) [C1 oldtag] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x1ec))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (f+96)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 (wz (f+176)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None mn (seg_rom psegsAUS)) /\
      munch [(f+96,f+97);(q+12,q+13);(f+176,f+180);(q+22,q+23)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+22) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+176) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (q+12) [C1 (Z_to_bv 8 (1))] /\
      rw_cells psegsAUS mn (f+96) [C1 (Z_to_bv 8 (73))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x1bc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+96,f+97);(q+12,q+13);(f+176,f+180);(q+22,q+23)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 12 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma inflate_number :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+12) [C1 q12] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x200))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (v mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+12,q+13)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+12) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x1ec))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+12,q+13)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma inflate_aligned :
    0<r<2^64 ->
    r mod 8=0 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (r)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x20c))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (r)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x200))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    assert (R0 : bv_eqb (wz r) (wz 0)=false) by
      (rewrite bv_eqb_Z,!unsigned_lit by lia;apply Z.eqb_neq;lia).
    zstep. rewrite R0. zstep.
    replace (Z.land r 7) with 0 by (symmetry;change (Z.land r (Z.ones 3)=0);rewrite Z.land_ones by lia;assumption).
    zstep. try if_false.
    apply evtF_done. reflexivity.
  Qed.

  Lemma deflate_dispatch :
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG (fun ms => exists disp : word, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ((addr! (AddrAUS.f_dsl_serialize + 0x354)))) disp a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz ((addr! (AddrAUS.a_dsl_serialize_4 + 8)))) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x354))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (5)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (2)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x184))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    zstep. try if_false. do 7 zstep. apply evtF_done. eexists. reflexivity.
  Qed.

  Lemma deflate_locals :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    q+64<=f \/ f+512<=q ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (q+16) [C1 q16] ->
    rw_cells psegsAUS m (f+128) [C4 pend] ->
    rw_cells psegsAUS m (q+18) [C1 q18] ->
    rw_cells psegsAUS m (f+144) [C4 bits] ->
    rw_cells psegsAUS m (q+20) [C1 q20] ->
    rw_cells psegsAUS m (f+160) [C4 dlen] ->
    rw_cells psegsAUS m (q+14) [C1 q14] ->
    rw_cells psegsAUS m (f+112) [C1 oldtag] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x39c))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (f+112)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 (wz (f+160)) (wz (f+144)) s9 (wz (f+128)) s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None mn (seg_rom psegsAUS)) /\
      munch [(f+112,f+113);(q+14,q+15);(f+160,f+164);(q+20,q+21);(f+144,f+148);(q+18,q+19);(f+128,f+132);(q+16,q+17)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+16) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+128) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (q+18) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+144) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (q+20) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+160) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (q+14) [C1 (Z_to_bv 8 (1))] /\
      rw_cells psegsAUS mn (f+112) [C1 (Z_to_bv 8 (68))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x354))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+112,f+113);(q+14,q+15);(f+160,f+164);(q+20,q+21);(f+144,f+148);(q+18,q+19);(f+128,f+132);(q+16,q+17)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 18 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma deflate_number :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+14) [C1 q14] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x3b0))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (v mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+14,q+15)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+14) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x39c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+14,q+15)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    apply evtF_done. eexists; split;[reflexivity|]. repeat first [assumption|split].
  Qed.

  Lemma deflate_aligned :
    0<r<2^64 ->
    r mod 8=0 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (0)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (r)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x3bc))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (r)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x3b0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    assert (R0 : bv_eqb (wz r) (wz 0)=false) by
      (rewrite bv_eqb_Z,!unsigned_lit by lia;apply Z.eqb_neq;lia).
    zstep. rewrite R0. zstep.
    replace (Z.land r 7) with 0 by (symmetry;change (Z.land r (Z.ones 3)=0);rewrite Z.land_ones by lia;assumption).
    zstep. try if_false.
    apply evtF_done. reflexivity.
  Qed.

End Segments.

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
  Lemma dispatch :
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG (fun ms => exists disp : word, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ((addr! (AddrAUS.f_dsl_serialize + 0x55c)))) disp a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz ((addr! (AddrAUS.a_dsl_serialize_4 + 20)))) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x55c))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (5)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (5)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x184))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    zstep. try if_false. do 7 zstep. apply evtF_done. eexists. reflexivity.
  Qed.

  Variables (old4 old6 old8 old26 old30 old32 oldtag oldok oldclo : byte) (oldoff oldfl oldcx oldp oldq : word).
  Lemma prepare :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    0<=rsp ->
    rsp+160<2^64 ->
    q+64<=f \/ f+512<=q ->
    q+64<=rsp ->
    f+512<=rsp ->
    rw_cells psegsAUS m (q+26) [C1 old26] ->
    rw_cells psegsAUS m (f+208) [C8 oldoff] ->
    rw_cells psegsAUS m (q+30) [C1 old30] ->
    rw_cells psegsAUS m (f+240) [C4 oldfl] ->
    rw_cells psegsAUS m (q+32) [C1 old32] ->
    rw_cells psegsAUS m (f+256) [C4 oldcx] ->
    rw_cells psegsAUS m (rsp+16) [C8 oldp] ->
    rw_cells psegsAUS m (rsp+24) [C8 oldq] ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    rng RNG (rsp) 160 ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5a4))) sp gp tp t0 t1 t2 s0 (wz (rsp)) (wz (bv_swrap 32 (v mod 2^64 + 0))) (wz (f+208)) (wz (f+240)) (wz (f+256)) a4 a5 a6 a7 (wz (q)) (wz (f)) s4 (wz (f+48)) (wz (bv_swrap 32 (v mod 2^64 + 0))) s7 (wz (f+208)) s9 (wz (f+64)) s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_tramp_sysm_fd_info)) fc None mn (seg_rom psegsAUS)) /\
      munch [(rsp+24,rsp+32);(rsp+16,rsp+24);(f+256,f+260);(q+32,q+33);(f+240,f+244);(q+30,q+31);(f+208,f+216);(q+26,q+27)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+26) [C1 (Z_to_bv 8 (0))] /\
      rw_cells psegsAUS mn (f+208) [C8 (wz (0))] /\
      rw_cells psegsAUS mn (q+30) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+240) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (q+32) [C1 (Z_to_bv 8 (4))] /\
      rw_cells psegsAUS mn (f+256) [C4 (wz (0))] /\
      rw_cells psegsAUS mn (rsp+16) [C8 (wz (f+240))] /\
      rw_cells psegsAUS mn (rsp+24) [C8 (wz (f+256))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x55c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(rsp+24,rsp+32);(rsp+16,rsp+24);(f+256,f+260);(q+32,q+33);(f+240,f+244);(q+30,q+31);(f+208,f+216);(q+26,q+27)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 18 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma tag :
    mem_inv psegsAUS m ->
    0 <= q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    q+64<=f \/ f+512<=q ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    r=0 \/ r= -1 ->
    rw_cells psegsAUS m (f+64) [C1 oldtag] ->
    rw_cells psegsAUS m (q+8) [C1 old8] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5cc))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (f+64)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 (wz (if r =? 0 then 1 else 0)) s8 s9 (wz (f+64)) (wz (r)) t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None mn (seg_rom psegsAUS)) /\
      munch [(f+64,f+65);(q+8,q+9)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (f+64) [C1 (Z_to_bv 8 (70))] /\
      rw_cells psegsAUS mn (q+8) [C1 (Z_to_bv 8 (1))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (r)) a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (f+64)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5a4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+64,f+65);(q+8,q+9)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    match goal with E : r=0 \/ r= -1 |- _ => destruct E as [-> | ->] end.
    all: do 10 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma number :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+8) [C1 old8] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5e0))) sp gp tp t0 t1 t2 s0 s1 s4 s6 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+8,q+9)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+8) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5cc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+8,q+9)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma presence :
    mem_inv psegsAUS m ->
    0 <= q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    q+64<=f \/ f+512<=q ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (q+6) [C1 old6] ->
    rw_cells psegsAUS m (f+48) [C1 oldok] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5fc))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (f+48)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) s3 s4 (wz (f+48)) s6 (wz (v)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None mn (seg_rom psegsAUS)) /\
      munch [(f+48,f+49);(q+6,q+7)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+6) [C1 (Z_to_bv 8 (1))] /\
      rw_cells psegsAUS mn (f+48) [C1 (Z_to_bv 8 (v))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 (wz (f+48)) s6 (wz (v)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5e0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+48,f+49);(q+6,q+7)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 7 (zstep; try change (negb (bv_eqb (wz 0) (wz 0))) with false; cbn iota; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma absent :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+6) [C1 old6] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) (wz (-1)) t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x65c))) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+6,q+7)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+6) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) (wz (-1)) t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5fc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+6,q+7)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 2 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma present :
    mem_inv psegsAUS m ->
    0 <= q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    q+64<=f \/ f+512<=q ->
    rng RNG (q) 64 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (q+6) [C1 old6] ->
    rw_cells psegsAUS m (f+208) [C8 (wz (off))] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x618))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (off mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 (wz (off)) (wz (f+32)) s7 (wz (f+208)) s9 (wz (-8)) (wz (0)) t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+6,q+7)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+6) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 s7 (wz (f+208)) s9 (wz (-8)) (wz (0)) t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x5fc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+6,q+7)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 7 (zstep; try change (negb (bv_eqb (wz 0) (wz 0))) with false; cbn iota; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma high :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x624))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (Z.shiftr (bv_signed (wz off)) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (off)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (off)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x618))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done. reflexivity.
  Qed.

  Lemma flags :
    0<=rsp ->
    rsp+32<2^64 ->
    0<=f ->
    f+512<2^64 ->
    rng RNG (rsp) 32 ->
    rng RNG (f) 512 ->
    rw_cells psegsAUS m (rsp+16) [C8 (wz (f+240))] ->
    rw_cells psegsAUS m (f+240) [C4 (wz (flag))] ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x634))) sp gp tp t0 t1 t2 s0 (wz (rsp)) s4 (wz (bv_swrap 32 (bv_unsigned (wz flag)))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_u32)) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x624))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 4 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done. reflexivity.
  Qed.

  Lemma cloexec :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    0<=f ->
    f+512<2^64 ->
    0<=rsp ->
    rsp+160<2^64 ->
    q+64<=f \/ f+512<=q ->
    q+64<=rsp ->
    f+512<=rsp ->
    rng RNG (f) 512 ->
    rng RNG (q) 64 ->
    rng RNG (rsp) 160 ->
    rw_cells psegsAUS m (rsp+24) [C8 (wz (f+256))] ->
    rw_cells psegsAUS m (f+256) [C1 (Z_to_bv 8 (cx))] ->
    rw_cells psegsAUS m (f+32) [C1 oldclo] ->
    rw_cells psegsAUS m (q+4) [C1 old4] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x658))) sp gp tp t0 t1 t2 s0 (wz (rsp)) s4 (wz (f+32)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (f+32)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (AddrAUS.f_dsl_ser_bytes)) fc None mn (seg_rom psegsAUS)) /\
      munch [(f+32,f+33);(q+4,q+5)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+4) [C1 (Z_to_bv 8 (1))] /\
      rw_cells psegsAUS mn (f+32) [C1 (Z_to_bv 8 (cx))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (rsp)) a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (f+32)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x634))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(f+32,f+33);(q+4,q+5)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 9 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    assert (E : Z_to_bv 8 (bv_unsigned (Z_to_bv 8 cx)) = Z_to_bv 8 cx) by (apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range). rewrite E in *.
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma cloexec_shadow :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+4) [C1 old4] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x65c))) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+4,q+5)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+4) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x658))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+4,q+5)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 1 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

  Lemma release :
    mem_inv psegsAUS m ->
    0<=q ->
    q+64<2^64 ->
    rng RNG (q) 64 ->
    rw_cells psegsAUS m (q+26) [C1 old26] ->
    rw_cells psegsAUS m (q+30) [C1 old30] ->
    rw_cells psegsAUS m (q+32) [C1 old32] ->
    evtF psegsAUS RNG (fun ms => exists mn, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 (wz (0)) s5 s6 s7 s8 s9 (wz (-8)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x784))) fc None mn (seg_rom psegsAUS)) /\
      munch [(q+32,q+33);(q+30,q+31);(q+26,q+27)] m mn /\
      wmono psegsAUS m mn /\
      mem_inv psegsAUS mn /\
      rw_cells psegsAUS mn (q+26) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAUS mn (q+30) [C1 (Z_to_bv 8 (-8))] /\
      rw_cells psegsAUS mn (q+32) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 s8 s9 (wz (-8)) s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x65c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+32,q+33);(q+30,q+31);(q+26,q+27)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store).
    all: apply evtF_done; eexists; split;[reflexivity|]. all: repeat first [assumption|split].
  Qed.

End Segments.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes Cells Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkEmptyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Local Ltac compare B := first [lia|rewrite !GzUngetcWalkEmptyA.signed_smallE in B by lia;lia].
Section Byte.
Context {rc:runConstT}.
Lemma load R Q m src dst srcend dstend offset ks kd byte0
    (ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word) F fc :
  0<src<2^47 -> 0<dst<2^47 -> 0<srcend<=2^47 -> 0<dstend<=2^47 ->
  srcend+offset=src+1 -> dstend+offset=dst+1 -> -2^47<offset<=0 ->
  mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  u8ro psegsAUS m (shadow_of src) [Z_to_bv 8 ks] -> addr_ok src ks -> rng R (shadow_of src) 1 ->
  u8ro psegsAUS m (shadow_of dst) [Z_to_bv 8 kd] -> addr_ok dst kd -> rng R (shadow_of dst) 1 ->
  rw_cells psegsAUS m src [C1 byte0] -> rng R src 1 ->
  (forall u1 u4,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp (wz offset) (wz dstend) (wz (srcend-1)) s0 u1 a0 a1 a2 a3 a4 (wz dstend) a6
      (wz srcend) (wz SHB) s3 u4 s5 s6 s7 s8 s9 s10 s11 (wz (dstend-1)) (wz 1) (wz (dst+1)) (wz (bv_unsigned byte0)))
      F (at_pc 0x3b8) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp (wz offset) (wz dstend) (wz (srcend-1)) s0 s1 a0 a1 a2 a3 a4 (wz dstend) a6
      (wz srcend) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (dstend-1)) (wz 1) t5 t6)
      F (at_pc 0x37c) fc None m (seg_rom psegsAUS)).
Proof.
  intros SRC DST SIN DIN XS XD OFF MI RIMG SHS AS FS SHD AD FD source fp K.
  unfold shadow_of in SHS,FS,SHD,FD.
  assert (src_sh:0<=Z.shiftr src 3+SHB<2^63).
  { unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  assert (dst_sh:0<=Z.shiftr dst 3+SHB<2^63).
  { unfold SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
  pose proof (u8ro_read psegsAUS m _ _ 0 (Z_to_bv 8 ks) (wa (Z.shiftr src 3+SHB+0)) SHS eq_refl ltac:(lia) eq_refl) as rs.
  pose proof (u8ro_read psegsAUS m _ _ 0 (Z_to_bv 8 kd) (wa (Z.shiftr dst 3+SHB+0)) SHD eq_refl ltac:(lia) eq_refl) as rd.
  rewrite !Z.add_0_r in rs,rd.
  assert (destination:forall v1 v4,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp (wz offset) (wz dstend) (wz (srcend-1)) s0 v1 a0 a1 a2 a3 a4 (wz dstend) a6
      (wz srcend) (wz SHB) s3 v4 s5 s6 s7 s8 s9 s10 s11 (wz (dstend-1)) (wz 1) (wz (dst+1)) (wz (src+1)))
      F (at_pc 0x3a0) fc None m (seg_rom psegsAUS))).
  { intros v1 v4. zstep. replace (dstend-1+offset) with dst by lia. zstep. zstep.
    destruct AD as [->|(range & fits)].
    - zstep. zstep. zstep. if_false. apply K.
    - zstep. rewrite GzUngetcWalkEmptyA.sxb_smallE by lia. zstep. zstep.
      brF_t_by Bslow ltac:(compare Bslow). clear Bslow. zstep. rewrite GzUngetcWalkEmptyA.land7_modE by lia.
      zstep. brF_t_by Bbyte ltac:(compare Bbyte). apply K. }
  zstep. rewrite XS. zstep. brF_f_by Bs ltac:(compare Bs). clear Bs.
  zstep. rewrite XD. zstep. brF_f_by Bd ltac:(compare Bd). clear Bd.
  zstep. replace (srcend-1+offset) with src by lia. zstep. zstep.
  destruct AS as [->|(range & fits)].
  - zstep. zstep. if_false. apply destination.
  - zstep. rewrite GzUngetcWalkEmptyA.sxb_smallE by lia. zstep. brF_t_by Bslow ltac:(compare Bslow). clear Bslow.
    zstep. rewrite GzUngetcWalkEmptyA.land7_modE by lia. zstep. brF_t_by Bbyte ltac:(compare Bbyte). apply destination.
Qed.
End Byte.

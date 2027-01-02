(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes Cells Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkEmptyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipWalkPfAU GzipUngetcBufferShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Section Insert.
Context {rc:runConstT}.
Lemma empty R Q m p ch
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=ch<2^31 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p [C4 (wz 0)] ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 (wz ch) (wz 0) a2 (wz (shadow_of p)) a4 a5 a6 (wz 0)
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x20c) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x174) fc None m (seg_rom psegsAUS)).
Proof.
  intros P CH MI RIMG (AL & SZ & RV) (FPB & FPS) have K. unfold shadow_of in K. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  zstep. zstep. unfold id in ESV;rewrite <-ESV.
  shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false. zstep. zstep. brF_t Bzero. exact K.
Qed.

Lemma room R Q m p ch size have
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=ch<2^31 -> 0<have<2*size -> 2*size<2^31 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp (wz (2*size)) t1 t2 (wz p) s1 (wz ch) y1 y2 (wz (shadow_of p)) a4 a5 a6 (wz have)
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x2fc) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x174) fc None m (seg_rom psegsAUS)).
Proof.
  intros P CH ROOM SIZE MI RIMG (AL & SZ & RV) (FPB & FPS) CV CS K. unfold shadow_of in K. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  zstep. zstep. unfold id in ESV;rewrite <-ESV.
  shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false. zstep. rewrite ?zx32_smallL by lia.
  zstep. brF_f_by Bzero ltac:(first [lia|Z.div_mod_to_equations;lia|change 18446744073709551615 with (Z.ones 64) in Bzero;rewrite Z.land_ones in Bzero by lia;Z.div_mod_to_equations;lia]). clear Bzero.
  do 3 zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  do 3 zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2^1) with 2 in *. rewrite ?Z.add_0_r.
  repeat rewrite SysStep.swrap32_small by lia. brF_t_by Broom ltac:(lia). replace (size*2) with (2*size) by ring. apply K.
Qed.
Lemma advance R Q m ch (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  0<=ch<2^31 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  let regs:=mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ch) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  ExecF.evtF psegsAUS R Q (MS regs fr (at_pc 0x174) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS R Q (MS regs fr (at_pc 0x170) fc None m (seg_rom psegsAUS)).
Proof. intros positive RIMG regs next;unfold regs in *;zstep;brF_f_by Bch ltac:(lia);exact next. Qed.
End Insert.

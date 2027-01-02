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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzZeroPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Section Walk.
Context {rc:runConstT}.
Local Ltac nonzero B :=
  first [lia | Z.div_mod_to_equations;lia |
    change 18446744073709551615 with (Z.ones 64) in B;rewrite Z.land_ones in B by lia;
    change (2^64) with 18446744073709551616 in B;Z.div_mod_to_equations;lia].

Lemma status_cases R Q m p size err again
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> -2^31<=err<2^31 -> 0<=size<2^31 -> 0<=again<=1 -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz again)] ->
  rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (err<>0 -> err<>(-5) -> again=0 -> size=0 -> forall x1 x2 x3,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 x1 x2 x3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x1e4) fc None m (seg_rom psegsAUS))) ->
  ((err=0 \/ err=(-5) \/ again<>0 \/ size<>0) -> forall x2 x3,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 (wz(p+76)) x2 x3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x100) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0xa4) fc None m (seg_rom psegsAUS)).
Proof.
  intros P ER SIZE AGAIN MI RIMG (AL & SZ & RV) (FPB & FPS) CE CA CS refused K.
  unfold shadow_of in K,refused. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  do 3 zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
  rewrite (sx32_small err) by lia. do 3 zstep.
  destruct (Z.eq_dec err (-5)) as [->|serious]. { brF_t Bbuf. apply K;intuition lia. }
  brF_f_by Bbuf ltac:(nonzero Bbuf). clear Bbuf. zstep.
  destruct (Z.eq_dec err 0) as [->|problem]. { brF_t Bz. apply K;intuition lia. }
  brF_f_by Bz ltac:(nonzero Bz). clear Bz. do 2 zstep. vsh p 76 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite (sx32_small again) by lia. zstep.
  destruct (Z.eq_dec again 0) as [->|retry];[brF_f Bag;clear Bag|brF_t_by Bag ltac:(nonzero Bag);apply K;intuition lia].
  do 3 zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite (sx32_small size) by lia. zstep.
  destruct (Z.eq_dec size 0) as [->|allocated];[brF_t Bsize;apply refused;congruence|brF_f_by Bsize ltac:(nonzero Bsize);apply K;intuition lia].
Qed.
End Walk.

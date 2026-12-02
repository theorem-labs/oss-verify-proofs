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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookStatusAU.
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

Lemma look R Q m p
    (ra sp gp tp t0 t1 t2 s0 s1 ch a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> shbase_ok psegsAUS m ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] ->
  rw_cells psegsAUS m (p+72) [C4 (wz 0)] -> rw_cells psegsAUS m p [C4 (wz 0)] ->
  (forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR (at_pc 0xa0) sp gp tp t0 t1 t2 (wz p) ch (wz p) y1 y2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 ch (wz p) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x24) fc None m (seg_rom psegsAUS)).
Proof.
  intros P MI RIMG (GOT & SHV) (AL & SZ & RV) (FPB & FPS) CM CH CV K.
  unfold A_SHGOT,A_SHVAR in GOT,SHV. unfold GZ_READ in CM. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  zstep. zstep. rewrite (GzZeroPfAU.land7_mod8 p ltac:(lia) AL). zstep. brF_f BA. clear BA.
  do 6 zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
  zstep. rewrite sx32_small by lia. do 3 zstep. brF_f BM. clear BM.
  do 3 zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
  zstep. zstep. brF_f BH. clear BH. zstep. zstep. unfold id in ESV;rewrite <-ESV.
  shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false.
  zstep. zstep. brF_f Bempty. clear Bempty. do 3 zstep. apply K.
Qed.
Lemma status R Q m p size err again
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> -2^31<=err<2^31 -> 0<=size<2^31 -> 0<=again<=1 -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz again)] ->
  rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (err<>0 -> err<>(-5) -> again=0 -> size=0 -> forall x1 x2 x3,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 x1 x2 x3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x1e4) fc None m (seg_rom psegsAUS))) ->
  (forall x2 x3,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 (wz(p+76)) x2 x3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x100) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0xa4) fc None m (seg_rom psegsAUS)).
Proof.
  intros. eapply GzipUngetcLookStatusAU.status_cases;try eassumption. intros _;eassumption.
Qed.
Lemma retry R Q m p again
    (ra sp gp tp t0 t1 t2 ch a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=again<=1 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m (p+76) [C4 (wz again)] ->
  (again<>0 -> ExecF.evtF psegsAUS R Q
    (MS (mkR (at_pc 0x12c) sp gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) ch s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS))) ->
  (again=0 -> forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) ch y1 y2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x130) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) ch (wz(p+76)) a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x100) fc None m (seg_rom psegsAUS)).
Proof.
  intros P AGAIN MI RIMG (AL & SZ & RV) (FPB & FPS) CA called bypass.
  unfold shadow_of in *. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  do 2 zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eq_dec again 0) as [->|outstanding];[brF_t Bag;apply bypass;reflexivity|].
  brF_f_by Bag ltac:(nonzero Bag). clear Bag. do 5 zstep. apply called;assumption.
Qed.
Lemma seek R Q m p skipped
    (ra sp gp tp t0 t1 t2 ch a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=skipped<2^63 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m (p+112) [C8 (wz skipped)] ->
  (0<skipped -> forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR (at_pc 0x158) sp gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz p) y1 y2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) ch s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gz_skip) fc None m (seg_rom psegsAUS))) ->
  (skipped=0 -> forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) ch y1 y2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x170) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz(p+120)) ch a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x130) fc None m (seg_rom psegsAUS)).
Proof.
  intros P SK MI RIMG (AL & SZ & RV) (FPB & FPS) CS called bypass. unfold shadow_of in *.
  gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  do 3 zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep.
  destruct (Z.eq_dec skipped 0) as [->|pending];[brF_t Bskip;apply bypass;reflexivity|].
  brF_f_by Bskip ltac:(nonzero Bskip). clear Bskip. do 3 zstep. apply called;lia.
Qed.
End Walk.

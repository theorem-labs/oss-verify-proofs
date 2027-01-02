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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzZeroPfAU GzipUngetcServicesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Section Walk.
Context {rc:runConstT}.
Lemma enter top lo p m Q R (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<=top<2^64 -> 0<p<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m lo top ->
  nrl_geoA 64 top lo -> nrl_fpA R 64 top ->
  (forall first low, munch [(top-64,top)] m first -> wmono psegsAUS m first ->
    mem_inv psegsAUS first -> stk psegsAUS first lo (top + -64) ->
    rw_cells psegsAUS first (top + -64) (saves low ra s0 s1 s2 s3 s4 s5) ->
    ExecF.evtF psegsAUS R Q
      (MS (mkR ra (wz (top + -64)) gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x24) fc None first (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_gzungetc) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP P MI ST (space & align & upper & lower & above) (RIMG & RSTK) K.
  pose proof (munch_refl [(top-64,top)] m) as MU;pose proof (wmono_refl psegsAUS m) as WM.
  unfold HIGHMEM_LO in lower. zstep. carve_frame 64%nat ST. do 8 zstep. brF_f B0. clear B0.
  eapply K;first [exact MU|exact WM|exact MI|exact ST|exact FR].
Qed.
Local Ltac nonzero B :=
  first [lia | Z.div_mod_to_equations;lia |
    change 18446744073709551615 with (Z.ones 64) in B;rewrite Z.land_ones in B by lia;
    change (2^64) with 18446744073709551616 in B;Z.div_mod_to_equations;lia].

Lemma mode_ready R Q m p how have
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=how<2^31 -> 0<=have<2^31 -> (how<>0 \/ 0<have) -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> shbase_ok psegsAUS m ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] ->
  rw_cells psegsAUS m (p+72) [C4 (wz how)] -> rw_cells psegsAUS m p [C4 (wz have)] ->
  (forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 a0 y1 y2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0xa4) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x24) fc None m (seg_rom psegsAUS)).
Proof.
  intros P HOW HAVE bypass MI RIMG (GOT & SHV) (AL & SZ & RV) (FPB & FPS) CM CH CV K.
  unfold A_SHGOT,A_SHVAR in GOT,SHV. unfold GZ_READ in CM.
  gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity.
  clearbody SV. zstep. zstep. rewrite (GzZeroPfAU.land7_mod8 p ltac:(lia) AL). zstep. brF_f BA. clear BA.
  do 6 zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
  zstep. rewrite sx32_small by lia. do 3 zstep. brF_f BM. clear BM.
  do 3 zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
  zstep. rewrite (sx32_small how) by lia. zstep.
  destruct (Z.eq_dec how 0) as [->|NZ].
  - assert (positive:0<have) by lia. brF_f BH. clear BH. zstep. zstep. unfold id in ESV;rewrite <-ESV.
    shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false.
    zstep. rewrite (sx32_small have) by lia. zstep. brF_t_by Bhave ltac:(nonzero Bhave). apply K.
  - brF_t_by BH ltac:(nonzero BH). apply K.
Qed.
Lemma prepared R Q m p size err
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> -2^31<=err<2^31 -> 0<size<2^31 -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m (p+112) [C8 (wz 0)] -> rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (forall y1 y2 y3,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz (p+120)) a0 y1 y2 y3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz (shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (at_pc 0x170) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0xa4) fc None m (seg_rom psegsAUS)).
Proof.
  intros P ER SIZE MI RIMG BK FP C120 C76 C112 C40 K.
  eapply GzipUngetcServicesAU.status with (size:=size)(err:=err)(again:=0);
    [exact P|exact ER|lia|lia|exact MI|exact RIMG|exact BK|exact FP|exact C120|exact C76|exact C40|intros;lia|].
  intros y2 y3. eapply GzipUngetcServicesAU.retry with (again:=0);
    [exact P|lia|exact MI|exact RIMG|exact BK|exact FP|exact C76|intros;lia|].
  intros _ x1 x2. eapply GzipUngetcServicesAU.seek with (skipped:=0);
    [exact P|lia|exact MI|exact RIMG|exact BK|exact FP|exact C112|intros;lia|intros;apply K].
Qed.

Lemma full R Q m p ch size err
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=ch<2^31 -> 0<2*size<2^31 -> -2^31<=err<2^31 -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAUS m p [C4 (wz (2*size))] -> rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] ->
  ((err=0 \/ err=(-5)) -> forall i0 y3 y7, ExecF.evtF psegsAUS R Q
    (MS (mkR (wz room_return) sp gp tp i0 t1 t2 (wz p) (wz (p+120)) (wz p) (wz (-3)) (wz AddrAUS.d_gzread____str__2)
      y3 a4 a5 a6 y7 (wz SHB) (wz 0) (wz (shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS))) ->
  (err<>0 -> err<>(-5) -> forall i0 y0 y1 y2 y3 y7, ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp i0 t1 t2 (wz p) (wz (p+120)) y0 y1 y2 y3 a4 a5 a6 y7
      (wz SHB) (wz 0) (wz (shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz rejected) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz (p+120)) (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz (shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (at_pc 0x170) fc None m (seg_rom psegsAUS)).
Proof.
  intros P CH SIZE ER MI RIMG (AL & SZ & RV) (FPB & FPS) CV C40 C120 report fail.
  unfold shadow_of in *. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  zstep. brF_f_by Bch ltac:(nonzero Bch). clear Bch. zstep. zstep. unfold id in ESV;rewrite <-ESV.
  shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false. zstep.
  rewrite ?zx32_smallL by lia. zstep. brF_f_by Bhave ltac:(nonzero Bhave). clear Bhave.
  do 3 zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite sx32_small by lia.
  do 3 zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2^1) with 2 in *. rewrite ?Z.add_0_r.
  repeat rewrite SysStep.swrap32_small by lia. replace (size*2) with (2*size) by ring. brF_f Bfull. clear Bfull.
  shz_rd SZ 15. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eq_dec err 0) as [->|changed].
  { brF_t Bz. do 5 zstep. apply report;now left. }
  brF_f_by Bz ltac:(nonzero Bz). clear Bz. zstep. zstep.
  destruct (Z.eq_dec err (-5)) as [->|serious].
  { brF_f Bbuf. do 5 zstep. apply report;now right. }
  brF_t_by Bbuf ltac:(nonzero Bbuf). apply fail;assumption.
Qed.
Lemma negative R Q m p ch
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  -1<=ch<0 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  let regs := mkR ra sp gp tp t0 t1 t2 (wz p) (wz (p+120)) (wz ch) a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz (shadow_of p+15)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
  ExecF.evtF psegsAUS R Q (MS regs F (wz rejected) fc None m (seg_rom psegsAUS)) ->
  ExecF.evtF psegsAUS R Q (MS regs F (at_pc 0x170) fc None m (seg_rom psegsAUS)).
Proof.
  intros chrange RIMG;assert (ch=(-1)) by lia;subst ch;cbn zeta;intro K;zstep;brF_t Bneg;exact K.
Qed.
End Walk.

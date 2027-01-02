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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSlideByteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcWalkSlideA GzUngetcShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Local Ltac shdiv :=
  unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *;rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^3) with 8 in *;Z.div_mod_to_equations;lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSlideLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Section Slide.
Context {rc:runConstT}.
Variables (R:ExecF.footprint) (Q:machine_state->Prop) (spz lo p:Z) (g:gzst) (m:mem).
Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao:Z) (pad1 pad2 zr1 zr2 fb bytes:list byte).
Variables (w n:nat) (r:Z).
Local Notation fields h := (gz_cells h pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Local Notation steps := (ExecF.evtF psegsAUS R Q).
Lemma start (ra sp gp tp t1 t2 s1 a0 a1 a2 a4 a5 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  gz_mode g=GZ_READ -> gz_next g=0 -> gz_have g=Z.of_nat n -> (0<n<w)%nat -> Z.of_nat w<2^31 ->
  0<p -> 0<oa -> oa+Z.of_nat w<=2^47 -> mem_inv psegsAUS m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p (fields g) ->
  steps (MS (mkR ra sp gp tp (wz 0) (wz(oa+Z.of_nat w)) (wz(oa+Z.of_nat n-1)) (wz p) s1 a0 (wz(p+8))
    (wz(p+56)) (wz(shadow_of p)) (wz(shadow_of p+1)) (wz(oa+Z.of_nat w)) (wz(shadow_of p+7)) (wz(oa+Z.of_nat n))
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz(oa+Z.of_nat w-1)) (wz 1) t5 t6) fr (at_pc 0x37c) fc None m (seg_rom psegsAUS)) ->
  steps (MS (mkR ra sp gp tp (wz(Z.of_nat w)) t1 t2 (wz p) s1 a0 a1 a2 (wz(shadow_of p)) a4 a5 a6 (wz(Z.of_nat n))
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (at_pc 0x2fc) fc None m (seg_rom psegsAUS)).
Proof.
  intros mode next have count width P OA span MI RIMG (AL & SZ & RV) (FPB & FPS) Hc K.
  assert (live:gz_next_live g=true).
  { unfold gz_next_live,gz_rd;rewrite mode,Z.eqb_refl;apply Z.ltb_lt;lia. }
  unfold gz_cells,c4,c8 in Hc. rewrite live,mode,next in Hc. cbn [pick] in Hc;rewrite Z.add_0_r in Hc.
  unfold shadow_of in K |- *. gz_blk_open p P AL SZ RV FPS.
  set (SV:=Z.shiftr p 3+SHB) in *. assert (ESV:id (SV=Z.shiftr p 3+SHB)) by reflexivity. clearbody SV.
  do 3 zstep. vsh p 8 SV ESV. shz_rd SZ 1. zstep. zstep. if_false.
  do 3 zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false.
  do 3 zstep. if_false. zstep. brF_f_by B0 ltac:(lia). clear B0.
  zstep. zstep. brF_f_by Bsum ltac:(lia). clear Bsum.
  zstep. brF_f_by Bwrap ltac:(first [lia|Z.div_mod_to_equations;lia]). clear Bwrap.
  zstep. zstep. change 4294967295 with (Z.ones 32). rewrite Z.land_ones,Z.mod_small by lia.
  zstep. zstep. brF_f_by Bend ltac:(rewrite zb_lxor_ones in Bend by lia;lia). clear Bend.
  shz_rd SZ 7. zstep. zstep. if_false. do 4 zstep. brF_f_by Bcopy ltac:(lia). clear Bcopy.
  do 5 zstep. apply K.
Qed.

Lemma pointer (A5 T0 v:Z) (ra sp gp tp t1 t2 s1 a0 a2 a3 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  gz_mode g=GZ_READ -> 0<gz_have g -> A5+T0=oa+v -> 0<=spz<2^64 -> 0<p ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (spz + -64) -> rw_cells psegsAUS m (spz + -64) [CB 64 fb] ->
  nrl_geoA 64 spz lo -> nrl_fpA R 64 spz -> (p+248<=spz-64 \/ spz<=p) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p (fields g) ->
  (forall m' u2, munch [(p+8,p+16)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' lo (spz + -64) -> rw_cells psegsAUS m' (spz + -64) [CB 64 fb] -> rw_cells psegsAUS m' p (fields (gz_set_next v g)) ->
    steps (MS (mkR ra sp gp tp (wz T0) t1 t2 (wz p) s1 a0 (wz(p+8)) u2 a3 (wz(shadow_of p+1)) (wz(oa+v)) a6 a7 (wz SHB)
      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (at_pc 0x408) fc None m' (seg_rom psegsAUS))) ->
  steps (MS (mkR ra sp gp tp (wz T0) t1 t2 (wz p) s1 a0 (wz(p+8)) a2 a3 (wz(shadow_of p+1)) (wz A5) a6 a7 (wz SHB)
    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (at_pc 0x3f8) fc None m (seg_rom psegsAUS)).
Proof.
  intros Hmode HV0 EV SPR P0 MI ST FR (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) APART (AL & SZ & RV) (FPB & FPS) Hc K.
  assert (NL:gz_next_live g=true) by (unfold gz_next_live,gz_rd;rewrite Hmode,Z.eqb_refl;apply Z.ltb_lt;lia).
  pose proof (munch_refl [(p+8,p+16)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold gz_cells,c4,c8 in Hc. rewrite Hmode,NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
  unfold shadow_of in K |- *. gz_blk_open p P0 AL SZ RV FPS.
  assert (SV1:Z.shiftr p 3+SHB+31<=spz-64) by shdiv.
  unfold HIGHMEM_LO in SPL.
  zstep. rewrite EV. shz_rd SZ 1. zstep. zstep. if_false. zstep.
  eapply K;[exact MU|exact WM|exact MI|exact ST|exact FR|].
  assert (updated:gz_next_live (gz_set_next v g)=true) by exact NL.
  unfold gz_cells,c4,c8;rewrite updated. change (gz_mode (gz_set_next v g)) with (gz_mode g);rewrite Hmode.
  unfold GZ_READ. change (gz_next (gz_set_next v g)) with v. exact Hc.
Qed.
End Slide.

Section Shift.
Context {rc:runConstT}.
Variables (R:ExecF.footprint) (Q:machine_state->Prop) (spz lo p:Z) (g:gzst) (m:word->option byte).
Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao:Z) (pad1 pad2 zr1 zr2 fb bytes:list byte).
Variables (w n:nat) (r:Z).
Local Notation fields h := (gz_cells h pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Local Notation steps := (ExecF.evtF psegsAUS R Q).
Theorem shift (ra gp tp t1 t2 s1 a0 a1 a2 a4 a5 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  gz_mode g=GZ_READ -> gz_next g=0 -> gz_have g=Z.of_nat n -> 2*gz_size g=Z.of_nat w ->
  (0<n<w)%nat -> gz_size g<2^30 -> length bytes=w -> 0<=spz<2^64 -> 0<p -> 0<oa ->
  amem_rng oa (Z.of_nat w) -> (oa+Z.of_nat w<=p \/ p+248<=oa) -> (oa+Z.of_nat w <= spz-64 \/ spz<=oa) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (spz + -64) -> rw_cells psegsAUS m (spz + -64) [CB 64 fb] ->
  nrl_geoA 64 spz lo -> nrl_fpA R 64 spz -> (p+248<=spz-64 \/ spz<=p) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAUS m p (fields g) -> rw_cells psegsAUS m oa [CB w bytes] -> rng R oa (Z.of_nat w) ->
  shz_last_ok oa (Z.of_nat w) r -> u8ro psegsAUS m (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
  rng R (shadow_of oa) (Z.of_nat (nshz oa (Z.of_nat w))) ->
  (forall m' u1 u2 u4 u5 u6,
     munch [(oa,oa+Z.of_nat w);(p+8,p+16)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     stk psegsAUS m' lo (spz + -64) -> rw_cells psegsAUS m' (spz + -64) [CB 64 fb] -> gz_blkA m' p ->
     rw_cells psegsAUS m' p (fields (GzRdOpsM.gz_slide g)) ->
     rw_cells psegsAUS m' oa [CB w (firstn (w-n) bytes ++ firstn n bytes)] ->
     GzLeafStateAU.blk_shA m' oa (Z.of_nat w) ->
     steps (MS (mkR ra (wz(spz + -64)) gp tp (wz(-Z.of_nat n)) (wz(oa+Z.of_nat w)) (wz(oa+Z.of_nat n-1)) (wz p) u1
        a0 (wz(p+8)) u2 (wz(shadow_of p)) (wz(shadow_of p+1)) (wz(oa+(Z.of_nat w-Z.of_nat n))) (wz(shadow_of p+7))
        (wz(oa+Z.of_nat n)) (wz SHB) s3 u4 s5 s6 s7 s8 s9 s10 s11 (wz(oa+Z.of_nat w-1)) (wz 1) u5 u6)
        fr (at_pc 0x408) fc None m' (seg_rom psegsAUS))) ->
  steps (MS (mkR ra (wz(spz + -64)) gp tp (wz(2*gz_size g)) t1 t2 (wz p) s1 a0 a1 a2 (wz(shadow_of p))
      a4 a5 a6 (wz(gz_have g)) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (at_pc 0x2fc) fc None m (seg_rom psegsAUS)).
Proof.
  intros mode next have cap room size length0 sp pos addr client apart below valid stack saved geo foot handles block hfp
    handle buffer buf_fp last shadow sh_fp K.
  rewrite cap,have. eapply start with (g:=g)(oa:=oa);
    [exact mode|exact next|exact have|exact room|lia|exact pos|exact addr|unfold amem_rng,HIGHMEM_LO,SHB in client;lia|
      exact valid|exact (proj1 foot)|exact block|exact hfp|exact handle|].
  change (wz 0) with (wz (-Z.of_nat 0)).
  eapply GzipUngetcSlideLoopAU.backward with (j:=n)(k:=0%nat)(g:=g)(lo:=lo)(mI:=m)(r:=r)(o:=bytes);
    [lia|lia|lia|exact length0|exact sp|exact pos|exact addr|exact client|exact apart|exact below|exact valid|exact stack|
     exact saved|exact geo|exact foot|exact handles|exact block|exact hfp|exact handle| |exact buf_fp|exact last|exact shadow|
     exact sh_fp|apply munch_refl|apply wmono_refl|].
  { rewrite !Nat.sub_0_r,firstn_all2 by lia. rewrite skipn_all2 by (rewrite length_firstn;lia). now rewrite app_nil_r. }
  intros m1 b1 b4 b5 b6 copied write1 valid1 stack1 saved1 blk1 handle1 buf1 sh1.
  eapply pointer with (g:=g)(oa:=oa)(A5:=oa+Z.of_nat w)(T0:= -Z.of_nat n)(v:=Z.of_nat w-Z.of_nat n)(lo:=lo);
    [exact mode|lia|lia|exact sp|exact pos|exact valid1|exact stack1|exact saved1|exact geo|exact foot|exact handles|
     exact blk1|exact hfp|exact handle1|].
  intros m2 u2 pointer_change write2 valid2 stack2 saved2 handle2.
  apply K;try assumption.
  - intros x outside;cbn [Frame.outside fst snd] in outside. destruct outside as (out & field & _).
    rewrite (pointer_change x (conj field I));exact (copied x (conj out I)).
  - eapply wmono_trans;eassumption.
  - eapply gz_blkA_munch;[lia| |exact blk1|exact pointer_change].
    intros x shadowx. cbn [Frame.outside fst snd]. pose proof (proj2 (proj2 blk1)) as bounds.
    unfold amem_rng in bounds;destruct bounds;split;try exact I;lia.
  - rewrite <-cap,<-have in handle2. exact handle2.
  - eapply DrvAgree.rw_cells_magree;[apply DrvAgree.magree_of_munch;[exact pointer_change|exact write2]|exact buf1|].
    cbn [cells_size csize Frame.outside fst snd]. intros;split;[lia|exact I].
  - split;[|exact client]. assert (unchanged:forall x, oa<=x<oa+Z.of_nat w -> m2 (wa(shadow_of x))=m1 (wa(shadow_of x))).
    { intros x span. apply pointer_change. pose proof (proj2 (proj2 blk1)) as pb.
      assert (band:SHB<=shadow_of x<HIGHMEM_LO).
      { unfold shadow_of,amem_rng,HIGHMEM_LO,SHB in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2^3) with 8;Z.div_mod_to_equations;lia. }
      rewrite wa_unsigned by (unfold HIGHMEM_LO,SHB in band;lia).
      cbn [Frame.outside fst snd]. unfold amem_rng in pb;destruct pb;split;try exact I;lia. }
    eapply GzLeafStateAU.shz_agreeA;[lia|exists r;exact (conj last sh1)|apply unchanged;lia|exact unchanged].
Qed.
End Shift.

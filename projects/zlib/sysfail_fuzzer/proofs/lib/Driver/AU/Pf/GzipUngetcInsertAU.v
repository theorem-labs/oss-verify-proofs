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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation at_pc offset := (wz (addr! (AddrAUS.f_gzungetc+offset))).
Section Insert.
Context {rc:runConstT}.
Lemma select_room R Q m p ch size have
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=ch<2^31 -> 0<have<2*size -> 2*size<2^31 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (forall y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp (wz (2*size)) t1 t2 (wz p) s1 (wz ch) y1 y2 (wz (shadow_of p)) a4 a5 a6 (wz have)
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x2fc) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x170) fc None m (seg_rom psegsAUS)).
Proof.
  intros P CH ROOM SIZE MI RIMG BK FP CV CS K. zstep. brF_f_by Bch ltac:(lia).
  eapply GzipUngetcBufferedEntryAU.room; eassumption.
Qed.

Lemma select R Q m p ch size have
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<p -> 0<=ch<2^31 -> 0<have<2*size -> 2*size<2^31 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+40) [C4 (wz size)] ->
  (forall i0 y1 y2,ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp i0 t1 t2 (wz p) s1 (wz ch) y1 y2 (wz (shadow_of p)) a4 a5 a6 (wz have)
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x2fc) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR ra sp gp tp t0 t1 t2 (wz p) s1 (wz ch) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x170) fc None m (seg_rom psegsAUS)).
Proof.
  intros P C H W MI image block fp count capacity K. eapply select_room;try eassumption. intros;apply K.
Qed.

  Lemma insertion (at_store:bool) : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p c k : Z) (g : gzst) (m : mem)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b0 : byte) (fb : list byte)
      (link ra x0 x1 x2 x3 x4 x5 gp tp t0 t1 t2 s1 a1 a2 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    gz_mode g = GZ_READ -> 0 < gz_have g < 2 ^ 31 - 1 -> 0<gz_next g -> 0 <= c < 2 ^ 31 -> 0<oa -> -2^63<gz_pos g<2^63 ->
    0 <= spz < 2 ^ 64 -> 0 < p ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (spz + -64) -> rw_cells psegsAUS m (spz + -64) (saves fb ra x0 x1 x2 x3 x4 x5) ->
    nrl_geoA 64 spz lo -> nrl_fpA RNG 64 spz -> (p + 248 <= spz - 64 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    

    amem_rng (oa + gz_next g - 1) 1 ->
    (oa + gz_next g - 1 + 1 <= p \/ p + 248 <= oa + gz_next g - 1) ->
    (oa + gz_next g - 1 + 1 <= spz - 64 \/ spz <= oa + gz_next g - 1) ->
    rw_cells psegsAUS m (oa + gz_next g - 1) [C1 b0] -> rng RNG (oa + gz_next g - 1) 1 ->
    u8ro psegsAUS m (shadow_of (oa + gz_next g - 1)) [Z_to_bv 8 k] -> addr_ok (oa + gz_next g - 1) k ->
    rng RNG (shadow_of (oa + gz_next g - 1)) 1 ->
    (forall (m' : mem) (i1 u1 u2 u3 u4 u5 u6 : word),
       munch [(p, p + 4); (p + 8, p + 24); (oa + gz_next g - 1, oa + gz_next g - 1 + 1); (p+92,p+96)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo spz ->
       rw_cells psegsAUS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g+1) (gz_next g-1) (gz_pos g - 1) g))
                                pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells psegsAUS m' (oa + gz_next g - 1) [C1 (Z_to_bv 8 c)] ->
       ExecF.evtF psegsAUS RNG Q
         (MS (mkR ra (wz spz) gp tp t0 i1 t2 x0 x1 (wz c) u1 u2 u3 u4 u5 u6 a7
           x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR link (wz (spz + -64)) gp tp t0 t1 t2 (wz p) s1 (wz c) (if at_store then wz (p+8) else a1) a2
        (wz (shadow_of p)) (if at_store then wz (shadow_of p+1) else a4) (if at_store then wz (oa+gz_next g) else a5) a6 a7
        (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (if at_store then at_pc 0x408 else at_pc 0x2fc) fc None m (seg_rom psegsAUS)).
  Proof.
    intros Q RNG spz lo p c k g m pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 b0 fb
           link ra x0 x1 x2 x3 x4 x5 gp tp t0 t1 t2 s1 a1 a2 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           Hmode HAVE NEXT CR OA POS SPR P0 MI ST FR GEO FP APART (AL & SZ & RV) (FPB & FPS) Hc
           OUTR APO APF OB FOB SO AOK FSO K.
    unfold saves in FR. remember (oa + gz_next g - 1) as bb eqn:Ebb.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (bb, bb + 1); (p+92,p+96)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold shadow_of in SO, FSO |- *.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (HN1 : Z.of_nat (length [Z_to_bv 8 k]) = 1) by reflexivity.
    pose proof (GzipUngetcBufferShadowAU.separated p bb (spz-64) RV OUTR SPL) as sep.
    unfold shadow_of in sep. destruct sep as (P248 & BB0 & BB47 & SV0 & SV1 & SVP & SVO & SOP1 & SOP2 & SOP3 & SOP4).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL. 

    assert (live_before:gz_next_live g=true).
    { unfold gz_next_live,gz_rd;rewrite Hmode,Z.eqb_refl;apply Z.ltb_lt;lia. }
    rewrite live_before in Hc;cbn [pick] in Hc.
    assert (store:forall i1 u2 u6,ExecF.evtF psegsAUS RNG Q
      (MS (mkR link (wz (spz + -64)) gp tp t0 i1 t2 (wz p) s1 (wz c) (wz (p+8)) u2
        (wz SV) (wz (SV+1)) (wz (oa+gz_next g)) u6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (at_pc 0x408) fc None m (seg_rom psegsAUS))).
    { intros i1 u2 u6.
    shz_rd SZ 0. replace (SV+0) with SV in * by lia. zstep. zstep. if_false.
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep. zstep. brF_f_by Bnext ltac:(lia). clear Bnext.
    shz_rd SZ 1.
    zstep. zstep. if_false. zstep. replace (oa+gz_next g+ -1) with bb by lia. zstep. zstep. zstep.
    pose proof (u8ro_read psegsAUS _ _ _ 0 (Z_to_bv 8 k) (wa (Z.shiftr bb 3+SHB+0)) SO eq_refl ltac:(lia) eq_refl) as byte_shadow.
    replace (Z.shiftr bb 3+SHB+0) with (Z.shiftr bb 3+SHB) in byte_shadow by lia.
    destruct AOK as [->|(krange & address)].
    1: zstep;zstep;if_false.
    2: zstep;rewrite GzUngetcWalkEmptyA.sxb_smallE by lia;zstep;brF_t_by Bslow ltac:(lia);clear Bslow;
      zstep;rewrite GzUngetcWalkEmptyA.land7_modE by lia;zstep;
      brF_t_by Bpass ltac:(first [lia|rewrite !GzUngetcWalkEmptyA.signed_smallE in Bpass by lia;lia]).
    all: zstep;rewrite GzUngetcWalkEmptyA.le1_ZE;mem_after_store.
    all: do 3 zstep;vsh p 16 SV ESV;shz_rd SZ 2;zstep;zstep;if_false;do 3 zstep.
    all: brF_f_by Bpos ltac:(first [lia|rewrite !GzSkipWalkPfAU.signed_litL in Bpos by lia;lia]).
    all: zstep;zstep;if_false;zstep.
    all: do 3 zstep;vsh p 92 SV ESV;shz_rd SZ 11;zstep;zstep;if_false.
    all: do 10 zstep;release_frame FR ST spz;zstep.
    all: eapply K;[exact MU|exact WM|exact MI|exact ST| |exact OB].
    all: assert (live:gz_next_live (gz_set_past 0 (gz_set_x (gz_have g+1) (gz_next g-1) (gz_pos g-1) g))=true)
      by (unfold gz_next_live,gz_rd;change (gz_mode (gz_set_past 0 (gz_set_x _ _ _ g))) with (gz_mode g);
          rewrite Hmode,Z.eqb_refl;apply Z.ltb_lt;change (0<gz_have g+1);lia).
    all: unfold gz_cells,c4,c8;rewrite live;change (gz_mode (gz_set_past 0 (gz_set_x _ _ _ g))) with (gz_mode g);rewrite Hmode;unfold GZ_READ;
      change (gz_next (gz_set_past 0 (gz_set_x (gz_have g+1) (gz_next g-1) (gz_pos g-1) g))) with (gz_next g-1);
      replace (oa+(gz_next g-1)) with bb by lia;exact Hc. }
    destruct at_store;[apply store|].
    do 3 zstep. vsh p 8 SV ESV. shz_rd SZ 1. zstep. zstep. if_false.
    do 3 zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false.
    do 3 zstep. brF_t_by Bcursor ltac:(first [lia|Z.div_mod_to_equations;lia]). clear Bcursor.
    apply store.
Qed.
Definition insert := insertion false.
Definition store := insertion true.
End Insert.

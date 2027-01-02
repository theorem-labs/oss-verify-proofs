(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsKNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module F := GzipReadFrameA.
Module Leaf := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAS).
Definition saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 :=
  [C8 s8;C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra].

Lemma enter ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc m R lo p :
  bv_unsigned a0=p -> 0<p -> rw_cells psegsAS m (p+24) [C4 (wz GZ_READ)] -> gz_blkA m p ->
  mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
  Leaf.nrl_geoA 80 (bv_unsigned sp) lo -> Leaf.nrl_fpA R 80 (bv_unsigned sp) ->
  (p+248<=bv_unsigned sp-80 \/ bv_unsigned sp<=p) -> shbase_ok psegsAS m -> gz_fpA R p ->
  ev R (fun ms=>exists m1,
     ms=MS (mkR ra (wz (bv_unsigned sp-80)) gp tp t0 t1 t2 (wz (-1)) s1 (wz p) a1 a2 (wz GZ_READ) (wz GZ_READ)
                a5 a6 a7 s2 s3 (wz SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             fr (pc 100) fc None m1 (seg_rom psegsAS) /\
     rw_cells psegsAS m1 (bv_unsigned sp-80) (saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) /\
     stk psegsAS m1 lo (bv_unsigned sp-80) /\ mem_inv psegsAS m1 /\
     wmono psegsAS m m1 /\ munch [(bv_unsigned sp-80,bv_unsigned sp)] m m1)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             fr (pc 0) fc None m (seg_rom psegsAS)).
Proof.
  intros addr positive CM (AL & SZ & RV) MI ST GEO FP APART (GOT & SHV) (FPB & FPS).
  pose proof (F.word_rangeL a0 p addr) as PR. apply F.word_of_unsignedL in addr. subst a0.
  pose proof (F.word_rangeL sp _ eq_refl) as SPR. pose proof (F.word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(spz-80,spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold A_SHGOT,A_SHVAR in GOT,SHV.
  assert (SV1:Z.shiftr p 3 + SHB+31<=spz-80).
  { unfold amem_rng,HIGHMEM_LO,SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  assert (SVP:Z.shiftr p 3 + SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB).
  { unfold amem_rng,SHB,HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  F.gr_sv p AL SZ RV FPS. unfold HIGHMEM_LO in SPL. unfold GZ_READ in CM.
  zstep. carve_frame 80%nat ST. do 10 zstep. zstep. zstep. brF_f nonzero. clear nonzero.
  do 6 zstep. F.vsh p 24 SV ESV. F.shz_rd SZ 3. zstep. zstep. if_false.
  zstep. rewrite sx32_small by lia. do 3 zstep. if_false. apply evtF_done.
  eexists. split;[reflexivity|]. exact (conj FR (conj ST (conj MI (conj WM MU)))).
Qed.

Local Lemma sext_value value : -2^31<=value<2^31 ->
  wz (bv_swrap 32 (bv_unsigned (wz value)+0)) = wz value.
Proof.
  intros bounded. destruct (Z_lt_dec value 0) as [negative|nonnegative].
  - replace value with (- (-value)) by lia. apply SysStep.sextw_errno;lia.
  - apply SysStep.sextw_small;lia.
Qed.

Lemma leave ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 fr fc m R lo len :
  -2^31<=len<2^31 -> Leaf.nrl_geoA 80 sp lo -> Leaf.nrl_fpA R 80 sp ->
  rw_cells psegsAS m (sp-80) (saved orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8) ->
  stk psegsAS m lo (sp-80) -> mem_inv psegsAS m ->
  ev R (fun ms =>
    ms=MS (mkR orig_ra (wz sp) gp tp t0 t1 t2 orig_s0 orig_s1 (wz len) a1 a2 a3 a4 a5 a6 a7
      orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc orig_ra) fc None m (seg_rom psegsAS) /\ stk psegsAS m lo sp)
    (MS (mkR ra (wz (sp-80)) gp tp t0 t1 t2 (wz len) s1 a0 a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 412) fc None m (seg_rom psegsAS)).
Proof.
  intros positive (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR ST MI.
  unfold saved in FR. unfold HIGHMEM_LO in SPL.
  zstep. replace (Z.land len 18446744073709551615) with (bv_unsigned (wz len))
    by (rewrite MState.unsigned_lit_wrap;change 18446744073709551615 with (Z.ones 64);rewrite Z.land_ones by lia;reflexivity).
  rewrite sext_value by lia. do 11 zstep. release_frame FR ST sp. zstep.
  apply evtF_done. replace (sp-80+80) with sp by lia. split;[reflexivity|exact ST].
Qed.

Lemma finish ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 fr fc m R lo len :
  0<len<2^31 -> Leaf.nrl_geoA 80 sp lo -> Leaf.nrl_fpA R 80 sp ->
  rw_cells psegsAS m (sp-80) (saved orig_ra orig_s0 orig_s1 orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8) ->
  stk psegsAS m lo (sp-80) -> mem_inv psegsAS m ->
  ev R (fun ms =>
    ms=MS (mkR orig_ra (wz sp) gp tp t0 t1 t2 orig_s0 orig_s1 (wz len) a1 a2 a3 a4 a5 a6 a7
      orig_s2 orig_s3 orig_s4 orig_s5 orig_s6 orig_s7 orig_s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc orig_ra) fc None m (seg_rom psegsAS) /\ stk psegsAS m lo sp)
    (MS (mkR ra (wz (sp-80)) gp tp t0 t1 t2 s0 s1 (wz len) a1 a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 260) fc None m (seg_rom psegsAS)).
Proof.
  intros positive geometry fp saved_frame stack memory.
  pose proof (proj1 fp) as RIMG.
  zstep. zstep. rewrite Z.add_0_r,F.swrap32_smallL by lia. zstep. brF_t nonzero.
  eapply leave; first [eassumption|lia].
Qed.

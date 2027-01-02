(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCutsA GzUngetcWalkA GzUngetcCellsA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Return.
  Context {rc : runConstT}.
  Variables (spz lo : Z) (Q : machine_state -> Prop) (RNG : ExecF.footprint).
  Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Variables (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma epilogue m low ra0 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 :
    0 <= spz < 2^64 -> mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    rw_cells psegsAS m (spz + -192) (gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    (stk psegsAS m lo spz ->
      ExecF.evtF psegsAS RNG Q
        (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (mkR ra0 (wz (spz + -192)) gp tp t0 t1 t2 u0 u1 a0 a1 a2 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GZUA_EPI) fc None m (seg_rom psegsAS)).
  Proof.
    intros upper MI ST (space & align & high & lower & image) (image_range & stack_range) FR K.
    unfold gzua_frame0 in FR. unfold HIGHMEM_LO in lower. unfold GZUA_EPI.
    do 13 zstep. zstep. release_frame FR ST spz. zstep. apply K. exact ST.
  Qed.
End Return.
Section Diagnostic.
  Context {rc : runConstT}.
  Variables (spz lo : Z) (Q : machine_state -> Prop) (RNG : ExecF.footprint).
  Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Variables (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma error_return m low ra0 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 :
    0 <= spz < 2^64 -> mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    rw_cells psegsAS m (spz + -192) (gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    (stk psegsAS m lo spz ->
      ExecF.evtF psegsAS RNG Q
        (MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (mkR ra0 (wz (spz + -192)) gp tp t0 t1 t2 u0 u1 a0 a1 a2 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GZUA_RET_ERRROOM) fc None m (seg_rom psegsAS)).
  Proof.
    intros upper MI ST geometry foot FR K. unfold GZUA_RET_ERRROOM. do 2 zstep. eapply epilogue; eassumption.
  Qed.
End Diagnostic.

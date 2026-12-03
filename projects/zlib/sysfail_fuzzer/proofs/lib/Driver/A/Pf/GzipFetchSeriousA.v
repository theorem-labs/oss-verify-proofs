(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchGuardA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Lemma read ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 fr fc m p sp lo R err :
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAS m ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] ->
  -2^31<=err<2^31 -> err<>0 -> err<> -5 ->
  mem_inv psegsAS m -> stk psegsAS m lo sp -> nrl_geoA 208 sp lo -> nrl_fpA R 208 sp ->
  (p+248<=sp-208 \/ sp<=p) ->
  evtF psegsAS R (fun ms=>exists mf,
     ms=MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz 0) a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
     munch [(sp-208,sp)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo sp)
   (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros block fp base error again range ne0 ne5 valid free geo footprint apart.
  eapply evtF_cut;[eapply GzipFetchGuardA.enter;eassumption|].
  intros ms (junk & mf & -> & FR & MU & WM & MI & ST & AL & SZ & RV).
  assert (again':rw_cells psegsAS mf (p+76) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact again|exact MU|exact WM|cbn [disjoint_from cells_size csize];intuition lia]. }
  destruct fp as (FPB & FPS). destruct geo as (low & aligned & high & floor & img).
  destruct footprint as (RIMG & RSTK). unfold HIGHMEM_LO in floor. unfold grd_savedA in FR.
  gr_sv p AL SZ RV FPS.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) range ltac:(lia) ne5) as not_buf_error.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 range ltac:(lia) ne0) as not_ok.
  rewrite sx32_small in not_buf_error,not_ok by lia.
  zstep. rewrite not_buf_error.
  zstep. rewrite not_ok.
  do 3 zstep. vsh p 76 SV ESV. shz_rd SZ 9. do 2 zstep. if_false.
  do 2 zstep. if_true. do 3 zstep. do 13 zstep.
  zstep. release_frame FR ST sp. zstep.
  apply evtF_done. eexists. split;[reflexivity|]. exact (conj MU (conj WM (conj MI ST))).
Qed.

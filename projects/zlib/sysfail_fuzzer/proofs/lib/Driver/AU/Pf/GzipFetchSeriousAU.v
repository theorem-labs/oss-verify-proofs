(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookHeadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.

Lemma read ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 fr fc m p sp lo R err :
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  -2^31<=err<2^31 -> err<>0 -> err<> -5 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo sp -> nrl_geoA 192 sp lo -> nrl_fpA R 192 sp ->
  (p+248<=sp-192 \/ sp<=p) ->
  evtF psegsAUS R (fun ms=>exists mf v1 v2,
     ms=MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-1)) v1 v2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
     munch [(sp-192,sp)] m mf /\ wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo sp)
   (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS)).
Proof.
  intros block fp (GOT & SHV) error again er ne0 ne5 MI ST geo footprint apart.
  pose proof block as (AL & SZ & RV). destruct fp as (FPB & FPS).
  pose proof geo as (low & aligned & high & floor & img). destruct footprint as (RIMG & RSTK).
  unfold A_SHGOT,A_SHVAR in GOT,SHV.
  pose proof (munch_refl [(sp-192,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp-192)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in floor. GzipFetchLookHeadAU.shadow_address p AL SZ RV FPS.
  zstep. carve_frame 192%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 192 _ [] [88;8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR;[|reflexivity].
  cbn [mk_CB_cells app] in FR. do 13 zstep. zstep. GzipFetchLookHeadAU.addresses p AL SV ESV. zstep. if_false.
  do 7 (zstep;GzipFetchLookHeadAU.addresses p AL SV ESV). GzipReadFrameA.shz_rd SZ 15. do 2 zstep. if_false.
  do 2 zstep. rewrite sx32_small by lia.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) ne5) as n5.
  pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) ne0) as n0.
  rewrite sx32_small in n5,n0 by lia. zstep. rewrite n5. zstep. rewrite n0.
  do 3 (zstep;GzipFetchLookHeadAU.addresses p AL SV ESV). GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false.
  do 2 zstep. if_true. do 2 zstep. do 13 zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done;do 3 eexists;split;[reflexivity|exact (conj MU (conj WM (conj MI ST)))].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Lemma enter ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m p sp lo R err :
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAS m ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> -2^31<=err<2^31 ->
  mem_inv psegsAS m -> stk psegsAS m lo sp -> nrl_geoA 208 sp lo -> nrl_fpA R 208 sp ->
  (p+248<=sp-208 \/ sp<=p) ->
  evtF psegsAS R (fun ms=>exists junk mf,
     ms=MS (mkR ra (wz (sp + -208)) gp tp t0 t1 t2 (wz p) s1 (wz err) (wz (-5)) a2 a3 a4 a5 a6 a7
         s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAS.f_gz_fetch+100)) fc None mf (seg_rom psegsAS) /\
     rw_cells psegsAS mf (sp + -208) (CB 104 junk :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
     munch [(sp-208,sp)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (sp + -208) /\ gz_blkA mf p)
   (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros block fp (GOT & SHV) error range MI ST geo footprint apart.
  pose proof block as (AL & SZ & RV). destruct fp as (FPB & FPS).
  pose proof geo as (low & aligned & high & floor & img). destruct footprint as (RIMG & RSTK).
  unfold A_SHGOT,A_SHVAR in GOT,SHV.
  pose proof (munch_refl [(sp-208,sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3 + SHB + 31<=sp-208)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in floor.
  gr_sv p AL SZ RV FPS.
  zstep. carve_frame 208%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 208 _ []
    [104;8;8;8;8;8;8;8;8;8;8;8;8;8]%nat) in FR;[|reflexivity].
  cbn [mk_CB_cells app] in FR. do 13 zstep.
  do 7 zstep. vsh p 120 SV ESV. shz_rd SZ 15. do 2 zstep. if_false.
  do 2 zstep. rewrite sx32_small by lia.
  apply evtF_done. do 2 eexists. split;[reflexivity|]. split;[exact FR|].
  split;[exact MU|]. split;[exact WM|]. split;[exact MI|]. split;[exact ST|].
  eapply gz_blkA_munch;[lia| |exact block|exact MU].
  intros x below;cbn [outside];unfold HIGHMEM_LO in below;intuition lia.
Qed.

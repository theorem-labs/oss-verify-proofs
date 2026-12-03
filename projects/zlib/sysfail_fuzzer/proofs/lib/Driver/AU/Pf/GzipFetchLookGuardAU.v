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

Lemma enter ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m p sp lo R err retry :
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> -2^31<=err<2^31 ->
  rw_cells psegsAUS m (p+76) [C4 (wz retry)] -> -2^31<=retry<2^31 ->
  (err=0 \/ err= -5 \/ retry<>0) -> mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
  nrl_geoA 192 sp lo -> nrl_fpA R 192 sp -> (p+248<=sp-192 \/ sp<=p) ->
  evtF psegsAUS R (fun ms=>exists junk mf b0 b1 b2,
     ms=MS (mkR ra (wz (sp + -192)) gp tp t0 t1 t2 (wz p) s1 b0 b1 b2 a3 a4 a5 a6 a7
         s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+144)) fc None mf (seg_rom psegsAUS) /\
     rw_cells psegsAUS mf (sp + -192) (CB 88 junk :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
     munch [(sp-192,sp)] m mf /\ wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo (sp + -192) /\ gz_blkA mf p)
   (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS)).
Proof.
  intros block fp (GOT & SHV) error er again rr pass MI ST geo footprint apart.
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
  lazymatch type of MI with mem_inv _ ?mf => assert (h:gz_blkA mf p) end.
  { eapply gz_blkA_munch;[lia| |exact block|exact MU]. intros x below;cbn [outside];unfold HIGHMEM_LO in below;intuition lia. }
  destruct (Z.eq_dec err (-5)) as [->|ne5].
  - zstep. if_true. apply evtF_done;do 5 eexists;split;[reflexivity|]. exact (conj FR (conj MU (conj WM (conj MI (conj ST h))))).
  - pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err (-5) er ltac:(lia) ne5) as n5. rewrite sx32_small in n5 by lia. zstep. rewrite n5.
    destruct (Z.eq_dec err 0) as [->|ne0].
    + zstep. if_true. apply evtF_done;do 5 eexists;split;[reflexivity|]. exact (conj FR (conj MU (conj WM (conj MI (conj ST h))))).
    + pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 0 er ltac:(lia) ne0) as n0.
      pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 retry 0 rr ltac:(lia) ltac:(tauto)) as nz.
      rewrite sx32_small in n0 by lia. zstep. rewrite n0.
      do 3 (zstep;GzipFetchLookHeadAU.addresses p AL SV ESV). GzipReadFrameA.shz_rd SZ 9. do 2 zstep. if_false.
      do 2 zstep. rewrite nz. apply evtF_done;do 5 eexists;split;[reflexivity|]. exact (conj FR (conj MU (conj WM (conj MI (conj ST h))))).
Qed.

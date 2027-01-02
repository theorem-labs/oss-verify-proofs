(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipReadFrameAU.

Lemma gz_read_exit_walkA :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_midA m RNG SP lo (CB 136 j :: grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' s1 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9'
                       s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAUS)
         /\ stk psegsAUS m lo SP)
      (MS (mkR ra (Z_to_bv 64 (SP + -240)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_read + 1116)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold grd_savedA in FR.
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. split; [reflexivity | exact ST].
Qed.

Lemma gz_read_entry_zero_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
    grd_fr_preA sp m RNG lo ->
    evtF psegsAUS RNG
      (fun ms' => exists (j : list byte) (m' : mem),
         ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -240)) gp tp t0 t1 t2 s0 (Z_to_bv 64 0) a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6
                       a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrAUS.f_gz_read + 1116)) fc None m' (seg_rom psegsAUS)
         /\ munch [(bv_unsigned sp - 240, bv_unsigned sp)] m m'
         /\ grd_st_postA m m' (bv_unsigned sp) lo (CB 136 j :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_read) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m RNG lo (MI & ST & GEO & FP).
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(spz - 240, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 240%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 240 _ [] [136; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. if_true.
  zstep. zstep.
  apply evtF_done. unfold grd_st_postA, grd_savedA.
  do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzWKitAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS.
Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Lemma save ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m R lo :
  grd_fr_preA sp m R lo ->
  evtF img R (fun last=>exists j mf,
    last=MS (mkR ra (wz (bv_unsigned sp-240)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (pc 56) fc None mf (seg_rom img) /\ munch [(bv_unsigned sp-240,bv_unsigned sp)] m mf /\
    grd_st_postA m mf (bv_unsigned sp) lo (CB 136 j::grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros (MI & ST & GEO & FP).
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
  apply evtF_done. unfold grd_st_postA,grd_savedA. do 2 eexists;split;[reflexivity|].
  exact (conj MU (conj FR (conj MI (conj ST WM)))).
Qed.

Definition branch (skip:Z):=if skip=?0 then 136 else 124.
Lemma choose p n skip top lo R m ra gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=32768 -> 0<=skip<2^63 -> 0<p<2^47 ->
  gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top -> shbase_ok img m ->
  rw_cells img m (p+112) [C8 (wz skip)] ->
  evtF img R (fun last=>exists b1,
     last=MS (mkR ra (wz q) gp tp t0 t1 t2 (wz p) s1 (wz (if skip=?0 then skip else p)) b1 (wz n)
       a3 a4 a5 a6 a7 (wz 0) (wz n) s4 s5 s6 (wz SHB) s8 s9 s10 a1 t3 t4 t5 t6)
       fr (pc (branch skip)) fc None m (seg_rom img))
    (MS (mkR ra (wz q) gp tp t0 t1 t2 s0 s1 (wz p) a1 (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (pc 56) fc None m (seg_rom img)).
Proof.
  intros q width sk addr (AL & SZ & RV) (FPB & FPS) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) shadow skipped.
  destruct shadow as (SHG & SHV). unfold A_SHGOT,A_SHVAR in SHG,SHV. unfold q,HIGHMEM_LO in *. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. let H:=fresh "length_nonzero" in brF_f H;clear H. do 2 zstep. rewrite (GzipReadFrameA.land7_al8L p ltac:(lia) AL).
  zstep. if_false. do 7 zstep. GzWKitAU.vsh p 112 SV ESV. GzWKitAU.shz_rd SZ 14.
  do 2 zstep. if_false. do 3 zstep.
  destruct (Z.eqb_spec skip 0) as [->|nonzero].
  - if_true. unfold branch. apply evtF_done;eexists;reflexivity.
  - let H:=fresh "seek_nonzero" in brF_f H;clear H. zstep. unfold branch. rewrite (proj2 (Z.eqb_neq skip 0) nonzero).
    apply evtF_done;eexists;reflexivity.
Qed.

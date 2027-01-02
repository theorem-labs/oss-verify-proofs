(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module ByteRead := GzRdOpsKNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzipReadWrapperStatusAU.
Module Gr := GzWKitAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Local Notation frame_size := 144 (only parsing).
Local Notation io_page := 817108 (only parsing).
Local Notation io_shadow_addr := 2148267988 (only parsing).

Ltac read_status p SV ESV SZ :=
  do 6 zstep; Gr.vsh p 24 SV ESV; Gr.shz_rd SZ 3; zstep; zstep; if_false;
  do 4 zstep; if_false;
  do 3 zstep; Gr.vsh p 120 SV ESV; Gr.shz_rd SZ 15; do 2 zstep; if_false;
  zstep; rewrite sx32_small by lia; zstep; zstep; zstep.

Ltac read_have p SV ESV SZ :=
  do 2 zstep;Gr.vsh p 76 SV ESV;Gr.shz_rd SZ 9;do 2 zstep;if_false;do 2 zstep;if_false;
  do 2 zstep;replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia);Gr.shz_rd SZ 0;
  do 2 zstep;if_false;zstep;rewrite sx32_small by lia;zstep.

Ltac terminate_one SD FR ST top :=
  change (io_page+SHB) with io_shadow_addr;
  let shadow:=fresh "io_shadow" in
    pose proof (u8ro_read psegsAUS _ _ _ 0 (Z_to_bv 8 0) (wa io_shadow_addr) SD eq_refl ltac:(lia) ltac:(f_equal;lia)) as shadow;
  do 2 zstep;if_false;do 16 zstep;release_frame FR ST top;zstep.

Lemma one ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc (m:mem) (R:footprint) p lo err have old :
  bv_unsigned a0=p -> AddrAUS.img_hi<=p -> gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfAU.nrl_fpA R frame_size (bv_unsigned sp) ->
  p+248<=bv_unsigned sp-frame_size -> mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
  rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] -> rw_cells psegsAUS m (p+120) [C4 (wz err)] ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m (p+112) [C8 (wz 0)] -> -2^31<=err<2^31 -> 0<=have<2^31 ->
  (err=0 \/ err=(-5) \/ 0<have) -> rw_cells psegsAUS m io [C1 old] ->
  u8ro psegsAUS m (shadow_of io) [Z_to_bv 8 0] -> rng R (shadow_of io) 1 ->
  evtF psegsAUS R (fun ms=>exists mx, ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz io) (wz 0) (wz (-5)) a3
      a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
    rw_cells psegsAUS mx io [C1 (Z_to_bv 8 0)] /\ munch [(bv_unsigned sp-frame_size,bv_unsigned sp);(io,io+1)] m mx /\
    mem_inv psegsAUS mx /\ stk psegsAUS mx lo (bv_unsigned sp) /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros Ha above (AL & SZ & RV) (FPB & FPS) (GOT & SHV) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK)
    APART MI ST MD ER HU AG SK err32 have32 accepted DST SD RF.
  pose proof (ByteRead.word_of_unsignedA a0 p Ha) as A0. subst a0.
  pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  pose proof (munch_refl [(spz-frame_size,spz);(io,io+1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=spz-frame_size)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in SPL. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  assert (ios:0<io /\ io+1<=AddrAUS.img_hi /\ shadow_of io+1<=HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  unfold ShadowA.A_SHGOT,ShadowA.A_SHVAR in GOT,SHV.
  change (shadow_of io) with io_shadow_addr in SD,RF,ios.
  zstep. carve_frame 144%nat ST. do 13 zstep.
  do 3 zstep. brF_f nonnull;clear nonnull. do 2 zstep. if_false. zstep. if_false. zstep.
  replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact (eq_sym AL)).
  zstep. if_false. zstep.
  read_status p SV ESV SZ.
  destruct (Z.eq_dec err (-5)) as [->|other];
    [if_true|rewrite (GzipReadWrapperStatusAU.distinct err (-5)) by lia;cbv iota;zstep;
     destruct (Z.eq_dec err 0) as [->|serious];
      [if_true|rewrite (GzipReadWrapperStatusAU.distinct err 0) by lia;cbv iota;
       read_have p SV ESV SZ;rewrite (GzipReadWrapperStatusAU.distinct have 0) by lia;cbv iota]].
  all: do 2 zstep;Gr.vsh p 76 SV ESV;Gr.shz_rd SZ 9;do 2 zstep;if_false.
  all: do 2 zstep;if_true.
  all: do 3 zstep;Gr.vsh p 112 SV ESV;Gr.shz_rd SZ 14;do 2 zstep;if_false.
  all: do 2 zstep;if_true.
  all: do 4 zstep;if_true.

  all: do 2 zstep;terminate_one SD FR ST spz;apply evtF_done;eexists;split;[reflexivity|].
  all: try rewrite <-Espz;exact (conj DST (conj MU (conj MI (conj ST WM)))).
Qed.

 
Lemma serious ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc (m:mem) (R:footprint) p lo err :
  bv_unsigned a0=p -> AddrAUS.img_hi<=p -> 0<bv_signed a2 -> gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfAU.nrl_fpA R frame_size (bv_unsigned sp) ->
  p+248<=bv_unsigned sp-frame_size -> mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
  rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] -> rw_cells psegsAUS m (p+120) [C4 (wz err)] ->
  rw_cells psegsAUS m p [C4 (wz 0)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  -2^31<=err<2^31 -> err<>0 -> err<> -5 ->
  evtF psegsAUS R (fun ms=>exists b1 b2 b3 b4 mx,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) b1 b2 b3 b4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
    munch [(bv_unsigned sp-frame_size,bv_unsigned sp)] m mx /\ mem_inv psegsAUS mx /\
    stk psegsAUS mx lo (bv_unsigned sp) /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros Ha above positive (AL & SZ & RV) (FPB & FPS) (GOT & SHV) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK)
    APART MI ST MD ER HU AG err32 error buferr.
  pose proof (ByteRead.word_of_unsignedA a0 p Ha) as A0. subst a0.
  pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  pose proof (munch_refl [(spz-frame_size,spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=spz-frame_size)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in SPL. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  unfold ShadowA.A_SHGOT,ShadowA.A_SHVAR in GOT,SHV.
  zstep. carve_frame 144%nat ST. do 13 zstep.
  do 3 zstep. brF_f nonnull;clear nonnull. do 2 zstep. if_false. zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0.
  rewrite (proj2 (Z.ltb_lt 0 (bv_signed a2)) positive);cbn [negb]. zstep.
  replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact (eq_sym AL)).
  zstep. if_false. zstep.
  read_status p SV ESV SZ.
  rewrite (GzipReadWrapperStatusAU.distinct err (-5)) by lia;cbv iota;zstep.
  rewrite (GzipReadWrapperStatusAU.distinct err 0) by lia;cbv iota.
  read_have p SV ESV SZ. if_true.
  do 16 zstep. release_frame FR ST spz. zstep. apply evtF_done.
  do 5 eexists;split;[reflexivity|]. try rewrite <-Espz;exact (conj MU (conj MI (conj ST WM))).
Qed.

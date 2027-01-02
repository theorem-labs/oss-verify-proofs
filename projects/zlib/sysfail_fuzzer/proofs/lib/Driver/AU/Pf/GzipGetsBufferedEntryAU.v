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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWKitAU GzipReadFieldsAU GzipReadWrapperStatusAU GzipGetsOneWalkAU.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
Local Notation frame_size := 144 (only parsing).

Definition slots junk (p:Z) len status :=
  [CB 8 junk; C8 (wz status); C8 (wz len); C8 (wz io); C8 (wz SHB)].

Definition loop_state p len ra sp gp tp t0 t1 t2 s7 s8 s10 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR ra sp gp tp t0 t1 t2 (wz (len-1)) (wz (shadow_of p+2)) (wz io) (wz len) (wz (-5)) a3 a4 a5 a6 a7
      (wz p) (wz (p+8)) (wz (p+16)) (wz io) (wz SHB) s7 s8 (wz (shadow_of p)) s10 (wz (shadow_of p+1)) t3 t4 t5 t6)
    fr (wz (AddrAUS.f_gzgets+380)) fc None m (seg_rom psegsAUS).

Theorem enter ra sp gp tp t0 t1 t2 s0 s1 a0 len a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc (m:mem) (R:footprint) p lo err have :
  let SP:=bv_unsigned sp in let regs:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  bv_unsigned a0=p -> AddrAUS.img_hi<=p -> gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  GzRdOpsNrLeafPfAU.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfAU.nrl_fpA R frame_size (bv_unsigned sp) ->
  p+248<=bv_unsigned sp-frame_size -> mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) ->
  rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] -> rw_cells psegsAUS m (p+120) [C4 (wz err)] ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m (p+112) [C8 (wz 0)] -> -2^31<=err<2^31 -> 0<=have<2^31 -> (err=0 \/ err= -5 \/ 0<have) -> 1<len<=32768 ->
  evtF psegsAUS R (fun ms=>exists mx junk,
    ms=loop_state p len ra (wz (SP + -144)) gp tp t0 t1 t2 s7 s8 s10 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx /\
    rw_cells psegsAUS mx (SP + -144) (slots junk p len 3++regs) /\
    munch [(SP-frame_size,SP)] m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (SP + -144) /\ wmono psegsAUS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP regs Ha above (AL & SZ & RV) (FPB & FPS) (GOT & SHV) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK)
    APART MI ST MD ER HU AG SK err32 have32 allowed width.
  unfold SP in *;clear SP. unfold regs;clear regs.
  pose proof (ByteRead.word_of_unsignedA a0 p Ha) as A0. subst a0.
  pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  pose proof (munch_refl [(spz-frame_size,spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=spz-frame_size)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in SPL. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT,SHV.
  zstep. carve_frame 144%nat ST. do 13 zstep.
  do 3 zstep. brF_f nonnull;clear nonnull. do 2 zstep. if_false. zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0.
  rewrite Gr.signed_smallL by lia. rewrite (proj2 (Z.ltb_lt 0 len) ltac:(lia));cbn [negb]. zstep.
  replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact (eq_sym AL)).
  zstep. if_false. zstep.
  GzipGetsOneWalkAU.read_status p SV ESV SZ.
  destruct (Z.eq_dec err (-5)) as [->|other];
    [if_true|rewrite (GzipReadWrapperStatusAU.distinct err (-5)) by lia;cbv iota;zstep;
     destruct (Z.eq_dec err 0) as [->|serious];
      [if_true|rewrite (GzipReadWrapperStatusAU.distinct err 0) by lia;cbv iota;
       GzipGetsOneWalkAU.read_have p SV ESV SZ;rewrite (GzipReadWrapperStatusAU.distinct have 0) by (intuition lia);cbv iota]].
  all: do 2 zstep;GzWKitAU.vsh p 76 SV ESV;GzWKitAU.shz_rd SZ 9;do 2 zstep;if_false.
  all: do 2 zstep;if_true.
  all: do 3 zstep;GzWKitAU.vsh p 112 SV ESV;GzWKitAU.shz_rd SZ 14;do 2 zstep;if_false.
  all: do 2 zstep;if_true.
  all: do 2 zstep;rewrite Gr.swrap32_smallL by lia;do 2 zstep;brF_f nonempty;clear nonempty.
  all: do 7 zstep;replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia).
  all: do 3 zstep;GzWKitAU.vsh p 8 SV ESV;do 2 zstep;GzWKitAU.vsh p 16 SV ESV;zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
  all: unfold slots;try rewrite <-Espz;exact (conj FR (conj MU (conj MI (conj ST WM)))).
Qed.

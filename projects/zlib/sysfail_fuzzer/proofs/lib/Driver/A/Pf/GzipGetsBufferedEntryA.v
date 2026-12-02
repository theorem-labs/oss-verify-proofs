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

Module ByteRead := GzRdOpsKNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadWrapperStatusA GzipGetsOneWalkA.
Module Gr := GzipReadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAS.d_sc_io.
Local Notation frame_size := 176 (only parsing).

Definition slots junk p len status :=
  [CB 32 junk; C8 (wz (shadow_of p+15)); C8 (wz status); C8 (wz len); C8 (wz io); C8 (wz SHB)].

Definition setup_state offset p ra sp gp tp t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s7 s8 s9 s10 r11 t3 t4 t5 t6 fr fc m :=
  MS (mkR ra sp gp tp t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz (p+8)) (wz (p+16)) s5 (wz (p+112)) s7 s8 s9 s10 r11 t3 t4 t5 t6)
    fr (wz (AddrAS.f_gzgets+offset)) fc None m (seg_rom psegsAS).

Definition branch_state sk p len ra sp gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  setup_state (if sk=?0 then 796 else 312) p ra sp gp tp t0 t1 t2 (wz SHB) (wz (p+120))
    (wz sk) (wz 0) (wz len) (wz io) (wz (-5)) a5 a6 a7 s5 s7 s8 s9 s10 (wz (shadow_of p+14))
    t3 t4 t5 t6 fr fc m.

Definition loop_state := Eval cbv beta iota delta [branch_state setup_state Z.eqb] in branch_state 0.

Lemma nonzero64 value : 0<=value<2^63 -> value<>0 -> bv_eqb (wz value) (wz 0)=false.
Proof. intros bounds different. unfold bv_eqb;apply Z.eqb_neq;rewrite !unsigned_lit by lia;lia. Qed.

Theorem enter_with_skip sk (skip_range:0<=sk<2^63) ra sp gp tp t0 t1 t2 s0 s1 a0 len a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc (m:mem) (R:footprint) p lo err have :
  let SP:=bv_unsigned sp in let regs:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  bv_unsigned a0=p -> AddrAS.img_hi<=p -> gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAS m ->
  GzRdOpsNrLeafPfA.nrl_geoA frame_size (bv_unsigned sp) lo -> GzRdOpsNrLeafPfA.nrl_fpA R frame_size (bv_unsigned sp) ->
  p+248<=bv_unsigned sp-frame_size -> mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
  rw_cells psegsAS m (p+24) [C4 (wz GZ_READ)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+112) [C8 (wz sk)] -> -2^31<=err<2^31 -> 0<=have<2^31 -> (err=0 \/ err= -5 \/ 0<have) -> 1<=len<=32768 ->
  evtF psegsAS R (fun ms=>exists mx junk,
    ms=branch_state sk p len ra (wz (SP + -176)) gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc mx /\
    rw_cells psegsAS mx (SP + -176) (slots junk p len (p+120)++regs) /\
    munch [(SP-frame_size,SP)] m mx /\ mem_inv psegsAS mx /\ stk psegsAS mx lo (SP + -176) /\ wmono psegsAS m mx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS)).
Proof.
  intros SP regs Ha above (AL & SZ & RV) (FPB & FPS) (GOT & SHV) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK)
    APART MI ST MD ER HU AG SK err32 have32 allowed width.
  unfold SP in *;clear SP. unfold regs;clear regs.
  pose proof (ByteRead.word_of_unsignedA a0 p Ha) as A0. subst a0.
  pose proof (ByteRead.word_rangeA sp _ eq_refl) as SPR. pose proof (ByteRead.word_of_unsignedA sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  pose proof (munch_refl [(spz-frame_size,spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=spz-frame_size)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in SPL. Gr.gr_sv p AL SZ RV FPS.
  unfold ShadowA.A_SHGOT,ShadowA.A_SHVAR in GOT,SHV.
  zstep. carve_frame 176%nat ST. do 13 zstep.
  do 3 zstep. brF_f nonnull;clear nonnull. zstep. if_false. zstep. unfold bv_lts. change (bv_signed (wz 0)) with 0.
  rewrite Gr.signed_smallL by lia. rewrite (proj2 (Z.ltb_lt 0 len) ltac:(lia));cbn [negb]. zstep.
  GzipGetsOneWalkA.read_status p SV ESV SZ.
  destruct (Z.eq_dec err (-5)) as [->|other];
    [if_true|rewrite (GzipReadWrapperStatusA.distinct err (-5)) by lia;cbv iota;zstep;
     destruct (Z.eq_dec err 0) as [->|serious];
      [if_true|rewrite (GzipReadWrapperStatusA.distinct err 0) by lia;cbv iota;
       GzipGetsOneWalkA.read_have p SV ESV SZ;rewrite (GzipReadWrapperStatusA.distinct have 0) by (intuition lia);cbv iota]].
  all: do 2 zstep;Gr.vsh p 76 SV ESV;Gr.shz_rd SZ 9;do 2 zstep;if_false.
  all: do 4 zstep;if_true.
  all: do 6 zstep;Gr.vsh p 112 SV ESV;Gr.shz_rd SZ 14;do 2 zstep;if_false.
  all: do 4 zstep;destruct (Z.eq_dec sk 0) as [->|pending];
    [if_true;unfold branch_state;rewrite Z.eqb_refl|rewrite (nonzero64 sk skip_range pending);cbv iota;
     unfold branch_state;rewrite (proj2 (Z.eqb_neq sk 0) pending)].
  all: unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
  all: unfold slots;try rewrite <-Espz;exact (conj FR (conj MU (conj MI (conj ST WM)))).
Qed.

Definition enter := enter_with_skip 0 ltac:(lia).

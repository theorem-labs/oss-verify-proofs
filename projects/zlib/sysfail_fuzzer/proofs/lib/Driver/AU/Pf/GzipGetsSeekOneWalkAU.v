(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSeekHeadAU GzRdOpsNrLeafPfAU GzipGetsOneWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAUS.f_gzgets+304)).
Module W := GzipGetsSeekHeadAU.

Local Notation io := AddrAUS.d_sc_io.

Lemma finish_at link R m p top lo gp tp junk old ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc :
  GzRdOpsNrLeafPfAU.nrl_geoA 144 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 144 top ->
  rw_cells psegsAUS m (top-144) ([CB 40 junk]++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAUS m io [C1 old] -> u8ro psegsAUS m (shadow_of io) [Z_to_bv 8 0] -> rng R (shadow_of io) 1 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  evtF psegsAUS R (fun ms=>exists final,ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) (wz 0) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    rw_cells psegsAUS final io [C1 (Z_to_bv 8 0)] /\ munch [(io,io+1);(top-144,top)] m final /\
    wmono psegsAUS m final /\ mem_inv psegsAUS final /\ stk psegsAUS final lo top)
    (MS (W.returned_regs p top link gp tp t0 t1 t2 1 0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gzgets+312)) fc None m (seg_rom psegsAUS)).
Proof.
  intros (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) FR DST SD RF MI ST.
  pose proof (munch_refl [(io,io+1);(top-144,top)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (ios:0<io /\ io+1<=AddrAUS.img_hi /\ shadow_of io+1<=HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  change (shadow_of io) with 2148267988 in SD,RF,ios. unfold HIGHMEM_LO in SPL.
  unfold W.returned_regs,GzipReadFrameA.grd_savedA in *;cbn [app] in FR.
  do 4 zstep;if_true. do 2 zstep;GzipGetsOneWalkAU.terminate_one SD FR ST top.
  replace (top-144+144) with top by ring. apply evtF_done;eexists;split;[reflexivity|].
  exact (conj DST (conj MU (conj WM (conj MI ST)))).
Qed.

Theorem run R m p top lo gp tp junk old ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc :
  GzRdOpsNrLeafPfAU.nrl_geoA 144 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 144 top ->
  rw_cells psegsAUS m (top-144) ([CB 40 junk]++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells psegsAUS m io [C1 old] -> u8ro psegsAUS m (shadow_of io) [Z_to_bv 8 0] -> rng R (shadow_of io) 1 ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  evtF psegsAUS R (fun ms=>exists final,ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz io) (wz 0) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    rw_cells psegsAUS final io [C1 (Z_to_bv 8 0)] /\ munch [(io,io+1);(top-144,top)] m final /\
    wmono psegsAUS m final /\ mem_inv psegsAUS final /\ stk psegsAUS final lo top)
    (MS (W.returned_regs p top back gp tp t0 t1 t2 1 0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6)
      fr back fc None m (seg_rom psegsAUS)).
Proof.
  intros geometry area cells byte shadow tracked valid stack.
  unfold W.returned_regs;do 2 zstep;if_false.
  eapply finish_at;first [exact geometry|exact area|exact cells|exact byte|exact shadow|exact tracked|exact valid|exact stack].
Qed.

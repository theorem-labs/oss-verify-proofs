(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc disp := (wz (AddrAUS.f_gzgets+disp)).

Definition loop_regs p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 :=
  mkR link (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16))) a0 a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) dest s6 s7 s8 (wz (shadow_of p)) s10 (wz (shadow_of (p+8))) t3 t4 t5 t6.

Lemma call_empty R m p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rw_cells psegsAUS m p [C4 (wz 0)] ->
  evtF psegsAUS R (fun ms=>ms=MS
    (loop_regs p top (pc 404) gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 (wz 0) left t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS))
    (MS (loop_regs p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc 380) fc None m (seg_rom psegsAUS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV. unfold loop_regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep.
  unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.



Lemma search_ready (after_file:bool) start0 R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left
    t3 t4 t5 t6 fr fc have cursor :
  0<have<2^31 -> 0<left<=32768 -> gz_blkA m p -> gz_fpA R p ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m p [C4 (wz have)] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  let n:=Z.min have left in
  evtF psegsAUS R (fun ms=>ms=MS
    (loop_regs p top (pc 476) gp tp t0 t1 t2 (wz cursor) (wz 10) (wz n) a3 a4 a5 a6 a7 dest s6 s7 (wz cursor)
      (wz n) left t3 t4 t5 t6)
    fr (wz AddrAUS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAUS))
    (MS (loop_regs p top link gp tp t0 t1 t2 start0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc (if after_file then 404 else 380)) fc None m (seg_rom psegsAUS)).
Proof.
  intros have_ok room (AL & SZ & RV) (FPB & FPS) RIMG HV NX n. unfold loop_regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  GzipReadFieldsAU.first_shadow SZ SV. destruct after_file;zstep;zstep;if_false;zstep;rewrite sx32_small by lia.
  1: zstep;zstep;destruct (bv_eqb start0 (wz (-1))) eqn:status;try rewrite status;cbn.
  all: zstep;first [brF_t nonempty;clear nonempty|brF_f nonempty;clear nonempty].
  all: unfold n;destruct (Z_lt_dec have left) as [short|full];
    [rewrite Z.min_l by lia;zstep;brF_t shorter;clear shorter|rewrite Z.min_r by lia;zstep;brF_f shorter;clear shorter;zstep].
  all: GzWKitAU.vsh p 8 SV ESV;GzWKitAU.shz_rd SZ 1;zstep;zstep;if_false;zstep;zstep;zstep;Gr.zx32_id;do 3 zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.

Definition filled := search_ready true (wz 0).
Definition occupied := search_ready false.

Lemma file_eof R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left
    t3 t4 t5 t6 fr fc old :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m p [C4 (wz 0)] -> rw_cells psegsAUS m (p+92) [C4 old] ->
  rng R (top-144) 144 -> rw_cells psegsAUS m (top-144+32) [C8 (wz SHB)] -> mem_inv psegsAUS m ->
  evtF psegsAUS R (fun ms=>exists final,
    ms=MS (loop_regs p top link gp tp t0 t1 t2 (wz (p+92)) (wz 1) (wz SHB) a3 a4 a5 a6 a7
      dest s6 s7 s8 (wz 0) left t3 t4 t5 t6) fr (pc 728) fc None final (seg_rom psegsAUS) /\
    rw_cells psegsAUS final (p+92) [C4 (wz 1)] /\ munch [(p+92,p+96)] m final /\
    wmono psegsAUS m final /\ mem_inv psegsAUS final)
    (MS (loop_regs p top link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
      dest s6 s7 s8 s10 left t3 t4 t5 t6) fr (pc 404) fc None m (seg_rom psegsAUS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV PAST RSTK BASE MI.
  pose proof (munch_refl [(p+92,p+96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold loop_regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false. do 3 zstep. brF_f success;clear success. zstep. if_false. zstep.
  do 4 zstep. GzWKitAU.vsh p 92 SV ESV. GzWKitAU.shz_rd SZ 11. zstep. zstep. if_false. do 2 zstep.
  unfold id in ESV;subst SV;apply evtF_done;eexists;split;[reflexivity|]. exact (conj PAST (conj MU (conj WM MI))).
Qed.

Lemma failed_empty R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rw_cells psegsAUS m p [C4 (wz 0)] ->
  evtF psegsAUS R (fun ms=>ms=MS
    (loop_regs p top link gp tp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 dest s6 s7 s8 (wz 0) left t3 t4 t5 t6)
    fr (pc 728) fc None m (seg_rom psegsAUS))
    (MS (loop_regs p top link gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc 404) fc None m (seg_rom psegsAUS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV. unfold loop_regs. GzipReadFieldsAU.gr_sv p AL SZ RV FPS. GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false. do 3 zstep. if_true. zstep. if_true.
  unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.

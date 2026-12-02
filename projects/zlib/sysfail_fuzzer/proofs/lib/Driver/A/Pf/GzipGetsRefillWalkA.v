(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc disp := (wz (AddrAS.f_gzgets+disp)).

Definition loop_regs p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 :=
  mkR link (wz (top-176)) gp tp t0 t1 t2 (wz (shadow_of (p+16))) (wz (shadow_of (p+8))) a0 a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) dest s6 s7 s8 (wz (shadow_of p)) s10 (wz left) t3 t4 t5 t6.

Lemma call_empty R m p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rw_cells psegsAS m p [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>ms=MS
    (loop_regs p top (pc 884) gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 (wz 0) left t3 t4 t5 t6)
    fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS))
    (MS (loop_regs p top ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc 860) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV. unfold loop_regs. Gr.gr_sv p AL SZ RV FPS. Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep.
  unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.



Lemma search_ready (after_file:bool) start0 R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left
    t3 t4 t5 t6 fr fc have cursor :
  0<have<2^31 -> 0<left<=32768 -> gz_blkA m p -> gz_fpA R p ->
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  let n:=Z.min have left in
  evtF psegsAS R (fun ms=>ms=MS
    (loop_regs p top (pc 956) gp tp t0 t1 t2 (wz cursor) (wz 10) (wz n) a3 a4 a5 a6 a7 dest s6 s7 (wz cursor)
      (wz n) left t3 t4 t5 t6)
    fr (wz AddrAS.f___interceptor_trampoline_memchr) fc None m (seg_rom psegsAS))
    (MS (loop_regs p top link gp tp t0 t1 t2 start0 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc (if after_file then 884 else 860)) fc None m (seg_rom psegsAS)).
Proof.
  intros have_ok room (AL & SZ & RV) (FPB & FPS) RIMG HV NX n. unfold loop_regs. Gr.gr_sv p AL SZ RV FPS.
  Gr.shz_rd0 SZ SV. destruct after_file;zstep;zstep;if_false;zstep;rewrite sx32_small by lia.
  1: zstep;zstep;destruct (bv_eqb start0 (wz (-1))) eqn:status;try rewrite status;cbn.
  all: zstep;first [brF_t nonempty;clear nonempty|brF_f nonempty;clear nonempty].
  all: unfold n;destruct (Z_lt_dec have left) as [short|full];
    [rewrite Z.min_l by lia;zstep;brF_t shorter;clear shorter|rewrite Z.min_r by lia;zstep;brF_f shorter;clear shorter;zstep].
  all: Gr.vsh p 8 SV ESV;Gr.shz_rd SZ 1;zstep;zstep;if_false;zstep;zstep;zstep;Gr.zx32_id;do 3 zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.

Definition filled := search_ready true (wz 0).
Definition occupied := search_ready false.

Lemma file_eof R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left
    t3 t4 t5 t6 fr fc old :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+92) [C4 old] ->
  rng R (top-176) 176 -> rw_cells psegsAS m (top-176+64) [C8 (wz SHB)] -> mem_inv psegsAS m ->
  evtF psegsAS R (fun ms=>exists final,
    ms=MS (loop_regs p top link gp tp t0 t1 t2 (wz (p+92)) (wz 1) (wz SHB) a3 a4 a5 a6 a7
      dest s6 s7 s8 (wz 0) left t3 t4 t5 t6) fr (pc 1148) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final (p+92) [C4 (wz 1)] /\ munch [(p+92,p+96)] m final /\
    wmono psegsAS m final /\ mem_inv psegsAS final)
    (MS (loop_regs p top link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
      dest s6 s7 s8 s10 left t3 t4 t5 t6) fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV PAST RSTK BASE MI.
  pose proof (munch_refl [(p+92,p+96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold loop_regs. Gr.gr_sv p AL SZ RV FPS. Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false. do 3 zstep. brF_f success;clear success. zstep. if_false. zstep.
  do 4 zstep. Gr.vsh p 92 SV ESV. Gr.shz_rd SZ 11. zstep. zstep. if_false. do 2 zstep.
  unfold id in ESV;subst SV;apply evtF_done;eexists;split;[reflexivity|]. exact (conj PAST (conj MU (conj WM MI))).
Qed.

Lemma failed_empty R m p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6 fr fc :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rw_cells psegsAS m p [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>ms=MS
    (loop_regs p top link gp tp t0 t1 t2 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 dest s6 s7 s8 (wz 0) left t3 t4 t5 t6)
    fr (pc 1148) fc None m (seg_rom psegsAS))
    (MS (loop_regs p top link gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 dest s6 s7 s8 s10 left t3 t4 t5 t6)
      fr (pc 884) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG HV. unfold loop_regs. Gr.gr_sv p AL SZ RV FPS. Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false. do 3 zstep. if_true. zstep. if_true.
  unfold id in ESV;subst SV;apply evtF_done;reflexivity.
Qed.

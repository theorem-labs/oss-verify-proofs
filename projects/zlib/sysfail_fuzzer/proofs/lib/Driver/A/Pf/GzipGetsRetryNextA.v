(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsOneWalkA GzipGetsBufferedEntryA GzipGetsRefillStartA
  GzipGetsRefillWalkA GzipGetsSkipBufferA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module E := GzipGetsBufferedEntryA.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation writes := GzipGetsSkipBufferA.writes.
Local Notation pc k := (wz (AddrAS.f_gzgets+k)).
Local Notation sh := shadow_of.

Lemma after_clear R m p top lo sk n junk scratch link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ra :
  let sp:=top + -176 in let regs:=Gr.grd_savedA v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 ra in
  0<=sk<2^63 -> gz_blkA m p -> gz_fpA R p ->
  GzRdOpsNrLeafPfA.nrl_geoA 176 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 top ->
  p+248<=sp -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m (p+112) [C8 (wz sk)] ->
  rw_cells psegsAS m sp ([CB 48 junk;C8(wz n);C8(wz io);CB 8 scratch]++regs) ->
  evtF psegsAS R (fun ms=>exists mx short,
    ms=E.setup_state (if sk=?0 then 796 else 312) p link (wz sp) gp tp t0 t1 t2 (wz SHB) (wz (p+120))
      (wz sk) a1 a2 a3 a4 a5 a6 a7 s5 s7 s8 s9 s10 (wz (sh p+14)) t3 t4 t5 t6 fr fc mx /\
    rw_cells psegsAS mx sp (E.slots short p n (p+120)++regs) /\
    munch [(top-176,top)] m mx /\ wmono psegsAS m mx /\ mem_inv psegsAS mx /\ stk psegsAS mx lo sp)
    (MS (mkR link (wz sp) gp tp t0 t1 t2 (wz SHB) (wz (p+120)) a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz (sh p+15)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 264) fc None m (seg_rom psegsAS)).
Proof.
  intros sp regs amount (AL & SZ & RV) (FPB & FPS) (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) APART MI ST SK FR.
  pose proof (munch_refl [(top-176,top)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=sp)
    by (unfold sp,amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO in *. Gr.gr_sv p AL SZ RV FPS.
  pose proof (rw_cells_split_CB psegsAS m _ [] 48 junk _ [32;8;8]%nat FR ltac:(reflexivity)) as arranged.
  cbn [mk_CB_cells app] in arranged;clear FR;rename arranged into FR.
  do 6 zstep. Gr.vsh p 112 SV ESV. Gr.shz_rd SZ 14. do 2 zstep. if_false.
  do 4 zstep. destruct (Z.eq_dec sk 0) as [->|pending];
    [if_true;rewrite Z.eqb_refl|rewrite (E.nonzero64 sk amount pending);cbv iota;rewrite (proj2 (Z.eqb_neq sk 0) pending)].
  all: unfold id in ESV;subst SV;apply evtF_done;do 2 eexists;split;[reflexivity|].
  all: unfold E.slots;exact (conj FR (conj MU (conj WM (conj MI ST)))).
Qed.

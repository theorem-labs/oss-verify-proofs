(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsBufferedEntryA GzipGetsRefillWalkA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module Gr := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.

Module E := GzipGetsBufferedEntryA.
Module W := GzipGetsRefillWalkA.

Theorem header_at r0 r1 a0 a1 a2 a3 a4 r11 R m SP lo p len junk caller_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2
    s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=SP + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 caller_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 SP lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 SP ->
  p+248<=SP-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) -> 1<len<=32768 ->
  evtF psegsAS R (fun ms=>exists mx,
    ms=MS (W.loop_regs p SP ra gp tp t0 t1 t2 (wz 3) (wz SHB) (wz io) a3 a4 a5 a6 a7
        (wz io) (wz (p+112)) s7 s8 s10 (len-1) t3 t4 t5 t6)
      fr (wz (AddrAS.f_gzgets+860)) fc None mx (seg_rom psegsAS) /\
    rw_cells psegsAS mx sp (E.slots junk p len 3++regs) /\ munch [(SP-176,SP)] m mx /\
    mem_inv psegsAS mx /\ stk psegsAS mx lo sp /\ wmono psegsAS m mx)
    (E.setup_state 796 p ra (wz sp) gp tp t0 t1 t2 r0 r1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s7 s8 s9 s10 r11 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp regs (AL & SZ & RV) (FPB & FPS) (LO & aligned & ceiling & floor & img) (RIMG & RSTK)
    APART MI ST FR width.
  pose proof (munch_refl [(SP-176,SP)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (SV1:Z.shiftr p 3+SHB+31<=SP-176)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  unfold HIGHMEM_LO in floor. Gr.gr_sv p AL SZ RV FPS. unfold E.setup_state,E.slots in *. unfold regs,Gr.grd_savedA in FR. cbn [app] in FR.
  unfold sp in *;clear sp.
  zstep. zstep. rewrite Gr.swrap32_smallL by lia. zstep. zstep. zstep. brF_f left0;clear left0.
  zstep. zstep. rewrite Gr.land7_al8L by (first [exact AL|unfold amem_rng in RV;lia]).
  zstep. zstep. zstep. zstep.
  replace (Z.shiftr p 3+SHB) with SV by (unfold id in ESV;lia).
  zstep. zstep. zstep. Gr.vsh p 8 SV ESV. zstep. Gr.vsh p 16 SV ESV.
  zstep. unfold id in ESV;subst SV;apply evtF_done;eexists;split;[|exact (conj FR (conj MU (conj MI (conj ST WM))))].
  unfold W.loop_regs.
  replace (shadow_of (p+16)) with (shadow_of p+2) by
    (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  replace (shadow_of (p+8)) with (shadow_of p+1) by
    (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  reflexivity.
Qed.

Theorem header R m SP lo p len junk caller_ra c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ra gp tp t0 t1 t2
    s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let sp:=SP + -176 in let regs:=Gr.grd_savedA c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 caller_ra in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 176 SP lo -> GzRdOpsNrLeafPfA.nrl_fpA R 176 SP ->
  p+248<=SP-176 -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (E.slots junk p len (p+120)++regs) -> 1<len<=32768 ->
  evtF psegsAS R (fun ms=>exists mx,
    ms=MS (W.loop_regs p SP ra gp tp t0 t1 t2 (wz 3) (wz SHB) (wz io) (wz io) (wz (-5)) a5 a6 a7
        (wz io) (wz (p+112)) s7 s8 s10 (len-1) t3 t4 t5 t6)
      fr (wz (AddrAS.f_gzgets+860)) fc None mx (seg_rom psegsAS) /\
    rw_cells psegsAS mx sp (E.slots junk p len 3++regs) /\ munch [(SP-176,SP)] m mx /\
    mem_inv psegsAS mx /\ stk psegsAS mx lo sp /\ wmono psegsAS m mx)
    (E.loop_state p len ra (wz sp) gp tp t0 t1 t2 s5 s7 s8 s9 s10 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof. apply header_at. Qed.

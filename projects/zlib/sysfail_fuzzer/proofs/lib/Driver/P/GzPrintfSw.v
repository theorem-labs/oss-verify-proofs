(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS GzVacateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS StdioFiles GzVprintfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzPrintfSw.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Definition GZPRINTF_STACK_S : Z := 64 + GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S.

   
  Definition gzprintf_stmtS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B A : Z) (fmt : list Z) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z) (canary : word),
      bv_unsigned a0 = p -> 0 < p -> a1 = Z_to_bv 64 A ->
      gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZPRINTF_STACK_S
        (GzVprintfS.GZVPRINTF_TICKS_S) m st d LB LBL ra sp tp fc lo B ->
       
      bytes_at psegsS m A (F_fmt_fp_lib.zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      Printf_model2.pass1_ok2 fmt = true ->
      65536 <= A -> A + Prelim.zlength fmt <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.STATIC_SPLIT ->
      (forall i, 0 <= i < Prelim.zlength fmt -> seg_rom psegsS (Mem.wa (A + i)) <> None) ->
      (forall x, A <= x < A + Prelim.zlength fmt -> ~ gzfp (Lof d LBL) p g x) ->
       
      (forall x, bv_unsigned sp - 48 <= x < bv_unsigned sp -> ~ gz_xsys SYS_B sched_fp tp x) ->
       
      GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m (Lof d LBL) p g (LB ++ LBL) sp tp [a2; a3; a4; a5; a6; a7] args ->
      Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
      gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX ->
      Printf_ref2s.star_args_ok fmt args ->
      Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) args ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StdioFiles.ssp_cells m canary ->
      str_out GzVprintfS.STALL_A (Prelim.zlength STALL_MSG + 1) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzvprintf_x hk g (concat ps) r) d) st
        (GzVprintfS.gzv_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep gz_rhinv
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)).
End GzPrintfSw.

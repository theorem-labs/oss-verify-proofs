(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame ArmStmtS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzCloseS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition KILL_STACK_S : Z := 16384.





Section KillS.
  Context {rc : runConstT}.

  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.


  Definition kill_postPS (KF : DS -> DS -> Prop) (F : actxS) (LA : list block) (pv : Z) (c : vmc) (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ MemInvSc librep hp F (snd r) s' m' c /\ presS F (fun a => a < bv_unsigned sp) m m' /\ presAS LA pv m m'
      /\ (forall a, bv_unsigned sp <= a < 2^64 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ KF dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegsS m (wa a) <> None -> wview psegsS m' (wa a) <> None).


  Definition kill_stmtPS (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS))
      (pv : Z) (F : actxS) (i : N) (d : DS) : Prop :=
    forall (s : PState)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list block),
      sactx_ok F -> MemInvSKc librep hp F i pv d s m c LA LBL -> dinv d ->
      ac_lo F + kst <= bv_unsigned sp <= ac_sp F -> bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      implM psegsS (act (hclr i d)) s (kill_postPS KF F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegsS)).


  Definition kill_stmtS (pv : Z) (F : actxS) (i : N) (d : DS) : Prop :=
    match h_p (nthN i (d_h d) h_empty) with
    | Some (ZO_def z ds) => kill_stmtPS S_DEFLATE_END KILL_STACK_S kill_frame (zkill_def z ds) pv F i d
    | Some (ZO_inf z st) => kill_stmtPS S_INFLATE_END KILL_STACK_S kill_frame (zkill_inf z st) pv F i d
    | Some (ZO_gz g) => kill_stmtPS S_GZCLOSE GZCLOSE_STACK_S kill_frame_gz (zkill_gz g) pv F i d
    | _ => True
    end.


  Definition KILL_S_stmt : Prop := forall F d i pv, kill_stmtS pv F i d.
End KillS.

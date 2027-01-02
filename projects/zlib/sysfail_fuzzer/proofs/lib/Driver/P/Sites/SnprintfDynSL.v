(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import snprintf_c_proof_r2 SnprintfDynS.
Import ListNotations.
Open Scope Z_scope.



Definition snprintf_dyn_stmtSL : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A n : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> 0 < n < 2^31 -> a2 = Z_to_bv 64 A ->
    rw_cells psegsS m D [CB (Z.to_nat n) junk] ->
    fmt_static A fmt = true ->
    bytes_at psegsS m q (u64s stw) ->
    args_dyn m D n lo q ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsS m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsS m -> frm0 fc ->
    (q + 8 * zlength stw <= D \/ D + n <= lo) -> (D + n <= 2^47) ->
    (GLOBALS_TOP <= D \/ (0 < D /\ D + n <= AddrPS.img_lo)) -> (q <= 2^47) ->
    evt psegsS (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegsS)).

 
Definition SNPRINTF_DYNL : Prop := snprintf_dyn_stmtSL.

 
Lemma snprintf_dyn_stmtSL_weaken : snprintf_dyn_stmtSL -> snprintf_dyn_stmtS.
Proof.
  intros H. unfold snprintf_dyn_stmtS. intros until canary. cbv zeta. intros.
  unfold snprintf_dyn_stmtSL in H. cbv zeta in H.
  eapply H; try eassumption. left; assumption.
Qed.

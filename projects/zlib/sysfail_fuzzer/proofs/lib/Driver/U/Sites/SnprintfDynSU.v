(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
Import ListNotations.
Open Scope Z_scope.



Definition str_dyn (m : mem) (a : Z) (s : list Z) : Prop :=
  0 < a /\ a + zlength s + 1 + str_pad a s <= 2^47
  /\ Forall (fun c => 0 < c < 256) s
  /\ GzLocaleP.STRSLACK_OK psegsUS m a (zb s).

 
Definition str_dyn_fp (a : Z) (s : list Z) (x : Z) : Prop := a <= x < a + zlength s + 1 + str_pad a s.

 
Definition arg_dyn (m : mem) (D n lo q : Z) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => str_dyn m (bv_unsigned w) s
              /\ (forall x, str_dyn_fp (bv_unsigned w) s x -> ~ (D <= x < D + n) /\ ~ (lo <= x < q))
  | _ => arg_static w a
  end.
Fixpoint args_dyn (m : mem) (D n lo q : Z) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_dyn m D n lo q w a /\ args_dyn m D n lo q slots' args'
                  end
  end.

 
Definition snprintf_dyn_stmtSU : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A n : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> 0 < n < 2^31 -> a2 = Z_to_bv 64 A ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] ->
    fmt_static A fmt = true ->
    bytes_at psegsUS m q (u64s stw) ->
    args_dyn m D n lo q ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (q + 8 * zlength stw <= D \/ D + n <= lo) -> (D + n <= 2^47) ->
    (GLOBALS_TOP <= D) -> (q <= 2^47) ->
    evt psegsUS (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegsUS)).

 
Definition SNPRINTF_DYN_U : Prop := snprintf_dyn_stmtSU.

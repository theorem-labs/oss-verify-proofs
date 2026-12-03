(* SPDX-License-Identifier: MIT *)
(**            (          ): main's four formatted diagnostics at the r2 UBSan build's format addresses (twin of
    D17b/DP/Pf/F_diag_r2). [F_printf_iface.diag_args] / [fprintf_diag_stmt] name [Common/PrintfL/Printf_fmts.A_FMT_usage],
    [A_FMT_cannot_open], [A_FMT_read_error] and [A_FMT_too_big]: the format addresses of an older build of the driver. In
    the r2 build, main loads its four formats from the entries of the address table AddrU ([a_main_2], [a_main_8],
    [a_main_5], [a_main_6]; BYTECMP: main is equal to the 17b build up to these addresses). This file states the same two
    definitions with those four addresses; everything else is the text of [F_printf_iface] (section Emit). The statement
    is proved in D17b/DU/Pf/F_fprintf ([fprintf_diag_proof_r2]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** the r2 format addresses (AddrU's .rodata entries of main) *)
Definition A_FMT_usage_r2 : Z := AddrU.a_main_2.         (* "usage: %s INPUT\n" *)
Definition A_FMT_cannot_open_r2 : Z := AddrU.a_main_8.   (* "cli: cannot open %s\n" *)
Definition A_FMT_read_error_r2 : Z := AddrU.a_main_5.    (* "cli: read error on %s\n" *)
Definition A_FMT_too_big_r2 : Z := AddrU.a_main_6.       (* "cli: input >= %u bytes, refused\n" *)

Section EmitR2.
  Context {St : Type}.

  (** [F_printf_iface.diag_args] with the r2 format addresses *)
  Definition diag_args_r2 (d : diag_msg) (m : mem) (fmtp argw : word) (lo sp : Z) : Prop :=
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => A_FMT_usage_r2 | DCannotOpen _ => A_FMT_cannot_open_r2 | _ => A_FMT_read_error_r2 end)
        /\ exists slack : list byte,
             bytes_at psegs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (GLOBALS_TOP <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)
    | DTooBig => fmtp = Z_to_bv 64 A_FMT_too_big_r2 /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.

  (** [F_printf_iface.fprintf_diag_stmt] over [diag_args_r2] *)
  Definition fprintf_diag_stmt_r2 : Prop :=
    forall (d : diag_msg)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      fwritex_stderr_stmt -> stdio_write_flush_stmt ->
      stderr_wfile m ->
      a0 = Z_to_bv 64 RSTDERR -> diag_args_r2 d m a1 a2 lo (bv_unsigned sp) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      implM psegs (s_diag (St:=St) d) st
            (fprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_fprintf) fc None m (seg_rom psegs)).
End EmitR2.

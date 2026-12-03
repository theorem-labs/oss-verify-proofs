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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SNPRINTF : Z := AddrUS.f_snprintf.

 
 
 
Definition SNP_FRAME : Z := 80.
Definition SNP_DEPTH : Z := 5936.         

Definition snprintf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte) (m' : word -> option byte),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegsUS m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) junk'].

 
 
 
Definition fmt_static (A : Z) (fmt : list Z) : bool :=
  ro_bytes_b psegsUS A (zb fmt) && (65536 <=? A) && (A + zlength fmt <=? STATIC_SPLIT)
  && forallb (fun c => (0 <=? c) && (c <? 256)) fmt && pass1_ok fmt.

 
Definition str_pad (a : Z) (s : list Z) : Z := (- (a + zlength s + 1)) mod 8.

Definition str_static (a : Z) (s : list Z) : bool :=
  match image_bytes psegsUS (a + zlength s + 1) (Z.to_nat (str_pad a s)) with
  | Some slack => ro_bytes_b psegsUS a (zb s ++ Z_to_bv 8 0 :: slack)
                && forallb (fun c => (0 <? c) && (c <? 256)) s && (65536 <=? a) && (a + zlength s + 1 + str_pad a s <=? STATIC_SPLIT)
  | None => false
  end.

 
Definition arg_static (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => str_static (bv_unsigned w) s = true
  | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PA_g _ => False
  end.
Fixpoint args_static (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_static w a /\ args_static slots' args'
                  end
  end.

 
Definition VSN_N : Z := 240.

 
 
 
Definition snprintf_c_proof_r2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
         (D A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A ->
    rw_cells psegsUS m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    bytes_at psegsUS m q (u64s stw) ->
    args_static ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (q + 8 * zlength stw <= D) -> (D + VSN_N <= 2^47) ->
    evt psegsUS (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegsUS)).

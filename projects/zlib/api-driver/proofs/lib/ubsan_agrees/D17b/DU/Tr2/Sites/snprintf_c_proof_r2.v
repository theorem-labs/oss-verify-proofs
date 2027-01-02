(*                                 (moved by     at         was sites/DU_snprintf_c_proof_r2.v md5         ): SITE STATEMENT
   snprintf_c_proof_r2, UBSan twin (         , module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.snprintf_c_proof_r2)
   (RULING R3) = the 11-15 UBSan lemma snprintf_c_proof,
                                                                        (statement snprintf_c_stmt :128; its vocabulary:
   Pf_iface.v fmt_static :39, str_pad / str_static / arg_static / args_static :44-72, VSN_N :99; F_snprintf.v SNP_FRAME /
   SNP_DEPTH / snprintf_post :65-80; F_snfile.v SNPRINTF :51), carried to r2          UBSAN (pin                     ,
   lps         ). Text taken from the plain-tactic sources w2 D17b/DU/Pf/Pf_iface.v :37-70, :125, :160-177 and
   D17b/DU/Pf/F_snprintf.v :69-86; each block md5-equal to the package's after the replay-line filter.
   r2 changes: none but the address table (SNPRINTF = AddrU.f_snprintf, STATIC_SPLIT = AddrU.seg1_lo, GLOBALS_TOP =
   AddrU.img_hi of the r2 UBSan AddrU). Same layout and names as the plain twin                            
   (             ); use it as a Section hypothesis [snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt] (R3.2).
   Imports: only modules BUILT in w2.
   Caller on r2 UBSan: target_run+0x2bec (summary line, segment U_S10_SRE; return target_run+0x2bf0).
   Owner of the proof (       ):        (printf, fwrite, strlen; UBSan twin of its layer). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** F_snfile.v :51 *)
Definition SNPRINTF : Z := AddrU.f_snprintf.

(* ================================================================= *)
(** ** F_snprintf.v :65-80 *)
(* ================================================================= *)
Definition SNP_FRAME : Z := 80.
Definition SNP_DEPTH : Z := 5936.        (* 80 + DP/Pf/F_vsnprintf.VSN_DEPTH *)

Definition snprintf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte) (m' : word -> option byte),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) junk'].

(* ================================================================= *)
(** ** Pf_iface.v :39-72 static (read-only image) format and %s strings *)
(* ================================================================= *)
Definition fmt_static (A : Z) (fmt : list Z) : bool :=
  ro_bytes_b psegs A (zb fmt) && (65536 <=? A) && (A + zlength fmt <=? STATIC_SPLIT)
  && forallb (fun c => (0 <=? c) && (c <? 256)) fmt && pass1_ok fmt.

(** the alignment slack [strnlen]/[memchr] may read past the NUL: up to the next multiple of 8 *)
Definition str_pad (a : Z) (s : list Z) : Z := (- (a + zlength s + 1)) mod 8.

Definition str_static (a : Z) (s : list Z) : bool :=
  match image_bytes psegs (a + zlength s + 1) (Z.to_nat (str_pad a s)) with
  | Some slack => ro_bytes_b psegs a (zb s ++ Z_to_bv 8 0 :: slack)
                && forallb (fun c => (0 <? c) && (c <? 256)) s && (65536 <=? a) && (a + zlength s + 1 + str_pad a s <=? STATIC_SPLIT)
  | None => false
  end.

(** the variadic arguments as the spine supplies them: [slots] = the 8-byte va cells in order *)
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

(** Pf_iface.v :99 *)
Definition VSN_N : Z := 240.

(* ================================================================= *)
(** ** Pf_iface.v :128 snprintf(line, 240, fmt, a3, a4, a5, a6, a7, stack words ...) as target_run's summary issues it *)
(* ================================================================= *)
Definition snprintf_c_proof_r2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
         (D A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A ->
    rw_cells psegs m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    bytes_at psegs m q (u64s stw) ->
    args_static ([a3; a4; a5; a6; a7] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    (q + 8 * zlength stw <= D) -> (D + VSN_N <= 2^47) ->
    evt psegs (snprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 SNPRINTF) fc None m (seg_rom psegs)).

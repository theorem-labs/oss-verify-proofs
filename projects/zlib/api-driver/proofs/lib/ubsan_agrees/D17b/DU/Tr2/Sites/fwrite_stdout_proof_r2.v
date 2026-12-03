(*                                 (moved by     at         was sites/DU_fwrite_stdout_proof_r2.v md5         ): SITE STATEMENT
   fwrite_stdout_proof_r2, UBSan twin (         , module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.fwrite_stdout_proof_r2)
   (RULING R3) = the 11-15 UBSan lemma fwrite_stdout_proof,
                                                                             (statement fwrite_stdout_stmt, its vocabulary
   PFWRITE / FWRITE_SO_DEPTH / fwrite_stdout_post in D17b/DU/F_fwrite_so.v :41, :43, :48, :63), carried to r2 fa6ddf48 UBSAN
   (pin                     , lps         ). Text taken from w2 D17b/DU/F_fwrite_so.v :41-81 (file md5-equal to the
   package's, 23954bd8). The section binders St get_so set_so become explicit binders of the statement.
   r2 changes: none but the address table (PFWRITE = AddrU.f_fwrite_unlocked of the r2 UBSan AddrU; in the r2 UBSan pin fwrite
   and fwrite_unlocked are one symbol address, size 0xb8:                 ). Same layout and names as the plain twin
   sites/fwrite_stdout_proof_r2.v (             ); use it as a Section hypothesis
   [fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt] (R3.2). Imports: only modules BUILT in w2.
   Caller on r2 UBSan: target_run+0x2c10 (summary line, segment U_S10_SRE; return target_run+0x2c14).
   Owner of the proof (       ):        (printf, fwrite, strlen; UBSan twin of its layer). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** F_fwrite_so.v :41, :43 *)
Definition PFWRITE : Z := AddrU.f_fwrite_unlocked.           (* musl fwrite *)
(** stack below fwrite's entry sp: its own frame 64 + __fwritex's OUT_DEPTH (64 + f->write -> __stdio_write -> writev) *)
Definition FWRITE_SO_DEPTH : Z := 64 + OUT_DEPTH.

Section FwriteStdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  (** F_fwrite_so.v :48 *)
  Definition fwrite_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (n : Z) (lo : Z) (canary : word) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.

  (** F_fwrite_so.v :63 [fwrite(src, 1, n, stdout)] at [PFWRITE] with a0 = src (n bytes anywhere outside the stack-below-sp and
      outside the stdout FILE and its buffer), a1 = 1, a2 = n (1 <= n < 2^31), a3 = __stdout_FILE; the stdout FILE in either
      state (StdioFiles.stdout_file). Events and state change = Spec/Stdio.stdout_fwritex s; returns n. *)
  Definition fwrite_stdout_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (lo : Z) (canary : word) (s : list Z),
      (forall st' so, get_so (set_so so st') = so) -> (forall st' so so', set_so so' (set_so so st') = set_so so' st') ->
      towrite_stmt ->
      stdout_file m (get_so st) ->
      bytes_at psegs m (bv_unsigned a0) (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
      a1 = Z_to_bv 64 1 -> a2 = Z_to_bv 64 (zlength s) -> a3 = Z_to_bv 64 RSTDOUT ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FWRITE_SO_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> (bv_unsigned a0 + zlength s <= 2^47) ->      (* writev's access_ok *)
      (bv_unsigned a0 + zlength s <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength s <= RSTDOUT \/ RSTDOUT + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength s <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= bv_unsigned a0) ->
      ssp_cells m canary -> mem_inv psegs m ->
      implM psegs (stdout_fwritex get_so set_so s : M St unit) st
            (fwrite_stdout_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (zlength s) lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 PFWRITE) fc None m (seg_rom psegs)).
End FwriteStdout.

(** the 11-15 theorem's shape: [Theorem fwrite_stdout_proof {St} get_so set_so : fwrite_stdout_stmt get_so set_so] *)
Definition fwrite_stdout_proof_r2_stmt : Prop :=
  forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St), @fwrite_stdout_stmt St get_so set_so.

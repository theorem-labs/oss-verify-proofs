(*                                ; R3 site statement fwrite_stdout_proof_r2. 11-15                                        (lemma fwrite_stdout_proof {St} get_so set_so : fwrite_stdout_stmt get_so set_so), statement and the definitions it names copied unchanged from                             (PFWRITE = AddrP.f_fwrite_unlocked, FWRITE_SO_DEPTH, fwrite_stdout_post, fwrite_stdout_stmt).
   Carried to r2: the r2 image through D17b/DP/AddrP + DPImg of w2 (on r2 the symbols fwrite and fwrite_unlocked name the same code). Nothing stronger than the 11-15 text. Only modules BUILT in w2 are imported. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition PFWRITE : Z := AddrP.f_fwrite_unlocked.           (* musl fwrite *)
(** stack below fwrite's entry sp: its own frame 64 + __fwritex's OUT_DEPTH (64 + f->write -> __stdio_write -> writev) *)
Definition FWRITE_SO_DEPTH : Z := 64 + OUT_DEPTH.

Section FwriteStdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition fwrite_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (n : Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.

  (** [fwrite(src, 1, n, stdout)] at [PFWRITE] with a0 = src (n bytes anywhere outside the stack-below-sp and outside the
      stdout FILE and its buffer), a1 = 1, a2 = n (1 <= n < 2^31), a3 = __stdout_FILE; the stdout FILE in either state
      (StdioFiles.stdout_file). Events and state change = Spec/Stdio.stdout_fwritex s; returns n. *)
  Definition fwrite_stdout_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word) (s : list Z),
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

(** the site: the 11-15 lemma [fwrite_stdout_proof] (F_fwrite_so_proof.v:32) on r2, its implicit St made explicit *)
Definition fwrite_stdout_proof_r2_stmt : Prop :=
  forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St), fwrite_stdout_stmt get_so set_so.

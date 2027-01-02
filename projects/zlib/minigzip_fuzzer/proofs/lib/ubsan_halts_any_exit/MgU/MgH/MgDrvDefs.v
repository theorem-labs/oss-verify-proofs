(** * MgH.MgDrvDefs — minigzip S2 seam (       , 2026-11-03): the adapter's target_run, stated against minigzip's
    harness contract.  The twin of GzD/DrvGzDefs (              's, moved to minigzip's image by        ) with:
    - the harness call's contract [fuzz_one_mg_stmt]: MgTop's [top_ok] at the bridges' instance (MgAll's
      [top_all]): the stacks, [gm_strerrorW], LLVMFuzzerTestOneInput at 0x16d48;
    - the model [mg_run] =             's MgP/MgProg [run_mg] (GzioHarness.target_run over mg_fuzz_one) at [gr_opsMg vsnprintf], with the adapter's line [emit_out]
      (DrvGzDefs' text, copied: DrvGzDefs imports GzH/HarnessPro, gzio's, not built in this tree);
    - [rtarget_run_mg_stmt]: DrvGzDefs' [rtarget_run_gz_stmt] over that model, at a harness stack budget [MGS],
      with what minigzip's harness contract needs of the caller's memory beyond gzio's (r1, 19:1xZ): stderr as
      [stderr_wfileE] (for [stderr_wfile0]), the open-file list empty ([ofl_cells m 0]), the main thread's tid cell
      and the locale pointer ([tid_cell], [loc_cell]).  In the post (r2), the driver's preserved bytes leave out
      the open-file list head ([OFL_IV]: the harness's fopen / fclose rewrite it), which is 0 again ([ofl_cells]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit_cb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgDrvDefs.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

(** U6 (       ): the model side stays PLAIN (       's IMPL_U_STMT is stated at the plain model constants), so the
    adapter's stdout line is the plain MgH/MgDrvDefs' [emit_model_mg] / [emit_out_mg], not a copy. *)
Notation emit_model_mg := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgDrvDefs.emit_model_mg.
Notation emit_out_mg := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgDrvDefs.emit_out_mg.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section Mg.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.
Variable strerror : Z -> list Z.
(** The harness's stack budget (below the adapter's frame). *)
Variable MGS : Z.

(** The adapter's target_run over the payload, with config byte [cfg] (P/Prog's [run]'s arguments). *)
Definition mg_run (cfg : Z) (payload : list Z) : M GSt Z := run_mg gops gfuel strerror emit_out_mg cfg payload.

(** The stack target_run needs: its frame and the harness's. *)
Definition RTARGET_RUN_STACK_MG : Z := 80 + MGS.

(** P/Driver_iface's [rtarget_run_post] over [GSt] (DrvGzDefs' [rtarget_run_gz_post], word for word). *)
Definition rtarget_run_mg_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : GSt) (LB : list block) (B lo : Z) (m : mem)
    (r : Z) (s' : GSt) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ 0 <= r <= 2
    /\ mem_inv usegs m' /\ frm0 fc' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' B
    /\ (exists LK, RHEAP (gs_p s') (LK ++ LB) m')
    /\ lx_statics m' /\ zl_statics m' /\ stderr_wfile m' /\ ssp_cells m' rr_guard
    /\ stdout_file m' (ps_so (gs_p s'))
    /\ adp_cells ATX1 m'
    /\ lx_pres LB (bv_unsigned sp) (DRVW ++ OFL_IV) m m' /\ ofl_cells m' 0.

(** DrvGzDefs' [rtarget_run_gz_stmt] over [mg_run]. *)
Definition rtarget_run_mg_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : GSt) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP (gs_p s) LB m -> In (p, A, cap) LB ->
  bytes_at usegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfileE m -> ssp_cells m rr_guard ->
  ofl_cells m 0 -> tid_cell m -> loc_cell m ->
  stdout_file m (ps_so (gs_p s)) -> xcb_cells m ->
  rdrv_statics m -> rw_cells usegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^62 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK_MG ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  gfd_ok s ->
  bv_unsigned sp <= 2 ^ 47 ->
  implM usegs (mg_run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_mg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom usegs)).

End Mg.
End WithCeiling0.

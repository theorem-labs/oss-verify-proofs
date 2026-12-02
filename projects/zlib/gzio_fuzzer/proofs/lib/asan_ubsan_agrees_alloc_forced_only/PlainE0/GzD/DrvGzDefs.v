(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Layout Exit Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Exit_cb Zc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The adapter's line on stdout: printf's pieces of "%d\n" for 0 and -1 (no other result is printed). *)
Definition emit_model (l : list Z) : M PState unit :=
  if list_eq_dec Z.eq_dec l [48; 10] then stdout_vprintf ps_so set_so_ps pieces_emit_0
  else if list_eq_dec Z.eq_dec l [45; 49; 10] then stdout_vprintf ps_so set_so_ps pieces_emit_m1
  else munr.

Definition emit_out (l : list Z) : M GSt unit := lift (emit_model l).

(** The harness's record: the adapter's line, and unlinkat and stack cells. *)
Definition ghops : h_ops (M GSt) := hzops emit_out.

Section Gz.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzM/MLib *)
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
(** The harness's stack budget ([HarnessTop]'s [GZ_STACK]). *)
Variable GZS : Z.

Definition ggops : gz_ops (M GSt) gptr DS IS :=
  gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end.

(** The adapter's target_run over the payload, with config byte [cfg] (P/Prog's [run]'s arguments). *)
Definition gz_run (cfg : Z) (payload : list Z) : M GSt Z := target_run_p ggops ghops gfuel payload [cfg].

(** GzH/HarnessTop's [fuzz_one_ok] at the instance. *)
Definition fuzz_one_gz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gcl) (s : GSt) (lo : Z) (d : list Z) (Data : Z),
  genv c s m [] sp tp lo ->
  lo + GZS + 131072 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at psegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> gclient c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 31 ->
  implM psegs (fuzz_one_p ggops ghops gfuel d) s
    (hpost genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz harness_entry) fc None m (seg_rom psegs)).

(** The stack target_run needs: its frame and the harness's. *)
Definition RTARGET_RUN_STACK_GZ : Z := 80 + GZS + 131072.

(** P/Driver_iface's [rtarget_run_post] over [GSt]. *)
Definition rtarget_run_gz_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : GSt) (LB : list block) (B lo : Z) (m : mem)
    (r : Z) (s' : GSt) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ 0 <= r <= 2
    /\ mem_inv psegs m' /\ frm0 fc' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' B
    /\ (exists LK, RHEAP (gs_p s') (LK ++ LB) m')
    /\ lx_statics m' /\ zl_statics m' /\ stderr_wfile m' /\ ssp_cells m' rr_guard
    /\ stdout_file m' (ps_so (gs_p s'))
    /\ adp_cells ATX1 m'
    /\ rdrv_pres LB (bv_unsigned sp) m m'.

(** P/Zc_iface's [rtarget_run_stmtC] over [GSt] for [gz_run], from a state whose ghost has its fd facts
    ([GzSt.gfd_ok], which the harness's [genv] asks). *)
Definition rtarget_run_gz_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : GSt) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP (gs_p s) LB m -> In (p, A, cap) LB ->
  bytes_at psegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so (gs_p s)) -> xcb_cells m ->
  rdrv_statics m -> rw_cells psegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^62 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK_GZ ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  gfd_ok s ->
  implM psegs (gz_run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_gz_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom psegs)).

End Gz.
End WithCeiling0.

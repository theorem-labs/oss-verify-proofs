                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Str_tac.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Exit Startup Printf_stdio_iface Zlib_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Str_tac.Layout OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Exit OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Startup OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Printf_stdio_iface OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Zlib_iface.
Import ListNotations.
Import ITree.Exc.

Module Zh_iface.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Str_tac.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Exit Printf_wfile Zlib_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Str_tac.Layout OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Exit OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Printf_wfile OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Zlib_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.

(* [comment removed for export] *)
Definition zh_statics (m : mem) (D : Z) (d : list Z) : Prop :=
  rw_cells psegs m ZH_STATICS [C8 (wz (zlength d)); C8 (wz D)].

Definition rtest_deflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl : Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(C, C + cl); LXW_STDERR] fc'
    /\ u8arr psegs m' C (to_bytes r) /\ zlength r = cl.

Definition rtest_deflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D C cl : Z) (d : list Z) (cp : bptr) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  zh_statics m D d -> payload_ok m LB D d -> 1 <= zlength d <= ZH_MAX ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes (zrepeat 0 cl)) -> cl = z_bound za (zlength d) ->
  (D + zlength d <= C \/ C + cl <= D) ->                     (* [comment removed for export] *)
  lo <= bv_unsigned sp - ZH_TEST_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz cl ->
  implM psegs (test_deflate lops za (norm8 d) cl) s
        (rtest_deflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZH_TEST_DEFLATE) fc None m (seg_rom psegs)).

Definition rtest_inflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U size : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [(U, U + size); LXW_STDERR] fc'
    /\ (length LK <= 2)%nat.

Definition rtest_inflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D C cl U size : Z) (d comprc : list Z) (cp up : bptr) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  zh_statics m D d -> payload_ok m LB D d -> 1 <= zlength d <= ZH_MAX -> size = zlength d ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl -> cl = z_bound za (zlength d) ->
  In (up, U, size) LB -> u8arr psegs m U (to_bytes (zrepeat 0 size)) -> cp <> up ->
  (D + zlength d <= U \/ U + size <= D) ->                   (* [comment removed for export] *)
  lo <= bv_unsigned sp - ZH_TEST_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz cl -> a2 = wz U -> a3 = wz size ->
  implM psegs (test_inflate lops za (norm8 d) comprc size cl) s
        (rtest_inflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U size lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZH_TEST_INFLATE) fc None m (seg_rom psegs)).
End WithCeiling0.
End Zh_iface.

Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RMAIN : Z := 0x15948.
Definition RTARGET_ALLOC_INIT : Z := 0x15c0c.   (* [comment removed for export] *)
Definition RTARGET_ALLOC_COUNT : Z := 0x15c10.  (* [comment removed for export] *)
Definition RTARGET_RUN : Z := 0x15c18.
Definition REMIT_PRINTF : Z := 0x15da0.
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition RGOT_LLVMINIT : Z := 0x290c0. (* [comment removed for export] *)
Definition REMPTY : Z := LX_EMPTY.       (* [comment removed for export] *)

(* [comment removed for export] *)
Definition RTARGET_RUN_STACK : Z := 80 + LX_FUZZ_STACK.

(* [comment removed for export] *)
Definition ceil_ok (sp0 : word) : Prop := alloc_ceiling <= bv_unsigned sp0 - 8388608.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition DRVW : list (Z * Z) :=
  [LXW_ZH; LXW_STDERR; (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (RINIT_FLAG, RINIT_FLAG + 5); (RATX_FIN, RATX_FIN + 296)].   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition rdrv_pres (LB : list block) (SP : Z) (m m' : mem) : Prop := lx_pres LB SP DRVW m m'.

Lemma rdrv_pres_refl : forall LB SP m, rdrv_pres LB SP m m.
Proof. intros; apply lx_pres_refl. Qed.

Lemma rdrv_pres_trans : forall LB SP m1 m2 m3, rdrv_pres LB SP m1 m2 -> rdrv_pres LB SP m2 m3 -> rdrv_pres LB SP m1 m3.
Proof. intros LB SP m1 m2 m3; apply lx_pres_trans. Qed.

Lemma rdrv_pres_of_lx : forall LB SP m m', lx_pres LB SP [LXW_ZH; LXW_STDERR] m m' -> rdrv_pres LB SP m m'.
Proof. intros LB SP m m' H. eapply lx_pres_weaken; [exact H| lia| auto|]. intros a Ha. cbn in Ha |- *. tauto. Qed.

Lemma rdrv_pres_of_heap : forall LB SP m m', rheap_pres LB SP m m' -> rdrv_pres LB SP m m'.
Proof. intros LB SP m m' H. apply lx_pres_of_heap_pres. exact H. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rtarget_run_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (B lo : Z) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ 0 <= r <= 2
    /\ mem_inv psegs m' /\ frm0 fc' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' B
    /\ (exists LK, RHEAP s' (LK ++ LB) m')          (* [comment removed for export] *)
    /\ lx_statics m' /\ zl_statics m' /\ stderr_wfile m' /\ ssp_cells m' rr_guard
    /\ stdout_file m' (ps_so s')
    /\ adp_cells ATX1 m'                     (* [comment removed for export] *)
    /\ rdrv_pres LB (bv_unsigned sp) m m'.

Definition rtarget_run_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at psegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) ->
  rdrv_statics m -> rw_cells psegs m RGOT_LLVMINIT [C8 (wz 0)] ->          (* [comment removed for export] *)
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM psegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom psegs)).

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition rmain_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp0 argv envp ->
    
    OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P.Str_memset.InitMem.launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    at_main sp0 argv envp uid ms ->
    implM psegs (main_model io raw_malloc raw_free pstage alloc_init run alloc_count (argv_Z argv))
          (ps_init (reservedZ psegs))
          (fun code s' ms' => at_exit ps_so code s' ms') ms.
End WithCeiling0.

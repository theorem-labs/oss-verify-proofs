(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Startup.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Tgt_minigzip_fuzzer_ubsan.M.phdrs.

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RMAIN_RET : Z := (symaddr (Symbols.Ubsan.s_libc_start_main_stage2 + 0x44)%Z).
Definition RP1 : Z := (symaddr (Symbols.Ubsan.s_main + 0x30)%Z).
Definition RUSAGE : Z := (symaddr (Symbols.Ubsan.s_main + 0x198)%Z).
Definition RSTDERR_GOT : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z).

End WithCeiling0.
Notation RSTAGE := (symaddr Symbols.Ubsan.s_read_stage)%Z (only parsing).

(**         2026-11-03, minigzip twin: stderr with wend = wpos = wbase = W, fresh (W = 0) or after a write
    (W = buf): MgH/MgCallees' [stderr_wfileE], word for word (minigzip's harness needs it; P/Stdio_iface's
    [stderr_wfile0] allows wend = 0 with any wpos / wbase). *)
Definition stderr_wfileX (m : mem) : Prop :=
  exists (flags mode : word) (W : Z) (tail : list byte),
    rw_cells usegs m RSTDERR (file_cells flags W W W F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (W = 0 \/ W = (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z)).

Lemma stderr_wfileX_wfile0 : forall m, stderr_wfileX m -> stderr_wfile0 m.
Proof.
  intros m (flags & mode & W & tail & H & FL & HW). exists flags, mode, W, W, tail.
  split; [exact H|]. split; [exact FL|]. destruct HW as [-> | ->].
  - split; [left; reflexivity | lia].
  - split; [right; split; reflexivity | lia].
Qed.

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section CTX.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).

  (* port727 (      ): the stack floor BASE carries on from at_main, whose stack conjunct at 727298f3 is
     `stk .. (usp0 - 6144513) (usp0 + -48)` (the ruled figure); ceil_ok stays at 8388608 (the heap ceiling) *)
  Definition LO : Z := usp0 - 6144513.

  Definition MFRAME (mm : mem) (pad : list byte) (s7v s6v s5v s4v : word) : Prop :=
    rw_cells usegs mm (usp0 + -128)
      [CB 8 pad; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (wz (envp_addr sp0 argv)); C8 (wz RMAIN);
       C8 (wz (argc argv)); C8 (wz (usp0 + 8)); C8 (wz RMAIN_RET)].

  Definition ESTAT (mm : mem) : Prop :=
    rw_cells usegs mm (symaddr Symbols.Ubsan.s_builtin_tls) [C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz 0); C4 (wz TID)]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s_exit_exit_lock) [C4 (wz 0)]
    /\ rw_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) [C8 (wz (symaddr Symbols.Ubsan.s_configuration_table)); C8 (wz (symaddr Symbols.Ubsan.s___fini))]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___fini) [C8 (wz (symaddr Symbols.Ubsan.s___do_fini))]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___do_fini___finalized) [C1 (Z_to_bv 8 0)]
    /\ rw_cells usegs mm (symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z) [C8 (wz (symaddr Symbols.Ubsan.s___cxa_finalize)); C8 (wz 0)]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___dso_handle) [C8 (wz (symaddr Symbols.Ubsan.s___dso_handle))]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s_ofl_head) [C8 (wz 0)]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___stdin_used) [C8 (wz 0)]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___stdout_used) [C8 (wz RSTDOUT)]
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s___stderr_used) [C8 (wz RSTDERR)]
    /\ rw_cells usegs mm RGOT_LLVMINIT [C8 (wz 0)]
    (*         2026-11-03, minigzip twin: the open-file list's lock word and the main thread's locale pointer
       (tp - 48, set by startup), which minigzip's harness reads (MgH/MgDrvDefs r1). *)
    /\ rw_cells usegs mm (symaddr Symbols.Ubsan.s_ofl_lock) [C4 (wz 0)]
    /\ rw_cells usegs mm (symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) [C8 (wz (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z))].

  Definition estat_addr (a : Z) : Prop :=
    ((symaddr Symbols.Ubsan.s_builtin_tls) <= a < (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z)) \/ ((symaddr Symbols.Ubsan.s_exit_exit_lock) <= a < (symaddr Symbols.Ubsan.s_exit_exit_lock) + 4) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) + 16) \/ ((symaddr Symbols.Ubsan.s___fini) <= a < (symaddr Symbols.Ubsan.s_configuration_table))
    \/ ((symaddr Symbols.Ubsan.s___do_fini___finalized) <= a < (symaddr Symbols.Ubsan.s_read_stage)) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z)) \/ ((symaddr Symbols.Ubsan.s_ofl_head) <= a < (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30818)%Z)) \/ ((symaddr Symbols.Ubsan.s___stdin_used) <= a < (symaddr Symbols.Ubsan.s_ofl_lock))
    \/ ((symaddr Symbols.Ubsan.s___stdout_used) <= a < (symaddr Symbols.Ubsan.s___default_stacksize)) \/ ((symaddr Symbols.Ubsan.s___stderr_used) <= a < (symaddr Symbols.Ubsan.s___stdout_FILE)) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z) + 8) \/ ((symaddr Symbols.Ubsan.s___dso_handle) <= a < (symaddr Symbols.Ubsan.s___dso_handle) + 8)
    \/ ((symaddr Symbols.Ubsan.s_ofl_lock) <= a < (symaddr (Symbols.Ubsan.Sec.s_bss + 0x3080c)%Z)) \/ ((symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) <= a < (symaddr (Symbols.Ubsan.s_builtin_tls + 0xa0)%Z)).

  Definition BASE (mm : mem) : Prop :=
    stk usegs mm LO (usp0 + -128) /\ mem_inv usegs mm /\ ESTAT mm /\ rauxv_ok mm usp0
    /\ ssp_cells mm rr_guard /\ lx_statics mm
    (* port727 (      ): the entry block is the family's img_at (727298f3's build_stack_bytes), the
       conjunct at_main states *)
    /\ bytes_at usegs mm usp0 (img_at sp0 argv envp uid).

  Definition P1 (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (mm : mem) (pad : list byte),
      ms = MS (mkR (wz RMAIN_RET) (wz (usp0 + -128)) (wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x568)%Z)) (wz RATP) t0 t1 t2
                   (wz 2) (wz 2) (wz 2) (wz (usp0 + 8)) (wz (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                   (wz RMAIN) (wz (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              bvmap_empty (wz RP1) (Z_to_bv 32 0) None mm (seg_rom usegs)
      /\ MFRAME mm pad s7 s6 s5 s4 /\ BASE mm
      /\ RHEAP (ps_init (reservedZ usegs)) [] mm
      /\ rw_cells usegs mm (errno_addr (wz RATP)) [C4 (wz 0)]
      /\ stdout_file mm stdout_init /\ stderr_wfileX mm
      /\ zl_statics mm
      /\ rdrv_statics mm
      /\ stk usegs mm RSTAGE (RSTAGE + 65536).
End CTX.

Definition main_to_P1_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp0 argv envp ->
    launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    Z.of_nat (length argv) = 2 ->
    at_main sp0 argv envp uid ms ->
    exists TID, 0 < TID < 4194304 /\ evt usegs (P1 sp0 argv envp uid TID) ms.

Definition main_usage_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp0 argv envp ->
    launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    Z.of_nat (length argv) <> 2 ->
    at_main sp0 argv envp uid ms ->
    implM usegs (io_diag io (DUsage (nth 0 (argv_Z argv) [])) ;;; mret 2) (ps_init (reservedZ usegs))
          (fun code s' ms' => at_exit ps_so code s' ms') ms.
End WithCeiling1.

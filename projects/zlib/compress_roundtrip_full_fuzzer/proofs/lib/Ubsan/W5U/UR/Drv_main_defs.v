(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         gen_twin_r3: made again from the plain text W5P/P/Drv_main_defs.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(* cli cap part 2 (unit-d           ,           s3): the round-trip driver's main at        ; the pinned 2^29 model (W5P/P/Driver_rt) shadows Spec/Driver's (                 ). *)
(* w5-carry r2 (unit-d): P/Drv_main_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 47c076cd2300db3d5a6b35375105657c *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Startup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Tgt_compress_roundtrip_full_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_rt.
Local Notation psegs := RtImageU.rtu_psegs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Tgt_compress_roundtrip_full_fuzzer_ubsan.M.phdrs.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.flia ::= first [ assumption
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.mlia ::=
  Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= first [ exact I | lia
  | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RMAIN_RET : Z := (symaddr (Symbols.Ubsan.s_libc_start_main_stage2 + 0x44)%Z).
Definition RP1 : Z := (symaddr (Symbols.Ubsan.s_main + 0x30)%Z).
Definition RUSAGE : Z := (symaddr (Symbols.Ubsan.s_main + 0x198)%Z).
Definition RSTDERR_GOT : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z).

End WithCeiling0.
Notation RSTAGE := (symaddr Symbols.Ubsan.s_read_stage)%Z (only parsing).

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section CTX.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).

  (* port727 (      ): the stack floor BASE carries on from at_main, whose stack conjunct at          is
     `stk .. (usp0 - 6144513) (usp0 + -48)` (the ruled figure); ceil_ok stays at 8388608 (the heap ceiling) *)
  Definition LO : Z := usp0 - 6144513.

  Definition MFRAME (mm : mem) (pad : list byte) (s7v s6v s5v s4v : word) : Prop :=
    rw_cells psegs mm (usp0 + -128)
      [CB 8 pad; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (wz (envp_addr sp0 argv)); C8 (wz RMAIN);
       C8 (wz (argc argv)); C8 (wz (usp0 + 8)); C8 (wz RMAIN_RET)].

  Definition ESTAT (mm : mem) : Prop :=
    rw_cells psegs mm (symaddr Symbols.Ubsan.s_builtin_tls) [C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz (symaddr Symbols.Ubsan.s_builtin_tls)); C8 (wz 0); C4 (wz TID)]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s_exit_exit_lock) [C4 (wz 0)]
    /\ rw_cells psegs mm (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) [C8 (wz (symaddr Symbols.Ubsan.s_configuration_table)); C8 (wz (symaddr Symbols.Ubsan.s___fini))]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___fini) [C8 (wz (symaddr Symbols.Ubsan.s___do_fini))]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___do_fini___finalized) [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs mm (symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z) [C8 (wz (symaddr Symbols.Ubsan.s___cxa_finalize)); C8 (wz 0)]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___dso_handle) [C8 (wz (symaddr Symbols.Ubsan.s___dso_handle))]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s_ofl_head) [C8 (wz 0)]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___stdin_used) [C8 (wz 0)]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___stdout_used) [C8 (wz RSTDOUT)]
    /\ rw_cells psegs mm (symaddr Symbols.Ubsan.s___stderr_used) [C8 (wz RSTDERR)]
    /\ rw_cells psegs mm RGOT_LLVMINIT [C8 (wz 0)].

  Definition estat_addr (a : Z) : Prop :=
    ((symaddr Symbols.Ubsan.s_builtin_tls) <= a < (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z)) \/ ((symaddr Symbols.Ubsan.s_exit_exit_lock) <= a < (symaddr Symbols.Ubsan.s_exit_exit_lock) + 4) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x90)%Z) + 16) \/ ((symaddr Symbols.Ubsan.s___fini) <= a < (symaddr Symbols.Ubsan.s_configuration_table))
    \/ ((symaddr Symbols.Ubsan.s___do_fini___finalized) <= a < (symaddr Symbols.Ubsan.s_read_stage)) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x30)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z)) \/ ((symaddr Symbols.Ubsan.s_ofl_head) <= a < (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10898)%Z)) \/ ((symaddr Symbols.Ubsan.s___stdin_used) <= a < (symaddr Symbols.Ubsan.s_ofl_lock))
    \/ ((symaddr Symbols.Ubsan.s___stdout_used) <= a < (symaddr Symbols.Ubsan.s___default_stacksize)) \/ ((symaddr Symbols.Ubsan.s___stderr_used) <= a < (symaddr Symbols.Ubsan.s___stdout_FILE)) \/ ((symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z) <= a < (symaddr (Symbols.Ubsan.Sec.s_got + 0x48)%Z) + 8) \/ ((symaddr Symbols.Ubsan.s___dso_handle) <= a < (symaddr Symbols.Ubsan.s___dso_handle) + 8).

  Definition BASE (mm : mem) : Prop :=
    stk psegs mm LO (usp0 + -128) /\ mem_inv psegs mm /\ ESTAT mm /\ rauxv_ok mm usp0
    /\ ssp_cells mm rr_guard /\ lx_statics mm
    (* port727 (      ): the entry block is the family's img_at (        's build_stack_bytes), the
       conjunct at_main states *)
    /\ bytes_at psegs mm usp0 (img_at sp0 argv envp uid).

  Definition P1 (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (mm : mem) (pad : list byte),
      ms = MS (mkR (wz RMAIN_RET) (wz (usp0 + -128)) (wz (symaddr (Symbols.Ubsan.s_crc_table + 0x178)%Z)) (wz RATP) t0 t1 t2
                   (wz 2) (wz 2) (wz 2) (wz (usp0 + 8)) (wz (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                   (wz RMAIN) (wz (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              bvmap_empty (wz RP1) (Z_to_bv 32 0) None mm (seg_rom psegs)
      /\ MFRAME mm pad s7 s6 s5 s4 /\ BASE mm
      /\ RHEAP (ps_init (reservedZ psegs)) [] mm
      /\ rw_cells psegs mm (errno_addr (wz RATP)) [C4 (wz 0)]
      /\ stdout_file mm stdout_init /\ stderr_wfile0 mm
      /\ zl_statics mm
      /\ rdrv_statics mm
      /\ stk psegs mm RSTAGE (RSTAGE + 65536).
End CTX.

Definition main_to_P1_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp0 argv envp ->
    launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    Z.of_nat (length argv) = 2 ->
    at_main sp0 argv envp uid ms ->
    exists TID, 0 < TID < 4194304 /\ evt psegs (P1 sp0 argv envp uid TID) ms.

Definition main_usage_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state),
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp0 argv envp ->
    launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
    Z.of_nat (length argv) <> 2 ->
    at_main sp0 argv envp uid ms ->
    implM psegs (io_diag io (DUsage (nth 0 (argv_Z argv) [])) ;;; mret 2) (ps_init (reservedZ psegs))
          (fun code s' ms' => at_exit ps_so code s' ms') ms.
End WithCeiling1.

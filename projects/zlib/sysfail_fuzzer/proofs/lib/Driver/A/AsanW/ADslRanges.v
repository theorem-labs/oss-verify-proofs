(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.

Definition drv_img_ranges : list (Z * Z) :=
  [(AddrAS.img_lo, addr! (AddrAS.seg1_lo + 0x1000));

   (AddrAS.d___dso_handle, addr! (AddrAS.d___dso_handle + 8));
   (AddrAS.d___stderr_FILE, addr! (AddrAS.d___stdin_used + 8));
   (AddrAS.l___start_asan_globals, addr! (AddrAS.d____asan_globals_registered + 8));
   (AddrAS.d___do_fini____finalized, addr! (AddrAS.d___do_fini____finalized + 1));
   (addr! (AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
    addr! (AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c));
   (AddrAS.d__ZN6__asanL14mu_for_globalsE, addr! (AddrAS.d__ZN6__asanL14mu_for_globalsE + 8));
   (AddrAS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE,
    addr! (AddrAS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1));
   (addr! (AddrAS.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAS.d__ZZ8logDWARFE3log + 2));
   (addr! (AddrAS.d_builtin_tls + 0x20), addr! (AddrAS.d_builtin_tls + 0x28));
   (AddrAS.d___stack_chk_guard, addr! (AddrAS.d___stack_chk_guard + 8));
   (AddrAS.d_finished_atexit, addr! (AddrAS.d_exit__exit_lock + 8));
   (AddrAS.d___libc, addr! (AddrAS.d___libc + 0x10));
   (addr! (AddrAS.d_ofl_lock / 64 * 64), addr! ((AddrAS.d_stdin__buf + 0x38 + 63) / 64 * 64))]%Z.

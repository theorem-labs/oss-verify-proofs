(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.

Definition drv_img_ranges : list (Z * Z) :=
  [(AddrAUS.seg0_lo, AddrAUS.seg0_hi + 0x1000);

   (AddrAUS.d___dso_handle, addr! (AddrAUS.d___dso_handle + 8));
   (AddrAUS.d___stderr_FILE, addr! (AddrAUS.d___stdin_used + 8));
   (AddrAUS.l___start_asan_globals, addr! (AddrAUS.d____asan_globals_registered + 8));
   (AddrAUS.d___do_fini____finalized, addr! (AddrAUS.d___do_fini____finalized + 1));
   (addr! (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
    addr! (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c));
   (AddrAUS.d__ZN6__asanL14mu_for_globalsE, addr! (AddrAUS.d__ZN6__asanL14mu_for_globalsE + 8));
   (AddrAUS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE,
    addr! (AddrAUS.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1));
   (addr! (AddrAUS.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAUS.d__ZZ8logDWARFE3log + 2));
   (addr! (AddrAUS.d_builtin_tls + 0x20), addr! (AddrAUS.d_builtin_tls + 0x28));
   (AddrAUS.d___stack_chk_guard, addr! (AddrAUS.d___stack_chk_guard + 8));
   (AddrAUS.d_finished_atexit, addr! (AddrAUS.d_exit__exit_lock + 8));
   (AddrAUS.d___libc, addr! (AddrAUS.d___libc + 0x10));
   (addr! (AddrAUS.d_ofl_lock / 64 * 64), addr! ((AddrAUS.d_stdin__buf + 0x38 + 63) / 64 * 64))]%Z.

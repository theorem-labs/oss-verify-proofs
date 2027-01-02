(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/ADslRanges.v (                                                                         md5                                 ), by hand. Every row is re-anchored on the same r2 objects (AddrA names): each multi-object row holds the same sized symbols in r2 as in 11-15 (                  ,               stdio, atexit, __libc, ofl..stdin buf,                           the same 28 objects, the      names renamed tramp_ names), and the asan_globals row is shorter by r2's one fewer descriptor (171 records). The builtin_tls row is a start-up cell (td = builtin_tls, as AsanW/ABase.ATP;            to confirm). *)
(* S17 (         ,           , the D2 rebase): every image constant in this file was set 17's (see the 11-15 text). *)
(*           (ASan row 3, trial): the CLIENT image ranges of the dsl ASan link, in place of the uncompress2 driver's
   AsanW.ADriver_iface.drv_img_ranges. Same rule as the uncompress2 list, object by object: the R segment; the stdio
   FILEs; the asan_globals descriptors; the runtime cells the client reads (__do_fini.__finalized, an asan_flags field,
   mu_for_globals, a pc_guard_controller byte); the driver / zlib / libunwind bss (read_stage .. libunwind's flags,
   no runtime object inside); the libc cells (builtin_tls + 0x20, __stack_chk_guard, the atexit state and exit_lock,
   __libc's first 16 bytes, ofl_lock .. the stdio buffers). The instance re-checks every range against the runtime
   objects it writes (AInstanceM.aci_ok / aci_ok2, AInstanceF.aci_okQ / aci_clear_tac): a wrong row fails there.
                           (ACI_STAGE option (b)): the stage row starts 16 bytes below read_stage, at ubsan_flags + 8,
   so it covers read_stage's 64-aligned hull (A_mnBrB.A_STG_WLO); those 16 bytes are the tail of __ubsan::ubsan_flags,
   which UBSan's init writes before main and the allocator never writes (r2: read_stage = ubsan_flags + 0x18, as 11-15). *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.

Definition drv_img_ranges : list (Z * Z) :=
  [(AddrA.img_lo, addr! (AddrA.seg1_lo + 0x1000));
                                            (* R segment (page-rounded) and the first text page, which nothing writes:
                                               r2's R segment ends at seg1_lo and .text starts 0x7a0 into that page.
                                               The row's end stays the 11-15 value (seg1_lo + 0x1000 is the same
                                               number in r2) because the consumers' premises name it (ACI_RSEG,
                                               A_mnLoopA.ACI_R, PenvKeepA) *)
   (AddrA.d___dso_handle, addr! (AddrA.d___dso_handle + 8));                                   (* __dso_handle *)
   (AddrA.d___stderr_FILE, addr! (AddrA.d___stdin_used + 8));                                  (* __stderr_FILE .. __stdin_used *)
   (AddrA.l___start_asan_globals, addr! (AddrA.d____asan_globals_registered + 8));             (* __start_asan_globals .. ___asan_globals_registered + 8 *)
   (AddrA.d___do_fini____finalized, addr! (AddrA.d___do_fini____finalized + 1));               (* __do_fini.__finalized *)
   (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
    addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c));                         (* asan_flags_dont_use_directly + 0x18 *)
   (AddrA.d__ZN6__asanL14mu_for_globalsE, addr! (AddrA.d__ZN6__asanL14mu_for_globalsE + 8));   (* mu_for_globals *)
   (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE,
    addr! (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1));                     (* pc_guard_controller, first byte *)
   (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrA.d__ZZ8logDWARFE3log + 2));     (* ubsan_flags' last 16 bytes, read_stage .. libunwind's log flags *)
   (addr! (AddrA.d_builtin_tls + 0x20), addr! (AddrA.d_builtin_tls + 0x28));                   (* builtin_tls + 0x20 *)
   (AddrA.d___stack_chk_guard, addr! (AddrA.d___stack_chk_guard + 8));                         (* __stack_chk_guard *)
   (AddrA.d_finished_atexit, addr! (AddrA.d_exit__exit_lock + 8));                             (* finished_atexit .. exit.exit_lock *)
   (AddrA.d___libc, addr! (AddrA.d___libc + 0x10));                                            (* __libc + 0 .. 0x10 *)
   (AddrA.d_ofl_lock, addr! (AddrA.d_stdin__buf + 0x38))]%Z.                                   (* ofl_lock .. the stdio buffers *)

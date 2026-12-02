(*                      (                      , ADslRanges added on            's word          ; api r2          ASAN+UBSAN,
   pin             82286177, lps         ): D17b/DUAU/Tr2/AsanW/ADslRanges.v, the AU port of the 11-15 text
   D17b/Both/AsanW/ADslRanges.v (      unreplayed copy, md5                                 ) by            (                ,
   TOOLS         ,            ): module paths only (none here).
   RETARGET (         , by NAME, the method of the ASan twin                    ,                       ): every row is
   written as AddrAU object names, [object, object + size) or [first object, last object + its size), with the ASan twin's
   choice of objects and offsets. Check (                  over the 11-15 Both AddrA.v and       AddrAU.v): each row's
   name expression evaluates on the 11-15 Both image to exactly the 11-15 literal, and on the AU image each range covers the
   same objects BY NAME as the 11-15 range, except (i) the R row (read-only: dsl.c's .str renumbering after .str.38, the
   renamed jump table, one new libc message string) and (ii) the bss row, where the alloc hook's five cells are renamed
       * -> tramp_* (tramp_ext, tramp_armed, tramp_bits32, tramp_n, tramp_ext_len): the same objects. The R row is the laws'
   canonical spelling [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2 (6); the AU value is the 11-15
   one). AU read_stage = ubsan_flags + 0x18, as 11-15. Statement shape unchanged; only image values moved. *)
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
   which UBSan's init writes before main and the allocator never writes. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.

Definition drv_img_ranges : list (Z * Z) :=
  [(AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000);
                                            (* R segment (page-rounded) and the first text page, which nothing writes
                                               (AU seg0_hi = seg1_lo); the laws' canonical spelling (ACI_RSEG) *)
   (AddrAU.d___dso_handle, addr! (AddrAU.d___dso_handle + 8));                                   (* __dso_handle *)
   (AddrAU.d___stderr_FILE, addr! (AddrAU.d___stdin_used + 8));                                  (* __stderr_FILE .. __stdin_used *)
   (AddrAU.l___start_asan_globals, addr! (AddrAU.d____asan_globals_registered + 8));             (* __start_asan_globals .. ___asan_globals_registered + 8 *)
   (AddrAU.d___do_fini____finalized, addr! (AddrAU.d___do_fini____finalized + 1));               (* __do_fini.__finalized *)
   (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
    addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c));                          (* asan_flags_dont_use_directly + 0x18 *)
   (AddrAU.d__ZN6__asanL14mu_for_globalsE, addr! (AddrAU.d__ZN6__asanL14mu_for_globalsE + 8));   (* mu_for_globals *)
   (AddrAU.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE,
    addr! (AddrAU.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1));                      (* pc_guard_controller, first byte *)
   (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAU.d__ZZ8logDWARFE3log + 2));     (* ubsan_flags' last 16 bytes, read_stage .. libunwind's log flags *)
   (addr! (AddrAU.d_builtin_tls + 0x20), addr! (AddrAU.d_builtin_tls + 0x28));                   (* builtin_tls + 0x20 *)
   (AddrAU.d___stack_chk_guard, addr! (AddrAU.d___stack_chk_guard + 8));                         (* __stack_chk_guard *)
   (AddrAU.d_finished_atexit, addr! (AddrAU.d_exit__exit_lock + 8));                             (* finished_atexit .. exit.exit_lock *)
   (AddrAU.d___libc, addr! (AddrAU.d___libc + 0x10));                                            (* __libc + 0 .. 0x10 *)
   (AddrAU.d_ofl_lock, addr! (AddrAU.d_stdin__buf + 0x38))]%Z.                                   (* ofl_lock .. the stdio buffers *)

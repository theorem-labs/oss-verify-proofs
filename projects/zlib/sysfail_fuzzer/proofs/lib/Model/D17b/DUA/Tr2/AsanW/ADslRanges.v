(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Open Scope Z_scope.

Definition drv_img_ranges : list (Z * Z) :=
  [(AddrA.img_lo, addr! (AddrA.seg1_lo + 0x1000));
                                            

   (AddrA.d___dso_handle, addr! (AddrA.d___dso_handle + 8));                                    
   (AddrA.d___stderr_FILE, addr! (AddrA.d___stdin_used + 8));                                   
   (AddrA.l___start_asan_globals, addr! (AddrA.d____asan_globals_registered + 8));              
   (AddrA.d___do_fini____finalized, addr! (AddrA.d___do_fini____finalized + 1));                
   (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18),
    addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c));                          
   (AddrA.d__ZN6__asanL14mu_for_globalsE, addr! (AddrA.d__ZN6__asanL14mu_for_globalsE + 8));    
   (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE,
    addr! (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1));                      
   (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrA.d__ZZ8logDWARFE3log + 2));      
   (addr! (AddrA.d_builtin_tls + 0x20), addr! (AddrA.d_builtin_tls + 0x28));                    
   (AddrA.d___stack_chk_guard, addr! (AddrA.d___stack_chk_guard + 8));                          
   (AddrA.d_finished_atexit, addr! (AddrA.d_exit__exit_lock + 8));                              
   (AddrA.d___libc, addr! (AddrA.d___libc + 0x10));                                             
   (AddrA.d_ofl_lock, addr! (AddrA.d_stdin__buf + 0x38))]%Z.

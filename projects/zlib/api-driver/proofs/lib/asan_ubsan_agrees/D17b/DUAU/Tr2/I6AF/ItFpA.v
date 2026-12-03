(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (               ),           , 17b Both r0 over D17b/Both/I6AF/ItFpA.v                                 
   (a one-field edition, by name;             's form of record, as in J6AF/IfCtxF and J6BA/IfwCtxA): the image's
   length in `fi_I` was the patched image's         (= its end         - 65536), which the mover left; at 17b it is
   `AddrAU.img_hi - 65536`, the length the user It6a_26 holds as `FpI` (l.102) and hands to `fi_I`. The Require of
   D17b/Both/DUA/AddrA is added for it. Nothing else changes. *)
(* I6AF (       ,           ,          ): the footprint facts inflate_table's walk reads, as one class so that the
   walks' footprint arguments are found by instance search at their call sites (no positional arguments): the state
   block S and its shadow, the fake (or stack) frame F and its shadow, the real frame s1, the image and the shadow of
   the four static tables lbase / lext / dbase / dext (        ..        ). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (*         17b r0: for fi_I *)
Local Open Scope Z_scope.

Record itfp (RNG : footprint) (S F s1 : Z) : Prop := ITFP {
  fi_S : rng RNG S 7176;
  fi_Ss : rng RNG (S / 2 ^ 3 + 2147450880) 897;
  fi_F : rng RNG F 160;
  fi_Fs : rng RNG (F / 2 ^ 3 + 2147450880) 20;
  fi_s1 : rng RNG s1 256;
  fi_I : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo);
  (* zlib 1.4 (                 ): the static tables lbase .. dext + 64 (               the 11-15 comment's absolute addresses
     removed; the image range and the table shadow are named by AddrAU: img_lo, d_inflate_table__lbase) *)
  fi_Is : rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44 }.
Existing Class itfp.

(* the facts as plain hypotheses (symexF's access goals, and Z.div_mod_to_equations, look at hypotheses) *)
Ltac fpi_facts FPI :=
  pose proof (fi_S _ _ _ _ FPI) as FpS; pose proof (fi_Ss _ _ _ _ FPI) as FpSs;
  pose proof (fi_F _ _ _ _ FPI) as FpF; pose proof (fi_Fs _ _ _ _ FPI) as FpFs;
  pose proof (fi_s1 _ _ _ _ FPI) as Fps1; pose proof (fi_I _ _ _ _ FPI) as FpI;
  pose proof (fi_Is _ _ _ _ FPI) as FpIs.

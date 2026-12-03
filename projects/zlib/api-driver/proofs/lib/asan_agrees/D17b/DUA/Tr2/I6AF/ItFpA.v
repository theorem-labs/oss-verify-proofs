(*                        (api r2         , ASan pin         ), C5 group A13 (                   ): D17b/DUA/Tr2/I6AF/ItFpA, the
   r2 port of the 11-15         text D17b/I6AF/ItFpA.v (md5         , replay-free).              marks it image-free by its
   imports, but two of its fields are image values: fi_I (the 11-15 image range literal) and fi_Is (the 11-15 address of
   inflate_table's lbase). RETARGET by name on the r2 ASan map: fi_I := rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
   (as the r2 fpA), fi_Is := rng RNG (AddrA.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44 (the four static tables lbase /
   lext / dbase / dext keep their contiguous 96-byte order on r2, BYTECMP inflate_table equal 907/907). With AddrA imported the
   text is image-dependent, so it sits at the r2 path D17b/DUA/Tr2/I6AF/ItFpA, where its importers already point.
   11-15 header: I6AF (       ,           ,          ): the footprint facts inflate_table's walk reads, as one class so that the
   walks' footprint arguments are found by instance search at their call sites (no positional arguments): the state block S
   and its shadow, the fake (or stack) frame F and its shadow, the real frame s1, the image and the shadow of the four static
   tables lbase / lext / dbase / dext. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Local Open Scope Z_scope.

Record itfp (RNG : footprint) (S F s1 : Z) : Prop := ITFP {
  fi_S : rng RNG S 7176;
  fi_Ss : rng RNG (S / 2 ^ 3 + 2147450880) 897;
  fi_F : rng RNG F 160;
  fi_Fs : rng RNG (F / 2 ^ 3 + 2147450880) 20;
  fi_s1 : rng RNG s1 224;
  fi_I : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
  (* the shadow of the four static tables lbase .. dext (contiguous, 4 x 96 bytes) *)
  fi_Is : rng RNG (AddrA.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44 }.
Existing Class itfp.

(* the facts as plain hypotheses (symexF's access goals, and Z.div_mod_to_equations, look at hypotheses) *)
Ltac fpi_facts FPI :=
  pose proof (fi_S _ _ _ _ FPI) as FpS; pose proof (fi_Ss _ _ _ _ FPI) as FpSs;
  pose proof (fi_F _ _ _ _ FPI) as FpF; pose proof (fi_Fs _ _ _ _ FPI) as FpFs;
  pose proof (fi_s1 _ _ _ _ FPI) as Fps1; pose proof (fi_I _ _ _ _ FPI) as FpI;
  pose proof (fi_Is _ _ _ _ FPI) as FpIs.

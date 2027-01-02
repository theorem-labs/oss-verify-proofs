(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
Local Open Scope Z_scope.

Record itfp (RNG : footprint) (S F s1 : Z) : Prop := ITFP {
  fi_S : rng RNG S 7176;
  fi_Ss : rng RNG (S / 2 ^ 3 + 2147450880) 897;
  fi_F : rng RNG F 160;
  fi_Fs : rng RNG (F / 2 ^ 3 + 2147450880) 20;
  fi_s1 : rng RNG s1 256;
  fi_I : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo);
  

  fi_Is : rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44 }.
Existing Class itfp.

 
Ltac fpi_facts FPI :=
  pose proof (fi_S _ _ _ _ FPI) as FpS; pose proof (fi_Ss _ _ _ _ FPI) as FpSs;
  pose proof (fi_F _ _ _ _ FPI) as FpF; pose proof (fi_Fs _ _ _ _ FPI) as FpFs;
  pose proof (fi_s1 _ _ _ _ FPI) as Fps1; pose proof (fi_I _ _ _ _ FPI) as FpI;
  pose proof (fi_Is _ _ _ _ FPI) as FpIs.

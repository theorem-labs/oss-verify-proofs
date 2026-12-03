(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_X_xdefs () := "K47Corelib4Init9Datatypes3nat02K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01C47Corelib7Classes?RelationClasses9ReflexiveC46Stdlib5Lists4List2InC46Stdlib5Lists4List7forallbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_okbC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib5Lists4List>forallb_forallI47Corelib4Init9Datatypes4list00I47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List=Forall_forallI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01i99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs5gdesc00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs8asan_gdsI46Stdlib5Lists4List6Exists00I47Corelib4Init5Logic3and00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_begK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_srzC56Stdlib6ZArith6BinInt1Z3divK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_odrc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs7gd_sizeC56Stdlib6ZArith6BinInt1Z3powc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs7gd_nameC56Stdlib6ZArith6BinInt1Z3ltbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_modc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_dync99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gd_locC47Corelib4Init9Datatypes9andb_propC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith6BinInt1Z6moduloC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t01K47Corelib4Init5Logic3and01C47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes3orbI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs8ODR_NONEI47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto4kind01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6gds_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs8gd_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr05C46Stdlib9micromega;ZifyClasses;rew_iff_revC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit9agree_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>ro_cells_agreeC47Corelib4Init9Datatypes8list_indC47Corelib4Init9Datatypes6lengthC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6XRESTAC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04I47Corelib4Init5Logic2ex00K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C45stdpp9bitvector;definitions;bv_unsignedC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_rangesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7FX_Exit:stdin_fileI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kitArw_cells_agree_nwK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib4Init3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symK47Corelib4Init5Logic2ex01C47Corelib4Init5Logic7and_indC47Corelib4Init5Logic6eq_indC46Stdlib9micromega;ZifyClasses6eq_iffc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs<gds_at_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8fp_localC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsK47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs9XREST_FPAI47Corelib4Init5Logic5False00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs?asan_gds_lengthC46Stdlib5Lists4List9in_or_appc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs8XENV_FPAC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6or_indC47Corelib4Init9Datatypes8prod_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6ATX_FPC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs5IN_CBc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs5XENVAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs6XCOREAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6atx_phK46Stdlib9micromega5Tauto8GFormula03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs:ATX_FP_subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs;ATX_FP_incbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx<atx_ph_agreec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs<XREST_FP_subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs=XREST_FP_incbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs:XREST_locAK46Stdlib9micromega5Tauto8GFormula07c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs:XENVA_incbc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7X_xdefs<XENVA_resumeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=client_staticC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8drv_cellC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxCclient_static_introC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8I_iodefs6IO_FPAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_libiface6LIB_FP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record gdesc := mkGD { gd_beg : Z; gd_size : Z; gd_srz : Z; gd_name : Z; gd_mod : Z; gd_dyn : Z; gd_loc : Z; gd_odr : Z }.

Definition gd_cells (g : gdesc) : list cell :=
  [C8 (Z_to_bv 64 (gd_beg g)); C8 (Z_to_bv 64 (gd_size g)); C8 (Z_to_bv 64 (gd_srz g)); C8 (Z_to_bv 64 (gd_name g));
   C8 (Z_to_bv 64 (gd_mod g)); C8 (Z_to_bv 64 (gd_dyn g)); C8 (Z_to_bv 64 (gd_loc g)); C8 (Z_to_bv 64 (gd_odr g))].

Fixpoint gds_at (m : mem) (a : Z) (gs : list gdesc) : Prop :=
  match gs with
  | [] => True
  | g :: gs' => ro_cells asegs m a (gd_cells g) /\ gds_at m (a + 64) gs'
  end.

Definition ODR_NONE : Z := 0xffffffffffffffff.

Definition asan_gds : list gdesc := [
  mkGD 0x20f80 0x4 0x20 0x1c178 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fa0 0xe 0x20 0x1e944 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fc0 0xc 0x20 0x206f4 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x20fe0 0x15 0x40 0x1482a 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x29 0x60 0x137b0 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21080 0xb 0x20 0x1d156 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x210a0 0xc 0x20 0x18855 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x210c0 0x16 0x40 0x1a59f 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21100 0x12 0x40 0x113ac 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21140 0xb 0x20 0x16717 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21160 0x17 0x40 0x1fa1b 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0x10 0x20 0x1c178 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0xb 0x20 0x1e944 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0x1 0x20 0x206f4 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0xb 0x20 0x1482a 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212a0 0xd 0x20 0x137b0 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212c0 0xb 0x20 0x1d156 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212e0 0x14 0x40 0x18855 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21320 0xd 0x20 0x1a59f 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21340 0x15 0x40 0x113ac 0x21380 0x0 0x0 0xffffffffffffffff;
  mkGD 0x213c0 0x400 0x500 0x158e0 0x22cc0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x218c0 0x1000 0x1400 0x1885c 0x22cc0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22d00 0x200 0x280 0x12db7 0x23a40 0x0 0x0 0x5f8041;
  mkGD 0x22f80 0x100 0x140 0x1f18b 0x23a40 0x0 0x0 0x5f8042;
  mkGD 0x230c0 0x480 0x5a0 0x1d15d 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23660 0x78 0xa0 0x1b9d2 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23700 0x74 0xa0 0x14fba 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x237a0 0x78 0xa0 0x1e954 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23840 0x4c 0x80 0x20200 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x238c0 0x13 0x40 0x197b1 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23900 0x74 0xa0 0x206fb 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x239a0 0x78 0xa0 0x1d86f 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b00 0x26 0x60 0x18e10 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23b60 0x17 0x40 0x1e944 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ba0 0x1b 0x40 0x206f4 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23be0 0x14 0x40 0x1482a 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c20 0x19 0x40 0x137b0 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23c60 0x14 0x40 0x1d156 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ca0 0x13 0x40 0x18855 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ce0 0x1d 0x40 0x1a59f 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d20 0x24 0x60 0x113ac 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23d80 0x19 0x40 0x16717 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23dc0 0x1a 0x40 0x1fa1b 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e00 0x25 0x60 0x113b3 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23e60 0x1c 0x40 0x19f0e 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ea0 0x16 0x40 0x1fa23 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23ee0 0x1c 0x40 0x1dec4 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f20 0x16 0x40 0x1c18c 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23f60 0x1e 0x40 0x197ba 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23fa0 0x15 0x40 0x1b9df 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23fe0 0x17 0x40 0x11b56 0x24020 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24060 0x3e 0x60 0x11b5e 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x240c0 0x3e 0x60 0x1cacd 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24120 0x40 0x60 0x16f53 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24180 0x40 0x60 0x158ea 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x241e0 0x800 0xa00 0x14fc6 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24be0 0x80 0xa0 0x11b72 0x24c80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24cc0 0x1e 0x40 0x1c178 0x24d80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24d00 0x16 0x40 0x1e944 0x24d80 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24d40 0x1c 0x40 0x206f4 0x24d80 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbc4c0 0xa0 0xc0 0x1979d 0x211dc 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbc580 0x50 0x80 0x1e94b 0x21380 0x0 0x0 0x5f8040;
  mkGD 0xbc600 0x20 0x40 0x19f00 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbc640 0x20 0x40 0x1e960 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0xbc680 0x20 0x40 0x1c17d 0x23a40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f7fc0 0x8 0x20 0x1debf 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f7fe0 0x8 0x20 0x1f17d 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f8000 0x8 0x20 0x18e08 0x211a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x5f8020 0x8 0x20 0x15f9a 0x211a0 0x0 0x0 0xffffffffffffffff
].

Lemma asan_gds_length : length asan_gds = 69%nat.
Proof.
ltac2:(KReplay.run1 (kr_t_X_xdefs ()) [] "p;1p;2g0000j10Tg000Oj22Tf0R0#0#0#0#0p=3%00#0#0#0#0#0#0#0p=1g000ig001H#0#3#1#1#1#1#1#1#1#1'2o"). Qed.

Notation XS1_LO := 0x7fffc1f0%Z (only parsing).  Notation XS1_HI := 0x7fffc9b0%Z (only parsing).
Notation XS2_LO := 0x8000f898%Z (only parsing).  Notation XS2_HI := 0x8001044a%Z (only parsing).
Notation XS3_LO := 0x800b6ff8%Z (only parsing).  Notation XS3_HI := 0x800b7008%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x5f8040) || (o =? 0x5f8041) || (o =? 0x5f8042).

Definition gd_okb (g : gdesc) : bool :=
  (0 <=? gd_beg g) && (gd_beg g mod 8 =? 0) && (8 <=? gd_srz g) && (gd_srz g mod 8 =? 0)
  && (gd_beg g + gd_srz g <=? SEGTOP_A) && (gd_srz g / 8 <? 0x10000)
  && in_scratchb (SHB + gd_beg g / 8) (gd_srz g / 8) && odr_okb (gd_odr g)
  && (0 <=? gd_size g) && (gd_size g <? 2^64) && (0 <=? gd_name g) && (gd_name g <? 2^64) && (0 <=? gd_mod g) && (gd_mod g <? 2^64)
  && (0 <=? gd_dyn g) && (gd_dyn g <? 2^64) && (0 <=? gd_loc g) && (gd_loc g <? 2^64).

Lemma asan_gds_ok : Forall (fun g => gd_okb g = true) asan_gds.
Proof.
  assert (H : forallb gd_okb asan_gds = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Forall_forall. exact H.
Qed.

Lemma gd_okb_spec : forall g, gd_okb g = true ->
  0 <= gd_beg g /\ gd_beg g mod 8 = 0 /\ 8 <= gd_srz g /\ gd_srz g mod 8 = 0 /\ gd_beg g + gd_srz g <= SEGTOP_A
  /\ gd_srz g / 8 < 0x10000
  /\ ((XS1_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS1_HI)
      \/ (XS2_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS2_HI)
      \/ (XS3_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS3_HI))
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x5f8040 \/ gd_odr g = 0x5f8041 \/ gd_odr g = 0x5f8042)
  /\ 0 <= gd_size g < 2^64 /\ 0 <= gd_name g < 2^64 /\ 0 <= gd_mod g < 2^64 /\ 0 <= gd_dyn g < 2^64 /\ 0 <= gd_loc g < 2^64.
Proof.
  intros g H. unfold gd_okb, in_scratchb, odr_okb in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                       | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                       | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  repeat split; try assumption; lia.
Qed.

Definition XREST_FPA : list (Z * Z) :=
  [(0x618ac8, 0x618ad0); (0x618bc8, 0x618bcc); (0x618be8, 0x618bf0); (0x619050, 0x619058); (0xc0ef8, 0xc0f00); (0xc0fe8, 0xc0ff0); (0xc0ff0, 0xc2288); (0xc22d0, 0xc22d1); (0x5f8040, 0x5f8041); (0x5f8041, 0x5f8043)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x5f7f90, 0x5f7f91); (0x5f7f94, 0x5f7f95); (0x6189d0, 0x6189d8); (0x618ad0, 0x618ad8); (0x5f88b0, 0x5f88b4); (0x6189a8, 0x6189d0)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells asegs m 0x618ac8 [C8 (Z_to_bv 64 0x742c0)]
  /\ rw_cells asegs m 0x618bc8 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells asegs m 0x618be8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells asegs m 0x619050 [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m 0xc0ef8 [C8 (Z_to_bv 64 0xc0e10)]
  /\ rw_cells asegs m 0xc0fe8 [C8 (Z_to_bv 64 0xc0f00)]
  /\ stdin_file m /\ rw_cells asegs m 0xc10d8 [C8 (Z_to_bv 64 0xc0ff0)]
  /\ gds_at m 0xc1110 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells asegs m 0xc2280 [C8 v])
  /\ rw_cells asegs m 0xc22d0 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells asegs m 0x5f8040 [C1 o1] /\ rw_cells asegs m 0x5f8041 [C1 o2]
                              /\ rw_cells asegs m 0x5f8042 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells asegs m 0x5f88b0 [C4 (Z_to_bv 64 tid)])
  /\ (exists (fin : byte) (p1 p2 : list byte), atx_ph m fin p1 p2)
  /\ XRESTA m.

Definition XENVA (m : mem) : Prop := XCOREA m /\ rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)].

Lemma gds_at_agree : forall gs m m' a, gds_at m a gs ->
  agree_on (fun x => a <= x < a + 64 * Z.of_nat (length gs)) m m' -> gds_at m' a gs.
Proof.
  induction gs as [|g gs IH]; intros m m' a H AG; [exact I|]. destruct H as [H1 H2]. split.
  - apply (ro_cells_agree asegs m m' _ _ H1). apply (agree_sub _ _ _ _ AG). intros x Hx. unfold gd_cells in Hx.
    cbn [cells_size csize Nat.add] in Hx. cbn [length]. lia.
  - apply (IH m m' (a + 64) H2). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length]. lia.
Qed.

Lemma XREST_locA : fp_local XREST_FPA XRESTA.
Proof.
  intros m m' (ATA & EXL & LIBC & OFL & SEU & SOU & SIN & SINU & GDS & FLG & CPL & ODR) AG.
  assert (R : forall lo hi cs A, In (lo, hi) XREST_FPA -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells asegs m A cs -> rw_cells asegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw asegs m m' _ _ H).
    intros a Ha. apply AG. exists lo, hi; split; [exact Hin| lia]. }
  split; [apply (R 0x618ac8 0x618ad0); [cbn; tauto| lia| cbn; lia| exact ATA]|].
  split; [apply (R 0x618bc8 0x618bcc); [cbn; tauto| lia| cbn; lia| exact EXL]|].
  split; [destruct LIBC as (c1 & c2 & c3 & t & C); exists c1, c2, c3, t; apply (R 0x618be8 0x618bf0); [cbn; tauto| lia| cbn; lia| exact C]|].
  split; [apply (R 0x619050 0x619058); [cbn; tauto| lia| cbn; lia| exact OFL]|].
  split; [apply (R 0xc0ef8 0xc0f00); [cbn; tauto| lia| cbn; lia| exact SEU]|].
  split; [apply (R 0xc0fe8 0xc0ff0); [cbn; tauto| lia| cbn; lia| exact SOU]|].
  split; [destruct SIN as (j0 & j1 & j2 & j3 & j4 & C); exists j0, j1, j2, j3, j4; apply (R 0xc0ff0 0xc2288); [cbn; tauto| lia| | exact C];
          destruct C as [[Hw _] _]; cbn in Hw; cbn [cells_size csize]; lia|].
  split; [apply (R 0xc0ff0 0xc2288); [cbn; tauto| lia| cbn; lia| exact SINU]|].
  split; [apply (gds_at_agree _ m m' _ GDS); intros a Ha; apply AG; exists 0xc0ff0, 0xc2288; split; [cbn; tauto|];
          rewrite asan_gds_length in Ha; cbn in Ha; lia|].
  split; [destruct FLG as (v & Hv & C); exists v; split; [exact Hv| apply (R 0xc0ff0 0xc2288); [cbn; tauto| lia| cbn; lia| exact C]]|].
  split; [apply (R 0xc22d0 0xc22d1); [cbn; tauto| lia| cbn; lia| exact CPL]|].
  destruct ODR as (o1 & o2 & o3 & C1 & C2 & C3). exists o1, o2, o3. split; [| split].
  - apply (R 0x5f8040 0x5f8041); [cbn; tauto| lia| cbn; lia| exact C1].
  - apply (R 0x5f8041 0x5f8043); [cbn; tauto| lia| cbn; lia| exact C2].
  - apply (R 0x5f8041 0x5f8043); [cbn; tauto| lia| cbn; lia| exact C3].
Qed.

Lemma XREST_FP_sub : forall r, In r XREST_FPA -> In r XENV_FPA.
Proof. intros r H. unfold XENV_FPA. apply in_or_app. right. exact H. Qed.

Lemma ATX_FP_sub : forall r, In r ATX_FP -> In r XENV_FPA.
Proof.
  intros r H. unfold ATX_FP in H. unfold XENV_FPA. apply in_or_app. left. cbn in H. cbn.
  decompose [or] H; subst; tauto.
Qed.

Lemma XREST_FP_incb : forall lo hi, In (lo, hi) XREST_FPA -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold XREST_FPA in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.
Lemma ATX_FP_incb : forall lo hi, In (lo, hi) ATX_FP -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold ATX_FP in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma XENVA_resume : forall m m', XENVA m -> agree_on (fun x => in_ranges XENV_FPA x /\ x <> IN_CB) m m' ->
  rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENVA m'.
Proof.
  intros m m' ((TID & (f & p1 & p2 & ATX) & REST) & IC) AG IC'.
  split; [| exact IC']. split; [| split].
  - destruct TID as (t & Ht & C). exists t. split; [exact Ht|]. apply (rw_cells_agree_nw asegs m m' _ _ C).
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. split; [| unfold IN_CB; lia].
    exists 0x5f88b0, 0x5f88b4. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
  - exists f, p1, p2. apply (atx_ph_agree m m' f p1 p2 ATX). intros lo hi a Hin Ha. apply AG. split.
    + exists lo, hi. split; [exact (ATX_FP_sub _ Hin)| exact Ha].
    + pose proof (ATX_FP_incb lo hi Hin). lia.
  - apply (XREST_locA m m' REST). intros a (lo & hi & Hin & Ha). apply AG. split.
    + exists lo, hi. split; [exact (XREST_FP_sub _ Hin)| exact Ha].
    + pose proof (XREST_FP_incb lo hi Hin). lia.
Qed.

Lemma XENVA_incb : forall m, XENVA m -> rw_cells asegs m IN_CB [C1 (Z_to_bv 8 0)].
Proof. intros m [_ IC]. exact IC. Qed.

Lemma INCB_fpA : in_ranges XENV_FPA IN_CB.
Proof. exists 0x5f7f94, 0x5f7f95. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw asegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x5f7f94, 0x5f7f95. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
Qed.

Lemma XENV_imgA : forall x, in_ranges XENV_FPA x -> client_static x /\ ~ drv_cell x /\ outside IO_FPA x /\ outside LIB_FP x.
Proof.
  intros x (lo & hi & Hin & Hx). cbn in Hin.
  split; [| split; [| split]].
  - apply client_static_intro.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, TR_INIT, g_read_stage.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold IO_FPA. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (split; [lia| split; [lia| split; [lia| exact I]]])|]). destruct Hin.
  - unfold LIB_FP. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (repeat (split; [lia|])); try exact I|]). destruct Hin.
Qed.

Definition xit_rt (m : mem) : Prop :=
  ro_cells asegs m 0xbc0c0 [C8 (Z_to_bv 64 0x85874); C8 (Z_to_bv 64 0x34a34)]
  /\ ro_cells asegs m 0xbd510 [C8 (Z_to_bv 64 0xbc0d0); C8 (Z_to_bv 64 0xbc0c0)]
  /\ ro_cells asegs m 0xbc820 [C8 (Z_to_bv 64 0xac030); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells asegs m 0xbe550 [C8 d])
  /\ ro_cells asegs m 0xbd4d0 [C8 (Z_to_bv 64 0xc1110); C8 (Z_to_bv 64 0xc2250)]
  /\ ro_cells asegs m 0xbc830 [C8 (Z_to_bv 64 0x1553e0)]
  /\ ro_cells asegs m 0xbc840 [C8 (Z_to_bv 64 0x157468); C8 (Z_to_bv 64 0xc3138); C8 (Z_to_bv 64 0xc5938);
                               C8 (Z_to_bv 64 0xc6628); C8 (Z_to_bv 64 0xc6630); C8 (Z_to_bv 64 0xc6620);
                               C8 (Z_to_bv 64 0xbe6c0)]
  /\ ro_cells asegs m 0xc3150 [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m 0xc31f0 [C8 (Z_to_bv 64 0)]
  /\ ro_cells asegs m 0xc5938 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells asegs m 0xc6618 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xc519c [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0x1574e0 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells asegs m 0xbe6c0 [C8 (Z_to_bv 64 0xb5d68)]
  /\ ro_cells asegs m 0x1577e0 [C1 (Z_to_bv 8 0)]
  /\ stk asegs m XS1_LO XS1_HI /\ stk asegs m XS2_LO XS2_HI /\ stk asegs m XS3_LO XS3_HI.

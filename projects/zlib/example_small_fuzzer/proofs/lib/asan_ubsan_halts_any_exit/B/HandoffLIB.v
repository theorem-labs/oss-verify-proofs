(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout L_libA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import HandoffImage HandoffCLX RT_state RT_rep RT_init.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HandoffLIB () := "C47Corelib7Classes?RelationClasses9ReflexiveC47Corelib4Init9Datatypes3fstC46Stdlib5Lists4List7forallbI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS=AsanPlanSound3APS6allowAC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanAcct=page_allowedbc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffLIB9hs_lib_okC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX8hs_cellsC46Stdlib5Lists4List2InC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib5Lists4List>forallb_forallI47Corelib5Lists7ListDef6Forall00C46Stdlib5Lists4List=Forall_forallC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A:HandoffKit2mHC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffCLX;hi_ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libA5LIB_AI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B6L_libA<LIB_RO_CELLSI46Stdlib5Lists4List6Exists00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7RT_init6sigma0C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state9rtA_allowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B7RT_init8ri_allowc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B:HandoffLIB:hs_lib_gen".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hl_fx : PropExec.FPState := PropExec.fx0.

Definition hs_lib_ok (ch : acs) : bool := forallb (fun p => hs_cells ch (fst p) (snd p)) LIB_RO_CELLS.

Section Lib.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.

Theorem hs_lib_gen : forall A' : list (Z * Z),
  (forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true) ->
  hs_lib_ok ch = true -> LIB_A (mH FULL model A').
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffLIB ()) ["Lib"] "h01ph11xh21Ah32HTh41Ph51lh62A'h71Hh83HA'h92Hph:5lemmap;2p;1p;3p;4p;Dp-1R0p10000p4p710p9P0g000\R1p4p710p8P0P1p4p7210p8P0g0019R0p4p710p8g001Uj29Tg0025j12Tg002Uj10Tg003:j1<Tg003Xj1GTg004;j3DTg005bj28Tg007Gj1=TP1j36Tg008ij35Tg009Fj3;TP0j3:Tg00:gj34Tg00;>j2FTg00;Wj3ETg00<Hj3CTg00<kj33Tg00=Lj3BTg00=nj37Tg00?Ij4@Tg00@flDATg00BJj1?Tg00Cdj3>Tg00D>f0R0g00D^3>p=1g00E>R1/91#2g00E\#0#0#0#0#0#0#<#Gp,1AR2p,1ER3p,2chR43D/80#1f2R5f1R6'8#1[]0%=4#1g00FA#2R7,91R8A6170R9A5170R:5;4X08R;g00G]R<3:#1R=A480<R>P;P6O1#1[^18R?'FAE=?0W:AC8;<P0O2P?g00I>p4p710R?p-0\0R;%26R=g00I[A3560f3R@f4RA?405PAP6O1[]1RB[A4@06P@P6O1[^15A3@56[RCA3A@5\BAB560P0n2001000000120000000W5W4W2PC^5=^4;^2?P0P8g00J6p,4FULLR?p,5modelR;f5R=37P9P:C@X08P<P2p,3nx0p,5LIMITp,4SINVp,4argHp,3FS0p,<SEGS_in_hullp,7HULL_okp,9argH_highP3P4p,1RP?P;p,2HCf6P=A6176A5176P@P6P0O2MDAX9>X08O4b7A7?;@#?eb3W3W8W6o"). Qed.

Theorem hs_lib : hs_lib_ok ch = true -> LIB_A (mH FULL model (rtA_allow (sigma0 A E ch model))).
Proof.
ltac2:(KReplay.run1 (kr_t_HandoffLIB ()) ["Lib"] "h02HTp;1p;3p;4g007Gj15Tg00Cdj34Tg00KRj40Tg00Lnj11Tg00NNj43Tg00Olj32Tg00D>p,2chR0#5g00D^34p,1AR1p,1ER2P0p,5modelR3C0#1P1P2P0P3C3f032W0o"). Qed.

End Lib.

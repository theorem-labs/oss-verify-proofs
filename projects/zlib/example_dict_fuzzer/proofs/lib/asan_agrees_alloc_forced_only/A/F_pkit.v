(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import FX_lib F_fwritex F_printf_iface Printf_stdio_iface R_m2s F_achk.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_pkit () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk4chkrI47Corelib4Init9Datatypes4prod00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk:chkr_munchK47Corelib4Init9Datatypes4prod01K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5R_m2s>kHighShadowEndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk9SHADOW_LOC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk9SHADOW_HII46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk4ictxC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk5in_rlK46Stdlib9micromega5Tauto8GFormula02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk:ictx_munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_achk3ICRC45stdpp9bitvector;definitions7Z_to_bvC46Stdlib5Lists4List:length_mapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6FX_lib2zbC47Corelib4Init9Datatypes6lengthI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>F_printf_iface6arg_okK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim7zlengthI47Corelib4Init5Logic2ex00C47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z6moduloC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses8or_morphC46Stdlib9micromega;ZifyClasses9and_morphC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib9LiaTuning9zify_doneC46Stdlib9micromega;ZifyClasses;rew_iff_revc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit;zb_length_kC47Corelib4Init5Logic8eq_ind_rC46Stdlib5Lists4List:length_appC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5FrameBbytes_at_transportc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit7vf_chkrK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg03K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg04K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg05K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg06I47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec;PrintfModel4parg02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>F_printf_iface7args_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit9arg_ok_vfC47Corelib4Init9Datatypes8list_indC47Corelib5Lists7ListDef:Forall_indC47Corelib4Init9Datatypes3sndC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC47Corelib4Init5Logic6eq_indI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z9land_commC56Stdlib6ZArith6BinInt1Z:land_assocC56Stdlib6ZArith6BinInt1Z8land_0_lC45stdpp9bitvector;definitions8bv_swrapC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit=mod_128_of_32C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6FX_lib:swrap32_eqC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem4sx32K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr07c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit<land_mod_lowc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit=land_sub_maskc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit9land_low7c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit;sx32_mod128C56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z7lor_0_rC56Stdlib6ZArith6BinInt1Z8land_0_rC56Stdlib6ZArith6BinInt1Z@land_lor_distr_lC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5CellsBcells_bytes_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A9FX_Layout:file_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A9F_fwritex<rw_cells_appC47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z6shiftrC4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6F_pkit?rw_cells_recastC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>F_printf_iface:topok_stmtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A>F_printf_iface:TOPOK_noneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad1MC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad5mbindC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Monad5implMI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition VF_FRAME : Z := 368.

Ltac chkr_tr C MU := apply (chkr_munch _ _ _ _ _ C MU); intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.
Ltac ictx_tr C MU WM := apply (ictx_munch _ _ _ C MU WM); intros ?x ?Hx; cbn [in_rl ICR outside] in *; unfold kHighShadowEnd in *; lia.

Lemma vf_chkr : forall lo sp Fp m m' p n, chkr m p n -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) -> chkr m' p n.
Proof.
  intros lo sp Fp m m' p n H MU HSH HF. apply (chkr_munch _ m m' p n H MU).
  intros x Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *. lia.
Qed.
Lemma vf_ictx : forall lo sp Fp m m', ictx m -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  kHighShadowEnd + 8 <= lo -> 789456 <= Fp -> Fp + 232 <= 797248 -> ictx m'.
Proof.
  intros lo sp Fp m m' H MU WM HSH HF1 HF2. apply (ictx_munch _ m m' H MU WM).
  intros x Hx. cbn [in_rl ICR outside] in *. unfold kHighShadowEnd in *. lia.
Qed.

Lemma zb_length_k : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.

Lemma arg_ok_vf : forall Fp B BS m m' lo sp sp' ap w a,
  arg_ok Fp B BS m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) ->
  arg_ok Fp B BS m' lo sp' ap w a.
Proof.
  intros Fp B BS m m' lo sp sp' ap w a H Hsp MU HSH HF. destruct a as [s| |i|u|u|d]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HFs & PAD & NZ & D1 & D2 & D3 & D4 & CK). exists slack.
  split; [|repeat (split; [first [assumption | lia]|]); exact (vf_chkr lo sp Fp m m' _ _ CK MU HSH HF)].
  eapply bytes_at_transport; [exact BY | exact MU |].
  cbn [disjoint_from]. rewrite length_app, zb_length_k. cbn [length]. unfold zlength in *. lia.
Qed.
Lemma args_ok_vf : forall Fp B BS m m' lo sp sp' ap ws args,
  args_ok Fp B BS m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' ->
  kHighShadowEnd + 8 <= lo -> (Fp + 232 <= SHADOW_LO \/ SHADOW_HI <= Fp) ->
  args_ok Fp B BS m' lo sp' ap ws args.
Proof.
  intros Fp B BS m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU HSH HF; [destruct ws; exact I|].
  cbn [args_ok] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok_vf; eassumption | apply IH; assumption].
Qed.

Lemma Forall_disjoint_from : forall (W : list (Z * Z)) A N a n,
  Forall (fun iv => snd iv <= A \/ A + N <= fst iv) W -> A <= a -> a + n <= A + N -> 0 <= n -> disjoint_from W a n.
Proof.
  intros W A N a n H Ha Hn Hn0. induction H as [|[lo hi] W' Hiv _ IH]; cbn; [exact I|]. cbn in Hiv. split; [lia | exact IH].
Qed.

Lemma rwc_eq : forall m A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma land_mod_low : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma land_sub_mask : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32 : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof.
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma sx32_mod128 : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof.
ltac2:(KReplay.run1 (kr_t_F_pkit ()) [] "h01zh14__x1h25__x10h35__x11h44__x2h54__x3h64__x4h74__x5h84__x6h94__x7h:4__x8h;4__x9h<1Hh=2H0h>2H1h?3H10h@3H11hA3H12hB3H13hC3H14hD3H15hE3H16hF3H17hG3H18hH3H19hI2H2hJ3H20hK3H21hL3H22hM3H23hN2H3hO2H4hP2H5hQ2H6hR2H7hS2H8hT2H9hU1RhV7__arithhW4__ffhX8__varmaphY5__withZ1qh[2q0h\2q1h]2q2h^2q3h_1rh`2r0ha2r1hb2r2hc2r3hd1wp&0p;1p;2p;3p;4p;6p;7p;8g0000j12Tg000Uj1aTg0013j1mTg00jEj21Tg01^9k203Tg004Yj1GTg01Xej2_Tg00mej20Tg0057j2DTg01^`k20;Tg01_Sk108Tg012dj2QTg00FKj1ZTg013Ej23Tg014?j2NTg008hj25Tg01`<j2RTg0082j2KTg009Dj2ITg01`cj2STg01aIj2TTg01aoj1kTg01bMj2jTg009_j17Tg00:>j2]Tg01bnk20:Tg01cWk309Tg00:gj2iTg01d@j2hTg005Tk107Tg0064j3fTg00;Sk104Tg00<3j2WTg00<Qk102Tg00=Mk101Tg00=kj1|Tg00>Vj2PTg00@Gj1{Tg0044j1LTg01dlj3OTg01eOj3zTg00?\j4VTg00?9j2`Tg00C8j2yTg00CZj2xTg00D4j2wTg00D`j3JTg00E:j3vTg00EYj4uTg01f2j2XTg013bj2gTg01fOj1tTg01Vjj6sTg01h4j1rTg018Zj6eTg00c[j2}Tg01iVj1qTg01kAj1~Tg01l\k300Tg00JFj3\Tg00<oj4pTg00Joj7^Tg00L7j6oTg00@ik305Tg00L[k806Tg00KSj7nTf0R0#2#2p>0<g00M?R1f2R2f1R3'0;J0p=@%20#2#2#2#2#2#2#2p=E1023/X0p=Cg00XmR4/K21530'Ip=>f4R5f3R6'D/02/X3/00p==AJ130p=dAJ104p=?1g23/D09J16p=<1123/00p=B1123/D0p=61162/D3/00p=l1]10p=9B00130p=AA\130p=UA\1309\12p=:P1P2P3P0Cpp=FP2g00NDR7g00NcR8P8g00OCR9P1P3g01mEP0CVg00OcR:F^p=;P3P7P8P8P9P0Eop=[1`10p=8B05130p=HP6P7P8P8P9P2P3P0L06p=4P1P3g00WFP0CVp=YP3P7P8P8P9P0P:F^p=MP2P7P8P8P9P3P0Fnp=c1D309J12p=bg00PCR7#2R:#2R;#2R<$0<R=#2R>#aR?#mP1%a=11?0R@+03RA%G:RB%G>'_RC'0%2>R>#GRD11?3RE/0DRF5@0X01P1%E>#E#ER>#GRG,D@%2>R>#GRH;CG100C?@DFX0120;?0&08?9>@@P1%G=,_B,0E/0D11?2PGPHPG%E>#E#E#E#GR>D=RB/0DR=/d0X01PEPGPHPGP>D=/QD%?DRC#ZRIPBPD13BDP=C<[1NBD154DRB11?6PGPHPGP>D=R=/0DRJ?>JD[1R=D15D4R=11?5PGPHPGP>D=RJ/0DRK,5D1KK4'I[1SJDf5RJ,1?PGPHPGP>D=RK/3D#?\C1TKDf6RK,1?PGPHPGP>D=RL?@DL\C13LDP1f7RL,1?PGPHPGP>D=/0DP1f8RM=B?H/QDf9RN=B?HROPD13OD10ODC<\I1NODf:RO=B?HRI/0DRP?>PD\B1RIDf;RI=B?HRP/0DRQ,5D1KQ4'I\=1SPDf<=B?HRP/3D#?\C1TPDf==B?HRP?@DP\C13PDP1f>RP=B?H/0DP1f?R=,1?/QH%?HRQ#ZRRf@RS,1?RTPH13TH10THC<[1NTH154HRTfA,1?RU/0HRV?>VH[1RUH15H4RUfB,1?RV/0HRW,5H1KW4'I[1SVHfC,1?RV/3H#?\Q1TVHfD,1?RV?@HV\Q13VHP1fERV=B?HP1fFRW=6?G?CHG/Q>%?>RX#ZfGRY=6?G?CHGRZP>13Z>10Z>C<[1NZ>154>fH=6?G?CHGRZ/0>R[?>[>[1RZ>15>4fI=6?G?CHGRZ/0>R[,5>1K[4'I[1SZ>fJ=6?G?CHGRZ/3>#?\X1TZ>fKRZ=6?G?CHGR[?@>[\X13[>P1fLR[,1?PGPHPGP>D=P1fMR\=6?G/QHfNR]=6?GR^PH13^H10^HC<\R1N^HfO=6?GR^/0HRR?>RH\T1R^HfP=6?GR^/0HRT,5H1KT4'I\U1S^HfQ=6?GR^/3H#?\Q1T^HfRR^=6?GRU?@HU\Q13UHP1P?fSRUPGPHClP1g00UORT%k7,j1RRg00V;R_#7R`#7Ra#7Rb#7Rc#7Rd#7Re#7Rf#7Rg#7Rh#9Ri'ARj%9gRg,ARRk%9fRf%9cRc%9`R`,AR1]1_R_'U3:3:20:1D>091_Rl%7h#9Rh%9dRd,AR%9b%9aRa'U5:f9:ik3:g00VZRk'i'h1ARf1ARc1U`_3:9:ig1ARh%9e1ARa,Uc7:d9:jg5:l/ik'h&07T5fT3f&04T1W1M&021RT7F51W1O?FKT7F21W1N?FJT1W1I?FLT7F67F3&011%|1RTPT1P1HR51P14Rk5;T,[TRl%{8R8%L7Rg#8Rj1P1GRd'H%L:Rc#L#89O15%L;#8Ra'H5;TC4P8PTPT1P1>RR=;Tk,[TP8Az1ad%2c#89O1R%8;R;'H5;TC4P8PTPTPlP8%8<9O15%2g#8R5'H9;TjC4P8PTPT1P1DRj,Yk,MTR<P8P1Pkg00M]Rl%8:R:CV,MT1Y:j,MT5cTC4P8PTPTA;Tjk,[TRRP8%Lg#89O1j/H:9;T5C4P8PTPTP<P8P1PkPl1`17R7CV,MT1Y7j,MT5cTC4P8PTPTPRP8%8c9O1j/H79;T;C4P8A;T7:C4C4C4C4C4C4C41yT9P0P2g00WmRTg00XMR9'x1w02=JT9dAv143CubWbXbYX11X41X51X61X71X81X91X:1X;1X21X31g00YKR4\QRQ1D6GPHPIPNC<[P4\X1XOGP>PIPJC<[PJPHPOPMC<\QA>JJD\BP4\CRC1gDIRI=bOK[A>KKD\BAbOIL\C1dLM[[[[[[[^11^41^51^61^71^81^91^:1^;1^21^31P0P2PNP3PSPYP=P]PMfU,1?PWP\PLPPPVPZP[P^PUOBbVbcb^bMbLbKbJbHbbb]bGbFbEbDbCbab\bBbAb@b?bTb`b[bSbRbQbPbOb_bZbNbIb>b=b<PF%tEEsbUPA%r@Ee1}?A,1?%qAEe%~0,1?10@D7@DeWdo"). Qed.
Lemma land_low7 : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_low; lia. Qed.

Lemma flags_noerr_nowr : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.
Lemma flags_noerr_104 : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 104 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 104) with 72.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. exact H.
Qed.
Lemma flags_olderr_72 : forall (flags2 flags : word), Z.land (bv_unsigned flags2) 104 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32)) 72 = 0.
Proof.
  intros flags2 flags H. rewrite Z.land_lor_distr_l. rewrite <- (Z.land_assoc _ 32 72). change (Z.land 32 72) with 0. rewrite Z.land_0_r, Z.lor_0_r.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.

Lemma rw_cells_recast : forall m A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma file_cells_flags_byte : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  rw_cells asegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
  rw_cells asegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until tail. intros FC. unfold file_cells in FC.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Lemma topok_none : topok_stmt TOPOK_none.
Proof. unfold topok_stmt, TOPOK_none. intros. exact I. Qed.

Lemma implM_upd_l {St B} : forall (f : St -> St) (k : unit -> M St B) s Q ms,
  Monad.implM asegs (k tt) (f s) Q ms -> Monad.implM asegs (mbind (mupd f) k) s Q ms.
Proof. intros. exact H. Qed.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require I_lkit.
Ltac2 kr_t_D_clx () := "I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_rangesC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic2ex00C46Stdlib5Lists4List2InI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2or02C47Corelib4Init9Datatypes8list_indK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic4True01I47Corelib4Init5Logic5False00C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivlI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=client_staticK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib7Numbers7BinNums1Z02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=CLIENT_STATICC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9RT_STATICK47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface8SEGTOP_AI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z9ltb_spec0C56Stdlib6ZArith6BinInt1Z3ltbI47Corelib4Init9Datatypes7reflect00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8drv_cellK46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3addc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxCclient_static_introC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A:D_libiface6LIB_FPc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx7LIB_imgC47Corelib4Init5Logic5proj2c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxIoutside_of_not_in_ranges'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Layout<g_read_stagec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx6CLX_FPC47Corelib4Init5Logic5proj1c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx?drv_cell_staticc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx=CLX_FP_staticc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxCclient_static_rangeK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs3CLXK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell02K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx@agree_ranges_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit9agree_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib4Init9Datatypes3nat02C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>ro_cells_agreeK46Stdlib9micromega6VarMap1t01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>rw_cells_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit9stk_agreeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface9SSP_GUARDC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7ERRNO_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7TR_INITI47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Stdio9stdout_st00K47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kitArw_cells_agree_nwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit<stk_agree_nwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_presC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7in_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9in_fframeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit=agree_of_presc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx<CLX_agree_nwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5munchc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx<CLX_FP_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit>agree_of_munchc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx9CLX_agreeC46Stdlib9micromega;ZifyClasses6eq_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_exC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7aclientC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit@agree_of_pres_exC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface:rt_pres_fpc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clxHnot_in_ranges_of_outsideC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit@agree_of_pres_fpC45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega7EnvRing5PExpr07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState<unsigned_litC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MStateCZ_to_bv_bv_unsignedI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waK47Corelib4Init9Datatypes6option01C47Corelib4Init5Peano2ltC46Stdlib5Lists4List9nth_errorC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3mrdC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z8max_specK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04C46Stdlib9micromega;ZifyClasses;rew_iff_revC35stdpp7tactics<f_equal_helpI47Corelib4Init5Peano2le00C46Stdlib5Lists4List>nth_error_NoneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx=stage_static'C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem;wa_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atK46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewK46Stdlib9micromega:ZMicromega;ZArithProof01C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK46Stdlib9micromega=RingMicromega3Op201C56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib5Lists4List6nth_okC47Corelib4Init9Datatypes3appc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx@outside_app_alibc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_clx@drv_cell_not_libC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs:drv_constsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface6io_sspC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7drv_sspC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<stderr_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A7D_iface7GOT_SSPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs<GOT_LLVMINITC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs7S_SHORTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs6S_OVER".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma outside_of_not_in_ranges' : forall W x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; [exact I|]. cbn [outside]. split.
  - intros Hx. apply H. exists lo, hi. split; [left; reflexivity| exact Hx].
  - apply IH. intros (l & h & Hin & Hx). apply H. exists l, h. split; [right; exact Hin| exact Hx].
Qed.

Lemma not_in_ranges_of_outside : forall W x, outside W x -> ~ in_ranges W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H (l & h & Hin & Hx); [destruct Hin|].
  cbn [outside] in H. destruct H as [H1 H2]. destruct Hin as [E|Hin]; [injection E as <- <-; exact (H1 Hx)|].
  exact (IH x H2 (ex_intro _ l (ex_intro _ h (conj Hin Hx)))).
Qed.

Lemma client_static_range : forall x, client_static x -> 0x10000 <= x < SEGTOP_A.
Proof.
  intros x [[lo [hi [Hin Hx]]] _].
  unfold CLIENT_STATIC in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[]]]]]; injection H as <- <-; unfold SEGTOP_A; lia.
Qed.

Lemma client_static_intro : forall x,
  (0xbc4c0 <= x < 0xbc560)
  \/ (0xbc580 <= x < 0xbc5d0)
  \/ (0xbc600 <= x < 0xbc620)
  \/ (0xbc640 <= x < 0xbc660)
  \/ (0xbc680 <= x < 0xbc6a0)
  \/ (0xc0dd0 <= x < 0xc22d8)
  \/ (0x5e7f90 <= x < 0x5f7f90)
  \/ (0x5f7f90 <= x < 0x5f7fc8)
  \/ (0x5f7fe0 <= x < 0x5f7fe8)
  \/ (0x5f8000 <= x < 0x5f8008)
  \/ (0x5f8020 <= x < 0x5f8028)
  \/ (0x5f8040 <= x < 0x5f8900)
  \/ (0x5f8908 <= x < 0x5f8950)
  \/ (0x5f8970 <= x < 0x5f8978)
  \/ (0x5f8988 <= x < 0x618c18)
  \/ (0x618c20 <= x < 0x619d00)
  \/ (0x619d08 <= x < 0x61a238) -> client_static x.
Proof.
  intros x H. split.
  - assert (Hc : (0xbc4c0 <= x < 0xbc6c0) \/ (0xc0dd0 <= x < 0xc22d8) \/ (0x5e7f90 <= x < 0x5f7f90) \/ (0x5f7f90 <= x < 0x61a238)) by lia.
    unfold in_ranges, CLIENT_STATIC.
    destruct Hc as [H1|[H2|[H3|H4]]].
    + exists 0xbc4c0, 0xbc6c0. split; [simpl; left; reflexivity | lia].
    + exists 0xc0dd0, 0xc22d8. split; [simpl; right; left; reflexivity | lia].
    + exists 0x5e7f90, 0x5f7f90. split; [simpl; right; right; left; reflexivity | lia].
    + exists 0x5f7f90, 0x61a238. split; [simpl; right; right; right; left; reflexivity | lia].
  - unfold in_ranges, RT_STATIC. intros [lo [hi [Hin Hx]]].
    simpl in Hin.
    destruct Hin as [E1|[E2|[E3|[E4|[E5|[E6|[E7|[E8|[E9|[E10|[E11|[E12|[E13|[E14|[]]]]]]]]]]]]]]];
    first [injection E1 as <- <-; lia | injection E2 as <- <-; lia | injection E3 as <- <-; lia | injection E4 as <- <-; lia | injection E5 as <- <-; lia | injection E6 as <- <-; lia | injection E7 as <- <-; lia | injection E8 as <- <-; lia | injection E9 as <- <-; lia | injection E10 as <- <-; lia | injection E11 as <- <-; lia | injection E12 as <- <-; lia | injection E13 as <- <-; lia | injection E14 as <- <-; lia].
Qed.

Lemma drv_cell_static : forall x, drv_cell x -> client_static x.
Proof.
  intros x Hx. apply client_static_intro. unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT in Hx. lia.
Qed.

Lemma LIB_img : forall x, in_ranges LIB_FP x -> client_static x /\ ~ drv_cell x.
Proof.
  intros x (lo & hi & Hin & Hx). unfold LIB_FP in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (split; [apply client_static_intro; lia|]);
    unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT; lia|]). destruct Hin.
Qed.

Lemma drv_cell_not_lib : forall x, drv_cell x -> outside LIB_FP x.
Proof.
  intros x Hx. apply outside_of_not_in_ranges'. intros Hin. exact (proj2 (LIB_img x Hin) Hx).
Qed.

Lemma stage_static' : forall x, g_read_stage <= x < g_read_stage + 65536 -> client_static x.
Proof. intros x Hx. apply client_static_intro. unfold g_read_stage in *. lia. Qed.

Section CLXT.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Notation CLX := (CLX OUT_rep ERR_rep XENV LIB).

Definition CLX_FP (x : Z) : Prop := in_ranges IO_FP x \/ in_ranges XENV_FP x \/ in_ranges LIB_FP x \/ drv_cell x.

Lemma CLX_FP_static : forall x, CLX_FP x -> client_static x.
Proof using IO_img XENV_img.
  intros x [H|[H|[H|H]]]; [exact (proj1 (IO_img x H))| exact (proj1 (XENV_img x H))| exact (proj1 (LIB_img x H))| exact (drv_cell_static x H)].
Qed.

Lemma CLX_FP_range : forall x, CLX_FP x -> 0x10000 <= x < SEGTOP_A.
Proof using IO_img XENV_img. intros x H. exact (client_static_range x (CLX_FP_static x H)). Qed.

Lemma agree_ranges_sub : forall (P : Z -> Prop) W m m', agree_on P m m' -> (forall x, in_ranges W x -> P x) ->
  forall a : word, in_ranges W (bv_unsigned a) -> m' a = m a.
Proof using.
ltac2:(KReplay.run1 (kr_t_D_clx ()) ["CLXT"] "h01Hh12HWh22Hah31Ph41Wh51ah61mh72m'h81xp;2p;1p;3g0000j28Tg000Pj17Tg00@\j10Tg00jej11Tg00kCj14Tg00kfj16Tg00lHj35Tg0010j22Tg00mgj23Tg00:oR0p-0[1800#7g00P`#0#0#0R1#0#0#0#1R2#4R3%11#4#6[R1f3R4f1R5f0R635f4/26f6P5O1[^80f51326'2P4P5f21325P6O2O2W2X53W1W0X71W6W4W3o"). Qed.

Lemma CLX_agree : forall so m m', CLX so m -> agree_on CLX_FP m m' -> wmono asegs m m' -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc.
  intros so m m' (H1 & H2 & H3 & H4 & (g & SG) & (v & ER) & RS & (l & LT)) AG WM.
  split; [apply (OUT_loc so m m' H1); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [apply (ERR_loc m m' H2); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [apply (XENV_loc m m' H3); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; right; left; exact Hx]|].
  split; [apply (LIB_loc m m' H4); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; right; right; left; exact Hx]|].
  assert (AGD : forall lo n, (forall x, lo <= x < lo + n -> drv_cell x) -> agree_on (fun x => lo <= x < lo + n) m m').
  { intros lo n Hd. eapply agree_sub; [exact AG|]. intros x Hx. right; right; right. exact (Hd x Hx). }
  unfold drv_cell in AGD.
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); apply AGD; cbn; lia|].
  split; [exists v; apply (rw_cells_agree asegs m m' _ _ ER); [apply AGD; cbn; lia| exact WM]|].
  split; [apply (stk_agree asegs m m' _ _ RS); [eapply agree_sub; [apply (AGD g_read_stage 65536); lia| cbv beta; lia]| exact WM]|].
  exists l. apply (rw_cells_agree asegs m m' _ _ LT); [apply AGD; cbn; lia| exact WM].
Qed.

Lemma CLX_agree_nw : forall so m m', CLX so m -> agree_on CLX_FP m m' -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc.
  intros so m m' (H1 & H2 & H3 & H4 & (g & SG) & (v & ER) & RS & (l & LT)) AG.
  split; [apply (OUT_loc so m m' H1); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [apply (ERR_loc m m' H2); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [apply (XENV_loc m m' H3); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; right; left; exact Hx]|].
  split; [apply (LIB_loc m m' H4); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; right; right; left; exact Hx]|].
  assert (AGD : forall lo n, (forall x, lo <= x < lo + n -> drv_cell x) -> agree_on (fun x => lo <= x < lo + n) m m').
  { intros lo n Hd. eapply agree_sub; [exact AG|]. intros x Hx. right; right; right. exact (Hd x Hx). }
  unfold drv_cell in AGD.
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); apply AGD; cbn; lia|].
  split; [exists v; apply (rw_cells_agree_nw asegs m m' _ _ ER); apply AGD; cbn; lia|].
  split; [apply (stk_agree_nw asegs m m' _ _ RS); eapply agree_sub; [apply (AGD g_read_stage 65536); lia| cbv beta; lia]|].
  exists l. apply (rw_cells_agree_nw asegs m m' _ _ LT); apply AGD; cbn; lia.
Qed.

Lemma CLX_pres_nw : forall so m m' live frames sp, CLX so m -> rt_pres live frames sp m m' -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp H PR. apply (CLX_agree_nw so m m' H).
  apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx. right; left. exact (CLX_FP_static x Hx).
Qed.

Lemma CLX_munch : forall so m m' W, CLX so m -> munch W m m' -> wmono asegs m m' ->
  (forall x, 0x10000 <= x < SEGTOP_A -> outside W x) -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' W H MU WM HW. apply (CLX_agree so m m' H); [| exact WM].
  apply (agree_of_munch _ _ _ _ MU). intros x Hx. apply HW, CLX_FP_range, Hx.
Qed.

Lemma CLX_munch_errno : forall so m m' W, CLX so m -> munch W m m' -> wmono asegs m m' ->
  (forall x, 0x10000 <= x < SEGTOP_A -> ~ (ERRNO_A <= x < ERRNO_A + 4) -> outside W x) ->
  (exists v, rw_cells asegs m' ERRNO_A [C4 v]) -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' W H MU WM HW ER.
  set (FP' := fun x => CLX_FP x /\ ~ (ERRNO_A <= x < ERRNO_A + 4)).
  assert (AG : agree_on FP' m m').
  { apply (agree_of_munch _ _ _ _ MU). intros x (Hx & He). apply HW; [apply CLX_FP_range, Hx| exact He]. }
  destruct H as (H1 & H2 & H3 & H4 & (g & SG) & _ & RS & (l & LT)).
  assert (NE : forall x, in_ranges IO_FP x \/ in_ranges XENV_FP x \/ in_ranges LIB_FP x -> ~ (ERRNO_A <= x < ERRNO_A + 4)).
  { intros x [Hx|[Hx|Hx]] Hn; [apply (proj1 (proj2 (IO_img x Hx)))| apply (proj1 (proj2 (XENV_img x Hx)))|
                                apply (proj2 (LIB_img x Hx))]; left; exact Hn. }
  split; [apply (OUT_loc so m m' H1); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; split; [left; exact Hx| apply NE; left; exact Hx]]|].
  split; [apply (ERR_loc m m' H2); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; split; [left; exact Hx| apply NE; left; exact Hx]]|].
  split; [apply (XENV_loc m m' H3); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; split; [right; left; exact Hx| apply NE; right; left; exact Hx]]|].
  split; [apply (LIB_loc m m' H4); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; split; [right; right; left; exact Hx| apply NE; right; right; exact Hx]]|].
  assert (AGD : forall lo n, (forall x, lo <= x < lo + n -> drv_cell x /\ ~ (ERRNO_A <= x < ERRNO_A + 4)) ->
                  agree_on (fun x => lo <= x < lo + n) m m').
  { intros lo n Hd. eapply agree_sub; [exact AG|]. intros x Hx. destruct (Hd x Hx) as [D1 D2]. split; [right; right; right; exact D1| exact D2]. }
  unfold drv_cell in AGD. unfold ERRNO_A, TP_A, SSP_GUARD, g_read_stage, TR_INIT in AGD.
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); apply AGD; cbn; unfold SSP_GUARD; lia|].
  split; [exact ER|].
  split; [apply (stk_agree asegs m m' _ _ RS); [eapply agree_sub; [apply (AGD g_read_stage 65536); unfold g_read_stage; lia| cbv beta; lia]| exact WM]|].
  exists l. apply (rw_cells_agree asegs m m' _ _ LT); [apply AGD; cbn; unfold TR_INIT; lia| exact WM].
Qed.

Lemma CLX_pres : forall so m m' live frames sp, CLX so m -> rt_pres live frames sp m m' -> wmono asegs m m' -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp H PR WM. apply (CLX_agree so m m' H); [| exact WM].
  apply (agree_of_pres _ _ _ _ _ _ PR). intros x Hx. right; left. exact (CLX_FP_static x Hx).
Qed.

Lemma CLX_pres_ex : forall so m m' live frames sp d n, CLX so m -> rt_pres_ex live frames sp d n m m' -> wmono asegs m m' ->
  (forall x, 0x10000 <= x < SEGTOP_A -> ~ (d <= x < d + n)) -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp d n H PR WM HD. apply (CLX_agree so m m' H); [| exact WM].
  apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PR). intros x Hx. split; [right; left; exact (CLX_FP_static x Hx)|].
  apply HD, CLX_FP_range, Hx.
Qed.

Lemma CLX_io : forall so so' m m' live frames sp, CLX so m -> rt_pres_fp live frames sp IO_FP m m' -> wmono asegs m m' ->
  OUT_rep so' m' -> ERR_rep m' -> CLX so' m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so so' m m' live frames sp (H1 & H2 & H3 & H4 & (g & SG) & (v & ER) & RS & (l & LT)) PR WM O' E'.
  assert (AG : agree_on (fun x => in_ranges XENV_FP x \/ in_ranges LIB_FP x \/ drv_cell x) m m').
  { apply (agree_of_pres_fp _ _ _ _ _ _ _ PR). intros x [Hx|[Hx|Hx]].
    - split; [right; left; exact (proj1 (XENV_img x Hx))| exact (proj1 (proj2 (proj2 (XENV_img x Hx))))].
    - split; [right; left; exact (proj1 (LIB_img x Hx))|]. apply outside_of_not_in_ranges'. intros Hin.
      apply (not_in_ranges_of_outside _ _ (proj2 (proj2 (IO_img x Hin))) Hx).
    - split; [right; left; exact (drv_cell_static x Hx)|]. apply outside_of_not_in_ranges'. intros Hin.
      exact (proj1 (proj2 (IO_img x Hin)) Hx). }
  split; [exact O'|]. split; [exact E'|].
  split; [apply (XENV_loc m m' H3); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; left; exact Hx]|].
  split; [apply (LIB_loc m m' H4); [apply (agree_ranges_sub _ _ _ _ AG); intros x Hx; right; left; exact Hx]|].
  assert (AGD : forall lo n, (forall x, lo <= x < lo + n -> drv_cell x) -> agree_on (fun x => lo <= x < lo + n) m m').
  { intros lo n Hd. eapply agree_sub; [exact AG|]. intros x Hx. right; right. exact (Hd x Hx). }
  unfold drv_cell in AGD.
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); apply AGD; cbn; lia|].
  split; [exists v; apply (rw_cells_agree asegs m m' _ _ ER); [apply AGD; cbn; lia| exact WM]|].
  split; [apply (stk_agree asegs m m' _ _ RS); [eapply agree_sub; [apply (AGD g_read_stage 65536); lia| cbv beta; lia]| exact WM]|].
  exists l. apply (rw_cells_agree asegs m m' _ _ LT); [apply AGD; cbn; lia| exact WM].
Qed.

Lemma CLX_errno_pres : forall so m m' live frames sp, CLX so m ->
  rt_pres_fp live frames sp [(ERRNO_A, ERRNO_A + 4)] m m' -> wmono asegs m m' ->
  OUT_rep so m' /\ ERR_rep m' /\ XENV m' /\ LIB m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp HC Hp Hw.
  destruct HC as [HO [HE [HX [HL _]]]].
  assert (Hagree : forall P : Z -> Prop, (forall x, P x -> client_static x /\ ~ drv_cell x) -> agree_on P m m').
  { intros P HP a Ha. destruct (HP _ Ha) as [Hcs Hnd].
    apply Hp.
    - unfold aclient. right. left. exact Hcs.
    - simpl. split.
      + intro H. apply Hnd. unfold drv_cell. left. exact H.
      + exact I. }
  split; [| split; [| split]].
  - exact (OUT_loc so m m' HO (Hagree (fun x => in_ranges IO_FP x) (fun x H => conj (proj1 (IO_img x H)) (proj1 (proj2 (IO_img x H)))))).
  - exact (ERR_loc m m' HE (Hagree (fun x => in_ranges IO_FP x) (fun x H => conj (proj1 (IO_img x H)) (proj1 (proj2 (IO_img x H)))))).
  - exact (XENV_loc m m' HX (Hagree (fun x => in_ranges XENV_FP x) (fun x H => conj (proj1 (XENV_img x H)) (proj1 (proj2 (XENV_img x H)))))).
  - exact (LIB_loc m m' HL (Hagree (fun x => in_ranges LIB_FP x) (fun x H => LIB_img x H))).
Qed.

Lemma CLX_read : forall so m m' live frames sp bs, CLX so m ->
  rt_pres_fp live frames sp [(g_read_stage, g_read_stage + Z.of_nat (length bs))] m m' -> wmono asegs m m' ->
  bytes_at asegs m' g_read_stage bs -> Z.of_nat (length bs) <= 65536 -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp bs HC Hp Hw Hbs Hlen.
  destruct HC as [HO [HE [HX [HL [HSSP [HERR [HSTK HTR]]]]]]].
  assert (Hagr_io : forall P : Z -> Prop, (forall x, P x -> client_static x /\ ~ drv_cell x) -> agree_on P m m').
  { intros P HP a Ha. destruct (HP _ Ha) as [Hcs Hnd].
    apply Hp.
    - unfold aclient. right. left. exact Hcs.
    - cbn [outside]. split.
      + intro H. apply Hnd. unfold drv_cell. right. right. left. split; lia.
      + exact I. }
  assert (Hagr_drv : agree_on (fun x => drv_cell x /\ ~ (g_read_stage <= x < g_read_stage + 65536)) m m').
  { intros a [Hd Hnr]. apply Hp.
    - unfold aclient. right. left. exact (drv_cell_static _ Hd).
    - cbn [outside]. split.
      + intro H. apply Hnr. split; lia.
      + exact I. }
  assert (Hsub : forall P : Z -> Prop, (forall x, P x -> drv_cell x /\ ~ (g_read_stage <= x < g_read_stage + 65536)) -> agree_on P m m').
  { intros P HP. exact (agree_sub (fun x => drv_cell x /\ ~ (g_read_stage <= x < g_read_stage + 65536)) P m m' Hagr_drv HP). }
  assert (Hstk : stk asegs m' g_read_stage (g_read_stage + 65536)).
  { destruct HSTK as (H1 & H2 & H). split; [exact H1|]. split; [exact H2|]. intros a Ha.
    destruct (H a Ha) as [Hw0 _]. split.
    - exact (Hw _ Hw0).
    - exact (I_lkit.wview_mrd_A m' _ (Hw _ Hw0)). }
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hstk _))))))).
  - exact (OUT_loc so m m' HO (Hagr_io (fun x => in_ranges IO_FP x) (fun x H => conj (proj1 (IO_img x H)) (proj1 (proj2 (IO_img x H)))))).
  - exact (ERR_loc m m' HE (Hagr_io (fun x => in_ranges IO_FP x) (fun x H => conj (proj1 (IO_img x H)) (proj1 (proj2 (IO_img x H)))))).
  - exact (XENV_loc m m' HX (Hagr_io (fun x => in_ranges XENV_FP x) (fun x H => conj (proj1 (XENV_img x H)) (proj1 (proj2 (XENV_img x H)))))).
  - exact (LIB_loc m m' HL (Hagr_io (fun x => in_ranges LIB_FP x) (fun x H => LIB_img x H))).
  - destruct HSSP as [gg Hg]. exists gg.
    assert (E8 : Z.of_nat (cells_size [C8 gg]) = 8) by reflexivity.
    apply (ro_cells_agree asegs m m' SSP_GUARD [C8 gg] Hg). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E8 in H2.
    unfold SSP_GUARD, g_read_stage in *. split.
    + unfold drv_cell. exact (or_intror (or_introl (conj H1 H2))).
    + intros [Hc1 Hc2]; lia.
  - destruct HERR as [v Hv]. exists v.
    assert (E4 : Z.of_nat (cells_size [C4 v]) = 4) by reflexivity.
    apply (rw_cells_agree_nw asegs m m' ERRNO_A [C4 v] Hv). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E4 in H2.
    unfold ERRNO_A, TP_A, g_read_stage in *. split.
    + unfold drv_cell. exact (or_introl (conj H1 H2)).
    + intros [Hc1 Hc2]; lia.
  - destruct HTR as [v Hv]. exists v.
    assert (E1 : Z.of_nat (cells_size [C1 v]) = 1) by reflexivity.
    apply (rw_cells_agree_nw asegs m m' TR_INIT [C1 v] Hv). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E1 in H2.
    unfold TR_INIT, g_read_stage in *. split.
    + unfold drv_cell. exact (or_intror (or_intror (or_intror (conj H1 H2)))).
    + intros [Hc1 Hc2]; lia.
Qed.

Lemma outside_app_alib : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof using.
  intros W1 W2 x. induction W1 as [|[lo hi] W1 IH]; intros H1 H2; simpl in *.
  - exact H2.
  - destruct H1 as [Hn H1']. split; [exact Hn | apply IH; assumption].
Qed.

Lemma CLX_libio_nw : forall so m m' live frames sp, CLX so m -> rt_pres_fp live frames sp (LIB_FP ++ IO_FP) m m' ->
  LIB m' -> OUT_rep so m' -> ERR_rep m' -> CLX so m'.
Proof using OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros so m m' live frames sp HC Hp HLm HOm HEm.
  destruct HC as [HO [HE [HX [HL [HSSP [HERR [HSTK HTR]]]]]]].
  assert (Hdrv : forall x, drv_cell x -> outside (LIB_FP ++ IO_FP) x).
  { intros x Hd. apply outside_app_alib.
    - exact (drv_cell_not_lib x Hd).
    - apply outside_of_not_in_ranges'. intro H. exact (proj1 (proj2 (IO_img x H)) Hd). }
  assert (Hagr : agree_on drv_cell m m').
  { intros a Ha. apply Hp.
    - unfold aclient. right. left. exact (drv_cell_static _ Ha).
    - exact (Hdrv _ Ha). }
  assert (Hsub : forall P : Z -> Prop, (forall x, P x -> drv_cell x) -> agree_on P m m').
  { intros P HP. exact (agree_sub drv_cell P m m' Hagr HP). }
  assert (HXm : XENV m').
  { apply (XENV_loc m m' HX). intros a Ha. apply Hp.
    - unfold aclient. right. left. exact (proj1 (XENV_img _ Ha)).
    - exact (outside_app_alib LIB_FP IO_FP _ (proj2 (proj2 (proj2 (XENV_img _ Ha)))) (proj1 (proj2 (proj2 (XENV_img _ Ha))))). }
  split; [exact HOm | split; [exact HEm | split; [exact HXm | split; [exact HLm | ]]]].
  refine (conj _ (conj _ (conj _ _))).
  - destruct HSSP as [gg Hg]. exists gg.
    assert (E8 : Z.of_nat (cells_size [C8 gg]) = 8) by reflexivity.
    apply (ro_cells_agree asegs m m' SSP_GUARD [C8 gg] Hg). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E8 in H2.
    unfold drv_cell. exact (or_intror (or_introl (conj H1 H2))).
  - destruct HERR as [v Hv]. exists v.
    assert (E4 : Z.of_nat (cells_size [C4 v]) = 4) by reflexivity.
    apply (rw_cells_agree_nw asegs m m' ERRNO_A [C4 v] Hv). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E4 in H2.
    unfold drv_cell. exact (or_introl (conj H1 H2)).
  - apply (stk_agree_nw asegs m m' g_read_stage (g_read_stage + 65536) HSTK). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. unfold drv_cell. exact (or_intror (or_intror (or_introl (conj H1 H2)))).
  - destruct HTR as [v Hv]. exists v.
    assert (E1 : Z.of_nat (cells_size [C1 v]) = 1) by reflexivity.
    apply (rw_cells_agree_nw asegs m m' TR_INIT [C1 v] Hv). apply Hsub.
    intros x Hx. destruct Hx as [H1 H2]. rewrite E1 in H2.
    unfold drv_cell. exact (or_intror (or_intror (or_intror (conj H1 H2)))).
Qed.

End CLXT.

Lemma CLX_io_ssp : forall (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep XENV LIB : mem -> Prop) so m,
  CLX OUT_rep ERR_rep XENV LIB so m -> drv_consts m -> io_ssp m.
Proof. intros OUT_rep ERR_rep XENV LIB so m (_ & _ & _ & _ & (g & G) & _) DC. exact (drv_ssp m g DC G). Qed.

Ltac io_ssp_tac AFD :=
  lazymatch goal with
  | |- io_ssp ?mm =>
      first [ assumption
            | match goal with H : ssp_cells mm |- _ => exact H end
            | match goal with H : CLX _ _ _ _ _ mm |- _ =>
                match goal with HA : ART _ _ mm |- _ => exact (CLX_io_ssp _ _ _ _ _ mm H (AFD _ mm HA)) end end
            | match goal with G : ro_cells asegs mm SSP_GUARD [C8 ?g] |- _ =>
                match goal with HA : ART _ _ mm |- _ => exact (drv_ssp mm g (AFD _ mm HA) G) end end ]
  end.

Lemma io_ssp_pres_fp : forall (W : list (Z * Z)) live frames sp m m',
  (forall x, SSP_GUARD <= x < SSP_GUARD + 8 -> outside W x) ->
  io_ssp m -> drv_consts m' -> rt_pres_fp live frames sp W m m' -> io_ssp m'.
Proof.
  intros W live frames sp m m' HW (g & _ & G) DC P. exists g. split; [exact (proj1 (proj2 DC))|].
  apply (ro_cells_agree asegs m m' _ _ G). apply (agree_of_pres_fp _ _ _ _ _ _ _ P). intros x Hx. cbn in Hx.
  split.
  - right; left. apply client_static_intro. lia.
  - apply HW. unfold SSP_GUARD. lia.
Qed.

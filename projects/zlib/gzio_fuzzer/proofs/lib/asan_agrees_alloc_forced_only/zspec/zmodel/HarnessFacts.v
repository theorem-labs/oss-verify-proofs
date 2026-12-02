(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/HarnessFacts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 116 of its 240 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/zspec/zmodel/HarnessFacts.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface DeflateState Trees DeflateLz Deflate
  TreeModel FillWinModel DeflInitLib InflateState Inftrees InflateFast InflateArms Inflate HarnessKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessFacts () := "C47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog5M_indC46Stdlib5LogicHFunctionalExtensionalityIfunctional_extensionalityC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog5mbindC47Corelib4Init5Logic8eq_ind_rI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog1M00K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog1M01I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog1M02K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog1M03K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog1M04K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00c6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts?sbind_kcont_retc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts>mbind_ret_r_hfC47Corelib4Init9Datatypes3fstC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface2SMC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5sbindC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6siterZC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface4sretC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5kcontc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts>siterK_nat_addC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface;sbind_assocC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface:siterK_natc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts>siterK_pos_natC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface:siterK_posC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface3arrI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6zhooks00I47Corelib4Init9Datatypes3sum00C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6PArith6BinPos3Pos6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums8positive00c6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts;siterZ_stepc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts:siterZ_natC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6sloopZI47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt5Pos2Z:pos_is_posC56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01c6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts;sloopZ_stepC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit7ho_failI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01C56Stdlib6ZArith6BinInt1Z4to_NC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit4hs_oC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit7ho_garbC56Stdlib6ZArith6BinInt1Z3addC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5mul32K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit6hevent02K47Corelib4Init9Datatypes4list02K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit3hst01K47Corelib4Init9Datatypes4prod01C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit6h_garbC47Corelib4Init9Datatypes3sndC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit8h_mallocC56Stdlib6ZArith6BinInt1Z4of_NC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit6h_freeK6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6zhooks01C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6zallocc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts6hgrantI47Corelib7Numbers7BinNums1N00I6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit7horacle00I6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit6hevent00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel4Prog3blkI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit3hst00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel:HarnessKit8hz_hooksC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_wsizeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_wbitsC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5shl32C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_wsizeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_whaveC56Stdlib6ZArith6BinInt1Z3lebC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9is_windowC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_wnextC56Stdlib6ZArith6BinInt1Z3ltbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3subC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface8arr_blitC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState;iset_windowC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_wnextC56Stdlib6ZArith6BinInt1Z3eqbC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_whavec6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts7uw_coreC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6wrap32I6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState=inflate_state00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState=is_window_blkC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState?iset_window_blkc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts8uw_freshc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts9zalloc_hzC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate<updatewindowC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iarr_u8_ofC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7RESTOREC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState3w_sC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState3w_rC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState6ir_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState3w_cC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState<ic_avail_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7is_modeC47Corelib4Init9Datatypes3orbC47Corelib4Init9Datatypes4andbC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9ic_outbufC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState;ic_next_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_totalC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState;ic_total_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState>icset_total_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState<ic_total_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState?icset_total_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState6ir_retC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_modec6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts:leave_tailC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_checkC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState;icset_adlerc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts?updatewindow_hzC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate9inf_leavec6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts4hansc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts;inf_leave_pc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts5hstepC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface6wrap64C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_totalC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7is_wrapC56Stdlib6ZArith6BinInt1Z4landC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState5ir_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState;ic_avail_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface9arr_sliceC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8is_checkC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel;InflateArmsBUPDATE_CHECK_bytesC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7is_lastC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7is_bitsC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState?icset_data_typeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState=zret_of_icallC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface8Z_FINISHI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState5icall00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState4TYPEC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState4LEN_C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState5COPY_C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface4Z_OKI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface4ZRet00I6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState2iw00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState3BADC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState5CHECKC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface;Z_BUF_ERRORC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState3MEMC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface;Z_MEM_ERRORC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7InflateAinflateStateCheckC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState>icall_of_zcallK6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState5iregs01K6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState2iw01C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState4LOADC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7ir_haveC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState8irset_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7ir_leftC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9irset_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9irset_retC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState6wset_rC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel;InflateArms8inf_loopc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts<inf_leave_hzC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate9inflate_mc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts9inflate_pI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5ZCall00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface>Z_STREAM_ERRORI6ARocqVerifyHarness?AgentSubmission5zspec6zmodel;InflateArms5istop00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState6TYPEDOC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate@inflateResetKeepC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_backC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_saneC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_dmaxC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_lastC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState=iset_havedictC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_flagsC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate4auxpC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_headC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_holdC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_bitsK6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState7codeptr01C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState<iset_lencodeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState=iset_distcodeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_nextC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface@zs_set_total_outC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface?zs_set_total_inC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface:zs_set_msgC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface<zs_set_adlerC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate<inflateResetK47Corelib4Init9Datatypes4bool02I6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5zstrm00C6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState4HEADC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState4SYNCC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface8MSG_NULLC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel7Inflate=inflateReset2c6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts9iinit_preK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z6shiftrC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface5zfreeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel6ZIface8arr_makeC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9iset_wrapC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState:iset_wbitsc6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts;iinit_statec6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<HarnessFacts>ireset_head_okC6ARocqVerifyHarness?AgentSubmission5zspec6zmodel<InflateState9DEF_WBITS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.


Lemma mbind_ret_r_hf : forall {A} (m : M A), mbind m (fun a => MRet a) = m.
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "h01bh11ah21Hh31kh41mh52IHh61Ah72H0h82bsh91ch:1fp;1p;2p;4p;3p;6p;5p;7p200R0g0000R1p4p710p8P0g000NR2p4p7210p8P0g000kR3p4p710p8P0g001gR4p4p7210p8P0g002iR5p4p710p8P0P5p4p7210p8P0g003eR6p4p710p8g004Cj12Tg005=j23TP5j41Tg0067j30Tg006Qj24Tg006kj16Tg007Pj1>Tg007nj1=Tg008Qj1<Tg0091j35TP6j6;Tg009kj2:TP4j59Tg00:ej27j1ATP2j68TP1j6@TP3j7?Tf0R3#2f1R1%21f2R2#2R4P2P2P3f3R6/33X12R5C1;03W41323R7,44P2P2P7P5C1=047eX11g00;_#6#6#6#>#=#<%26R7P6P6P3f4R8/33X16R9C1;03%28R:P1f5R;#2A5;63A5;6230X4:A5821R<,4:P8P8P113;3X18R=C1P3E;P8P8P<P=C1=0:<eW5X34W8g00<D1:23R<,44P2P2P<P5C1=04<eW9g00<bR<P4[P6P6P1P3O1R4P9C1=074\<P<P7P8P8P2P3O1P=C1X0<R=P1P4X0<D9P:^0<?0=11408A0088A00;;f7R=#2R:^0<P=P=P;P3O1f8R4/33X1=C1X0<;08P:P4P4f6P3O1f9R8/33X14C1X0<R2,7=R5P517=;%24R4\<P4]3R5P:P3P8P8P=P3O1f:/33X18C1X0<O1X:5%A=R=P=145=E8P4^0<P:P=P2P;P3E8E@W7W2P3O1b2P3O1b2P6P61761R6P9C1=076eW5W3P3F?W4X60o"). Qed.

Lemma sbind_kcont_ret : forall {St A B} (m : SM St (A + B)), sbind m (kcont (fun a => sret (inl a))) = m.
Proof.
  intros St A B m. extensionality st. unfold sbind. cbv beta.
  transitivity (mbind (m st) (fun p => MRet p)); [| apply mbind_ret_r_hf].
  f_equal. extensionality p. destruct p as [[a|b] s]; reflexivity.
Qed.

Lemma siterK_nat_add : forall {St A B} m n (step : A -> SM St (A + B)) a,
  siterK_nat (m + n) step a = sbind (siterK_nat m step a) (kcont (siterK_nat n step)).
Proof.
  induction m as [|m IH]; intros n step a; [reflexivity|].
  cbn [Nat.add siterK_nat]. rewrite sbind_assoc. f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity].
  cbn [kcont]. apply IH.
Qed.

Lemma siterK_pos_nat : forall {St A B} p (step : A -> SM St (A + B)) a,
  siterK_pos p step a = siterK_nat (Pos.to_nat p) step a.
Proof.
  induction p as [q IH|q IH|]; intros step a.
  - assert (E : siterK_pos q step = siterK_nat (Pos.to_nat q) step) by (extensionality x; apply IH).
    cbn [siterK_pos]. rewrite E. rewrite Pos2Nat.inj_xI. cbn [siterK_nat].
    f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity]. cbn [kcont].
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    symmetry. apply siterK_nat_add.
  - assert (E : siterK_pos q step = siterK_nat (Pos.to_nat q) step) by (extensionality x; apply IH).
    cbn [siterK_pos]. rewrite E. rewrite Pos2Nat.inj_xO.
    replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    rewrite siterK_nat_add. reflexivity.
  - cbn [siterK_pos]. change (Pos.to_nat 1) with 1%nat. symmetry. exact (sbind_kcont_ret (step a)).
Qed.

Lemma siterZ_nat : forall {St A B} n (step : A -> SM St (A + B)) (dflt : A -> B) a,
  siterZ n step dflt a
  = sbind (siterK_nat (Z.to_nat n) step a) (fun r => sret (match r with inl a' => dflt a' | inr b => b end)).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "p'0h01ri001rh11pi011ph21Ah31Bh42Sth51ah64dflth71nh81sh94stepi022a'i031bi041zp;2p;7p;1p;6p;3p;5p100=BR0p4p710R1p100>Pp4p710R2p8P1p10000p4p710R3p8P1p1000Np4p7210R4p8P1p1001gR5p4p710R6p8P1P5p4p7210R5p8P1p1002iR7p4p710R8p8P1P7p4p7210R7p8P1p100?]R9p4p7210p8P1g00@:R:p4p710R;p8P1g00A5R<p4p710R=p8P1g00B3R>p4p710R?p8P0p4p7210R@P2p8P@P3p8P@P4p8P@P6p8P@P5p8P@P8p8P@P7p8P@P9p4p710R9p8P@P:p4p7210RAp8P@g00C2RBp4p7210RCp8P@P<p4p7210RDp8P@P<p4p73110REp8P@p100CoRFp4p7210RGp8P0p4p73110R0P2p8P0P3p8P0P4p8P0P6p8P0P5p8P0P8p8P0P7p8P0P9p8P0PAp8P0PCp8P0PDp8P0PEp8P0PFp4p73110RFp8p100DmR7p4p7210R8P3p8P8P6p8P8PAp8P8PDp8P8PEp8P8p100F:R2p4p7210RHp8P8P2p4p73110RIp8P8P2p4p741110RJp8P8PGp8P8g00G>RKp4p7210RLp8P7p4p710RMP;p8PMP=p8PMP2p4p710p8PMP?p8P7p4p73110R7P3p8P7P6p8P7PAp8P7PDp8P7PEp8P7PHp8P7PIp8P7PJp8P7PFp8P7PKp4p73110RJp8g00HARIp4p7210RHP3p8PHP@p8PHP6p8PHg003eR@p4p710R2p8PHP8p8PHPAp8PHPDp8PHPEp8PHPGp8PHPLp8PHg00INRGp4p7210p8PIp4p710R8P1p8P8PMp8P8P;p8P8P=p8P8P?p8PIp4p73110RMP3p8PMP0p8PMP6p8PMP7p8PMPAp8PMPDp8PMPEp8PMPFp8PMPJp8PMPGp4p73110p8p201RFPHp8PFPAp8PFPDp8PFPLp8PFP>p4p7210p8p200RLP8p8PLP;p8PLP=p8PLP?p8p202R?PMp8P?PAp8P?PCp8P?PDp8P?PEp8P?PJp8P?P>p4p73110p8p100JQp4p70RJP2p8PJP9p8PJPAp8PJPCp8P:p4p7211RCg0067RJp4p710p8PCP3p8PCP4p8PCP5p8PCP2p8P=P;p8PEPAp8p100KMp4p710P;p8g00LNR;j25TP:j20TP>j76Tg00Lmj13TPKj62TPBj37TP<j51TPJj34Tg006Qj28Tg00MMj1<Tg00Moj19TPGj6;TPIj6:TP@j6>Tg00NMj1=Tg00<DR@f2RIf4RGf3RJ/5I'0[PJ\JP@f7R@f5R<'0P@f6RBP<f0RKPJPIf1R>F6P@15B<R:P<P@PBP<%3KPJP>E2f8RAP;P@PBP@PKPGPKO1PKn20011000002101021010377BX0:D134PJ10BGR:PB15<GREPGPBP<PGg00NkR=#3PIPKE2P;PBP<PBPKPJPKO1PKn20011000002101021010397@<X0ED1RE'8PBP<PGP=PIP>PKF6=4:Eeg00OIRE15@BR:,0AR=PAP@PB%<KPGPIE2f9R2/0@P215A@RCP@PKf:P;P2PAP2PKPBPKO1PKn20011000002101021010377AX0CR5D1P2PCP@P2PAP@%9>#3P<PJE2P5D134X8=10ABR=PAP:PBPAP@PB%9KR5#3PGPIE2P;PAP@PAPKP<PKO1PKn200110000021010210103972@X0:R2D1R<'8PAP@PBPKPGPIE;PAP@PBPKPGPIE:E>PAP@PBP5PGPJPIF6=4=<eW1PKO1PAP:PBPAP@PB%=KR:#3PGPIE2P2D1R2,8=PAP@PBP:PGPJPIF6=4=2eX1EPKO1n011040003001010110101X5GW6W9W7X3?X2FX4Lo"). Qed.

Lemma siterZ_step : forall {St A B} n (step : A -> SM St (A + B)) (dflt : A -> B) a, 0 < n ->
  siterZ n step dflt a = sbind (step a) (fun r => match r with inl a' => siterZ (n - 1) step dflt a' | inr b => sret b end).
Proof.
  intros St A B n step dflt a H. rewrite siterZ_nat.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. cbn [siterK_nat].
  rewrite sbind_assoc. f_equal. extensionality r. destruct r as [a'|b]; [| reflexivity].
  cbn [kcont]. rewrite siterZ_nat. reflexivity.
Qed.

Lemma sloopZ_le0 : forall {St A} n (step : A -> SM St (bool * A)) a, n <= 0 -> sloopZ n step a = sret a.
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "p'0h01Hh14__p1h24__x1h31pi001ph41Ah52Sth67__arithh74__ffh88__varmaph95__with:1ah;4cstrh<1nh=4stepi011zp;2p;5p;3p;1p;4p;6p;7p;8p100OnR0p4p7210R1p10000p4p710R2p8P1p1001gp4p710R3p8P1p100Q8R4p4p7210p8P1g00@:R5p4p7210R6p8P1p100A5R7p4p7210R8p8P1p100F:R9p4p7210R:p8P1P9p4p73110R;p8P1p100CoR<p4p7210p8P1p100G>R=p4p7210p8P1p100B3R1p4p7210p8P0p4p710R>P4p4p710p8P>P5p4p710R?p8P>g00C2R@p4p710RAp8P>P9p4p710p8P>g00RAR>p4p710RBp8P0p4p73110R0P2p8P0P3p8P0P4p4p73110p8P0P6p8P0P@p4p7210R4p8P0P8p8P0P7p4p73110p8P0P:p8P0P;p8P0P9p4p741110p8P0P<p4p73110p8P0P=p4p73110p8P0P1p4p73110p8p201R1P6p8P1P4p8P1P>p4p7210p8p200R4P?p8P4PAp8P4PBp8g00S@j2LTP5j21Tg00S`j20TP>j56TP@j32Tg0067j34Tg006Qj25Tg00Moj13Tg00T<j1?Tg00Tdj2:Tg00U@j1=Tg008Qj1<Tg00U`j2;Tg00V>j1KTg00V\j1JTg00WGj2ITg00Wjj2DTg00XMj49Tg00Y8j1CTg00YZj6BTg00Z>j2ATg00Z`j2@Tg00[Lj3ETg00[kj4FTg00NMj1GTg00\]j7HTg00]Aj8>Tf1R@g00]eR>g00^DR5P5g00^dRBf0RAg00_DFHp=7f3R?P>P5P5PBf2R6P@PAG>p=8g00<DR0g00<bR=/L6,1?\@g00NkR<,06P010A<f7R9f6R;'1P9P;P@f4R:P?D6A29;?34]0P?10<<f5R7,1;A2;76'5W0g00OIR7%3A/0<%?@%3@,:<p-0R8g00_dR3#=%<31;0@%K0%J0R3P01I0<R2g00`Pg00;_,D0RCC9,73%C5RDP3P0PCg00a7P2C9,73PDP3P>P5P5PBP?EBC8C81A3BPAP6g00a^R3,5=1@A6=4=3dAE0<@CFb7b8b9X20W11:<A10@<P?[[^20^18PAf:R8f9R0'1P8P0%3?R?P9P;D6A280;34P?P@P6O4b6b;W0W3PAO1%GA/0<f8R</19A2<9:'5W0X37PAO1n011010003001010010100PAO1W0X:6W=W<X41X54o"). Qed.

Lemma sloopZ_step : forall {St A} n (step : A -> SM St (bool * A)) a, 0 < n ->
  sloopZ n step a = sbind (step a) (fun r => if fst r then sloopZ (n - 1) step (snd r) else sret (snd r)).
Proof.
  intros St A n step a H. unfold sloopZ at 1. rewrite siterZ_step by exact H. cbv beta.
  rewrite sbind_assoc. f_equal. extensionality r. destruct r as [[|] a']; reflexivity.
Qed.

Definition hgrant (o : horacle) (k : Z) : option Z := if ho_fail o k then None else Some k.

Lemma zalloc_hz : forall o n log bad items size,
  zalloc hz_hooks items size (mkHS o n log bad)
  = MRet (match hgrant o n with Some k => Some (Z.to_N k, ho_garb o k) | None => None end,
          mkHS o (n + 1) (HEmalloc (mul32 items size) (hgrant o n) :: log) bad).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "p'0h01bi001bh15itemsh21sh34sizeh43badh51gh63logh71nh81oh91ph:1ri011ri021ki031xp;1p;2p;4p;3p;5p100b>R0p4p7210R1p10000p4p710p8P1p1001gp4p710p8P1g00?]R2p4p7210p8P1p100OnR3p4p7210p8P1P3p4p73110p8P1g00@:R4p4p7210p8P1g00C2R5p4p7210p8P1g00A5R6p4p7210p8P1P6p4p73110p8P1p100F:R7p4p7210p8P1P7p4p73110p8P1P7p4p741110p8P1p100B3R8p4p7210p8P1P8p4p73110p8P1p100RAp4p7210p8P0p4p710R0P3p4p710p8P0P4p4p710p8P0P5p4p710p8P0P7p4p710p8P0p100Cop4p710p8g008Qj1STg00cHj2RTg00S@j24Tg00dLR0j1;Tg004Cj1QTP4j2OTg00Y8j1ATg00dnj20Tg00ePj19Tg00enj1GTg00foj2:TP5j4>j3CTg00Moj1PTg00h3j2=Tg00hPj2<Tg00iNj26Tg00jSj38Tg00k3j42Tg00l5j41Tg005=j27Tg0067j35Tg006Qj2@Tg00lUj2Mj1HTP2j3LTg00mXj3KTg002ij4ITP6j5?Tg00n5j1JTg00o:j1FTg00oXj1ETg010[j3NTg011\j5BTg012[j2DTg013`R6f2R2f1R5f0R4C1p=3g014>g00<DR7g015DR3#Sg00<bR1f5R8f4R9'RR:P1P1g016IR;P7\7R<'4#;g017CR='4#QR>P0P7146<R6#;R?,O=R@P1%;7RAP4%A7RBf6RC,07n0100000020000RDP=P?%95RE%G4/:553<,06P4C>X2=%A6RF9C=?RGn10110100021010200f7g00;_#PRH,=Cf3RI/<2/6D=838P9C2RJO114?=RKP?P=P0P7P?PD%94RDf8/:453<,06PFn10110300021010200PJC1'735P4P?P=PFPC1=8HRJ1<25RL/6B=839PIC2C1,7K,@>P?P=%981:C853<,06PCPJ1078,6L=839PIC2C1,7K,@>n0110000020000b0P0P7P@P1PAP:PB1079n0100000020000RB14<=R:PK1M54P=P?%92AL<=453<,06AK<=4C>X9:CIX2=PGn10110100021010200P81=9HRH1<54R:/6B=83IP2C2R1O1P?P=P0P7P?PB1:C493<D,06RDPFn10110300021010200P1C1,7KRC55>eP0P7P@PBP=P<P?%H4A3<E4,069C=?X5<D?R<PGn10110100021010200P1O1=5>CeP=P=PAP?%J:P0P7P@P4P<PGn10110100021010200X:AD?X37X17%F4#EX0;5N=P5P4P8P9PIP2C2R;DB=5>CeP=g018EP5P4P;DBP?P=P0P7P?1D89R9PDPFn10110300021010200P8PH16:9=83IP2C2C1,7K55>eX37X17W4W6W7W8o"). Qed.






Definition dend_events (s : deflate_state) : list hevent :=
  let f (ob : option blk) := match ob with Some b => [HEfree (Z.of_N b)] | None => [] end in
  [HEfree (Z.of_N (ds_self_blk s))] ++ f (ds_window_blk s) ++ f (ds_prev_blk s) ++ f (ds_head_blk s) ++ f (ds_pending_buf_blk s).




Section Init.
  Variables (o : horacle) (n : Z) (log : list hevent) (bad : bool).
  Variables (zc : ZCall) (level method wb memLevel strategy : Z).
  Hypothesis Hn : 0 <= n.
  Hypothesis Hok : di_bad level method wb memLevel strategy = false.

  Let cs := cs_init zc.
  Let WS := Z.shiftl 1 (di_wb9 wb).
  Let HS := Z.shiftl 1 (memLevel + 7).
  Let LBS := Z.shiftl 1 (memLevel + 6).

  Definition dinit_events (r0 rw rp rh rb : option Z) : list hevent :=
    [HEmalloc (mul32 LBS LIT_BUFS) rb; HEmalloc (mul32 HS 2) rh; HEmalloc (mul32 WS 2) rp;
     HEmalloc (mul32 WS 2) rw; HEmalloc (mul32 1 SIZEOF_deflate_state) r0].

  Definition init_state : deflate_state :=
    sLM (ho_garb o n) (ho_garb o (n + 1)) (ho_garb o (n + 2)) (ho_garb o (n + 3)) (ho_garb o (n + 4))
        (Z.to_N n) (Z.to_N (n + 1)) (Z.to_N (n + 2)) (Z.to_N (n + 3)) (Z.to_N (n + 4))
        cs (di_wrap wb) (di_wb9 wb) memLevel (di_level level) strategy method.

  Let gr (r : option Z) : option (blk * (Z -> Z)) :=
    match r with Some k => Some (Z.to_N k, ho_garb o k) | None => None end.

  Let s1 := s_setup (ho_garb o n) (Z.to_N n) cs (di_wrap wb) (di_wb9 wb) memLevel.
  Let s5 := s_pb (s_lbs (s_hd (s_prv (s_win s1 (gr (hgrant o (n + 1)))) (gr (hgrant o (n + 2)))) (gr (hgrant o (n + 3)))) memLevel)
                 (gr (hgrant o (n + 4))).






End Init.


Definition uw_core (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  let s := if is_wsize s =? 0
           then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
           else s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      s.

Lemma uw_core_run : forall {St : Type} (s : inflate_state) (src : arr) (end_ copy : Z) (st : St),
  (let s := if is_wsize s =? 0
            then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
            else s in
   if is_wsize s <=? copy then
     let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
     sret (Some (iset_whave (iset_wnext s 0) (is_wsize s)))
   else
     let dist := wrap32 (is_wsize s - is_wnext s) in
     let dist := if copy <? dist then copy else dist in
     let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
     let copy := wrap32 (copy - dist) in
     if negb (copy =? 0) then
       let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
       sret (Some (iset_whave (iset_wnext s copy) (is_wsize s)))
     else
       let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
       let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
       let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
       sret (Some s)) st
  = MRet (Some (uw_core s src end_ copy), st).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "p'0h01sh11bi001bh24copyh34disth42Sth54end_h63srch72stp;1p;2p;6p;3p;4p200R0g00C2R1p4p710p8g019Jj10Tg00Moj1TTg01:Qj1DTg01;Xj2KTg01<Vj2JTg01=_j21Tg01>hj2PTg00dLj1STg00S@j2GTg004Cj1HTg00@:j2@Tg01?Ej15Tg01@Mj12Tg01ATj28Tg01B1j1ITg01BOj2CTg01Blj6?Tg01Cmj2ATg01E7j26TP1j3MTg01F@j2BTg01F]j1FTg00l5j4<Tg005=j2>Tg0067j3ETg006Qj2LTg01Gdj4RTg00dnj2OTg01Hjj1NTg00h3j2QTf0R1g00NkR2'Bp=;1612p=3f5R3g00<DR4f4R5P2f3R6f2R7f1R8'CP1E?'Ap=:g01IiR9/O19M78p=71C81#Np=41O91p==1Q81#Np=9g00JQg00<bR:P9%05#;g00;_#TR;%D5'K,J5#3/12P5n0100000020000R<#0R=/P8R>P:P:%S9R?f7R@'GRA#HRBP:f8RC/@?RDP1P:P9f6RE#0#;%DE,K;,JE#3/12PEn0100000020000RF%5FRGP3P5%0FRHPHE:RI#3%0I'1RI97@?P:PDP:P4%2FRD,4HRH,86P6PHn0100000020000RH,46RJ#;#IRKP4PGPDP31C56PHE?,AFRF%5FP3P5PJPJE:RD/6J%0D'1RD#=RJ9M@?P:P9P:P9%2F/9H,6FRF#2%0F'B%3FPFn0100000020101RF#FRG%0F'819GH,1FPFn0100000020101RF#=RG9M@?n0100000020101n0100000020001P7O1P?P@P:P9P1PIP:P9PKPDPFn0100000020101n0100000020001#=P7C<,>A3EP11G?ERF#HP?PEP:P9%03#;%D3,K;,J3#3/12P3n0100000020000RD%5DP5P6%0DRKPKE:RI#3%0I'1#=P8C<,>F'LP:P4%2D,4KRK,87P7PKn0100000020000,47#;#IP:P:1G?CRK#HP:f9/@?P1P:P9%0@#;%D@,K;,J@#3/12P@n0100000020000R2P4%52%22R;PE1C35RDP:P4%02/4;R;,85P5P;n0100000020000R;E?'AR2%52PEP3145;RFPFE:RI/6F%0I'1RI97C?P:P9P:P9%22/9;,62R2#2%02'B%32P2n0100000020101R2#FRF%02'819F;,12P2n0100000020101R297C?n0100000020101P6O1P?PCP:P9P1PIP2n0100000020101#=P6C<,>K3EP1P?P@PJP7C<,>A,LBP?P@PGP7C<,>A,LBn0110001020101b1n0110001020001b11G?3RB#HRAP:1@E?RGP>P<%5<RJP6P7P=P=E:RK#3%0K'1RK973?P:PGP:P4%2<RG,4=R=,88P8P=n0100000020000R=,48R2#;#IRIP4PJPGP61C78P=E?,A<RG%5GP6P7P2P2E:RJ/62%0J'1RJ973?P:P9P:P9%2G/9=,6GRG#2%0G'B%3GPGn0100000020101RG#FR2%0G'8192=,1GPGn0100000020101RG973?n0100000020101n0100000020001P1O1P?P3P:P9P>PKP:P9PIPJPGn0100000020101n0100000020001#=P1C<,>B3EeP<P9P:1@@?%01R</P7P1%51P5P6P<P<E:P9%31RG/1<97@?b0%21RJ,4<P4P:P41861P6P1n0100000020000P4P4%57%27PEPDP1E?,A7P91438P4P:f;RD/@?%;1#IP8%58PCP@P1P1E:P91618/1<97D?b0%28/97,68P9P:P91BJ<PGP1n0100000020000P9P:P9%F1R:/8<19:5,11P1n0100000020000P9f=?7?1b0b0b0n0100000020000b2b0b3b3n0100000020000b0P1O1P?P3P5P6P7P8CR#=P1C<,>B5EAeX75X24X54W6X09X40o"). Qed.

Definition uw_fresh (s : inflate_state) (b : blk) (g : Z -> Z) : inflate_state :=
  iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))).


Lemma updatewindow_hz : forall o n log bad s src e c,
  updatewindow hz_hooks s src e c (mkHS o n log bad)
  = match is_window_blk s with
    | Some _ => MRet (Some (uw_core s src e c), mkHS o n log bad)
    | None => MRet (match hgrant o n with
                    | Some k => Some (uw_core (uw_fresh s (Z.to_N k) (ho_garb o k)) src e c)
                    | None => None
                    end,
                    mkHS o (n + 1) (HEmalloc (mul32 (shl32 1 (is_wbits s)) 1) (hgrant o n) :: log) bad)
    end.
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) [] "p'0h01si001sh11pi011ph21bi021bh31mi031mh42soi042soh51Ah61Bh72b0h81fh92o0h:1ri051rh;3badh<1ci061ch=1eh>1ki071kh?3logh@1nhA1oi081ohB3srci091ai0:2bsi0;1gi0<5mbindi0=1xi0>1yi0?1zp%0p&0p;1p;2p;4p;5p;6p;3p;7g008Qk101Tg01K7k100Tg00dLR0j1\Tg00S@R1j2YTg004CR2j1^Tg00@:j2~Tg00Moj1vTg011\j4ij5yTg01LCj2STg01Cmj2ITg00Y8j1fTg00A5j5nj6hTg019Jj13Tg01>hj2WTg01?Ej1ATg01@Mj1?Tg01ATj26Tg01BOj2JTg01F]j1:Tg00k3j4MTg01Gdj4XTg012[j2gTg00ePj1]Tg00foj2PTg01MQj3aTg00h3j2HTg00hPj2OTg0067j34Tg006Qj2TTg01E7j2KTg00l5j4`Tg00dnj2DTg00?]j3mTg00mXj3lTg00C2j4Zj3kTg002iR3j4_Tg0091j3|Tg009kj2{Tg00:ej2zTg01NXj6xTg003ej6wTg01O`j7uTg01:Qj1tTg01;Xj2rTg01Pfj3sTg01F@j2dTg01<Vj2qTg01=_j2[Tg01Blj6bTg01Hjj1cTg01B1j1pTg005=j2jTg00iNj2oTg00jSj3}Tg017CR4f1R5g01IiR6f0R7'D3kp=@%t7,r5p=7g016IR8/D7p=Vg00NkR9=s57p=R1D67p=UAk457p=e%37/d9p=E1q57/K9/[9p=Cf5R:g00<DR;f4R<P9f3R=f2R>/J5P7Eb'Ip=B1K59%37'[p=N1J57#cp=01d79#pp=GP;P<P=P>P5P7Eb,I:p=8P;%A<P9P=1J>5P7Eb,I:p==1K>5%37'[p=F%?5/H7#c,K>p=>%?5%37'dp=91K79p=2%37,65p=<1H57#c,[>p=;P>P41D65P7C`,j=p=1P:P<g015DR91o=>;}5P7CMp=LP>P4P5P7C`,j=p=5%37,[5,D6p=Qg014>&019g00<bR9g00JQ&00=S00%\8P0P8%\6R?/Y4R@#^RAP4P?P?P0P81~4?RBP7f6RC,@?RDP4P;\;RE,Y8RF#\RGP?P4g018ERHg00;_#vRI/7:RJPICiP0PFP?P7P1P8PEP?P7f9RK%V5RL'S17IKRM,R7'I#Un200110100012010210;RN%f6ROn10110500021010100,e?X:GDnn10110=00021010200P0P6PBP7P9PBP9P6%E717I7,C7P7n0100000020000RP#3RQ/W<PP%APRRPCP:PQPQEBRS/NS,@?P9PBP9P;%?PRS,0QRT,6<P<PTn0100000020000RU,0<RV#GPPPRPSPC1J:<RWPUE8RXPXPCP:PVPVE=RY?FVY,@?P9P6P9P6A>XXURX/9X%2XPXn0100000020101RX#:RY/<XA;XYUPXn0100000020101,@?n0100000020101n0100000020001RX1e?ORYn10110400021110000X4?PKf8RUf7RVPCCMEhP0P8PAP7P@P?PCP:P<P=CXf:RZPKPUPVCMR[C1R\P@P?P0P;P?1gKUR]%]7R^1PZ75aCP:P<P=CX#UPOn10110=00021010700PK1HUIS011OJIS02P]PVPCELC5R]n10110=0002101020034P7P9P6%EC17ICRJ,CCPCn0100000020000R_#3R`/W=RaP9P9P9PBP7P@P?P9P6%EK1CKMPKn0100000020000Rb%AbRcPUPV%3bRdPdEBRe#2/QeP7C5X04P9PBP9P;P9P6%EU17IURe,CUPUn0100000020000Rf#3Rg%?fRh'0Ri,6:P:Pin0100000020000Ri,0:Rj#GRkP@P?PbPc%?bRbPU1JVCRcP9P;10dbRb,6CPCPbn0100000020000RbE8RdPdPUPV10CbRlPlE=Rm?FlmRmP7C1X04P@P?P9P6P9P6A>ddbRd/9d%2dPdn0100000020101Rd#:Rl/<dA;dlbPdn0100000020101RdP7C1X04n0100000020101n0100000020001f<Rlf;RbPZPKCMRnO1P@P?P9P6P7Pf%AfRoPVPCPgPgEBRg/NgP9P6PkPfPoPhPV1JC:RhPiE8RoPoPVPCPjPjE=Rf?FjfRfP9P6P9P6A>ooiRo/9o%2oPon0100000020101Ro#:Rj/<oA;ojiPon0100000020101Ron0100000020101n0100000020001PnC154AP7P@P?P9P6%EV17IVRj,CVPVn0100000020000Ri%AiRkPCP:%3iRgPgEBRp#2/QpRpPbPZPKPUCMC5,TAP9P;%?iRq,0gRg,6<P<Pgn0100000020000Rg,0<Rr#GP9P9P9PBP7P@P?P9P6%EZ17IZRs,CZPZn0100000020000Rt%At%?tRuPK1JUVRvP9P;%3t/0uRu,6VPVPun0100000020000RuE8RtPtPKPU10VuRwPwE=Rx/Kw/QxP7C5X04P@P?P9P6P9P6A>ttuRt/9t%2tPtn0100000020101Rt#:Rx/<tA;txuPtn0100000020101P7C1X04n0100000020101f=RtPlPbPZCMRxO1P@P?P9P6P7PmPdn0100000020101PxC154AP7P@P?PfPnC1,TAP@P?PoPnC1,TAn0110201020101b7n0110201020001b7P9PBPaP@P?PpP7C5X04P9PBP9P;%?_Rp,0`Rn,6=P=Pnn0100000020000Rn,0=Ro#GRfP@P?PiPkPqPCPWPgE8RqPqPCP:PrPrE=Rk/Kr/QkP7C5X04P@P?P9P6P9P6A>qqgRq/9q%2qPqn0100000020101Rq#:Rk/<qA;qkgPqn0100000020101P7C1X04n0100000020101n0100000020001P[O1RqP@P?P9P6PaP_%A_RaP:P<P`P`EBR`/N`P9P6PfP_PaPpP:1J<=S03PnE8RpPpP:P<PoPoE=Ra?FoaP9P6P9P6A>ppnRp/9p%2pPpn0100000020101Rp#:Ra/<pA;panPpn0100000020101n0100000020101n0100000020001P[C154AeA4Aq\eP4P?P?PDP0P6PBP7P9PB1WQ:PPPRPVPCPQPQEBRD/ND,@?P9PBP9P;16:TP:PTn0100000020000RD,0:Rq#GPPPRPSPVPhPDE8RpPpPVPCPqPqE=Ra?Fqa,@?P9P6P9P6A>ppDRp/9p%2pPpn0100000020101Rp#:Ra/<pA;paDPpn0100000020101,@?n0100000020101n0100000020001RpPYn10110400021110000X4?P[Eh=4A\eX28P7O11YG4R\#^R[g013`Ra/YERD#\Rq/Y4PqP0P;Pq1gUVRnPaPEP^1PK7RoC`,DD%fDR_n10110=00021010700PU1HVI17I<Rf/OIPnPCP:ELS04C5R`P@P@P\P@P7P4P?P0PFP?AmG47RkPNPOn10110500021010100AlG47RgCZX1\C_P0P6PBAm?47RrPXPYn10110400021110000Al?47RiO1X1@C_=4A]X3[Pn%\;P0P;P3p4p710R[P3p4p7210R3%^5R]%^>Rx\>RdPx]8]3]6]5P2P=%^=P5P5P7O1R2PCP:P<P7P>O49|<51{=7PCP:P<P2P>O4X29,z=n1011030004101092010:1071010610107X8dX3]X63X5[p?100210<R[P@P@P4P?P0PFP?P0P;PqP7PaPEP^1Pb7RaC`,DDP_n10110=00021010700PNPOn10110500021010100PZ1HKI1OJIP7PUPVELRJCZP0P6PBP1P?P4P?P7P5n200110100012010=10>RNPpPYn10110400021110000P1P?P4P4P7P7n200110100012010=10>RpO1X1@O4P@P?P0P;P?P7AaV^aPCP:P<CX#UR_POn10110=00021010700PJC554AP7P9P6%V^,SV1Raj'IRa#E17Ia,CaPan0100000020000RJ#3RD/W<RqP9P9P9PBP7P@P?P9P6%]=#V,SZf>R3/P=/Rs'IR]#E17I],C]P]n0100000020000R]%A]RdPKPU%3]R2P2EBRx#2/QxP7C5X04P9PBP9P;P9P6%]>#V,SK1Pt>/RM'IRx#E17Ix,CxPxn0100000020000Rx#3Rm%?xRu'0Rw,6CPCPwn0100000020000Rw,0CRy#GRzP@P?P]Pd%?]R]PKPvP9P;102]R],6VPVP]n0100000020000R]E8R2P2PKPU10V]RvPvE=Rd?FvdRdP7C1X04P@P?P9P6P9P6A>22]R2/92%22P2n0100000020101R2#:Rv/<2A;2v]P2n0100000020101R2P7C1X04n0100000020101n0100000020101Pt1HlI1OMI1D;>PbPZELRMO1P@P?P9P6P7Px%AxRvPUPVPmPmEBRm/NmP9P6PzPxPvPuPUPcPwE8RuPuPUPVPyPyE=Rv?FyvRvP9P6P9P6A>uuwRu/9u%2uPun0100000020101Ru#:Ry/<uA;uywPun0100000020101Run0100000020101n0100000020101PMC154AP7P@P?P9P6%]5#V,SU1Pl5/Re'IRy#E17Iy,CyPyn0100000020000Ry%AyRwPVPC%3yRxPxEBRz#2/QzRzPl1HbI1OeI1D;5PZPKELC5,TAP9P;%?yRm,0xRx,6:P:Pxn0100000020000Rx,0:R]#GP9P9P9PBP7P@P?P9P6%]<#V,Sbf?/P<17Ib'R'IR{#E17I{,C{P{n0100000020000R{%A{%?{R|PZ1JKUP9P;%3{/0|R|,6UPUP|n0100000020000R|E8R{P{PZPK10U|R}P}E=R~/K}/Q~P7C5X04P@P?P9P6P9P6A>{{|R{/9{%2{P{n0100000020101R{#:R~/<{A;{~|P{n0100000020101P7C1X04n0100000020101P31HtI1OsI1D;=PlPbELRlO1P@P?P9P6P7PdP2n0100000020101PlC154AP7P@P?PvPMC1,TAP@P?PuPMC1,TAn0110201020101b2n0110201020101b2P9PBPqP@P?PzP7C5X04P9PBP9P;%?JRz,0DRM,6<P<PMn0100000020000RM,0<Ru#GRvP@P?PyPwPmPVPhPxE8RhPhPVPCP]P]E=Rm/K]/QmP7C5X04P@P?P9P6P9P6A>hhxRh/9h%2hPhn0100000020101Rh#:Rm/<hA;hmxPhn0100000020101P7C1X04n0100000020101n0100000020101Pb1HZI1OjI1D;7PKPUELRjO1RZP@P?P9P6PqPJ%AJRqPCP:PDPDEBRD/NDP9P6PvPJPqPzPCPWPME8RWPWPCP:PuPuE=Rz?FuzP9P6P9P6A>WWMRW/9W%2WPWn0100000020101RW#:Rz/<WA;WzMPWn0100000020101n0100000020101n0100000020101PjC154AeP@P?P_PjC5R_94AZeP[P@P@P4P?%UaPjCZP0P6PBPNP9PB1WQCPPPRPUPVPQPQEBRj/Nj,@?P9PBP9P;16CTPCPTn0100000020000Rj,0CRa#GPPPRPSPUPcPjE8RcPcPUPVPaPaE=RZ?FaZ,@?P9P6P9P6A>ccjRc/9c%2cPcn0100000020101Rc#:RZ/<cA;cZjPcn0100000020101,@?n0100000020101n0100000020001PYn10110400021110000PpO1X1@O4=4A_eX>;P7O1P@P?POPKQ01Q02%f;PVPCELRKC5R_,TAP[P@P@P4P?POPKCZP0P6PBPNPXPYn10110400021110000PpO1X1@O4=4A_en10110801021110?01b9P@P@P\P@P`P4P?P0PFP?PkP1P8PEP?P71SUL1R7e'I#Un200110100012010210;RePOn10110500021010100PgCZX1\C_P0P6PBPrP9PB1WQ=PPPRP:P<PQPQEBRQ/NQ,@?P9PBP9P;16=TP=PTn0100000020000RT,0=RQ#GPPPRPSP:Q03PTE8RSPSP:P<PQPQE=RR?FQR,@?P9P6P9P6A>SSTRS/9S%2SPSn0100000020101RS#:R9/<SA;S9TPSn0100000020101,@?n0100000020101n0100000020001RSPYn10110400021110000PiO1X1@C_P@P?P0P;P?PnAa:^oP<P=P>CX#UPOn10110=00021010700Q04C5Ro54AeP4PHPfPIPUPVPCP:CMRnDyPUPVPCP:PfPIExEwP4P?P?P4PGP?P4PHPfPICiP0PFP?P7PePOn10110500021010100,e?X:GDnP0P6PBP7PSPYn10110400021110000X4?PnEh=4Aoen10110801021110201b9P4PHP=P>P5P7PVPCP:P<CMFuP0P8PAQ00P@P?P<P=P>P5CXPnC1P@P?P0P;P?1gVCR?1PU79a<^P=P>P5CX#UPOn10110=00021010700PV1HCI17I=/OIP?P:P<ELC5n10110=0002101020054AeX<;X=;WBX06W;W?X@;WAo"). Qed.

Definition leave_tail (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
  let in_ := wrap32 (ir_in r - ic_avail_in c) in
  let out := wrap32 (ir_out r - ic_avail_out c) in
  let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
  let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
  let s := iset_total s (wrap64 (is_total s + out)) in
  let '(s, c) :=
    if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
      let v := UPDATE_CHECK_bytes s (is_check s)
                 (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
      (iset_check s v, icset_adler c v)
    else (s, c) in
  let c := icset_data_type c
             (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
              (if is_mode s =? TYPE then 128 else 0) +
              (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
  let ret := if (((in_ =? 0) && (out =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK)
             then Z_BUF_ERROR else ir_ret r in
  (s, zret_of_icall c ret).

Definition leave_need (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : bool :=
  negb (is_wsize s =? 0) ||
  (negb (ir_out r =? ic_avail_out c) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

Section InflP.
  Variable iv : ivariant.

  Definition inf_leave_p (ans : option (blk * (Z -> Z))) (flush : Z) (w : iw) : (inflate_state * ZRet) * option Z :=
    let w := RESTORE w in
    let s := w_s w in let c := w_c w in let r := w_r w in
    let '(so, asked) :=
      if leave_need flush s c r then
        match is_window_blk s with
        | Some _ => (Some (uw_core s (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c))), None)
        | None => (match ans with
                   | Some (b, g) => Some (uw_core (uw_fresh s b g) (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c)))
                   | None => None
                   end, Some (mul32 (shl32 1 (is_wbits s)) 1))
        end
      else (Some s, None) in
    (match so with
     | None => (iset_mode s MEM, zret_of_icall c Z_MEM_ERROR)
     | Some s' => leave_tail flush s' c r
     end, asked).

  Definition inflate_p (ans : option (blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (flush : Z)
    : (inflate_state * ZRet) * option Z :=
    let c := icall_of_zcall zc in
    if inflateStateCheck s then ((s, zret_of_icall c Z_STREAM_ERROR), None)
    else
      let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
      let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
      let w := LOAD w in
      let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
      let '(stop, w) := inf_loop iv flush w in
      match stop with
      | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
      | SLeave => inf_leave_p ans flush w
      end.

  Definition hans (o : horacle) (n : Z) : option (blk * (Z -> Z)) :=
    match hgrant o n with Some k => Some (Z.to_N k, ho_garb o k) | None => None end.

  Definition hstep (o : horacle) (n : Z) (log : list hevent) (bad : bool) (asked : option Z) : hst :=
    match asked with
    | Some size => mkHS o (n + 1) (HEmalloc size (hgrant o n) :: log) bad
    | None => mkHS o n log bad
    end.

  Lemma inf_leave_hz : forall o n log bad flush w,
    inf_leave hz_hooks flush w (mkHS o n log bad)
    = let '(res, asked) := inf_leave_p (hans o n) flush w in MRet (res, hstep o n log bad asked).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) ["InflP"] "p'0h01bi001bh11pi011ph22o0h31si021sh42b0h53badh65flushh71ki031kh83logh91mh:1nh;1oi041oh<2soi052soh=1wi063ansi075askedi081ci091gi0:3resi0;2s'i0<4sizei0=1xi0>1zp%0p&0p;1p;2p;6p;4p;3p;7p;8p;5g008Qk10OTg01Qoj1CTg01S5j1ITg019Jk109Tg01T7j1>Tg01U9j1|Tg01V>j1=Tg01W@j1yTg01F@j28Tg01XKj1DTg01ATj2xTg01B1j1BTg01YQj2mTg01Ynj2iTg00S@R0j2MTg004Cj1}Tg00dLR1j1lTg00@:j2{Tg01ZLj12Tg01[Tj13Tg01O`j6zk70LTg00k3j4JTg00?]k30ETg01\^j1wTg00h3j21Tg006kj1KTg00Moj1eTg01]ej1\Tg01^oj2XTg01`<j1_Tg01aGj2^Tg01BOj2?Tg01bUj1NTg01cZj2hTg00mXk30MTg002ij4cTg01K7j1tTg00Y8j1rTg00l5j40Tg012[j2bTg00ePj1qTg00foj2YTg00dnj2ZTg01MQj3LTg01dbj4aTg0067j3@Tg01Gdj4fTg01ekj2kTg01g4j2jTg006Qj2[Tg01h>k80KTg003ek60JTg00C2k40Ik30:Tg00A5k60DTg01iLk50CTg01jOk20@Tg01kRk30<Tg01l\k50;Tg01Hjj1pTg01m`j1nTg01n_j2vTg01ohk108Tg020nk207Tg021Lk10=Tg022Pk106Tg023Zk40>Tg024\k10?Tg025ck305Tg0273k10ATg0289k10BTg029?k204Tg02:Mj2uTg01:Qk103Tg01;Xk202Tg00hPk20GTg00iNk20HTg00jSk301Tg005=j2sTf0R2g00NkR3'8#Bp=~f1R4#B/i2p>00g02;YR5,82p>0N%|4%y2'?#pp=Fg01IiR6/Z2p=gg017CR7@0:42p=6%n2,v4p=d1823p=Qf2R8$080074/83#B/i2p=P&0=4&062'?#pp=H1142#np=5g00<DR9P8P4P2H0>p=]&0?4>0582p=4P6g02<ZR:f3R;/k81j42C0p=<P6P:P4P2C0p=;&0A2/83#Bp=Tg02=`,82p=Ug02>c,84g02?f,82'mp=Sf4R<&0B;/18/14/12+04p=V18;3/i81845'mg02@j,82'ip=RP6g02AgR5P81u42C0p=9P;P8P4P2Cf,Z6p=A&034-02800G2p=W1Z92p=`f5R=P<g015DR>20H;8<014P2CJp=:P8P7P4P2C0,s;p=7%w4/12#n,v8p=EP8P7P4P2C0,s;9@=<p=GP<P7P6P5P;1u84C0P2C0,s=p=OAL=<;P8P4P2Cfp=o1?42#pp>0Fg014>&0O>g00<bR>g02Bf%C2R?#IR@$09#~%>?#|S00%=?S01#yS02'8%D@R?g02Ci'x+00g02Dk,x?&0N4#B'm'i'mS03P>P>1M65R5/M7R?#}RA%l6RB/M7RCP?P>1{7BS04P2P7g018ES05%C8RD#IRE%=DRF#2RG%3FRH%>DRD/FFRIEz%gERJ,6Bn0100000020000f7RKf6RLP=P<CJS06O1P1P61{75RMB0EB72S07P0P6P:PMP>1M6:RN%w2RO%C<RP#>RQ%=PRR'FRS'1,d2RTg00;_RU#K#KRV#eRW%QSS08#BRX3PPT%\R1HQRS09'5,XRRY%_Y/5S'^RY#2%3Y/?S;]SS0:94TTRZPYPZC<1;TYn0100000020100P2P4P>P9%T4%KV#K#K#KRV#eRTP3n0100000020000P>P9%D4RZ#U%KVRV#eR[P3n0100000020000P>P91SZZ%KV#eRVP3n0100000020000DVRZP>P9%CLR\#>R]%=\R^'HR_1F]^R`#QS0;PK%N]RaCRg02EoRbPan0100000020000S0<594S0=,65S0>n200110=000120102108%C;Ra#IRcg02G3Rd'h%=aReg02H5Rf39S0?,65n10110500021110200B0MB72S0@O1X1CS0ACcP0P5%l9RgPAP0PBPg1M5gS0BP>1MBgS0CP2P1g016IRhQ0C%tEPBPgPc%2eS0D%3eS0E%>aRa/FeRiCA%r9RjC0PBPgP1P9\9Rk,MhRlPBP1P9%llS0F1bKLS0Gg013`Rm/MkRnPmPk%q2Rof8Rp/Y2S0HC0'Z%rlS0In10110=00021010300P0PhPkPBP2%C=Rq#IRr?L42%=qRs#2S0J%3sS0K%>qRq/FsRtCAn2001101000120100109%r6Run10110600021010100S0L%eURU?WEUS0M#`C0n10110=00021010000S0NPBPgPJPjC0n0100000020000P5PgP1P6P5P4PLP2PsPqCaS0O%IPRP/hd?9RfS0Pn10110500021010;00P2C0RJn200110=000120105107P?P5P4P1P9P7P2f:Rvf9Rw/1US0QP21bvwPpPKE:PwPpPKPLCJRxn10110700021010<00C7Ryn200110=00012010:1073@P2%}CRzP1PhPz%C4R{#IR|#tR}PCPBPEPGPHPICAQ06C7PCPBP1P9PB1bL=R~1YK29LEoPGPHPICAPun10110=00021010300PL11=UAWU|UP~P<P;E:C7n10110=00021010000PCP?P2Q0ACcP0P5PgPAP0PBPgQ0BQ0NPJn200110=000120105107Pyn200110=00012010:1075@AX9zP}%lhP1PhPCP?P1PhPzP2PCPBPP%2RRz%3RR}PSCfRy#gS0NPxC7S0RPCPBP1P9PB1bpKS0S1Yw2S0T9LPoPzP}PSCAPun10110=00021010300Pp11KUS0UAWUcUS0VQ0SPLP=E:C7n10110=00021010000P1P6PMQ07P0P6P:PMP>PN11Ot,d2R}%QtS0W#BS0X7PWP}%\s1HqsS0Y'5,XsRz%_z/5t'^Rz#2%3z/?t;]tRJ94}}R~PzP~C<1;}zn0100000020100P>P9%CKR}#>R~%=}RH'HS0Z1F~HRG#QPp%N~R~CRPbP~n0100000020000994ZS0[,65S0\n200110=000120102108S0]Q0P,65S0^n10110500021110200Q0@O1X1CCcP0P5PgPAP0PBPgQ0BP1PhQ0CP2PBPgQ0NPjC0PBPgP1PlPBP1P9Q0FQ0SPmPkPoQ0TC0,ZnQ0In10110=00021010300P0PhPkPBP2%I\R\?L42%2^S0T%3^S0NP`CAn2001101000120100109Pun10110600021010100Q0V#`C0n10110=00021010000P5PgP1P6P5P4PKP2P^P]Ca1hrd?9sfS0_n10110500021010;00P2C0n200110=000120105107P?P5P4P1P9P7P2f;R]11vUS0`P21b]vPwPpE:PvPwPpPKCJS0an10110700021010<00C7n200110=00012010:1075@AP2AEyySRS?PWXS0bP>P>PAP0P6P:PMP>PNP2P\Q0TQ0NP`CfRX?EX`RX%\^/5_,X^R^%_^/5`'^R^#2%3^/?`;]`R_94XXR~P^P~C<1;X^n0100000020100S0cP>P9%CpRX#>R~%=XRX'H1F~X#QPw%N~R~CRPbP~n0100000020000994ZR~,65S0dn200110=000120102108P]PvPwPpCJRXO1P?P5P0P6P:P5Q0cP~n200110=000120102108PXEGP2P?P5PrQ0JQ0KPtCfRX?EXtRXA4XXJS0c'kR~Q0c,jzP~P>P9%T~PTP3n0100000020000P>P9%D~R~#UP[P3n0100000020000P>P91S~~PVP3n0100000020000DVP>P9Q0YQ0WPL%NqR~CRPbP~n0100000020000R~Q0aEO,[AP?P5PXPzPXP>P9%TXPTP3n0100000020000P>P9%DXRX#UP[P3n0100000020000P>P91SXXPVP3n0100000020000DVP~Q0aEO,[An0110001020101b4PAP0P6P:PMP>PNQ0bPSQ0:94SSRXPYPXC<1;SYn0100000020100RSQ0>n200110=000120102108PxO1RYP?P5P0P6P:P5PSQ0=n200110=000120102108PxEGeP?P5P=PyPRPQCaPxC7Rx9@AYePCP?Q0RP1P6PMQ07P0P6P:PMP>PN11O`,d2RYQ0;#B7PWPYA4YY_RRP^PRC<1;Y^n0100000020100Q0dn200110=000120102108Q0_,65n10110500021110200Q0@O1X1CCc=@AxeX0hP2O1Q0GPgP1P9PAP1P6PMP1P9PBP2PrPo1Yv2RxQ0JQ0KPtEoRY#gPun10110=00021010300Q0]Q0^n10110500021110200Pw11pUAWUPUP2PKPLE:RPO1P?P5P1P6P5P1PlPBP1P9Q0FP2PmPkPoPxC0,ZnQ0In10110=00021010300P0PhPkPBP2%I}R}?L42%2HRx%3HRRPGCAn2001101000120100109Pun10110600021010100Q0OQ0Pn10110500021010;00PPEGP2AEYYtRtQ0X7PWRPP>P>PAP0P6P:PMP>PNP2P}%q8f<Ry/Y8PxPRPGEoRR?ERGRR%\HQ0Z'5,XHRH%_H/5G'^RH#2%3H/?G;]G94RRRGPHPGC<1;RHn0100000020100RHP>P9%CwRR#>RG%=RRR'H1FGR#QPv%NGRGCRPbPGn0100000020000994ZRG,65n200110=000120102108Py11]UAWU}U%`8PvPwE:R}O1P?P5P0P6P:P5PHPGn200110=000120102108P}EGP2P?P5P\%q41Y]4Q0TQ0NP`EoR}?E}`R}A4}}_R_'kR`1j^_P`P>P9%T`PTP3n0100000020000P>P9%D`R`#UP[P3n0100000020000P>P91S``PVP3n0100000020000DVQ0<P]Q0`AWU\U%`4PwPpE:RwEO,[AP?P5P}P^P}P>P9%T}PTP3n0100000020000P>P9%D}R}#UP[P3n0100000020000P>P91S}}PVP3n0100000020000DVQ0<PwEO,[An0110001020101b0PAP0P6P:PMP>PNPPPtA4ttJRJPzPJC<1;tzn0100000020100RtQ0\n200110=000120102108PvQ0QAWUrU%`2PpPKE:RrO1RvP?P5P0P6P:P5PtQ0[n200110=000120102108PrEGePAPvP?P5PLPYPsPqCaPrEGeX79P2O1P?P5Q0?PpQ0UQ0VPjPLP=E:C7,[An10110401021110>00b2PAPCP?PCPBP1P9PBQ0GQ0H9LcoQ0DQ0EPiCAPun10110=00021010300PK11LUQ0MQ0GP=P<E:RrC7Q0ACcP?P5P1P6P5Q0LP<P2PePaCaRq1hEd?9FfRsn10110500021010;00PrEGen10110401021110001b2P7Q05P|%={Rr#2RY%3rRv%>{R{/FrRtPLP=P<P;CJRzK0LPLP=P<P;P|PYPvPtL0KJ0JAE||tRJ%~t7PWRPP>P>PAP0P6P:PMP>PNP2AEcciRw%\e1HaeR}'5,XeRe%_e/5i'^Re#2%3e/?i;]iR^94wwR\PeP\C<1;wen0100000020100RwP?P5P8P4P8P>P9%T8PTP3n0100000020000P>P9%D8R\#UP[P3n0100000020000P>P91S\\PVP3n0100000020000DVR\Q0<P2EOX37n200110=000120102108PpPKPLP=CJR]O1P?P5P0P6P:P5PwA94Z~R~n200110=000120102108P]EGP2P?P5AEEEIRE%\F1HDFR]'5,XFRF%_F/5I'^RF#2%3F/?I;]IRw94EER`'kR_1jF`P_P>P9%T_PTP3n0100000020000P>P9%D_R_#UP[P3n0100000020000P>P91S__PVP3n0100000020000DVP>P9P]%QIR]P;%NDRDCRPbPDn0100000020000RDQ06EO,[AP?P5PEPFPEP>P9%TEPTP3n0100000020000P>P9%DERE#UP[P3n0100000020000P>P91SEEPVP3n0100000020000DVPDQ06EO,[An0110001020101b0PAP0P6P:PMP>PNPPPJ%\r1H{r'5,XrRP%_P/5t'^RP#2%3P/?t;]t94JJRDPPPDC<1;JPn0100000020100RPP?P5P8P\P>P9Q09Q08P=%NQRQCRPbPQn0100000020000RQP2EOX37n200110=000120102108PzO1R\P?P5P0P6P:P5PPP>P9P}%QiR}P<%NaRaCRPbPan0100000020000994Zn200110=000120102108PzEGeP?P5P8P|PrP{CaPzC7R{9@A\ePCP?P7PB%g|PzH0IP1P6PMQ07P0P6P:PMP>PN11Oi,d2Rz%B}7PWPzA4zz^R^PeP^C<1;zen0100000020100165~n200110=000120102108165sn10110500021110200Q0@O1X1CCc=@A{en0110001020101b0P7PBP5P>Q04Q03P7Q05P@Q01#2Q01#3Q00Q02+0FEz%g@R{,6Bn0100000020000P1P6PMP2P0P6P:PMP>PN11OI,d2RO%B]7PWPOA4OOwRwPFPwC<1;OFn0100000020100A94ZQ,65n200110=0001201021081h|d?9rf,65n10110500021110200X<BP=P<P;P8CJR8J0DP0P5PgPAP0PBPgQ0BP>Q0CQ03P1PhQ0C%t@PBPgP|PYPvPtCAPjC0PBPgP1PlPBP1P9Q0F1b=<PmPkPo1YL2C0,ZnQ0In10110=00021010300P0PhPkPBP2ALc42Q0DQ0EPiCAn2001101000120100109Pun10110600021010100AWU@U#`C0n10110=00021010000PBPgP{PjC0n0100000020000P5PgP1P6P5P4PqPsn10110500021010;00P2C0n200110=000120105107P?P5P4P1P9P7P2PpQ0UP2Q0SPLP=E:Q06n10110700021010<00C7n200110=00012010:1075@AeP7Q05P4P2P8I0CP0P5PgPA20@=<@0<42P?P5P4PKPLP=P<P2I0;C7n200110=00012010:1075@AeW=X69W5W8X:9W;o"). Qed.

  Lemma inflate_hz : forall o n log bad s zc flush,
    inflate_m iv hz_hooks s zc flush (mkHS o n log bad)
    = let '(res, asked) := inflate_p (hans o n) s zc flush in MRet (res, hstep o n log bad asked).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) ["InflP"] "p'0h01bi001bh13badh25flushh33logh41mh51nh61oh71pi011ph82rci022rch91sh:4stopi034stoph;2w1h<2zci045askedi051ii063resi071wi081xp;1p;2p;3p;9p;4p;5p;6p;7g008Qj1ZTg02I9j1YTg00S@R0j29Tg004Cj1NTg00@:j2XTg02JDj1GTg02:Mj28Tg00C2j3:Tg01XKj1=Tg01F@j2<Tg01cZj2JTg02KQl9LTg02LWj3KTg02MZj1ITg01T7j1HTg02N]j1FTg02Ocj2ETg02Pjj1DTg02R0j2CTg02S8j2BTg02T@j2ATg02UEj3@Tg01S5j1?Tg01V>j1>Tg00k3j42Tg00dLj1PTg00Y8j1OTg00l5j44Tg01jOj23Tg01kRj35Tg0067j31Tg006Qj2;Tg01iLj5Mj4WTg02VKj6QTg003ej6RTg02WVj7STg02XYj4TTg01l\j5VTg005=j2UTg01IiR1g02AgR2f1R3f0R4C4p=6g017CR5g018ER6P3P4CWp=7f7R7f6R8P5f5R9f4R:f3R;f2R<P3P4DVC4'Up=0g014>g00<DR=g015D#Zg00<bR>g02Ya%Y<P>P>1912R2/95R?#NR@P>1X52RAP4%G;RBg02ZaRC'8,6:RD9:52P0g02[hREg02BfRFPAp,2ivRGP>P1%=:g02=`RH'<g02\mRI,J:P:n0100000020000g00NkRJPJPJPJPJPJPJPJg02@jRJM9LRK7KB#IRB%HBRB%FB'E%DB'C/BJ'A7@<RBPEPAP317:4%?3%>3/84'6RL9:52RMn0110300020010102n2001108000120103107n0100000020000f8RNP7P8P9C2O1P0P2%P=ROP@P>192ORPP4P2POPD%O=RDC4P0PEPFPPPBPEPPP3f:RBf9RQ'3?5:4P2POPLPDC4RLn0110300020010102n2001108000120103107n0100000020000P?P2P3PBPQPNP7P4G0n200110800012010610431P4P?P2%G<RR/8C,6;P7P8P9P:PDG0,;@P>P1%=;/<H1J;IP;n0100000020000?KRK#IRR%HRRR%FR'E%DR'C/BJ'A9@G3RJ19EFP0PEPFP0PEPFPAP4PEPAP31794PMn0110300020010102n2001108000120103107PQPNP7P8C2O1P0P2POP@P0PEPFPPP4PEPPP3f;RR/3B?594PLn0110300020010102n2001108000120103107P?P2P3PRPBPQPNP4G0n200110800012010610451@P4PEPEPAP41773%?<%></84'6RK9:52n0110300020010102f=RIf<RHPRPBC2O1P0P2POP@PEPPP413IH?573R>P2POPKPDC4n0110300020010102P?P2P3f?f>RCPIPHP4G0RSn200110800012010610451@P3P@P0P2POP@13HR?584P?P2P3PCPIPHPRP4G0n2001108000120106104RTP0P2POP@P>PSn200110800012010610491@4X4@1;@TP5P6P8P4PHPRPBPQC2DMPHPRPBPQP8P4EQERP?P2PKPCPIPHPRPDG0,;@X8=P4O1n0110500020010102X;FX:EP3P4O2n2001101000121105105b7P0PEPFPAPJPEPAP317;4PMn0110300020010102n2001108000120103107P7P8P9P:C2O1P0P2POP@P0PEPFPPPJPEPPP313QN?5;4PLn0110300020010102n2001108000120103107P?P2P3PQPNP7P8P4G0n200110800012010610451@en0110001020001b0PGP5P6P<P3P4P8P9P:P;C2FSP0P2POP@1389P<P3P4CTP?P2P3PNP7P8P9P4G0n200110800012010610451@eX2=W<X91W1W3W5W6o"). Qed.
End InflP.


Section IInit.
  Variable iv : ivariant.

  Definition iinit_pre (g : Z -> Z) (b : blk) : inflate_state :=
    iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay iv) g b) None) (arr_make 0 0)) HEAD.

  Definition iinit_state (g : Z -> Z) (b : blk) (z : zstrm) : inflate_state * zstrm :=
    fst (inflateReset iv (iset_wbits (iset_wrap (iinit_pre g b) 5) 15) z).

  Lemma ireset_head_ok : forall s z, is_mode s = HEAD -> snd (inflateReset iv s z) = Z_OK.
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) ["IInit"] "h01sh11bh21zh31Ch42C2h51Hp;1p;3p;2p;6p;4g01XKj1>Tg0067j3;Tg01ATj2@Tg01YQj2FTg006Qj2BTg003ej63Tg02I9j14Tg00S@j2?Tg00l5j41Tg01<Vj29Tg01=_j2:Tg01E7j2=Tg02^2j3ZTg00mXj35Tg00NMj1VTg02_<j2UTg00Moj1ATg02`Dj2RTg006kj16Tg02aLj2MTg01n_j2LTg01cZj2JTg02bTj2ITg02c\j2HTg02dhj2GTg02f1j38Tg02foj2KTg02h7j2ETg02i?j2NTg02jGj1OTg02kOj2DTg02lZj2PTg02mfj2QTg01ohj1CTg01F@j2STg01B1j1TTg020nj2]Tg02nnj2\Tg0307j2[Tg031?j2YTg032Bj2WTg033Gj3XTg00<bR0f0R1g034MR23;p=<g01IiR3g034mR4f1R5P1C1p=7g00<DR6g02@jR77;1p=2%61#6p=0%>5g035mR85;6P6P81@18g0370/@1'F#<X26R91B02R:f2R;#>P1E3%4;#<R<eP<P0P21?34R<P01?<6R=P1P<P6f4R>f3R?'7g02ZaR@C1p,2ivRAg00NkRB,9>/:B/=BRC;Z?RDn0100000020000756#2X10P6P8P9P:%>?P5E319?B/:B/=B#4#<R:eP:P0P2P0P=P1P<P6f5/9B/:B/=BR=/7>P@C1P<P6g00;_R@#VR2,U1X03%A@R:,R1X03%6@#0#0#0#0#0#0#0#A,M1X031L=BR=/J8/IB/HB/G258A/KB/EB/NB%OBR2'D/P2/QB58A58AP0P4%C=R=/SB#T1]=:g03831\B>,[B'YRB'WPBn0100000020000'7P7C1n010000002000095<6#2X101B67%4CP1E3A5<6D#2eb4%4?P1E3b3AXA;595<6#2eW5X24X03o"). Qed.

  (* the proof steps through inflateReset2 by [change]; a bare [reflexivity] converts whole states and does not end *)
  Lemma inflateReset2_pre : forall {St : Type} (hooks : zhooks St) (g : Z -> Z) (b : blk) (z : zstrm) (st : St),
    inflateReset2 iv hooks (iinit_pre g b) z DEF_WBITS st
    = MRet ((iinit_state g b z, Z_OK), st).
Proof.
ltac2:(KReplay.run1 (kr_t_HarnessFacts ()) ["IInit"] "p'0h02OKh11pi001ph21sh31bi011bh41rh51zi021zh61Ch72Sth81gh95hooksh:2s1h;2sth<2z1i033badi041ii05:windowBitsi064wrapi071xp;1p;2p;3p;4p;5p;6p;7p200R0g0394R1p4p7210p8P0g00@:R2p4p710p8g00KMj1dTg006Qj2PTg03:;j24Tg02I9j1QTg0067j30Tg00S@R3j21Tg004Cj1;TP2j22Tg00C2j33Tg01ATj2>Tg03;Cj1CTg00NMj1cTg00l5j48Tg03;hj1`Tg006kj1:Tg00Moj1ATg03<Ej2\Tg00h3j2[Tg020nj2ZTg01F@j2GTg01B1j1FTg01YQj2YTg01Ynj2XTg01K7j1RTg01:Qj1NTg03<ej3MTg00Y8j1WTg01LCj2LTg03=cj3VTg01Cmj2KTg03>dj2BTg03?lj2@Tg033Gj3=Tg00A5j5Ej6]Tg03A5j3OTg01XKj1bTg03B?j3aTg00mXj3?Tg00?]j3HTg003ej6UTg002ij4^TP1j7_Tg005=j2TTg01IiR1g034mR2f1R4f0R5C8p=<P4g00<DR6P5g02ZaC8p=Df2R7P6P4P5C8p=7g00<bR8P6g034MR9P5C8p=SA3415p=6P7g00^DR:P1P4P5DEp=Jf5R;f4R<f3R=P7P6P4g02@jR>C8P5C8'Tp=5A065>p=IP=P7P4P5C8,T<p=9%d5P6\6g016IR?1P8914=7R@#Q=089P8P91112RA/16RBf7RC'1RD#;P8f8RE/2BRFP514;<RG/<=,DA93CBP31186RHP6PFP811H6RFg03CLRIg00NkRJ'>P8P6g00;_RK#CRL#C#CRM#c,>IPJC8%`I57HRN%:KRK#:RO#A,\I%CK#ARK'[#SP8P6%:L#:#:#:#A,>I%AMRM,ZIPIn010000002000057Hn0100000020000P3P8P6f:RL/2BP4P8f<RP/2BRQP4f;RRf9RS/4ERT/<C,DA73BRUP8PQ1G7J#F%:O#A,>71>M7'Y'XROPUPRP1PBg00dLRUP?12P1RQ%RTP8f=RV/2114LSRW#N/G=#FAMPR514RL%W?RX'LAV6JJRJ'K,6VV:5JP16PWn010000002000016RTRYn10110700021010100p,2ivRZ1B54/@=R[;=E93PBX21DEn0100000020000n0110300020000n2001100000120103106n2001107000120100105n0100000020001P7O1PDPBPCPAAO;<=P7E530X3814<=R\/BK/@MR]%b],P67a7A=Z]7R]9?A6#I1BGK/@M==Z=PBP3PAP6A?A65#I11BLR^#;P^PBPLP4P;D9P^PBPLPAAHA64P;E530]0P5P3P1P2A7A459?A6#If>R^,1BR_#;P_PBP^A7A74R`PSD9P_PBP^PAAHA6`PSE530]0^56P51<74=7A59?A6#IP6P>fBR>,1BR`#;P`PBP>1<<=R^=7A5PVD9P`PBP>PAP^PVE530X46fARV,1BR^#;R>P^PBPVPA1<=7R`PPE5'PP4P5EUP^PBPVA7A`4R`PPD9P^PBPVPAAHA6`PPE550>eW0X46X<2X:1P4P5O2n2001100000120104102X1AP4P5O2n2001100000121100102P4O1b1b0f6R>,1BR`#;RVP`PBP>P]P4D9P`PBP>PAAO<=7P4E5R]30e111>R^P`P^P1P>P\P4D9PDPBPCAH1C5/BK/@M==Z=A?1C5D9X1^C^=0V]eP>P1PB16>\R^1B5K/@M==Z=93CBX21RDP4E]=0V]eP812CBR`P91<\7,DA93>BP>P1PBPUP?12C1PXP812E1%NG/GM#FAMC>514>;/LX/KJ,6EV:5JC16CGn0100000020000P^n10110700021010100PDDEn0100000020000P4O1=0V]eP3PHP6P`P8PFP9PN%SK=7HMn0100000020000P3P8P612SBP4P812RBRSP414ECRE/<>,DA93LBR>P8PSPOP>PLP1PBPUP?12R1%REP8PQ%NT/G=#FAMRL51LWX/KJ,6PV:5JRPYn010000002000016LEn10110700021010100A=Z[C93RBX21DEn0100000020000n0110300020000n2001100000120103106n2001107000120100105P4O1=0V]e%Q\P5EUb611B;R\#;PZP;P<P@P4PIP5F_P\PBP;PAAO=74P5E530eX;<X52W3W8W9X70o"). Qed.



End IInit.

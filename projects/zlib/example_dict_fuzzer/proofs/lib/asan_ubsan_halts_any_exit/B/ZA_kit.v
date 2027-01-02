(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZA_kit () := "C46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3appI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC46Stdlib4Bool4Bool7Is_trueC47Corelib4Init5Logic3notC35stdpp9decidable;Is_true_decC35stdpp4base6decideC45stdpp;list_basics4list;list_filterC35stdpp4base6filterK47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;live_removeI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4bool00I47Corelib4Init6Specif7sumbool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic2or01C47Corelib4Init5Logic9False_indK47Corelib4Init5Logic2or02C47Corelib4Init5Logic8eq_ind_rc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit@live_remove_consC47Corelib4Init9Datatypes8list_indC46Stdlib5Lists4List2InK47Corelib4Init9Datatypes4prod01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit>live_remove_idC56Stdlib6ZArith6BinInt1Z8eqb_reflc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit?live_remove_midC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideC56Stdlib6ZArith6BinInt1Z;le_gt_casesI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z;lt_ge_casesK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib4Init5Logic4True01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7aclientc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit7wclientC47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3ARTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6rt_sp0C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7rt_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9rt_framesC45stdpp9bitvector;definitions;bv_unsignedc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit;outside_decC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8af_frameC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9STACK_WINC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z=shiftl_nonnegK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natK46Stdlib9micromega7EnvRing5PExpr01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7fs_sizeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface<af_sp0_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:af_sp0_winC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_staticC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface7in_liveC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_fframeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface@in_fframe_shadowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9in_rangesK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=af_live_rangeK46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface?af_frames_rangec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit>fs_size_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow4shadC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega5Psatz06C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface:USTACK_TOPC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=CLIENT_STATICC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9RT_STATICK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes:comparison00K46Stdlib9micromega=RingMicromega3Op201c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit;aclient_lowC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface;af_acc_liveC47Corelib4Init5Logic5proj2K46Stdlib9micromega:ZMicromega;ZArithProof03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow7acc_subC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow5sh_okC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions@Z_to_bv_unsignedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow2z8I47Corelib7Numbers7BinNums1N00C56Stdlib6ZArith6BinInt1Z6shiftrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=ov_read_bytesK47Corelib4Init9Datatypes6option01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit8shz_liveC56Stdlib6ZArith6BinInt1Z3powC35stdpp7tactics<f_equal_helpC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2waC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr9u8ro_readc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit3zshC47Corelib5Lists7ListDef6repeatC56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specK46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib5Lists4List@nth_error_repeatC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z6inj_ltI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr07I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6Layout@K_HIGH_SHADOW_hiC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem3mrdC46Stdlib5Lists4List9nth_errorC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses7rew_iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem<bytes_at_appC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith4Znat5Nat2Z8inj_succC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC46Stdlib5Lists4List=repeat_lengthC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3MemDbytes_at_write_otherC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5FrameBbytes_at_transportC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9ALLOC_RAS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record art_xfacts (RT : rt_sig) : Prop := mkAXF {
  xf_live_pos : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> 0 < n;
  xf_live_nodup : forall Σ m l1 p n l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2));
  xf_live_hi : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p
}.

Lemma live_remove_cons : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.

Lemma live_remove_id : forall p l, ~ In p (map fst l) -> live_remove p l = l.
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_kit ()) [] "p'0h01lh11Eh21Hh33Hinh42IHh51ah61bi001bh71kh81pi011ph91qh:1ri021ri031ei041ni051zp;2p;1p;3p;6p;5p;4g001]R0j2ITg002=j1HTg000cj2=j3ETg0043j13Tg007Kj24Tg006Wj30Tg00;Jj1;Tg0071j29Tg0067j31Tg002]j28Tg00;jj2GTg00<LR1j2FTg00<oj3ATg00=Ij2@Tg00=hj3?Tg00>Bj6:Tg00>`j3>Tg00@Dj5BTg000Gj4<Tg00@fj3CTg00A=j4DTf2R2g008lR3f1R4f0R5C<p=5AC345p=2P3P3P4P5CDp=6AE335p=71I33R6#HR7P61=33R8=565R9,22#3f3R:/44=074[X07%;6R;9568,24#3197;W2P0P3P3f4R0/29#3f5R;/44=074[A16249568,2;#3f6R<A16:2R='4=07=[[^07P5f7R=/29#3f8R9/44=074[16:2=1649568,29#3P7g009JR>P7160:R?#7f9R@'814@2RAA16?An0100000020000RA16;0=16:9075X071G0@A030@180@'Ff:,8;P>P1f;903<P>P7P4f=R>/4<R1169=R:=161n0100000020000A16:<RB507P4f<903=RCA071BP0%7:=03>A568<,2>R>;A5O1'@W1P5O1%3CP7P<16@9R9=165A169=507X07197BP1P;P;%79f>R9503A568=,29;?5O1X3>%3>eO1E:W1P5O1n10210010200021010310104b6b:A16?2R>907Ae14@>A>@?2E:W2W4X07X73X93P4P5O2n2001101000121105105X56P5DBW0X83o"). Qed.

Lemma live_remove_mid : forall p n l1 l2, ~ In p (map fst (l1 ++ l2)) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_kit ()) [] "p'0h01Hh11lh22l1h31Eh41bi001bh53Hinh62IHh71ah81kh92l2h:1ni011nh;1pi021ph<1qh=1ri031ri041ei051zp;2p;1p;3p;6p;4g001]R0j2JTg002=j1ITg000cj2>j39Tg001@j30Tg0043j15Tg0067j31Tg007Kj23Tg006Wj32Tg00;Jj1;Tg002]j27Tg00A]j3HTg00C?j1GTg00>Bj68Tg00>`j3:Tg00;jj2CTg00<LR1j2BTg00<oj3?Tg00=Ij2@Tg0071j2ATg00=hj3=Tg00@Dj6DTg000Gj4ETg00@fj3<Tg00A=j4FTg008lR2f3R3f2R4P2f1R5f0R6CE3<p=4P2P2P5P6CFp=61J22R7#IR8P3P71>22R9A0756C4#5P7f5R:P7P9A0764C4#5f6R;16;:R<=1739075'3A0753528]0X28f4R=P7P9%;7R>=075C4#5P8g009JR?P816:=R@9922/7:13:4RAA17@An0100000020000RAA2863X18P?g00:JP?P8P613;3RBA17<Bn0100000020000=283X4?AH:4617::%G:E8A28A4eA17@4RA,3:A::@4E8A07>A,3:A07>4528eW0P0P2P2f7R0P7P9A076=C4#5f8R>16>0RA=17:9075'3A075:528]0P>P7P9A1745=07:C4#5f9RBA1734R<16B>RC=17;507'3A07<;528]0[^18P6f:R<P7P9A0760C4#5f;RD16D<=17>9075'3A075>528]0PDP7P91634=175=07>C4#5P8P?P816=3RE9922f<RF'716FD=17BRD9074RG,3FRHA17EHn0100000020000RHA073<917@9286X181C=FA22=F17=F'Bf=R@,7:P?P1f>R1922;P?P8P5f@R?f?R<,6?=17@907;'3R3A17A3n0100000020000A07;@R@917ARA528P5A220<R<A283AP=A22>?P?P7P9P@C4R?;?6O1'@W3P6O1%5<P8P@A17C6A0701R1917C528X181A8AP3P:P:fAR:922BP:P7P9P1C4;=6O1X5?%5?eO1E8W3P6O1n10210010300021010410101b4b=A074B917E928HeA17EG,3FA:FEGE8A17E4RE=07D,3FA07EB528eW0W6X28X82X<2P5P6O2n2001102000121105105X77P4P6EDW0X98W2X:2X;2o"). Qed.
Lemma live_remove_hd : forall p n l, ~ In p (map fst l) -> live_remove p ((p, n) :: l) = l.
Proof.
ltac2:(KReplay.run1 (kr_t_ZA_kit ()) [] "h01Hh11lh21nh31pp;2p;1p;4p;3p;5g001]j27Tg002=j16Tg000cj20Tg000Gj41Tg00@fj35Tg0043j12Tg00;Jj13Tg00Caj54Tg008lR01700R1#6f2R2P1P01000f0R3C1550#2f3P2%31f1P3D4W0W1X20W3o"). Qed.

Lemma in_live_of : forall p n l a, In (p, n) l -> p <= a < p + n -> in_live l a.
Proof. intros p n l a Hin H. exists p, n. exact (conj Hin H). Qed.

Lemma outside_dec : forall (W : list ivl) x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; [left; exact I|]. cbn [outside].
  destruct (Z.le_gt_cases lo x); [destruct (Z.lt_ge_cases x hi)|].
  - right. exists lo, hi. split; [left; reflexivity| lia].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
Qed.

Definition wclient (W : list ivl) (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) : Prop :=
  forall lo hi x, In (lo, hi) W -> lo <= x < hi -> aclient live frames sp x.

Lemma wclient_cons : forall lo hi W live frames sp,
  (forall x, lo <= x < hi -> aclient live frames sp x) -> wclient W live frames sp -> wclient ((lo, hi) :: W) live frames sp.
Proof.
  intros lo hi W live frames sp H HW lo' hi' x [E|Hin] Hx; [injection E as <- <-; apply H; exact Hx| exact (HW lo' hi' x Hin Hx)].
Qed.
Lemma wclient_nil : forall live frames sp, wclient [] live frames sp.
Proof. intros live frames sp lo hi x []. Qed.

Section RT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ART_of_munch : forall Σ (m m' : mem) W lo,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> munch W m m' -> wmono bsegs m m' ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> ART RT Σ m'.
Proof using AF.
  intros Σ m m' W lo HA LO MU WM WC. apply (af_frame RT AF Σ m m' lo HA LO); [| exact WM].
  intros a Ha. apply MU. destruct (outside_dec W (bv_unsigned a)) as [O|(lo' & hi' & Hin & R)]; [exact O|].
  exfalso. apply Ha. exact (WC lo' hi' _ Hin R).
Qed.

Lemma fs_size_nonneg : forall k, 0 <= fs_size k.
Proof. intros k. unfold fs_size. apply Z.shiftl_nonneg. lia. Qed.

Lemma aclient_low : forall Σ (m : mem) usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m usp lo a ART0 LOW H. pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct H as [H|[H|[H|[H|H]]]].
  - left. lia.
  - right. destruct H as ((l & h & Hin & Hx) & _). unfold CLIENT_STATIC in Hin. cbn [In] in Hin.
    unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
  - right. destruct H as (p & n & Hin & Hx). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & H1 & _). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H1 & _).
    pose proof (fs_size_nonneg k). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (H0 & H1 & _).
    pose proof (fs_size_nonneg k). unfold shad, SHB in Hx. unfold STACK_WIN, SEGTOP_A, USTACK_TOP in *. Z.div_mod_to_equations. lia.
Qed.

Lemma aclient_low' : forall Σ (m : mem) live frames usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (forall e, In e live -> In e (rt_live RT Σ)) -> (forall e, In e frames -> In e (rt_frames RT Σ)) ->
  aclient live frames usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m live frames usp lo a ART0 LOW HL HF H. apply (aclient_low Σ m usp lo a ART0 LOW).
  destruct H as [H|[H|[H|[H|H]]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [apply HL; exact Hin| exact Hp].
  - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
  - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
Qed.

Lemma shz_live : forall Σ (m : mem) p n E, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> bytes_at bsegs m (shad E) [z8].
Proof using AF.
  intros Σ m p n E HA Hin Hp Hn HE.
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  assert (G : E / 8 * 8 + 8 <= p + n) by (Z.div_mod_to_equations; lia).
  assert (G0 : p <= E / 8 * 8) by (Z.div_mod_to_equations; lia).
  pose proof (acc_sub bsegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
  destruct (A8 7 ltac:(lia)) as (b & HB & OK).
  replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (Eb : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
    replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma shz_rd : forall Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].
Proof using AF.
  intros Σ m p n E a HA Hin Hp Hn HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [exact (shz_live Σ m p n E HA Hin Hp Hn HE)| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.
End RT.

Definition zsh (segs : list Segment) (m : mem) (S : Z) (k : nat) : Prop := bytes_at segs m (shad S) (repeat z8 k).

Lemma shz_rdS : forall segs (m : mem) S k E (a : word), zsh segs m S k -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat k -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S k E a ZS HS S0 HE ->. change (Z_to_bv 8 0) with z8. unfold zsh, shad in ZS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 k) (E / 8 - S / 8) z8); [exact ZS| | Z.div_mod_to_equations; lia| unfold wa; f_equal; lia].
  apply nth_error_repeat. Z.div_mod_to_equations; lia.
Qed.

Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add8 : forall S k, S mod 8 = 0 -> shad (S + 8 * k) = shad S + k.
Proof. intros S k H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma shad_range : forall S, 0 <= S < 2^47 -> SHB <= shad S < K_HIGH_SHADOW_hi.
Proof. intros S HS. unfold shad, SHB, K_HIGH_SHADOW_hi. Z.div_mod_to_equations. lia. Qed.

Lemma zsh_of_acc : forall (m : mem) B (k : nat), B mod 8 = 0 -> 0 <= B -> B + 8 * Z.of_nat k < 2^63 -> acc bsegs m B (8 * Z.of_nat k) -> zsh bsegs m B k.
Proof.
  intros m B k. unfold zsh. revert m B. induction k as [|k IH]; intros m B HS S0 SB ACC.
  - cbn [repeat]. split; [unfold shad, SHB; Z.div_mod_to_equations; lia|]. split; [cbn; unfold shad, SHB; Z.div_mod_to_equations; lia|]. intros i Hi. cbn in Hi. lia.
  - change (repeat z8 (S k)) with ([z8] ++ repeat z8 k). apply bytes_at_app. split.
    + destruct (ACC 7 ltac:(lia)) as (b & HB & OK).
      replace (shad (B + 7)) with (shad B) in HB by (unfold shad; Z.div_mod_to_equations; lia).
      assert (Eb : b = z8).
      { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
        replace ((B + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
      subst b. exact HB.
    + cbn [length]. change (Z.of_nat 1) with 1. replace (shad B + 1) with (shad (B + 8)) by (unfold shad; Z.div_mod_to_equations; lia).
      apply IH; [Z.div_mod_to_equations; lia| lia| lia|]. apply (acc_sub bsegs m B (8 * Z.of_nat (S k))); [exact ACC| lia| lia].
Qed.

Lemma zsh_frame_n : forall segs (m : mem) S k (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsh segs m S k -> shad S + Z.of_nat k <= a \/ a + n <= shad S ->
  zsh segs (write_to_mem m (wa a) bs) S k.
Proof.
  intros segs m S k a bs n <- Ha Hl ZS D. unfold zsh in *. apply bytes_at_write_other; [exact ZS| exact Ha| exact Hl|].
  rewrite repeat_length. exact D.
Qed.
Lemma zsh_munch : forall segs W (m m' : mem) S k, zsh segs m S k -> munch W m m' -> disjoint_from W (shad S) (Z.of_nat k) -> zsh segs m' S k.
Proof. intros segs W m m' S k ZS MU D. unfold zsh in *. eapply bytes_at_transport; [exact ZS| exact MU|]. rewrite repeat_length. exact D. Qed.
Lemma zsh_agree : forall segs (m m' : mem) S k, zsh segs m S k -> (forall a, shad S <= a < shad S + Z.of_nat k -> m' (wa a) = m (wa a)) -> zsh segs m' S k.
Proof.
  intros segs m m' S k (H1 & H2 & H) AG. unfold zsh. rewrite repeat_length in H2. split; [exact H1|]. split; [rewrite repeat_length; exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite repeat_length in Hi. rewrite (AG (shad S + Z.of_nat i) ltac:(lia)). reflexivity.
Qed.

Ltac zsh_transport_store m a bs n Hn Ha Hl :=
  repeat match goal with
  | ZS : zsh ?segs m ?S ?k |- _ =>
      first [ apply (zsh_frame_n segs m S k a bs n Hn Ha Hl) in ZS; [| tslia ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from store):" ZS; clear ZS ]
  end.
Ltac zsh_transport_call segs W m m' MU WM :=
  repeat match goal with
  | ZS : zsh segs m ?S ?k |- _ =>
      first [ apply (zsh_munch segs W m m' S k) in ZS; [| exact MU| disjoint_goal ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from callee footprint):" ZS; clear ZS ]
  end.

Ltac shz_sc := first [ reflexivity | lia ].
Ltac shz_sc_lean := first [ reflexivity | solve [ trg_prune_mem; lia ] ].
Ltac solve_load_shz_with sc :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      first
      [ match goal with
        | ZS : zsh bsegs m ?S ?k |- _ =>
            rewrite (shz_rdS bsegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by sc
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by sc
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by sc
        end ]
  end; fold_lit_load; load_post.
Ltac shz_sc_rng HR := first [ reflexivity | exact HR | shz_sc_lean | shz_sc ].
Ltac solve_load_shz_rng :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      let HR := fresh "HR" in
      first
      [ match goal with
        | ZS : zsh bsegs m ?S ?k |- _ =>
            assert (HR : S <= E < S + 8 * Z.of_nat k) by (trg_prune_mem; lia);
            rewrite (shz_rdS bsegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_sc_rng HR
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            assert (HR : p <= E < p + n) by (trg_prune_mem; lia);
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by shz_sc_rng HR
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            assert (HR : p <= E < p + n) by (trg_prune_mem; lia);
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by shz_sc_rng HR
        end ];
      clear HR
  end; fold_lit_load; load_post.
Ltac solve_load_shz := first [ solve_load_shz_rng | solve_load_shz_with shz_sc_lean | solve_load_shz_with shz_sc ].

Ltac solve_load_shlit :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (?c + SHB)) 1] =>
      match goal with
      | ZS : zsh bsegs m ?S ?k |- _ =>
          rewrite (shz_rdS bsegs m S k (c * 8) (Z_to_bv 64 (c + SHB)) ZS) by (first [ reflexivity | lia ])
      end
  end; fold_lit_load; load_post.

Lemma unwind_ok_low : forall (ra s0 sp : word), In (bv_unsigned ra) ALLOC_RAS -> bv_unsigned s0 < bv_unsigned sp -> unwind_ok ra s0 sp.
Proof. intros ra s0 sp H1 H2. split; [exact H1| left; exact H2]. Qed.

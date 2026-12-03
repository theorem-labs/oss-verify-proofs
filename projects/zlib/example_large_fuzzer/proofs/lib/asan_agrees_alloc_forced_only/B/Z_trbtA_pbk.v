(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout ZA_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_trbtA_pbk () := "I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk6bt_covC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame7outsideC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic3notK47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init9Datatypes8list_indI47Corelib4Init5Logic3and00K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init5Logic2or00I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic5False00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk9bt_allcovC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame6sub_fpc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;Z_trbtA_pbk>bt_cov_outsideK47Corelib4Init5Logic3and01K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3ivl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition hideP (P : Prop) : Prop := P.
Ltac hide H := lazymatch type of H with ?T => change T with (hideP T) in H end.

Ltac qlia := sf_clear_big; lia3.
Ltac plia := sf_clear_big; zify_prune_plain; Zify.zify; xlia zchecker.

Fixpoint bt_cov (lo hi : Z) (W : list (Z * Z)) : Prop :=
  match W with [] => False | (a, b) :: W' => (a <= lo /\ hi <= b) \/ bt_cov lo hi W' end.
Fixpoint bt_allcov (W W' : list (Z * Z)) : Prop :=
  match W with [] => True | (lo, hi) :: W'' => bt_cov lo hi W' /\ bt_allcov W'' W' end.
Lemma bt_cov_outside : forall W lo hi x, bt_cov lo hi W -> outside W x -> ~ (lo <= x < hi).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trbtA_pbk ()) [] "p'0h02Hch12hih22loh31xh41Wh52Hoh64__x1h74__x2h84__x3h94__x4h:4__x5h;3Ho1h<3Ho2h=2IHh>7__arithh?4__ffh@8__varmaphA5__withB1ahC2a0hD1bhE1li001pi011zp;2p;1p;3p;4p;5p;7p;6p;8g0000R0j2ZTg000Pj1HTg0010j34Tg002Tj25Tg0045j23Tg004Qj16Tg004jj1DTg005Jj2NTg005ij31Tg006Ij4@Tg006ij2:Tg007Ej1;Tg007dj28Tg008Mj3<Tg0096j2GTg009bj2FTg00:@j1VTg00:^j4?Tg00;<j1UTg00;Zj1TTg00<Ej1ETg00<jj27Tg00=Mj1BTg00>2j4>Tg00>]j1MTg00??j2LTg00?aj2KTg00@;j2OTg00@gj3JTg00AAj3PTg00A`j4QTg00BRj5ITg00C4R1j2RTg00COj7STg00D3j7YTg00DWj6XTg00E;j8WTf2R2f1R3':f0R4'Rp=0g00E_R5P3g00F=P4C>p=9P3g00FdR6g00GCR7P7g00GcR8P4g00HCFSp=2P2P6P7P7P8P3P4FYp==P3P6P7P7P8P4EXp=Af3R9P6P7P7P8P2P3P4GWp=C1Z55R6#HR:P6A4239f4R;/53132990;2#6R<[[^35^15^25R=X4:%D6R>942315>31N<3P<eW5W0X35X15X25P0P5P5f5R0=16;9423f6R>=160/53P<[[^35^15^25\=^E:P4P5P5P>P0C@=16;9423P5P5f7R?P>C@=160/53P1f8R1132?702#615>2139;R>9009#6P4f:R@f9RA,3;70;#615A0g00Hcf<RBf;RC,:?701A41?@13?190A?#6P0f=1:1B70Ag00I=RBg00IiR?#;RD#;RE#;RF#;,85RG185E185?5<55<5g00JHR?'G185F185D5<59<5G/G?%DB51B31%HBP5P51F5;P2%V5RBC?P3P51F50P9PBC?C?%U5%T5RBg00K4R?#ERG#E,75RD175GRF'9,2BP5PFg00KYRE%BG,75RGC>,2B5=B,AB%M7R7PB175?RH,9D,2B%B?,75R?/9G,2B5=BP719HF,2BP5PFPEP?C>,2B5=B,ABCCCC1LB8P4P2g00L@RBg00L`R8'K1O42=JB8dg00M@=P53CQb?b@bAX65X75X85X95X:5133;9093g00M^R8[1:9090;3A029>P8[[[^65^75^85^95^:5P4f>f?P@PAPCP;P3O7b>W0P4O1A4A1CPCP@PAP1P4P2O5W0P4O1n200100000021100010000W<W;P3P4O2n2001000000121000000P<eW5W0X35X15X25X==X4:XD5XB5P3P4O2n2001100000121101101XC6P4DIW4o"). Qed.
Lemma bt_sub_fp_cov : forall W W', bt_allcov W W' -> sub_fp W W'.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trbtA_pbk ()) [] "p'0h02W'h11Wh21Hh32Hxh41xh52H1h62H2h72IHh81ah92hih:1lh;2loi001pi011zp;2p;1p;3p;6p;4p;5g0000R0j2@Tg000Pj1?Tg00N;j20Tg00Obj23Tg004jj1>Tg002Tj22Tg005ij31Tg0010j38Tg006ij27Tg0045j26Tg00C4R1j25Tg004Qj19Tg00QBj6=Tg00Rnj4<Tg00BRj5;Tg006Ij4:Tg00E_R2P2f1R3f0R4C:p=41@22R5#?R6P51034f2R7/33[^06R8X16%>5R9/041274R:g00SI1293eW3X421393eW2X06P0P2P2f3R0=157/04f4R9=150/33[^06\8^:6P41490=157/04P1f7R1f6R;;80f5R</00f8R=/771671'5#912;7'5P7f9R7?8=<10=;f;R>/7<f:R?,6<'5#9127<P1P>P?P<P3P9E=P=P1P4P<P9O4C<W6W5P3P4O2n2001000000120000000141;=15</23eX3:X4214<9=150/33eW2X06X78X16X92X;2P3P4O2n2001100000120101101X85P4D;W1o"). Qed.
Lemma bt_sub_fp_refl : forall W, sub_fp W W.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_trbtA_pbk ()) [] "h01Hh11Wh21xp;1p;2g000Pj12Tg002Tj21Tg00Obj20Tg00Se#2g00E_f1f0R0'1P0W0W21000eW1o"). Qed.
Ltac bt_cov_solve := first [ left; split; plia | right; bt_cov_solve ].
Ltac sub_fp_tac := first [ apply bt_sub_fp_refl | apply bt_sub_fp_cov; cbn [bt_allcov bt_cov]; repeat (split; [bt_cov_solve|]); exact I ].

Ltac transport_after_call_bt segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ assumption | sf_unhide; sub_fp_tac ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.

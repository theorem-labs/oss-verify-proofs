(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/varnish/esi_parse_fuzzer/proofs/lib/Zk/ASlot_M4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 71 of its 100 lines of code are new or changed and 3698 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/D_cost.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface D_defs D_libiface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_D_cost () := "K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z8leb_specC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3lebI47Corelib4Init9Datatypes8BoolSpec00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula08C5ARocqVerifyHarness?AgentSubmission1A8RT_iface5mcostK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00C5ARocqVerifyHarness?AgentSubmission1A:D_libiface9FUZZ_COSTC56Stdlib6ZArith6BinInt1Z3subK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr04c5ARocqVerifyHarness?AgentSubmission1A6D_cost9loop_costC56Stdlib6ZArith6BinInt1Z4log2C56Stdlib6ZArith6BinInt1Z4succK46Stdlib9micromega6VarMap1t03C56Stdlib6ZArith6BinInt1Z;log2_doubleC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega=RingMicromega3Op201c5ARocqVerifyHarness?AgentSubmission1A6D_cost6MEMK_Dc5ARocqVerifyHarness?AgentSubmission1A6D_cost3MCBK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05C46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00C56Stdlib6ZArith6BinInt1Z<log2_le_monoC56Stdlib6ZArith6BinInt1Z;log2_nonnegC56Stdlib6ZArith6BinInt1Z;log2_nonposc5ARocqVerifyHarness?AgentSubmission1A6D_cost7LOOPMAXc5ARocqVerifyHarness?AgentSubmission1A6D_cost7COPYMAXC5ARocqVerifyHarness?AgentSubmission1A6D_defs:CREDIT_DRVc5ARocqVerifyHarness?AgentSubmission1A6D_cost@loop_cost_le_maxK46Stdlib9micromega5Tauto8GFormula05I47Corelib4Init5Logic3and00c5ARocqVerifyHarness?AgentSubmission1A6D_cost=mcost_init_lec5ARocqVerifyHarness?AgentSubmission1A6D_cost?credit_drv_fitsc5ARocqVerifyHarness?AgentSubmission1A6D_cost>COPYMAX_nonnegc5ARocqVerifyHarness?AgentSubmission1A6D_cost@FUZZ_COST_nonnegc5ARocqVerifyHarness?AgentSubmission1A6D_cost?mcost_double_lec5ARocqVerifyHarness?AgentSubmission1A6D_cost@loop_cost_doubleC47Corelib4Init5Logic6eq_indc5ARocqVerifyHarness?AgentSubmission1A6D_cost=mcost_copy_lec5ARocqVerifyHarness?AgentSubmission1A6D_cost>mcost_nonneg_dC56Stdlib6ZArith6BinInt1ZDmul_le_mono_nonneg_rC56Stdlib6ZArith6BinInt1ZAmul_nonneg_nonneg".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition MCB : Z := 1204160.

Definition MEMK_D : Z := 64.

Definition loop_cost (cap : Z) : Z := MEMK_D * (5 * cap + MCB * (Z.log2 cap - 15)).

Definition LOOPMAX : Z := MEMK_D * (5 * 67108864 + MCB * 11).
Definition COPYMAX : Z := MEMK_D * (2 * 67108864 + MCB).

Lemma mcost_le_copymax : forall n, n <= 67108864 -> mcost n <= COPYMAX.
Proof.
  intros n Hn. unfold mcost, COPYMAX, MEMK_D, MCB.
  destruct (n <=? 64512) eqn:E; cbv iota.
  - lia.
  - apply Z.leb_gt in E. lia.
Qed.

Lemma mcost_nonneg_d : forall n, 0 <= mcost n.
Proof.
  intros n. unfold mcost. destruct (n <=? 64512) eqn:E; cbv iota.
  - lia.
  - apply Z.leb_gt in E. lia.
Qed.

Lemma FUZZ_COST_nonneg : 0 <= FUZZ_COST.
Proof.
ltac2:(KReplay.run1 (kr_t_D_cost ()) [] "h02Hah16__sat1h27__arithh34__ffh46__sat0h58__varmaph65__witp;1p;2p;3p;4p;7g003Nj10Tg000Uj14Tg0000j1<Tg00Kij26Tg0021j25Tg001Uj21Tg00LQj2=Tg00Lnj3;Tg00MRj2:Tg009Dj22Tg004mj17Tg005Mj18Tg005mj19Tg006Kj1HTg006ij1GTg007Tj23Tg00N3j1FTg00NQj3ETg0087j4>Tg00C`j7?Tg008bj2@Tg009^j2ATg00:Jj3BTg00:dj3CTg00;Cj4DTg00Fa#0R0#4R1%00#0#<#0R0#4R2'6g00GfR3/51R411321=12R5,53[R6[1131R7g00O4R8f1R99;12UW01135R5\8^07P9g00OP1:31'2P4eO1P6g00HDR6#7%86g00FCR6#9%H6%G6R4g00DDg00DcR7P7g00ECR7P61363g00I01361%F05E6C>g00EcF?1@47f0R7f2R4g00GFR0g00IWR1'21A74=B01dAC639CDb3b5b6P5P7b2b1b4b1g00P6,13eo"). Qed.

Lemma mcost_init_le : mcost 65536 <= loop_cost 65536.
Proof.
  assert (E1 : mcost 65536 = 84934656) by (unfold mcost; reflexivity).
  assert (E2 : loop_cost 65536 = 98037760) by (unfold loop_cost, MEMK_D, MCB; vm_compute; reflexivity).
  rewrite E1, E2. lia.
Qed.

Lemma loop_cost_double : forall cap, 0 < cap -> loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB).
Proof.
ltac2:(KReplay.run1 (kr_t_D_cost ()) [] "h04__x1h17__arithh24__ffh38__varmaph45__with54__x2h62Hch73caph81zp;2p;1p;3p;4p;8p;6p;7g0021j2CTg00SLj1;Tg00Sjj1MTg003Nj19Tg000Uj14Tg0000j16Tg0043j20Tg00Q1j28Tg004Pj21Tg00:Jj3:Tg004mj1ETg005Mj1DTg00?^j2BTg005mj1UTg00THj4TTg006Kj1STg006ij1RTg00@<j2@Tg00Adj37Tg00R2j3?Tg0087j4>Tg008bj2LTg009Dj2KTg009^j2JTg00:dj3HTg00;Cj4ITg007Tj2=Tg00@_j1GTg00BGj8FTg00Tfj2NTg00UKj6OTg00RUj1ATg00AAj3PTg00C`j7QTf0R0#9#9p=2g00FCR1/=0p=5f1R2=P10p=3P2g00DDR3g00DcR4P4g00ECR5P0g00EcFQp=<g00GfR6/C0R7P1%;2#Mg00FaR8#9R9#9R:#2#2#4R;%69#4R<%49R=f2R>'0'0%6:#2#6#2#2#2#2#2#2#2Tg003Ng003Ng003Ng003Ng003Ng003Ng0000g0000g0000g0000g0000g0000g0000g003Ng0000g003Ng003Ng0000g003Ng003Ng00FaO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#4R:%68#6#6#4R?,80'0'1'010<>R@%;>RA/8?,0:'1,0;11@:,0;'15:1X81g00HDR@#ERB%D@R@P11B1>P2%U1CT%S1RC%R1RDP1%5;RE%5<RF%5=1@18RG'3'3%5:RH1@19R9%48R8#5571%5?RI5?1'3571'3g00Ui13FGRFA?19I,3H571,3EA71FH,3E571C>'<1LD5REP0P>g00GFRFg00IWRH'K1J0>=:FHdAH162CIRHb2b3b4X01X5110=0,0<1128/8?,0:'1,0;10<0R8182?,0:'1,0;118:,0;'15:1^01^51P0PAP>O2b110=2R=#;PBP@1B12PCPDP3P4P4P5P11=16g00KBPGC>,<DRD%G4PDGFPEPHb2b3b4X011C62\7^01P0P>P2O2b1,N2EO%A=%A2g00VP10<2g00WD'1'0'15:1eW6X71o"). Qed.

Lemma mcost_double_le : forall cap, 65536 <= cap -> mcost (2 * cap) <= MEMK_D * (5 * cap + MCB).
Proof.
  intros cap H. unfold mcost, MEMK_D, MCB.
  destruct (2 * cap <=? 64512) eqn:E; cbv iota.
  - apply Z.leb_le in E. lia.
  - lia.
Qed.

Lemma loop_cost_le_max : forall cap, cap <= 67108864 -> loop_cost cap <= LOOPMAX.
Proof.
  intros cap H. unfold loop_cost, LOOPMAX, MEMK_D, MCB.
  assert (L : Z.log2 cap <= 26).
  { destruct (Z.le_gt_cases cap 0) as [C|C].
    - rewrite Z.log2_nonpos by lia. lia.
    - assert (P27 : (2:Z) ^ 27 = 134217728) by reflexivity.
      assert (H27 : cap < 2 ^ 27) by (rewrite P27; lia).
      apply (proj1 (Z.log2_lt_pow2 cap 27 C)) in H27. lia. }
  lia.
Qed.

Lemma mcost_copy_le : forall n, n < 67108864 -> mcost n <= COPYMAX.
Proof.
  intros n Hn. apply mcost_le_copymax. lia.
Qed.

Lemma COPYMAX_nonneg : 0 <= COPYMAX.
Proof.
ltac2:(KReplay.run1 (kr_t_D_cost ()) [] "h07__arithh14__ffh28__varmaph35__witp;1p;2p;3p;4p;7g004mj1GTg005Mj1FTg005mj1<Tg006Kj19Tg006ij1ETg007Tj22Tg003Nj11Tg000Uj13Tg00AAj35Tg0000j14Tg00Adj3:Tg0087j4DTg00C`j7CTg008bj2BTg009Dj2@Tg009^j2?Tg00:Jj3>Tg00:dj3=Tg00;Cj4ATg0043j27Tg004Pj2;Tg001Uj28Tf0R0#1#1#1#1p=0%10#1p=6g00HDR1#G%F1g00FCR1#<%91%E1R2g00DDg00DcR3P3g00ECR3P1g00GfR4,21g00I0g00Fa#1R5#1R6#0R7#3R8,21%35R5,21%07#0#0#0#0#3R7,21551%46#6#4#6#0#0#0Tg003Ng003Ng003Ng003Ng003Ng003Ng0000g0000g0000g0000g0000g0000g0000g003Ng0000g003Ng003Ng0000g003Ng003Ng00FaO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#3R6,215:1551CDg00EcFC1B23P0f2R3g00GFR2g00IWR9'@1?03=>29df19=14CAb1b2b31757/;6,78,84P0b0g00]3,84eo"). Qed.

Lemma credit_drv_fits : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.
Proof.
ltac2:(KReplay.run1 (kr_t_D_cost ()) [] "h02Hah16__sat1h26__sat3h36__sat5h46__sat7h57__arithh64__ffh76__sat0h86__sat2h96__sat4h:6__sat6h;8__varmaph<5__witp;1p;2p;3p;4p;7g003Nj10Tg000Uj11Tg0000j15Tg00Kij2?Tg0021j2:Tg00LQj2=Tg00Lnj3<Tg00MRj2GTg009Dj2BTg004mj1DTg005Mj1CTg005mj1RTg006Kj1QTg006ij1PTg00N3j1>Tg00NQj3;Tg0087j4NTg00C`j7MTg008bj2LTg009^j2KTg00:Jj3JTg00:dj3ITg00;Cj4HTg0043j26Tg004Pj24Tg001Uj2@Tg007Tj2FTg00AAj3ETg00Adj3OTf0R0#0#0p=Ag00GfR1/@0p=2g00FCR2/F0p=7%00#0#0#0p=3f1R3=E20p=8AO230p=9g00Fa#0R4#1R5%04R6#5#AR7#1R8'?1:15R9%281=58R:,:1[R;[%25R<g00O4R=A<583UW0%2:\=^0<%06R8#0R>#5R?#1R@,?5%2@1=5@RA,:1[RB\9A<5@3V=X0<%2A\=^0<%58R8#5R@#1RC,?5%2C1=5CRD,:1[RE\9A<5C3V=X0<%2D\=^0<%08R8#1RC,?5%2C1=5CRF,:1[RG\9A<5C3V=X0<%2F\=^0<P3g00OP1G15'BP9eR9O1PGf4P9O1PEf7P9O1PBf:P9O1P;g00HDR;#D%C;%R2%Q2%P2R;g00DDg00DcR9P9g00ECR9P2%A>R>#1RB#7RE%54R4#1RG#7%3>#3#3#3#3#1R>#7R<'8%57#A#3#3#3Tg003Ng003Ng003Ng003Ng003Ng003Ng0000g0000g0000g0000g0000g0000g0000g003Ng0000g003Ng003Ng0000g003Ng003Ng00FaO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#1R=#7RC%54#1R4#7'8'9'8%75RH/8</9C,8E'9%16R6#7%>89;2H'8'9g00I0%>79;2H%>@9;2H'9%>?9;2H'9CNg00EcFM1L;9P0f2R9g00GFR;g00IWRH'B1K09=J;HdAI213CHb6b;b<16G>16=4'4,6B165>/4=,6B'4166F'414:D/4A'@P0b5b4b3b2b1b7b1b8b2b9b3b:b4g00\>g00]3'4g00P6,66'4g00]h'@eo"). Qed.

Lemma drv_credit_init : forall cr, CREDIT_DRV <= cr -> mcost 65536 <= cr /\ CREDIT_DRV - loop_cost 65536 <= cr - mcost 65536.
Proof.
  intros cr H.
  assert (E1 : mcost 65536 = 84934656) by (unfold mcost; reflexivity).
  assert (E2 : loop_cost 65536 = 98037760) by (unfold loop_cost, MEMK_D, MCB; vm_compute; reflexivity).
  assert (E3 : CREDIT_DRV = 111669149696) by (unfold CREDIT_DRV; reflexivity).
  rewrite E1, E2. rewrite E3 in H. split; lia.
Qed.

Lemma drv_credit_grow : forall cap cr, 65536 <= cap -> 2 * cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr ->
  mcost (2 * cap) <= cr /\ CREDIT_DRV - loop_cost (2 * cap) <= cr - mcost (2 * cap).
Proof.
  intros cap cr Hc Hc2 Hcr.
  assert (Hl : loop_cost cap <= LOOPMAX) by (apply loop_cost_le_max; lia).
  assert (Hm : mcost (2 * cap) <= COPYMAX) by (apply mcost_le_copymax; lia).
  assert (Hd : mcost (2 * cap) <= MEMK_D * (5 * cap + MCB)) by (apply mcost_double_le; lia).
  assert (Hdb : loop_cost (2 * cap) = loop_cost cap + MEMK_D * (5 * cap + MCB)) by (apply loop_cost_double; lia).
  assert (Hf : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV) by apply credit_drv_fits.
  assert (Hfz : 0 <= FUZZ_COST) by apply FUZZ_COST_nonneg.
  assert (Hcn : 0 <= COPYMAX) by apply COPYMAX_nonneg.
  rewrite Hdb. split.
  - lia.
  - set (D := MEMK_D * (5 * cap + MCB)) in *. lia.
Qed.

Lemma drv_credit_calls : forall cap cr plen k, cap <= 67108864 -> CREDIT_DRV - loop_cost cap <= cr -> plen < 67108864 -> 0 <= k <= 4 ->
  mcost plen <= cr /\ k * FUZZ_COST <= cr - mcost plen /\ k * FUZZ_COST <= cr.
Proof.
  intros cap cr plen k Hcap Hcr Hplen Hk.
  assert (Hl : loop_cost cap <= LOOPMAX) by (apply loop_cost_le_max; lia).
  assert (Hm : mcost plen <= COPYMAX) by (apply mcost_copy_le; lia).
  assert (Hf : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV) by apply credit_drv_fits.
  assert (Hfz : 0 <= FUZZ_COST) by apply FUZZ_COST_nonneg.
  assert (Hcn : 0 <= COPYMAX) by apply COPYMAX_nonneg.
  assert (E : FUZZ_COST = 17179869184) by (unfold FUZZ_COST; reflexivity).
  rewrite E in *. destruct Hk as [Hk0 Hk4].
  split; [lia | split; lia].
Qed.

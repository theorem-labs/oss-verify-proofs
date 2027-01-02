(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: a length symbol's
   extra bits (infback.c [:511-519]), from IbA_DistSp.dist_E (+0xae8, `and a0,a1,64`, op in a1, val in s0). P keeps
   extra in a0 through its NEEDBITS(extra) loop and tests the bits at the loop's BOTTOM, so the loop is cut so:
   - +0xaf0 extra = op & 15 to state + 100; extra = 0 goes to the distance code's setup (dd_S, +0xbe0) with a2 = -1;
     bits >= extra to the add (dx_A, +0xbc0, s0 = length); else to the have test (dx_L, +0xb28);
   - from dx_L with have != 0: one byte off next (+0xb04), then bits >= extra (+0xb24) to +0xbbc (s0 = length
     from state + 92) and the add, else dx_L again;
   - from dx_L with have = 0: in() (a0 = s9, a1 = &next, ra = dx_R +0xb38); in() answering 0 goes to in_fail (+0xf08);
   - the add (+0xbc0): length += BITS(extra) to state + 92, DROPBITS(extra), a2 = -1, to dd_S. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbA_DistSp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Dist1p () := KReplay.lz_vm "#$46I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC<6modulo!tE>e!t#=sub!sC=add!xw9or00!veZ6MemRel4cellC:!siU4D17b2DP5DPImg5psegsK!|M;3nat!yF4!sE2!yIB;bv_unsignedC!xc8notK!}vC2!|}>N00!tQA5bv_eqK!}I;1!te86eq_in!x-:ex00I!~#V6CatSim6msteps!~kcmkst!xq\3D6P6Segs6p7s6p_rom!t\W7CatExec6wbytes!#6e:?!s<26BvBase=Z_to_le_!sc%!|W<mul!#81;4bool!|]\9!#4D$Tac6reg_in!zI<4lis!{s?!sF%1K!tvA2!u[<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!u]$!#9c3!ta30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!||5!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!y|B1!sxA=!sx0C!xo<4find!zo<>pow_pos_nonneg!#6$7!#?<$!#=i<:pow!sf&!tU69SatDivModCZ_mod!sP&!s,&!{=@2!zwF8!sJF5!sJF3!ybE2!ybI3!#4tV3J6S7InflMem>zalu_sll_smallK!xu@!#3L/!tpE5Psatz06!sOK5!sOK7!sOK!w/?3Pol!u;8!sG0!shD1!tZK2!vzN1!zi@3!yyF!#4]E7!sIE5!#I1d4zaluK!#Mc?5Instr5aluop!|&G3!|&I!#<H,5Lists7ListDef6Forall02I!#GxY!uT%8sidecond!#Hi\!so'c_denot!#?yc3mkEC!#88:3app!#A'dNoVals!snd2F!#B_d3F0'K!x1j1!zaG;branch_!sX$2K!|&ee!#89$!soj1!v'k5!sok3!soa6region!wcV6!vrk!#6jF7!#@X75False!~z\!#XL-ed!#UR`<cell_read_at!#Qs78!#Qs$_r!#XC<of_nat!sF<9mod!#?&$!#Bv5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#LQ;3na!#LP8!#;u14!#V3_3rdn!#YdC1!#TuRbytes_le_to_Z!yj<7add_0_r!#=_B1!#<n`9scs!#<oi=!t`%_o!{E$!#\073and!u$\!t8,7pins_ok!#R`<prod00I!#5_i0K!t7A1!#5>evv!v5d8vb_go!#@0f8f!spk7rg!sp$I!#;Sg!#ECa7flat_ok!#DU<snd!t1a6sok!t0@fst!#37J>Riscv!sE+8store_ok!w[d>symex_!sv'!#=Y2Peano2l!#W154Znat5Nat2Z6inj_le!#7mA7!#;7%!#<I<to_na!#4'd8!y~&!zpe;!v;&oundC;!ssU4D17b4J6BP:IbA_Dist1p3FXG5dxL_C!tnd4RVal!#E2`9sym_state!#G^[!#5z3@!sok<!#te?3!#3Oasentry00K!smh1I!wNk!#50a3run!{`e!uK$!t_%!#4o;6length!#7/aregs!#4x\!wL+_reg!#:Bechang!#K/[!so-sr_pins!uMa5sr_i!#9}binv!v~d4s_pc!sia9mem!#E5_!v2+_log!#z49x!#z498eq_tra!wVc6sr_ge!u7[!#56,6szwrapC3!#|n$7tactics<f_equal_help!ty^Aux>!t0%32!#QD%!#:]n4dx_L".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: the loop's have test, in()'s return there, the add, the distance code's setup *)
Definition dx_L : Z := (addr! (AddrP.f_inflateBack + 0xad0)).
Definition dx_R : Z := (addr! (AddrP.f_inflateBack + 0xae0)).
(* zlib 1.4 (                 , read off inflateBack + 0xa8c .. + 0xb78): the add is at + 0xb5c and takes a1 = -1
   on entry (set at + 0xa9c on the straight path, at + 0xb58 after the loop's last byte); 1.3.1 set a2 = -1 inside
   the add (+ 0xbc0) and kept it for the distance code's setup, which at 1.4 sets its own (+ 0xb80). So in this
   text every `a2 = -1` conclusion is `a1 = -1` where 1.4 has it (de_x0, de_xb, dx_pull_exit) and is gone from
   dx_add; dx_add takes `a1 = -1`. STATEMENT EDITS, each a 1.4 code fact. *)
Definition dx_A : Z := (addr! (AddrP.f_inflateBack + 0xb5c)).
Definition dd_S : Z := (addr! (AddrP.f_inflateBack + 0xb78)).
Definition dxL_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xad0))] [].
Definition dxA_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xb5c))] [].
Definition ddS_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xb78))] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition dxF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** a length symbol, extra = 0: to the distance code's setup (a2 = -1) *)
Lemma de_x0 : forall (M : word -> option byte) (R : bvmap 5 word) (S op : Z),
  getr R 19 = zw S -> getr R 11 = zw op ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 -> Z.land op 15 = 0 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 0)) s6p_rom)
    /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op H26 H11 HS HS2 HSa Hop H64 H15 WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  unfold dist_E, dd_S. symex_pc_lit.
  symex DPImg.psegs ddS_C 12%nat [false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 256)]
    NoRegions [S; op] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *. all: rewrite ?H15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DX0" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** extra > 0 and bits >= extra: to the add (a0 = extra) *)
Lemma de_xb : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 11 = zw op -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 ->
  0 < Z.land op 15 <= bits -> 0 <= bits < 64 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15) /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H11 H21 HS HS2 HSa Hop H64 H15 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dist_E, dx_A. symex_pc_lit.
  symex DPImg.psegs dxA_C 12%nat [false; false; false] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat); (22, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 64)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXB" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits < extra: to the loop's have test (a0 = extra) *)
Lemma de_xl : forall (M : word -> option byte) (R : bvmap 5 word) (S op bits : Z),
  getr R 19 = zw S -> getr R 11 = zw op -> getr R 22 = zw bits ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < op < 256 -> Z.land op 64 = 0 ->
  0 <= bits < Z.land op 15 ->
  (forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) s6p_rom)
    /\ getr R' 10 = zw (Z.land op 15)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S op bits H26 H11 H21 HS HS2 HSa Hop H64 Hb WS.
  assert (E15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound op (2 ^ 4) ltac:(lia)) as L15.
  unfold dist_E, dx_L. symex_pc_lit.
  symex DPImg.psegs dxL_C 12%nat [false; false; true] (@nil (option expr))
    [(19, EVar 32%nat); (11, EVar 33%nat); (22, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 256); (34%nat, 16)]
    NoRegions [S; op; bits] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xa8c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite <- ?E15 in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; rewrite <- ?E15; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop with have != 0: one byte from next; bits + 8 < extra: the have test again *)
Lemma dx_pull_loop : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte ex : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have -> getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> bits + 8 < ex ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom)
                (mkst R' (zw dx_L) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Dist1p ()) [] "#'Z5p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%4g004LS1DQ!tC$4fS1Ef7g005hS1FQ1Ag006KS1G!t&/Hg006iS1Ig007ES1JQ1AQ1HO2dO3O2g007hS1Kf6O1O3Q!t%$Q1Ef8Q!sw$Q!sr&?Q14!su%LO1S1MQ1IQ!sp&M!sp$S1NO2Q!sn59!sn4!ub$O!ss%P!sn-P!sn&Q!sn8:!sn-!vY%!sn$R!sn%S!sn-S!sn&T!sn8;!sn-RO1S1U!sa-U!v3&Q1Kf4O1O3g008mS1Vg009HS1Wg009dS1Xf;O2Q1Wf;g00:BS1YQ1H!ti'!s%/!wI$O1S1ZO1S1[O1S1\O1S1]O2S1^O2O2!th$Cg00:_S1_f<!sl$!y|$`O2Q1XO3Q!tM$;?S1aQ1Xf<O2S1bQ1Wf<Q!tF$f;O2!sp%VQ1bQ1a!sk&!{0%!uZ$cO1S1dO1S1e!sP+W!ss&!sp-!s]$!ts$fO2S1g!sR+a!s@$3O1!sW+g00;[S1hQ1^!sB'O2S1i!tW/W!tW0!|>$jO1S1kO1S1l!u%7!vD$m!s@%Wg00<8S1nf!ws%!|c$oO2f=!zs$<US1p!th$nf@!tQ,Q1nfD!s5$!t9$q!sr%a!s=,!~A+?!sy$!s$'S1rO2f@O2!t'%oS1sg00>2S1tfGQ1nfEQ1q!sB$?:S1uQ!s%7g00?YS1v!sv%wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}fAO5Q1sQ1tfHfB!sg$vO1!s<%:!w;'nfH!tE'@8S1~Q19f0O2S20!v@$Q20!sJ&r!xq%g00@bS21!yk$>fKf1O1g00A;S22Q1=O1O3O1!#4<$i201xpB1120g00A]S23Q10f0O1Q10f1O1!tR$DQ10f2O1f1f0!|T&CQ1~f3f!vv$~f3f1O2O3S24!s}%!sI,2f!wU$~f2f0O2!sc&0f3O1!sA$3!sV%S25Q24!sB&4O1!t$$3!#6/'B;f2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3Q!uO425!un$1!s+$2!s+$3f0Q1!#4Y$9!y=4!s/+?!s>1?Q1L!yX,!s$5S26Q1IO3S27Q1KQ26O1S28g00B_S29Q1CQ26!~_'Q!xK$Q27!vR$!s1$8O2O3dO4i241HpB2124S2:!#4x&!tx$!t/$Q1J!s2%O2dO3Q28O3S2;g00C9Q1:Q27!#8{$CUS2<Q1B!s%$Vg00CoS2=Q1tg00E3S2>p,2fxfLf1fMg00F5S2?O5Q!s>'0f1g00GAS2@fMQ1KQ1nfK!z[$!yy$HDS2AQ1}Q1nfG!}E,!xg$2?O5O3!yf':Q1Ef0!#7+&M!v@&BO2S2C!s~&Jg00IAS2DfF!#59%IO2O2S2EO2!#7t$!sq7P!sq&FO2S2G!sq&IQ1o!s[?S!s[&HO2S2I!s[$hfH!u7-!s`$0Q1AO1S2JQ1Dg00I^S2Kg00J>S2Lf0g00KFS2MQ2J!#9S,OO1S2N!t,$Q!sB3!yY+!#=9$2!#;T$2P!sT/2B!s/'H!s/'Fg00KfS2QQ2JO1S2RO3!s$+2g00LFS2SO3S2T!u`,!}=$S2UQ1EfN!}c%!~_'51q!{c$5!#3C$O2i262R'!|E$6O2i271b!s3$7g00LfQ1HfGQ1eQ2Qg00MMS2V!xi$N9S2WQ!s3'YS2XQ1C!s3$O7S2Y!s3+US2Zg00P9S2[!s;'PdS2\g00QCS2]Q2]g00QcS2^g00RCS2_!#;a$RnS2`!|3$XO2S2ag00SQS2bQ!s<&!x'$cO4g00T8S2dO7S2eg00TXQ!t9&Q2^O2S2fg00U:f0f2Q29Q!x2$UlS2gO2S2hQ1D!s9%VLf0f2O2Q2gO3dg00W8!tK%f1O3O4S2ii284__ff!}L$8i298__varmap!s8$9i2:5__wit!s5$:!#<[$!tv&jf0i2;7__arith!sG$;S2kg00WWS2lQ1HQ1]O2S2mQ2jQ1a!s`$]!#8>$1XQ1^O2!x/%!#6?&n!sK'!t,$og00X?S2pg00X[S2q!sw%!#6p$!#61$<2Ha!xF$<S2rQ2oQ2p!si'!t'/!sF$sQ!ta$fIO2!t]+fJO2S2t!t_'!}W$KO2!tf1!s~&!tN$fL!tM,!tG%!tD1!sh$L!sh0!sJ$!v'%fO2S2u!v'-f!v',g!v'3v!tF/Q1f!tG3S2w!tJ1g!uh3xg00Y?S2yfOQ!#Bb$!uj$OO2S2z!s\'`O2S2{!s4'_fQ!s9$!t[1p-0Q1CQ2Q!|&$Q!|2,Z0S2|Q1C!}P%}Q!|2,ZNS2~!zr,\Q!{{$Q!{v$[2S30!sB;VS31!sB7f3O6S32Q2Z!sD7Q!|o'\:S33!{J$3O2S34g00\]S35!|o'eO2O4Q!|g$36O7S37Q22Q2]O1Q36O8Q2fQ2i!{s%!{g%!{^%i2=4__x!#=&$=i2>4__p!s4%>!v<&1Vf1Q1af0!t3$S38O2S39Q1af1!s8$!wb-=!s+$>f0Q2zfOfBO3!|K%i2?7__sat22!s7$?i2@!s7&!sH%@i2A!s7&4!s7$Ai2B!s7&5!s7$Bi2C!s7&6!s7$Ci2D!s7&7!s7$Di2E!s7&!uY%EO5!xm$!zz$GO2S3:!#Gk&!u?$;O2!|I&HQ2kQ2mQ2nQ2rQ!|`'!sM&<!{>-e!{>+3;!{>23=!{>1e!{>43>!{>0!sh0!sF$?!t]&L!~$/MO2S3@!~$0N!~$@O!~$FOO2S3A!~'3uQ2vQ2wQ2xQ2yfR!|j/RO2S3BQ!|_/T!|_LQ!|P,Q!|K9Q!|F9!{{@Q2aQ35Q34!{^+CQ32O!{^-C!{^=!{V%!{N%S3D!{Q+!ue&0O2S3E!#GE$!s7$1O2S3F!{Q5S3Gf0Q1afR!y3$fRfE!{[,F!zM%41!s7$Fi2G!s7&!{l%Gi2H!s7&!sY%Hi2I!s7&!{l%Ii2J!s7&!{l%Ji2K!s7&!{l%Ki2L!s7&!{l%Li2M!s7&!ug%Mi2N!s7&!ur%NO4!yd0H!#K]%]DfFfI!{m03<Q3=Q3>Q!zY+!zL$H!z\,NO2S3I!{z'A!{z3J!zX0P!{y5K!z[6PO2S3L!|'3M!z^3S!#82$3N!tY&SO2S3O!za0U!za6S3PQ3DQ!w~%WfPQ1lO2fPfC!w~'!ws%!wh%!w]%!wR%!wG%!w<%!w1%!v~%!vs%!vV<3HQ3JQ3KQ!u823NQ3P!|;p3CQ36!{f/!sM<!|e@34Q!#C>+G!#Ul$3Q!#9U'O7!|dC!|X&3EQ38!#V?$3FQ1Wf1Q!sm$!#9#/f0fSfFO2!wA~!wA&lQ1H!tO$S3R!#7x+3Q!#@8+Y!sH,S!yJ3T!#8'/3Q!{05U!#8'0!sh+S3V!{%'W!{%3!z^%S3X!{%&UO2S3Y!{%0W!{%8Zp-0!s%%Q!#b\-2MQ2Vg00^SS3[g00_?S3\!#>~$_hS3]!s1%`QS3^!xL'2!s%j!#Ss$\O1S3_O1S3`!#S}>!s$:2S3aQ!tt'a:!s-&c!#A+$g00b!#_n%beS3b!u7'!#\B%3Q!s9&XO2O4!#N+%cFS3!se%xO2S3dO3O3Q!v0$!t5%Q!u~,?!uN@!s%4!uVES3e!uI%f!t:'!tX%}O2S3gQ!t[7!sP+g!sS'vO2S3h!u,>2!s%j!uu;2Q3_!u`C!s$H2!u|1|O2S3i!s4'yO2S3j!u]5!x|&Q3iQ!u|'!uvz!s%~!s%?!y:$!s$~!s$H!wa2zO2!z\&!s$,g00coS3kO2!#:M&O3!#ME,d[S3l!si$!s+$!#V]%f2Q!#M[$4O2S3mO4f1!s7&3O2S3nO4!#;/B!s=;!#DDD2c!#DD'o!#;W'!#Nw;e9!s?7O5S3p!sc,!tCDg00e]S3q!s7$cQ19O3S3r!#;}&8O8!tWB!#>,;!u8CQ!tuPQ!#PV%!#t,%2S3s!tre2e!s_D!tgK2O!#R%,t!uOL2bQ!u?+S3u!uBG3u!u'`3s!u'$!x^+1Q1dO1O3S3v!tV&!tOD!#C$9!#V#86O6S3w!#CCMl!vg-x!t\]t!t_;7O6S3y!t#\!x@G!zi%?!zi+z!vx'!ta:8O6S3{!ta/!#YM@f@!vT&3sO3S3|!tC$!}j/!s$/!#Fu@i2O4__x!#oQ$Oi2P4__x3!s4$Pi2Q4__x4!s4$Q!#Q,$i2R4__p!sV%Ri2S4__p!sV%S!#Ce9oQ3V!#UH/!#De$4O2S3}!#DP-!#N_+6!#F^&f5!#V21!s<%!sb$~Q1af5Q3;O2Q1Vf9Q1Wf5Q!#xO,!sq$9O2!#|C$!#z9&9!#x9$Q1WQ2Df8f9O2Q!#Ga2!s+J!#SW&O!s+$P!s+$Q!#Si$!s+$R!s+$S!#Nr$WQ1^O2Q1afU!#Z1$3BfUfW!#PM%UO2S40fRf4f6f7f<f=fEfHfKO?!#K'^i2T!#SL$50!s7$Ti2U!s7&!#U5$UO5!#~g'fcS41g00gjS42fFfIO3Q2EO3!#ScAN!#[>$2z!#SV&L!#[,=Q!#[,EQO2S43!#[,@T!#[,-TO2S44!#KG/V!#KG5!zQ-!#Qs1!#>?%|Q1Cf2O2S45f1Q!#>%0!}GAhVS46!}J$|Q3zO3g00i9S47Q!s<&zQ3|O3!#6^'!#Z|CO!}7%!|V-!#wr$nQ2Df0f1O2S48!#{q$nf2Q48!#q5%!zO2f0fU!vs&!vB$9fQ!#V-a!tV/G!t%&JO!vR$:fK!t^%KQ4:O2!u{%`S4;g00jAS4<g00kJS4=Q1tfOg00lQS4>fNg00mVS4?!wI$MQ1CfM!s-&L!s-&K!s-&J!s-&G!s-&I!s-&HQ2Q!wb$!#D,3n3S4@!s0$o;S4Ag010?S4BO4S4CO3S4Dg011DS4EQ2gg012Mg013?S4FQ!$&i9!s%^}O1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bg014HS4cQ1XO1O4S4dQ2MQ4<g015QS4eQ4FQ!s`%fQ1qQ1}Q!v2+!sh%gO1S4hO1S4iO4S4j!se+6Zg017cS4kQ4i!}D$!#RM%3S4lQ4kQ!sx&rO3S4mO2S4n!sb%Q4e!sX'!$-2$!tA&!t4%oO1S4pO4S4q!sU'EQ2Sg018jg019\S4r!u'$!u[$sQ4cQ1oO!|7$t!s>$!u#$uO4S4vQ2QQ4<!ta%wO3S4xO3S4yO3S4z!#5CAOO2S4{!#:G+PO2S4|!#5P%!#4c/000S4}!#5S/R!#Yv34~!#5V5R!#t_2S50!#_k0XQ3Z!#i'~!#i'62b!#i',51Q32O7S52!#@A&g01:e!t#U34Q47Q2a!#@J&6!#isH!#ip,W!#ip&53f1O2S5!$1k$Cf1Q1XO3g01;I!#=M9>!#=/$TQ1gO2fTfG!#d{b1!#<:&1;fS55Q4CQ4bO2Q!s1&!||&2O3O1eQ!#5_%!s@$dO4eQ4;!{=$DQ4jQ4yg01<kS56!sK%1nfMQ1qO2Q1}fIfIf7g01>6S57!#5_$!#8q&fJf0O3i2V1z!vH$V!{6<4{Q4}Q4~Q!ys7!ypC!xAE!yB+!x=AS58!u2,0f0!#:d&S59f0fSO1!wW`1_fI!#dP%2DQ1og01>TS5:!#73$5;O2S5<O2S5=O2g01?4S5>fIQ5=g01?WS5?!#Du+IO2S5@Q1W!sF$O2S5A!#E'$!s;'!t5-Q1oO2S5BO2S5CO2S5D!t,$@BS5EQ5@Q5A!s+$Dg01@kS5F!s4$@Q29p-0Q5@!#<&$1AQS5G!#>=&W!v>$!vR$!#G&$!$HC$1B6S5HQ1Wf1f0O2O1i2W1y!sM$W!sS%S5IfIfIQ29!y?$O2Q5=Q5!sa$TS5JQ!#Hx-!s%&Y!t:0!s19Y!sS&!s}$g01C:S5K!td+C]S5LQ1Y!td&4O2i2X1m!sc$X!s+$3S5MQ1H!vQ$9!s^$HO2S5NQ5<Q5BQ!tg82D!tgE!sJ$!tg+Q!tb'Q5LQ2D!t],!tX1O!wz%!tX'!x'$PQ5;!yH%DAS5Qg01DfS5R!t\,5:Q5:!tT:5R!tN':f0O1!t>&0S5SQ1}Q1oQ5PO<S5TOBOBO<O6!}[T!#m-$5B!#|a,!s4%!#:#$5C!#HQ<Q5B!#HR?!sb0!sC$y!#l=%S5U!{s&WO2!#H</Y!#l]65VQ!#:>~!#:>0!#rV'!#Sx$5W!#|S05X!#W#Eg01EES5!{A$!#Xn/\O1O3S5ZQ5W!#I;'S5[!#tcj!#Th+!#tSJ1!$Lf+0O2S5\Q1Wf0Q1iO2S5]!#tl1S!#tl5UfHO!#tl_!s+$T!s+$UO4O3!#=O$<Q2WQ1=O1S5^Q5^!$@h&;Q5^O1S5_g01EhS5`Q1tfP!$A?$Q55Q4>fOQ!#Iw-N!#J#AH!#J/1I!#Iw8Q4@O3Q4AQ4BO4S5aQ4fO2!$DI%Q1}O4g01FiQ5^!vd%b!$Jg&g01GKS5cf0O1Q55Q5aQ4!vy$dO3O2i2Y2bs!wV$YO2!#=^0j!#=^0nQ4xQ!#=9-!$P#&J!#rc-nfNQ!$Ow/NQ1rO!$Kd$!#3@$Vf8!$Db%XO2S5eg01HHS5ffIO1O6!s}+!#?N&!tz$g!t10!sA'fO2S5h!t=0Q5h!t>$!s1$g!#t9$2!uO3n!uO1qQ4w!uO/2<Q!x`/5_Q!xS%QQ1K!$Nr$!#II$O4Q!w,,Q!w$%fJO3!u^&Y!uf'Q!#A-%fI!s`'fHfHf6!tB&H!vk$D!tM$!#>r$!#@y]58Q59f0fR!#?SdH!#>D/5:!um+1S5!w[$jO2S5kO2Q5>fHQ5kQ!#?I-HO2S5lQ1W!sA$O2S5m!#?I%!s;&!#?I/!#5B+nO2S5oO2S5pO2Q5EQ5lQ5m!s+$pQ5F!s/$l!#?D&lO2O3Q!#??<5IfHf!#='%fHO2!ts$oQ!#>h^!#>$'5NQ5jQ5n!#=u_!#=D'5PQ5i!u~'Q5QQ!#=4KS!#Pp'!sd'!#>8%!vr,qO<!#=3P!#=#$n!#=#/n!#=#+o!#=#>n!#=#@o!#^I=5UQ!#<Vq3CQ!#k=/!#:y`!#<5'<!#<$'!$0YN!#:u$lO2S5r!#:u0!{r%1o!#4[$!#:}1TfG!#:}u5eQ!#6q'!#5G:!#:t'd!#6G$!#5P?!#9R&pO2!#5Y-!#6x0q!#6x0!#Wc'f9!}e$!#7}$t!#Ps+u!#7c4vO4eg01Hi!sk%O2O6!s$'g01IJS5s!sS+!#YR%dQ4zO3O4S5teQ5tg01JR!s?$!s}$PQ5a!$Uf$4<!ta$!s/%!#Z8'!#Zp'j!sv,!#Yj'!s$'S5uf0O4Q!tK%PQ5aQ5uO4S5veQ5vg01KaS5w!$V/+P!$WN&HQ1IO3O2S5xQ1KfO!$Y;3PQ2BO2S5yQ1KfN!#CC$z!sH3FO2S5{Q1KfM!sH%|!sH3HO2S5}Q1KfL!sH%~!sH2!t^&U!t^'60Q1K!y7$3S61Q2pO2S62O2S6!sD$4O2fHQ5wQ5zQ64fG!s1$|Q63fF!s1$~Q62fEQ5wQ!sc$fDQ1IO4!s$'!tJ,!um$!#An%P!#An/O!#AvAI!#A~1J!#AnF65Q4f!$]A2!vz$Q55Q65Q4FQ4_O1S66!sL4{!sL-s!sD4}!sD-b!sD3!vk$!sD'u!sD&2p!~N%O!vt$7eQ67eg01L<Q65fPQ2Mg01MES68!#CL$MeS69O2S6:g01NnS6;Q1CQ69Q1HQ4fO4Q2MQ6:Q!s=,MQ66!s=6PQ4s!s=6SQ4b!s=6UQ4uO4Q2QQ6:!{W06<O3S6=eQ6=Q5wQ1VQ4|!$Bl%^O2S6>!#59$1V!#p[$fOQ3;O2S6?O2S6@!sA&3IQ1WfN!$7e&cO1O1S6AO2S6BO2S6C!sN'@Q1WfMQ1gO2S6DO2S6E!t+'tQ1WfJ!#O;$6FO2S6G!sA&!#?p$LO2S6HQ1WfL!ti&IO2S6J!sK0KO2S6KQ1WfK!#7I$6!s]$M!{^&NO2S6OO2S6PO2S6QO2S6RO2Q5wQ4|Q6>!#e?ARO2S6SQ2jQ3O!#e5&9!#Pp16!$@-/fU!#e536!$@,040!#<80S6V!#s^2!$Y9%6W!u[&XO2S6X!#RK/Z!#RK66Y!#ef[!#dr+!$NzL6!#f}&54Q!$N_76[!#cb$Z!x-&\fZfN!$Iby6SQ6TQ6UQ!vm26WQ!v5^!#?^:2!#?^F5Z!#TU&6]O7S6^!w%+6]!#h0Qf1!#?l%!vf$_O2S6`!#?i%!s8$a!wD5f!$$5&ZO2!w>eO4Q5wQ6@Q6RQ5wQ2zQ6?!wRY!$Oh-Y!#n'%!{G$bO2fYfL!y6~!y6?!$II:Q3[!$AO&j!s/'!$=C$wO2!$AQ'!$=47Q!$=/-3nf2!$=4&O4f!sC+mf4!s=,O!$=,D!z5@!$1i$4O2S6cQ35Q!$5db!$9/K1@!$5F'Q3w!$5F\y!|fG6!$?G&!t6]uQ!$4XK!#Jc&!vi'!$4@H!s+$!$%w%!s+$!$4$%!s+$R!s+$!$3p91af2!$2m&Q3}f5!s0$f7Q1Wf2f4!#Y%$VQ3~f9O2Q1Wf4!$d?3!s+2!$2?L6\!#9h%YO2Q1af!$eM$S6dfXQ6bfZfYf@fKfLfNO;!}\_!#3T%CQ6QQ5wQ3IQ6B!#3Ta6dfXfK!#9S~!#9St!z?P!#h+$6A!$[T+!#99N39!#8}$6!$hH0!#8z+6X!v^e!xE&EQ6P!xE$@Q6D!xEZ6ZQ!#>|&W!#{`$WfJ!#>y~!#>y~!#>yT!#lh/[O1!#l`+6e!#4f,6e!#?-ZgO2S6!$xy$f1!$x62!#?$2W!wEg!y3&GQ6OQ5wQ2tQ6F!#?$bafTQ1m!$%mh!y3~!y3o!$ym+m!$g>,!#3OT1`!#3OX!$z1,!%?1&f1!st$!yW844!wbe!yP&JQ6N!s/$HQ6I!wv~!wvN5X!$uMY6g!$2[+5\f1O2!#MX9h!#5Z$VQ1iO2fVfI!{M~!{M~!{M45[O7S6i!#M$_5]O2S6jQ!#Ll:!#z>+V!vZg!zE&MQ2p!s/$KQ6L!#LqdU!$u[$UfH!xH~!xH~!xH4!#k~0x!xEVr!#3\'l!#3\93Y!vOeO4!#c`/!#cd'!#\H%g01ONS6kQ4>fQ!#cf/P!#cnAJ!#cv1K!#cfGlQ4^O2S6m!#qe$6mQ!%Qx&!tb,Q6kQ6lQ4_O2S6!#r6%6nQ3;!sO;`O2S6o!sO&o!#Dk$!sO8aO2S6p!sO&pQ!%QS,!sO2gO2S6q!sO&q!#\s%!sO7hO2S6!x8%Q6r!uC>oO2S6s!sO&s!$XH&!#e:-!#e>$teQ6teg01PSQ6lQ2MQ68!#vl$O2S6uQ6;!#vz%4^Q1^!#d@%!s=/_Q3;!s=6`Q6AO4S6v!s@4aQ1g!sW6gQ1`O4S6w!s@4h!tG9oQ1lO4S6xQ2QQ6uO1S6y!xz1S6zO2S6{eQ6{Q1IQ2peQ2peg01Q]Q4>fR!z?0Q!zGBK!zO2L!z?FQ6yO2S6|eQ6|Q5wg01RgS6}Q1tfTQ4>fS!tP0R!tXBL!t`2M!{iH~Q6;g01T0S70Q2KQ4mQ2SO4S71O4S7!yS$!t`'!sR$Q!sM&l!sM&3O4S74!sM<mQ2gO4S75O4S76!#gG$77!#g3$!#e-%nfRQ1qO2S78O2S79!s>$!s;$r!$_F%S7:!#gZATO2S7;Q2jQ3YQ!%$m,fV!#f-37<!#ga/W!#ga37=!$Mp5WO!$Mp27>!#gh2!#gE$S7?!#T~%Z!$;21\!#ge67@!#8][!#ge,!#[zE!$\>%4!#Ea&!w8$AO3S7B!#LU&7C!#9/O54!x1,1!sw&DO2S7E!#LE9f\Q1^O2f\fP!#9=`S7!#L4<7;Q7<Q7=Q7>Q3RQ3TQ3UQ!%,a4!wS%S7G!ws&\!ws2^!ws8H!ws\!#hW,!ws@!wm3rO2S7IO3S7JQ35!$>0+S7K!wsP6`!|f&1!sz&L!|i&M!#Q:=^O2f^fRO3S7N!wv_!s+$!$&3'!#:++!$9T$6~!$9T$7O!y[&PO!$9W&7O!~d,O2S7Qeg01U7S7R!s\$mO2eQ2Kp-0g01V=S7S!#3~%71O3g01VZS7T!#4D&g01W_S7U!sI-S7VO4Q!ss%7VO2n!%_t&20101eQ72eQ5wQ74Q77!$97%N!w\$!$,y$!vn$O!$;t,!$Ah&!$:#$wQ3I!sK&N!sK2!z|H!zp/7?Q7@Q6gQ!#Kc&X!#Kc$!#_e|!|VG7GQ!{y_i!{yR5WO3!{k0!{hQj!{h,!wS0!#L7B!#r&$M!w-a!s+$!{i-!y&$XO2Q5ffN!$Bj$!{|5iO2S7W!$B7%!{y'W!z/4e!{%&4l!{v+Q!{q,3O3Q!{l,Q!{g,3O3S7X!{g,X!{g64!{g%6!#N>%1VQ79Q7:!#E+%a!$ef%2S7YQ!%\Z%1X<S7Z!t=%1KQ78!$GX%Q2gO3S7[!{cJ!z1@Q!#VNo1Q6]!$:UD7CQ7K!$9xK53Q6_!vD%7EQ7MO!$9_2^fRO!$9_k!wj$YQ7[!v45!#u<$!$_fH7AQ35Q7I!#tn'!u_9Q7Yf!$xc$;g01Y<!xZ%78Q1}Q!#=/a!#3Wa!#<RO7B!#<R&oO2S7\O3S7]!#3e]!#<O%Q7D!sx$!#3a9Q!#<8lQ5?g01ZLS7^!$Em+}!#3/%!$Eu%!uR%_Q5G!#M/%7^Q5:Q1ag01Zf!$FL35q!$\U,!yca!$Y?$7\!ycD_!yc'O4Q!%xv-S!#>L%`Q!%xj/Q7`Q5!%~^%f<f1g01[H!s\,T!s\&a!%sz$f1O2S7bO2S7cQ1WQ7b!si$a!si$S7dO2S7e!}^&!sG1!$DO&S7fQ5EQ7cQ7e!sJ4!$JD,oO1S7gO2S7hO2Q5HQ7cO1!$ME?Q7bQ7b!$J`%7bO2Q7dQ7h!$MH9nQ!$MHDn!sS&!$cI41n!$cI8Q7aQ7a!tR'aO2Q5;Q7gQ5T!$L1$f0O4Q7f!#N=AW!$L'$6X!#N:/Y!#Gf2!#N7/Z!%'VEZ!#N42!#I<2]!%'S-]!#I91_!%'P<!{@3!$+F$45f!{K+O4!#9EY!#6`@BQ35!%<f,7i!#mSAsQ2bQ7]!#n24!#:D:!swIJ!sw+!$&2H!zC'!|t'0!|t&j!%a%$Wf1!{x$j!|D+!sQ&7D!%,A$Wf2Q7!%ou2!$%W%f0!}a&<O2f_f:!#BF`i2Z3Hx!#3X$ZO2i2[2Hx!u;$[!|4%O8!#bT&7Q!s+$!#@H%Q!#@C-PO1g01[oQ1hQ1r!$a/%!#@R%!#BP%!#B0+4mO4!#BU45!#BU:5O3S7k!#BU+k!#BU56e!#dV'g01\O!sm+!#_h$!sp$O2S7lQ71Q2MQ7lQ73!s/'5Q2QQ7l!#[?&S7mO4S7neQ7ng01]Yp,2fxQ1tg01^fS7oQ4\Q2MQ2KQ2g!s/'S!|1$K!sj%S7pQ2MQ1;Q69!v7$`9S7qQ4iO1!s>-Q7qQ4pO1Q2Q!s9'!se'rQ6<Q6zQ7mfT!#]4%S!#]lAM!#]t1N!#]d8S7sQ4@!#]e$Q26Q28fUQ2?g01a?Q4c!&,x$7t!vV$9Q4F!#;5$!s4,!$_L&!s9'f!sB-x!sP0y!s40z!s40{!s40|!s40}!s4/4G!s4,u!s/%g01bIQ42Q4pQ4sO3S7!s?&Q4rQ4iQ4c!#If'1O2S7v!st-K!t&0L!s40M!s40N!s40O!s4,rQ7uQ66O2!sE-Q!sS0R!s4'g01cR!t[$7O1S7w!to$bQ4cg01d[S7x!tt+!st,!w@-4U!s}0V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]O!zJ$!zG$3!s$aS7y!$P1$e9S7zg01f@!%3T&}Q7vO4!}%$zO1O3S7{Q1uQ4o!tZ&!#jC1!%Yz~!%YznkO1!s$OS7|!s;7}O1!s$OS7~O1S80!#l>5_Q1GQ!sv$!sB+!#mS7GQ7|O1S8!sN-!#mJ6!t2/x!sF31v!wn&7~!td$82!t_5!#G`&!sB8w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=84G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!#uc2!s$cQ2MQ70Q4m!s/'l!s8-QQ70O1O3S8!sR+!#@S$70O2S84Q!#s6$!s]%4mO4Q2QQ84O1O3Q8!sU'!s%&9Q1CO2S85Q5RO2S86Q69O2S87Q6;Q!s4$!s/$5Q5RQ6;!sV%!%Cc$O4!$jp,4p!v:%!s^BfQ1qO4!#]V$4i!tg&7!#9F%9S88Q5uQ29Q68g01gGS89Q2W!$h|$2S8:!sy$!s9+Q!sU$O4S8;O2Q1DQ8:g01hQQ1tQ!#Bd%gQ7pQ7rg01iSQ26!#Am$g01j`Q1CQ7sO2Q7mO5Q!$j1&8Q8;O3dQ2hQ2!&FY$8O2f4f3!&JB%LQ!&F_/1k@S8<Q4>fU!#yQ/!#BsB!#yI&!#yi,!#yQD8=g01lFQ88O1S8>!&MD$VQ2J!#H>%!&DV$1mKg01nTQ6<g01o]O2Q8>!#?$$SO3S8?!$fS%!&C5$W!&C50\1rpB112\!uT$20aS8@Q1tfVQ8=Q88O4Q2=Q1t!&I$'UQ28fVQ!&I<0!$gS%8=g021f!t}&A!&I;$22iS8BQ8=fVg0241!sD&C!&I9'!#L\$i2]1!$P-$]O2!w9/Q!w4%V!w40U!w<BO!wD2P!w4HDQ!w&0!vW2X!vW/!vR+Q!vM%WQ8D!vM7VQ28fW!vM:DQ!vC%Q8BQ8DfWQ!v44!v/%!v,0!t-1WQ27fX!t-327Q2@fX!&Kt%V!%0D&!&Mb'R!#iv+!&Mb7!&MJ'UQ2DfQQ49!sO$!$m9/!&L{'T!&L{5!&Lc'S!t8-1O3Q2JQ!&Jf'!vu%Y!vu4!&JX'!ut$6O2f0!xy0X!xy0W!s-&V!y1:Q!y95!xyFE!xy@Z!xy?YQ8E!xy7XQ28fY!xy:E!xy/EfY!xy5!uv,Y!uv0X!u~BR!v-2S!uvHFQ8>f1!uv51E!&Z;$Q1Ef[!u|?ZQ8F!u|7YQ28fZ!u|11!u|'F!u|/FfZ!u|3!{o>[Q27f\!{o9\!zh&Z!{o4V!{oKYQ2DfUQ6b!{o>X!{o?W!{oD]!{oH!xq%[!xq0Z!s-&Y!y%:T!y15!$5oD8>f3!xn86!xn'^!xn?]Q4>f\!tu0[!t}BU!u,2V!zhHG!y|7\Q28f]!x|14!y|'G!y|/Gf]!y|4!uj57!uj'_!uj?^Q4>f]!uj0\!urBV!uz2W!ujHH!uj7]Q28f^!uj15!uj'H!uj/Hf^!uj1!|f>_Q27f`!|f9`!{_&^!|f4Z!|fK]Q2D!$ou'\!{V&!|m9\!|m?[!|mDaf1O2S8I!|pD!xi29!xi$!s^2!xc-aQ4>f`!xc0_!s-&^!s-&]!x{2Y!y'5!xcFJ!xc7`Q28fa!we18!xc'J!xc/Jfa!xc2!u9+bQ4>fa!u90`!uABZ!uI2[!u9HK!u97aQ28fb!u919!u9'K!u9/Kfb!u9/!zt>cQ27fd!zt9d!yf&b!zt4^!ztKaQ2Df]!zt&`!zt@`!zt?_!ztDe!#8cH!x5$dQ4>fc!x50b!s-&a!xE:\!xM5!#8hE!x25dQ28fe!w61<Q!%5?'d!tc0c!tkB]!ts2^!yrHL!y@/Lfe!y@1!t|0eQ28ff!sB$S8M!s=+=Q28Q2@ff!x%&d!y74`!y78S8N!%Fb+!t7$!s{0!u|+e!u|0d!v+B^!v42_!u|HOQ7t!u|+OffQ7{!u|;fQ28fg!wz1>!uy&g!uy&e!uy4a!uy8!z^%ef0O1Q8NQ2:Q2;Q57!{-$8!s+$!tI0hf0fi!tH1@f0Q2@fi!tG&g!tG4c!tG1S8P!tJ+0127f1Q27f0O6!t92gQ27fh!t:1?!~h&h!t;&f!t;4b!u\8g0255!#3y:iQ27fj!#3y8j!t7&h!t74d!#3yJgQ2Dfc!#3y%fO2O2S8QO2S8RO1S8S!#4&7f!#4&%S8T!#4,7e!tK,S8U!#409k!#40Bf@Q5w!xO3Q27!xP4Q27Q!w|+!t],1Ef@Q2BO2!u++2Dfb!u`&e!#6[+S8V!s[3F!s[+e!ua+WO3S8X!sP3H!sP&h!w80!s|$Y!uk01EfB!#Cs&j!uq5S8ZO2S8[O2S8\O2f0Q5wQ8VQ8\g025OS8]!tB+1NQ2JeS8^O2S8_!~e,h!~e0g!s-&f!s-&e!~}2a!#3,4!~eF`g025mS8aQ7yQ8^!va%!vI%Q41Q42fbfeO3!y_$1S8bf<Q8^O!%SQ$:Q8bO2O6!v/&8_Q8bO3!~+&!si/cffO3S8cfg!t+%!'#+%!#R3$!{T$2Dfd!x7&g!x7'S8d!}j'!$IF$Q8QQ1C!wE'!s`$0fh!#4s$!sQ'V!sQ'R!sQ/!#3u$!sJ,!u4&SO2Q1nQ8QfgO2fKO6Q8cfLO6Q1EfA!z$$f0O6i2^1QpB212^!x2$XQ8[Q!x,/Q!x,%eO2S8f!x,&8`Q!vr&!zW%1Q8Wf<Q8e!vZ,W!vZ/fQ8W!vZ+8T!vB5g!#>]'!v1&!sl&T!z@%A!{J$f0O6!tx-YQ8Z!tx0T!tx%gO2S8h!tx4g!xl+g0272S8iQ7w!#4&$!#yf&!w_&jf<Q8g!uA,j!uA/hQ8j!xu/!sm+e!sm,S8kO2S8l!x|5hff!#3s-m!uh,g028;!xD$!xl%KQ8lQ8U!%Zt&:!$3;&KO2!xs'k!xs'Cf0Q8mO!%ayB!$5x$jO2S8n!&+++kO2!$6&/lO!$Vj28o!$6,/m!$]>38p!$605mO!$]>28q!$632p!$XI$8r!tZ&p!$661r!$XI68sQ!$BrA!$W|M!xi,3S8tQ47Q!%pJ%4!%p7-!$H7E!&8b%f0!sy,Q1hf0!#6e,!%~U%f0fo!%e}a8lg028XQ8k!x[<8nQ8oQ8pQ!w<28rQ!v_E!$K|Se!$8^D!$aO@!wS'!#|a$uO2Q35Q8t!wF+!sc?8t!%$f+81!&ieT53Q!%/2$VQ1aQ8uQ1nf1!~+/v!|1%8v!t,%!$MW2ofbO!$MW_O2O6O8!#5?%H!#5?-f8!$tM+i2_3Hms!s?$_!s+$4i2`4__rc!s4$`!uK$_i2a4Hinv!s4$a!$BJ$n211100001012!s/$!}r&4i2b3Hfr!s3$b!sSEc2H!#n\$c!sRC!s+$6!sL'0!sL-!'>^$i2d1e!u-$di2e4Hsok!s4$ei2f3Hfb!s3$fi2g3Hv!s3%gi2h5Hpin!uy%hi2i4Hsc!$<O$ii2j3Hs!v$%ji2k2E!'1u$ki2l3Sll!s3$li2m2P!sX%mi2n3P4!s3%nQ28!w<+4!#SX=J!#96$9eS8wO1fK!#Fg21KQ8wO1Q2@fK!#:z%I!#Fl3E!#FlA!';J$N!#C\'HQ2DfDQ3:!#D2&!sQ3Q!sQ+GQ!'<A:T!#D%'F!#Su4!#vF+Q!';U-2N!'N>+2N!'@Q%!sF/!'P1,2P!sF0N!s/'T!s/'QQ!';Z0Q2SO!'Ob&!#H2$L!#U<Dei2o2WN!s5$oi2p3Cb!&2I$pi2q3Cn!$B?$qi2r3DnF!s3$ri2s3Hlt!s3$si2t3He!sM%ti2u3H!sg&ui2v3H!sg&vi2w3Hh!|S%wi2x2H!'<\$xi2y2Hh!s2$yi2z4HFR!'7V$zi2{3HF!|,%{i2|3H1!{r%|i2}3H2!s3%}i2~3H2!'0w$~i303H18pB0130i312H!u`$31i322!tt%32i334byte!s4$3i342!tt%34i354hav!s@%5i364bits!s4$6i374hold!s4$7i382!tj%3!t<$2]i391M!s7$9o").
Qed.

(** the loop's last byte (extra <= bits + 8): s0 = length from state + 92, to the add (a0 = extra) *)
Lemma dx_pull_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S hold bits have nx byte ex len : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 21 = zw have ->
  getr R 10 = zw ex ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  0 <= ex <= 15 -> ex <= bits + 8 -> 0 <= len < 2 ^ 16 ->
  (S + 7176 <= FR + 128 \/ FR + 136 <= S) -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (S + 108) 4 len -> cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom)
                (mkst R' (zw dx_A) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 8 = zw len /\ getr R' 11 = zw (-1)
    /\ (forall q, reg_in q [8; 11; 12; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S hold bits have nx byte ex len H2 H26 H18 H21 H20 H10 HFR HFRa HS HS2 HSa Hh Hb Hhv Hnx Hby Hex Hle
    Hlen DfS DnF Clen Cnx Cby WN.
  unfold dx_L, dx_A. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  symex DPImg.psegs dxA_C 30%nat [true; true] [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (21, EVar 36%nat);
     (10, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^40); (35%nat, 41); (36%nat, 2^31); (37%nat, 16); (38%nat, 2^63);
     (39%nat, 256); (40%nat, 2^16)]
    NoRegions [FR; S; hold; bits; have; ex; nx; byte; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xad0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (8%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop with have = 0: up to in()'s entry (a0 = in()'s descriptor off FR + 120, a1 = &next, ra = dx_R) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0xad0 .. + 0xadc): the descriptor is loaded
   from the frame cell FR + 120 (1.3.1 kept it in s9) *)
Lemma dx_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dx_L, dx_R. symex_pc_lit.
  symex DPImg.psegs dxI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xad0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma dx_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dx_R. symex_pc_lit.
  symex DPImg.psegs dxF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xae0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.

(** length += BITS(extra), DROPBITS(extra): to the distance code's setup (a1 = -1 on entry at 1.4) *)
Lemma dx_add : forall (M : word -> option byte) (R : bvmap 5 word) (S hold bits ex len : Z),
  getr R 19 = zw S -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw ex -> getr R 8 = zw len ->
  getr R 11 = zw (-1) ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= ex <= 15 -> ex <= bits < 64 -> 0 <= len < 2 ^ 16 ->
  (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw dx_A) M s6p_rom)
                (mkst R' (zw dd_S) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + BITSv hold ex))) s6p_rom)
    /\ getr R' 18 = zw (hold / 2 ^ ex) /\ getr R' 22 = zw (bits - ex)
    /\ (forall q, reg_in q [11; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S hold bits ex len H26 H18 H21 H10 H8 H11m HS HS2 HSa Hh Hex Hb Hlen WS.
  pose proof (BITSv_bound hold ex ltac:(lia)) as Bi.
  assert (P15 : 2 ^ ex <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Eb : Z.land (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) hold = BITSv hold ex) by (apply idx0_probe; lia).
  assert (Eb' : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) ex) (-1)) = BITSv hold ex)
    by (rewrite Z.land_comm; apply idx0_probe; lia).
  unfold dx_A, dd_S. symex_pc_lit.
  symex DPImg.psegs ddS_C 14%nat (@nil bool) (@nil (option expr))
    [(19, EVar 32%nat); (18, EVar 33%nat); (22, EVar 34%nat); (10, EVar 35%nat); (8, EVar 36%nat); (11, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 16); (36%nat, 2^16)]
    NoRegions [S; hold; bits; ex; len] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb5c))) M s6p_rom) R' HR Hfr Hms.
  all: rewrite ?Eb, ?Eb' in *.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DXA" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.

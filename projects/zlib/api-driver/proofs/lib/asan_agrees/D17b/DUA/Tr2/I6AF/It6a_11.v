(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop after the replication (            +0x760 .. +0x82c):
   the backward increment (+0x760, loop +0x76c: incr = 1 << (len - 1), halved while incr & huff), the count / next
   symbol block (+0x780: huff updated, sym + 1, count[len] - 1 stored as a u16 (count's shadow is shz0); a zero count
   with len = max ends the loop (+0x9e4), else len = lens[work[sym]]), and the sub-table test (+0x818: len > root and
   huff & mask <> low goes to +0x890). The model's pieces are I6S/S_It0's tr_incr2 / tr_huff / tr_c / tr_count /
   tr_brk / tr_len / tr_sub. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_It6a_11 () := KReplay.lz_vm "#$%cC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24I6AF5ItFpA4fi_SC9!svULibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v=n5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!x5rF!unrFs!swrs1!uhrI!v}=sub!u4rIsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!{w>N02I45stdpp9bitvector;definitions2bv00I!sg+4Init9Datatypes6option!sH/!}&6!sf35Logic2eq00C8!v6T8PropExec4getrK!u4D!}^-!tL-4True01C!se@4BvWf!#4?U2E1:SymEx2Expr2zw!uw83and00!yM<2le!#4x?1!s`>tK!t?<!s]=4land!wq9or!tw>;land_nonnegK!se;!wL3!yZ,4list01I4!t,&9micromega:ZM!s1';!tB%!wE$!zN>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKi!w54!u@-uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3K!#4lB2!wk<8B!sl&C!z\@CZ!sT$Checker_soundK!#5J:1!xb=bool00K!sFA1!tZA=!tZ0C!{R<4findC:!#:5YI6S5S_It09!~[$le_l!~~<!sI%comm!sI<8eqb_spec!v:<7reflect!#46=3eqb!#9`9x00I!#E-_7mstepsF00!#=`b3D6A6Segs6a8s6a_segs!#;L_mkst!tcn7s6a_rom!#;=X9!#;=$Tac6reg_in!#8EA2!{SB!sF-5Lists7ListDef6Forall02I!tvX6!tv%8sidecond00C!snac_denot!vTc3mkEC!v1;3app!w]dNoVals!smc2F0!uadF0'K!x'i1K!#G4?5Instr;branch_!sX$2K!#C\b4expr06!snj!{n=3nat!sEC1!tTj!#<=6!#Bc:2!#={C5Psatz06!sOK2!tLN1!#Ci?3!sD@!#@,I!#?BF6!#@QD3!#J^ded!#5\B1!#4l_9scs!#4mh=!t^%_of_rev!#<{7!#N7$!#3Dc7pins_ok!#B'<prod!#>5W!|$7!#Bs=!t6$!yjJ5!yFE7!yFevv!v|c8vb_goalsI!#3~?!x4d8f!t6&!sodrg!u#&!{o_6region!uNX!#D[,6acc_in!uJY7!tY%F7accs_ok!sla8run_accsC=!uHU!#\o37It6a_113FXG6itC11b!}~dNoRead!xod;entry_state!#Aw;6length!vqa<symexF!#OL%!#6v`ym!u$%!#=Xk:!{fas!vd$!#64Z!uM5!#G|`3run!#b7=N00!#`M@;bv_unsigned!sPA5bv_eqC!#:N68eq_ind_r!uA`7reg!~+]!we+_reg!|9d7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#A{^!v-+_lo!#du9ex01!zb<tra!wQb6sr_ge!u5Z!#48,6zw_eq!#[3<7div_mod!uA83not!#[$<mu!#\U<6modulo!sF<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#B&;:comparison!#]u=7!sL%e!sG<<eq_decidable!#MbM3!#N_J4!#F<=3Pol!#{Y>1Z!t6M5!sOK7!#NaE7!#HAD5!#Ko75Fals!#Kpe:!#^G$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC11a : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x7bc))] [].
Definition itC11b : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x7bc)); (addr! (AddrA.f_inflate_table + 0x7d0))] [].
Definition itC11c : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x86c)); (addr! (AddrA.f_inflate_table + 0xa34))] [].
Definition itC11d : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x684)); (addr! (AddrA.f_inflate_table + 0x8e4))] [].

(** the low slot's 64-bit value against huff & mask *)
Lemma lowv_cmp : forall a l, 0 <= a < 2 ^ 31 -> (l = 4294967295 \/ 0 <= l < 2 ^ 32) ->
  (a =? lowv l mod 2 ^ 64) = (a =? l).
Proof.
  intros a l Ha Hl. unfold lowv. destruct (Z.eqb_spec l 4294967295) as [->|Hne].
  - change (-1 mod 2 ^ 64) with 18446744073709551615. destruct (Z.eqb_spec a 18446744073709551615); [exfalso; lia|].
    destruct (Z.eqb_spec a 4294967295); [exfalso; lia | reflexivity].
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_small by lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; apply zw_eqm; mlia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | unfold szwrap; mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
Local Ltac rgm HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; mlia.
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac km_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).
Local Ltac ms_destr HS := destruct HS as (S31 & S5 & S24 & S15 & S30).
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

(** IB0, +0x760 -> +0x76c: a0 = 1 << (len - 1) *)
Lemma blk_IB0 : forall regs m len,
  getr regs 15 = zw len -> 1 <= len <= 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
   /\ getr R 10 = zw (2 ^ (len - 1)) /\ getr R 25 = zw 1
   /\ (forall r, reg_in r [10; 25]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m len H15 Hl.
  assert (P : 1 <= 2 ^ (len - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia). assert (Ep : len + -1 = len - 1) by lia.
  symexF s6a_segs itC11a 10%nat (@nil bool) NoReads [(15, EVar 32%nat)] [(32%nat, 16)] NoRegions [len] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7b0)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "IB0-LEFT" G end.
  exists R. split; [exact Hms|]. split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; apply zw_eqm; rewrite Ep; zrw; mlia|]. split; [rg HR (25%bv : reg) | fr_weak Hfr].
Qed.

(** IBT, +0x76c: a1 = incr; incr & huff <> 0: incr >>= 1, back to +0x76c; else +0x780 *)
Lemma blk_IBT : forall regs m c h,
  getr regs 10 = zw c -> getr regs 24 = zw h -> 0 <= c < 2 ^ 15 -> 0 <= h < 2 ^ 16 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
                 (mkst R (if Z.land h c =? 0 then ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word)) m s6a_rom)
   /\ getr R 11 = zw c /\ getr R 10 = zw (c / 2)
   /\ (forall r, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_11 ()) [] "#&pdp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001@S1!sI-g002BS11g002`S12Q!s%$g003ES13Q!s7'!s%-3Q13g003jS14O1O1S15O1S16O1!s$%S17!s,%8!s8,9O3g004O!ti>Q!td'g005`S1:g006=S1;!tt&6ZS1<Q11!tR$!tG&=!s6$3!s6&O2S1>O2S1?!sM'!s%M3!s%I!u`$@!uN'!s$SS1AO2!tj$8O1!v0$77!v0Gp,1F!uI7!we%!v&&BO1S1CO1S1D!t>,E!t4$8G!t4GQ1:Q!w4$FQ!ve%FQ!t~+D!t~&9X!t~I2s1!s^$7O1S1G!sa$:i!tSI!x$S!ux,HO1S1IO1S1J!s7%K!wI7LO1S1MO1S1Ng00<9!t@O3!s+'3!s2'!s>+!tR&OO1S1PO1S1Q!tK5!s$7Q1NO2!v?$<V!wlM!x|=2!th4!s+%!v;$RO1S1S!t]?S1T!xl&U!xl,!sq+!yz$V!sR&3g00=gg00>SS1W!sC&Xg00?1S1YQ1WQ1KO1S1ZO1S1[O2S1\Q1[g00?TQ!sF&I!sq%pB1000g00@6S1]Q1]g00@TS1^!sV%@nS1_f3g00AoS1`Q1X!td$!{R$ag00BRS1bg00BnS1c!sD$aO2dO3S1dO2g00CQS1ef!u%$Q!sz$Q1_f4Q!sp,QO1S1fQ1bQ!sf&f!sf$O2Q!s^'g00DUS1gg00E0S1hg00ELS1if3O2S1jg00EjS1kf3Q1<Q!#4E%@!#4@$lO2O2Q1gQ1jQ!sH2JO1S1mO2S1nO2!ty$FFS1oQ1hQ1ig00FaS1pf5f4O2S1qO2S1r!sB$qf5O2S1sQ!vK$!t&$hQ1iQ1pf1f0!sq&G?S1t!s?%f2O2S1u!s3&!td$vO2S1w!w?%Q1tQ1v!sD&0O2S1xO2!sy,2f1O2O2!sR%S1yQ1w!sC,3f2!sC,g00GY!tQ%f0n20010!s#$12!s-%0i201bpB0120i211a!s1$1!u='ypB1120!s+$1f0f6f5g00H>!th&6!tc'f5O2p-0!y>%HXS1zg00I8S1{O1g00IdS1|Q!s3&JDS1}Q1]!ul%~g00JbS20Q1]!sE$K@S2!s-$dS22!s;'LOS23g00LnS24Q24g00MNS25g00MnS26Q!sQ&Q23Q!sG$Q!sB$NRS27!sB:O6S28!u#%OaS29!uf$iO2S2:g00PDS2;g00PkS2<!sA$4O2S2=O4g00QNS2>O7S2?g00QnS2@!t27f3O6S2AO7g00RRS2BQ24O1Q2?O8g00S4!sZ,5O2S2Cg00SVf0f2g00THS2Dg00TbS2Eg00UBS2FO2S2GQ1^Q!s9%bf0f2O2Q2FO3dg00VN!u9%f1O3O4S2Hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xp$5i264__p!s4%6S2I!xM%!{@$xf1O2Q1v!yy%!y3$5!s+$6S2Jf0Q1kf7Q1lO2f7f3O3i277__arith!t8$7O!s;$81H!s5$8g00Vmf5f4Q2IQ!sg'6!sg%6f2O3!s\%!sD/5Q1nO2f5f1!sD'O4O4!tk$rQ1s!||$X9f6f5O2Q1^!u/$p!s5'pf5f6!#80%X\!s?%7O2S2K!xo$g00Y>S2L!s^&!s<%3g00YaS2M!s6&!w?$MQ1pf7f8O2!s9$Q2EQ!s]+1pf8f9!s@%3g00Z>S2NQ1\!s%$gg00ZXS2Og00[`S2P!#BE']4S2Qp,2fxf>Q1`Q1Z!#9N0!#9?13!#9H0!s%+CO1S2R!#9D72!#9c/S2TQ1bO3S2Uf=g00^5S2VO5Q!tS'0Q2EQ1[f2!t[4!t:'!sv3W!sv&XQ2Un!#3u&20000f=Q2VO5!wn&!#8D&0!#8D,VO1S2Y!sg&ZO2S2[Q1ef<!#8v$!s[7a!sS&\O2S2]Q1eQ1;f<Q1=O2!s[%YQ1XO1S2^!|G+_HS2_f0g00`OS2`Q2^Q2\Q!s/&Z!s/&!t,&m!t,$Q1zQ2^O1O3O3O3S2a!y;$`oS2!tJ$c!tf,2f1O2S2dQ1_f@f1O!z{$1000i291r!|2$9O2O2O2i2:1R!|k$:O2f1!yL,9f:!yL&S2eg00aOS2fg00b0S2gg00c8S2hQ2Pf<g00d>S2i!x#$eBS2j!zn$`Q1]f;!s-&:Q1zQ1]!u2%g00e_S2k!s0$ffS2lg00giS2mO4S2nO3S2og00hmS2pQ2bg00j5S2qg00jgg00koS2rg00m7S2sQ!s%~sg00mVS2t!yh%uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EQ2rQ2sQ!s4%FO1S3GO2S3Hg00n5S3IQ1iO1O4S3J!y[$gO1!#6F&!s%-2`Q1{g00o=S3Kg00oiS3LQ1]g010RS3M!sJ$yO2S3NQ!s?$Q!s:&xO2S3O!s4'tO2S3P!xW%11;S3QO2S3R!t,%Q!s/\1zQ1{!{c'!s$,Q!#=h'11gS3S!te$!s+$!#=t$3O2f2!s2&4O2O4f1Q!sL-g012ES3T!z[$f5!sO&5!sO$5Q!s>&O4O4S3UQ!#>\%Q21!#<W6Q!#=z8Q28!v5$!#=U$3Q1OO1O2S3Vg012cS3WQ2:O4Q2>O7S3XQ!#=6'!t2W=Q3WQ3V!su+Y!suD!#@A7Q2?Q!#?397O6O7!s|Bg013JS3Z!u7Tg013nS3[!vN-HO2S3\Q!#AN%EO2S3]O3S3^Q2;!sJ'OO2S3_!uk&!v@A!t&%3_!sw'!|4$`O3S3aQ2;Q3\!sl&O7S3b!v[C!uXVQ!t6%!u/&!#QW%2S3c!u4Oc!u4'9O2S3dO3S3e!u4$_!u4-f!u4x!w=$!t|Ke!vq4g!tc,!{-E!{}-hO8!s$,Q2CQ2!#C:$2!#Dp$!#Dg$!#D_&;4__x2!s4$;i2<4__x3!s4$<i2=4__x!sP%=i2>4__x5!s4$>!#E7$!#5l51^Q1]f4!#;Q$3i!s6&1f5O3S3jQ1gQ1uf7O2Q!#Mj%:f5!zg$!#K\':f6!z#&kf5!#OY$!sP'7!s?$!#D=$!sa'!xC$lf7!sP4!sz49O2!sM'!tb$6!tr$!#G4'!s+A!#GR&;!s+$<!s+$=!s+$>!#Gj$f0!t8$pf<f;O2S3mf<!#F4$;f<O2S3n!#W+%1Fp,1SQ3mf1f5f6p,4HdFs!s,$S!s,&FO<!#Gb%!tw$g014QS3oQ2nQ3HO2Q!s1&!#:D%2O3S3peQ!#?E%!sA$JO4eg015US3qQ2gQ2oO2S3rO6g0166S3s!sQ+2`Q2gQ!#;-+O3S3tO4S3ueQ3ug017=S3v!sj$!t-$=Q2if>Q!#@C-<!#@K'!#@C,Q2kO3Q2lQ2mO4S3wO3S3xQ3tf0O4Q!tN%=Q3wQ!t;%yeQ3yQ1o!#Bq+?Q2\O2S3zQ1ef=!#Dx3?!#Cq&fQ1bO3O2S3{!#EJ'S3|g018KS3}O2f;Q1oQ3|Q3}f:Q1b!#K8'!sq$!t-$!vo$if?!uL0=!uT+!uL=~Q3E!#F0&!sx+{!sx&3~Q3G!sD&3}O2O2S40eQ40eg018gQ3~f?Q2`g019oS41!xW%:OS4!sP$3g01;WS44Q1]Q42Q1aQ3EO4Q2`Q43Q!s=,fQ3GO4Q1zQ43!tr%S45O3S46eS47Q46!vt$!#W~%f>O2S48Q1kf>Q1lO2S49O!#YI$!sH'=O2S4:Q1kf=Q1nO2S4;O2S4<!u9$Q1oQ48Q49!#O;-?!#OY$?f;!#O;&!~t'!#?h$!#?X&Q1~!#>PC!#<M9A!#5VBg01<7S4!s-$^S4>!s<$!#8C$!uG$?Q1W!#\6$3!#5{&4@!#=/,4@!#5~B!#5F0gf1Q1kf0Q!#]'&kf1!s2$!#Sb4!~v&if?!vC1O4!vl$<Q3}!s/$:Q4;!vu/>!#S2$>f:!vu~!vuBQ4=Q!vk%!v`&J!v`0A!v`/A!v`[n!v`-n!v`:48!v#/O4!}~/!zx&g01=AS4BQ2if@!~$0>!~0+!~$<4CQ3DO2S4D!tY$Q4DQ!#bM,!#aL&4BQ4CQ3FO2S4E!sO&E!u7'!~A'FeQ4Feg01>EQ4C!}f$1g01?NS4GQ1]O2S4HQ44Q!s4$Q3!t7$!~5%!s=/FQ1n!~5&HO1S4I!~8%JO2S4KeS4LQ4KQ1bQ3}eQ3}eg01?mQ2ifA!up0?!ux+!up;Q4IO2S4MeS4NQ4MQ1bg01A6Q2PfAQ2ifB!sv0@!s~+!sv<1z!uf%B?S4OQ2EO2O1S4PO4S4QeS4RQ4QQ3qQ41!s%$2!v0&SQ4GO2S4TQ4T!s?$SQ4Gp-0f0!sM+p-0f1g01CE!#l,%44Q1[!vN$eQ1:!#7j%H!t~0F!s-&E!t~<f1O2f0O2O1f2O4O2i2?1yi2@1si2A1kn200112?!#eQ$12@12Ai2B1n!s?&1!s?'?12B!#eZ$O2g01DJS4U!tv&2ifC!td0A!vl+!vd@TO1S4VO3S4WeS4XQ4WQ2DQ1|!s@&YQ4VO2S4ZQ1^Q4Yg01EPS4[Q2Pg01FWS4\Q2}Q2!uy$2EQ2bQ1zQ2EO1O3S4]g01GoS4^g01I7S4_Q2TQ45Q4Jg01JCS4`!t},B!u,+!t}-O2Q4PO5S4aO7Q!tt%bdQ4bg01JcS4cp,2fxQ2PQ!tU%4]Q4^!t/%Q4PfE!sy&C!t1+!t%-S4dQ2k!v%%Q2T!#]X%2T!#ml&ZQ2T!#nT$4efDQ2Vg01KnS4fQ3IQ2WO1S4g!|^$2Q2rQ2tO1!s4-s!s7$!s90u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s4'g01M7Q3EQ11!#L9%!sL&3E!sU,30!sc/3!t{032!s403!s4+3H!s=-5!sK06!s407!s408!s409!s40:!s40;!t9,G!s=-=!sK0>!s40?!s40@!s40A!s40B!s40CO1!{g$2O!#Wd3!s$SS4hQ1zg01N?S4iO1Q2sQ3FO1S4j!t?$!#7011Q1LO1!#758N!s=52t!#|SW!s%~!s%$MO1!s$~!s$$S4k!v,6!|k%Q!sB8u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!v2932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!#BB$!s$cS4lQ1zQ4O!#4s%1Q4OQ4O!#A=$m!sA3TQ42!sA%nO9S4oQ3t!#>t&D!#A~$OES4pQ1|!#TK$2S4q!u0$!s9+Q!s[$O4S4r!#X#$4qg01PNS4s!#<m+2F!#<p&!#>#+Q!#=z$4d!#=a'tQ!#UZ&8Q4rO3dQ2Gg01QOS4uQ1Yf0O1Q1Yf1O1!#RL&Yf2O1f1f0!$+>%]g01QmS4v!$$\$Q!s/$!#WH$4!$%Y'^!tE$v!#q'$!s/%0O2!sh&Yf3O1!sA$!#Z7%S4xQ4w!sB&4O1!t$$!sB&g01RWf2!tO%!$%^:C2b!#]s$Ci2D2b!#{`$D!s+$BS4yQ!uR44xpB112C!s+$D!s+$BS4zf0Q1ZQ2UQ1eQ2TO1S4{Q2DQ1]Q2T!#\A&Q4v!sK%!uO$Q1ZQ4{O2O3dO4pB2128S4|f6f5f4f3f2g01S;S4}Q4YQ4V!s+$!#Db,F!#Db/D!s-&C!#Db;S4~f0O3i2E1l!uT$ES50f1Q4[!xv7tO7f0O6ONQ!#z}/1SYS51Q4~g01T^S52Q4oO1S53!xQ%gQ!#w7&Q!#w2$1UbS54g01VjQ45g01X2O2S55Q53!#|Z$bO3S56!#Xi%!#v_$H!y$&57!#OQ,9!tM%Y5S58Q2PfEQ4~Q4oO4Q2OQ!#|W&!#z}'FQ4efEQ2VO5S59!#{<,!#Yp$!u5$Z9S5:!u5&;O2O1g01[;S5<Q4~fEg01\BS5=!sG&>O3!#{'%!#x5$!#x0&!v</Q51Q2ifG!w^0!#FH&D!w^=5?Q!v^0!v,2I!v,'@!v,2Q!v$%FQ5?!v$=GQ2UfF!v$&A!v$45?Q!us%Q5<Q5?fFQ!ua:!u_0!t77HQ2UfG!t7&B!$#O-X!s=&!#_=-!#~?$F!#^X0!#~#'F!#~#+2^Q!#|w'!v-%J!#|n-!#|i+S5C!w],f0!wY0I!wY0G!s-&F!wY>D!wY@K!wY'E!wY9HQ5D!wY=IQ2UfH!vH&F!wY5D!wY/DfH!wY5!uP,J!uP0H!uX+!uP=GQ53f1!uP51_!#71$Q1_fL!uV'H!uV9IQ5G!uV=JQ2UfI!uV&I!s=+1!uV'G!uV/GfI!uV3!z%DLQ2UfK!t/&J!z%1K!z%:J!z%:J!z%?N!z%;K!z%0!wQ%L!wQ0J!s-&I!wQ>LQ53f3!wQ86!wQ'O!wQ'M!wQ9LQ2ifM!tI0K!tQ+!tI=N!x,=MQ2UfL!v|&O!s=+4!x,'N!x,/NfL!x,4!uD57!uD'P!uD'P!uD9MQ2ifN!uD0L!uL+!uD=Q!uD=NQ2UfM!uD&R!s=+5!uD'Q!uD/QfM!uD1!zIDPQ2UfO!t,&S!zI1O!zI:N!zI:N!zI?Rf1O2S5T!zL7U!zL0!wB29!wB$5TO3S5V!w<9PQ2ifQ!w<0O!s-&N!w<>W!w<=QQ2UfP!v5&X!s=+8!w<'W!w</WfP!w<2!th+QQ2ifR!th0P!tp+!th=Y!th=RQ2UfQ!th&Z!s=+9!th'Y!th/YfQ!th/!x|DTQ2UfS!t'&[!x|1S!x|:R!x|:R!x|?V!#4G:\!#4G0!vc$SQ2ifT!vc0!$1}$]fQ!vc>]!vc=UQ2UfT!u^&^!s=+<!#v%+U!t=0S!tE+!t==_!w?/_fT!w?1!tS6VQ2UfU!tS&`!s=+=Q1e!#`t$5a!sE&O4S5bf0i2F1x!v<$F!sw0!sc3!u8%V!u80T!u@+!u8=cQ4g!u8+cfUQ1zQ4iO1O3S5d!u@?WQ2UfV!u@&e!s=+>Q5a!s=&O4!xY%ef0O1Q5bQ4yQ!#K8'XQ5a!#K0&W!#K02X!#K0'5a!#K0/!#3$&!#dk$W!#dk,WO2dO3Q5aO3Q4}Q1[Q5a!z9$!u16YQ2UfX!u1&f!s=+@f0!s<&O!#r;$0S5gf1Q2Xf0O6!sp8XQ2UfW!sp&h!s=+?Q2X!s=&O4g01]ES5i!}<AZQ2UfY!sp&j!}<1Y!}<:X!}<:X!#xn$5k!}?:\!}?;l!}?'f@Q1o!z-1!vF-Q2X!vG+!tM,1_f@Q2ZO2Q1efW!yX%m!sE3\!sE$Q1;fW!#31'S5n!ts01_fB!#<j&[!ty5S5oO2S5pO2S5qf0Q1oQ5mQ5pg01]_S5r!t;+!$&&$2Y!$Yo+2Y!y<%2^eS5sO2S5t!|J,Y!|J0W!s-&V!|J>ug01^=S5vQ4hQ5sO2!|W$!ut%f<Q5sO1!{I$[!v0'2O!#;&&!tG$!vD%!zm&!x>%!s0$^Q1[f0Q1efYO1O!$3}$0!sp,XO!v;&A!w5$f0O6i2G1A!|1$GS5w!v1$nQ5oQ!v+/d!um%xO2S5y!#90&uQ!u4&x!u4+!wc&!$\4'!$9S$5zO2O1S5{f<Q5x!uO+5{O2O6S5|!uN'yQ5{O3S5}!uM+!zP%5zO2S5~O1S60!u[1Q1;fY!x{+!}/&61g01_AS62Q5~Q5kg01`IS63!sp'64g01`jS65!#3@%5z!$6Z$66O!$KF%fYQ1:g01aCS67!sF$;fY!sd$O2g01a`S68!s7+!#Z7'69g01b@S6:!sB&S6;Q1kQ1i!s4&<Q!#|$'68fZ!s<&=!#|#$6=!sv&!st'>g01bgS6?!sP+@Q1k!t|&!#|v$!s4$68f[!sG&AO2Q1hQ6A!$TI%!sq'Bg01cNS6C!sP+DQ6!yf%]Q1;f\!s<$!$7d,S6Eg01d4S6F!sC&S6G!sY,68f]!s<$f]!sX,HQ1;!s=&S6I!sM&^!s6&J!s6$3f_!#3f$6KQ!wE+1=!wE&L!wE+`Q1:Q67!sA$;f`!xP%2Q68!s2+!tE,MQ6:!s=&S6N!w6&!s4%O!w60a!s<&P!w6&P!sq&!so'QQ6?!sK+R!so$=!w1/1=Q68fb!sG&S!w1&S!w12TQ6C!sK+UQ6!$XV';fc!s<$!w+0VQ6F!s>&S6W!sT,68fd!s<$fd!sS,XQ1;!s=&S6Y!sM&e!s6&Z!w#&8!}5-K!}5$6[O2S6\!w7,6[!w7&]!w7+9!w7&6[Q1;f9Q6[!w7'!s2'!tU,^Q6:!s=&S6_!w7&!s4%`!w70:!s<&a!w7&a!sq&!so'bQ6?!sK+c!sI$[!w7/6[Q68f;!sG&d!w7&d!w72eQ6C!sK+fQ6]!w7,<!s<$!w70gQ6F!s>&S6h!sT,68f=!s<$f=!sS,iQ1;!s=&S6j!sM&>!s6&k!s6$\Q6^Q6_Q6bQ6cQ6eQ6fQ6gQ6hQ6iQ!sZ&!sP%3Q!$n~&6l!{c->!wR&mO1S6n!s<'T!{g'>Q1U!wO$!sd,o!wS/pQ6:!sA,q!{e'!s4$r!wT-o!wJ&o!sB$!v\,sQ6?!sf,t!sf$!ta$2S6u!{_'>!sf&h!sf$!wD0vQ6C!sf,wQ6m!u9'U!w>0xQ6F!sN,y!sN,6oQ1!#OK'S6z!s_$!s=%]Q63!$xB+6{Q!v>'!s;%!v?+F!v?$!sP-|!v@/}Q6:!sB-~Q!v60|!v6&|!v6170Q6?!s\,71Q!v+0|!v+&|!v+172Q6C!s\-3!v,-F!v,/74Q6F!sO-5!v--|p,1F!sP,6!sa$]!t:$!v/&S!s\&7!v//S!v/-?!v/'!sP'8!v/-79!v/%!sB':!v/078!v/%78!v/2;!v/%!s\'<!v/0!s\%h!s\$!v/0=!v/%!s\'>!v/-?!v/0?!v/%!sO'@!sO,7!u?$!sP,A!sa$]!t:$]f5Q2Dg01dZS7Bg01e@S7C!{h'O2Q6reS7DO1S7E!t|$x!$;i%!sD$S7Ff=Q!sE%G!uy+!$i=$kf!uw'S7HfE!sL&I!sL,@O2S7JQ1kf@!sO+KfMQ2DQ7BQ!tS%!#6D&`eS7LO1S7M!sf,H!t4%H!sK&S7NfUQ!sL%!#:U+f!#:J$fP!sL+Pf]!t10!#;`&OeO1S7Q!s`,X!s`%!#IF$O2S7Rfe!s`0!#?S$Q6<!s`$S!s`,`!s`%`!sH&S7Tg01eafbf[O!$Ow$^Q1]!s5$3S7UQ65Q7UO1O2S7VeS7WQ7VQ1]!s%E2!$`|$1fGS7X!$`^0|O2S7YQ!$a3&g3S7Z!s1&\!s-%h=!#E4&7[!s\'zO2S7\O3S7]!su'!$aJ'wO2S7^O3S7_O3O3Q3K!sI'P!sI&35O2S7`O3Q3Q!un%a!tq%Q!s/~!s/O!u%'g01h[S7b!s1%iDS7c!vp$=O2S7d!uD'4O2S7eO3!vw1{O2S7f!s:&7\!sC'NQ!v~$Q7[Q!vC%g!#}R$!v'&S7h!t['!s/O!w&,!tK%vO2!s71uO2!s1'!$9=%2!tB-i!sv'i!tKO!s\G!z+'!uk,eO3S7j!s=3!vi&!y|$kO3S7l!u61}O2S7mQ!$h:$!yk/!wc$Q!w^%4kO2!sI$S7n!sE'`!sn033O2S7o!s:1!z@$p!sW'k!tc32~O2S7qO!$&G,!zv+r!u^4e!sn,!up3mO3S7s!u:7n!sR4`O3S7t!s{4!sF+pO3S7u!u>10O2S7vQ!ty/!tw+w!tw'!s/+r!s/4w!xG=!sJ5!sn5!s\5!sJ-1!$l@8!s$s!$Pg'!$m3-!$m?47O2S7xf<!$lc+f<!sG0;O2S7yf6!$m+-f2!sp69O2S7z!sp3!s[-1!tS<8O2S7{!sa04!sG0<O2S7|!sv23!sp6:O2S7}!sp0!$o6/O4!$SlB!$gGV!$iO%JO2S7~Q3W!s7'SO2S80O!$So%81g01imS82!sq881O6O7S83!$n|Z!tp@:!$i9Nc!$V00ZO3S84O!$iG'85!tqD!s=9!up:!t[@84!$j4/O6S86!$jnH80Q3W!$mT$g01jQS87!sw&!we%2RO2O3Q3c!$XZ'O8S88!$sC]!$Y}D!ve09!ve[!uwJ!zJ%!$pM$!ur21D!ur$2=!ur0:!z9}!$xW+RO1O2S8;!zIH8;!zI$?!vT-<!z;~!z;34?!z;2!$r$I!uc%PO2S8=!wJ34?Q80O3Q8;!wB0>!wB~!wB+I!wB%?!wBI?!$ao34O1O3S8@!wU-A!~j~!~j4@!wUX!wJ58@Q7~O3Q8?!wJ0B!$y4w!$}o-BO2S8CQ3]O3S8D!wc-5O2S8E!#7EH!u?%EQ3`O3S8FQ2;Q8C!wY+!u:w!t3%!y^,!#Ls$8G!t~OGQ3dO3S8H!t~$E!t~~]Q!vy%!tnJ!t`&!v`7!#7wA3W!#<A+!$}<$S8I!$}K-!$}QF!s+$;!s+$<!s+$=!s+$>i2H4__x6!s4$Hi2I4__x7!s4$Ii2J4__x8!s4$Ji2K4__x9!s4$Ki2L5__x10!s5$Li2M!s5$!$GX$Mi2N!s5$!#v6$!%EK$!s%D!#T+&6f8O3S8JQ8Jg01k4S8K!#Xo$!#dl%uQ1kf2!#V5&8LQ6]Q!sI'S8M!sl&;!#fu'f>O2f4!#[m+!sk$!%O<%!sk'NQ!s_7?!$~~$!s_/!$ug'!#WC%L!tI-O!sh&<!#lQ'!sh$@!sh9!#WK&6!sh-P!sh&>!sh&5z!sh5!%$D&<!%$D$=O!%$D&=!%%#$<!s}$!sM+>!s<+!s^,9O2f>!sM4!st4!sM-!uN%!#gg+!s+h!%%]BH!s+$I!s+$J!s+$K!s+$L!s+$M!s+$Nf0fOfVf\f]fcfdp+01S!%%s/fNfUf1f5fTf4f[f3fbf2fi!%&$8!|L%7i2O3H36!s3$Oi2P2H0!s2$Pi2Q2H5!s2$Qi2R3H11!s3$Ri2S3H1!sX%Si2T3H2!s@%Ti2U3H27!s3$Ui2V3H3!}T%Vi2W2r!ss%Wi2X2q!s2%Xi2Y3H3!s3%Yi2Z3H3!$'m$Zi2[3H3!~5%[!sk'\3H3!t:%\i2]2r!sR%]i2^2q!s2%^i2_3H3!u:%_i2`3H29!s3$`i2a3H28!s3$a!tr'b3H2!uA%bi2c2r!t?%ci2d2q!s2%di2e3H2!tr%ei2f3H!#3t%fi2g3H!#4/%g!s+$Ti2h3H2!tM%hi2i2r!sE%ii2j2q!s2%ji2k3H1!te%ki2l3H1!te%li2m3H1!v`%m!s+$Si2n3H1!tM%ni2o2r!ux%oi2p2q!s2%pi2q3H1!uy%qi2r3H1!tr%ri2s3H1!tG%s!s+$Ri2t2H!tL%ti2u2r!t}%ui2v2q!s2%vi2w2H!tc%wi2x2H!tb%xi2y2H!vO%y!s+$Qi2z2H!tH%z!s+$9i2{1q!s1${i2|2H!tX%|i2}2H!tW%}i2~2H!u2%~!s+$P!s+$8O3!$$c%\O2S8Qf0O!t:%G!$+L$f:f1g01kQf1Q2a!s%$Gf0O5O2i302HrpB013!#7L$9S8R!#QU$O4i313Hm!ut$!yU&8i324__rc!s:$2!s^$1i334Hinv!s4$3!%[k$n2111000010!$u'$!~+$0!sh$43Hf!tA%4!sSE52HR!sR$5!sRC!s+$:!sL'0!sL-12F000i361e!u-$6i375Hacc!uQ%7i384Hac!uK%8i394Hsok!s4$9i3:3Hfb!s3$:i3;3Hv!s3%;i3<5Hpin!sk%<i3=4Hsc!xv$3=i3>3Hs!sx%>i3?2E!tt$3?f0O1Q65Q2eO1Q2f!%5b$Q2pQ2FQ2qQ3H!%6E'4S8S!$_#&!#;N2!#Za$!#b?+O!#\z&g!#]`%!#az$8!$9}${Q!s/b!t76^!#_x,!#^z'!tB$U!#\a2!s8+!sAG8U!#],J!#\E+!%IOC!#IX93X!#I--!#Cz9!%HQC!%E>E!%CRD!%B7+!tz;hO6!#CNb!y\33i!#?='Q3j!#=~+4!#=~$!%@d/G!#AV%!#>M&3kf4!sF+4!#>F$6!#>m06!sm03l!sF'^!#tg$1iO3!tN+!#>F^f0Q!%@[8!#=W8:!vI$7Q65Q3pO1!%@6/8SO4eQ3rO6Q!%?y3!}D,O3S8VO4S8WeQ8WQ!%?t$3xQ8V!%?32!sM%XeQ8XQ!%;C$!%07$!%/B$!%-;$!%&h$!%&U&!$e52!%&K%FQ!%&K+8YQ4^Q!%%_+8ZdQ8ZQ!%%Z3!sN&!%%Z+!%%>1!%$|%Q!%$w%TO1S8[Q4h!$E^&Q4jQ!$n;,!$n',4nO9S8\Q8!%u-%Q2DQ!$m^3!sF$O4S8]!xc%4qQ!$mY1!to&!$m=-8]!$m=$Q!$iN-Q!$iI'!$hO6!sl'!$hO6Q51Q4~Q52Q8\O1S8^!$hE7Q54Q55Q8^!z^$2bO3S8_Q!$gu3Q!$gp,8\O!$Hj0!$g\7Q5:!tG&`!$I_&4~fEQ5=!s=&aO!$gMH5?Q!u208_Q!$f]?!tm5!$fI7!te,5?fFQ!t]:!$Q};!$f50U!$f5+!$e1:5D!u=5!$dA>!u=5!$d,7!u=-DfH!u=5!tL'GQ8^!$cQ,8_Q!$c7?!tL5!$b{7!tL-GfI!tL3!v[=!$bg/U!$bg+!$ac45LQ8^!$a/,8_Q!$`m<5N!u/6!$_}7!u/-NfL!u/4!t:,!$_c;5Q!t:6!$^s7!t:-QfM!t:1!vA=!$^_/U!$^_+!$]X48_Q!$]D<5W!tu6!$\T7!tu-WfP!tu2!$\T,5Y!sx6!$[d7!sx-YfQ!sx/!um=!$[P/U!$[P+!$ZL95]!t[6!$Y\45_!t[/_fT!t[1!sc/!$X/-4{!$Xd+8bf!#H;$!$X_C5cQ8[!t;%!$Wq7!$W]/4{!$W]78bQ4!$LK&4eQ4{!$No'4{Q!$Uu$U!$Uu3!$Ua0!$Ux&O4Q!$U\:!$UH0U!$UH+!$TALU!$TA+!$Ru/Q!$Ov/|Q!$NX'60Q61Q!$Mw&Q64Q69Q6;Q6>Q6@Q6BQ6DQ6EQ6GQ6HQ!$J&%!$Ix$KQ6MQ6NQ6QQ6RQ6TQ6UQ6VQ6WQ6XQ!$FS%!$FI$!$B8L!sPMlQ6pQ6qQ6sQ6tQ6vQ6wQ6xQ6yQ!$?_2{Q6}Q6~Q70Q71Q72Q73Q74Q75Q!$=$177Q79Q7:Q7;Q7<Q7=Q7>Q7?Q7@Q!$:I0Q7EQ7FQ7GQ7HQ7IQ7KQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ7WQ7V!%a@6!s%=!#LV1!$-?%!$2l'7O2S8cO3S8d!sH'v!s/'s!s/'fQ7\!#Kc'!#Lz$e!#LD&!s/~!s/~!s/~!s/$!#Pf+NQ7_!vT+f!sN'!s/'!$-E4!sJ5!s\k!s/5!tt+!xk,q!s/'m!s/'YQ7]!xk2g!so'!s/O!u'6!s\k!vu~!vuW!$9=48c!$<^'!$9C+k!$6Z>!}U&8O2S8h!s:16!$;t'!$8}'7eQ7u!#V?,!$6F%8i!t`38c!sX,!s/&l!$81G8h!u8+!sj,!$8@'oQ7p!tM6j!v8'!s/+i!s/4j!wC=!sJ4!sn5!s\6!sJ-!$7m~!$7m,!s$~!s$$!$8uC7zf>!$6L,>!$6m/=O2!$8h?7y!sc27x!$8Y;7}!sR0!$8O0>O2!sD/!$8L37|!sc05Q7{!$8=H!$6mD!$5DD!$3:D!$2ID!$12D!$/_D!$,ZD!$'tD!$%zD!$+#V!$#`%@O2S8k!$+2;1!t#\6O2S8lQ3WQ8k!t#&!s}D!$0][8l!t1+!&+\8@!&+\/!$#86!#bn^!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$Ni3@5__x13pB013@i3A!s5$!t-$3A!sJ$6!#CwP!$#0'8f:O3S8mQ8mQ!$#',8L!#~++=!#~++@!#~e1!#~S-!sM-A!#~S4!$X;'!#~S$!#~G6AO2fB!s\9!#~G%!#~;6!s\4!sG$@!#e60!s<'fA!$zU%hQ1i!sa$I!#f1-?!#f1$@!#fX'@!#fx$?!#fX0A!s<+!s^,9O2fA!sM4!st4!sM-!t`$?f@!#~no!s+5!$#$gpB113@!s+$A!s8$!&&='!$#4$+01RO2S8n!s5$O2!$#V-!sK&R!sA&Q!sK&!$#hF+01Hp+01Lp+01M!#iF8N!#iF$!s+$Op!#xc+Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sJ-\!s+$]!s+$^!s+$_!s+$`!s+$a!sz-b!s+$c!s+$d!s+$e!s+$!&O`$!#~$%!s+$!&N?$i!s+$j!s+$k!s+$l!s+$!#}X%!s+$n!s+$o!s+$!&P>$!#{i$r!s+$!#}0%!s+$!&PM$u!s+$v!s+$w!s+$x!s+$!#|d%!s+$!#|^%!s+${!s+$|!s+$}!s+$!#|G2!#|=/!#{c+p!#{\,p!#{T,p!#{LGp!#{EGp!#{?g!tl$!u7$3!y<$3!t~%!uv$3:!s+$;!s+$<!s+$=!s+$>p!#zM'n1021201290102111361112B!ur$!$%-$9i3B2E!#{5$Bi3C2L!v8$3Ci3D2Hh!sr$Di3E2Hc!s2$Ei3F3H!#8n$3Fi3G3H!$84$3Gi3H1!sW%Hi3I1!sV%Ii3J1m!s1$Ji3K4regs!s4$Ki3L4FpI!#|s$Li3M3FpI!s3$Mi3N4Fps!tX%Ni3O4FpF!sO%Oi3P3FpF!s3$Pi3Q4FpS!sA%Qi3R3Fp!z<$3Ro").
Qed.

(** the backward increment: from incr = c, the model's loop *)
Lemma ib_loop : forall k regs m c h n,
  0 <= c < 2 ^ Z.of_nat k -> Z.of_nat k < n -> c < 2 ^ 15 ->
  getr regs 10 = zw c -> getr regs 24 = zw h -> 0 <= h < 2 ^ 16 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x7bc)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m s6a_rom)
   /\ getr R 11 = zw (loopZ n (S_It0.incr_body h) c)
   /\ (forall r, reg_in r [10; 11; 16]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros regs m c h n Hc Hn Hc15 H10 H24 Hh.
  - change (2 ^ Z.of_nat 0) with 1 in Hc. assert (c = 0) by lia. subst c.
    destruct (blk_IBT regs m 0 h H10 H24 ltac:(lia) Hh) as (R & Hms & A11 & _ & Hfr).
    rewrite Z.land_0_r in Hms. cbn [Z.eqb] in Hms.
    exists R. split; [exact Hms|]. split; [|exact Hfr].
    rewrite S_It0.incr_last by (rewrite ?Z.land_0_r; lia). exact A11.
  - destruct (blk_IBT regs m c h H10 H24 ltac:(lia) Hh) as (R1 & Hms1 & A11 & A10 & Hfr1).
    destruct (Z.eqb_spec (Z.land h c) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [|exact Hfr1]. rewrite S_It0.incr_last by lia. exact A11.
    + assert (Hk : 0 <= c / 2 < 2 ^ Z.of_nat k).
      { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      destruct (IH R1 m (c / 2) h (n - 1) Hk ltac:(lia) ltac:(apply Z.div_lt_upper_bound; lia) A10
                  ltac:(rewrite (Hfr1 24%bv) by reflexivity; exact H24) Hh)
        as (R2 & Hms2 & B11 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [|intros r Hr; rewrite (Hfr2 r Hr); exact (Hfr1 r Hr)].
      rewrite S_It0.incr_more by lia. rewrite Z.shiftr_div_pow2 by lia. exact B11.
Qed.
End Walk.
End FXG.

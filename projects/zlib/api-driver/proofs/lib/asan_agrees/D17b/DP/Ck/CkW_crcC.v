(* mmap-port CkW_crcC (CK_P): checksum_fuzzer's S0Fuzz_crcC moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Ck Require Import CkWBase CkWCode CkW_crcA CkW_crcB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_CkW_crcC () := KReplay.lz_vm "#$foC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tjD!v#>1Z!ux/!tj-4True01C!t'@4BvWf!sIA7Z_to_bvC;!u]T4D17b2DP2Ck7CkWBase4CTABC56Stdlib6ZArith6BinInt1Z2le!sB<3addC=!tR_8CkW_crcC3FXG4CRCC3rd4I!v[=0!vw29Datatypes4list01I4!t{&9micromega:ZM!s1';!u8%!tv$!yW4!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op203K!uOA1!sF<6option02!vX<8B!t~&C!z,@CZ!sT$Checker_soundK!#4d:1!wO=bool!{a?!sF$1!tZA=!tZ0C!z?<4fi!ts/!#535!wiF3!sIE1!#7e9x!#8#93and!}i>!wz'!#8J_3rdnC:!sfT5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!x<<3nat!#973!sE2!zzE1!#>V:?!s<26BvBase=bytes_le_to_Z!#9v@;bv_unsigned!w5V:FuzzCrcLib2W!sgW7FuzzMem7byte_atI!siU6CatSim6msteps!#>pamkst!u~a3mw4!shd3!#=?;4lxor!t-V5FuzzZ4sx32!wm[Lib6lkeepsC<!#>hlKBC!#BA82ex01!x;_6regupd!vi>an!sD=3mul!sC=powC9!tiT3cks8CkTables4ctab!t0<6shiftr!sF=modulo!z$d1K!#7H;1K!}Cd2!#LAH6bv_eqb!}p`v_lw!yD`v_addi!si_7step_lw!#ICdCode7W_1dc54!stjF!st%!#?`A2!t<jD!u2&!ys78eq_ind_r!#D'H1!sk86!sk%!#5`[7z!x^%!#QN=N00!#<'@5!zu$!x\p8!x\p8!x<p8!v+A9bv_!#?/[7WalkTacAgetr_!#7_$s_miss!#P4A2!#H9<prod!#H9>!sF$1!x,pc!x,pc!x,pc!u`o60!u`o!stlD!st&!#7k]5v_!#B@X!sh+8step!sk$!w7o!#8Vo64!#JrJ>Riscv!sE+8is_ecall!wwp4!#=Obn!#=O`9!wx$!sl$!wyo!#7so6!#7so68!w9bsll!w9f!sl$!w9o!#7#o6!#7#o6c!#4Eaadd!#4Edadd!w7o7!#8Vo7!#8Vo!stl!u`%!#7#eBase7ctab_bs!vVp4!vVp4!#a%D5!sIE7!vNjrd_ctab!#I`[>land_255_range!#Es]@!#Es/hit!uXi9!y$&_v!#Q3_v_srli!#Rb_:!#7;$!sm$!|Io!#;Oo7!#;Oo!stl!u`%!#9vo7!#9vo7!#Iwo8!#8Go8!#8Go8!#8Go8!#HHo8!#7Qo!stl!u`%!}^p8!}^p8!}^p8!}^p8!}^p8!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^p9!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pa!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pb!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pc!}^pcc!$7~d1!#fL[6z!#}6Z!sf%8z!#dV%!$3CH5!$X\=t!tS\5z!$9dY!$<j,<ctab!#iI$!$BqW!vm,!#s^X!$5]+!#xYY!$6F,ndi!$\'r6WD_rng!#l\V!$F&%:!$F&$_upd!sl^;!sl&refl!smV<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

Definition KBC : list reg := [1; 2; 3; 4; 25; 26; 27; 10; 13]%bv.
Definition KBC2 : list reg := [1; 2; 3; 4; 25; 26; 27; 10; 13; 12]%bv.

Lemma KBC2_KBC : forall regs r, lkeeps KBC2 regs r -> lkeeps KBC regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.
Lemma KBC_KB : forall regs r, lkeeps KBC regs r -> lkeeps KB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCC.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FuzzMem.byte_at RSEGS m).
  #[local] Abbreviation WD := (Wd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FuzzMem.byte_at RSEGS m)).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. intros; apply byte_at_range. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn RSEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof.
    intros a Ha Ha4. apply (rd4_bytes_at_v RSEGS m a (WD a)); [lia | lia | | reflexivity].
    intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
    replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres; rewrite zv_lw by apply ctab_range32 ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  Ltac mw1_step y F1 D1 F2 D2 F3 D3 F4 D4 F5 D5 F6 D6 :=
    stepz F1 D1; stepz F2 D2; stepz F3 D3;
    lw_ctab F4 D4 (Z.land y 255);
    stepz F5 D5; stepz F6 D6;
    change (Z.lxor (Z.shiftr (y mod two32) 8) (sx32 (ctab (Z.land y 255)))) with (mw1 y).

  Lemma lc1 : forall regs (x0 x1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 5 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x2c0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x33c)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 (Z.lxor (sx32 (WD a)) x0)) (Z.lxor x1 (sx32 (WD (a + 4)))))
      /\ getr r 17 = Z_to_bv 64 x2 /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 28 = Z_to_bv 64 (sx32 (WD (a + 8))) /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps KBC2 regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_CkW_crcC ()) [] "#1m%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%1g003jS1?Q1<g004DS1@f6g005ES1AQ!tL$5hS1B!t:$1!s%$!t@&CO1S1DO1S1Eg006FS1Fg006bS1GQ15Q1EO2dO3S1HO2g007ES1IQ1;f5O2S1JO3Q!tB$Q1@f7Q!t8$Q1BQ!ui%KQ1FQ!sl&K!sl&LO2Q!s]18!s]-1Q!ur%MO1S1N!se-N!se$!sb49!sb-9O1S1O!sZ-O!sZ9:!t>1!uu$PO1S1Q!sb-Q!sb9;!sb14!v`%R!s_-R!u^&S!sb4<!sb-2!v@&TO1S1U!se-U!se&VO2Q!w-$g007kS1WO2S1XO3g0096S1Yp,4adr0f7O2Q1Yg009RS1Zf8!t+'T!th%[O2Q1Z!sS&p,4len0O2!x7$9oS1\f9Q!x\$;CS1]!y_+;_S1^g00<?S1_O1g00<kS1`Q!s3&=KS1a!sP%=iS1bQ1>f2O2S1cf1g00>GS1dQ1>O1O4S1eg00>eS1f!s8$g00?CS1gg00?gS1h!s;'@RS1ig00A1S1jQ1jg00AQS1kg00B1S1lQ!sQ&Q1iQ!sG$Q!sB%US1m!tX%C@S1n!u8$3O2S1og00CcS1pQ!s<&!|p&2S1qO4g00DJS1rO7S1sg00DjS1tQ1jO1Q1sO8g00EL!tA,kO2S1ug00Enf0f2g00F`S1vg00G:S1wg00GZS1xO2S1y!x]$wg00H:f0f2O2Q1xO3dg00Hf!tw%IES1zf1O3O4S1{i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!~i'Yf0f!u_$|Q1Yf1f2O2pB1000pB1123!s+$4f0f;!yZ'3O3i257__arith!t7$5i26;liafast_de!t[%6!zf$]!#3|,^!y%$Q!y1&Q!y+$Q1cf1Q!y+%3O2O4S1}Q!xm&Q1g!x87Q!xO9Q!xJ'IcS1~!t%$og00JFS20!s4$[O2O3Q1pQ!sD&q!x['!#53%2O3S21O4Q!xX$22Q!xS+!t>>!ss'oQ!t4&BQ17O1S23O2S24O3S25Q1pQ!t#+O8Q1uQ1{!x1%!w}%!wt%!wl%!wd%i274__x!s4%7!vb-YQ1Zf0Q!}a&!wv%O2S26!sA&1Q!tH%7Q1Zf2f!s2$8!xA7!s+$7f!~E'!xL';f2O4!xC%!x4%O3g00JiS29!x#$!#:-$8O1O1O1S2:Q2:g00KCS2;Q1?g00K^S2<Q2:O1S2=g00L@S2>g00M@S2?p,1m!#4W$f:O2S2@g00NhS2AQ!s%'g00OG!t+%O1S2B!}4$OfS2CQ2:f0O2S2D!#5}%>g00PHS2Ef0!~t$QES2FQ1;!#5`'QoS2Gg00S0Q!tI%O2S2Hf:O!vR$O3O2i282bs!w'$8O2Q29Q!uH$Q!uC$Q2=Q2>Q!u+0;O2S2IQ2BO4Q!tW,Q!tR%Q!tM-Q2GQ2Hf;!t:,!t4%Q29Q1=Q1=Q2;g00T3S2JQ2?g00U6S2Kp,2fxfBQ1A!sp$B!#>,&1!s%-2!s/7DO1S2L!vS%M!v\'N!vg'!s$'Q1FO3S2Op,1mp,3romO5Q!tD'0!tD42!tD1!s8'!t/'O1S2PO1S2QO1S2R!t5,S2S!t8&T!t8/S2UO3!vz&!#;'$0!#;'&E!sV&VO2S2W!x0+V7S2Xg00W9S2Yg00X;S2Zg00XYS2[!w%&<O2O1fAO2O1Q2Zf@Q!s@'Q1Zf<!{u$O2!~=$!wO$!tN9N!tN&\O2S2]!x[&?O2S2^!sY;O!sY&_O2S2`!sY&>O2S2a!sY;Q!sY&bO2S2c!sY&=O2S2d!sY;R!sY&eO2S2f!sY&<O2S2g!sY;U!sY&hO2Q1XO3S2i!sO9BQ2LO1S2j!sW&kO2S2l!z~'!vd01B!#BI$2m!vl+!tL:!#@y$D!xu%n!t$&oO2S2p!t$<!z%+!#E:$2qO1S2rO1S2s!t=,g00YWS2tg00ZYS2ufBf0O!xK%!s$0i291r!|{$9O2f0!~,:2d!}{M=!}{,!sq8a!sq&CQ2:f1O2S2v!s{/1!s{8>!zO,!~p,Q!~k$!}H+FQ!}a3!|O0!|7'Q2XQ2YQ2Z!vy+f@!{{$E!{{'D!w;0@!{{>!{c+CO2S2w!sA0!{K'BO2S2x!sA0!{3'AO2S2y!sA0!zs'@O2S2z!sA%!zP/!z08@Q!z$9!y[8@Q!y>/Q2tQ2ufF!y49!y/-!x64z!x6/3O2S2{!x6/4!x68A!vb+1\Q1ZfB!v{$!#A20!#A/2e!#@pCs!#?cIo!#@^/24O3!#?MO!to'!#D&$Q1Zf2!y2&!#D27D!#>d&<O3!#>b-!#CpC!#CYC!#BLP25!ua$!#B6U!#B-2!#An&Q27!w~%!#AcODf;!#Ac2!#?&DQ1ZfC!#C+%|O2!#45KQ2|!z%'!#?3&!#@AFQ1!~]$!t=$}!t=P}!t=3!#4X=K!#4X[EO2O1fJ!#4X&I!~80E!#4XFHO2S2~!#4X7GO2S30!#4X7FO2S31!#4X7EO2S32!#4XIE!#4XNE!#4X6K!#4XC!xMBF!xM%33!xMO33!xM,!t+@G!t+&4!t++!#:|DQ34!ww,!yK<O!yK\I!yK$N!yK'M!w'0I!u#&5!yNBLO2S36!yN8KO2S37!yN8JO2S38!yN8IO2S39!yNJI!yNOI!yN7O!#;$S!t#%35!x8+!#:~DQ1ZfJ!}<'2!#;-,K!u6$!#;-~!#;-=0!u%$mO2S3:!#;9f!wP$!#;97M!#8:&E!#;9~!#;9D!#Ve'3:O3S3;!#;Gs!#V:$mO2!#;NUMfD!#;NXL!x3&<!#4hO<!zI'!#;NRM!t=&=!t=P=!t=3!#5%=T!#5%[NO2O1fS!#5%&R!~^0N!#;NFQ!s>2!#4{&PO2S3>!#4{7OO2S3?!#4{7NO2S3@!#4{IN!#4{NN!#4{6T!#;KbO!xJ&A!xJP!#I4'!#;KAP!t+&B!#;KOB!wt,!yH<X!yH\R!yH$W!yH'V!w'0R!yHGU!yH:T!s>2!yE'S!s>2!yB'R!s>'!y?DR!vf&C!yBJR!yB7X!#;?ZC!#;?QS!{='2!#;?,T!ta$!#;?~!#;?CsO2S3D!#;?f!v{$!#;?7V!#8'&N!#;?~!#;?NDO3S3E!#;?ys!#;?WVfM!#;?XU!x3&F!#4\OF!zI'!#;?RV!t=&G!t=PG!t=3!#4u=]!#4u[WO2O1f\!#4u&[!~^0W!#4uFZ!#4u9Y!#4u9X!#4u9W!#4uKW!#;6NW!#4r6]!#;6bX!xA&H!xAPH!xA,!t+@Y!t+&I!#;6OI!wk,!y?<a!y?\[!y?$`!y?'_!w'0[!y?G^O2S3J!yB8]!yB:\!yB:[!yBL[!yBO[!w>&K!yE2a!#;9ZK!#;9Q\!zk'!vb&!wF-]!wF$bO2!#vy$[i!xQ;e!xQO!yb%Zfc!u~0_!#Tr%LO2S3MO1S3NO2S3OO2O2S3P!xL8bO2S3Q!xL8aO2S3R!xO8`O2S3S!xR8_O2S3T!xUJ_!xU-S3U!xXD_!~t-S3V!xX+e!xX?g00\CS3WQ!s%|fd!#r|,qO1S3X!#qz$3Y!u;2!|\%Z!u6%[O3S3\!#rb,CO1S3]!sa&^!uv6^!}g+S3!w/$`O3S3aQ2k!sS9!v{-bO3S3cQ2o!sP9!vu-dO3S3eQ2V!x@&0O2S3fO3S3gQ!uG'g00]FS3hf0!#tk&!s%+P!#zq,3iO2S3jO2S3kO3S3l!sg0dS3mQ3jg00^A!#u%&!#t{$3nQ3nO2S3oO2S3pO2S3qO3S3r!sf+Q1ZQ1WQ3p!{C%sO3S3t!sD,2[g00^^S3uQ3j!t[$2S3vO3S3w!uO+g00_cS3xg00`CS3y!uB&2!s%p:O1!s$WS3zO!#YY&S3{O3S3|!u//`cS3}f0!uN%~O3S40!us,3hQ!sC%Q!wF$41O2S42O3S43!sK-mQ41Q!w#$44O2S45O3S46!w#344!tQ$47O3S48!w#/Q3uQ4!t}%2S49O3S4:!tq+Q3xQ3y!tU+!uC-4;O3S4<!sP-}!sM&O1S4=O2S4>O3S4?!uF04=!uB&@O2S4AO3S4B!uB1@!uB&CO2S4DO3S4E!uB4C!tP%FO3S4G!uB4@!uB'HO3S4I!uB34=!u>1JO3S4K!sL,2Y!wV&4LO3S4M!u60!sC%!u:&NO2S4OO3S4P!u:1N!u:&QO2S4RO3S4S!u:4Q!tL%TO3S4U!u:4N!u:'VO3S4W!#3b&K!#3Z$4X!sT'ZfbQ3_O2S4YO2S4ZO3S4[!uh3!u''!ul'S4\O2S4]O3S4^!uo-ZQ4YQ4\!tg%_O3S4`!sD-X!sn'4Y!sH%aO3S4bg00aeS4c!#;M1d!#;M1S4d!sB'Q4bQ!$/B14e!#9%-1@!sI$VO2S4fQ!t6%g!sE4!u:$hQ3!v~$i!sE4!v3$jQ3SO3S4k!sE4bO2S4lQ3!wF$m!sE4eO2S4nQ3!y3$o!sE4hO2S4p!$,7$4q!sE4kO2S4rQ3bO3S4s!sE4!y2$tQ3dO3S4u!#;A%dQ4!sU$vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2g00b@S4~Q2?Q!vx-1wQ1=g00cCS50!yH$!yN$3X!$Fu+3X!$Fu$51!yk'z!yk%52O3S53fd!#;O$51g00d0S54!yb'ZO2S55O1O3n010!s#$2!$NW%e1S56Q2O!#@G$57!#A7/4eQ1vQ2<Q1<O1S58Q1t!s1$O2S59g00f4S5:!u6%2?!yO2g00g8Q51Q1S!t}$0Q2rO1S5;!u,%Q1GQ!s2$!uJ&<fQQ55g00hFQ1v!$DL$iTO2S5=g00j4g00kBS5>Q1<Q3J!wY$!#Dh156f0!sv$!$%E-RO2S5?O3i2:1bpB012:Q!sk%!~1'f^!s[$S5@O2!s}6f0!su$S5AQ5?O!#TC$:!#VK,!#VE2bQ1>f!v?$B!#VO+!#Xy@g00k`S5C!$B23!te$!#X~+!#V,@!sX$?Q1>f0Q!$Ab$zO2O!#U^$3f0f`O1!#X^0!sR$^Q5@O3g00lGS5EQ1>f_!so&!vz03f!u|&F!vv&SO2O3i2;1z!tL$;fN!#DK$1zO2f0O6i2<1H!t8$<Q56!wx$z!{b$lcS5G!w:&O6Q1@fd!}j%5HfXO6fLOAg00mdS5IQ16f0O1Q16!#H;$!}B%6f2O1f1f0!#J6+Ff3f2O2!s/%1O!{t$J!#X[$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$3!sV%S5KQ5J!sB&4O1!t$$!sB&g00nBf2!tJ%f0n20!|['1!|\$000i2=2b!wW%=i2>2b!$KJ$>i2?1n!s1$?S5LQ!uR45K!wn$=!s+$>!s+$?S5Mf0!zb$!$@,4!s%+1Q2NO1S5!s'$OO1S5PO1S5Q!#@T'5!$<8%5SQ57!|h$>Q5RO2!v7+Q1;Q5S!v9$!s1$7O2O3d!#[e%<!#5U&!tQ$5!$Tq';!sj$dO3Q57O3Q5EQ1<Q5SQ1<!#9C0Q3WffQ3YQ!#4:'!#HR$`O2S5TO2O1O3f0p!$Bu5!#IzU!s%M!tb%!#=M'5T!#5%$UO3Q!#Ik7`!#5t%VO2S5WO1S5XO2S5YO3S5Z!#Iq8`!#=F$5[O2S5\!#Rs&o!sP9!#Y^/!#Ik&!#R$$!#@Q,f2!#@L$5]!s@2mQ5]!#@F$5^!sA1!#@@$!s<$!s>0!#@:$5]!#@:$!tD-!#?^$f2!#BG-!sE0}f!tw'!#B;-!s=%!tm&_!tm5_!tm&`!tm8`!tm:_!tm:!t=+!tr;!tu'1S5a!tz45a!tv&b!tv5b!tv&c!tv8c!tv:b!tv;5a!tr;2Y!vf8!s=%!tn&d!tn5d!tn&e!tn8e!tn:d!tn+!#EU-dQ!{+%f!u07!tW'!#EO'5g!u72ZQ5fQ!s<$!s>1X!sb'!t#$!sB$!#D`05h!#<5'!#<x-!#TN'_O2S5i!}H%j!#3X;f0O3Q5S!#3A/!t$-!#B>$!sZ-eQ3YQ5jO3S5k!s^3!#Bb/Q!#B]/]!#B],]!#@9%lQ52O3Q5kQ3WQ5kQ5l!#55+3MO2S5m!#BI31Q56Q5S!#3N%n!#5H~!#5H55k!#5-+3N!w[%kQ!#[4$oQ!#Zd$!#3}&!zS4f!zN'o!zN5o!zN&p!zN8p!zN:o!#3}:!~1>f1!#3}81!|=+q!tm5q!tm&r!tm8r!tm:q!#3}=1!#3}B!#<d%s!tz45s!tv&t!tv5t!tv&u!tv8u!tv:t!#3};s!#3}=1!#3}8!vf,v!tn5v!tn&w!tn8w!tn:v!#3}43O!t~7!tM'!#3s+x!u,2ZQ3OQ!s<$!s>&!#dz$!#3_/Q59Q!#KT+Q!~E2g00nfQ5l!#KU%5;Q23!#KM+23!~:$fIQ5mg0104Q5=g011B!#4Q&@fe!#E}%y!#KB:g012PS5zQ5;!t0/!#dD$!#KZ-JO2S5{!#5[13T!#LB;2!$@o'!s\4!vd&L!#L%-5A!sN/!#Kp;!#KfJ25Q5CQ25!#KKP!#KI$!#5D$|Q5|!#KO,a!#KO6Q3LQ3LO3fF!#JS,T!uq%5G!#jv%O6Q5yfYO6Q1@Q5k!wW$g0138S5}feg014ES5~g014eQ16Q15O1S60Q1<O2S61g015ES62Q!s9$Q!#8]$4Q1^Q61O1S63O3Q2eQ59O4O6fDOAQ5LQ!#HR:1Q!#H2,64!#H2$65Q5n!#H2%64!#H2165!#H2+nO!#H2;!sr$!#H2%64!#H2%n!#H2'65!#;X6Q3Wfg!}60!#<9$a!#gw%66O3S67Q3^!#HW1Q1Zfa!#iH%S68!#H_~!#H_=!th%!u2+68O1S69O2S6:!#:H$!uM1!u'&mO2S6;O2S6!#W8$6=O3S6>!#H38a!#tO$6?O2S6@!#H923!#5h2f3!#5c$6A!#5c36A!#5c$6B!#5c6!s<$!#5c56A!#;::3!#;:=3!#;:83!#7R&6C!tm5C!tm&D!tm8D!tm:C!#;:=3!#;:B!#mH$6E!tz46E!tv&F!tv5F!tv&G!tv8G!tv:F!tv;6E!#;:=3!#;:8!vf,H!tn5H!tn&I!tn8I!tn:H!#H97eQ!{5%J!u07!tW'!#;D'6K!u72ZQ6JQ!s<$!s>1X!sb'!t#$2!#;X3S6L!#8~15Y!#3E7!}7$f0O3Q65!~Z0!sg-!#Gx05Z!sQ3!#Gk<2j!#Gk+2j!#Gk$6M!#Gk%ZQ3W!st$M!#4I+5\O2S6N!#Gk11!#Gk$65!#9M$6!#}B05h!#>>2!tp1g015eQ6M!#>>,m!#>>,m!#>>$AQ6Ng0173!#>>$8A!#>>+f!#>>$6P!#=>;!#>9/m!#>97BO2S6Q!#>92S!#>9<m!sf'!s\4!vI&[!#>91!sN-!#>9c3;Q5CQ3;!#>9W!{0$RQ6R!#>9,b!#>975[Q5[O3f>!#>9,!$?i$Q5G!#Y?%O6Q6PfZ!#>9%Z!wR$Q5}ffQ5~Q61Q!#=m+^Q5YO4!s=4YQ5UO4Q63O!#=~0<!#=~@!#>%$PO1S6S!#>-+T!#>-%UQ6O!#>-&T!#>-2U!#>-'6OO!#>-<T!#>-,T!#>-$6O!#>-+U!#>-9Q3Wfh!#4,/!#>1$b!#\7'!#]`7b!$$M+6VO2O3S6WQ2k!#>U5b!#6I%S6X!#>U~!#>U:!te%!u7+6X!#8E&o!uL9sO2S6YO2S6!$'a$6[O3S6\!#=z+4!#8P2f4!#8K%!#_546!#_5%6!#_576!#_596!#_5;4!#=z=4!#=z84!#::'!#_546!#_5%6!#_576!#_596!#_5>4!#=zB!%<s$6!#_546!#_5%6!#_546!#_5%6!#_576!#_596!#_5;6!#_5>4!#=z8!vf,!#_546!#_5%6!#_576!#_596!#_58fQ6VO2S6!#_5:!w$0S6!#_546fQ6!#_594O1Q6!#_596!#_526=!#=z8WQ2k!#=z$U!#=z0!#^t:6>!sQ3!#=z=n!#=z,n!#=z%i!#=z$6>!tN$>Q6i!#3n+6@O2S6j!#=z9U!#=z%k!#?t1!#=z1!tp2g019OQ6i!#=z,s!#=z,s!#=z$9Q6jg01:]!#=z$;k!#=z+g!#=z%l!#=zHs!#=z7:O2S6m!#=z2R!#=z<s!#=z'm!#=z76?!#=z2m!#=zmEQ5CQ3E!#=zWsO2S6nQ6n!#=z,c!#=z76?Q6?O3f6!#=z,!$X3$Q5G!#N\%O6Q6lf[!#=z$6>!#=z'g!#=c22kQ6=!#=z5^Q6:!#>9766!#>9'!#>;/4!#U;B!#>3-o!#>3%pQ6k!#>3&o!#>32p!#>3+kO!#>3<o!#>3,o!|<&qQ6k!#>6+p!#>6<Q3Wfi!#4D/!#>9$c!#=m$rO2S6sO!#>?9c!#>?,tO2S6uO!#Si9c!#6f&1O2S6vO3S6wQ2o!#>i5c!#tp%S6x!#>i~!#>i7!tb%!u4+6x!t}%yO3S6zQ2VQ1JO3S6{!#8f-f5!#8a%|!#8a4|!#8a%}!#8a7}!#8a9|!#>8:5!#>8=5!#>885!#:P'~!tm5~!tm%70!tm7!s<$!tm7~!#>8=5!#>8B5!{e$7!tz57!tv&72!tv472!tv&3!tv83!tv972!tv;71!#>8=5!#>88!vf+74!tn54!tn&5!tn85!tn:4!#>87gQ!|X$76!u07!tW'!#>8'77!u72ZQ76Q!s<$2!#>845O1Q!t#$2!#>8478!#>82[!#>88wQ2o!#>8$p!}N0!sg-!#>81\!sQ3!#>87HQ!$9>,!%YR&!$77%79O3S7:Q6\!tQ$\Q1Hg01=9S7;Q1@Q6\Q51O2!s1&1!$Z>$!#>H6q!#>H$7<!#@B1Q59g01>;S7=!#>M+\Q6q!#>M/?@S7>Q1HQ51!tO%@N!$8l&1A\S7?Q7>O1O2g01B\O=!#OpA!#Os$OO1S7@O1S7A!#8k'7B!#8k$7C!u'$p!u'&D!#8v%7B!#8v17C!#8v'7DO!#8v;!s}$!#8v%7B!vw&EQ7<!#8v'7C!#8v?Q3Wfj!{,0!#8y$d!#7}%7F!#8v:d!#8v+7GO2S7H!#8v:d!#8v-7IO!#Nb9d!$QX-7JO3S7KQ2VQ!x~%7KQ3Y!x~%!s=$O2S7LO2!#9A~!#9A07!$I~+f6O2S7MO3S7N!#3[-f6!#3V%OO2S7PO3S7Q!#3\0O!#3\%R!#3\7R!#3\9O!#93:6!#93=6!#9386!#5K'S!#5K4S!tm&T!tm8T!tm:S!#93=6!#93B6!|,%U!tz47U!tv&V!tv5V!tv&W!tv8W!tv:V!#93;U!#93=6!#938!vf,X!tn5X!tn&Y!tn8Y!tn:X!#937hQ!|m%Z!u07!tW'!#93+[!u72ZQ7ZQ!s<$2!#9346O1Q!t#$2!#935\!#932s!#3P7!}['f0Q!}G%Q7C!#9;0!so31@fi!}x&]!sy@Q7F!$B%%!sy<S7^!#Ly-fhO2S7_Q!s<1Q2ZQ6rfhO2O2S7`!tB=f0!u5@!#;J1{!sQ3!#;J651Q!#;0$aQ6{Q3WQ6{Q51g01CjS7bQ1@Q6{Q1HO2!#PH/3i!#QM+3i!#7~%cO2S7dO!#;M77!%CX$S7e!#=W1!#;M$DmS7f!#;M+{Q7E!#;M/F3S7g!#;J$Q7cg01GA!#;M$Q7?Q7g!#;H%HO!#;H@1Q!#;8-h!#;8%i!tn$!%Hh%7j!#;8&h!#;82i!#;8+jO!#;8<h!#;8,h!v8&kQ7e!#;8+i!#;8BQ3Wfk!}50!#;;$e!#9s&l!#;;:e!#;;,!|}$n!#;;:e!#;;/o!#;;:e!#;;/p!}Y-f7O2S7qO3S7rQ3YQ!yC%7r!|H$!yC5O!v|$sO!#;X~!#;X-7!$e~,3hf7!#5c%tO2S7uO3S7v!#5i0!$40%7wO2S7xO3S7y!#5o3!$2F97!$46:f7!#;F=7!#;F87!#7^'zO!#7^3z!ts&{O!#7^6{!tm:z!#;F=7!#;FB7!|;%!#Pw2hQ7|!tv&}!tv5}!tv&~!tv8~!tv:}!#;F;|!#;F=7!#;F8!vf+80!tn480!tn%81!tn7!s<$!tn680!#;F7iQ!|x$82!u07!tW'!#;F'83!u72ZQ82Q83!#;F87O1Q!t#$2!#;F484!#:U17M!#9/8!}T&f0Q7sO2S85O3Q7i!}90!sr5P!sr=!#9{$!sg<!#9{07Q!sQ3!#9{07aQ7Q!t%$Q!#9m$I]S86Q1@!s7%!#6q%0!$u%$87Q1AQ87Q3!#f'&!s2$!#6c$88O2S89O!#9u8k!#8,$8:!#<&1!#9u$J`S8;!#9u'7QQ7k!#9u/KfS8<Q51Q51Q88g01M4!#9u+8<!#9u%NB!#N?C1Q7@O1S8=!#9}'8>!#9}$8?!tv$i!tv&@!#9}%8>!#9}18?!#9}'8@O!#9};!s}$!#9}%8>!v@&AQ8:!#9}'8?!#9}EQ3Wfl!{o0!#:$$f!#8`%8B!#:$:f!#:$+8CO2S8D!#:$:f!#:$-8E!#:$:f!#:$-8F!#:$-!xh$G!~b1f8!~]&HO2S8IO3S8JQ3YQ!ys%!s2$!vg%!yk1O!wD$KO!#:E~!#:E'!t`%!#4E+!$1$%8LO2S8MO3S8N!#4K3!sB$OO2S8PO3S8Q!#4T3HO1S8R!#:-88!#:-=8!#:-88!#6F'!#NN48!#NN%8!#NN78!#NN98!#NN>8!#:-B8!|D%!#NN48!#NN%8!#NN48!#NN%8!#NN78!#NN98!#NN;8!#NN>8!#:-8!vf,!#NN48!#NN%8!#NN78!#NN98!#NN8jQ!|~%!#NN:!w$0S8!#NN48ZQ8!#NN98O1Q8!#NN98!#M]27u!#3g7!}='f0Q8KO2S8]O3Q8?!#9E0!sr4x!sr=f0!sg@!#:-1y!sQ3!#:-4yQ3WQ7y!#:-$OPS8^Q1@Q7yQ!&;u$!s1$5!#>c%!#9a48A!#7i%_!#;h1!#9a$PRS8`!#9a+yQ8A!#9a/QWS8aQ51Q1V!tO%Re!#9a,a!#9a%T3!#LXB!#9Y-b!#9Y%c!tn$?!tn&d!#9Y&b!#9Y2c!#9Y+dO!#9Y<b!#9Y,b!$1o$8_!#9V+c!#9VHQ3Wfm!{B0!#9Y$gO!$1~?g!#9V,!$%4$!#9S7g!#9S,!#9P:g!$hN99!}~3f9!}y&f!}y5f!}y&gO2S8hO3S8i!{N$!yR$8iQ!&&t$!s1$3YO2S8jO!#9Z~!#9Z$8i!#3S3!tn$k!#3V7fO1S8l!#<N$mO3S8n!#9629!#96=9!#9689!#5N'!$^|48!$^|%8!$^|78!$^|98o!#96=9!#96B!&L]$8!$^j2hQ8q!tv&r!tv5r!tv&s!tv8s!tv:r!#96;q!#96=9!#968!vf,!$^}48!#Qs%8!$^}78!$^}98t!#967kQ8eO2S8v!u07!tW'!#96+w!u72ZQ8vQ8w!#9689O1Q!t#$2!#965x!#_m4l!%-,$8y!#8L8!|p&f0Q!|\%Q8c!#6r0!sy38M!so@Q1@fm!tA$!#`e%!svC1X!tgDh!tgIP!so=!#:~$!sg<!#:~08Q!sQ3!#:~053Q8Q!t%$QQ51!$%A+8RO2S8z!$4<88!$&R$S8{!#<S1!$4<1!tK2g01UA!#ML%5<g01VOS8|Q8HO1Q8zg01W!$40%Xk!u}0!$3~C!%1m%O!$3~&S8}!$4%$Q8|Q8f!#4p$~!wr3!{y'8O!%,/$90!$3\1!sY-!$3\c!&--%!&IQ'!#w%0!&Bc2!s%%!&AT'!s$5S91O2S92g01Z9S93!t'$4Q1oO3O3Q!%/`+!s+$92Q!sH%1og01Z\!tX,3nO2S94!&[a&3!t'$!$2r$!%05KS95Q!$5\,Q91Q3mQ23!|A$2Q1Z!s;+f!#Y]$O2!%0X/S96f0Q3hf:!#4~$97!$6-7!#4j$!t$$Q8H!sl$90O3S98eQ98Q5E!sK4f!t9%!%12&!%0x&Q8|Q9!#[k%!u8$;g01[?S99!ys$8fp,4Himgg01\MS9:f9O1O4!y?$k!%1D'!$7[+8P!%5y$5G!y_'!$7U$8QQ3YO2g01]US9;fl!$7+58P!$7C78M!s=9I!s=52VQ8G!s=6oQ8F!s=6kQ8E!$8u78D!tA9B!$8u,!s$'S9<!#93$8PQ5=Q1vQ58Q2C!}f%O2O2O6O6g01^aS9=Q8HQ9:!#Ls%A!$#uD!$#x$NO1S9>O1S9?O1S9@!{],A!#F9$9BQ8{!#F-%9A!#F-19B!#F-+{O!#F-;!sr$!#F-%9A!#Xa$9CQ8{!#F1'9BQ!#F1JQ3Wfn!#<@/!#F4$h!#WG%9DO!#F79h!#F7+9EO2S9F!#F::h!#Xg-9G!#F=:h!#Xg-9H!#<d$2@!#>/-97O2S9I!#>u197!#>u$9JO2S9K!#>x49JO2O2S9LO3S9MQ!%44-3u!|c$S9N!tG$!#FG~Q9M!w/09N!u`%OO3S9P!#Ey2:!#B9-S9QO3S9R!#F#/:!#F#8:!#B?&9!#X749!#X7%9!#X779!#X799!#X7>:!#F#B:!{g%!#X749!#X7%9!#X749!#X7%9!#X779!#X799!#X7;9!#X7>:!#F#8!vf,!#X749!#X7%9!#X779!#X799!#X78lQ!|N%!#X7:!w$0S9!#X749ZQ9!#X79:O1Q9!#X799!#WC28m!#3=7!zu$f0O3Q9B!|'09!#WC:8n!sQ3!#WC1:Q8nQ3WQ8n!$7s$`1S9]Q1@!s7%!#5\%!$QH'm!$QH,!$f]$S9^O2S9_O!#W`79!#{J%9`!#EB1!#W`$a5S9a!#Cr+nQ9C!#Cr/b<S9bQ1HQ1HQ9^g01cJ!#W`+9bO!#W`$dX!#W`B!#8M-c!#8M%d!tn$!&M9$S9e!#8X&c!#8X2d!#8X'9eO!#8X<c!#8X,c!v8&fQ9`!#8X+d!#8XNQ3Wfo!zt0!#8[$i!#7;&g!#8[:i!#8[,hO2S9i!#8[:i!#8[/j!#8[:i!#8[/k!#8[%!#8H0hf!$';$S9lO2S9m!}[3l!}[&nO2S9o!}^6n!#6Z$p!}a6l!w~%qO2S9rO3S9sQ2VQ!zc%!s2$!zc7O!xD$tO!#X_~!tW%!#3%,f;!~|/uO2S9vO3S9w!#8{/;!#4#$S9x!#5>/!s@%!vd&y!#5>4y!va&z!#5>7z!#5>9y!#8~=;!#8~B;!w@%!#~Y13hQ9{!tv&!$OS49!$OS%9!$OS79!$OS99!$OS:!t9$!#8~;;!#8~8!vf,!$OT49!$OT%:!$OT7:!$OT99~!#8~7mQ!|q$:!u08!tW'!y$+:!u73ZQ:1Q!s<$2!#8~4;O1Q!t#$2!#8~4:3!#8~12@!#8~8!|9&f0Q9tO2S:4O3Q9d!{v0!sr49Q!sr=!#9r$!sg<!#9r09R!sQ3!#9r39R!t%$RQ1H!$F3%!s2$!#c^$9R!#j2=9!#x\$S:!${x09\Q59Q!$L-,9RQ9f!#9K/efS:6!#9K%51g01g!#|h,:6!#9K%h!#|hF9?O1S:7!#9S':8!#9S$:9!tq$!$If$S::!#9S%:8!#9S1:9!#9S'::O!#9S;!s}$!#9S%:8!#9S$:;Q:5!#9S':9!#9SQQ3Wfp!{L0!#9V$j!#86%:<!#9V:j!#9V+:=O2S:>!#9V:j!#9V-:?!#9V:j!#9V-:@!#9V%g!#9V1<!~0%:AO2S:B!~32:!%2^%:CO2S:D!~66!%oJ$:E!~95:!%2d%S:F!}z4f<!#Iq/:GO3S:HQ!$Mx'!s2$!zk%:H!#kK$:IO!#9j{!tI%!tn&}f!%6a$:JO3S:K!#5Z/!sC%!vP&LO2S:MO3S:N!vS1L!vS&O!#5`7O!#5`8:L!#9H=<!#9HB<!|5%P!#7\3:P!t|&Q!#7X3:Q!tv&!$Oh7:!$Oh9:Q!tv;:P!#9H=<!#9H8!vl,!#O04:!#O0%:!#O07:!#O09:S!#9H7nQ!|c%U!u07!tW'!#9H+V!u72ZQ:UQ!s<$2!#9H4<O1Q!t#$2!#9H5W!#8T2v!#3X7!{d'f0Q!{P%Q:9!#8\0!so4r!so@Q:G!#j8%!soC!uY+9uQ9qO2!#eA$!t#9f0!sw@!#:F1x!sQ3!#:F1aQ9!#;I$xQ51!$E+%9x!#:F$!$J|::!%L/$S:X!#;s1Q59Q!$Jw,9xQ:;!#:>/iPS:Y!$Jw-j^!#:>,Y!#:>%kl!#LcB!#:6-Z!#:6%[!ti$9!ti&\!#:6&Z!#:62[!#:6+\O!#:6<Z!#:6,Z!#:6%]Q:X!#:6+[!#:6TQ3Wfq!|=0!#:9$k!#8q&^!#:9:k!#:9,_O2S:`!#:9:k!#:9/a!#:9:k!#:9/b!#:9%d!#:91!&&c%:cO2S:d!~|3c!~|&eO2S:f!#3#5e!#9R$g!#3&5c!#:9&h!#:94!&&V0:i!#6k0f=!s_%jO3S:kQ!$L{':k!#:P$!$Le{:k!#6:/!tX%!v?&lO2S:mO3S:n!vB1!#P,%:!s'$pO3S:q!vE4o!#6F9l!#:-==!#:-B=!|,%!#}62hQ:r!u&&!%[{2mQ:s!t|&!#{|1!tv&t!tv:s!#:-;r!#:-==!#:-8!vr,u!tn5u!tn&v!tn8v!tn:u!#:-7oQ!|X%w!u07!tW'!#:-+!%[j4:wQ:x!#:-8=O1Q:w!#:-9y!#8L1:J!#8<8!z,$85O3Q:[!#6h0!sh4M!sh=!#8~$!sg<!#8~0:N!sQ3!#8~3:N!t%$NQ51!$Ce%!s2$O2Q!$J,::]!#7;%z!#:S1Q59Q!$J$,:NQ:]!#8~/m:S:{!$J$-nH!#8~,{!#8~%oV!$qAH9>O1S:|O1S:}!#96+~!#96$;0!ty$!&LO$S;1!#96&~!#961;0!#96';!yj$!#969~!#96,~!#96$;2Q:z!#96';0!#96WQ3Wfr!{H0!#99$l!#7q%;3!#99:l!#99+;4O2S;5!#99:l!#99-;6!#99:l!#99-;7!#99%a!#991>!~+%;8O2S;9!~/2;8!~/%;:O2S;;!~25;:O2O2S;<!~55;!'F]$2S;=!#994>!#99/;>!#991>!s_%?!#4,1!s@%!u#&@O2S;AO3S;BQ!$L9'!s2$O2Q!$K{x;!&@10;!&@1%;CO2S;DO3S;!&@13!sB%FO2S;GO3S;H!vE4@O1S;I!#9?;>!#9?B>!|6$;J!#7S3;J!vH&K!#7O3;K!u0&L!#7O6!s<$!#7O5;K!#9?:;J!#9?=>!#9?8!x8,M!tn5M!tn&N!tn8N!tn:M!#9?7pQ!|^%!%n':!w$0S;P!u72ZQ;OQ!s<$2!#9?4>O1Q;O!#9?8;!%TR2:!#pi8!z~&]O3Q;!zo1!sh5p!sh=f0!sg@!#9?1q!sQ3!#9?4qQ3WQ:qQ51!$C?%:q!$Ik'!s=$!um%!#9G4;!&gk$S;R!#:t1Q59Q!$If,:qQ;2!#9G-20dS;S!$If,222!#9G+;S!#9G$23@!#KGC!#97+;!%TL%;U!ti$!%nD%;V!#97%;!%TW2;!%TW+;VO!#97;;!%TW,;!%TW%;R!#94+U!#94ZQ3Wfs!{@0!#97$m!#7o$!#94:m!#94,!&f@%k!sM9!#91'!#9-:m!$Ix32^!#9'1?!}p&!#{[4;!#{[%;!#{[7;!#{[9;X!#3`9f?!#5S<f?!#3_5!s=%!tm&Z!tm5Z!tm&[O2S;\O3S;]Q!$K`';]!$K`'!s=$O2S;^O!#9?r!t@%!v50!t\$_!v88ZO1S;`!#;V$aO3S;b!#8s5?!#8sB?!{r%c!vN4;c!vJ&!%Rn4;!%Rn%;!%Rn7;!%Rn9;d!#8s;c!#8s=?!#8s8!x:,!$Pt4;!$Pt%;g!tn8g!tn:f!#8s7qQ;WO2S;h!u07!tW'!#8s+i!u72ZQ;hQ!s<$2!#8s4?O1Q!t#$2!#8s5j!#\Z2@fr!$I_$;k!#8;8!zo&f0Q!z[%Q;!%TE0!sy4;D!so@Q1@fs!$I_-!svC!$I_9!tg/\!tgIG!so=!#:m$!sg<!#:m0;H!sQ3!#:m053Q;H!t%$H!$I_/;IO2S;l!$I_8;!%Vu%;m!#<B1!$I_1!tK2g024N!$I_'Q8|Q;@O1Q;lg025\Q5=g026j!ux0!$C&$!$I--;!%c=$;n!#bh71ZQ;F!$I-$;o!$I-1!sY-!$I-$95Q!$E;%Q3}f@!|_+p!$E@C;@O2O2Q;oO3S;qeQ;q!$E@5;ZO!$E@;;p!|x%!t^$;Q!$E;%;Z!$E;%Q9:!#4J'!$E;$;_!$E;5;G!$E;'!ul&!$E;$;!#o^$Q9;fr!$CE5;G!$C\7;!$Cs8;A!$E67;?!s=9>!sk9=!s=9<!s=9;!s=99!tA82a!$Fh7;7!$Fh7;6!$Fh7;5!tA93!$Fh5!$Ft/;r!#6H$;G!$Ft2;!%}2$6O6Q9=Q;@!xC&>!#6d%!%p]D:|O1S;s!#C7+t!#C7%uQ;m!#C+&t!#C+2u!#C++mO!#C+<t!#C+,t!#U=%vQ;m!#C/+!$k^8!s%Lf!&nb/!#C2%n!#S{&wO!#C59n!#C5,xO2S;y!#C8:n!#UC/z!#C;:n!#UC/{!#C>%z!#<@0f@!~Z&|O2S;}!#<>2!$/f%;~O2S<0!#<A5~O2O2S<1!#<D5!$/l%S<!#<,4f@!#UC/<3!#CM1@!s_%4!s|/;pO2S<5!tp3p!tp%<6O2S<7!tp5<6!t1%8O3S<9Q!$Hr1;pO1S<:!vC$!#CYm!t7%!v++<:!uF%;O3S<<!#C35@!#C30S<=O3S<>!#C92@!{t$<?!#AM3<!#HL%<@!#AI3<!#W8%<A!#AI6!s<$!#AI5<@!#C9:<?!#C9=@!#C98!#9X'<B!tn5B!tn&C!tn8C!tn:B!#C97rQ!|I$<D!u07!tW'!#C9'<E!u72ZQ<DQ!s<$2!#C94@O1Q<D!#C98<F!#@U2a!#3J7!y-$!#@U$u!z&0!sg-!#@U1b!sQ3!#TD1:Q;bQ3WQ;bQ1H!$?/%!s2$O2Q!$FG:;v!#@U$<G!#B&1Q59Q!$FB,;bQ;v!#@U/88S<H!$FB,29F!#T<+<HO!#T<$:T!#T<B!#8',<I!#8'$<J!ti$u!ti&K!#86%<I!#861<J!#86'<KO!#86;!s}$!#86%<I!#86$<LQ<G!#86'<J!#86`Q3Wfu!zW0!#89$o!#6q%<M!#89:o!#89+<NO2S<O!#89:o!#89-<P!#89:o!#89-<Q!#89%y!#891A!};&RO2S<S!}>3R!}>&TO2S<U!}A6T!#4I$V!}D6R!#89&W!#894A!#500X!#891A!s_%Y!#3<1!s@%!u#&ZO2S<[!u#3!#Tf%<\O2S<]!u#6!&zL$<^!u#6Z!z9%_O2S<`O3S<aQ!$HU'!s2$O2Q!$H?o!t/%!v6-!uX+!#4=+bO2S<cO3S<d!#8H2A!t~%eO2O3S<f!vI0<e!vE&g!#6[4g!vB&h!#6[7h!#6[9g!#8K;e!#8K=A!#8K8!x5,i!tn5i!tn&j!tn8j!tn:i!#8K7sQ!|[%kO!#8K8!w42lO!#8K3kQ!s<$!#8K5AO1Q!t#$!#8K6!%}'2<4!#8K8!xq$:4O3Q<J!#8L0!sh4=!sh=f0!sg@!#950<>!sQ3!#953<>!t%$>!$F4+!s2$!#^2$<>!#fS=<L!#7R%!&bL0<F!$F41<>Q<L!#9=/;bS<o!$F4,2=0!#9=,o!#9=%>>!#xtF!s%$2PO1S<pO1S<qO1S<r!#9U+!&&b$S<t!u%$!'k9$S<u!#9U&s!#9U2t!#9U+uO!#9U<s!#9U,!&+f$S<vQ<!&SO+<t!#9UcQ3Wfv!{d0!#9X$p!#88&!#Jk;p!#9X,xO2S<!#Jk;p!#9X/!#Jk;p!#9X/!#Jk&x!#9X1B!~H&|O2S<!#Jk2<!#Jk%<~O2S=!#Jk5<!#Jk$=!#Jk5<!#Jk&=!~:5fB!#9X/=!#Jk2B!s_%4!#9X4B!#4I&=5O2S=6!u#2=5!u#%=7O2S=8!u#5=7!t@%9!u#5=5!u#':!#4;4!tI'!u+/;O3S=<Q!$H\'!s2$!};%=<!#hG$==O!#:/i=!'<J3B!|;$=>O2S=?O3S=@!vK0=!#~R%=AO2S=BO3S=C!vJ1!$K{%=!&Ul7=!&Ul9=!&W[:!t?$!#9`;B!#9`8!x=,!&V#2mQ=E!tn&F!tn8F!tn:E!#9`7tQ!|c$=G!#9`9!xK0S=H!#9`3=GQ=H!#9`8BO1Q=G!#9`8=I!#8v2!%>B8!y^'f0Q!yJ%Q<t!yK0!so5`!so@Q=;!#g/%!soC!uY+<bQ<_O!$FV:!t#$!#:h$!sw<!#:h1f!sQ3!#:h1aQ<fQ3WQ<f!$FV+<f!$FV@<!#Lw%=!#<=2!$FV1<fQ<!#Lw0?LS=K!$FV,2@Z!#:`+=K!#:`%Ah!#LwB!#:H,=L!#:H$=M!ti$t!ti&!&#v$>Q=L!#:H1=M!#:H'=NO!#:H;!s}$!#:H%=L!#:H$=OQ=J!#:H'=M!#:HfQ3Wfw!|O0!#:K$q!#9'%=P!#:K:q!#:K+=QO2S=R!#:K:q!#:K-=S!#:K:q!#:K-=T!#:K%w!#:K1C!#33%UO2S=V!#362U!#36%WO2S=X!#395W!#7^$Y!#3<5U!#8J&Z!#:K4C!#8E0[!#:K1C!s_%\!#:K4C!#54']O2S=^!u#3!&P`%=_O2S=`!u#6!}D$S=a!u#6!&Pf%S=b!#:K7C!#:K2c!u+1!u/'1S=dO2S=eO3S=fQ!$Hv'=f!$Hvo=!#Ln0=d!v6&gO2S=hO3S=i!v91!#Lt%=jO2S=kO3S=l!v<4!#K29=!#Lz;=d!#:@=C!#:@8!x2,mO!#:@3m!tt&nO!#:@6n!tn:m!#:@7uQ!|X%oO!#:@8!x@0S=pO!#:@3oQ=p!#:@8CO1Q=o!#:@9q!#8^1=!%d48!x1%85O3Q=M!#8O0!sh4B!sh=f0!sg@!#980=C!sQ3!#983=C!t%$C!$Fh+!s2$!$Fh==!'K^%=r!#:e1!$Fh1=CQ=!'KB/2C6S=s!$Fh,2DD!#98,s!#98%ER!$l$E<qO1S=t!#9@+u!#9@%v!tq$M!tq&w!#9@&u!#9@2v!#9@+w!#9@=u!#9@,u!#9@%xQ=r!#9@+v!#9@iQ3Wfx!{R0!#9C$r!#7{&y!#9C:r!#9C,zO2S={!#9C:r!#9C/|!#9C:r!#9C/}!{v-fDO2S=~!#9M1D!~@%>0O2S>1!~C2>!%up%>2O2S>3!~F5>2O!sA$4!~I5>!%uv%S>5!#9M4D!#7G/>6!#9M1D!s_%7!#9M4D!#4A&>8O2S>!$H}2>!$H}%>:O2S>!$H}5>!$H}$>!$H}5>!$H}&>=!#9M7D!#9M1>>!#9M4!+]F$>?O2S>@!u42>!#o\%>AO2S>BO3S>CQ!$I-'!s2$!$I-i>!#L[0>!#L[%>DO2S>EO3S>F!v64!sB$GO2S>HO3S>I!v<4AO1S>J!#9S8>!#pt>D!#9S8!x8,!$Hl4>!$Hl%>!$Hl7>!$Hl9>K!#9S7vQ!|h$>M!#9S9!xF0S>N!#9S3>MQ>N!#9S8DO1Q!t#$!#9S5>O!#8i2h!#3u7!xt&]O3Q=v!xe0!sh5k!sh=!#9S$!sg<!#9S1l!sQ3!#9S4lQ3WQ=l!$F|+=l!$F|'!s=$!um%!#9[5x!#7h$>P!#;01!$F|1=lQ=x!#9[/F`S>Q!$F|-Gn!#9[+>Q!#9[%I<!#KmB!#9S,>!'T^%>S!ti$!#MX%>T!#9S%>!'Ti2>!'Ti+>T!#9S<>!'Ti,>!'Ti%>P!#9P'>S!#9PlQ3Wfy!{R0!#9S$s!#83$!#9P:s!#9P+>!$u$%k!sM9!#9M'!#9J:s!$G633!~/2f!'-W%>!%E[4>!%E[%>!%E[7>!%E[9>!%E[:f!'-V;3}fE!#3q5!s=%!tm&!$H}4>!$H}%>!$H}7>!$H}9>!$H}:!t=+!tr;!tu'1S>!$Hk2hQ>Z!tv&[!tv5[!tv&\O2S>]O3S>^Q!$I-'>^!$I-'!s=$O2S>_O!#9?`!t-%!v+0!tJ$`!v/8[O1S>a!#<-$bO3S>c!#8s3Z!#8s=E!#8s8!x$,!$Hl4>!$Hl%>!$Hl7>!$Hl9>!&t\8wQ>UO2S>!&t\:!xB0S>!&t\4>fQ>!&t\9EO1Q>!&t\9>!'Tk3@fx!$F|$>!&C_8!xe'f0Q!xQ%Q>!'T+0!sy4>E!so@Q1@fy!$F|-!svC!$F|9!tg/]!tgIH!so=f0!sg@!#:m0>I!sQ3!#:m053Q>I!t%$I!$F|/>JO2S>!&vs9>!'V\%>!&vs0>O!$F|1!tK2g02JJ!$F|/>AO1Q>jg02KX!$F|$Lf!ux0!$F|4>[!|X%l!#c671ZQ>!$DA$S>m!$F|1!sY-!$F|5Q3}fF!#4+$n!|g&o!$G+C>AO2O2Q>mO3S>peQ>p!$G+5>[O!$G+;>o!}$%!tf$!$G+'>[!$G+,>Z!$G$&>`!$G$5>H!$G$'!up&!$G$$>I!$G$'x!$C]5>H!$Ct7>E!s=9B!$EN7>@!s=9!$G$8>!$G$8>!$G$8>!$G$8>!$G$8>7!s=96!sk9!$Fi8>4!s=93!s=91!tA8=~!s=6oQ=}!s=6kQ=|!t&6^Q={!tA8=y!$HZA!s$/S>q!#82$>H!$Hf2>!#nq$!$Hf%>A!y}$!$Y\$!%hXE1Q<pO1S>rO1S>!$7e+>!$Hj%>uQ>!&{<&>!$Hj2>!$Hj+>!&{<=>!$Hj,>!$Hj%>vQ>!&{<+>!$Hja!s%5fzQ!#;W-!#Dx$t!#V,%>!#}7;t!#D{,xO2S>!#}7;t!#WM->!#}7;t!#WM->!#}7%3!#V~0hfF!#4R%|O2S>!#}72>!#}7%>~O2S?!#}75>!#}7$?!#}75>!#}7&?!#>,4fF!#U=/?!#}72F!s_%!#}75F!#@<&?5O2S?!#}72?!#}7%?7O2S?!#}75?!#}7$?!#}75?!#}7&?!#}78F!#WC1?;!sM/>nO2S?!#XB/>!tX$=!vr3!&0Q%?>O2S??!tq6>!t,%@O3S?AQ!$J~1>oO1S?B!xE$!#EQ[!s}%!us+?!$%G$?CO3S?D!#E'3n!um1EO3S?F!#E1/F!#E18!ws,G!#E13?G!u}&H!#E16?H!#E18?G!#E17xQ!|A$?I!#E19!x%0S?J!#E13?IQ?J!#E18FO1Q?I!#E18?K!#BM2b!#3T7!w6$!#BM$!$HI0!sg-!#BM1c!sQ3!#V<1:Q>cQ3WQ>c!$Ht+!s2$!$Ht=>!#TI%?L!#Cz1!$Ht1>cQ>!#z{0N4S?M!$Ht-OB!#V4+?MO!#V4$PP!#V4B!#85,?!,Bg%?O!ti$!$Ht%?P!#8@%?N!#8@1?O!#8@'?P!#8@<?!,[c';!sj$dO3S?QQ?L!#8@'?O!#8@rQ3Wf{!zi0!#8C$u!#6{%?R!#8C:u!#8C+?SO2S?T!#8C:u!#8C-?U!#8C:u!#8C-?!'u|%30!#8C1G!}M&WO2S?X!}P3W!}P&YO2S?Z!}S6!+B1$?[!}V6W!#6B&\!#8C4G!#3N0]!#8C1G!s_%^!#8C4G!#3N'_O2S?`!u#3!'Jz%?aO2S?b!u#6a!t@%c!u#6!'K$%S?d!#8C7G!#8C2e!u+1!u/'1S?fO2S?!%Z61Q?f!u0&hO2S?i!u03h!u0&jO2S?k!u06j!tD%l!u06h!tE%mO2S?nO3S?oQ!$K8'!s2$!$K8`!su%!v,/?f!#6C-pO2S?qO3S?r!#8Z/!x5$O3S?s!v#0!s@%!v'&!&AG4?!&AG%?!&AG7?!&AG9?!&AG8yQ!|[%!&AG:!xC0S?!&AG4?vQ?!&AG9GO1Q?!&AG9?!&>c2?<!#8]8!vy$:4O3Q?!'aI0!sh5E!sh=f0!sg@!#9G0?F!sQ3!#9G3?F!t%$F!$I-+!s2$!#^2$?F!#h]=?Q!#7d%y!#:|1!$I-1?FQ?Q!#9O/Q^S?z!$I--Rl!#9O,z!#9O%T:!#{:E>rO1S?{!#9W+|!#9W%}!tq$!#},%?~!#9W&|!#9W2}!#9W+~!#9W=|!#9W,|!#9W$@0Q?y!#9W+}!#9WuQ3Wf|!{f0!#9Z$v!#8:%@1!#9Z:v!#9Z+@2O2S@3!#9Z:v!#9Z-@4!#9Z:v!#9Z-@!#yq%2!#{<2H!~J%@6O2S@!#y]0mQ@6!~M%@8O2S@9!~P5@8O!tz$:!~S5@6!#7Y%@;!#9Z4H!#7T/@<!#9Z1H!s_%=!#9Z4H!#4K&@>O2S@?!u#3>!u#&@O2S@A!u#6@!t@%B!u#6!$tV%S@C!#9Z7H!#9Z1@D!#9Z4H!{9$@EO2S@F!u42@!#m0%@GO2S@H!u03!#H7%@IO2S@J!u06I!tD%K!u06!#H=%S@L!u05@!#m=/S@MO3S@NQ!$K6'!s2$!#3C$@N!#jO$@O!#:,X!s}%!th&Y!x4'PO3S@!':m-h!sC&!v,&RO2S@SO3S@T!v01!$bw%@U!#9b6@U!#9b8@R!#9b7zQ!|c%V!#9b9!xK0S@W!#9b3@VQ@W!#9b8HO1Q@V!#9b8@X!#8x2q!#3|7!wX'f0Q!wD%Q?}!wE0!so5n!so@Q@M!#i;%!soC!uY+?pQ?!y;$!t#=!#:j$!sw<!#:j1s!sQ3!#:j1aQ?sQ3WQ?s!$I0+?s!$I0@@!%BT%@Y!#<?1!$I01?sQ@0!#:b/UHS@Z!$I0-VV!#:b+@Z!#:b%Wd!#M3B!#:Z,@[!#:Z$@\Q56Q?}!ti&]!#:Z%@[!#:Z1@\!#:Z'@]!#:Z<!s}$!#:Z%@[!#:Z%^Q@Y!#:Z'@\!#:ZxQ3Wf}!|a0!#:]$w!#9=&_!#:]:w!#:],`O2S@a!#:]:w!#:]/b!#:]:w!#:]/!$EO%3!$4U0hfI!#3K%dO2S@e!#6R2!#un%@fO2S@g!#3K5f!#5j$h!#3N5!#ut%S@i!#:]4I!#6Q0j!#:]1I!s_%k!#:]4I!#5L'lO2S@!&8p2@!%gi%@nO2S@!&8p5@!&8p$@!&8p5@!%gi%S@q!#:]7I!#:]2r!#:]4I!{<%sO2S@t!#:]2!+DT%@uO2S@v!u03!%f,%@wO2S@x!u06w!tD%y!u06!%f3%S@z!#:]5!+D`/S@{!#6~/Y!w2'|O3S@!zx$!#3M$@}!$K@]@}!up0!t4%!ut&~O2SA0O3SA1!uw1!&6P%A2O2SA3O3SA4!uz3A2!#:R9!&6V8{Q!|X$A5!#:R9!x@0SA6!#:R3A5QA6!#:R8IO1QA5!#:R8A7!#8p1@!&ds8!vE%85O3Q@\!w#0!sh5S!sh=f0!sg@!#9J0@T!sQ3!#9J3@T!t%$T!$IB+!s2$!$IB=@!,%q$SA8!#:w1!$IB1@TQ@^!#9J/Y2SA9!$IB-Z@!#9J+A9!#9J%[N!$o6H2QO1SA:O1SA;!#9Z'A<!#9Z$A=!ty$\!ty&>!#9Z%A<!#9Z1A=!#9Z'A>!#9Z<!s}$!#9Z%A<!#9Z$A?QA8!#9Z'A=!#9Z{Q3Wf~!{l0!#9]$!'lS$2SA@!#9]:x!#9]+AAO2SAB!#9]:x!#9]-AC!#9]:x!#9]-A!#II%38!#9]1!%d,%AEO2SA!#IO0mQA!$h1%AGO2SAH!#5R4AGO!~t$I!~Y5A!$h7%SAJ!#9]4!%d8/SAK!#9]1J!s_%L!#9]4J!#4]&AMO2SAN!u#3!%dA%AOO2SAP!u#6!,7}$AQ!u#6!%dG%SAR!#9]7J!#9]1AS!#9]4J!{?%TO2SAU!u42AT!u0&VO2SAW!u03!$;I%AXO2SAY!u06X!tD%Z!u06!$;O%SA[!u05AT!u+1\!#9]1!w2&]!t|2!s@%!u$&^O2SA_O3SA`Q!$KT'!s2$!$KTW!sl%!uq,^!uq&aO2SAbO3SAc!ut4!sB$dO2SAeO3SAf!uz4^O1SAg!#9c5|Q!|^%!%W[:!xF0SA!%W[4AhQA!%W[9JO1QA!%W[9A!%Tw2A0!#3}7!vr&]O3QA=!#8z0!sh43!sh=f0!sg@!#9c0A4!sQ3!#9c3A4!t%$4!$IR+A4!$IR'!s=$!um%!#9k4A!'2M%A!$5k0A7!$IR1A4QA?!#9k/\\SAl!$IR-]j!#9k,l!#9k%_8!#L7B!#9[-!&V+$SAn!ti$=!ti&o!#9[&m!#9[2n!#9[+o!#9[=m!#9[,!&^h$QA!$'[+An!#9X~Q3Wp+01@!{j0!#9^$y!#8>$!#9[:y!#9[,!$dP%k!sM9!#9X'!#9U:y!$Ig4!$Z&1fK!#3E%!+gL4A!+gL%A!+gL7A!+gL9A!+gL:fK!#5:-!#9C1KO!#~Z4!s=%!tm&s!tm5!&2a%A!&2a7A!&2a9A!&2a;!t='!tr;!tu'1SA!&2N2hQAu!tv&!+gK4A!+gK%A!+gK7A!'\'9Av!tv;Au!tr;2Y!vf8!s=%!tn&x!tn5x!tn&yO2SAzO3SA{Q!$KW'A{!$KW'!s=$O2SA|O!#9BNA{!uj4!t8$}!um8xO1SA~O1O2SB0O3SB1!#8v/}QApO2SB2!v87!u_'!#8v'B3!v?2ZQB2Q!s<$2!#8v4KO1Q!t#$2!#8v4B!'XX21@f~!$IU$B!+bX8!vc'f0Q!vO%QA!%9f0!sy4Ab!so@Q1@!#3W$!$IX,!syC!$IX9!tj/z!tjIe!so=!#:s$!sg<!#:s1f!sQ3!#:s053QAf!t%$f!$IX/AgO2SB6!$IX8A!%\s$SB!,<T0Aj!$IX1!tK2g02`F!$IX/A^O1QB6g02aT!$IX$bb!ux0!$IX4A!+6W$B8!#c^71ZQAd!$IX$B9!$IX1!sY-!$IX32YfL!}j'B:!$IPCA^O2O2QB9O3SB;eQB;!$IP5!~Z$!$IP9B!&xD%!t^$!$IP'Ax!$IP,!#3d%!$IT%A}!$IT5Ae!$IT'!ul&!$IT$Af!$IT'~!$DW5Ae!$Dn7Ab!s=9_!$FH7A]!s=9\!sk9[!s=9Z!s=9!+Y/8AW!tA9U!s=9S!sk9R!s=9Q!s=9!'318AN!tA9L!s=9K!sk9J!s=9I!s=9!$NQ8A!'3v6VQ38!s=6oQA!%o%52kQAC!t&6^QAB!tA9@!$K-M!s$/SB!$B$%Ae!$K:2A!$\d$!$K:%A^!{g&J!#='%!%lzDA:O1SB!'Ss+B!'fN%B?QB!,>m&B!'fC2B!'fC+B!,>m=B!'fC,B!'fC%B@QB!,>p+B!%%58!s%pp+01!$Ch0!#F\$z!#Wt%BAO!#F_9z!#F_+BBO2SBC!#Fb:z!#Y<-BD!#Fe:z!#Y<-BE!#Fh%!$I,0hfL!#6M%FO2SB!'g=0mQB!+q,%BHO2SBI!#C/4BHO2O2SBJ!#@C4B!+q3%SBK!#Ft4L!#U0/B!#{i0}fL!s_%MO!#Fz3!#8N+NO2SBO!u#3!,YH%BPO2SBQ!u#6P!t@%R!u#6!,YB&BS!#G-7L!#Y<1BT!#G14!-aR$BUO2SB!%9|0hQB!'49%BWO2SB!$>92B!$>9%BYO2SB!$>95B!$>9$B!$>95B!$>9&B!$>94!tE$!u+/]!#GC1!w2&!$>:/B:O2SB_!tq3:!tq&`O2SBa!tq6`!t1%bO3SBcQ!$MU1B!~[$!+?2$!#GOIBc!ua0Bd!tz%eO3SBf!#G%/~Q!|C%gO2SBhO3SBiQ!#G/4!x10SBj!#G/4gQBj!#G/8LO1QBg!#G/9k!#@v1B0!#3q7!uF$f0O3QB!'e-0!sg-!#DH0B1!sQ3!#DH1!+H&$LQ79O3QB1!t4$1!s7$;Q1@!s2%!#Kp$B1Q5!%^P%!#D[4B!-]E$SBl!#F01!$9=1B1QB@!#D[/d0SBmQ1LQ1LQ5lg02e>!#XH+BmO!#XH$fL!#XHB!#8e-!-cX%Bo!ti$!#Z3%Bp!#8p&n!#8p2o!#8p+p!#8p=n!#8p,!'{O%BqQBl!#8p+o!#8p~!#8p$!#8s%B!{@0!#8s${!#7S&r!#8s:{!#8s,sO2SBt!#8s:{!#8s/u!#8s:{!#8s/v!{]-fMO2SB!%H62M!#4r%xO2SBy!#3#2!#S;%BzO2SB{!#3#5z!#3#$|!#4r5x!#4r&}!#8}4M!#4q0~!#8}1M!s_$C0!#8}4M!#8}&C!sH$!#U<2C!,ow%C3O2SC4!u#5C!w4$SC5!u#5C!zl%2SC6!#8}7M!#8}1C7!#8}4M!{U$C8O2SC!$%|1QC!'}&%C:O2SC;!u03!#72%C<O2SC=!u06<!tD%>!u06:!u0'?!u05C!'{=/SC@!#8}1!w2&A!t|2!s@%!u$&BO2SCC!u$3!%~Z%CDO2SCE!u$6D!t@%F!u$6!%~`%SCGO3SCHQ4X!#56%!s2$!#56$CHQ3^O2SC!'$vJ!sn%!t6&Z!#VE$!|d$CJO2SCKO3SCL!#9<5!xH0SCMO2SCNO3SCO!#9B/CJQCM!#9B8MO1QC!,0T9CP!#YK3!#E'$4XO2SC!'4q8!v1'f0Q!uu%QBo!uv0!s|4BC!so@!tD&B!tD$!#YN%!syC!uX$f~O2SCR!ttCBt!ttIh!so=!#<6$!sg<!#<61i!sQ3!#<607:QBiQ3WQBi!$`c+!s2$!$`c=B!+\]%C!$}40Bk!$`c1BiQB!+\X/2gZSCT!$`c-hh!#;{+CT!#;{%j6!$$2E2RO1SCU!#<''CV!#<'$CW!tq$!&$,$SCX!#<'%CV!#<'1CW!#<''CX!#<'<!s}$!#<'%CV!#<'$CYQCS!#<''CW!#<'~!#<''!#<-%C!#3&/!#<-$|!#:f%CZO!#<-9|!#<-+C[O2SC\!#<-:|!#<--C]!#<-:|!#<--C^!~I%3!%F[1fN!#5o%_O2SC!$_&2C!$_&%CaO2SC!$_&5C!$_&$C!$_&5C!$_&&C!$_&4fN!#7p0!$^}1f!'[`$CfO!#;|3N!#7p'gO2SCh!u#3!%Yy%C!sI$j!u#6i!t@%k!u#6!%Yy%SCl!#;|7N!#;|2m!#;|4N!{N%nO2SCo!u42C!%+#%CpO2SCq!u03!&>_%CrO2SCs!u06r!tD%t!u06p!u0'u!#;|5!$q_0Cv!#;|1!w2&!#B+1!s@&!u$&xO2SC!#B12C!#B1%CzO2SC!#B15C!#B1$C!#B15C!#B1&C}!$#?0!#9F$!{g%~O2SD0O3SD1Q!$cJ'!s2$!$cJK!s`%!v,/!uN'!#;k'D2O2SD3O3SD4!#;k0~QD2!u8$D5O3SD6!#;q2NO1QC~!#;q8D!$:12CA!#417!to%:4O3QCW!uB0!sh5N!sh=f0!sg@!#9g0CO!sQ3!#9g3COQ3WQCO!$a'+CO!#Nl'!s=$O!#Nl9CY!#7|$D!$:{0CP!#Nl1COQCY!#9o/kDSD9Q1HQ1LQ1Hg02lR!#9o+D!$:{&m`!#NlB!#9g,D:!#9g$D;!ti$!-P[$SD<!#9g%D:!#9g1D;!#9g'D<!#9g<!s}$!#9g%D:!#9g$D=QD!$:k+D;!#9g~!#9g-!#9j%D!|p0!#9j$}!#8J%D>O!#9j9}!#9j+D?O2SD@!#9j:}!#9j-DA!#9j:}!#9j-DB!#9j%!&{S1fO!#3]$DCO2SDD!#3]1D!,Tf%DEO2SDF!#3]4DE!}K%G!#3]4D!,Tl%SDH!#9j4O!#5^/DI!#9j1O!s_%JO!#9j3O!#5^&DKO2SDL!u#3!%XB%DMO2SDN!u#6M!t@%O!u#6!%XH%SDP!#9j7O!#9j1DQ!#9j4O!{Q%RO2SD!&Ad0hQDR!u0&TO2SDU!u03T!u0&VO2SDW!u06V!tD%X!u06T!u0'Y!u05DR!u+1Z!#9j1!w2&!&Aa0h!s@&!u$&\O2SD]!u$3\!u$&^O2SD_!u$6^!t@%`!u$6\!vG%aO2SDb!#9m4BQ!{j%cO2SD!$xF5!tl'!#90+eO2SDfO3SDgQ!$cg'Dg!#O]'!s=$O2SDh!#:JC!sh%!t]'QDcQ!t+%!v%$jO3SDk!#9u2OO1QDc!#9u9!%EV2D!#a+8!u/'f0Q!ts%QD;!#9;0!so43!so@QDd!#NQ%!soD5!so=f0!sg@!#:m0D6!sQ3!#:m3D6!t%$6!#:m+D6!,'='!s=$!#:m:D!$::%D!&jh0D7!#:m1D6QD=!#:m/nnSDnQ!,'8+30<!#:m,n!#:m$31J!#:m02T!tD$!'L6%D!$;X&2S!#:H12T!#:H+!$;X=2S!#:H+2S!$;X$D!&ay+2T!#:E~!#:E1!#:H%E!}N0!#:H$~O!$;g?~!#:E,!$;g=~!#:B,!#:?:~!$;g4!#\u/3hf!'Xc%D!$;g4D!$;g%D!$;g7D!$;g9D!$;g;!'Xb;3}fPO!$;g7P!#5v'!$;g4D!$;g%D!$;g7D!$;g9D!$;g>PO!$;gAP!#6R$!$;g4D!$;g%D!$;g4D!$;g%D!$;g7D!$;g9D!$;g;D!$;g>!vf7!s=%!tn&!$;g4D!#LG%Dy!tn8y!tn:!#LA&Dz!#9R4CQDpO2SD{!u67!t]'!#9O+|!u=2ZQD{Q!s<$2O3SD}!#9d,}!,35'!s=$O2SD~O!#9d?!se%!t$&X!tL'D{!#9@8E0!#7^2!$:T8!tc'f0Q!tO%!so2Q!so5j!so@QDz!#9@%!soC!vC,aQDiO!$sX:!t#$f0!sw?g032XQ2?QDlO2!tR$bQDjO2g033[SE1!t0+6!w7$!'U,%9;!#HP$!$/l4Dj!$0'7Df!s=54XQDd!$/U7D!$5m8D`!s=9_!s=9!$6+8D[!s=9!$5m8D!$5m8DX!s=9W!s=9!$6+8DS!s=9!$5m8D!$5m8DO!s=9N!s=9!$6+8DJ!s=9!$5m8D!$5m8D!&}Y8DF!s=9!$5m6VQ3!&}Y6oQD!%^,6kQD!&~F53^QD@!tA9>!$6CY!s$,SE2!{K%!$6K2D!$$6$6!|5+!$>K%!|5%E2!tN$b!s\4b!s\+Do!$?N+O7!}?$0QD3O2QE1!#Z6'!t'%4!}:/C!w~7!%^^54XQD0!v58C}!s=9|!s=9!%^G8Cy!x=8Cw!s=9v!sk9u!s=9t!s=9s!s=9q!tA9o!s=9m!sk9l!s=9k!s=9j!s=9h!tA9f!s=9!$DP8C!#5x8Cc!s=9!#678C`!tA83!%gT6oQC^!s=6kQC!#6N53^QC!$ET8CZ!|{bSE3!{2%!|C43!|y04!#Q2$!{t'E3!{Q%!s\40!|y,<!|y09]QCAQ2mO2g034[SE4!#xc&!+?,%]!-`84!0&\$!+X^H5Dg035]Q3:!+VcAg036DQ1!$>O$f!sA%5i2@7!/~e%!s7$@SE5O3!ur%CL!~h/B!wL34XQC!$G,8C!#7Q8C!#7Q8C!%nA8CC!{-9!'6Z8C!#7:8C?!s=9!%no8C!%no8C;!tA9!%nX8C7!sk9!%nX8C!%nX8C!%nX8C2!tA90!s=8B~!sk8B!#778B!#778B!#778B!#778B!#776oQB!#7752kQB!#776^QB!#778Br!~Q`!yS%!}n3CA!}n+CX!#;i2CRQBCO2QE1!$>q%O6QCQfx!|,%BfQ3^!|,+A!u$7!#6r8B!#6D8Ba!s=9!$T[8B^!s=9]!sk9!#6D8B!$Tr8B!#F'8BX!tA9V!s=9T!sk9!$Tr8B!$Tr8B!#F'8BO!tA9M!s=9L!sk9!#4k8B!$Tr8B!#F'8B!+aj6VQ3!~L62oQB!#5A52kQB!'Du6^QBC!tA9A!{n^SE6!t%%!{o3BC!#;=-Bf!#;=$5}!{B%E6Q4X!,u1%QBp!|70!$b?+~O2O1g036`SE7QA~g037_SE8!$`p%O6QB7!sa08^Q1XQAbO2g038jSE9Q!${K%O6QB5fq!$^;%c!$^;,B!u{$A!#Fk3Ab!u7/Ac!$k;$5}!sY%2h!u4'A!#G0086QA0Q3n!tQ$9jSE:Q@~!,@U&!#=1cQ1pQ94!#=/AQ1YQ1z!tR$!#=,&!#<z&;!#<z&A1!uy+}!y&6A!#8P8@|!s=9!#7z8@z!s=9y!s=9x!s=9v!tA9t!s=9r!sk9q!s=9p!s=9o!s=9m!tA9k!s=9!#H38@i!s=9h!s=9g!s=9e!tA83!#?#6oQ@!#HJ52kQ@!#9+6^Q@!#9+8@_!#3'W!yb%!|i4!#F[+A>!#;k0bQ@!#f\$g03:kSE<Q!%U1,!zy%@Q!#Du&f|!w?7P!wV9!+qq8@!#7r8@!#7r8@!#7r8@H!tA9!$eO8@!'U;8@!#7D8@!$e88@A!s=9!'Ui8@=!s=9!&5P8@!&5P8@!--/8@9!s=9!&5g82!&4L8@!#F552kQ@!#F56^Q@!&5g8@1!zbV!yI%!z`3@!+v,'Q@]!#CM2?qQ?n!#X8$!%X0&!zW$?r!#6R'{!uq6?!#438?n!s=9!#U%8?!#U%8?i!w48?g!s=9!#Dv8?!#Tj8?!#Tj8?!#EL8?!#Tj8?!#E58?!#E58?!#E58?!#E58?!#E58?!#E583!#:y6oQ?!#EL6kQ?!#d:53^Q?!#Ec8?R!z@TSE=!xt%!zA3?n!#?f-?r!#5K'{QE=!yf%!sY4q!sY+?~!#V32?<Q2mO2QE4Q>nQ2mQ!#TG+?D!t'+z!uL7!#4H8?!#S%8?!#S%8?!#418?<!s=9!#418?!#418?!#418?8!s=96!tA94!s=9!#3r8?2!s=91!s=9!#cQ8>!&Br6VQ3!&C_6oQ>!#BD52kQ>!#BD6^Q>!#BD8>w!z`R!wk%!z$4<!z$,P!#I48>aO2O1QE7Q>aQE8!&MN%O6Q>k!#I&5>EO2Q!#H}$>D!sM%ifk!&Jh%F!&Jh,>q!u=$E!&E%3E!|=/>F!#H}'!sY$!#H}+>T!#H}2=hQ3nO2QE:Q=gQ3nQ!#GL+=i!tH+w!vk6=!#d`8=!#B}8=!#6F8=!#6F8=!#Bf8=!#sZ8=!#6]8=\!s=9!#6F8=!#6F8=!#sZ8=!#sZ8=!#Tl82!#Zg8=!#6F52kQ=!#U'6^Q=!#U'8=P!{:L!w|%!yR3=h!yR+=w!#Ef2=!&rz$QE<!'?b&!y2&@!#63'v!w&7!#Bh8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8=!#5/8<!#5/82x!xs8<!#5/8<!#5/8<!#5/8<!#5/J!wc%!xq4?!xq,N!#Cw2<cQ<`!#Cw$!'?3&!xq$<d!~}+u!ue6<!~O9<!}y9<^!s=9!#AX8<!#~U8<Y!s=9!}b9<!#~>8<V!s=9U!s=9!#~U82y!xZ9Q!xZ9P!xZ9!#~l8<M!xZHSE>!w6%!x[3<`!#8z-<d!~#+uQE>!x$%!sY4c!sY+<u!#B92<4!#B9'!'pQ%!#B=/<<!t/+t!uD7!~q9<!~C9<!#l}8<5!xg9!~Z9<!~Z9<!~Z9<!~Z9<!~Z9;!~Z:z!x~8;!~Z9;!~Z9;!~Z9;!~ZG!v,%!xF44!xF,K!#@W8;`!#@W&;`QE8!+-}%O6Q;m!#@W5;D!#@W';C!sM%kfe!xw%;E!#36'rQ;r!u1$D!t`3;D!z[/;E!#@W'!sY$!#@W+;V!#@W2:m!#@W':l!#@W0:n!tH+q!v_6:!#]q8:!$538:!#]Z8:!#]Z8:!#]Z8:f!s=9d!yT9!s=7oQ:b!yT8:!#Ar6^Q:!#6w8:^!yT@!v>%!wl3:m!wl+;1!#>q2:J!#>q'!+y%,!wP&K!~k+p!vz7!$4I8:!#{H8:!#{H8:!#{H8:!#\g8:!&jz82g!w99@!w99?!w99!#{_8:<!w9>!u}%!w74J!w7+:\!#=729vQ9r!#=7$!+tt&!w3$9w!{]+o!uY69!$1N89!#gk89!#gT89!#gT89!|a92!,UA6oQ9!#gk6kQ9!#gk6^Q9!}799g!vt<SE?!uP%!vu39r!#3t-9w!z[+oQE?!vB%!sY4v!wP,:!#;Q22@!#;Q&f:!#;L09P!t&+n!u37!#>%89!#ev89!#ev89!,Y?82!$2W89H!w;9G!w;9!|z99D!w;:!tG%!v[32@!v[+9e!#9f88l!#9f&8lQE8!,cm%O6Q8{!#9f58M!#9f'8L!sM%yf_!w9%8N!{e+lQ9!t}$8M!t`38M!xp/8N!#9f'!sY$!#9f+8d!#9f27u!#9f'7t!#9f07v!tH+k!vS67u!wn87!$:j6oQ7p!wn87!}/7^Q7!#d~87l!wn4!tX%!v-37u!v-+8@!#8$27M!#8$&!-Xp%!ue&N!{B+j!uN7M!uN9J!uN9I!uN9!$E]87F!uN2!t?%!uL4!xT,7j!uL0!$M\3!-mb$7`!-PO58O3eQ7;Q6sQ7_!#6n$!-QD%6Q7]fb!v+%!sg$!yZ%i!um66!#J86kQ6!#736^Q6!$A[86s!um0SE@Q2V!zi'!tR%!z?'iQE@!sY%!v336s!v3,D!}C96Z!}C'6Zg03;lSEAQ6Y!}H&6k!s\:<!s\+<QEAQ6;!sW'O!sW95W!sW'5WQEAQ5V!sW&5n!sW:i!sW+iQEAf_!sV'!$%G04cQ4gQ4}!$SN%4aQ!%c5$1<f0Q3!%3v+1v!sE%O2Q4fQ9;fd!{,64!+Ht6VQ4!$2o84!#Qo54XQ4!#\S84!#Q&84!#k-84!#[O84!$1=84!$Ol84!#ws84!|v94!#8M84!#B284!$>T84>!s=9!#Oh84!#[D84!#Oh84!$=P84!$=983~!s=9!$'P83!#A_83!$KY83!#u?83!$%_83!$J>6oQ3!#Ih6kQ3!$$D83!#IQ83[!$4I]!s$'SEB!{d%!#3E24a!#3E'4cQ4iQ4|!%A+'fd!012$E!sP$!}$+!+nq'SED!sR&3RQE!'_V$<Q3RO2QECf[O6Q4hQ5}fdQEBQ2\!#50&4cQ4kQ4{!t60_O2SEE!t60R!t6,F!t6'SQEF!t6'SO2QEEfZO6Q4j!t6,_!t6/mQ4z!t60bO2SEG!t60S!t6,H!t6'TQEH!t6'TO2QEGfYO6Q4l!t6,b!t6/oQ4y!sb&5H!t+0T!t+,I!t+'JQEI!t+'JO2Q!0%B$Q4n!t+,e!t+/qQ4x!u<0hO2SEJ!t6/1!&V-'SEK!sR'XQE!+C?$<Q1XO2QEJfWO6Q4p!t6,h!t6/sQ4w!tr'b!u<0U!#6d13bO2Q4r!#6d$EB!{<%!yr33b!yr0uQ4v!t+'d!t+0V!t+3dO2Q4t!t+,oQ3d!t+4d!t+'g03=CSEL!06[%`!{P&!s7+^!#80$!s7,[!#8&$!s7,W!#7|$!s7,UQ3YQ4V!s7,S!s7$T!s7,P!s7$R!s7,M!s7$O!s7,K!#7^$!s7,I!#7X$!s7,G!sY$H!s7,E!s7$F!s7,B!s7$D!s7,?!s7$A!s7,!#7:%!s7,:!#74$!s7,8!sY$9!s7,6!s7$7!s7,3!s7$5!s7,0!s7$2!s7+!0FI$3~!s7,w!#6h$!s7,tQ3YQ3v!s7,r!s7$s!s7,l!s7$q!s7,g!s7$k!s7,e!#6J$!s7,c!xi&!s7+a!z$&!s7+\!#68$!s7'fd!sz$[g03>I!s8$O2g03?PSE!wf$2uQ1yO3SENO7QEMQ3^!s9'!s6%2k!s62o!s62V!si,OO7Q!sn%!s'2O!s'+!sDsMQ4X!t_/O!s'/O4!s$5i2A2y!$A6$Ai2B3Hv!|x%Bi2C4Hbs!s4%Cf1f0O2n21!%#@$1012!%#I%!sF$<i2D3!sS'D!sS%i2E1xn201!sX,12E000i2F1e!t@$Fi2G3Hv!-0X$Gi2H4Hbs!s4%H!t@EI3!sS'I!sS'!t;5!t6'J3Hv!06:$Ji2K4Hbs!s4%K!t6EL3!sS'L!t6EM3Hv!s`%Mi2N4Hbs!s4%N!t6EO3!sS'O!t6EP4Ha2!sT%Pi2Q2Ha!s2$Qi2R3R1!s?%Ri2S3R1!u2%Si2T3R15!s3$Ti2U3R16!s3$Ui2V3R17!s3$Vi2W2R!sL%Wi2X3R1!0mI$Xi2Y1!t3%Yi2Z2x!s=%Zi2[2!1YV%[i2\2!1^V%\i2]2!1^p%]i2^2x!tb%^i2_4reg!1V'$_o").
Qed.

  Lemma lc2 : forall regs (y1 x2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y1 -> getr regs 17 = Z_to_bv 64 x2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 28 = Z_to_bv 64 (sx32 (WD (a + 8))) -> getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x33c)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x3a4)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y1) (Z.lxor x2 (sx32 (WD (a + 8)))))
      /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 29 = Z_to_bv 64 (sx32 (WD (a + 12)))
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y1 x2 x3 x4 a R14 R17 R16 R15 R11 R10 R28 R29.
    eexists. split.
    - mw1_step y1 F_1dcd0 D_1dcd0 F_1dcd4 D_1dcd4 F_1dcd8 D_1dcd8 F_1dcdc D_1dcdc F_1dce0 D_1dce0 F_1dce4 D_1dce4.
      mw1_step (mw1 y1) F_1dce8 D_1dce8 F_1dcec D_1dcec F_1dcf0 D_1dcf0 F_1dcf4 D_1dcf4 F_1dcf8 D_1dcf8 F_1dcfc D_1dcfc.
      mw1_step (mw1 (mw1 y1)) F_1dd00 D_1dd00 F_1dd04 D_1dd04 F_1dd08 D_1dd08 F_1dd0c D_1dd0c F_1dd10 D_1dd10 F_1dd14 D_1dd14.
      change (mw1 (mw1 (mw1 y1))) with (mw3 y1).
      stepz F_1dd18 D_1dd18. stepz F_1dd1c D_1dd1c. stepz F_1dd20 D_1dd20.
      lw_ctab F_1dd24 D_1dd24 (Z.land (mw3 y1) 255).
      stepz F_1dd28 D_1dd28.
      stepz F_1dd2c D_1dd2c.
      stepz F_1dd30 D_1dd30.
      stepz F_1dd34 D_1dd34.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y1) 255))) (Z.lxor (Z.lxor x2 (sx32 (WD (a + 8)))) (Z.shiftr (mw3 y1 mod two32) 8)))
        with (mw4 (mw3 y1) (Z.lxor x2 (sx32 (WD (a + 8))))).
      apply mst_refl.
    - post.
  Qed.

  Lemma lc3 : forall regs (y2 x3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y2 -> getr regs 16 = Z_to_bv 64 x3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 29 = Z_to_bv 64 (sx32 (WD (a + 12))) ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x3a4)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x40c)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y2) (Z.lxor x3 (sx32 (WD (a + 12)))))
      /\ getr r 15 = Z_to_bv 64 x4
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y2 x3 x4 a R14 R16 R15 R11 R10 R29.
    eexists. split.
    - mw1_step y2 F_1dd38 D_1dd38 F_1dd3c D_1dd3c F_1dd40 D_1dd40 F_1dd44 D_1dd44 F_1dd48 D_1dd48 F_1dd4c D_1dd4c.
      mw1_step (mw1 y2) F_1dd50 D_1dd50 F_1dd54 D_1dd54 F_1dd58 D_1dd58 F_1dd5c D_1dd5c F_1dd60 D_1dd60 F_1dd64 D_1dd64.
      mw1_step (mw1 (mw1 y2)) F_1dd68 D_1dd68 F_1dd6c D_1dd6c F_1dd70 D_1dd70 F_1dd74 D_1dd74 F_1dd78 D_1dd78 F_1dd7c D_1dd7c.
      change (mw1 (mw1 (mw1 y2))) with (mw3 y2).
      stepz F_1dd80 D_1dd80. stepz F_1dd84 D_1dd84. stepz F_1dd88 D_1dd88.
      lw_ctab F_1dd8c D_1dd8c (Z.land (mw3 y2) 255).
      stepz F_1dd90 D_1dd90.
      stepz F_1dd94 D_1dd94.
      stepz F_1dd98 D_1dd98.
      stepz F_1dd9c D_1dd9c.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y2) 255))) (Z.lxor (Z.lxor x3 (sx32 (WD (a + 12)))) (Z.shiftr (mw3 y2 mod two32) 8)))
        with (mw4 (mw3 y2) (Z.lxor x3 (sx32 (WD (a + 12))))).
      apply mst_refl.
    - post.
  Qed.

  Lemma lc4 : forall regs (y3 x4 a : Z),
    getr regs 14 = Z_to_bv 64 y3 ->
    getr regs 15 = Z_to_bv 64 x4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x40c)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x478)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mw4 (mw3 y3) (Z.lxor x4 (sx32 (WD (a + 16)))))
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 10 = Z_to_bv 64 CTAB
      /\ lkeeps KBC2 regs r.
  Proof.
    intros regs y3 x4 a R14 R15 R11 R10 Ha Ha20.
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    eexists. split.
    - mw1_step y3 F_1dda0 D_1dda0 F_1dda4 D_1dda4 F_1dda8 D_1dda8 F_1ddac D_1ddac F_1ddb0 D_1ddb0 F_1ddb4 D_1ddb4.
      mw1_step (mw1 y3) F_1ddb8 D_1ddb8 F_1ddbc D_1ddbc F_1ddc0 D_1ddc0 F_1ddc4 D_1ddc4 F_1ddc8 D_1ddc8 F_1ddcc D_1ddcc.
      stepz F_1ddd0 D_1ddd0. stepz F_1ddd4 D_1ddd4. stepz F_1ddd8 D_1ddd8.
      lw_ctab F_1dddc D_1dddc (Z.land (mw1 (mw1 y3)) 255).
      lw_pl F_1dde0 D_1dde0 Hbs4 Hv4.
      stepz F_1dde4 D_1dde4. stepz F_1dde8 D_1dde8.
      change (Z.lxor (Z.shiftr (mw1 (mw1 y3) mod two32) 8) (sx32 (ctab (Z.land (mw1 (mw1 y3)) 255)))) with (mw3 y3).
      stepz F_1ddec D_1ddec. stepz F_1ddf0 D_1ddf0. stepz F_1ddf4 D_1ddf4.
      lw_ctab F_1ddf8 D_1ddf8 (Z.land (mw3 y3) 255).
      stepz F_1ddfc D_1ddfc.
      stepz F_1de00 D_1de00.
      stepz F_1de04 D_1de04.
      stepz F_1de08 D_1de08.
      change (Z.lxor (sx32 (ctab (Z.land (mw3 y3) 255))) (Z.lxor (Z.lxor x4 (sx32 (WD (a + 16)))) (Z.shiftr (mw3 y3 mod two32) 8)))
        with (mw4 (mw3 y3) (Z.lxor x4 (sx32 (WD (a + 16))))).
      apply mst_refl.
    - post.
  Qed.

  Lemma lc5 : forall regs (y4 a n q : Z),
    getr regs 14 = Z_to_bv 64 y4 -> getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 q ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x478)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x4e0)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mwf (mw3 y4))
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q + n)
      /\ lkeeps KBC regs r.
  Proof.
    intros regs y4 a n q R14 R11 R10 R12 R13.
    eexists. split.
    - mw1_step y4 F_1de0c D_1de0c F_1de10 D_1de10 F_1de14 D_1de14 F_1de18 D_1de18 F_1de1c D_1de1c F_1de20 D_1de20.
      mw1_step (mw1 y4) F_1de24 D_1de24 F_1de28 D_1de28 F_1de2c D_1de2c F_1de30 D_1de30 F_1de34 D_1de34 F_1de38 D_1de38.
      mw1_step (mw1 (mw1 y4)) F_1de3c D_1de3c F_1de40 D_1de40 F_1de44 D_1de44 F_1de48 D_1de48 F_1de4c D_1de4c F_1de50 D_1de50.
      change (mw1 (mw1 (mw1 y4))) with (mw3 y4).
      stepz F_1de54 D_1de54. stepz F_1de58 D_1de58. stepz F_1de5c D_1de5c.
      lwu_ctab F_1de60 D_1de60 (Z.land (mw3 y4) 255).
      stepz F_1de64 D_1de64.
      stepz F_1de68 D_1de68.
      stepz F_1de6c D_1de6c.
      change (Z.lxor (Z.shiftr (mw3 y4 mod two32) 8) (ctab (Z.land (mw3 y4) 255))) with (mwf (mw3 y4)).
      stepz F_1de70 D_1de70.
      apply mst_refl.
    - post.
  Qed.

  Lemma last_run : forall regs (x : lanes) (a n q : Z),
    (let '(x0, x1, x2, x3, x4) := x in
     getr regs 14 = Z_to_bv 64 x0 /\ getr regs 5 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
     /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4) ->
    getr regs 11 = Z_to_bv 64 a -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 q ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x2c0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x4e0)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (mlastx BA x a)
      /\ getr r 11 = Z_to_bv 64 (a + 20) /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 12 = Z_to_bv 64 (q + n)
      /\ lkeeps KBC regs r.
  Proof.
    intros regs [[[[x0 x1] x2] x3] x4] a n q (R14 & R5 & R17 & R16 & R15) R11 R10 R12 R13 Ha Ha20.
    destruct (lc1 regs x0 x1 x2 x3 x4 a R14 R5 R17 R16 R15 R11 R10 Ha Ha20) as (r1 & M1 & S14 & S17 & S16 & S15 & S11 & S10 & S28 & S29 & K1).
    destruct (lc2 r1 _ x2 x3 x4 a S14 S17 S16 S15 S11 S10 S28 S29) as (r2 & M2 & T14 & T16 & T15 & T11 & T10 & T29 & K2).
    destruct (lc3 r2 _ x3 x4 a T14 T16 T15 T11 T10 T29) as (r3 & M3 & U14 & U15 & U11 & U10 & K3).
    destruct (lc4 r3 _ x4 a U14 U15 U11 U10 Ha Ha20) as (r4 & M4 & V14 & V11 & V10 & K4).
    assert (K14 : lkeeps KBC2 regs r4).
    { eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4]. }
    assert (V12 : getr r4 12 = Z_to_bv 64 n) by (rewrite (K14 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R12).
    assert (V13 : getr r4 13 = Z_to_bv 64 q) by (rewrite (K14 13%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R13).
    destruct (lc5 r4 _ a n q V14 V11 V10 V12 V13) as (r5 & M5 & W14 & W11 & W10 & W12 & K5).
    exists r5. split; [|split; [|split; [|split; [|split]]]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
      eapply msteps_trans; [exact M4 | exact M5].
    - rewrite W14. reflexivity.
    - exact W11.
    - exact W10.
    - exact W12.
    - eapply lkeeps_trans; [apply KBC2_KBC; exact K14 | exact K5].
  Qed.
End CRCC.
End FXG.

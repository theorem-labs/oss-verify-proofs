(* mmap-port CkW_adlc (CK_P): checksum_fuzzer's S0Fuzz_adlc moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Ck Require Import CkWBase CkWCode CkWIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkW_adlc () := KReplay.lz_vm "#%MyC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01C!t'@4BvWf!sIA7Z_to_bv!ux83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tI!uL=0!uh29Datatypes4list01I4!s~&9micromega:ZM!s1';!t;%!ws$!xI4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_soundK!~w;1!wT=bool!{&?!sF$1!tZA=!tZ0C!zD<4findC9!#4RT3cks8CkTables6AMAGIC!uc:x01I!#5\U6CatSim6msteps00C:!sjU5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!#7Y`mkstC<!shU4D17b2DP2Ck8CkW_adlc3FXG2q!#6?<3add!t:o3hi1!svr2!svplo!tnqlo2!x\W<RefMemcpyLib8keeps_c!yNa6regupd!xY<6shiftr!sF=modulo!sF<4lan!t+=3div!sC=mulK!#=u;1K!~:e2!#5c;6option!#5e=!sH'!x7X7WalkTac>step_blt_ft_pcC;!yz`7CkWCode7W_1d600!sukF!su%!#8hA2!t=kD!u4&!xi78eq_ind_r!{[`5c_l!#6nX5FuzzZ>z!sg$_0_false!#Bi?2!#@ME8!#?zD!y}YSeqExec9getr_zero!#Jm=N00!#HA@;bv_unsigned!sPA5bv_eq!#4F`v_addi!#OAH6!t>$b!t?`7v_auipc!#5`Al!upA9bv_!v@&!t[_:!~v$!t^%!~rp4!~rq4!wf;?!s<2>!wv$!sE+8is_ecall!#3:p4!#3:76!#3:$!#OY?3!#3V`v_lui!si`8!x`$lui!x^q8!x^q8!wvq8!ucqc!ucqc!ucqc!#4Mbsrliw!#3]e!sn%!w@o1!#?Qp!sumD!suq!uc%!#6Bp!sumD!suq!uc%!#3Gp1!#3Gp18!|ba!#6r$d!vPq!#3=fBase7amag_bs!wGq!#5'p1!#5'`3rdn!#Jt;3nat!#gk3!sE21!#N]C1!wTkrd_amag!#JS\7z!#FQ%!#P>]@getr_!#Ta$s_hit!#h@A!#R?<4prod!#O:>!sF$!v\k9!{2&_v!#BFbadd!#BFead!~Sq2!#;Gp2!#;Gp20!#M0cdd!#?ag!sn%!w@p!#<|p2!#<|p24!#36\4sx32!#^[<sub!|Zdn!|Zhn!|Zr!#?Yp2!#?Yp2!#Kzp2!#Kzp2!#=up2!#V|p3!#5|p3!#5|p3!#JEp3!#4Gp3!#4Gp3!#JEp3!}jq3!}jq3!#JEav_mulhu!#;Fe!sn%!w@p!#3Gp3!#3Gp3cC3!#d]$7tactics<f_equal_help!#`=;sym!#<#\8z!ww&!#s$e1!#H|^A!#H|/mis!#n1]6z!#Fz[!sg-n!sg^<!#L-%w_!#?aY!tV,!#d[Y!xM,!#]Y$!yT75proj!#p;XFuzzLib6lkeep!wqX!#}6/<callee_sav!#l|X!t_'?!#~#&_!th]!sr':!si%_up!ta`;!sm&refl!vGd?not_in_regs_dec!$&Hn5q0_le!sxo8tq_rang!s{p2tq!trpq!trwq!trp9prA!tsvpr!vgq2!vgw!$3co8pr!tru9s2m!s|u3s2m!ttplo1!urvlo!xdv9hi!tzwhi!tzwre!xlwre!xlp2S!$<Co2S!}Mp4NEGB!#Z]<po!#_6`5v_!#[Hb!#Z]$sub!#KWo4!#U;p4!#U;p4!#d9`6!#EQ$!sj`9!#|s'!w>q!#Vnp4!#Vnp4!#d7]7!#Ig%K!$PH?!$XL/2!$SAC5Psatz06!sOK2!tLN1!$=g?3!$=gE3!$=gD!#Z_p4!#Z_p4!#Z_p4!#eKp4!#Y&p4!#Y&p4c!#4Qcl!#4Qhl!#4Qq5!#8ip5!#8ip5!#f~p5!#76p5!#76p54!y7fadd!y7r!#44p5!#44p5!#44p5!#44p5!#44p5!#rYp6!~Yq6!~Yq60!#HZbmul!#HZemul!w<q!#42p6!#42p6!#@Qp6!#3Cp6!#3Cp6!#3Cp6!#3Cp6!#3Cp6!#3Cp7!#3Cp7!#3Cp7!#>vp7!}jq7!}jq7!}jq7!}jq7!}jq7!$e-E5!v-q!~5q7!~5q7!#K`dubw!#K`fub!$>Dp8!#3hp8!#3hp80!#Y3\:sx32_small!sk]<mod!sj%_32!w?q!#5Dp8!#5Dp8!#5Dp8!#5Dp8!#5Dp8!#@0p8!#4yp8!#4yp8!#@0p9!#3Fp9!#3Fp9!#@0p9!}jq9!}jq9!#h8]8z!$Qa]!si%;!si&!$5;`9zv_zext32!#jUa!#a@Y!sh-!#=HY!$7S+!#RyY!sg,sub".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : FPState}.

Definition NEGB : Z := 18446744073709486095.
Definition NEG2B : Z := 18446744073709420574.
Definition NEGB16 : Z := 18446744069415567360.

Section PURE.
  Variables (adler1 adler2 len2 : Z).

  Definition lo1 : Z := Z.land adler1 65535.
  Definition lo2 : Z := Z.land adler2 65535.
  Definition hi1 : Z := Z.shiftr (adler1 mod two32) 16.
  Definition hi2 : Z := Z.shiftr (adler2 mod two32) 16.
  Definition q0 : Z := len2 * AMAGIC / two64.
  Definition tq : Z := Z.shiftr (len2 - q0) 1 + q0.
  Definition qq : Z := Z.shiftr tq 15.
  Definition rem : Z := len2 - qq * 65521.
  Definition pr : Z := rem * lo1.
  Definition q2 : Z := Z.shiftr (pr * 2147975281) 47.
  Definition s2m : Z := pr - q2 * 65521.
  Definition S1 : Z := lo1 + lo2 + 65535 - 15.
  Definition S2 : Z := hi1 + hi2 + 65535 - rem + s2m - 14.
  Definition c1 : Z := if 65520 <? S1 then S1 - 65521 else S1.
  Definition f1 : Z := if 65520 <? c1 then c1 - 65521 else c1.
  Definition c2 : Z := if 131041 <? S2 then S2 - 131042 else S2.
  Definition f2 : Z := if 65520 <? c2 then c2 - 65521 else c2.
  Definition adlc_val : Z := Z.lor (f2 * 2 ^ 16) f1.

  Lemma lo1_range : 0 <= lo1 <= 65535.  Proof. unfold lo1. apply land_range. lia. Qed.
  Lemma lo2_range : 0 <= lo2 <= 65535.  Proof. unfold lo2. apply land_range. lia. Qed.
  Lemma hi1_range : 0 <= hi1 < 65536.
  Proof.
    unfold hi1. pose proof (mod32_range adler1).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.
  Lemma hi2_range : 0 <= hi2 < 65536.
  Proof.
    unfold hi2. pose proof (mod32_range adler2).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.

  Section HYPS.
  Hypothesis Ha1 : 0 <= adler1 < two64.
  Hypothesis Hn : 0 <= len2 < 9223372036854775808.

  Lemma qq_val : qq = len2 / BASE.
  Proof.
    clear Ha1. unfold qq, tq, q0. change two64 with (2 ^ 64). apply adler_magic_div. lia.
  Qed.

  Lemma rem_val : rem = len2 mod BASE.
  Proof. clear Ha1. unfold rem. rewrite qq_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma rem_range : 0 <= rem < 65521.
  Proof. clear Ha1. rewrite rem_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  Lemma pr_range : 0 <= pr < 65521 * 65536.
  Proof. unfold pr. pose proof rem_range. pose proof lo1_range. clear Ha1 Hn. nia. Qed.

  Lemma q2_val : q2 = pr / BASE.
  Proof. unfold q2. change 2147975281 with AMAGIC2. apply adler_magic2_div. pose proof pr_range. lia. Qed.

  Lemma s2m_val : s2m = pr mod BASE.
  Proof. unfold s2m. rewrite q2_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma s2m_range : 0 <= s2m < 65521.
  Proof. rewrite s2m_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  Lemma q0_le : 0 <= q0 <= len2.
  Proof.
    clear Ha1. unfold q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma tq_range : 0 <= tq < two64.
  Proof.
    clear Ha1. unfold tq, q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma qq_range : 0 <= qq <= len2 /\ 0 <= qq * 65521 <= len2.
  Proof.
    clear Ha1. rewrite qq_val. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R. unfold BASE in *. lia.
  Qed.
  Lemma prA_range : 0 <= pr * 2147975281 < two64.
  Proof. pose proof pr_range. clear Ha1 Hn. nia. Qed.
  Lemma q2_range : 0 <= q2 * 65521 <= pr.
  Proof.
    rewrite q2_val. pose proof pr_range. unfold BASE.
    split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia | lia] |].
    rewrite Z.mul_comm. apply Z.mul_div_le. lia.
  Qed.

  Lemma hi_land : forall a, 0 <= a -> Z.shiftr (a mod two32) 16 = Z.land (Z.shiftr a 16) 65535.
  Proof.
    intros a Ha. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    rewrite !Z.shiftr_div_pow2 by lia. change two32 with (2 ^ 16 * 2 ^ 16).
    rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (a mod 2 ^ 16)) by (apply Z.mod_pos_bound; lia). lia.
  Qed.

  Lemma csub_if : forall x, csub x = (if 65520 <? x then x - 65521 else x).
  Proof. intros x. unfold csub, BASE. destruct (Z.leb_spec 65521 x), (Z.ltb_spec 65520 x); lia. Qed.

  Lemma csub2_if : forall x, (if 2 * BASE <=? x then x - 2 * BASE else x) = (if 131041 <? x then x - 131042 else x).
  Proof. intros x. unfold BASE. destruct (Z.leb_spec (2 * 65521) x), (Z.ltb_spec 131041 x); lia. Qed.

  Theorem adlc_val_model : 0 <= adler2 -> adlc_val = adler32_combine_model adler1 adler2 len2.
  Proof.
    intros Ha2.
    unfold adler32_combine_model.
    destruct (Z.ltb_spec len2 0); [lia|].
    cbv zeta. rewrite <- rem_val.
    rewrite <- (hi_land adler1), <- (hi_land adler2) by lia.
    change (Z.land adler1 65535) with lo1. change (Z.land adler2 65535) with lo2.
    change (Z.shiftr (adler1 mod two32) 16) with hi1. change (Z.shiftr (adler2 mod two32) 16) with hi2.
    change (rem * lo1) with pr. rewrite <- s2m_val.
    rewrite !csub_if, csub2_if.
    unfold adlc_val, adler_comb, f1, c1, f2, c2, S1, S2.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm. unfold BASE.
    replace (lo1 + (lo2 + 65521 - 1)) with (lo1 + lo2 + 65535 - 15) by lia.
    replace (s2m + (hi1 + hi2 + 65521 - rem)) with (hi1 + hi2 + 65535 - rem + s2m - 14) by lia.
    reflexivity.
  Qed.
  End HYPS.
End PURE.

Lemma zv_add_wrap : forall X L k, (L + k) mod two64 = 0 -> Z_to_bv 64 (X + L) = Z_to_bv 64 (X - k).
Proof.
  intros X L k H. apply zv_eq. replace (X + L) with ((X - k) + (L + k)) by lia.
  rewrite Z.add_mod, H, Z.add_0_r, Z.mod_mod by lia. reflexivity.
Qed.

Lemma csel_lemma : forall C (c : bool) L k, (L + k) mod two64 = 0 ->
  Z_to_bv 64 (C + Z.land (0 - (if c then 1 else 0)) L) = Z_to_bv 64 (if c then C - k else C).
Proof.
  intros C c L k H. destruct c.
  - change (0 - 1) with (-1). rewrite Z.land_m1_l. apply zv_add_wrap. exact H.
  - change (0 - 0) with 0. rewrite Z.land_0_l, Z.add_0_r. reflexivity.
Qed.

Section ADLC.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | solve_cs ].

  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  Ltac addr_fold := match goal with |- rdn _ _ (Z_to_bv 64 ?e) _ = _ => let v := eval cbv in e in change e with v end.

  Lemma adlc_A : forall regs (a1 a2 n : Z),
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 n ->
    0 <= a1 < two64 -> 0 <= a2 < two64 -> 0 <= n < 9223372036854775808 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_combine + 0x0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_combine + 0x40)%Z)) : word) m rom)
      /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 10 = Z_to_bv 64 (q0 n)
      /\ getr r 14 = Z_to_bv 64 65536
      /\ getr r 15 = Z_to_bv 64 268496896
      /\ getr r 16 = Z_to_bv 64 (hi1 a1 + hi2 a2 + 65535)
      /\ getr r 17 = Z_to_bv 64 (lo1 a1 + lo2 a2 + 65535)
      /\ getr r 5 = Z_to_bv 64 18446744073709486080
      /\ getr r 6 = Z_to_bv 64 (lo1 a1)
      /\ getr r 1 = getr regs 1
      /\ keeps_cs regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_CkW_adlc ()) [] "#&UEp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005FS1AQ!tC$5iS1B!t1$!tV$CO1S1Dg006GS1Eg006cS1FQ15Q1DO2dO3S1GO2g007FS1HQ1;f2O2S1IO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~&JO1S1KQ1EQ!st&K!st&LO2Q!se15!se-!us%1!uv+MO1S1NO1S1O!sr-O!sr&P!sr&g007lS1Qg008GS1Rg008cS1Sf5O2S1Tg009AS1Uf!t2/!s%~!s%p:O1!s$,S1V!s1,W!s@/!s$7S1X!sIC!s$AS1Y!s,%ZO!xd$[Q1[Q1QQ1TQ!vl+YO1S1\O2O2Q!yV$9]S1]g00:9S1^g00:YS1_O1g00;ES1`Q!s3'eS1aQ1>!s3$<CS1b!s3+aS1cg00=ES1d!s;'>0S1eg00>OS1fQ1fg00>oS1gg00?OS1hQ!sQ&Q1eQ!sG$Q!sB$@3S1i!{~%@^S1j!|4$SO2S1kg00AAS1lQ!s<&!zz%!z;%1!wC'1!s5-1!w[-1!s%42!s\1!sn22!sh4!t'2!s%8!sG+!{s&mO1S1nO1S1oO1!s$~!t;$pO2S1qO4g00AhS1rO7Q!w,9Q!w$$Q1qg00BHS1s!vp'ZO2S1tO4Q1rO7O7g00Bo!sg,gO2S1ug00CQf0f2g00DCS1vg00D]S1wg00E=S1xO2S1yQ1?Q!s9%]f0f!z%$xO3dg00FI!xA%f1O3O4S1zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!{4$RQ1SQ1pO2Q1UQ1p!u0$O2f0i237__arith!sT$3i247liafas!se%4!se+g00FhS1{!sj&{!sj&S1|eQ1|g00H0Q1=!s%$Qg00HJS1}g00INS1~g00K7S20p,2fxf;Q1AQ1;!#4XH!yS+mO1S2!x0122O1S23O1S24O1S25O1S26!sE'Q1EO3S27p,1mp,3romO5Q!tR'0!tR@1Q22!yF428!sx&9!sx/S2:O3!vC$!#8;&0!#8;&O!sV&;O2Q!#9O$8O2S2<!sV;D!sV&=!sV'g00L9S2>f8O1O2!s];BQ2!tm$?!se&@!se'!uS$WO1S2AO2S2B!sg=!}%$2C!sg&D!sg02!s%F!#3,-!#7e+2E!vb3!s$-2S2F!t_>9O1S2G!t_&H!v/-MHS2IQ2Ig00MeS2Jf:O1g00O5S2Kf9O1O2!#5?&!s%Dn!tc3S2L!s1,MO1S2NO2!w??11Q18O1S2OO1S2P!t}&Q!v^+!tx'PES2R!tx&QUS2S!tx&!t-D!{=$T!s~&U!w^T!wj;!s%v2MO1!s$~!s$%2S2V!vL>!wy$W!vL&X!wL,!wA$!w-@3!#35'YO2Q1@f;Q2YO2S2ZO3g00ReS2[f;f0!wu$!s$4i251rpB0125g00SoS2\Q!s%Lf:!yf1!u;$]O1S2^!ta&_!xd4!#<@?2O!v`=S2`O2S2aO3S2bQ2@Q2BO3S2cQ2DQ2FO3S2dQ2H!|{+U3S2eg00USS2ff9!tP$XO1S2gO2Q2GO2S2hO2S2iO3S2jQ2Q!w8'eQ2ff8Q!sN-kO2S2lO3S2mQ2UQ2VO3S2nQ!uS,{O2S2oO3S2p!tQ+!|O$hQ!sc%qO2S2rO3S2s!t8-NO2S2tO3S2uQ2X!u0+V3S2vf9!sF&wO2S2xO3S2yQ2=!sa'vf8!sF&zO2S2{O3S2|!tJ1q!}Y&S2}O3S2~!sd-IQ2wQ!s`$30O2S31O3S32!th-IQ30!se'33O3S34!se+g00VQS35g00VnS36f7!uw$!#<B&37O3S38g00WKS39Q1}Q1~!#:Z':Q!#:s0S3:!sB'Q38Q!#:>13;!{^1!sI$;O2S3<!tZ%f7O2S3=O3S3>!sO4=O2S3?!uI'>f7!|W5!sN$@O2S3!ye&3A!sE4DO2S3B!yy%3C!sE4HO2S3D!vx-IQ2Jf9O1Q2K!#;C$!#6%7!sb$QO2S3E!sb1R!sb%S!sbCUO2S3F!zK%3G!sE4XO2S3!x}+!s{$!sm8YO2S3IQ1@f:!s3&JO3S3KQ2[f:Q38O2S3LO2S3M!#3@2S3Ng00WfS3OQ1~Q!x7,!~t&!~S1!#@j+S3P!#P;&;Q3P!#P;$3Q!#@y/3;Q1vg00XjS3RQ1<O1S3Sg00YLS3T!s6$O2S3Ug00Yn!yS%1~!yr2g00[9Q1P!#4P&S!#QX,S!tC&V!sC$0Q2]O1S3W!#4T3CO1S3!#Nd'S3Y!sj&3WQ3Y!sj$Q3Qg00\HQ1v!#G&$]WS3ZO2S3[g00^7g00_FS3\!w8$!#33$SO2S3]!s7$!#G^%_dS3^!#7`%;O2f0O2Q3ZO3i261bpB0126Q!si%3=!s^+Q3^f0Q3]!sR&!sM%g00`gf7!tu$]Q1>Q1^Q1_O1Q!#OA+b0Q1>f!v^$_Q!#O>+bNS3`!#J_8c!s=9!#K5?kQ1lg00c2!s4$3O2S3a!#K2%S3b!scA3aQ!#Km+\O2!#Kj'S3cQ3TQ1fO1Q3cO8Q1uQ1z!#Jj$!#J^$!#JU$i274__x1!v2$7!sm$!#J#%f0O2S3dQ1Uf0!t&%2S3e!sE,!v5$fQ1Uf1!sE&pB1000pB1127f0f9f3O2!#K5&8;!#K5%_de!#L/$8!#<p$:!#4T%gf4O6!s7%!zD-O3S3hO2g00cUf:O1O6g00d[S3iQ16f0O1Q16f1O1!}b'6f2O1f1f0!#Z5%>g00e9S3jf3f2O2Q!s/$!~<$S3k!t~%!sN%Q3jf2f1!sI%!ym$!sh&6f3O1!sA$3!sV%S3lQ3k!sB&4O1!t$$!sB&g00ecf2!tO%f0n20010!s#$12!s-%0i292b2!w5$9i2:2b!wA%:i2;1n!s1$;S3mQ!uW43l!vw$9!s+$:!s+$;S3nf0!#9]$fGS3oQ27!}N$7O1S3pO2S3q!#3e%3!#F3%3r!}4$>Q3PO2!up+!sH$q!ur$!s1$rO2O3dO4i2<1H!ws$<O@Q!#4j$!#4g+3r!#N16Q1wQ1=g00gKS3s!x7$!x=$2^!#3[+2^!#3[%tQ3VO3f:!#AV$3tg00h8S3u!#31$i=S3vg00i]S3wQ10Q3XO1S3xQ1AQ3x!#B#&!#40&2MO1S3y!#40+z!#40&xQ3z!t?&{O2Q1O!#8u$n!wb'20001Q3oQ3QQ!vU%|!#6`23Ug00jE!#6>,!#7+-g00kMS3}Q3tQ3{g00l\!#5;'mkS3~Q3}O1!{,$nkO<Q3mQ!x$&!#8L3!#8O$5O1S40!uA+4!#F4%42!tt$r!tt%43!x:&41!x:242!x:+43!x:&!x5%!#:o&!tD$!s}$!#9S%41!v@%44Q3|O3g010:S45Q1<Q42!sY$!#@&-Q2\f<Q2_Q3u!t]$vQ3wQ!w_+!w@$O3!w1-f0!yA8!#GfO!t>$2aO3S46!#FQ&!#FN&!#CT,eQ2ff;!#Ei,47O2S48O3!#F62:!sK/9O2S4:O3!#F3&!t;$o!t$0IQ47Q!sO%;!~}$2QQ2tO3!#Ef'Q2vf!#F%%4<O2S4=O3!#E^/:!sC&>O2S4?!t'3;!#@O+!#EU-4<Q!sW%@!tC'!sA,@!sY635Q36f9!#E?-O3!#D\24A!#;M&!zK/2a!x?+g010VS4BQ1JO1!x6&S4C!z0&2`!z022a!z0,C!z072aQ4CO3Q!yi%2a!yi8=Q2_f0O3Q42!yFe=!yF'!#Ln'4D!yF;<!xy/EO2S4!sK$QQ!yN%!y%?EQ!yw%G!y%<<!xd&HO2S4I!wq%!y1%!sn/G!xl:HQ!yb%J!xl5J!xl<:!xlBK!xl,!#7{-Q46!wA;1wQ1=Q!#7w/?!#7w,?!#3D%LQ3VO3Q46Q2\!st$Lg0114S4M!#3'22G!#7E+2G!se&N!#3:&1!#7E/1!#7E$44!#5O%O!tq04AQ3Ug0127S4P!#7H&!tK$4!#7I-13=S4QQ4LQ4Ng014L!#7I$Q3~Q4Q!#7D$15[!#7D@1Q!#7<-R!#7<%S!tk$2!tk&T!#7<&R!#7<2S!|2,T!#7<=R!#7<,R!v7&UQ4O!|L+4S!|L7Q2\f>!#5z+VQ2@Q!w=:!#7B+1!#7Be!t9%!#75-S4W!|p3=!|p/XO2S4Y!|p&F!|pCXQ!}I%Z!|p<=!|p&[O2S4\!|p&I!sn3Z!|p:[Q!}Q%]!|p5]!|p<;!|pB^!|p,!#L?,2fQ3v!wJ$OO2S4_!sf&!x=8!vu$!#5d$S!{V1^!}t;D!sQ3!}t>C!}t-C!y|&`!}t&D!tN$DQ4`!yX61BQ2EO1S4a!}w,4a!sh&b!}wAU!|2&c!uG1KQ3UQ!}r/DQ4U!}r06jS4d!t^$bg0189!}r-d!}r&9H!#B8C!#B;$4O1S4eO1S4f!~&,g!~&&h!tv$S!tv&i!~&'g!~&3h!~&,i!~&>g!~&-g!vB&jQ4c!~&,h!~&:Q2\f?!#:a4kQ2D!w[6!wS$!~5n!t6%!~&%l!~&3>!~&/mO2S4nO3S4o!~,$Y!~,CmQ!~^%p!~,<>!~,&qO2S4r!~,&\!sn3p!~,:qQ!~f%s!~,5s!~,<<!~,Bt!~,>4a!~,&u!~,@kQ2D!~,%h!{d1t!~,;W!sQ3!~,>G!~,-!#<<&v!~,$S4wQ4W!tQ$WQ4vg01:WS4xQ1@Q4WQ1G!{/&5Q4vO2S4yO2!}q8j!{y&z!#4:1!#<j$;\S4{!}v,WQ4j!}v0<dS4|Q4vQ1G!tR%>3!}y-|!}y&?BO=!#<mA!}i-}!}i&~!tn$h!tn%50!}i'}!}i3~!}i+50!}i>}!}i-}!vh%51Q4z!}i,~!}i=Q2\f@!}l3!|Y+52Q2HQ!wB%52Q2=!wB+2HO2S53O!#MB`!t-%!}a/?!}a-54O2S55O3S56!}a$nO3S57!}d@54Q!~@$58!}d<?!}d%59O2S5:!}d&r!sn38!}d959Q!~E$5;!}d45;!}d<=!}dA5<!}d3@f?!#iZ$5=!x&8!w_'f0Q53O2S5>O3Q4~!wO0!s|5HQ1;f>O2S5?!s|C!wG%@!s|F4n!sr=!#3E$!sg=!#3E0o!sQ3!#3E=P!#3E,!#h5%5A!#3E$5BQ4oQ2\Q4oQ5A!z|&4oQ1LO2Q!#35:51!}E&C!#5B1Q3UQ!#30-oQ51!#30/@QS5DQ5AQ1L!#30$A`!#30+5D!#30%Bo!#30@!#33$eO1S5!$$+'S5F!#38$5GQ3oQ4~!tq&!#h_$>Q5F!#3815G!#38+H!#38<!s}$!#38%5F!v[&IQ5!#RM+5G!#38?Q2\fA!#3;:!~03@!~0/JO2S5KO3S5L!~0$!#3`$L!xD&1K!uf&MO2Q!#3c`!t-%55O!#=s'S5N!#388JQ!#3o$O!#38;!#W\$S5PO2S5Q!~=%!#3@$!sn/O!#389PQ!#3q$R!#384R!#38;>!#38AS!#384@Q5MO2S5T!}F9!v/%>O3Q5G!}G1!sr3!~|;!sh%@!shF!~r;LQ2Q!~r$!sg>!~r057!sQ3!~r>T!~r-T!{=&U!#J@$57!tN$7Q5U!#J@8!}=+!#eg,5V!#JO+5V!sw&W!#JO?5I!}Z&X!#5J1!#JO157Q5I!#3M/D>S5YQ5UQ5Wg01EM!#3J,Y!#3J%F\!#UCB!#3B-Z!|Z&[!tf$G!tf&\!#3B&Z!#3B2[!#3B+\!#3B=Z!#3B,Z!#u}$5X!#3?+[!#3?BQ2\fB!#3BJA!#3B-]O2S5^!|Q%!#3J$_Q2!x=7!w~$!#Jzd!t,%!#?P-S5`!~Q1]Q!#5$$a!#3A;A!#3A%bO2S5c!#3A%Q!#3A2a!#3A9bQ!#3z$d!#3A4d!#3A;?!#3AAe!#J9>!$:A$!#J>$5f!#J>>!v=$!~'%[!{S1e!~';N!sQ3!~'73tQ3hO3Q5N!t4$NQ3t!wC$!|{6[!{;&g!#3S1!#IY$Gk!|},!tH1g01I0!t7$t!{=$0Q1NO1S5h!#~c0!$J4-9!|g'!|o,i!{p&5hQ5i!{p$g01J?S5jQ2og01KNQ3[g01L]!w/&!#gk%?Q3RQ1`Q!$V?%8!sv'kO1S5lg01MlS5mQ1~p,1mQ3of0Q3wQ5hQ1A!t:%!{D&!~r$NmS5nQ!s%7g01OL!u+5oO4g01OkS5pQ5kQ5jO2S5q!y%9IQ2`!y%$!$%n-!v7%!$L51S5r!y?+?Q5lQ!u7+f0Q5oO4Q!t2,g01PM!wS%4HimgO2Q3oQ2aQ5r!uI$Q\Q2`!s3$O6Q1@!xw$_!s@$R^S5sfAg01SkS5tg01TK!ve$5O1S5uQ1<O2S5vg01TkS5wQ!s9$!}{&4S5xQ5tQ5vQ!s@,QQ55O4!s=4HQ5K!s=6DQ2F!s=6@Q2B!s=6_Q2aO4Q1^Q5vO1O3O3O3S5y!s/%!sE%Q3[Q1vQ3SQ5p!y7%!}i$6O6g01UKOA!#[eD!#[h$3O1S5zO1S5{O1S5|!w],!#Q&%5~Q5g!#8I&!#Pw25!#Pw,g!#8I=!#Pw,5!#Pw%60Q5g!#8L+~!#8LEQ2\fC!#8OJB!#8O,61O2S6!#5_%!#8W$!#7E16!#87R6!#7-061Q5]O2S64O2S65O3S66!#7|7B!#7|$67O2S68!#7|%c!#7|164!#7|867Q5bO2S69!#7|369!#7|;@!#7|@6:!#6s:`Q5!#Ml>4wQ5`Q2\Q5`!#L,$V\S6;!}-$`Q4vO2!s1&5A!tG%!#7,460!#7,$6<!#8U1!#7,$W_S6=!#70+`Q60!#70/XeS6>Q4vQ4vQ5Ag01Z4!#A2+6>!#A2%[C!#Y`B!{\-6!$PA%6@Q3oQ5!#MN%6A!{g&6?!{g26@!{g+6A!{g=6!#sG';!sj$!{g$BQ6<!{g+6@!{gIQ2\fD!{jKC!{j/CO2S6D!yM%!{r%!{j3EQ2HQ!x0%!s2$!x0%6E!$?8$6FO!#MlT!sz%!zd,CQ!}B%!t`$HO3S6I!|5'S6J!|80C!|8&KO2S6L!{=%!|@%!sw/!#yB96KQ!|q%M!|85M!|8<A!|8BN!#;316!#@n8!vg'f0Q!vS%Q6@!vT0!so45^!so@Q6D!$6e%!soC65!so=f0!sgA!~[066!sQ3!~[15BQ66!t%$6!}2%\RS6O!yF$6Q4LO2!#?`/1BQ2LO1S6P!#A0+6!#Ys%6Q!~}<B!}5&R!u&1:!~}%]W!~z+66Q6B!~z0^_S6SQ5AQ4LQ6Qg01_n!~z-S!~z&a=!#YRE5{O1S6T!#3&+U!#3&%V!ts$@!ts&W!#3&&U!#3&2V!#3&+W!#3&=U!#3&,U!v:&XQ6R!#3&+V!#3&KQ2\fE!#3,JD!#3,-YO2S6Z!#3,%DO!#oH@6YQ!#3^$[O2S6\O3S6]!s_$!xx%]Q2@!xx2!xp$O3O2S6^!#3VR!t&%!#32$_!#32/D!#32%`O2S6aO3S6bQ2=Q!#3=$!t~/[!#359`Q!#3n$c!#354c!#35;B!#35Ad!}S22B!}S9!vQ&f0Q!v2%Q6V!{W1d!#H36g01bLQ2fg01cKQ2A!zu$3!$OD$gO2!s/$!t=<!~j%!t5=!~j1J!sQ3!~j1!#YA/W!#YA,W!{+&e!#YA$6J!tN$JQ6eg01chS6f!y=$J!#qQ$!s1%!#>l=X!|x&!#Ns06N!~m%dkS6h!~p,JQ6X!~p0f1S6iQ6eQ1G!#4`$g@!~p-i!~p&hO!#>lB!~h/j!~h&k!tn$V!tn&l!~h'j!~h3k!~h,l!~h>j!~h-j!vb&mQ6!#GU+6k!~hOQ2\fF!~kKE!~k/nO2S6o!~k&Z!~kCnQ!#3D$!u{$qO!#W}'S6rQ2XQ!x\&r!#rk$!s1&QO2S6s!~hP!st%!~Z+E!~Z&tO2S6uO3S6v!~Z$!~e$w!tp1!#|796tQ!#3A$x!~]5x!~]<C!~]By!#e?4E!#qQ$6z!}P9!vE&f0Q!v1%Q6k!{Q1!sy32t!so@Q1@fF!tA$!#>}&!svB!uU$fDO2S6{!tqC2!w7$|!s|F6a!sr=!#47$!sg=!#470b!sQ3!#477G!#r+$6}Q6b!t7$bQ1G!z='b!#r+$!s1%!#3s=m!~'&!#Lp06dQ3UQ!#3n-bQ6m!#3n/i^S70Q1GQ1L!#3n$jm!#3n+70!#3n%l<!#?`C!#?c$zO1S71O1S7!$v~'S73!#3~$74!ty$k!ty%75!#3~%73!#3~174!#3~'75!#3~<!s}$!#3~%73!#3~$76Q6~!#3~'74!#3~QQ2\fG!#4%JF!#4%,77O2S7!$KQ%!#41$!#4%=77Q6nO2S79O2S7:O!#e$8F!#30$7;O2S7<O3S7=Q2=!y/&7=Q5M!y/%7=!#4F$7>!#4FL!sq&uO3S7?!tj1!#TH&S7@O3S7A!#4%/7;Q6tO2S7B!#4%37B!#4%;D!#4%@7C!#4%4F!#rB$7D!x08!v$'f0Q!ul%Q74!um0!sy4!#4%9!vq-fG!tA$!#4%%!svC!#3w9!sv&|!shGa!sh=f0!sgA!#3m0w!sQ3!#3m04wQ6wQ2\Q6wQ4v!#S8&w!#XB'6w!#3_=76!}d&E!#5J1Q3UQ!#X=,6wQ76!#3_/mKS7F!#X=-nZ!#3_,F!#3_%oi!#@OB!#3O-!%#6%7H!ti$!$JS%7I!#3O&G!#3O2H!#3O+I!#3O=G!#3O,!$6a%7JQ7E!#3O+H!#3OTQ2\fH!#3RJG!#3R-KO2S7L!|m%7!$Q]B7KQ!#4'$!|=$N!#3R9!#Vv$S7OO2S7P!}X%!#3Z$Q!#Y<+!s2$!#3Z%Q!#3Z%R!#3ZI!sn%!td,!#W\&S7SO3S7T!#3L0OQ!#5+$UO2S7VO3S7W!#3R0U!#3R;E!#3RAX!|u27:!|u9Q!#XC'!uZ%Q7H!|}1X!#3HI!v_'7N!#3A&!soB7@!so=!~W%!sg=!~W07A!sQ3!~W16}Q7A!t%$AQ1G!xS'AQ6e!xS&AQ1G!~W<J!|l&Y!#441!~W27AQ7J!~W/218S7Z!t?$eQ1Gg022G!~W-Z!~W%23V!#WrE!#?0$[!~_,\!~_&]!tq$H!tq&^!~_'\!~_3]!~_,^!~_>\!~_-\!~_&_Q7Y!~_,]!~_XQ2\fI!~bKH!~b/`O2S7a!~b&L!~bC`Q!#3;$bO2S7c!~b:H!~b&dO2S7e!~b&P!sq3b!}o+fO3S7gQ2=!yP'gQ!%0b$!s1%=O2S7h!~}G!sk%!t1,dQ!#46$iO2S7jO3S7k!~\1i!tR+lO3S7m!~b3F!~bBn!}$3P!}$9!uS&f0Q!u?%Q7]!{S1!so4<!so@Q7e!~b'!soCV!so=!~b%!sg=!~b1W!sQ3!~b15BQ7W!t%$WQ5A!x8'W!#Wi'!s=$!~b<_!|o&o!#4?1!~b3WQ7_!~b04eS7pQ5A!#Wd&26!#oR,7p!~b&7!#oRC!~Z/q!~Z&r!ti$]!ti&s!~Z'q!~Z3r!~Z,s!~Z>q!~Z-q!~Z&tQ7o!~Z,r!~Z[Q2\fJ!~]KI!~]/uO2S7v!~]&a!~]CuQ!#36$wO2S7x!~]:I!~]&yO2S7z!~]&e!sq3w!}1+{O!#Vt07yQ!#3A$|O2S7}O3S7~Q2Q!yi'~!#Xv'!s=$O2S80!~{D!sh%!t1,|!tL'81O3S82!~W3G!%5{/83O3S84!~]385!|{3j!|{9!u5&f0Q!ty%Q7!${>0!so4!#>A:!u~'7}f!soI7l!so=!~]%!sg=!~]1m!sQ3!#>A4m!t%$m!#<z$8RS86!wl$mQ!%\J$!s1$3t!~b<t!|w%8!%M]07nQ3Ug029!#o<+7mQ7t!~d0:_S88Q1GQ1PQ3tg02;!#o<,88!~d&=!#o<129!tF$!${R%!$aH%>Q!%,,$!$tH-9!~?+89!~?=28!~?,28!$<w$87!~<+29!~<^Q2\fK!~?KJ!~?-8:O2S8;!~?&v!~?B8:Q!~p$8<!#;5$!~<6!$s8$S8=O2S8>!~<&z!sn3<!#b/88=Q!~u$8?O!#U+28?!sY+S8@Q2=Q!yU%8@Q!%R5$!s1%_O2S8A!~NA!se%!~,/H!#=^0S8B!~&4!#Uq5J!%2v$8!#Uq8!ts'f0Q!t_%!sy2Q!sy42o!so@Q1@fK!%9I'!svF!uX$f!xT$E!tqC2o!syAg02>L!sk$=!s`$!$\I$S8FQ8FQ83Q86Q8E!sl$S8!#H4$<Q1=!%4m%8F!|n$>iQ1<Q8GQ83g02?EfGQ1{!{z$!%:{6Q!%:o+Q!%:j9!%97,!%:u9!%:;I!%^w+S8H!%:$<!v%$7!s^$eQ1QQ!%9R'!#8U%I!%9U1IfC!%9U&!s+$8!u]Y8H!u]+!tlI1QQ!%;\'!$D=$!ti3Q1{fA!tj'O4O4O8Q1?Q1=Q84!xN+Q8GO3!#4N%=Q8BQ1=!yZ':!#4QXL!#4QJK!#4Q-!%#~'!#4V$!#4N>JQ!#5#$K!#4N;K!#4N%L!#4'&!#4S$!sk/K!#4K9LQ!#5+$!$/B48!$/B<I!#JA?!|m-@HQ1~Q8CO2Q!~S0!}{$HO2!}Y&f0O6!#9S%8DfD!$BO$82Q2_O2Q5sfJ!$Ai581!$@|5=Q7}!$B$77{!sT9e!s=6XQ7z!s=6!w>$4S8N!t,7x!$BY8oO4S8O!s@'!$D$67a!t~9vO4Q!$C,&!s$3S8P!t+%!$C@3o!wW$6!v_,;O2g02ALS8QfJQ8PQ2;Q3UO4O6Q89!w=,O7Q6;Q7jQ2t!sW$BZS8R!#P9'!#@a$kQ2Q!wU%I!vh7j!u>9f!w>9P!w>9!wU,!w,9c!sF,!vtAL!t\9a!vt<S8S!xQ%!vr4t!#5^$T!vu'7k!#H[$!v#$8S!us%!s\37j!wP+7s!w-4PQ7<O2Q8R!#`;&!t$&T!t$+H!u47S!vj9<!vj9P!vjBN!vjK8!vj9L!vj:S8U!te%!v24<!z\/7T!#X?$!uc$8U!u%%!sY4P!ve,^!ve4:!wc$!ve$9!zh/?!zh+G!vN66u!vN9<!vNB:!vNJ6o!vN98!vN8S8V!z6,!y{-?!#gT$!u:$8V!tO%!v<4:!v<,I!v<1fQ6{!#}+$8Wg02C[!$5,&8XO6Q7DfA!t6%6v!vJ+F!v36!vJ-!v386q!v3KZ!v38!vJ%!v32S8Y!v176v!#w;$8QfFQ8YQ5M!#4x&75!us08WQ!u\$6z!u\+_!u\+E!uE@\!uEKD!uE9Z!uE4S8Z!uC8_!~I%8QfEQ8ZQ2=!uC'6l!x81OQ2BQ4!$75&g02D\Q2A!s8'!$7O&!#O,&I!s?3!y8$!%U9$Q6I!$<2$5sfD!u47H!utK2!ut9D!ut2!#AG$!#6O3B!#6O$[!v&$6W!~5362Q5^!~5%!$Rh%!u4&3!x3+C!tuH5^!tu92!tu0S8\!sS%!tv35^!#4]-63!}G+CQ8\!so%!sY362!sY+6A!uN05g!s504MQ5fO1g02EcS8]!s3$O6Q5\!sL1xQ5?!#D^%^g02Fdf>!%-1&]!#HB3!&/4%!#HG'!%^<C!%]W&2G!%]W'!#HU:Q1UQ1S!sP$f!s?%!#Is$4O3S8_O6Q5Tf;!$^f%6!}]+@!wD6!$^$$yO3!}v-5H!}v1^Q!sz%=!sz'4l!|<+?Q5y!|<-50!vv34uO1Q8]!s-$O6Q4i!sG4_!sG&_!sG%T!sG1C!#Ec,4!#Ep,O7O7Q39Q!%l4-3?Q37O3S8`Q1QQ!%k_$!%kF-3DQ2}O3S8a!s:-EQ3!z5$b!sT$!%j5,3HQ2xO3S8cQ3MO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2!#Rm%3gQ1!#Z0%f0Q2!%$c'S8j!sH'=Q8j!#Qs%3=O2Q!%a%%3<Q8Qf:!wi4=Q37!|F6QQ33!s=6=Q3!#HV6HQ2!#HV6=Q2!#HV6XQ2!#Gf+!#7?72r!#4II2l!t\9iO!#Gu<O3S8k!#G?,39Q8`Q8i!v_'7!w%/!#Lu-8!#d_0l!#WQ'!w4&7O2Q3?Q5sf:Q8k!vy%!#39237!#39'39Q3AQ8h!#Y0&B!tF/2B!t+22BO2Q3@!t+,!#6j&!#6W%39Q3CQ8g!st'F!st0F!st3FO2Q3B!st,DQ2F!#7`3F!tz/8aQ8f!t+'}!vB5!%s3$49Q2!zr$m!#hL'n!tJ3}O2Q3D!tJ,HQ2}!tJ4}!tJ0bQ8e!wf'3!tJ<>Q2wO2S8o!tJ+p!wj33O2Q3E!tJ,QQ33!wj43!wj0GQ8d!un'V!vt0V!uP3VO2Q3F!t+,UQ2V!uP4V!uP0cQ3M!t+'x!t+/4?!t+3xO2Q3H!t+,XQ2x!t+4x!u20KQ3L!vV'J!u20Z!v83JO2Q3I!#3'$8kQ2Y!|-&g02GgQ3Lg02HBS8qg02IES8rf;!#Y-P;!#Y->4!$<f&i!#Xl>8m!#Xa2!%`m$=Q2x!sN%8n!#Wd-8o!#Yl'p!s>%8lO3S8sO!%m_%Q8qQ8r!%yL$3Q2[f;Q8s!%pp&g02JS!%yh%g02K_S8t!sT&4!~;&!s7+2!y`&!s7'!&$j$31!s7,|!{N&!s7+y!#5v$!s7,u!x@&!s7+s!#Dx%!s7+p!#5r$!s7,n!#Un%!s7+!&+<%!s7,j!#5|$!s7,d!#5v$!s7,!&-+%!s7,!&-H%!s7'f:!x#%g02Lf!s8$!v,$MnS8uQ2_Q8rQ1yO3S8vO7Q8uQ2@!s9'!s6&D!s62H!sY,w!s9&Q!s9,x!s9&U!s\/!t%$!sS$!sE'X!s{2=!sh,y!sS+y!sX+yO7O4!s$5Q3NeO4O4i2=2HMpB212=i2>2H!%s%$>i2?3Ha!#bt$?i2@3Ha!%sN$@i2A3R1!s@%Ai2B3R1!s@%Bi2C3R10!s3$C!s+$;i2D2!sl&Di2E2!sk&Ei2F4regs!s4$Fo").
Qed.

  Section ARGS.
    Variables (av1 av2 n : Z).
    Hypothesis Ha1 : 0 <= av1 < two64.
    Hypothesis Ha2 : 0 <= av2 < two64.
    Hypothesis Hn : 0 <= n < 9223372036854775808.

    Lemma adlc_B : forall regs,
      getr regs 12 = Z_to_bv 64 n -> getr regs 10 = Z_to_bv 64 (q0 n) -> getr regs 14 = Z_to_bv 64 65536 ->
      getr regs 15 = Z_to_bv 64 268496896 -> getr regs 16 = Z_to_bv 64 (hi1 av1 + hi2 av2 + 65535) ->
      getr regs 17 = Z_to_bv 64 (lo1 av1 + lo2 av2 + 65535) -> getr regs 5 = Z_to_bv 64 18446744073709486080 ->
      getr regs 6 = Z_to_bv 64 (lo1 av1) ->
      exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_combine + 0x40)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_combine + 0x98)%Z)) : word) m rom)
        /\ getr r 10 = Z_to_bv 64 65520
        /\ getr r 13 = Z_to_bv 64 (S1 av1 av2)
        /\ getr r 11 = Z_to_bv 64 (S2 av1 av2 n)
        /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      ltac2:(KReplay.run1z (kr_t_CkW_adlc ()) [] "#'`-p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003jS1?Q1=g004DS1@f0g005FS1AQ!t8$5iS1B!t%'1!t++CO1S1DO1S1Eg006GS1Fg006cS1GQ15Q1EO2dO3S1HO2g007FS1IQ1<p,1nO2S1JO3Q!tD$Q1@f1Q!t:$Q!t5&4!t/%KQ1FQ!ss&K!ss&LO2Q!sn$g00L9S1M!sv$1O2S1N!sx/2!sx11!u//OO1S1PO1S1Q!t0-Q!t0&R!t0'Q!uk,!s%;;O1!s$,S1S!s1,TO1S1UO2S1V!te/3!te-1Q!tX%WO1S1X!tX-X!tX&Y!tXN!s%%1!s%-S!tj/!tv1Z!s1,[O1S1\O2S1]!tv/4!tv-!yR$^!tn-^!tn&_!wR-MHS1`Q1`g00MeS1ap,3av1O1g00O5S1b!s6$2O1O2!ur'!s%DW!tt,c!s1,d!s1,eO1S1fO2S1gO2S1h!u7/5!w/18!sX%i!u<-i!u<&j!w+,!u7&PES1k!u7-QUS1l!u7/!tB$mO2S1n!tB/6!tB-!}]$o!t=-o!t=&p!xCT!xO;!s%weO1!s$yS1q!s3/rO2S1s!v[/7!v[-CO1S1t!v[-t!v[&u!v[,!wg+O2S1vO3g02O?p,1np,2Hn!#3y$lS1wg008GS1xg008cS1yQ!#39+Q1x!s4+!#4E$O2g02PQ!sm-Q1w!sM$yg02QfS1z!sc'g009AS1{Q!s9'!x>X!s%~!s%$T!wX=!wO%|O1S1}!sLA!s$CS1~!s,$20!v`&S5!v`3!vc,TJS21!wH/!s4'!wH'!sS-0VnS22!sH+!~''!uT+!~j&S2!#8#$24O2S25!s}&5!sw'!ta$UY!yF%!tg,3!t7+Q22g02Vo!sH,O2S26!t=4!|4+Z!ux427O2S28O2Q1{Q28Q!v%+X>!tFCYS!tF19Q!u>%:!u>&:Q26!ss&Zb!ss?6!tL&6Q22Q24Q1U!ut+\7!s_=g02]M!tQ1;!sp&;!tY$!sh$^]!|~'!t@,!}:/!s9$!s6+Q1f!s^&`3!#67&!s^-!#6K/x!s6-!s^,aI!t>6a!t>/{!s6-!ub&g02b_!t>6!#9t/{!s6-!s^,d5!~S:eKS2<!zn,{Q!s4'!v:+0H0Q1>!s%$wg00HJS2=g00INS2>g00K7S2?p,2fxfEQ1A!#8H<1!s57PO1S2@!y~,A!s,%BO1S2CO1S2DO1S2E!sG,FQ1FO3S2Gp,1mp,3romO5Q!tP'0!tP71!tJ-1Q!t1%O1S2HO1S2I!{L/J!t'&K!t'/!yb&!#7o&0!#7o&K!sS&!#C9'!tD&!}d%O2S2M!sa;!}/%C!tC%N!sn&O!sn'g02f[!zp'!x7$2O2S2P!stA4O1S2QO1S2R!sw&S!sw-gj!sw/!xP$3O2S2T!s{;E!sk&U!sk-i9O2S2V!tV>3O1!s^&WO2Q1@fEQ2WO2S2XO3g00ReS2YfEf0!}p%!s$'i201rpB0120g00SoS2ZQ!s%afDQ2S!u-'1cKS2[p,1n!#;c,S2\O2S2]O3S2^!sS-0U3S2_Q2\!uF'O2S2`O2S2aO3S2b!sQ+!#;_'O2S2cO3S2d!v#-OO1S2e!v&&f!sX&!#5O$gO3S2h!sR'X!sJ&i!#Al6[!zY,jO2S2kO3S2lQ2LQ2MO3S2m!sl'Q!sl&n!t8'7O2S2oO3S2pQ2O!s<'[Q1mQ1X!yf%qO3S2r!uF,!#:U+S2sO3S2t!sB-5O2S2uO3S2vQ2U!s<'!#3?'S2wO3S2x!sX-6O2S2yO3S2z!sX-[Q1g!s^0{O2S2|O3S2}Q!u5,8O2S2~O3S30!s<-9O2S31O3S32!s<-:O2S33O3S34!tM-;O2S35O3S36!s<-2Q2;g02jJS37!w1'!#<K$38!s6$:O1S39!zU%S3:O3S3;Q2SQ!sq%<!xl-`Q2{!t5&=O2S3>O3S3?!t:-[Q3=Q1Q!sp%@O3S3A!v#,1!#JC1!#Dl,O2S3BO3S3Cg00WKS3DQ2=Q2>!#5;'DQ!#5T0S3E!sB'Q3CQ!#4l0S3F!}f1!sI$LO2S3G!y\%3H!sE4OO2S3IQ!#3y2!sB$SO2S3JQ!#3@2!sB$UO2S3KQ!#3%2!sB$WO2S3LQ1@fD!s3&!tK$NQ2YfDQ3CO2S3!tF$P!~u'S3Qg00WfS3RQ2>Q!u\,g00D]S3SQ1>g00gKS3T!{l$!{r$2R!#H#+2R!#H#$3U!|7'y!#HD,y!sC&VO3S3WfD!#3>$3Ug02jgS3X!tz%1H!#4x$DQ1L!tf$3n010!s#$20001g00fGS3Y!#9p%2F!t0'<Q2F!t0&Z!x^$7O1S3[O2S3\!#:[/3Fg00DCS3]g00XjQ1=O1S3^g00YLS3_!s6$O2S3`g02kjS3a!xY%2>fDQ3Z!sq,g02m0S3bQ3UQ1HQ1Lg02n?Q3]Q3Sg00mkS3cQ3b!#IT$2oNO=g00d[S3dQ16f0O1Q16f!#?x&?Q16f2O1f1f0O3Q1?g003LS3eg00e9S3ff3f2O2Q!s/$1O2O3S3gpB1000Q1?Q3eQ3ff2f1!sI%2f0O2!#L}%6f3O1!sA$3!sV%S3hQ3g!sB&4O1!t$$!sB&g00ecf2!tT%f0n20!wC'12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S3iQ!u\43hpB1121!s+$2!s+$3S3jf0!}V$!#?,11Q!#?k,3k!#6m$3lQ3YQ2GQ!xD%m!w1$eQ3kO2!uz+Q1<Q3l!u|$!s1$mO2O3dO4i241HpB2124!|6'!tA$!t&$!yV&3k!yV&nQ3\O3g010:S3oQ1=Q3lQ1=!~v1Q2ZfFQ2SQ!zx%F!}E$!s0&!~N$pO2O3f0!#Ao6!#<QU!s%2!tI%2]O3S3q!s1$aO3S3r!s1$cO3Q2fQ2gO3Q2iQ2kO3!#:c&Q2nQ2oO3Q2OQ2qO3!sV$s!s-&uO3Q2UQ2w!s6&y!s6&|!s^&~!s-%31!s-&3!sN%35!s-&:!s62>!s-&@!sn%3BO3!#6,3sO3i251b!yP$5g00_FS3t!wg$J!w:?f0Q!w$%Q3l!~=1sO3!ss%Q!sn&N!x&AJ!|;&!snC2]!sn<!}j$!sf>R!sZ2E!x',u!s^3!#9Q'SQ1>Q3WQ3uQ2ZQ3uQ3Ug030]S3vQ1@!s7%!{O&0!#X3$3wQ1AQ3w!#DJ,Q1G!s7-!{F&x!#6W6Q3YQ3n!|j&y!ztw3u!zg'!zd~!zdhS3z!zg2Q3`g031aS3{!#8]&!wH$n!#8^-32hS3|Q3U!s%$xg0347!#8^$Q3cQ3|!#8Y$35FO=Q3iQ!#5S:!#5V$DO1S3!#YA'S3~!#5[$40!wo$l!wo%41!#5[&~!#5[140!#5['41!#5[%!#5V6~!#5V,~!y6%42Q3yO3Q!#5Q$40!{]7Q2ZfG!{++4!v`%!zV$!s2$!tJ%!zN6O3O2S44!#5q|!tY%2aO3S45Q!#5d~!#5du46!#3zG!u[&3vf0Q!vj%Q4!vk1!so,g02>LS47!xa$>Q2ZQ3q!#E+$48Q48Q2aQ3v!t6$!#N>'49Q3!tF$1>!#>p%4:Q48O2g02>iS4;!y,$9Q2ag036US4<!#N~,Q1Fg009]S4=p-0!zN$eg01SkS4>g00:YS4?g037Wg038CS4@!sF$38lS4A!sQ%NmS4BQ!s%$g01OLS4C!#Hx&Q!sU$Q!sP$!sH$C!s<%!s6%CO2O3O3g039UO2g00:9S4DQ4?O1O3g00;ES4E!s5$g03:!t<%0b0S4FQ3ef2O2f1g00;eS4GQ3eO1O4g00<CS4H!s5$g00bNS4Ig00=ES4J!s;'>0S4Kg00>OS4LQ4Lg00>oS4Mg00<aS4NQ!sQ&Q4KQ!sG$Q!sB$?OS4O!sB:@3S4P!tn%@^S4QQ3eQ1yO2S4Rg00AAS4Sg00c2S4T!sA$2!x%+U!u'$AhS4VO7Q!t/9Q!t&$Q4UQ4SQ!sh&!}M$WO4Q4VO7O7Q3_Q4LO1Q4I!sh9!uL:3:_!s?7f4O6!t[BWg00BHS4XQ!ue&BQ1~O1S4YO2!te6!tN8!t1BRQ4Sg03;C!t?%Q4UO3S4Z!t+&!scBZQ!ti+20O2S4[!td+O8O8g00Bo!sf,MO2S4\g00CQf0f2!#J3'E=S4]O2S4^Q1?!s9&]f0f2O2Q4]O3dg00FI!x]%f1O3O4S4_i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#He$9i2:4__x!#I#$:i2;4__p!sB%;!}W+!#c$'f!y[$`Q1xf1!#[}$Q1wf3Q1{f1Q!wQ$!#cT+Q2[f2f!yO$a!#cR$4a!#hx%!#3=$!s++129!s+$:!s+$;f0!sg%!#gF$!#pB/f?!#db$5i2<7__arith!uL$<i2=;liafast_de!up%=O3O4O8Q1?Q1>Q3r!#54'Q49O3!#:`%>Q45Q1>!#U'10!#602!#HhlH!#;]&!#:#+b!#:#&S4c!#:&~!#:&od!#F>945!vZ;!#F1'45Q2ZQ45Q3Ug01V\S4eQ1@!s7%O2!s1&!#U651!#E]$42!#@l%f!#:s1Q3`g01W_S4g!#Bd'45Q42!#Bd/;fS4h!#Bd%1Lg03=5!#Bd+4h!#Bd%>D!#Bd@1Q!#B\,4i!#B\%j!tn$0!tn&k!#B\%4i!#B\2j!#B\+k!#B\<4!$#$'<!sj$dO3S4lQ4f!#B\+j!#B\9Q2ZfI!z$5m!{d$!w4%m!#Bg$!s1&LO2S4n!#BWy!tF%!{H%o!{H'S4p!{K~!{Kiq!#BO2a!#BO8!vv&f0Q!vb%Q4j!zZ1!so31@fH!w;&r!sy@Q2a!#Q7%!sy<S4s!#R&+!s2,!#dG'`!#k/,O2!t<=f0!u/A!~E1c!sQ3!~E2!#a;-e!#a;,e!{-&tQ3VO3Q4c!tN$cQ4tg01\RS4u!zQ$cQ1RO2g00i]S4vQ10Q1DO1S4wQ1AQ4w!#f1&!#M%'c!}?%xO1S4y!s2%z!tD&4wQ4z!tD&{O2S4|!#3^9!#ML&}!uy1d!#3^$]WS4~!#3^+cQ4l!#3^/?SS50Q4tQ1RQ4{g03@b!#3^+50!#3^%B1!#ODC!#OG$CO1S51O1S52!#3n'53!#3n$54!t~$j!t~%5!#4n$eQ53!#3n154!#3n'55!#3n<!s}$!#3n%53!vH%56Q4}!#3n'54!#3n<Q2ZfJ!#3q2!~N+57Q2fQ!xC%57Q2nO2Q4vQ!x6+!wl$O3O2S58!#4+v!tN%2gO3S59!#3v&S5:!#3y~!#3y^5;!#304I!vU$S5<!wK8!w$'f0Q!va%Q54!vb0!sy5V!soBg010VS5=Q1WO1S5>!s|II!#x-$bLS5?g00USS5@Q2[Q1UQ1XO!$<9$}O1S5AO!$%T%!tS;f0!t>A!#480p!sQ3!#487Y!#3v%pQ2ZQ4pQ1Yg03C@S5BQ1@!s7%!#W=5!$Bf'5C!#^m+5C!|2&D!#@1:56!}Q&E!#6L1!#[o$DDS5F!#3Q+pQ56!#3Q/EKS5GQ1YQ1YQ5Dg03FZ!#3Q,G!#3Q%Gi!#@1B!#3A-H!#3A%I!tn$4!tn&J!#3A&H!#3A2I!#3A+J!#3A=H!#3A,H!v5&KQ5E!#3A+I!#3A?Q2ZfK!#3D:!}q,LQ2iQ!wq%!s2$!wq2!wd$!#3L$M!#3Ls!tK%!#3>$N!#~,'5O!#3A~!#3AWP!#3A4J!vJ$S5Q!|{9!vu&f0Q!vV%Q5I!}'1!sy4]!soDC!soI!#~A&1\Q37Q38!s_%!#@/:!t/$!~u%!t#=!~u05:!sQ3!~u8L!~u%5:!t4$:Q1L!#:K&:Q1R!#:K1!|j%!#?F%5R!#?F+5!#zy%5S!~p<K!}$&T!#5+1Q3`Q!#?>,5:Q5K!~k0I8S5UQ1LQ1RQ5Sg03JG!~k-U!~k&KV!#g\E!#?6$V!~s,W!~s&X!tq$I!tq&Y!~s'W!~s3X!~s,Y!~s>W!~s-W!v8&ZQ5T!~s,X!~sCQ2ZfL!~vC!}N,[Q2!x#+[!#?L4!wr$!~~%\!~~q!tH%!~p%]!~p'S5^!~s~!~sQ_!~s5K!#?6%`!|y9!vj&f0Q!vK%Q5X!zr1_!#?6I!so-=!$TH$5a!swI!~{$5?Q!#?#+^O2Q!#>w@[Q2L!#3$$!t+=!#3$0O!sQ3!#3$7RQ3VO3S5bQ5O!t7$O!s:$Y!z&$O!#>u$!#3'21Q12Q!$A@&S5c!#30,c!{v&d!#30;Z!}=&e!#5?1!#>z$LeS5f!#35+OQ5!$,K/3MlS5gQ1RQ1YQ5dg03O;!#35,g!#35%PJ!#>zC!#3,,h!#3,%i!tn$X!tn&j!#3,&h!#3,2i!#3,+j!#3,=h!#3,,h!v5&kQ5e!#3,+i!#3,EQ2ZfM!#30J!}c,l!|p$!x4%l!#?8$!#38/c!#38'm!#38m!tE%!#3&$n!#3&&S5o!#3,~!#3,Gp!#X82k!|t9!vU&f0Q!v6%Q5i!ze1p!~&81`Q2j!{c$!}u;lQ2n!}u%!sw=!}u1^!sQ3!}u8!#W$$N!#W$,N!z%&q!#>9%^!tN$^Q5q!x~'^Q1jO2Q!#V#:5k!{h&r!#3o1Q3`Q!}S/^Q5k!}S0QYS5sQ5qQ1j!#Uz$Rh!}S-s!}S&T7!#UzF!#U}$BO1S5tO1S5uO1S5v!}k,w!}k&x!u%$i!u%&y!}k'w!}k3x!}k,y!}k>w!}k-w!vh&zQ5r!}k,x!}kIQ2ZfN!}nS!|L,{Q2O!wv'{!xU&1!#e^%5|O2Q!#VNl!t:%!}`%}!}`~!}`I~!#=g4MQ5|O2S6!$&j8!vI'!#Uw,x!zw1!sy4n!soD>!soH2q!so=!~K%!sg=!~K1o!sQ3!~K2WQ5o!t%$oQ3U!$,B%!s2$!#U'2X!$4e,!$nz%61!#<z;z!|E%62!#4B1Q3`Q!$1b,5oQ5z!~H0UFS63!#m|%61g03VU!~H,63!~H&Wd!#<uC!~0,64!{D%65!ti$x!ti&6!~0&64!~0265!~0+66!~0=!s}$!~0&64!v0&7Q62!~0+65!~0LQ2ZfO!~3[!|t+68!{l$!x3$!s2$!x37O3O2S69!~Ch!t?%2sO3S6:!~8~!~8@6!#_822c!w>8!v<'f0Q!uu%Q65!uv0!so-!$1P-5}!$1P$6<Q6<!#T/&_!$m%,!$VI$6=Q3v!tJ$XO2S6>Q3]Q4:Q6<O2Q!$1S$6>Q6=Q4<!sa/Q1FQ4=Q3eQ!$/z%Q!$/s%Q!$/f$1O2S6?Q!$/S%!$+gP!$'?EQ!$,t'S6@!$+zBQ4XQ!$'#,S6A!$+h'6AO8Q4\Q4_!$&,$!$%y$!$%p$!vq$9Q!$%F-0O2S6BQ1{f0!$$j%Q1wQ4`!$%H$!$$|1129f0!vR+fFO2!$$J$!$$;5!wt'Q6=O3!s4->!$$F,!xx+!sJ$!$$Q5!y+2!#F1Z!s%4fP!~?c!|{,C!|{'S6D!|~~!|~9E!#9c96:!vZ;!#9c'6:Q2ZQ6:!$G\$Y3S6FQ1@!s7%!#|C$6:Q4t!#9N:67!#7c%!$io06;!#OJ$Z6S6H!#9S'6:Q67!#9S/[<S6I!#9S%4tg03\K!#9S,I!#9S%]Z!#[YFuO1S6J!#9[+!$j#%6L!tv$5!tv&M!#9[&K!#9[2L!#9[+M!#9[=K!#9[,!%/E%6NQ6G!#9[+L!#9[NQ2ZfQ!zEmO!|V$!x1%O!$%N'6OQ2fO2S6P!#9[d!t1%!{P%Q!{P'S6R!{S~!{S1S!#9S2s!#9S8!v%&f0Q!um%Q6L!zb1!so4g!so@Q2s!$$O%!soDu!so=f0!sgA!}v1D!sQ3!}v2!#P$$H!#Zw$6TQ6D!t7$D!s:$X!xi$!$aa'Q6D!~2$!~#:N!|/&U!ti1EQ3`Q!$`j+!ta$N!}z0^iS6VQ1H!tB$Ug03`8!}z-V!}z&aG!#DOB!}r/!#fM%6X!ti$L!ti&!#fM&6!#fM26!#fM+6!#fM=6!#fM,6!#fM%6ZQ6U!}r,X!}rRQ2ZfR!}uk!|g,[!{d$!x/%[!$^p&!s1$SO2S6!#fyb!t-%!}o%]!}o'S6^!}r~!}r%!#fB5Q!$kf$6!#fB8!v$'f0Q!ul%Q6!#cp0!sy4!}3;!vq,fR!tA$!~''!svB!$_E8!tg/2u!soI!$q6%p,1nQ25!#\/;!t$$!#3,$!sx=!#3,0R!sQ3!#=}4R!t%$RQ3U!#8m&R!~w,RQ1u!~w<!#fD%6a!#4b1Q3`Q!#=s-RQ6!#f?0bVS6!$ld'ug03ce!~w-!$l_%3e4!$2fH5tO1S6cO1S6!%?3+6!$zj%6f!ty$!#fO%6g!#3/&e!#3/2f!#3/+g!#3/=e!#3/,!$7N%6hQ6a!#3/+f!#3/TQ2ZfS!#32r!~#,iQ!#>9+i!#3:+i!#\A&t!vI&jO2S6k!#3H^!t9%!#3:$l!#3:&S6m!#3={n!~B3w!|H9!uy&f0Q!uW%Q6!$G@0!so4!~k$!v0%o!sy@Q2w!#36&!sy;S6p!s|'vQ!s2,!$}x'!%4/&!%6~-!~a;i!#>h'!u7=!~a1^!sQ3!~a16TQ6^!t%$^!#>Z,^Q!%J+$!s1%H!~a<h!|f&q!#4>1!#>Z2^Q6h!~a0fCS6r!~^$_Q1Hg03gR!~a-r!~a&ha!#>ZC!~Q-s!{-&t!ti$f!ti&u!~Q's!~Q3t!~Q,u!~Q>s!~Q-s!~Q&vQ6q!~Q,t!~QXQ2ZfT!~T{!}>,w!#>p,w!~Q'^!vI&x!xS&w!#<Z%y!~\\!t6%!~N%z!~N'S6{!~Qt|!}`5SQ6xO2S6}!|B9w!#>h+!uV$Q6t!zm1|!#3LI!vi,fT!tA$!~X'!svB1h!tgC2w!tgI|!so=!~t%!sg=!~t1m!sQ3!~t15bQ6m!t%$mQ1R!#93&m!#UQ+mQ1R!~t<v!}1&~!#4Q1!#>W2mQ6v!~t0j0S70Q1RQ3UQ1Rg03k?!~t,7!$J?&lN!#ULE6cO1S71!~|+72!{Y%73!tq$t!tq%74!~|&72!~|273!~|+74!~|=!s}$!~|&72!~|%75Q6~!~|+73!~|[Q2ZfU!#3#~!#TD-S76Q2n!xX&76!#Ux'!s=$O2S77!~yY!s}%!~k$78!~ks79!|/3y!w38!uR'f0Q!u>%Q73!u?0!so5o!so@Q2y!~Z&!soD~!so=!}i$!sg>!}i1{!sQ3!}i5{Q2ZQ6{!|P$!#mq${!$=9$!$I'51Q2Q!|&':!#s8+7:!{'&;!~=;7!#^p%7<!#3r1!#s816{Q75!~=0m]S7=Q1RQ1RQ7;g03nl!~=-=!~=%40;!#>3B!~5/>!~5&?!ti$3!ti&@!~5'>!~53?!~5,@!~5>>!~5->!v0&AQ7<!~5,?!~5^Q2ZfV!~8~!~80!}6,B!}-$!y/$!s2$!y/2!xu$O3O2S7C!~KV!t,&1O3S7D!~@lE!|^J!uR&f0Q!u3%Q7?!|f1!so,!#s8-78!#55%FQ7F!#s8+28!{o$O2S7GQ3vQ2~!s6$S7H!#s2%7F!#s2'7HQ7GQ4<!s[%!#s+<!#rz}g041J!#rX&!$va$7O2O3S7I!$wCG7I!#s727J!#s7'7J!#s7NQ22f0!%NN$7KO2Q1{Q7K!#s@,!sK+1!sK&L!sK&L!#sS826fK!#sM@!#9M$7GO3!s4-H!#sM0!y5%!sJ$!#sM5!yA2!~,W!s%8fW!~B~!~B8!}8,M!}8'S7N!};dO!#:297D!vZ;!#:2'7DQ2ZQ7D!#Du+!s2$!#?C%D!#sH=7A!#7s%P!~#2!#Du17DQ7A!#9^-41mS7Q!#9^%4tg043<!#9^,Q!#9^%4K!$9:H2HO1S7RO1S7!%x_+7T!#9n%U!ty$?!ty&V!#9n&T!#9n2U!#9n+V!#9n=T!#9n,T!#9n%WQ7P!#9n+U!#9n`Q2ZfX!zU~!zUBXQ!#E;+X!#9y$!s1&fO2S7Y!#9nR!sw%!{N%Z!{>'S7[!{Q\\!#9f131!#9f8!u?&f0Q!u'%Q7!#p-0!so4!#sK9!v0+31!#E$&!soB33!so=!#E$$!sg=!}t1N!sQ3!}t13WQ7N!t%$NQ3Ug045ZS7]!wv$N!#Op'7N!#Op=7W!{~&^!t`1OQ3`g046^!}{,NQ7W!}{07eS7_!%#k&Rg0494!}{-_!}{&:C!#D[C!}k-`!}k&a!tk$U!tk&b!}k'`!}k3a!}k,b!}k>`!}k-`!}k&cQ7^!}k,a!}kdQ2ZfY!}n~!}n@!|r,dQ2SQ!xs&d!#P3+d!#A|%e!}vP!st%!}h%f!}h\g!#OjI!u1&f0Q!tu%Q7!#nw0!so4!|w;!uz'!#Oj+!soB!$ZK126Q2:!$ZKB!t4$!~,%!t+<!#FG/Z!#xQ$7hQ7hQ35!tC1;!t;$S7iO1O2S7j!#FD&h!#FD+jQ3!t~$3eQ2;Q3e!{I'!sm&f0!ty$35O3i2>1z!tQ$>!sW;f0!sR&!sM%S7kQ!%FP$35O2S7lQ5?Q2;O1g04;RQ2;!#G\u!$;'I!#GT$4!%@r,S7m!%@uB!t&O1BQ1|O1S7n!t2-!#GxI!$<#'4!#KR$o!$<&-!sw$!#GU3;fKO2S7p!#GX/2O6Q7ig04<WS7q!w6b!v=q!{k$!v5KS7rQ3eQ!u~1!sh$!u~0S7sQ!ux5!#JT,7[!|A+Q7j!#JI,7f!#J>7a!#?wL!s%OfZ!#7w~!#7wF!#6~+t!#6~&S7u!#7%Sv!#?H:f!vZ;!#?H+fQ2ZQ7fQ3U!$z\%!s2$!#WA139!#]8+39!#<Q%wO2S7x!#?`9c!#=s%!%_/07gQ3`Q!%#@,7fQ7c!#?^/=^S7z!#?^%7wg04>m!#?^,z!#?^%@<!#hRE!#JS${!#?f+|!#?f%}!tq$a!tq&~!#?f&|!#?f2}!#?f+~!#?f=|!#?f,|!v;%80Q7y!#?f+}!#?ffQ2Zf[!zp~!zpQ81Q2S!yI&!s2$!yI7O3O2S82!#?|L!s|%!{n$8!t:-4!{qK85!#?'2!$Up8!u4'f0Q!tm%Q7!%;Z0!so5:!so=!#>f$!sg=!}K1u!sQ3!}K5uQ2ZQ7u!$[o+7!%ic%!|~;8!%H`%86!|~1v!#g;17uQ80!|~0AKS87!|~/B!%1@,87!|~&C!%1@C!|v-88!|v%89!|v$}!ti&:!|v&88!|v289!|v+8:!|v=!s}$!|v&88!|v&;Q86!|v+89!|vjQ2Zf\!|y~!|yP!{x,<!s1$!y#$!s2$O2Q!|kL!sc&!|]$=!|]L>!{lJ!th&!|],89!{t1>!#Hb77iO2S8?!sz=!|h$!sr=!#HP-83!#HP$8@Q8@Q35Q8?!#H5%8@!#H5'8?!#H5/7kQ7lQ7iQ!#Bt-7rQ7s!#CR$N!#d%1!#@U084!tF+Q8?!#@U,8=!#@U6!u=2!#@Ul]!zh~!zhX!z$,A!z$'S8B!z'DC!#6098=!vZ;!#60'8=Q2ZQ8=Q3U!%UT%8=!$A='!s=$!#Xr:8;!#4M%D!y{2Q3`Q!%Y],8=Q8;!#68/E8S8E!$A=%3Ug04F!%4e,8E!#68%G!%4eD2Q2IO1S8F!#6@+G!#6@%H!tq$9!tq&I!#6@&G!#6@2H!#6@+I!#6@=G!#6@,G!#6@%JQ8D!#6@+H!#6@lQ2Zf^!zY~!zYbKQ!%[p'8K!$B5'!s=$O2S8L!#6VF!sk%!{F%M!{F'S8N!{I<O!#X{2!$2p8!tk'f0Q!tW%Q8H!z]1O!#@vI!u\'2|!#X{%!soD>!so=!#74$!sg=!}l1B!sQ3!}l5B!t%$BQ3UQ!${o$!s2$!%?z711Q4x!|,'P!{-&4wQ8P!{-&Q!~@<J!|M&R!u/1C!%%C18BQ8J!~@0HeS8S!#AR%8Qg04J!#d2,8S!~@&K!#d2C!~8/!#nw%8!uh$8H!ti&!#nw&8!#nw28!#nw+8!#nw=8!#nw,8!#nw%8WQ8R!~8,U!~8pQ2Zf_!~;~!~;`!}K,X!s1$!yq%X!#Ah$!yq/!y_$!#Kk$!#oaD!ss&!~@$Z!~@<[!|^J!th&f0Q!tI%Q8!#lz0!so5@!so=!}O%!sg=!}O1N!sQ3!}O16TQ8N!t%$NQ1H!%EJ%8NQ1p!}O3X!}=,!%$8&8\!}=<!#nK%8]!#3F1!%J>18NQ8!#nI0LRS8^Q1HQ1pQ8\g04Ma!}=-^!}=&O0!}=12K!tD$!#m|%8_!|p&2J!|p22K!|p,_!|p=2J!|p,2J!uc$Q8]!|m+2K!|msQ2Zf`!|p~!|ph!{x,`Q2U!yB'`!vR$5Q1o!#5C%a!yP7!}-%b!}-A!s~%!|x8c!#Jq2@f_Q8aO2S8d!|99!tr&f0Q!tE%!sy2Q!sy5s!soC1X!soI!#l|,1`Q1r!%ag$!#nA?!t4$!~8$!t+<g02@H!|C$[O2!wD$s!t#$g04P?!t4'O6Q8dfXO6!wb$Z!vA$g02ALS8ef_Q4>g01TKQ16Q15O1S8fQ1=O2S8gg01TkS8hQ!s9$!xY&4Q4>Q8gQ!s=0>!s=95O4S8i!s@7:!sW,!sF5!z9$4!s=71!s=82~!s=6!{>$!td72y!sT9w!sT9u!s=9s!s=6!}%$!to8o!s=6!}g$!s=5!~-$!s=5!~M$!tX8c!s=9a!s=9]O4Q4DQ8gO1O3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|O3S8}O3S8~Q8aQ3`O4O6Q8_f0O!#mp$4O7Q3YQ3>Q5=!&jw$90!zx$QBS91Q3=Q90Q1Q!#7]%1`!s5%O2O2!sp$1@Q8MQ2SO2g01R^S92f^Q8}!zM%!#8m$g00]WO2S93!s6$^g01OkS94Q1=Q3>!sp$6O6Q8V!tb04eQ2|Q35!|3$BZS95!&^x&!tD&A!#?-$92f]Q8|!{O%Q!t2'Q!t,&5O2O2S96!t0$!s\&U!s\/UQ2|!s\32|!tc,I!tc02!#YZ&8?O3!s@,Q3vQ3:Q39!vW$RHQ2;O1!t?&3!tu+[Q8{!}+%!tu4:!t?,:!t?05BQ35!t#'SLS97Q2;!#lv%4=!%5Y4!&>0$!#tj+!%4~EQQ3e!t0$O!$@r&!#t&8!$?Z%39O2f0!#Z,$i2?7!&4{%!s7$?O3!ul%7t!ul+ZQ8z!wc,!wP&7~!vu3!$#5%j!vu07]Q2yQ33!ut$TN!#~q&!t2&Z!$5O$92fXQ8y!#4^$!vx43!vx+!sY&S!sY/SQ2y!xl4y!yJ%8!tx%b!tx06FQ31Q2g!t`$UPS99Q!&z9%!t0&MQ2f!t0%WQ8x!#37$!t04g!t0%:!tf+M!uA+!s\%nQ31!uA41!uA+7V!v]4!$Bx$H!v]01@!$Hg&Q92fUQ8w!#7M$!t^4~!t$,@!ue32yQ2oO2Q99!wE$7!u`'6z!t$+TQ8v!#6^$!t$4o!wE/6z!wE+!sY%!wE'!w2'4!#4D0XQ1hQ2w!w2$VQS9;!&lt0O6Q6}fN!t&&l!~7+SQ8u!#9A$!t]4w!w?%<!t`+lQ6xO2Q8e!s\%6x!#5x&6u!v#4wQ1v!v#&!$n&76Q6ofJ!t#&]Q6j!t#%RQ8tQ6j!t#'!sC%!tz'!sC$!tz+!tg&6g!u~4JQ2uO2Q9;!$z|+6Q6`fP!sx&Q!vx+QQ8s!#;x$!ut4u!wS0!$~W$Q8e!sY&U!uq+Y!uq4s!zr$!uq$!',L&!{Z,6C!{Z+PQ8r!{Z,!{G,6C!tn+!sI%SQ2s!tn4s!tn+6M!{G3!%?h%>!{G3!%EB%Q92fNQ8!&ay$c!t$4c!t$,6!vz1YQ1nQ5>O2Q91Q1mQ5>Q1X!#;3+!s5$!yK%=!v;%0fG!uJ%5nQ5|!v_%MQ8pQ5|!v_'5y!t232kQ5cO2g01Q\!%]6'!sl%]!%aI$92fLQ8o!#?_$!u64k!u6+5j!t&04uQ1VQ5!#Dy$D\S9>Q1UQ5aQ1^!u;-aQ1^O!#=H&5`fH!tJ&N!}y%8efKQ8nQ2n!u8+Y!#9|21]Q5CO2Q97Q1\!%{M$!#9wo5C!#9wJ5C!#9w+!s+$!#9l$5QfF!uM&9!vq%8efJQ8mQ2i!uM+J!v[7!xk$!vV%!xk$!xX&5<!sw'4o!vF+IQ8l!vF/5!sw1eQ2aQ1NO2Q95!&:n16Q4r!sw+bQ2L!sw%HQ8kQ2L!~|-4b!{8+!sC%SQ2a!y$4a!y$+4k!|:3!&YM$49!|:3!&Y$%Q92fFQ8j!#E_$!t$4]!t$,1!#465!uT%!#46$!uU0!''=$LO2fC!s4+UO2fDO6Q3m!sp1DQ!&y5-3IQ2qO3S9?!s:-J!#R/$9@!s:-KQ3BO3S9AQ3PO2S9BO2S9CO2!#fD&MQ1=!sR%f0Q2M!#Oc+!&#3$MO2Q3GQ92fD!#K@53BO4Q8~O3S9D!#J5$!v94M!v9+3DQ9?Q9C!tH'q!tH0q!tH3qO2Q3I!tH%9D!#Ki$!t+4q!t+0@Q9B!#\a/!t+'3@!t+23@O2Q3J!t+,SQ3@!#>|3@!t+0AQ3P!t+'B!t+0B!t+3BO2Q3K!t+,UQ3B!t+4B!t+/3NQ3O!t+'!wZ1X!t+3!wZ$LQ8e!t+&W!{p&g02GgQ3Og02HBS9Eg02IES9FfEQ3zO!&x5%Q9EQ9F!&~F$3Q2Y!sC%!$:c%g02JS!&~b%g02K_S9G!sT&A!u<'!s7'?!vS'!s7'!#|7$>!s7,!''U%!s7,6!#IA&!s7'4!sH32!#Ei&!s7'0!#C_&!s7&!'-:$2~!s7,z!#KW&!s7'x!#A[&!s7'v!#>l&!s7't!#>'&!s7'!#<L'!s7'p!z-'!s7'm!#C3&!s7'!'2:%!s7,h!#9~&!s7'd!#=l&!s7'!&Ua%!s7,^!#4W&!s7%f!zF$2]g02Lf!s8$!wL$MnS9HQ2SQ9FQ4^O3S9IO7Q!s'-HQ2f!sC'!s6&i!s62L!s62n!ss,J!s9&O!sI/!t'0U!sS,K!s>+!s0$J!s'1I!s';KO7O4!s$,Q3QeO4O4i2@4HrempB212@i2A3Hh!$$D$Ai2B3Hh1!s3$Bi2C3Hl!s@%Ci2D3Hl!s@%Di2E4Hs2!sh%Ei2F3Hpr!s3$Fi2G3Hq!s[%Gi2H4HprA!s4$Hi2I3Hqq!s3$Ii2J3Ht!s3%Ji2K3Hq!#;p$Ki2L2R6!}2$Li2M2R5!s2$Mi2N3R17!s3$Ni2O3R1!sL%Oi2P3R1!sM%Pi2Q3R14!s3$Qi2R3R10!s3$Ri2S3R1!&_~$Si2T4regs!s4$To").
Qed.

    Lemma adlc_C : forall regs (S1v : Z),
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 S1v -> getr regs 12 = Z_to_bv 64 NEGB ->
      65520 <= S1v < two32 ->
      exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_combine + 0x98)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_combine + 0xb4)%Z)) : word) m rom)
        /\ getr r 13 = Z_to_bv 64 (if 65520 <? S1v then S1v - 65521 else S1v)
        /\ getr r 10 = Z_to_bv 64 65520 /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 11 = getr regs 11 /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      intros regs S1v R10 R13 R12 HS1.
      destruct (Z.ltb_spec 65520 S1v).
      - eexists. split; [|split].
        + stepb_tk F_1d698 D_1d698 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_1d6b0 D_1d6b0.
          apply mst_refl.
        + gres. unfold NEGB. apply zv_add_wrap. reflexivity.
        + post.
      - eexists. split; [|split].
        + stepb_ft F_1d698 D_1d698 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_1d69c D_1d69c. stepz F_1d6a0 D_1d6a0.
          apply mst_refl.
        + gres. f_equal. lia.
        + post.
    Qed.

    Lemma adlc_D : forall regs (C1 S2v : Z),
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 C1 -> getr regs 11 = Z_to_bv 64 S2v ->
      getr regs 12 = Z_to_bv 64 NEGB ->
      0 <= C1 < two32 -> 0 <= S2v < two32 ->
      exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_combine + 0xb4)%Z)) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64
             (Z.lor ((let c2 := if 131041 <? S2v then S2v - 131042 else S2v in
                      if 65520 <? c2 then c2 - 65521 else c2) * 2 ^ 16)
                    (if 65520 <? C1 then C1 - 65521 else C1))
        /\ keeps_cs regs r.
    Proof.
      intros regs C1 S2v R1 R10 R13 R11 R12 HC1 HS2.
      remember (if 65520 <? C1 then C1 - 65521 else C1) as F1 eqn:HF1d.
      remember (if 131041 <? S2v then S2v - 131042 else S2v) as C2 eqn:HC2d.
      cbv zeta.
      remember (if 65520 <? C2 then C2 - 65521 else C2) as F2 eqn:HF2d.
      assert (HC2 : 0 <= C2 < two32) by (rewrite HC2d; destruct (Z.ltb_spec 131041 S2v); lia).
      eexists. split; [|split].
      - stepi F_1d6b4 D_1d6b4; znorm. zval (if 65520 <? C1 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_1d6b8 D_1d6b8. stepz F_1d6bc D_1d6bc. stepz F_1d6c0 D_1d6c0.
        stepz F_1d6c4 D_1d6c4. zval F1 ltac:(rewrite HF1d; apply csel_lemma; reflexivity).
        stepz F_1d6c8 D_1d6c8. stepz F_1d6cc D_1d6cc. stepz F_1d6d0 D_1d6d0.
        stepi F_1d6d4 D_1d6d4; znorm. zval (if 131041 <? S2v then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_1d6d8 D_1d6d8. stepz F_1d6dc D_1d6dc. stepz F_1d6e0 D_1d6e0.
        stepz F_1d6e4 D_1d6e4. zval C2 ltac:(rewrite HC2d; apply csel_lemma; reflexivity).
        stepi F_1d6e8 D_1d6e8; znorm. zval (if 65520 <? C2 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_1d6ec D_1d6ec. stepz F_1d6f0 D_1d6f0. stepz F_1d6f4 D_1d6f4. stepz F_1d6f8 D_1d6f8.
        stepz F_1d6fc D_1d6fc.
        zval (F2 * 2 ^ 16) ltac:(rewrite (csel_lemma _ _ _ (65521 * 2 ^ 16)) by reflexivity;
                                 rewrite HF2d; destruct (65520 <? C2); f_equal; lia).
        stepz F_1d700 D_1d700.
        stepret F_1d704 D_1d704 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      - gres. reflexivity.
      - solve_cs.
    Qed.

    Theorem adlc_run : forall regs,
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 av1 -> getr regs 11 = Z_to_bv 64 av2 -> getr regs 12 = Z_to_bv 64 n ->
      exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_combine + 0x0)%Z)) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64 (adler32_combine_model av1 av2 n)
        /\ keeps_cs regs r.
    Proof.
      intros regs R1 R10 R11 R12.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2.
      pose proof (rem_range n Hn) as Hrem. pose proof (s2m_range av1 n Hn) as Hs2m.
      destruct (adlc_A regs av1 av2 n R10 R11 R12 Ha1 Ha2 Hn) as (r1 & M1 & A12 & A10 & A14 & A15 & A16 & A17 & A5 & A6 & A1 & K1).
      destruct (adlc_B r1 A12 A10 A14 A15 A16 A17 A5 A6) as (r2 & M2 & B10 & B13 & B11 & B12 & B1 & K2).
      destruct (adlc_C r2 (S1 av1 av2) B10 B13 B12 ltac:(unfold S1; lia)) as (r3 & M3 & C13 & C10 & C12 & C11 & C1 & K3).
      rewrite B11 in C11.
      assert (HC1 : 0 <= (if 65520 <? S1 av1 av2 then S1 av1 av2 - 65521 else S1 av1 av2) < two32).
      { unfold S1. destruct (Z.ltb_spec 65520 (lo1 av1 + lo2 av2 + 65535 - 15)); lia. }
      rewrite A1, R1 in B1. rewrite B1 in C1.
      destruct (adlc_D r3 _ (S2 av1 av2 n) C1 C10 C13 C11 C12 HC1 ltac:(unfold S2; lia)) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
        eapply msteps_trans; [exact M3 | exact M4].
      - rewrite V4. rewrite <- (adlc_val_model av1 av2 n Ha1 Hn) by lia. reflexivity.
      - eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2|].
        eapply keeps_cs_trans; [exact K3 | exact K4].
    Qed.
  End ARGS.
End ADLC.

Theorem s0_adler32_combine : S0_adler32_combine_stmt.
Proof.
  intros regs m rom retw a1 a2 len2 R1 Hret R10 R11 R12 Ha1 Ha2 Hn Himg.
  exact (adlc_run m rom retw Hret Himg a1 a2 len2 Ha1 Ha2 Hn regs R1 R10 R11 R12).
Qed.
End FXG.

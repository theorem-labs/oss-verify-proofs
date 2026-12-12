(*                    (P callee kits,          ): S6AdlerA carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                      (tablify value mode against        's AddrEP.v, then the dcache fact rename). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import D17b.P6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import D17b.P6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P6AdlerA () := KReplay.lz_vm "#$xhC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees5Hoare6ret_ok!t,,4Init5Logic2eq!t%Y8PropExec4getrK!uTD!vi>1Z!vb/!tk-4True01C!t'@4BvWf!sIA7Z_to_bv!ux83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tC;!vwU4D17b8P6AdlerA3FXG3ADL3rd1!vB29Datatypes4list01I4!tX&9micromega:ZM!s1';!tm%!tT$!z&/!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA!z+=6option!xV8!ut35!t~I5!t~E3!x9<8B!t<&!sH6!{f-CZ!sT$Checker_soundK!#5i:1!y0=bool00K!sFA1!tZA=!tZ0C!{x<4find!#3g;3add!#7{9x!~@>!x-'!#8E`3rdnC:!#:1UWorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!w4<3nat!{1>!sE$!{0E!#6XB2!#9U@;bv_unsigned!vrW7FuzzMem7byte_atI!sjV6CatSim6msteps!#=ibmkstC9!shU3cks7CkModel?adler32_z_model!t`W<RefMemcpyLib8keeps_cs!#<Dl8BA_range!uc[6CkWalk7lo16_le!vRc4lo16!tZchi!tZihi16!#5w9x01!yw`6regup!#50=mul!sC=pow!sC=ltb!sC=sub!v5dcsu!t0>lor!vR83and01K!~8e2!#LpH6bv_eqb!wl`7v_srliw!xYav_addi!sj`:step!tZ&9!~ZZ<!~Z&_code>W_!#4L+x0!s{jF!s{1!wn:?!s<2>!w~$!sE+8is_ecall!tcjD!tc0!#Pq=N00!#;,@5!yi$C!{D76eq_ind!sB88!sB%_r!|C<6shift!sF>modulo!zEcsll!zEa9!zE%lli!zDw4!zDw4!y\w4!y>A9bv_!#AC\!w42add!w4x8!w4w8!w4w8!{^dr!{^ir!{^yc!wPwc!wPwc!#ISWWalkTac>!vc$bne_ft_p!tnj?!vh01!#:gi?!vi01!#RJB2!tDjD!uB2!#L0_c_eq!#C+<eq!#CI<6eqb_eq!#W_H!#G,W5FuzzZ<mod_small_64!sm]9zc_eq_mod!z\_@getr_!#Hd$s_hit!#XN<prod!#XN>!sF$1!t[_A!t[0miss!xz`8!}0$lbu!}&x4!}&x4!|bx!y}^7z!#I>e5v_lui!#D6Al!x[gui!x[x8!x[x8!x[x8!uxxc!uxxc!uxxc!#qo?3!y~`7!{u%!#Rz`:!#Fa'w!wsw2!#>Nw!s|lD!s|2!#4J[4sx32!v_x!#8'w2!#8'w24!#7Abadd!#6yeadd!wQx!#6yw2!#6yw2!#Nqdltu!sj`!#WQ&t!#A'w2!#8Tw2!#8Tw2c!{~csub!{~f!#hIY!wQC3!#82w3!#82w30!#4Qcn!#4Qgn!#4Qw3!#8|w3!#8|w34!#HT;4l!v>{!#7iw3!#7iw3!#Gdw3!#66w3!#66w3!#]9w4!#4]w4!#4]w4!#4]W<Fuzz!sy$Lib;csub_nonnegK!$20?!$<L/2!#\kC5Psatz06!sOK2!tLN!$:4F3!y3x!#6?w4!#6?w!s|l!ux1!#5yw4!#5yw4!#5yw4!#5yw4!#5yw4!#5yw5!#5yw5!#5yw!s|l!ux1!~fx5!~fx5!~fx5!~fx5!~fx5!#RL`4v_or!#_q`step_or!wOx!#4=w5!#4=w5!#z>XSeq!#Vt%jalr!si_<!wO$jalr!$5jk!wT16!#5qw6!#5qw60!$=Ce!#yU]5z!|g[!#F@/>csub16_machine!t^]6z!#b@[!t_0<land_negflag!t]b!#VLX!#ug+!$8`Z!tQ,!#\JY!}$'9getr_zero!u?c!#bNX!w`1csub!y?ilu!vv^8z!#qR]!$&z%!si'!wg[!zq2o!|Pg;z!$72$!$'rZ!tb1hi!tbg8!tb&!#tnW!$Q',A!yR$sltu_shift!$Q|c9!sw+!sob!$W,$_len1_path!$Ez75proj2!~$XFuzzLib6lkeep!$-gW!$X3/<callee_sav!$\;]Lib?!$X|&_!th]!sr':!si%_up!ta`;!sm&ref!$[Td?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition KA : list reg := [1; 3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
(* [comment removed for export] *)
Definition LD : list reg := [1; 2; 3; 4; 7; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 12; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition LE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.
(* [comment removed for export] *)
Definition LB : list reg := [1; 2; 3; 4; 5; 6; 7; 10; 11; 12; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29]%bv.

(* [comment removed for export] *)
Definition AMREF : Z := AddrP.p_adler32_z__10c.  (* [comment removed for export] *)   (* [comment removed for export] *)
Definition AMREF2 : Z := AddrP.p_adler32_z__a8. (* [comment removed for export] *)  (* [comment removed for export] *)

Section ADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at RSEGS m).
  #[local] Abbreviation BS := (bytes_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  (* [comment removed for export] *)
  Lemma rd_amagic : rdn RSEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  (* [comment removed for export] *)
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  (* [comment removed for export] *)
  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  (* [comment removed for export] *)
  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG, AMREF, AMREF2; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma a1_run : forall regs (retw : word) (a : Z),
    ret_ok retw -> getr regs 1 = retw ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ keeps_cs regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P6AdlerA ()) [] "#,lCp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>g003jf1O1g004kS1?!sB%5ES1@f3g006GS1AQ!tI$6jS1B!t4$g007HS1Cg007dS1DQ15Q!sA&O2dO3S1EO2f2O3Q!sw$Q1@f4Q!sm$!sM$2Q!uF%FO1S1GQ1CQ!si&G!sd&HO2g008GS1IQ1;f2O!sq05!sq-1!sq$O1S1J!sn-J!sn&KO2Q!si$p,4adr0O2S1L!sq/6!td12!sw$!ve&MO1S1NO1S1O!t%-O!t%&P!t%'!uo,S1QO3g008mS1Rg009HS1Sg009dS1Tf5!uJ$:BS1Uf!t?/!s%~!s%p:!v4%VO1!s$1S1W!s93!sI5X!sIC!s$ES1YO2O2Q1S!w8'p,4len0!vv%^!xQ&Q1>Q!{=$;lS1Zg00<LS1[!zq$=8S1\Q!s3'XS1]!sP%>6S1^Q1>f2O2f1g00>TS1_Q1>O1O4S1`g00?2S1a!s8$g00?PS1bg00@4S1c!s;'@_S1dg00A>S1eQ1eg00A^S1fg00B>S1gQ!sQ&Q1dQ!sG$Q!sB%bS1h!tU%CMS1i!u5$!yg,jg00D0S1kg00DWS1l!sF$2!sF+mO4g00E:S1nO7g00EZS1oQ1e!ta$F<S1p!tF7Q!t]9Q!tX$Q!t3&3O2S1qQ1kQ1qO4Q1nO7!s^Bqg00F`S1rg00GGS1s!s<%Q1mO3S1t!sk&O7O8g00Gj!sq,fO2S1ug00HLf0f2g00I>S1vg00IXS1wg00J8S1xO2S1y!}r$!s9$Xf0f!y#$xO3dg00KD!t>$Tf1O3O4S1zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!yl%!z:-f1O2Q1RQ1Sf!s2&U!yQ$KcS1{f1f2O!s$$pB1000pB1123!s+$4f0!zu&!zn&f1O3i257__arith!tY$!#31$L@S1|Q!#8;%8O1S1}O1S1~Q1~!tH$?g00LZS20Q1\Q1~O1S21O1S22g00M<S23g00N=S24p,1mQ1Lg00OfS25g00PES26!{D$27g00PdS28Q21g00QFS29Q1~f0Q1Z!s|&:O3!#7#-IQ1;g00QfS2;Q1}f0!}M%!s=&RPQ!t@%!#6q&3S2<O2S2=O3O2S2>i261b!vt$6S2?O2Q1|Q1~Q2?!s/$=!s%$Rg00STS2@Q24g00TXS2Ap,2fxf<Q1A!#6s&!#4L-1!s%$!s82!sD2!#7~$2BO1S2C!#3_,2DO1S2E!s4'FO1S2G!sD,HQ1CO3S2I!uL%3romO5Q!t_'0f;!s>/O3!wb%!#9V%0!#9V&G!sk&JO2S2K!vL+UZS2Lf:Q29Q1>Q2<!w;$>O1O3S2M!yY$3g00VjS2Nf<!w0%O2i271r!v`$7O2f0!v\$>!tE&22Q27Q!x<$!s{$~f1Q!x/7Q!x&%1!x&$2=O3!wD/Q!w?$!uY+@Q!ur<?!ur;!uZ'Q2Lf>Q!uB'Q2Nf@!u='!u8/!u/73!u/?4!u/+g00X4!z''1!}J%Q1TQ!z4%OQ1U!vv$BQ1VO1S2PO2S2Q!|o$YGfA!sX-g00ZNS2RfAO!~/$SQ!s2%!#?N&!s%F!yr%S!yR,T!s1,U!s1,!tW$WO2!tT$[SfB!tT1\ZS2XfB!tT+!s2$Q!sW+]_!wo;F!wo=E!woGD!wo&S2Y!wr%F!wr1g00^9S2ZQ!s%dfE!#CJ0MO1S2[O1S2\!|7&]!te'XfCO1O2S2^O3S2_!s^,2CO1S2`!sV&a!|b+_=S2bfCg00_ZS2c!#31&!~\&d!#3A,N!wW'eO2S2f!uq%gO3S2hQ2JQ1QO3S2iQ!t&'Q2R!tZ'jO3S2kQ2J!zA$S2l!te'J!t]&m!#DK,WO1S2nO2S2oO3S2p!sR'O!sR&q!sR-2!s%R1!s%~11Q2!#Cu3!s$;S2r!sKE!s$1S2s!s3/tO2S2uO3S2vQ!v^0!uf-!|T'S2w!s,%xO2S2yO3S2zQ!vg0!u;/!t50{O2S2|O3S2}!xS$!sX%{!xK&!#3=%~O2S30O3S31!xm,1w!#C/$`7S32Q2xQ!sM%3!#>R&Q1Tn010!s#$20000S34O2S35O3S36Q!za-`TS37Q1TQ34!z3$38O3S39!u8-wQ1>Q33Q2{Q1Ti281cn01128!t%$100O2S3:O3S3;!tn-B!yJU!sVF!xGU!s$'S3<O1S3=O2S3>O3S3?!w8+g00a1S3@Q2~O1S3AO2S3BO3S3CQ!~Y+1{Q3A!~_,3DO2S3EO3S3F!y7-!vH%!wV$!sH%G!wV>HO2S3IO3S3J!t6,2bQ3DQ2cQ!~{&9O1S3KO2S3LO2S3MO2S3NO3S3O!tE,!x,&H!x,%PO3S3Q!wP<3<!v2/RO2S3SO3S3T!u=4GQ3R!u,%!xZ2UO3S3V!sV,2bQ3@Q3DO1Q!tt%WO2S3XO3S3Y!w'/b6S3ZQ3WQ3A!ty%[O3S3\g00bSS3]!#971E!#971S3^!sB'Q3\fD!sB1_!#@{0Q3\Q2JO2S3`!ts'LfCQ2!v^$aO2O3S3bQ2NfEQ3\O2S3cO2g00bnS3dQ24Q!t:-1wQ1=g00d2S3eQ1!#UG&2\!#T7+2\!#T7$3f!#6M&T!#TT,T!sC&gO3S3hfE!#9i$3fg00d_S3iQ1@fEQ1HO2Q2;!t/,3K!sj,3K!sj&j!#@J$!ya01g00edS3k!#Ee%2H!s_';Q2H!s_&l!xv$7O1S3mO2S3n!#=2/3_Q1vQ20Q1!|3$oQ1o!s1$O2S3pg00fh!v&%24fEQ3l!sb,g00h0S3qQ3fQ1HQ3jg00iEQ1v!#M-$jZS3rQ3qO1!v}$kZO=g00loS3sQ16f0O1Q16f1!#?Y%?Q16f2O1f1f0!#BG%>Q2;f3f2!v:$f3f1!x%%t!#L:$!sI,2f1!sI%2f0!#C+'6f3O1!sA$3!sV%S3uQ3t!sB&4O1!t$$!sB&g00mMf2!tJ%f0n20!w&'1!}f$000i292b!#?e$9i2:2b!#N]$:i2;1n!s1$;S3vQ!uR43upB1129!s+$:!s+$;S3wf0!|{$!#Ja11Q!#If,3x!#=,$3yQ3kQ2IQ!x'%z!w#$>Q3xO2!uz+!~h$y!y[&;Q3zO2O3dO4i2<1HpB212<!|,'!tA$!t&$!y=&3x!y=&{Q3nO3g00n1S3|Q1<Q3yQ1<!}Q1Q2ZfGQ2]Q!zz%G!|x&}!z}5O3!zn%f0!#D96!#C2U!s%5!tX%!~B&XfE!zs%~O3S40!#Ad,bfEQ!#B4%41O3S42!#B4&!#B1/!se$O3!#B'&Q2mQ2oO3Q2qQ2u!s6&y!s6&|!sN%!#8n'!se%!#=K$4!#JJ$!#=E0!#8h%43O2S44!#8h<45!sc1!#8-$!s<$!s>$!#=/044!#=/$!#7N2!sh%3>!tt/3@Q43O1S46!sF%!#:|,46!v],47!sE%!#:v647O2S48!u4>9!t&12bQ47Q3L!u4'!#:T0!sT$!tz'S!tC548!#9|8!sP/!#9v$47!#9v&4:!x2'!t8&ZQ4:Q!uj$2O3fF!#90/4;O3!#UX$g00nMS4<!#OE'fDO2S4=!{f?f0Q3K!t<$3y!{I0!s},Q!sx-g00nkS4>g00oKS4?fD!vf$XO1S4@O2!sr$S4AO2!tB<f0!t:D>Q2XfDO1!s0$!u-8!uT%0O2S4B!su9i2=1z!sz$=Q!#;X$!sj-F!}$0D!|A%S4C!so3!#<0/Q!#<'/`!#<',`!#4&$4DQ3gO3S4EQ4CQ2ZQ4CQ4Dg00okS4FQ1@Q4C!#;l+0!#Nf$4GQ1AQ4GQ2e!sx&!s2$!sx&HO2S4IO!#;w3Q3kQ3{!#6K$4J!#4Iy4C!#4,/D!#4,%!zW&!#4#2D!#4#`D!#4#'KO!#4#<!yt$L!}q>MO!#4#6M!#4#9L!#4#PKO1S4NO!#4#3N!y\+S4OO!#4#<OO2S4P!u4>QO!#4#3O!#4#<Q!#4#AP!#4#KO!#4#'RO!#4#3RQ!uj$2S4SO3S4T!#XL0Q3pg010oS4U!#B@&Q4CQ3{!#BA-126S4VQ4DQ1HQ4Hg013K!#BA$Q3rQ4V!#B<$14`O=Q3vQ!#?@:!#?C$FO1S4!#p4'S4X!#?H$4Y!{{$y!{{&Z!#?H%4X!#?H14Y!#?H'4ZO!#?H$!#?C5!s}$!#?C%4X!}E&[Q4JO3Q!#?>$4Y!#5:6Q2ZfH!#3e/F!y/%\O3S4]Q2aQ!~j&]Q2J!tY%!~b1O3O2S4^O!#?\~!tW%!~9+F!#?@'_O3S4`!#ZN'4a!~B0F!~BaF!~B+b!~B>bO2S4c!|4>d!~B8d!~B:c!~BQbO1S4e!~B5e!x9-f!~B>fO2S4g!u4>h!~B5f!~B=h!~BBg!~BLf!~B+i!~B5iQ!uj$2O3fG!#?C0j!#>D13}!{\8!{@'f0Q!zy%Q4Y!#=&0j!#?56fEO2S4k!syC2e!syH41!so=f0!sg@!#>a042!sQ3!#>H7H!#>-%lQ42!t7$2!s:$k!~=$2Q3gO2g0165S4mQ10Q1NO1S4n!~J$n!y8,!#>3$!s7+!#3q%oO!#S-21!#>5$4[!#58%p!#A&1!#70$6]!#7,+2Q4[!#7,/7dS4q!u-%Q4og0199!#7,,!#RC%1:N!#7,@1Q!#6}-r!#6}%s!tk$Y!tk&t!#6}&r!#6}2s!#6}+tO!#6}<r!#6},r!v2&uQ4p!#6}+s!#6}9Q2ZfI!#7$/G!}m%v!#3<-2bfGQ2!}d$wO2S4xO3S4yQ2J!x-'y!#XX-O3S4zO2Q4mQ!x/6!#7X${O!#7X{!tg%!#78$|!#78/!uQ&}O3S4~!#7>ZG!#7>&50O!#7>;50O2S51!#50<52O!#7>5!s<$!#7>551!#7>O50O1S53O!#7>253!xO,54O!#7>;54O2S55!u4>!#P_12bQ54!#7>;56!#7>@55!#7>J54!#7>&5!#Qj%!#7>,57Q5!#W#&H!#7>/58!#6M2@fHQ4zO2S59!#5\8!{C&f0Q!zi%Q4s!zj0!sy,S5:!#7K-Q1TO2S5;Q!s=3{!|'$!#4e&!#OZ8!tF%!#6|$!t>;!#6|2a!sQ3!#6|04EQ4a!t%$aQ4Dg01;cS5<!}k$aQ4DO2Q!#MI3!#6:&u!#4M$5=!#8V1!#6:$<g!#6:+aQ4u!#6:/=nS5>Q4D!s%$Hg01?C!#6:+5>!#6:%@X!#FAC!#FJ-EO1S5?O1S5@O1S5AO1S5B!#6Z'5C!#4%$5D!u3$s!u3&!#b|$>Q5C!#6Z15D!#6Z'5E!#6Z<!s}$!#6Z%5CO2dO3Q5=!#6W'5D!#6W<Q2Zf!#lZ-XfH!#DA&!#6W,H!#P83S5FQ2aQ!wl%!s2$O2Q!#Fb{!t;%!t]&R!tq'S5G!#5w&S5H!#5zRH!#5z'IO!#5z<IO2S5J!#3l=!#R;1!#3T%K!#5z9J!#5zPIO1S5LO!#5z3L!wo+S5MO!#5z<MO2S5N!u4>OO!#5z3M!#5z<O!#5zAN!#5zKM!#5z'PO!#5z3PQ5!tP&f!#p}05Q!#DN2x!{@8!zZ'!#F:+5!#qR/Q!so4!tK%4>Q4?Q4wQ1YO2Q2eO2S5R!#5\9!t2$f0!t&D>!#<~&!#^95!tw&4B!sl>!#^'24~!sQ3!s@-!#C_4!#4'-S!#3+,S!#B`$5T!#7h1!#66$Am!#66+!t>1g01C8Q1PQ1H!t<$0Q2[O1S5U!tD01F!tD,V!tD&5UQ5V!#4J%Tg01DN!#qJ&1EdO2S5Wg01FD!#;D+IQ2qO2S5X!s6$!$?}$1GZS5Yf0Q1@Q!~\$O!$@1&!x=1Q!sZ+Q5YQ1@fJ!ss$f0!sTEf0Q1Q!sM5wg01H\S5ZQ4?!|_,YO2S5[Q5[O2!{k$?Q1wf0!sb3!$EJ'!s1$!t6%Zf0!t\1=Q!$A;%R!sI,1!sI+!#8e$!#s@$S5\!#ss-!#tJ,!s[$!#t#$!s~%1!~D$]Q5\!sF,3!$C]'!#sm&1I9!t9%!#sk:>1m!tr$>!s+$;!tx&5]pB1!s;$112;f0!u\,!s-'ZQ1[O1Q!$J5%Q!$Il%Q!$Ib%!$FnAjg01IYS5^Q1j!$GH'uQ1z!$EG$!$E;$!$E2$!#;{%!tN2O3f!sL%5O3!#;|%5[g01J@!tpM!$IWV!$K+$TO2S5_Q1k!u5/!ugAQ1r!sd'!yo$`!$IJ'!uo=!$<~&!#C<'Q1U!z^0O2!u|+2O6!{u$Q!{H$g01KG!vR4!sJ$XfBO6Q1@Q4~!|r$g01LKS5afIQ29g01MXQ16Q15O1S5bQ1<O2S5cg01N8S5dQ!s9$Q2aQ4}O4Q29Q5cQ!s=,JQ1QO4S5e!s@4aQ4x!sW6]Q4vO4Q1ZQ5cO1S5fO3O3O3S5gO3S5!$9A%Q5WQ1vQ3oQ28!~2%O2O2O6!u=,q!u=$NXS5ifIQ5hQ2qQ3pO4O6!#Ce-3kQ5D!#Bu%j!#B=&S!#C<%k!#C-&S!#C-2j!#C-+kO!#C--O@!#7f5k!#G2=!#W0'4zO3!u/$ZQ4~Q1H!#</&;Q1}f<!#VK:5k!u3&l!#8#7Of!#8#/k!#8#/Pl!t5$K!#Rm&T!#Wq,!$+`%5mf<g01RBQ5Wg01SX!#7U/!tG$n!#6K%22Q23!$Ks%!#Kl%!#Sr-T!#|z'Q25Q!$ME$!$Ev/=!$Ev%S5o!#7V2L!t1<1T!sv0!sa5!#Ay%!$Wt'!}\$p!#=z$!sx2f0!sp91>!#3=4^Q1>f1O2S5q!#54IqQ5^Q!$Tr'5_O3!#5:A!tL$3!#98&>f0Q1{!uh&O!$R[$3f!$RT&O!sZ%5!sQ%!uc'5!#Yb&>!$Zk-!ve24B!wV:>!$JN'!#:M$f9Q5pf0O6!#6Y%3k!w_$T!|u$TnS5r!w'/O6Q5nfC!}E,mO2Q!}@+m!}@&O?!#mDC!#Mi$!$?Y'S5t!}S&uQ5l!}V't!}V3u!}V,lO!#M^<t!#AX,t!{X&vQ5l!#Ma+uQ!#Ma>Q2ZfK!#Md/I!#Md5I!#vv@!sY&S5w!#G=+!~T%>!#G<%!#Mwq!t7%!#\V-S5x!#M]JI!#M]'yO!#M]<yO2S5z!#KO={O!#M]6{!#M]9z!#M]PyO1S5|O!#M]3|!wh+S5}O!#M]<}O2S5~!u4=60O!#M]3}!#M];!sT$!#M]>~!#M]K}!#M]&6!#q}'!t8&ZQ61Q!uj$2O3f!$#7/S62!#5l12!$,#7!y-%!#LQ$u!z00!sg-!#:{05H!sQ3!#:{7K!#k,$63Q5H!t7$HQ1Kg01V0S64g01W3S65Q!#k&%2!#Jl%S66Q1AQ66!$?,+!s2$!}]%67O2Q1OO2O1!#;]7v!#;]$68!#M|1!#;]$WSS69!#;`'5HQ5v!#;`/XYS6:Q1KQ67g01Yo!#[n+6:!#[n%[EO<!#k&@!#4c,6;!#4c$6<!tk$!#][%6=!#4n%6;!#4n16<!#4n'6=O!#4n;!s}$!#4n%6;!v7&>Q68!#4n'6<!#4nBQ2ZfL!#4q/J!#4q5J!#4q@!sY+!#Z<%6?Q2mQ64Q!xE%!x81O3!x%-!#52o!tE%!#[[-S6@!#5#BJ!#5#&6A!#5#<6AO2S6B!~q>C!#5#6!s<$!#5#56B!#5#O6AO1S6D!#5#36D!wv+S6E!#5#<6EO2S6F!u4>G!#5#36E!#5#<G!#5#@6F!#5#J6E!#5#'H!#5#4HQ!uj$2O3fK!#5#0I!#Cm74?Q6!$C<$OO2S6J!#L}%!{h8!yA$f0O3Q6<!#5B0I!#5B:x!sQ3!#5B7P!#5B%KQ5!#6S$xQ1P!{q61!$Z$1!$[`,S6L!#5G+6L!~6&M!#5G?6>!#3Z%N!#7`1Q3pQ!#5B-xQ6>!#5B/\[S6O!tr$Mg01^1!#5B,O!#5B%_G!#5B@!#5H'@O1S6PO1S6Q!uC,R!#5R%S!tv$<!tv&T!#5R&R!#5R2S!#5R+T!#5R=R!#5R,R!vB&UQ6N!#5R+S!#5REQ2ZfM!#5U/K!|]%VO!#5X0K!$00&6WO!#5[8!s_&XO3!#B=36YQ2q!xs6!xW$!#5fy!tB%!#5[$Z!#5[&S6[!#5^:K!#5^'\!#5^=\O2S6]!#3P=^!#5^7^!#5^9]!#5^P\O1S6_!#5^4_!x#-`!#5^=`O2S6a!u4>b!#5^4`!#5^<b!#5^Aa!#5^K`!#5^'c!#5^4cQ!uj$2O3fL!#5^0d!#5^<g01`]S6e!$_f$6f!#5k%g!#5k?YQ2q!#5k$S!#3M0d!#5k96@!sQ3!#5k063Q6@!t%$@!#Cy$a;S6hQ1@!s7%!$&o5!#5j-T!#5j-i!#WD+6i!~N&!$\:4!#5e&U!#3m%!#Yq06I!#D-$b@S6l!#5j'6@Q6U!#5j/cHS6mQ1KQ1KQ6jg01d^!#5m,m!#5m%f4!$05B!#5]-n!#5]%o!tn$S!tn&p!#5]&n!#5]2o!#5]+p!#5]=n!#5],n!v5&qQ6k!#5]+o!#5]HQ2ZfN!#5`/L!|_%rO!#5`0L!#5`'sO!#5`8!s_&tO!#5`3!#4A+uQ2mQ!xy&u!#Uu$!xy/!x]$O3O2S6vO!#Rbl!tE%!#5`$w!#5`&S6x!#5c2L!#5c'!#RD=6yO2S6!#RD=6!#RD76!#RD96!#RDP6yO1S6!#RD46|!x&-!#RD=6}O2S6!#RD=7!#RD46!#RD<7!#RDA6!#RDK6!#RD'7!#RD471Q6!#RD&M!#5c/7!#RD3!{_9!z8'f0Q!yq%Q6o!yr0!so4!tK$g01gJS73Q4?Q37Q2nQ3KO2Q4@O2O1!#6N:u!#E;'!t1<!#6N1[!sQ3!#6N1KQ6[!t%$[Q1P!|N'[Q1P!#6I42SO1S74!#65+74!~~%75!#65;q!#4E$76!#8M1Q3pQ!#60-[Q6q!#60/hIS77Q1PQ1PQ75g01i_!#60+77!#60%k5!$OFE6PO1S78!#68'79!#68$7:!tq$o!tq&;!#68%79!#6817:!#68'7;!#68<!s}$!#68%79!v8&<Q76!#68'7:!#68KQ2ZfO!#6;/M!}7$7=O!#6;0M!#6;&7!~-'!#6;2!s_&?O!#6;;!#4q'7@Q2q!xs&!s2$!xs2!xk$O3O2S7A!#6Cj!tB%2|O3S7B!#652M!#65&7CO2S7DO3S7E!#6;8!sH%!#QJ=7G!#6;67G!#6;87F!#6;O7CO1S7H!#6;37H!x&-I!#6;<7IO2S7!$2F=7K!#6;37I!#6;<K!#6;@7J!#6;J7I!#6;'L!#6;4LQ!uj$2O3f!#P6/S7M!#6;2!#io8!z0'f0Q!yi%Q7:!#500M!#Ei7!#66$1{Q2tQ74!#66B!t4$f0!t+@!#661x!sQ3!#6604lQ6!#79$xQ1Hg01lKS7NQ1@Q6x!$>p$!s1%1H!#5q:7!#Qo%7O!#7p1!#E$$mNS7P!#5v+xQ7<!#5v/nTS7QQ1H!$^A$g01oj!#5v,Q!#5v$21@!#E$B!#5n-!#S_%7S!tn$:!tn&!#S_&7!#S_27!#S_+7!#S_=7!#S_,7!#S_%7UQ7O!#5n+S!#5nNQ2ZfP!#5q/N!|m%!#Sh2N!#5q'!#Sh:!s_&!#Sh5Q!#n|9S7YQ2JQ!xY%7Y!$?]$!s1&JO2S7Z!#5ng7Y!#5`2N!#5`'[O2S7\O3S7]!#5`9!sH$^!#3R=_O2S7`O3S7a!#5f3_!#5f9^!#5fP[O1S7b!#5f4b!ww-c!#5f=cO2S7d!u:>e!#5f4c!#5f<e!#5fAd!#5fKc!#5f'f!#5f4fQ7!#Tr%f!~50S7g!#4u17?!#4X8!yu&f0Q!ya%Q7!#Rm0!so4!#q29!zf+7X!%+,%!soC7D!so=!#6:$!sg<!#6:07E!sQ3!#6:1EQ7E!t%$EQ4Dg022VS7!#?Z$E!#Tr$!s1&!#6:<!#T<%7i!#7t1Q3pg023ZS7j!#6:'7EQ7!#T</24aS7kQ4DQ1KQ1Hg0267!#6:,k!#6:%7M!$N7I1Q5?O1S7lO1S7mO1S7n!#6R+o!#6R%p!u-$!#TT%7q!#6R&o!#6R2p!#6R+q!#6R=o!#6R,o!#6R%rQ7i!#6R+p!#6RQQ2ZfQ!#6U/O!}\%sO!#6U0O!#6U'!#T>%!#6U3!s_&uO!#6UK!#5D2O!#5D'vO2S7wO3S7xQ2aQ!y>&x!#U7$!s1&JO2S7y!#6wd!t1%!#4;5!tS$!#TF=7{O2S7|O3S7}!#6O3{!vK%~O3S80!#6U3!#TRP7vO1S81!#6U381!ww,82!#6U<82O2S8!%FP=84!#6U382!#6U;!sT$!#6U=83!#6UJ82!#6U&85!#6U385Q!uj$2O3fP!#6U/86!#5d2!%6Y7!xH&7hf0Q!y?%Q7!$ic0!so47\!so@Q2yf0O2S87!srG`!sr=!#6X$!sg<!#6X1a!sQ3!#6X4a!t%$!$]^$28cS88!|5$aQ3g!|@&!$]i$!#6X9r!#4P$89!#8:1!#6X$9fS8:!#6X+aQ7r!#6X/:lS8;Q4DQ3g!tO%<B!#6X+8;!#6X%=X!#ElC!#6@+8<!#6@$8=!tn$p!tn&>!#6@%8<!#6@18=!#6@'8>!#6@<!s}$!#6@%8<!#6@$8?Q89!#6@'8=!#6@TQ2ZfR!#6C/P!}J%@O!#6C0P!#6C&8AO!#6C8!s_&BO!#6C[P!#6C&8CO2S8D!t//!~s0!sE$E!~s>FO2S8GO3S8HQ2aQ!yi%8!$gD$!s1&2aO2S8I!#7'a!t-%!#3i/!tJ$JO2S8KO3S8L!#6@28E!#6@6S8MO2O3S8N!#6F78CO1S8O!#6F4O!wz-P!#6F=PO2S8Q!vQ>R!#6F4P!#6F<R!#6FAQ!#6FKP!#6F'S!#6F4SQ8!$_%%fQ!#6F0T!#Sl2@fQ!$lk$8U!{m8!xx'f0Q!xd%Q8!$iy0!sy47|!so@Q1@fR!tA$!#F-%!svC5;!tgDG!tgI~!so=f0!sg@!#7E080!sQ3!#7E06KQ80!t%$0Q1Pg02>nS8V!|O$0!#V3'!sB$!#7E:8?!#5U%W!#9#1!#7E$@1S8X!#7E'80Q8?!#7E/A7S8YQ1PQ4D!tO%BM!#7E,Y!#7E%Cc!#e'E7mO1S8Z!#7M+[!#7M%\!tv$=!tv&]!#7M&[!#7M2\!#7M+]!#7M=[!#7M,[!#7M%^Q8W!#7M+\!#7MWQ2ZfS!#7P/QO!$9]4Q!$9]@!sY+!#7GXQ!#7G'_!tH1!#3q/_O2S8`!#3q=a!sc1!#3Y%a!#9U$bO3S8cQ2qQ!z$&c!#WZ'!s=$O2S8dO!#7\]!t'%!#4\/`!#FRBS8e!#750_O1S8!#SV%!#75-f!w_+S8gO!#75<gO2S8h!vB>iO!#753g!#75<i!#75Ah!#75Kg!#75'jO!#753jQ8!yt&fR!#750k!#4Q18K!#4Q8!xG&f0Q!x3%Q8\!~w1!so32|!so@Q8b!#6|&!soB!u<$g02E9S8lQ8JQ2{O!$+5:!t+$!#6H$!s|@>Q8MQ!$ne6!tm%4B!sh>!$ne28N!sQ3!#GQ38N!t&$NQ4D!$;V9!%jhR!%xh'!s$=S8m!$<:+8m!#5$%nO!$<:>8^!#6L%!#wp08T!$<:18NQ8^!#8?/EWS8pQ4DQ8ng02Fm!#8<,p!#8<%HC!$JVB!#84-q!#84%r!tf$\!tf&s!#84&q!#842r!#84+sO!#84<q!#84,q!v2&tQ8o!#84+r!#84ZQ2ZfT!#87/R!#3V$uO!#8:0R!#Ha'vO!#8=8!s_&wO!#8@[R!#8@'xO2S8yO!#8C:!sE$!#Vp=8{O2S8|O!#8F4!#Vm$8}O!#fA38!#Vj7S8~O2S90O3S91Q2a!{q6!zq$!$>Td!t,%3>O3S92!#8N0xO1S93O2S94O3S95!#8T/93!w|,96!#8T<96O2S97!vS=98!#8T396!#8T;!sT$!#8T=97!#8TJ96!#8T&99!#8T399Q9!%6P&!#dd/S9:!#6r6!$Jt%6eQ11Q2wO1S9;O1!$<<$9<!$<<>!wF$!#7,$r!x,0!t7-!#6C1e!sQ3!#6C1lQ8eQ2ZQ8eQ1H!#o|%!s2$!#?H%e!#FJ>t!#3D$9!#H+1kQ3pQ!#uR,8eQ8t!#5+/IYS9>Q1H!s%$Pg02J!$X_,9!%5O%2LE!#f>F1Q7lO1S9?O1S9@!#5?'9A!#5?$9B!ty$!#Xd%9!%6_$>Q9A!#5?19B!#5?'9C!#5?<!s}$!#5?%9A!#5?$9DQ9!%5B+9B!#5?]Q2ZfU!#5B/S!|D%EO!#5B0S!#5B&9FO!#5B8!s_&GO!#5B[S!#5B&9HO2S9IO!#5B9!sE%!$%1=9KO2S9LO!#5B39K!u:%MO!#5B39!%4W9S9NO!#E]+9OQ!#ws'!s2$!zu%9O!#G?$9PO!#G?W!s}%!#54'9HO1S9QO2S9RO3S9S!#540Q!wn-TO2S9UO!#57:!sE$V!vH>W!#574T!#57<W!#57AV!#57KT!#57'X!#574XQ9!%aO%f!%1d/S9Y!#Fe2!#f<8!wm'f0Q!wY%Q9B!#4o0!so390!so@Q9I!#Fe%!soC!wm+8xQ8~!#6Y<O!#u{&!sw<S9Z!tk'4Q9Z!#6h195!s`3!#6h03hQ95!t8$5Q3f!zq'5!#6h'!s=$!#6h:9!%#7%9[!#8E1!#6h195Q9!%6%/2M[S9\!&#o&fg02O!$Z,,9\!#6h%PG!#fNB!#6X-]!#6X%^!ti$B!ti&_!#6X&]!#6X2^!#6X+_!#6X=]!#6X,]!#6X%`Q9[!#6X+^!#6X`Q2ZfV!#6[/T!#V05T!#V0@T!#V0`T!#6R'!#UK1!#3,/aO2S9b!#3,=c!sc1!~m&c!u-'!#6I1b!#tQO9aO1S9dO2S9eO3S9fQ2]!zn'f!#6a+fQ2]O2S9gO!#6aT!sz%!#6@+d!wS+S9hO2O3S9i!#6@9hO2S9j!v9>kO!#6@3h!#6@<k!#6@Aj!#6@Kh!#6@'lO!#6@3lQ9!%gs%fU!#6@0m!#5O2R!#4N8!wL&f0Q!w8%Q9^!~j1!so4E!so@Q9e!#6@&!soCU!so=!#60$!sg;g02Q]Q9Hp-0p-!&`G%Q29Q1[g02RjS9ng02SVS9oQ1>g02T?S9p!sJ$5!%+q'1S9qO2S9rQ!sL$Q!sG,6O1O2!s6'6O2S9sO3S9tO3S9ug02ThS9vO2!%09&O3!%0;+`!%01+b!%018!%<dU!%<Y%!&_2&S9wg02UTS9x!s[7f4O6O7Q!&`[%!tVvm!tV+yQ!tQ:5!tQ1!s{F!&`r&S9zO8O8!%30@!s+$4i2?4__p!&7}$?i2@4__p!sH%@S9{!y20!%?2&f0O2S9|!%DU$!s:'2O2S9}f4O2!%?W&{f2f3O2S9~O2S:0!&_r'!&_x1!s+$?!s+$@S:1f0Q2Q!&UT%TO!&S~$Q2<!s5&fBfC!%3X%5!tL-Q9Q!tF%9QQ9HO2O2!#>>2i!{n3!#>>063Q9i!|F$iQ1K!$/,%!s2$!#6N%i!#>>>`!#<S$:2!|x2Q3pQ!$5@,9iQ9`!#>>/V8S:3!$bV%3fg02WN!#>>+:3!#>>%Xd!#mGE9?O1S:4!#>F':5!#>F$:6!tq$!#]y%:!$6H$>Q:5!#>F1:6!#>F':7O!#>F;!s}$!#>F%:5!#>F$:8Q:2!#>F':6!#>FcQ2ZfX!#>I/VO1O2S:9O!#>L0V!#M~&::O!#>O8!s_&;O!#>R[V!#>R&:!s'$!$U7/!#;B-!sE%>!#;B<:?O2S:!$$8/!#;,$:?!u:%AO!#>[3:>!#M~9:BO!#>^8:<O1S:CO2S:DO!#l]0:C!vi-EO2S:FO3S:GQ2m!{X&!s2$!{X%:G!#?$$:H!#?$R!sw%!v?6!tA$I!v?>JO2S:KO3S:!%,x-bQ:!%$&&S:MO3S:N!#>g2:J!#>g@:I!#>gJ:!%$0':O!#>g3:OQ:!%'h%f!#xp/S:P!#lw2!#N%8!w3'f0Q!vw%Q:!$_a0!so4!x++3@!zO&U!zO+QO1S:RQ2XfU!xC%SO2S:T!tH>87!tAM!x%/!t#$U!x%>VO2S:W!tH=f0!tG@!#7T0!~{C!s%5fW!#35/!v,&XO!#350U!#35'YO!#358!s_&ZO!#35U:QO2S:[O!~~;!sE$\!vb>!|}$^O!~~5]!u'%_O!~~5\!~~;`O!~~6:RO2S:aO!~v$:TO3S:bQ2mQ:WO3S:c!wg3!#S&3:cQ2ZQ:cQ3f!&4C%!s2$!#90$!&4C'!%<n'!s2$!#8r%d!#<+::8!#:9%e!#3iI:c!~{1S!#J^;:V!~uBU!~uLS!~u+!$Pe4:f!vw$!~u$V!u;03pQ!&;+,:cQ:8!#>>/Z:S:gQ3fQ3fQ:dg02[P!#>>,g!#>>%\f!#UVB!#>6-h!#>6%i!v{$6!v{&j!#>6&h!#>62i!#>6+j!#>6=h!#>6,h!xB&kQ:e!#>6+i!#>6fQ2ZfY!~&0W!}I%lO!~&1W!~&+mO!~&9!s_&nO!#>9[W!#6h'oO2S:pO!~9;!sE$q!~9>rO2S:!$Nh/!z`&r!u:%tO!~95q!~9;!#vX%!#>94oO1S:vO2S:wO!#>91v!vi-xO2S:!um$!#==7!sE$!#ur=:{O2S:|O3S:}Q2]!~g'}Q2]!~g7O3O2S:~!#?+O!t#%!~A,x!#>>&;0O3S;1!~G4!#w<$;2O3S;!~M=z!~MLx!~M';4!~M4;4Q:v!~M&X!#>D/;5!#<81:F!#;X8!vV&f0Q!v7%Q:!$Xx0!so5M!so=!#<I$!sg<!#<I0:N!sQ3!#Lw3:N!t%$NQ1K!$Dy%:N!$Kd'!s=$!#7q;!%b;%;!#=~2Q3pQ!$K_,:NQ:!%b9/2^<S;7!%O_$Q1Kg02_R!#5_+;!$yE%2`h!&&JL2Q11Q2D!#5l%;8O1S;9O1S;:!#6%';!%M|%;<!u3$i!u3&!%M|&;!%M|2;!%M|+;!%M|=;!%M|,;!%M|%;>Q;!$y_+;<!#6%iQ2ZfZ!#6+/X!~A$;?O!#6+0X!#6+&;@O!#6+8!s_&!$L]%!#6+VX!#6+&;BO2S;CO!#6+9!sE%D!#3g<;EO2S;FO!#6+3;E!u:%GO!#6+3;D!#6+9;HO!#6+8;BO1S;IO2S;JO!#6+0;I!vi-KO2S;LO!#6+9!sE%M!uC>NO2S;OO!#c{0;K!#5$'PO3S;QQ2m!|{&;Q!$Nv'!s=$O2S;R!#6<L!sq%!vT0!&T;$;SO3S;T!#5s&S;U!uH3;M!#5vJ;K!#5v'V!#5v4VQ;I!#5v%!&G:/S;W!#K02@fY!$L5$;X!{y8!v7'f0Q!u{%Q;!%Mj0!sy4:|!so@Q1@fZ!$L5-!svC!$L59!tg/O!soH;2!so=f0!sg@!#7i0;!sQ4!#7i04EQ;3!t%$3Q4D!#=5%!s2$!#=52m!#Hv,!$;1%;Y!#8':;!%P@%;Z!#9`1!#Fd1;3Q;!%P@/2b>S;[!&;O%;Yg02cT!#8',[!#8'%dj!#FdB!#7a-!'3n%;]!ti$!$}B%;^!#7a&\!#7a2]!#7a+^!#7a=\!#7a,!&{$%;_Q;Z!#7a+]!#7alQ2Zf[!#7d/Y!#3y$`O!#7d0Y!#7d'aO!#7d8!s_&bO!#7d[Y!#7d'cO2S;dO!#7d:!sE$e!#5G=fO2S;gO!#7d4!u:&hO!#7d4e!#7d:iO!#7d9cO1S;jO2S;kO!#7d1j!vi-lO2S;mO!#7d:!sE$n!uC>oO2S;pO!#7d1l!#7d'qO!#Q+3!sZ%rO2S;sO3S;tQ!&`Q'!s2$!}<7O3O2S;u!#85I!sy%!#7l$v!#7l3n!#7l6S;wO2O3S;x!#7r3l!#7r'y!#7r4yQ;!%MK%f!~V0S;z!#5613>!#568!uu&f0Q!uV%Q;]!#3G0z!#\m72bQ3=!'24%3m!tQ$2!t/=!#6?$!t#<!#6?1U!sQ3!#G&3;U!t%$UQ1K!$TG%!s2$!#=,%U!$kh=;_!#4:%{!#7t1Q3pQ!$[D,;UQ;_!#5}/f@S;|!#l{%4Dg02gV!#5},|!#5}%hl!#l{E!#Fh$}!#6,+~!#6,$<0!tq$]!tq%<1!#6,&~!#6,1<0!#6,'<1!#6,=~!#6,,~!#6,$<2Q;{!#6,'<0!#6,oQ2Zf\!#60/Z!~E$<3O!#600Z!#60&<4O!#608!s_&5O!#60[Z!#60&<6O2S<7O!#609!sE%!&~}=<9O2S<:O!#603<9!u:%;O!#603<8!#609<<O!#608<6O1S<=O2S<!sA$!#60,<=!vi-?O2S<@O!#609!sE%A!uC>BO2S<CO!#600<?!#3i$<DO2S<EO!#633<B!ua%!#Il%3SO3S<!#i%$!}5$<!#nX+<G!$o4$<!#nXG<!#nL3<A!#5w7<IO2S<JO3S<K!#5z2<?!#5z&<!s'$MO3S<N!#6$/<LQ<=!#6$%!$7n/S<O!#D82!&bg8!ue'f0Q!uQ%Q<!uR1!so43S!so@Q<!'Og$!soE!u<%8lQ;rQ3R!#6i;<!#l8'!swA>Q;!w0$!th:4B!sh>!$[o2;x!sQ3!#7S4!#8V$xQ1K!$4x%;x!#hd$!s1%!#WW<<2!#5`%P!#901!$<h1;xQ<2!#7S/jBS<Q!#}M$!#WW$kX!#7S+<!%B~&ln!#FRC!#7K+<!%B~%<S!ti$0!ti&!%B~&<!%B~2<!%B~+<!%B~=<!%B~,<!%B~%<UQ<P!#7K+S!#7KrQ2Zf]!#7N/[!#3c$!%CJ2[!#7N'!%CJ:!s_&!%CJM!#7N2[!#7N'YO2S<ZO!#7N:!sE$[!#51=\O2S<]O!#7N4\!u:%^O!#7N4[!#7N:_O!#7N9YO1S<`O2S<!#q_%!#7N+`!vi-bO2S<cO!#7N:!sE$!%B?=<eO2S<fO!#7N1b!#FX&<gO!#7K4e!sA%hO!#7K'!#6[3!%BH9S<iO3S<jQ2m!}Z&<j!#gW$!s1&!{R$k!#7xC!sh%!#7B/b!#7B'lO2S<mO3S<n!#7B0lQ<`!u1%oO3S<pf!$hI/S<q!#5f1<!$<L8!u5'f0Q!ty%Q<!%A?0!so5J!so@Q<g!#7H&!soB!xr,DQ<I!#7H<j!#7H'!sw;S<r!tk'MQ<r!#6m1<N!s`3!#6m04lQ<N!t8$N!%B:$nDS<s!x3$N!#GG'!sB$!#6r;!%Cc%<t!#8O1!${j$oF!#6t'<NQ<!%C`/30KS<u!&Jc&Hg031a!#6t,u!#6t$337!$\HH;!%Rz'!#6~$v!#6~%w!tu$!%CR%<x!#6~&v!#6~2w!#6~+x!#6~=v!#6~,vO2dO3Q<t!#6{+w!#6{uQ2Zf^!#6~/\O!$Lz4\!$Lz@!sY+!#6uX\!#6u'!%oy=<yO2S<!#ss=<!%oy7<!%oy9<!%BMP<yO1S<!%oy4<|!vQ+S<!%oy=<}O2S<!%oy==0!t&12bQ<!%oy<!sT$!tz'!#6Z6!%oyK<!%oy'=1O2S=2O3S=!ur$!}b%=3!#Gt'!s=$O2S=4O!#6z?=!#Uo0=1Q<!%pf%S=5f!#SU/S=!%AX2<m!{K8!ta'f0Q!tM%Q<w!tN0!so5a!so@Q=!#fU&!soDo!so=!#6>$!sg<!#6/1p!sQ3!s@,g034MS=7f\!%k,%5mO2O!$Cl0<qQ3pg035!#ED+!sy2g036YQ1EQ5mf\g037oQ5Wg039E!#8j&@f]Q1!'qF'!zH$CO3S=8O2S=9!sI$?Q1<f0f]!#8T'=!&}1%f\Q=:Q1v!s1$O2Q=9fY!&SL$<pQ=8!&SL$]!&_L5<o!&_25mQ<m!s=9i!s=6!{M$4S=;!sW7h!&`97<g!t,9f!sT9c!&aW7<a!t[9>O4S=<!s@4qQ<_!sW8<^!s=9]!tD9Z!s=6qQ2|O4S==!uK62yO4S=>!sZ7uO4S=?!sZ7oO4S=@!tM62=O4S=A!t~7X!tg,!&dd6<W!v{9VO4Q!&d\&!s$IS=BO3Q=8!&Z,&>!zB+1!}C3=5!#4:1!}8,g03:[!|7$qO2Q!|m$1TO2fZO6O7Q<sQ<mQ<aO2g03;_!#D''!{:%n!$]y$5af]Q=B!x{%!&fZ2<aO2!&fZ+<n!&\;%!sY'mQ<m!sY4m!sY+<x!&]K+O7!#C?/!#V~3!#AQ+0O2!u#$<_Q<?Q3RQ9{Q:1f0!+#$%[!$R$&1SQ<`Q<YO2!s='<`f7fH!$R3&!#@;%37Q1YQ2bQ1BQ9;O1S=C!#8^%!#c?$4O6Q7NQ<EQ<J!tF$=oS=E!#E3'!uo%K!uo+\!z$6<J!y++!}w9F!yL9E!}w9C!sT9@!|Y9>!tJ,!}f8<!}O9;!s=9:!t397!t3,!}U'!}D+!}3+!|z+!|i95!|iB4!um93!|iRS=F!wZ%!zW4J!{20K!#N2$!xA$=F!wV%!sY4E!{2,T!{208l!#@8%1!#n$&!#A0/!#?{&000O2Q3R!yo$?0S=G!#nS$!yo$8VQ;sQ3S!sC$@>S=H!#\c'!tq$;v!#p1$5af[!vx'!yu7;s!vX8;q!yu8;p!sT9!#:K6JQ;k!yuA;!#:k8;h!s=9g!t39d!yue;b!yuA;a!um9`!yuPS=I!#=B$!y@33S!ys/;v!#36'[Q=I!wk%!sY3;s!ys,1!ys04FQ3!$#I$g03A?S=JQ3=Q3m!&}|`!$c`%iQ1!t&%!&~#CSQ1T!sP$!&}r+!uU&T!zW+Z!vr4mQ;S!w19P!zN9O!sT9L!yA9J!zNBH!z79G!s=9F!t39C!zNfA!zNB@!um9?!zNN!zI$>!zI4>!yn+;^!#4c08Q5;Q:|!yn$BAS=K!$Cx'6Q;Xg03CBS=LfYO1!xW&1!{-+Y!t{70!x@8:|!uQ8:y!w38:w!x@A:u!x%8:t!s=9s!t39p!x@e:n!x@A:m!um9l!x@LS=M!v^%!xA3:|!#3d/1!$:u$5ifYQ=MQ4z!'&<&;=!#3N2:F!&Ac$=JQ:EQ3K!#3ImKO2S=N!#3LIK!#3L4:L!#<p'X!vV4mQ:K!vm9!}i9:D!y\BB!yE9A!s=9!#BJ8:=!y\f;!y\B:!um99!y\J!vB%!yW4F!yW+:j!y:07hQ2yQ:T!~r$DHS=O!$c+$!'6nw!yV/2xO2S=P!'6nG=PQ1rQ!'6cO2xO2Q1UQ2x!'6Y1S=Q!$w10!$}C+Q9n!$|k3!s%'9qO1S=RO1S=SO1S=TO1O2!sT0=SO2S=UQ9s!wN$9vO2!s}9=T!s`3RO2S=VQ9u!s`,!$}c'!$}e-]!t|$!s+%!wU%f2!'/8%3O2O4f1!sD24!sD&4O2O4O4!$~LY9w!'00C1k!'00&l!vX$BO2S=W!+_$&MO2S=X!'0F'!$~M[9y!tWBm!yv-WO2S=Y!tAd!%#886O6!zqBWQ1kQ!tN|7!tNDX!'@1+2PO2S=Z!tY6!tB:z!w,Bt!}E2S=[O8!s$%!%%`HA4__x!s4%Ai2B4__x4!s4$B!s+$?!s+$@!}^61RQ9|Q1Sf0Q1{!'GF$O!%%s%9}Q1Sf2!+Uu%Q1Rf6Q1Sf5!s7-8Q1Uf5!v-$O!'Bo-{f4f5O2S=\!#3;$=\!#3;%!%&H1!%&T<A!s+$B!%&`-f0Q2O!#4<&!$|,%!${L+Q!$y6$Q:Cf2fCfDfEO:!#;f%4!#;f%b!#;f'W!#8`6T!#:B8a!#;OA`!#;88!#`e8:^!t39[!#;OeZ!#;OAY!#;O8X!#;OGS=]!vC%!#;P3T!#B%-:b!#F_'WQ=]!#bI$!sY32yO2O2S=^!#<-$7!#<--i2C3Hc!{J%CQ7NQ9RQ9EO2Q=E!%L^-!t<%9S!x@+U!vt69R!x%A9N!wj89M!s=9!#MW89I!x%e9G!x%A9!#^-89E!x%FS=_!sR%!wL39E!x#/9S!#cD'UQ=_!v]%!sY4R!sY+9_!#bi88!#}d$!%ai/!#bi4EJQ8xQ2{!#bi'!%5n'S!%5n0SO1fAfB!#ba7=!%$~$!#bN%8yQ90!y>%!%N/&!uO%2!&\;$5afT!x{@!#N:6aQ8}!s=9!#NQ6JQ8y!x{e8w!x{A8v!x{88u!x{DS=`!u`%!xF40!xy02!xy+TQ=`!uN%!sY38y!xy,C!xy064Q9<O1g03FXS=a!s3$O6Q8s!#`~>!&2b2!#`~02{O2Q=G!&1#$!#`y&8KQ2|O2Q=H!%sJ'!u5$8L!x_+R!v]7K!x?9G!x?9D!x?fB!x?BA!x?9@!x?@S=b!#rA$!#6\3!#R:/8L!#\I'RQ=b!ux%!x;4K!sY+8]!#X057!w-$KQ!&E&&6Q8UQ=LfQ!#W~&7}!t4+Q!uX67!|<97w!v{e7u!v{A7!#W}6]Q7s!v{>S=c!u+%!vF37!vy07}!#V5'QQ=c!#V5,8>!#Oy57\O2Q!#Ot$7[Q=QQ!#M?7=U!#L8&r!#Lg>=VQ9t!#LI?`!#Kb~!#HVf!#KAErQ!#H36!#GB$!#G>F!#Fb4!#F9'Q9}Q1Uf2!#F:,:0Q1UQ9~!#F%8!,&E,!#::%OO1f=f>!$6X%!#E='7]!#6='P!{[7\!{[f!#|DA7!#|D87!#|D<S=d!tk%!{Y4\!{Y0]!#Ce'PQ=d!#Ce+!#CR%7q!{_1NQ7?Q2=!#=,$!&pc,!st&B!vH+O!v1d?!v1B>!v19=!v1:S=eQ2JQ2=!#6]3=!v/0B!#5O'OQ=e!tX%!vb4?!sY+7!#uL06hQ2uQ74O2g03GY!&mi&!t&%6w!#:g'N!v4Z6t!v4A6!#u@86r!v48!$+M$!v/4u!uT,;!uT4oQ6f!uT$H\Q2nQ6fQ!+L\%>Q1{!s5%!#CL'1@Q6Z!yw+M!uaR!{zB6!{z96!{z7!$-l$!u_4o!u_+6p!#A%26gO1Q=a!s-$O6Q6T!sG4J!sG&J!sG%=!#Gf52;Q1}f!yw$f8O6Q5l!sK/O7Q5Rg03IcfG!#Tu&!#b21!'eY-!#8DR!#Xg93!%ZI/9w!#6xG?S=f!tq'RQ9|!'w=$S!,;I$2S=g!#6U3?S=hf0Q1UfHQ1YO2fHfBO!'ti$!'qs%<Q4xQ2e!yc$K1Q4w!+G0$!yM$4|!}=+IQ5gQ2aQ4x!x-34x!x-+5E!wD03kQ5;!#EW&O2Q5rQ!+7s/6Q59Q=LfH!#@~&4`!#>9'H!z&64!#US6]Q4\!z&+!#>k,4t!#mz24k!uQ$Q=JfEQ2e!#myl!vO$!#mvG2e!#mv13}!'un'0!#7\%ifG!u[63~!u[&Q2J!uY+Z!uY1Ag03L7fDQ=fQ!xe'E!xe%Ef?!xe03iQ4=Q3K!xe$MEfD!#q&grQ!#pwEU!#pw9fF!uw$fAO6Q3z!y_1]Q3bQ3c!$d3&[Q!$@o+Q2!%xp+3|Q1>Q3ZQ37Q2bQ1{!s/$~!$I8&3Q=C!$I$3O2S=iQ!,$B'=jQ3LO2!$Ik/=jO2Q=D!sa6Q=iO2S=k!}H$?!{t$SQ4B!$c_+!t_%A!sF0!$Gx'!tt'f0Q!+`k'=l!tN6l!tN;f!$J^%!t=1W!t=8f0!+_K%!sU+1v!vl%O2Q37Q3M!tC'G!t;9g03NHQ3D!}d$=ig03OYQ2~!}s%?!w_'!t<$=kO2O3eQ3ag03PbfCQ2<!#6Wr!#GuC!#Fe/S=m!#Fh+m!#6lB!#6`'Q1Uf0!#FK,=gQ1Uf1!s8&!#6m-f0Q2<f3O2!~</`Q5afE!~,4JQ3[!#4y5mQ3X!s=9U!#F[+!$5p63!$-16]Q3N!st9I!sT9!$==6JQ3!#Sm+!#[#73!#xW6aQ38!s=95!t39!#[l+!#F%[2j!#@8@2!$7;6]Q2^!$<gQO3!#7'%[!#;P23[!#;P&g03R1Q3cg03RLS=ng03SOS=ofFQ4TO!+5<%Q=nQ=o!,0'$!,B[$Q4T!yk'g03T]!,0G%g03UiS=p!sT&Y!tL&!s7+V!yQ%!s7,T!yK%!s7,Q!wB$S!s7,O!yM%!s7,J!yG%!s7,F!yA%!s7,C!y;%!s7,?!y5%!s7,;!t4$>!s7,9!y7%!s7,6!y1%!s7,!&Do$5!s7+!,=9$30!s7,z!#Z,%!s7+v!#M5%!s7+p!#Gg%!s7+l!#E?%!s7+!,C>%!s7,i!yG%!s7,!+1j&!s7+_!yI%!s7'fE!yB%g03W0!s8$!w]$X8S=qQ2]Q=oQ1yO3S=rO7Q=qQ2a!s9,s!s9&J!s9,tO7Q!s>%t!sC&m!sC,u!s9&q!s9,vO7Q!s>%v!s[+s!s'+v!st1r!sS+!s0,s!s0+u!sN&O4!s$%i2D3HhipB212Di2E3Hlo!s3$Ei2F2Hb!s2$Fi2G3Eb0pB012Gi2H3H!s3&H!+==$n211100001012!#9,%!sF$<i2I2!sR&I!sR%i2J1xn20!sW-12J000i2K1e!t>$Ki2L2Hl!s\$Li2M2Ha!s2$Mi2N3R1!#7L$Ni2O3R1!%z#$Oi2P3R1!t7%Pi2Q2R!s?%Qi2R4Hret!s4$Ri2S1!sr%Si2T4retw!s4$Ti2U4regs!s4$Uo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma d16_seg0 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x2b8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x278 D_adler32_z_x278 Hb0 Eb0.
      lbu_pl F_adler32_z_x27c D_adler32_z_x27c Hb1 Eb1.
      lbu_pl F_adler32_z_x280 D_adler32_z_x280 Hb2 Eb2.
      lbu_pl F_adler32_z_x284 D_adler32_z_x284 Hb3 Eb3.
      stepz F_adler32_z_x288 D_adler32_z_x288.
      stepz F_adler32_z_x28c D_adler32_z_x28c.
      stepz F_adler32_z_x290 D_adler32_z_x290.
      stepz F_adler32_z_x294 D_adler32_z_x294.
      stepz F_adler32_z_x298 D_adler32_z_x298.
      stepz F_adler32_z_x29c D_adler32_z_x29c.
      stepz F_adler32_z_x2a0 D_adler32_z_x2a0.
      lbu_pl F_adler32_z_x2a4 D_adler32_z_x2a4 Hb4 Eb4.
      lbu_pl F_adler32_z_x2a8 D_adler32_z_x2a8 Hb5 Eb5.
      lbu_pl F_adler32_z_x2ac D_adler32_z_x2ac Hb6 Eb6.
      lbu_pl F_adler32_z_x2b0 D_adler32_z_x2b0 Hb7 Eb7.
      stepz F_adler32_z_x2b4 D_adler32_z_x2b4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg1 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x2b8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x2e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x2b8 D_adler32_z_x2b8.
      stepz F_adler32_z_x2bc D_adler32_z_x2bc.
      stepz F_adler32_z_x2c0 D_adler32_z_x2c0.
      stepz F_adler32_z_x2c4 D_adler32_z_x2c4.
      stepz F_adler32_z_x2c8 D_adler32_z_x2c8.
      stepz F_adler32_z_x2cc D_adler32_z_x2cc.
      stepz F_adler32_z_x2d0 D_adler32_z_x2d0.
      lbu_pl F_adler32_z_x2d4 D_adler32_z_x2d4 Hb8 Eb8.
      lbu_pl F_adler32_z_x2d8 D_adler32_z_x2d8 Hb9 Eb9.
      lbu_pl F_adler32_z_x2dc D_adler32_z_x2dc Hb10 Eb10.
      lbu_pl F_adler32_z_x2e0 D_adler32_z_x2e0 Hb11 Eb11.
      stepz F_adler32_z_x2e4 D_adler32_z_x2e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg2 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x2e8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x318)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 16 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 17 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 5 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 6 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 15 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x2e8 D_adler32_z_x2e8.
      stepz F_adler32_z_x2ec D_adler32_z_x2ec.
      stepz F_adler32_z_x2f0 D_adler32_z_x2f0.
      stepz F_adler32_z_x2f4 D_adler32_z_x2f4.
      stepz F_adler32_z_x2f8 D_adler32_z_x2f8.
      stepz F_adler32_z_x2fc D_adler32_z_x2fc.
      stepz F_adler32_z_x300 D_adler32_z_x300.
      lbu_pl F_adler32_z_x304 D_adler32_z_x304 Hb12 Eb12.
      lbu_pl F_adler32_z_x308 D_adler32_z_x308 Hb13 Eb13.
      lbu_pl F_adler32_z_x30c D_adler32_z_x30c Hb14 Eb14.
      lbu_pl F_adler32_z_x310 D_adler32_z_x310 Hb15 Eb15.
      stepz F_adler32_z_x314 D_adler32_z_x314.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma d16_seg3 : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 16 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 17 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 5 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 6 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x318)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x340)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT16 RT17 RT5 RT6 RN Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x318 D_adler32_z_x318.
      stepz F_adler32_z_x31c D_adler32_z_x31c.
      stepz F_adler32_z_x320 D_adler32_z_x320.
      stepz F_adler32_z_x324 D_adler32_z_x324.
      stepz F_adler32_z_x328 D_adler32_z_x328.
      stepz F_adler32_z_x32c D_adler32_z_x32c.
      stepz F_adler32_z_x330 D_adler32_z_x330.
      stepz F_adler32_z_x334 D_adler32_z_x334.
      stepz F_adler32_z_x338 D_adler32_z_x338.
      stepz F_adler32_z_x33c D_adler32_z_x33c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg0 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x190)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x150 D_adler32_z_x150 Hb0 Eb0.
      lbu_pl F_adler32_z_x154 D_adler32_z_x154 Hb1 Eb1.
      lbu_pl F_adler32_z_x158 D_adler32_z_x158 Hb2 Eb2.
      lbu_pl F_adler32_z_x15c D_adler32_z_x15c Hb3 Eb3.
      stepz F_adler32_z_x160 D_adler32_z_x160.
      stepz F_adler32_z_x164 D_adler32_z_x164.
      stepz F_adler32_z_x168 D_adler32_z_x168.
      stepz F_adler32_z_x16c D_adler32_z_x16c.
      stepz F_adler32_z_x170 D_adler32_z_x170.
      stepz F_adler32_z_x174 D_adler32_z_x174.
      stepz F_adler32_z_x178 D_adler32_z_x178.
      lbu_pl F_adler32_z_x17c D_adler32_z_x17c Hb4 Eb4.
      lbu_pl F_adler32_z_x180 D_adler32_z_x180 Hb5 Eb5.
      lbu_pl F_adler32_z_x184 D_adler32_z_x184 Hb6 Eb6.
      lbu_pl F_adler32_z_x188 D_adler32_z_x188 Hb7 Eb7.
      stepz F_adler32_z_x18c D_adler32_z_x18c.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg1 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 7)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x190)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x1c0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x190 D_adler32_z_x190.
      stepz F_adler32_z_x194 D_adler32_z_x194.
      stepz F_adler32_z_x198 D_adler32_z_x198.
      stepz F_adler32_z_x19c D_adler32_z_x19c.
      stepz F_adler32_z_x1a0 D_adler32_z_x1a0.
      stepz F_adler32_z_x1a4 D_adler32_z_x1a4.
      stepz F_adler32_z_x1a8 D_adler32_z_x1a8.
      lbu_pl F_adler32_z_x1ac D_adler32_z_x1ac Hb8 Eb8.
      lbu_pl F_adler32_z_x1b0 D_adler32_z_x1b0 Hb9 Eb9.
      lbu_pl F_adler32_z_x1b4 D_adler32_z_x1b4 Hb10 Eb10.
      lbu_pl F_adler32_z_x1b8 D_adler32_z_x1b8 Hb11 Eb11.
      stepz F_adler32_z_x1bc D_adler32_z_x1bc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg2 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 11)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x1c0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x1f0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 31 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 8 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 9 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 18 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 30 = Z_to_bv 64 p
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
      stepz F_adler32_z_x1c4 D_adler32_z_x1c4.
      stepz F_adler32_z_x1c8 D_adler32_z_x1c8.
      stepz F_adler32_z_x1cc D_adler32_z_x1cc.
      stepz F_adler32_z_x1d0 D_adler32_z_x1d0.
      stepz F_adler32_z_x1d4 D_adler32_z_x1d4.
      stepz F_adler32_z_x1d8 D_adler32_z_x1d8.
      lbu_pl F_adler32_z_x1dc D_adler32_z_x1dc Hb12 Eb12.
      lbu_pl F_adler32_z_x1e0 D_adler32_z_x1e0 Hb13 Eb13.
      lbu_pl F_adler32_z_x1e4 D_adler32_z_x1e4 Hb14 Eb14.
      lbu_pl F_adler32_z_x1e8 D_adler32_z_x1e8 Hb15 Eb15.
      stepz F_adler32_z_x1ec D_adler32_z_x1ec.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma b16_seg3 : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 31 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 8 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 9 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 18 = Z_to_bv 64 (BA (p + 15)) ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x1f0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x214)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 RT31 RT8 RT9 RT18 Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x1f0 D_adler32_z_x1f0.
      stepz F_adler32_z_x1f4 D_adler32_z_x1f4.
      stepz F_adler32_z_x1f8 D_adler32_z_x1f8.
      stepz F_adler32_z_x1fc D_adler32_z_x1fc.
      stepz F_adler32_z_x200 D_adler32_z_x200.
      stepz F_adler32_z_x204 D_adler32_z_x204.
      stepz F_adler32_z_x208 D_adler32_z_x208.
      stepz F_adler32_z_x20c D_adler32_z_x20c.
      stepz F_adler32_z_x210 D_adler32_z_x210.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma d16_body : forall regs (A B p c : Z),
    getr regs 15 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x340)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 15 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ lkeeps LD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (d16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (d16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (d16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (d16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma b16_body : forall regs (A B p : Z),
    getr regs 30 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x214)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 30 = Z_to_bv 64 (p + 16)
      /\ lkeeps LB regs r.
  Proof.
    intros regs A B p RC R14 R13 Hp1 Hp2.
    destruct (b16_seg0 regs A B p RC R14 R13 Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & K1).
    destruct (b16_seg1 r1 _ _ p C1 A1 B1 T1 T2 T3 T4 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & K2).
    destruct (b16_seg2 r2 _ _ p C2 A2 B2 U1 U2 U3 U4 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & K3).
    destruct (b16_seg3 r3 _ _ p C3 A3 B3 V1 V2 V3 V4 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (* [comment removed for export] *)
  Lemma d16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 11 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x344)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 15 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 11 = Z_to_bv 64 15
      /\ lkeeps LD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest RC R14 R13 RN R11 Hrest Hq Hfit.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; tauto); exact R11).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x340 D_adler32_z_x340 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E11.
      + solve_ka.
    - destruct (d16_body regs _ _ (q + Z.of_nat n) _ RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      assert (E11 : getr r1 11 = Z_to_bv 64 15) by (rewrite (K1 11%bv) by (cbv; tauto); exact R11).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest C1 A1 B1 N1 E11 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x340 D_adler32_z_x340 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma b16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 30 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k)) ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x150)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x218)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 30 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps LB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n RC R14 R13 RE Hq Hfit.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat 1)) by (rewrite (K1 29%bv) by (cbv; tauto); exact RE).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x214 D_adler32_z_x214 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (b16_body regs _ _ (q + Z.of_nat n) RC R14 R13 ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & K1).
      assert (E29 : getr r1 29 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S (S k)))) by (rewrite (K1 29%bv) by (cbv; tauto); exact RE).
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (q + Z.of_nat n + 16 * Z.of_nat (S (S k))) with (q + Z.of_nat (n + 16) + 16 * Z.of_nat (S k)) in E29 by lia.
      destruct (IH r1 ab q (n + 16)%nat C1 A1 B1 E29 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x214 D_adler32_z_x214 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma sb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x88)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0xa0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R11 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_adler32_z_x88 D_adler32_z_x88 Hb0 Eb0.
        stepz F_adler32_z_x8c D_adler32_z_x8c. stepz F_adler32_z_x90 D_adler32_z_x90. stepz F_adler32_z_x94 D_adler32_z_x94. stepz F_adler32_z_x98 D_adler32_z_x98.
        stepb_ft F_adler32_z_x9c D_adler32_z_x9c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_adler32_z + 0x88)) : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LS regs r)).
      { eexists. split.
        - lbu_pl F_adler32_z_x88 D_adler32_z_x88 Hb0 Eb0.
          stepz F_adler32_z_x8c D_adler32_z_x8c. stepz F_adler32_z_x90 D_adler32_z_x90. stepz F_adler32_z_x94 D_adler32_z_x94. stepz F_adler32_z_x98 D_adler32_z_x98.
          stepb_tk F_adler32_z_x9c D_adler32_z_x9c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  Lemma tb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 15 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x34c)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x364)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps LT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R15 R12 R14 R13 Hq Hfit.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + lbu_pl F_adler32_z_x34c D_adler32_z_x34c Hb0 Eb0.
        stepz F_adler32_z_x350 D_adler32_z_x350. stepz F_adler32_z_x354 D_adler32_z_x354. stepz F_adler32_z_x358 D_adler32_z_x358. stepz F_adler32_z_x35c D_adler32_z_x35c.
        stepb_ft F_adler32_z_x360 D_adler32_z_x360 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_adler32_z + 0x34c)) : word) m rom)
               (fun r => getr r 15 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps LT regs r)).
      { eexists. split.
        - lbu_pl F_adler32_z_x34c D_adler32_z_x34c Hb0 Eb0.
          stepz F_adler32_z_x350 D_adler32_z_x350. stepz F_adler32_z_x354 D_adler32_z_x354. stepz F_adler32_z_x358 D_adler32_z_x358. stepz F_adler32_z_x35c D_adler32_z_x35c.
          stepb_tk F_adler32_z_x360 D_adler32_z_x360 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. post. }
      cbv beta. intros r1 (S15 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S15 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  (* [comment removed for export] *)
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (* [comment removed for export] *)
  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  (* [comment removed for export] *)
  Lemma smod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0xa0)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0xf0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps LM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_adler32_z_xa0 D_adler32_z_xa0. stepz F_adler32_z_xa4 D_adler32_z_xa4. step_auipc F_adler32_z_xa8 D_adler32_z_xa8. stepz F_adler32_z_xac D_adler32_z_xac.
      stepz F_adler32_z_xb0 D_adler32_z_xb0.
      ld_amag F_adler32_z_xb4 D_adler32_z_xb4.
      stepi F_adler32_z_xb8 D_adler32_z_xb8; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_adler32_z_xbc D_adler32_z_xbc.
      stepz F_adler32_z_xc0 D_adler32_z_xc0. rewrite land_negflag.
      stepz F_adler32_z_xc4 D_adler32_z_xc4. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_adler32_z_xc8 D_adler32_z_xc8 B.
      stepz F_adler32_z_xcc D_adler32_z_xcc.
      srli_z F_adler32_z_xd0 D_adler32_z_xd0 (B - amag_t B).
      stepz F_adler32_z_xd4 D_adler32_z_xd4.
      srli_z F_adler32_z_xd8 D_adler32_z_xd8 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_xdc D_adler32_z_xdc.
      stepz F_adler32_z_xe0 D_adler32_z_xe0.
      stepz F_adler32_z_xe4 D_adler32_z_xe4. rewrite (amag_mod B HB).
      stepz F_adler32_z_xe8 D_adler32_z_xe8.
      stepz F_adler32_z_xec D_adler32_z_xec.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma tmod_run : forall regs (A B : Z),
    getr regs 10 = Z_to_bv 64 AMREF -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x364)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x3a8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R10 R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - ld_amag F_adler32_z_x364 D_adler32_z_x364.
      mulhu_z F_adler32_z_x368 D_adler32_z_x368 A.
      mulhu_z F_adler32_z_x36c D_adler32_z_x36c B.
      stepz F_adler32_z_x370 D_adler32_z_x370.
      srli_z F_adler32_z_x374 D_adler32_z_x374 (A - amag_t A).
      stepz F_adler32_z_x378 D_adler32_z_x378.
      stepz F_adler32_z_x37c D_adler32_z_x37c.
      srli_z F_adler32_z_x380 D_adler32_z_x380 (B - amag_t B).
      stepz F_adler32_z_x384 D_adler32_z_x384.
      stepz F_adler32_z_x388 D_adler32_z_x388. stepz F_adler32_z_x38c D_adler32_z_x38c.
      srli_z F_adler32_z_x390 D_adler32_z_x390 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_adler32_z_x394 D_adler32_z_x394 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x398 D_adler32_z_x398. stepz F_adler32_z_x39c D_adler32_z_x39c.
      stepz F_adler32_z_x3a0 D_adler32_z_x3a0. rewrite (amag_mod A HA).
      stepz F_adler32_z_x3a4 D_adler32_z_x3a4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma comb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x3a8)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x3b0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps LR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_adler32_z_x3a8 D_adler32_z_x3a8. stepz F_adler32_z_x3ac D_adler32_z_x3ac. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (* [comment removed for export] *)
  Lemma bmod_run : forall regs (A B bp rem i : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 17 = Z_to_bv 64 4223091239536077 -> getr regs 7 = Z_to_bv 64 65521 ->
    getr regs 15 = Z_to_bv 64 bp -> getr regs 5 = Z_to_bv 64 5552 ->
    getr regs 12 = Z_to_bv 64 rem -> getr regs 16 = Z_to_bv 64 i ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x218)) : word) m rom) (mkst r ((waddr! (AddrP.f_adler32_z + 0x25c)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 15 = Z_to_bv 64 (bp + 5552)
      /\ getr r 29 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 16 = Z_to_bv 64 (i + 1)
      /\ lkeeps LE regs r.
  Proof.
    intros regs A B bp rem i R14 R13 R17 R7 R15 R5 R12 R16 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
    - mulhu_z F_adler32_z_x218 D_adler32_z_x218 A.
      mulhu_z F_adler32_z_x21c D_adler32_z_x21c B.
      stepz F_adler32_z_x220 D_adler32_z_x220.
      srli_z F_adler32_z_x224 D_adler32_z_x224 (A - amag_t A).
      stepz F_adler32_z_x228 D_adler32_z_x228.
      stepz F_adler32_z_x22c D_adler32_z_x22c.
      srli_z F_adler32_z_x230 D_adler32_z_x230 (B - amag_t B).
      stepz F_adler32_z_x234 D_adler32_z_x234.
      stepz F_adler32_z_x238 D_adler32_z_x238.
      srli_z F_adler32_z_x23c D_adler32_z_x23c (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_adler32_z_x240 D_adler32_z_x240.
      stepz F_adler32_z_x244 D_adler32_z_x244. rewrite (amag_mod A HA).
      srli_z F_adler32_z_x248 D_adler32_z_x248 rem.
      srli_z F_adler32_z_x24c D_adler32_z_x24c (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x250 D_adler32_z_x250.
      stepz F_adler32_z_x254 D_adler32_z_x254. rewrite (amag_mod B HB).
      stepz F_adler32_z_x258 D_adler32_z_x258.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End ADL.
End FXG.

(*           (Part D, unit E,           ): inflate's DENIED-grant path on the dsl image. updatewindow's
   ZALLOC(strm, 1 << wbits, 1) returned NULL (dsl.c's fa_zalloc_hook denies a grant on its fault schedule; efl's
   calloc never failed, so example_flush had no walk of this): updatewindow stores the NULL window and returns 1, and
   inflate sets mode = MEM and returns Z_MEM_ERROR.
   In this build the leave's totals / check / data_type are stored BEFORE the updatewindow call (as in the dsl model,
   InflateHead.inf_leave_h; efl's HarnessFacts.inf_leave_p follows zlib's source order and skips them on this path), so
   the post is stated over the walk's leave state sL / cL, not over inflate_p: state = iset_mode (sL ..) MEM, result =
   zret_of_icall (cL ..) Z_MEM_ERROR, which is inf_leave_h's None branch.
   Pieces: uw_null6 (updatewindow + 0x70 -> its return into inflate), lv_R1 (inflate's MEM branch -> its epilogue),
   Infl6A.epi_run; inflate_fl_denied composes them from ICall6.TWF (the state inflate_fl_W hands over at the call). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Callee6i. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import UpdWin6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Infl6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IRep6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import ITok6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import FlGen6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import FlInf6u. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv.   (*        PAD_OBLIV *)
Import InflLv Infl6A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ICallN6 () := KReplay.lz_vm "#$\TC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!u5D!vJ>1Z!vC/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!tp@1C:!t1U4D17b3J6U8InflCtx64cv_SC56Stdlib6ZArith6BinInt1Z3sub!t6i5cv_sp!sri9INF_FRAME!sv`7UpdWin63UWF!wvZ6MemRel6mapped!uTi6ic_ret!{jW5Hoare6ret_ok!w~mR0!srjic_sp!~U83and00!zF<2le!zb=ad!w@j8IMG6_TOP!sui;INF_SCRATCH!uP>t!uP=pow!sC<6modulo!w`mZP!yHm!srk4ic_S!uYmI0!uYm!sroNI!uZmP!tfn!sroNO!uZmWB!tfm!srpN!#@b8or0!vhj8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srnf!sri6cv_opq!ssi9ic_nofastI!#G5<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#G~ZSymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelow!#Vz`4cell!ta]D6U6Segs6u8s6u_segsK!#`f:3nat!#^X3!sE2!#],`!#Z1&:pc6_uw_re!#?`82ex00I!#XpU6CatSim6msteps!#bHbmkst!#aC@7Z_to_bv!v4h6pc6_zb!x[g7s6u_rom!uvW7CatExec6wbytes!#iY:?!s<26BvBase=!v0$le_!sc$!#gj;4bool00!|&Z9!#dv$Tac6reg_in!zs<4lis!{;?!sF%1K!tvA2C4!#ZE%9micromega9SatDivModCZ_mod_nonneg!s,&!#Zv;>pow_pos!sNC:pow!sJ&I!tK5:ZM!s1';!s_%!v[$!#k{=!u_%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE4!sIE2!sIE!u,E3Op2!zo?!v<$1!v{<8B!um&C!yl@CZ!sT$Checker_sound!#pB72eq!|MD1!t:A=!t:0C!zB<4findC!tS78eq_ind_r!tW,5Lists7ListDef6Forall02I!#Kw\Ex28sidecond!#4h[!so+c_denot!#5Wc3mkEC!#=I;app!#6adNoVals!snd2F!#8=d3F0'K!x1j1K!#}S?5Instr;branch_!sX&!#xEc4e!~D%!u:j3!soa6region!uOm2!uOk5!#|Peed!#;4?3!sD@1!#;4E8!#7SH3!#5u;!$&$&2!t;F6!sJF3!#K2`<cell_read_a!#te=mul!#te<of_nat!#HF_3rdn!vQD1!#EnRbytes_le_to_Z!#8vB1!#8,`9scs!#8-i=!t`%_of_rev!#<q73and!u$\!t8,7pins_ok!#BW<prod00I!#32i0K!t7A!}8G5!}8I5!#BWD!#UM`;InflArmLib68mod64_!#}Ra!sx6hi!#5kevv!y?d8vb_goal!#OD<3nat!#OCe8f!t7&!{Berg!sp$I!#;ug!#D'a7flat_ok!#C=<snd!t1a6sok!t0@fst!#6?J>Riscv!sE+8store_ok!w[d>symex_!sv+!}Z5;ZifyClasses;rew_iff_rev!#[{2Peano2le!#Pc7!sk/5mkre!#:\34Znat5Nat2Z6inj_le!#[<@;bv_unsigned!t?B7!u+&!sMB9and_morph!#LN8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#>H<to_na!#;Gd8!}q&!~ce;!z-&ound!#E~`3cfg01!#3S`5aview!#5|e4RVal!uFa9sym_state!#J%l3!#6jasentry00K!smh!wsb!v?-!#8Ka3run!{0e!uK$!t_%!#82;6length!#:Jaregs!#8;\!wL+_reg!#=]echanged!soesr_pins!uMa5sr_i!#=@binv!v~d4s_pc!sia9mem!#Ky_!v2+_log!$U0=N00!#<L@5bv_eq!#bK9x01!#;h76!#a8$!#aT;tra!x\c6sr_getC3!u3%7tactics<f_equal_help!t0^Aux:zw_neg_mo!{He:!#p#$_sub".
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Denied.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation spi := (cv_sp v - INF_FRAME).

  (** updatewindow + 0x70 (the store of ZALLOC's result into state->window) with a0 = NULL: the store, the taken
      `beqz a0`, `mv a0, s2` (s2 = 1), the epilogue (ra, s0 .. s5 from the 64-byte frame at spi - 64), `ret`. *)
  Lemma uw_null6 : forall (R : bvmap 5 word) (M : word -> option byte) (f8 f9 f18 f19 f20 f21 : Z),
    (*                    this lemma walks UPDATEWINDOW, whose registers 1.4 did not move (my carry had renamed them
       with inflate's map): s3 = state, s2 = 1, and the epilogue restores s0 .. s5 *)
    getr R 10 = zw 0 -> getr R 19 = zw (cv_S v) -> getr R 18 = zw 1 -> getr R 2 = zw (spi - 64) ->
    UWF v M f8 f9 f18 f19 f20 f21 -> mapped M (cv_S v) 7176 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_zb) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 pc6_uw_ret) (wbytes M (zw (cv_S v + 88)) (Z_to_le_bytes 8 0)) s6u_rom)
      /\ getr R1 10 = zw 1 /\ getr R1 2 = zw spi
      /\ getr R1 8 = zw f8 /\ getr R1 9 = zw f9 /\ getr R1 18 = zw f18 /\ getr R1 19 = zw f19
      /\ getr R1 20 = zw f20 /\ getr R1 21 = zw f21
      /\ (forall rg, reg_in rg [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ICallN6 ()) [] "#+$Ep%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1pB1!tg%3nS1AQ!s%1g004LS1B!sh%4fS1Cf7g005hS1DQ!tr$6KS1E!t`$!u,$FO1S1Gg006iS1Hg007ES1IQ15Q1GO2dO3S1JO2g007hS1Kg008mS1LO1O3Q!t5$Q1Cf8Q!t'$Q1EQ11!s%$!u\$M!u&%NQ1HQ!sy&N!sy&OO2Q!st$9KS1Pp,1v!sR%Q!s}/9!s}-2Q1MO1S1RO1S1S!sx-S!sx&T!sx$!sR$!w0&U!sr/:!sr1!sI&V!so-V!so&W!ti':VS1XQ1Xg00;3S1Y!tt%g00<?S1ZO2S1[!su$!x+$\O2O1O3g00=Op,1vf:f9f8f7f6f5f4O8g00>Xf;Q!uc'!tW'!s%%1!yG7!vh%!tx&]O1!s/%^O1S1_!s2%`!s;%!s3%a!tL$?]p,1vp,1C!w{$@jQ1Cg00Ak!tE'!u|+3O1!ut-!vU&!uy%bO2!u_$C7!ss0DCS1cg00D^S1dg00E:S1eQ1eg00EWQ1Z!sK$FfS1fO2Q!vN'O2Q!s[$H8S1gQ!vd-HTS1hQ1V!yL-1Q!u^%S1iO1S1jO1S1kO2S1lO2!x9$Ag00I1S1m!so+!sd$!|X$nO2S1oQ1LO3S1pO2S1q!t_$IQ!u;,Q1cQ1gQ1Lg00J]S1r!tr-!s?$eQ!s:'!t#$_O1S1sO2Q!tP,Q1m!sJ1!~&$tO2S1u!tK$O2!tE$Ki!tE6!xm+O2S1v!tC-!y++aO2S1w!t>3!sE+!u[$x!u[&yO2S1z!t<$M4!u[9N@S1{!u[6{!wM+OLS1|!sH,l!sM&d!uR$7O1Q!sD/g!s4+Q!x&,!wr$}O2S1~O2!s$%g00PX!t`9QdS20!t`5!s:'g00S0S21!t`8LQ!s?/g!s4+Q!tH0T<!tH2d!tH%UHS22!tH62!tH+VTS23!tH0g00W`S24!sU$!wU$!sG'!wJ$!s:'2!s:-!t&&!x`'!sw/d!sd-!{a24O1S25O1S26O1!uA%!sj-!u,-!y&'!tB,nO2!z7+!u{+X:!u{9YIS27!t`0!s4&!#4?&!#3y'28!tW%g00ZX!ss9[fS29!wW09!uU1\O2S2:!sl&]!zb3!so,^CS2;!so0!s4&Q!sd%!sU2_OS2<!sU0<!sU5!sR&`[S2=!sR0=!sR0!tk&ahp!#5A-c8S2>g00cT!s=0daS2?!~]-s!s<$en!uO-2?!~+1g00g;!uo/!~f%!|c+S2@!sZ$!}H&!s@-!#>#'hH!sf4!{n,S2AQ2?!|N+!s@-!sf+iU!tn1!yQ+!zZ,g00jb!ua0l0S2BQ1XQ1[Q1fO2S2CQ1eQ1Z!s4&D!u}04g00m2!t5/BQ2CQ2D!v'04g00n@!sL/@!sO-!ux44!u8+oN!s[/A!s[,!um5!s[+10\!t^7!us54g011j!sR1!uR-!u83138!sR>!u;5g014F!sX=!u86g015T!sX>!u886!x,-!vv&!u/-!v|?180p!v|3!sa/!w&?9>!tv2!s^/!tv8:L!sX2!tg3!v0:;Zp!uV4!sa5!tA5!ty+<!~@-!yZ'!t83!sg@>6!sg-1d!#?i,!#7r,26!#6;$EO2S2FO2g01?D!s^2wQ2!s1$cg01@TS2Gg01AWS2Hf]!}#$X!#@l0!#D<$;!s~%IO1S2JO2S2KQ1tO2S2Lg01BdS2MQ!s%7g01CCS2N!sd%OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2Ug01CbS2VO5Q1cQ2GQ!ta'2K!#?a$2WQ2Uf\!sF8!tx'2!#Kq$2XO1S2YO2S2ZQ2Uf[!s[;:O1S2[O2S2\Q2UfZ!t'@1FO1S2!#DS$2^O2S2_Q2UfY!s[=!tV%`O1S2aO2S2bQ2UfXO5!sS6^O1S2cO2S2dQ2UfWO5!#<A-1E2S2eQ1>!s%$cg01ELS2fQ2Hg01FPS2gp,2fxf`g01GRS2hQ1<g01H8S2iO2S2jf_g01IDS2kO5Q!sT'0Q!sO$Q2VO2S2lg01JPS2mf_Q1K!#DH0!#JN,25!#Im'2!w]$oO1S2pg01KSQ2UQ1LO2S2qO3Q2kO5O3!#@L&=Q1Cf0!#Iz&GQ1HO3S2rO2Q1UO3S2s!sO9V!sO&tO2Q1KQ2KO1S2uO3S2v!sW9t!sW&wO2S2xQ1Kf^!#P?$!sS7E!#O@$2y!s[&zO2S2{Q1Kf]!s[=S!sS&|O2S2}Q1Kf\!sS=N!sS&~O2S30Q1Kf[!t]?2]O1S31!s[%32O2S33Q1KfZ!u:@1!zZ$O1S34!s`&5O2S36Q1KfY!s`%6Q15O1S37Q1Bg01LPS38g01M0S39f0g01N8S3:Q37!#Nd3O3Q!s?%2t!s/'w!s/'z!s/'r!s/'|!s/'~!s/&32!s/'5g01NXS3;Q37O1S3<O3!s$3S3=!{U$O8S3>O3S3?!ug,2f1O2S3@Q1Cfbf1O2O3!#5u$i202rgpB1120!|C,!s$'i212R1pB0121O2fR!}2&_Q2LQ2UQ!#3w0`Q!#3l$_!s;2ZQ2Uf^!s;2\Q2Uf]!s;2_!#4S3`Q!~V%[!~V+`Q!~C%Z!~C/!sW,a!tS&`!sl/a!tS&_!s;2\!th4a!tS&]!s;2b!th'!s8+d!te&!tQ+!#3i,Q2fQ2H!#31'dQ2jfcQ!#3E2lQ2mfcQ2pQ!~P2!~,%!}Z/!}B%b!{-1!|z%a!s;2!|b$`!s;1!|J%_!s;23!~>6!{]%!}v%37Q!yY+!yP%f!yP/!yJ;!yD+0!vK&c!wY&b!vr/d!wY&!s;3!wY$a!s;2_!x@4d!wY&_!wY+d!wY&^!wY-!sU+e!t<&c!sj/e!t<&b!s;2_!tQ4e!t<&`!t<+e!t<&_!t<'!xm>hQ2jfg!xm9g!xmNf!xm7e!xm7d!xm7c!xm7b!xm7a!xm:j!xmXg!wB&e!vp/h!wB&!s;3!wB$d!s;2b!x%'!s8+d!w~&!xV3i!s}&f!sh/i!s}&e!s;2b!t:'!s8+d!t7&!x?BlQ2jfk!x?9k!x?Nj!x?7i!x?7h!x?7g!x?7f!x?7e!x?:n!x?Xk!w'&h!vn/l!w'&!s;3!w'$g!w'+l!w'&f!w'&!sQ+m!sf&i!sf/m!sf&h!sf+m!sf&gO5!wi@pQ2jfo!wi9o!wiNn!wi7m!wi7l!wi7k!wi7j!wi7i!wi:r!wiXo!vl&k!vl/p!vl&k!vl+p!vl&j!vl$!sO+q!sO&l!sO+q!sO&!sa$!w;<tQ2jfs!w;9s!w;Nr!w;7q!w;7p!w;7o!w;7n!w;7m!w;:v!w;Xs!vU&n!vU+t!vU&nO5g01OXS3A!#g913B!#dN%!#h-,3C!s:'!sH$D!s4'x!#[`&!s+%S3Eg01PIS3FQ1VQ1kO2S3G!#]=&VO2S3H!sa'k!#]V+l!sl3I!sK'!sY$JQ2>g01Q1S3K!s}%f1O3pB0000i222Ha!un$2S3LQ!sS$!sd'!s~/!sF$MQ!tg%2EO2S3NQ!t\+2E!#^L+F!t\3O!s|&!tL%2E!tL,!tF'P!tF0!sh0!sF$QQ3A!#Ym,tO2S3R!tt'!#mN,!s7%t!s1,u!tZ3S!u8&1\O2S3T!u8,1\!u8,:!s\3U!u801\!u85V!u81:O2S3W!u;1X!tI'}O2S3Y!tI-}!x9,~!tI3Z!tI1}!tI5[!w{1~!v[3\!v[$Y!za0]!sT'!#rw+!zS,o!tR3^Q1AQ3;g01QUS3_O1g01RAS3`Q!s3'aS3aQ1A!#KX$bg01S?S3cQ1A!sE$S]S3dg01TAS3e!s;'TlS3fg01UKS3gQ3gg01UkS3hg01VKS3iQ1Ag01W6S3j!s1&YS3k!tX$k!s7%X<S3lQ1AQ13O2S3mg01X_S3nQ1AQ2JO2S3oO3S3pQ!s9%!xa%qO3S3r!s9&2cO2S3sO3g01YBS3t!t&%Q!sZ,!z%$uO3O4g01YiS3vO7g01ZIQ!u@&Q3hO2S3wg01Zkf0f2g01[]S3xQ38g01\7S3yO2S3zQ1B!s9&Wf0f2O2Q3yO!v5$]C!t9$Lf1O3O4S3{i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x!#O:$6!sr$!#nW$e!#]X$f0!v,&|!uz&}!uo$Q1XQ3|!uY$O3!yC$6f0!y$,1S3~i277__arith!t9$7i287__sat48!s7$8i29!s7&9!s7$9i2:!s7%50!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&!tx%B!v302K!v%%40!xr%41Q2L!xu$]bS42!y2$L!s+$GQ2Hfwf0!#Rz&i2C1z!w0$CfFQ41f0O6!sL&vQ41!#SI'3BQ3EQ3GQ3IQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3XQ3YQ3ZQ3[Q3\Q3]Q!}&'!|p$Q!|x&Q3bQ!|d&Q3d!z@,fQ!|P$Q3hQ!|F$Q!|A$Q!{M,aO2S43O3Q!{H6nO2S44O3O4Q3vO7Q3wQ3{!z8%!z+%!y{%!ys63}!t$$!y^'n!y^,Q3~!yF%!y;%!y0%!x}%!xr%!xg%!x\%!xQ%!xF%!x;%!x0%!w}340!u?&5Q2WO3Q!wm&W!wm,y!wm$fxO!t|%CfDQ45!wg-xQ45Q2Ufw!wf~!wfX^O2S46!wf82YO2S47!wf[^!wf+2Y!wf~!wf'!u?$8Q2Z!wf,Z!wf,{!wf%y!wf+BQ48!wf-zQ48!x/&!wf~!wfV[O2S49!wf249!w[[[!w[,[!w[~!w['!u4$:Q2\!w[,\!w[,}!w[%z!w[+@Q4:!w[-|Q4:!w|&!w[~!w[O47!wP36!wP[Y!wP,^!wP~!wP'!~&$;Q2_!wP,_!wP+p+01@!wS%{!wS+>Q4;!wS-~Q4;!wt&!wS~!wSP4!wS33!wSZ!$/b$!wS%a!wS~!wS&!#;?$<Q2b!wS,b!wS0B!wS%|!wS+<Q4<!wS,p+01AQ4<!ww&!#4`~!#4`NuO3S4=!#9@0s!wY[t!wY,c!wY~!wY'tO2S4>Q2d!wY,d!wY0D!wY%}!wY+=Q4>!wY1CQ4>!w}&g01^@S4?g01^aS4@g01_jS4A!ss'g01a1S4Bp+01Eg01b6S4C!vR$:Q1AQ40!s/&!#U6'!s5&m!t6%2:O2S4D!s<0B!s<&E!s<0A!s<&F!s<0@!s<&G!s<+f~!s9&H!s9,}!s9&IQ3;!xl$!#s&2g01bSS4J!s0$c[S4Kg01d_S4LO4S4MO3S4Ng01edQ3yg01fmg01g_S4OQ1LO1Q!s-&O4S4PQ3:Q!vE$hhg01j1S4Qg01k8S4RQ!$$b9!s%UUO1S4SO1S4TO1S4!s5$VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kQ1tQ1\O3S4lQ4QQ!uO%!sB%mO1S4nQ2n!$$<&`O1O1S4oO3S4pO2S4q!v?+lAS4rQ4kQ2cQ2U!vc$E!$Ib02!s+-!s/2R!#~n%4s!#~y&!s$1S4tO1S4uO4S4v!tA%Q!t<&a!t<$!u'%!t~$wO1S4xO4S4y!sP1^!sP-!sK$zO1S4{O4S4|!sP1[!sP-!sK$}O1S4~O4S50!sP1Y!sP-}O1S51O1S52O4S53!sP01n!sP,!sK%4O1S55O4S56!sP1t!sP-!sK$7O1S58O4S59Q3;Q4@O1O3S5:O3S5;O3S5<O3S5=O3S5>O3S5?O3S5@O3S5AQ3x!|D$LO!$K%'1mJS5BQ4M!{O+2S5CQ5CO3eQ!~i,!sG$PO4eQ4?!tk$NQ4qQ5@!#7|dp-0!tb$!#8&3g01nO!s>$aQ1Af2O2f!s:$mS5D!~G%4S5EQ!#Y=+oKS5F!#8R8!#8iE!#Xx$!$S5%2S5G!#Og&aO2S5HO3g01ooS5I!#P03!$R;-!{,$!$2t$!zl+5JO2S5K!#9Z'g020VS5LQ3gO1g0218!tl7g021\S5M!sB7f4O6S5N!uNG!u>+4oO2S5OO3Q5IQ4=!tZ&O7O8!#;:@i2D4__x!#fz$Di2E4__p!#YB$E!x&,1dQ1ef!$O:%5P!#;[%5JO2O2Q24f3!sH&2!tV$!#Yq+1Q2JO2!#Vk$5Q!#;$$5R!#h:$!#`3'6!s+$D!s+$Ef0!sq%Q40!s]&SQ2!sz$!#h4'!#ZA%fbO4!#<vk24!tE&!|;&kO2S5T!#dE%!s<+nO2S5UQ2n!un$!sW&U!uj+5T!#\=$2O2!|k4q!|k1vQ5?g022@S5V!sN,!#Y6%Q4tf<!~''mQ2V!$=,$g023KQ1tg023hS5W!#9B$5XO2O2S5Y!tG$8Q2eQ3`Q1@O1S5ZQ5Z!#m8&?Q5ZO1S5[g024HS5\!tE&E!$7D%5BQ!#>I$FQ!#>DLD!#=4$5]!sT'!#>M&!#>@'!#>3'!#=~'4H!#=a:Q4JO3Q4KQ4LO4S5^!wM&_!#B\$1Q2UO4g025IQ5Zf0O2S5`O!$Qn%g025kS5af0O1Q5BQ5^Q4uO2O3O2i2F2bs!{8$F!w_6v!w_1yQ5>Q!wZ/5Q2U!#B7%Df:!w\+!s9%!w</!w4/5[Q!w#5_!#IO$!u>%Q!u2,Q!u,1x!u,%!u#<y!u#1|Q5=!u#08!u#&BQ4Ef8!u#0B!u#T^!u#F{!u#B|!u#050Q5<!u#0:!u#&AQ4Ff6!u#0A!u#T[!u#F~!u#A50!u#13Q5;!u#0;!u#&@Q4Gf4!u#0@!u#TY!u#E52!u#B3!u#16Q5:!u#0<Q2Uf~Q4Hf2!t|+f~!tyS1n!tyF5!tyB6!ty1!#@r'!t~0>Q2Uf}Q4If0!t~,}!t~Tt!t~F8!t~B9O4eg026h!u$%O2O6!s$3g027IS5b!s^/!#Cj%PQ5AO3O4S5ceQ5cg028Q!s?$!t3'EQ5^O!#Dk&59!s/'!#DS&!#E-'!#Ea+!#F<'!#Fo'!#GJ'q!tE,!#Dh'!s$3S5df0O4Q!t}+E!u}$dO4S5eeQ5eg029`S5f!vL$=Q1Cp+01GQ2tO2S5gQ1KQ40!$#`0!sI+~O2S5hQ1QO3S5i!sG6rO2S5j!wh$L!#FU$k!sL6|O2S5l!$I>$5mQ2>O2S5nO2S5oO2f{Q5fQ5iQ5of}!s1$kQ5nf~!s1$mQ2>f|Q1HO4!s$%!t+,!u1%!#;''G!#;'ME!#;'%p!s<&!#;4J!#;'GqQ4k!$p~$!tz-h!tz&5qQ4n!sD4j!sD-!#IK&!sI2l!sI1!$sO'5r!sQ&2>!$'{&S5seQ5seg02:;Q5q!v<%3:g02;DS5t!#<K$;dS5uO2S5vg02<mS5w!v$$uQ1VQ4kO4Q3:Q5vQ!s=,NQ4n!s=6G!#Sw+!sB4SQ5rO4Q3;Q5v!vV,S5xO3S5yeQ5yQ5f!u[$dQ1LQ40O2S5zQ1gQ40Q1lO2S5{O!$e6&3CQ1g!#Dc,!sE$!yp$}!sH&!#~,%!xQ$F!xQ&~O2S60Q1gQ5!#W2%61O2S6!$f4/Q5pO2S63!sM$p!sM&4O2S65!sM1]O2S66!sM$]!sM&7O2S68!sM04DO2S69!u>$!#B-%6!s'$;!sM1EO2S6<!sM$!zP&6=O2S6>!sM1FO2S6?!sM$!uL&6@O2S6A!|W%6BO2S6CO2S6!tF$!s|$!sZ$GO2!|S$zQ5{!#O^k!#`_=!#O38g02=MS6H!#OO[!s+%!#Ny7!s%5`!#W$96IO2Q3oO3Q5K!#Mi$3m!#ay&!#Nr93O6S6JO7S6KQ!#Oc%!t~B!tr%LO2S6L!t1$r!#Nt&!#NrA!#N\0!xh%eQ1eQ6I!#N-$5JO2S6Mf0O!$RD$6N!zQ'Q!#N85Ef0Q1q!#Mn'p+01EO3!#Mqk!yag!yd[Q!y_:6JQ!yyXmg02>1S6Og02>XS6P!x7-VO2S6QQ10Q1jO1O3S6R!x>&S6SQ5NO7O7S6T!y3JrQ6OQ!sh+!y$Ii2G4__p!#@[$G!vU,1cf1!y>$gf!#6#$f!#8H$6UQ1gQ5Q!$:I2!y,&!s+$Gf0Q1pQ1dQ6M!$5F,S6V!yG2!#T:kO4Q5fQ5}Q6GQ5fQ3CQ5|!#4>~!#4>@!y>X6LQ6O!#39+S6WQ!~y%X!xlI!~n&m!~n[gQ1Lf0O2S6Y!~^%Z!~^%f1!~];z!#;q'p+01C!~]~!~]~!~]~!~]%!#9R$mQ5HO3S6[!}Y0S6\!~C+]!xU+6S!x'J!}i<Q1ef0Q1aO!%'L$S6^!}t'_Q1gf1!}sDyQ1v!xL2!}br62Q6F!s/$0Q61g02?;S6`p+01FO1g02@MS6a!s5&!sX&5Q6E!s/$3Q64Q!sS%EO1Q!sN%E!sN+8Q6D!s/$6Q67!sN&D!sN+D!sN+;Q6C!s/$9Q6:!sN&C!sN+C!sN+>Q6B!s/$<Q6=!sN&B!sN+B!sN+AQ2>!s/$?Q6@!sN&A!sN+A!sN$!#K,+!#K5/!%'6'2A_S6b!#K7%H!#K7G5~!s/'!#K3I!#K&F6cQ4jO2S6dO2Q1gQ6d!yJ$O!#FS06bQ6cQ4mO2S6e!sO&e!sO>wO2S6f!sO&fQ2:!sO;zO2S6g!sO&g!sO>}O2S6h!sO&h!sO=51O2S6i!sO&i!sO>4O2S6j!sO&j!sO>7O2S6!$Oy%6k!sO'!#M;+!s$'S6leQ6leg02BdQ6cQ3:Q5tg02CnS6mQ1AO2S6nQ5wQ!s4$Q4jQ1l!#LY$!s=0m!s=9wQ2:!s=6z!s=9}!s=851!s=94!s=97!s=&;Q6nO1S6o!yb3S6pO2S6qeQ6qQ1HQ2>eQ2>eg02DM!{B&I!#SSMG!#KZ%rQ!{XQ!{OFQ6oO2S6seQ6sQ5fg02EWS6t!#X6%I!t{&J!t{NH!t{&u!s<&!u+K!}LHvQ5wg02F`S6wQ38Q4pQ3>O4S6xO4S6yQ1cQ!u3-!sU$Q!sP&l!sP&zO4S6{!sP?pQ3yO4S6|O4S6}!#Oi%~!#OP$!{h%2oO2S7!#q+&!u}+4oO2!ut%71!#B\~!#B\B!#AhP!#=7&!$?_%nO2S72O3S7!#wC&S74!#B+O!#Ap&!#uU$!sw%5O2S76!#A~F!#M]mS77!#B%~!#B%E]!#L$I!#A['!#z'%!#M;$6QQ1<O3S78!wP+9!#AQX6_!zj%f!zc0:!#A9OEO4S7;!wbk!#>7%!y>&Q5BQ6v!#x{$7<!yJ&=O!#x~&7<!u,,O2S7>eg02GgS7?!s\$pO2eQ38p-0g02HmS7@!~%&6xO3g02IJS7A!~J-g02JOS7B!sL-S7CO4Q!sv%7CO2n010!s#$20101eQ6yeQ5fQ6{Q6~!~f,4>!tq%5S!ti$!~R~!~RDK!~RO!$$z+!~6P!#X`'R!#X`HG!#M%~!#M%~!#M%3T!}~PrQ3qO3S7DQ5IQ!}s+!}pZU!{j&5Q!$&8$2:!#VvB!#Ve1G!#L%o!}k6kO2S7E!$'M%!}h'E!t|,O2e!|h&4l!}`+Q!}[,zO3Q!}V0Q!}Q,zO3S7F!}Q,F!}Q6{!}Q%}!#KE%1cQ70Q7!%TS&dQ2n!$1`$7GQ!$d?%2JlS7H!t@+2p!#uG$3yO3S7I!~#~!~#F!#T+9W!s@<\Q6JO7O7!#SF+!sO974Q79!#XgT6Y!s+$^f1!#J#&76Q7:!~`;y!#=czQ5fQ7GQ7I!$Lde!w]3!$;D%!$LfH72Q5IQ5OO!$LM@Q7Gf0!uskg02Kl!zn,oQ2UQ!#@k~!#@kt73!$P6$7J!#5kf!#@]%Q75!$P?$!#5k>Q!#@Clg02M<g02MgS7KQ2MQ2N!$%c$!#5M$!%BN&tO2S7Lg02NAS7M!#PD%7KQ5WQ1dg02Nf!sb+!sZ'!$'8%!%je&Q2UQ1t!s<'!sv$NO<!{`~!{`H!#s$+!ts%5IQ3u!{mDL!{mmO4Q1=!#7|&og02OHS7OQ1<f0O2S7P!#W3$7PQ1eQ2oQ5XO2S7QO2O2f~f1g02P!#8b'oQ!s_%1O2S7RO2S7S!sb$RQ7QO2S7T!#5B%!s<'!sx%!$?Q&S7Ug02PYQ7SQ7T!sL4Af0i2H1x!zv$HQ1tO1S7VO2S7WO2g02QBS7XQ7SO1Q7M!vr$AQ1g!s^$!sY'g!s=&7XQ1gf1f0O2O1i2I1y!sH$I!sN&7RQ7R!y>&7RO2Q7QQ7Wg02Q`!s~'!s%/e!t20!s19e!sS&!s{$g02RF!s7%g02RiQ1e!t[&4O2i2J1m!s]$Ji2K1n!s1$KQ2oQ2o!tb&2oO2Q5XQ7Vg02S!{r'!s%%5W!{x$!tT86m!sg&5Wf0!%bl$!s>$!{~%7NO<OBO<O6f0O4Q7U!$^Hh!#5]5!$L|+!#oRn73Q5IQ5G!|J+!sS?5GQ6OQ7J!#60&!#>#C!#w5A!tIT6[!tI+!#7UGD!xQ'!#|T%f0!#O7%Yf!%jb$f1Q1eQ7Y!|]+!sQ%f1f!s2$gf2Q5PO!$Kw7f0!}n&>O!$Ke+f<!#?Mli2L3Hx!#4`$LO2i2M2H!}~%M!zA%O8!#i+&7>!s+$!#E+%Q!#E#,1KQ7=O1g02T2Q1XQ4o!$L-$1!#E;%!#G:%!#Fr/4pO4!#GB4|!#GB=|O3S7Z!#GB+Z!#GB5}e!#k9'g02TR!sp/3:Q5t!ss%O2S7[Q6xQ3:Q7[Q6z!s/'|Q3;Q7[!#`#&S7\O4S7]eQ7]g02U\p,2fxQ2Hg02ViQ6oQ3;Q5tQ5uQ5uO2O1!t3$uQ4OQ2VO1!sD$uO1!$<l$1AQ2V!#a/+Q3;g02WmO1O5S7^Q4ZQ3:Q38Q3y!}M$8O1O3S7_!sa$?!sn$g02Y3S7`!t-'!t>%!sC&Q7`Q4x!s95{!s95~!s9452!s955!s958!uJ%!s9&!#cE2S7aQ5xQ6pQ7\p+01KQ!#doFI!#Z<%b!s<&!#dxJ!#do8S7cQ4J!#dp$Q2iQ2jp+01JQ2kg02Z9Q4!t+$5uQ4R!#?x$!s4&!s=&g02[CQ4kQ4OQ1\!%6t$!sU+P!sU,RQ2Q!s40R!s40S!s40T!s4,x!s/'{!s/&5r!sO,4U!s]/4V!s40W!s40X!s40Y!s40Z!s40[!s4,~!tB'!uK'55!s/'8!sX-`!sf0a!s40b!s40c!s40d!s40e!s40f!s40g!s40h!s40iO!|E-!s$aS7d!$?K$\LS7eg02]SQ!$hL$!$gv%!$>b%;Q7e!|{%fQ2MQ57!t_%!#q[2!$88C!s%~!s%N2I!$9g8!s${S7gO1S7hO!#tq6!s=8w!vj&7g!sf%i!sJ6zQ!s=8}!s=851!s=94!s=97!s=82N!s=9!#L$%!sB8O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!vN9!sk94!sk94!sk:V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=%!#}C4!s$c!t8$wQ4p!s/'l!s8-;Q6w!#6I$j!sR'!#BR$6wO2S7k!to$w!s]&4pO!#6|$!%ZO$7j!sU&!s%&uQ1AO2S7lQ6mO2S7mQ5uO2S7!u\$!s4$!s/$lQ6mQ5w!sV%!$uF$O4!$Z0%8!v7%!sYEn!sY+5!sYJ2Y!sY+2!sYK[!sY'4~!sYK^!sY+{!sYKa!sY+x!sYKc!sY+u!wY&n!#<m39S7oQ5dQ3x!$-M$^ZS7pQ3`!$[K$2S7q!t'$!s9+Q!sU$O4S7rO2Q1BQ7qg02_dQ2HQ!#Fm%yQ7_Q7ag02`fQ2i!#Dk$g02b3Q1AQ7cO2Q7\O5Q!$\X&8Q7rO3dQ3zQ3xQ1=Q1KQ2iO1O2f4f3f2f1f0OL!%^j-g02bSS7s!$'_%L!$'_MJ!#En%t!s<&!#EwJ!$'_F7ug02cYQ7oO1S7vf0!$YP$37!#Mr%!%{#$2d^g02egQ5xg02g0O2Q7vO2O2Q3>O3S7w!$Z%%3@!$]o%N!%yZ0N1rpB112N!v#%h4S7x!#M#%KQ7uQ7oO4!%b'0!vB%!#GZ$K!%b12!$[5$!u1$i9!u1&y!&L%$2j<S7zQ7u!s_$g02kD!sG&{!%bZ'!#RY$i2O1RpB012O!%gq1!wk+M!wkNK!wk&|!wk'!wtJ!wkH}Q!wa0!w65O!%c83N!u@$!w+'LQ7}!w+:M!w+&L!w+:}Q!vz%Q7zQ7}!ss&!vk3!vf%!%gB<!y&$!t7&M!%gH7!s@&!%gKJ!tV$O!%gN4!wQ$O!%gQ4p+01JO!%gT4p+01IO!%gW4p+01HO!%gZ4p+01GO!%g]7p+01P!%g`Q!z/2O!z/NM!z/&~!s<0!%b-%8!sa'!zNB!z<G81!z<CQ!z<BNQ81!z<:O!y'&N!z<981!z<-81!sP%!z<4!vb0P!vbNN!vL&2!v:'!vk'!v^B!vUH3Q7vf1!vU51Cf3!#_v$!v[$R!v[BOQ83!v[:P!v[&O!v[11!v['3!v[/3!sP%!v[2!}iAR!t/&Q!}i<Q!}iQP!}i:O!}i:N!}i:M!}i:L!}i:K!}i=T!}iR!z#+R!z#NP!z#&4!s<0O!s<&5!z4'!zFA!$DDF7vf3!z186!z1-U!z1BR!uX&S!uXNQ!uB&6!u0'!ua'!uTB!|YH7!{g:S!z^&R!z^14!{g'7!{g/7!sP%!{g3!vI57!vI-V!vIBS!vI&T!vINR!vI&8!u}'!vRJ!vIH9!vI:T!vI&S!vI15!vI'9!vI/9!sP%!vI0!#30@V!t,&U!#30;U!#30PT!#309S!#309R!#309Q!#309P!#309O!#30<Xf1O2S8:!#33M!yp29!yp$!sh2!yg1V!yg&W!ygNU!yg&;!s<0T!s<&<!s<0!$A#$S8=!yx'!zD8!z%H>!z%:W!xz&V!xz18!z%'>!z%/>!sP%!z%1!v//W!v/&X!v/NV!u[&?!uI'!v8'!v'+!uv9!umH@!um:X!um&W!um19!um'@!um/@!sP%!um-!|nAZ!t'&Y!|n<Y!|nQX!|n:W!|n:V!|n:U!|n:T!|n:S!|n=\!#<xR!y9'Y!y9&Z!y9NX!y9&A!s<0W!s<&B!y''!yXA!#=$G!yC8[!x>&Z!x>1<!%1-/[!uFNY!u0&C!tm'!s]'!uBB!{YHD!zy/D!u-%!zy0!uU3\!uU&[!sH$S8E!uX+=Q1KQ4tO1S8F!zx&[!zx2S8G!$,e'!t$%!sf3!v@+\!v@NZ!v@&!%^n&!vIK!v@HI!%Gh$!v@%I!uL%7f!v@>]!v@&\!xo1>Q!v5+\!v52!{~%ef0O1Q8Gg02lHS8JQ16!s8$16f1O1!}#'6f2O1f1!#Nt$BQ1AQ7Of3f2O2!s/%!|w$S8K!sz%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!tR&S8LQ8K!sB&4O1!t$$!sB&g02lf!#^?%3f0n20!$%P&12!s-%0i2P2b!~#%Pi2Q2b!%SH$Q!s+$KS8MQ!uM48L!~n$P!s+$Q!s+$KS8Nf0Q1<Q1DQ1<Q4!&\k%8OQ8F!$42%4tO!&v8&7OQ1<Q8O!uU$!s1$FO2O3dO4i2R1HpB212RS8P!#=C&!sz,Q1I!s2%O2dO3Q8FO3S8QQ42Q1=Q8FQ1=!xL5_!xL&^!{f&R!xO+@f0!xN&^!xN'S8!#Bs$O3i2S1b!u}$Sf1Q8O!%h|$!t'3^!t'&]!yQ1?Q8O!t%&]!yQ2g02mJ!#9T=`!sx&_!#9T;_!#9TP^!#9T9]!#9T9\!#9T9[!#9T9Z!#9T9Y!#9T<b!#9TLf@Q5f!#4%&!x%-Q2lQ!wr+!tL,1Cf@Q!&d|'!s>3tO2Q2u!s>5wO2!v39!sE%z!sE+\!sE7|!sE+[!sE7~!sE+!&cC4@Q32!sE+Y!sE75!sE+X!vn41CfB!#M6,a!vtEQ8MQ!}a11!'4q=1Q11Q!%ic;8T!~C&UQ1KQ8TO1S8V!~K&8T!~K3U!~K,V!~K&!~F'W!uE'!t_$!s}$!~F&8T!~F&VO3S8Xg02mdS8YQ1=Q8UQ!~K7af0p!|S%!|K/B!#7p+`!#7p3012SQ8PQ8QQ!t%&O!t%8bQ8U!t1$!#3N%Z!t,+C!#3N'a!#3N+[!t/2WQ8X!#4W&V!t/8c!u2%b!u21D!#3Q+b!u28f3Q8U!#4L,!tg/Q8OQ!tX+f0i2T4Hms!&=#$T!wF%Q8Ff0O6!s3'V!s3,g02n@S8\!zK+1JQ37eS8]O2S8^!#>;/_!#>;M!%E%%8_!s<0\!s<&`!s<0[!s<&a!#>C&!#>p7!#>UEg02n^S8bQ7dQ8]!{t$1Q1Uf<Q8]O1!#s@&UO2O6!zM&8^!#3J$!uw+AQ1W!uw%cO2S8d!uw0`!uwN^!uK&e!u9'!v$'!us+!uf9!#FaF!uX&c!uX'KQ5SO1S8ff=Q8c!u`+8f!u`/dQ8f!u`/B!&sK-!'?D&!#<b$S8g!uz%hO2S8i!uz0a!uzN_!uz&j!uV'!v'J!uzNh!uz,8jO1S8kf>Q8h!uz,kO2S8l!u},iQ8k!u}/C!u}&2y!u},2y!u}&m!u}%nO2S8o!u}0b!u}N`!u}&!$?j&!v-K!u}Nn!u}&8kf?Q8nO1Q!uj/o!uj2DQ1T!uP%qO2S8r!uP0c!uPNa!uP&s!u+'!uYJ!uPNq!uP,@Q8q!uP2r!uP2EQ1O!uP%tO2S8u!uP0d!uPNb!uP&v!u+'!uYJ!uPNt!uP,AQ8t!uP2u!uP2F!zf&3!'J',3!'I~%8w!uj%xO2S8y!uj0e!ujNc!uj&z!uF'!usJ!ujNx!uj,BQ8x!uj2y!uj2G!uj'4!uj-4!uj&{!uj%|O2S8}!uj0f!ujNd!uj&!#jA'!usJ!ujN|!uj,CQ8|!uj2}!uj%!%cY,fH!#F[9H!%cn$90Q2uO3S91!sD3wO2S9!#Dy&!$Eo$9!si4zO2S94!sK&d!sK%5!sK3|O2S9!#I[&c!sK%7!sK3~O2S98!sK&b!sK%9!sK232O2S9:!sK&a!sK%;!sK35O2S9<!sK&`!sK%=!#G,2J!#G,,i!#G,4S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2f7Q5fQ91Q9D!#C+&f!t'$BQ1=f!vu%!#BN$g02oc!y<$=Q1K!#<P$Q2K!$h6&=!#Tv&KO2Q3A!y_,!$xA$!vx%2Q3W!$xQ&!z&$!%?n&!u++000!sd&f!sd2f!sd5h!sd8!$`\FA!se,!t0,h!t05j!tn=j!sd2j!sd5l!sd8!$k&@Ap+021!t&121!t&423!th<!sA&!sd,3!sd55!sd71!&Bn\7DQ3tQ3pO!$l?@!y`$!&BU4\O2Q3|!zz$!&BMpi2U!&^T%!sg%Ui2V!s7%6!$`4$Vi2W!s7&!#J<$Wi2X!s7&!&`=$Xi2Y!s7&!uA%Yi2Z!s7&!uL%ZO8Q90f6O6!|Y$3Q9C!|Y&1K!xw&e!w5%1!|h/!~8%fO1!|o,30@S9E!sW$O1Q92f5!sz&5Q9B!sz,8~!sp7e!sp,Q!sk%dO1Q94f4!sk&7Q9A!sk-z!sk7d!sk4cO1Q96f3!sk&9Q9@!sk-v!sk7c!sk4bO1Q98f2!sk&;Q9?!sk-s!sk7b!sk4aO1Q9:f1!sk&=Q9>!sk-p!sk7a!sk4`O1Q9!&LD$37Q3?fBf1g031If1Q3=!s%$zf0O5O2i2[2Hr!sc$[!s+$N!%PL2i2\3E2!yN%\i2]3E2!yl%]i2^3E1!z2%^i2_3E1!{-%_i2`2E!s?%`i2a2E!s>%ai2b2E!z0%bi2c3E1!sq%cO4!#V0%!#Qn%i2d4__rc!s4$d!tg$Ti2e4Hinv!s4$!$pr%n211100001012!s/$0!#iG$Ri2f4Hfr!#cx$f!sTEg3H!';G%g!sSC!s+$1!sL'0!sL-12H000i2h1e!u0$hi2i4Hsok!s4$ii2j3Hfb!s3$ji2k3Hv!s3%ki2l5Hpins!s5$li2m4Hsc!v;%mi2n3Hs!v&%ni2o2Q!#3;$o!vJ'p2Q!#U+$p!s8'q2Q!&js$q!s8'r2Q!w$%r!s8's2Q!~J%s!s8't2Q!wc%t!s8'u2Q!xh%u!s8%!uq$o!s+$p!uw+0!vE>q!vE7!sL4r!sLHs!sLHt!sLHu!sL=!'%o=_Q2jf^!#f:7f^!#f75!#@Q'0Q1J!#C`60Q!'o4%Q!#b=50Q8g!sC$!'H678m!sB%!'G}7!'pz$!'Gl8!'r8$!'GS78!#dZ$fY!sB7{!sB%!#c0'!$K>+Q!'G:%b!s/'W!s/&8g!s/'m!sA'J!s/'T!s/'O!sJ'!'GW&8{Q!'Fu6!$L3%!tb&!'+/$a!#zhNei2v3CS!}%%vi2w5Csp4!|Z%wi2x3CPW!s3$xi2y3CI!s3%yi2z3CIP!s3$zi2{3CS!s@%{i2|3CS!s@%|i2}3CSI!s3$}i2~3CZ!sM%~i303CZOpB2130i313CZ!sM$31i323CZS!s3$2i333Cf!sZ$33i343Cf!t%$34i353Cf!sZ%5i363Cf!sZ%6i373CfZ!s3$7i383Co!sg%8i393Co!sg%9i3:3Co!sg%:i3;3Co!sg%;i3<3Co!sg%<i3=7Cnofas!~_$3=i3>6Chooks!s6$>i3?5CTOT0!s5$?i3@6Cflush!s6$@i3A3CWB!s3$Ai3B3CP!sP%Bi3C3CI!s3%Ci3D2C!tN%Di3E3CZ!tu%Ei3F3Csp!s3$Fi3G4Cre!tX%Gi3H2MSpB013Hi3I2HU!s2$Ii3J2G!xP$3Ji3K3G18!s3$Ki3L3G19!s3$Li3M3G1!~^$3Mi3N3f21!s3$Ni3O3f2!s@%Oi3P3f!sZ&Pi3Q3f!st&Qi3R2f!s?%Ri3S2f!s>%Si3T1M!s1$T!y|$Oo").
Qed.

  (** inflate + 0x2744 (updatewindow's return) with a0 = 1: `beqz a0` falls through, mode = 16209 + 1 = MEM into
      state->mode (s11 = the state), a0 = Z_MEM_ERROR, jump to the epilogue (pc6_ret). *)
  Lemma lv_R1 : forall (R : bvmap 5 word) (M : word -> option byte),
    iframe6 v M -> getr R 2 = zw (cv_sp v - 256) -> getr R 10 = zw 1 -> getr R 8 = zw (cv_S v) ->
    mapped M (cv_S v) 7176 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 pc6_ret) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16210)) s6u_rom)
      /\ getr R1 10 = zw (-4) /\ getr R1 2 = zw (cv_sp v - 256)
      /\ (forall rg : reg, reg_in rg [10; 11; 12]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M HF G2 G10 G27 MS.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr. unfold mapped in MS.
    symex s6u_segs (CFG [] [] [] [pc6_ret] []) 10%nat [false] [RVal (ELit 16209); RVal (EVar 34%nat)]
      [(2, EVar 32%nat); (10, ELit 1); (8, EVar 33%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 7)] NoRegions
      [cv_sp v - 256; cv_S v; cv_flush v] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN2" G end.
    exists R1. split; [by_run Hms1|].
    symex_reg HR1 (10%bv : reg) as Q10. symex_reg HR1 (2%bv : reg) as Q2.
    split; [exact Q10|]. split; [exact Q2|].
    fr_weak Hfr1.
  Qed.
End Denied.
End FXG.

Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(** The whole denied call, from updatewindow + 0x70 (FL_A_ZB, where inflate_fl_W's TWF hands over with the hook's
    a0 = NULL) to inflate's return. *)
Section DEN.
  Variables (R0 RW regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp fa ff sz : Z).   (* E9z (      ): sz = the asked window size (TWF) *)
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q).
  Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis HT : TWF R0 RW q inp outp s zc f fa ff sz mem.
  Hypothesis RK : rkeep RW regs FL_KEEP.
  Hypothesis G2 : getr R0 2 = zw sp.
  Hypothesis G1 : getr R0 1 = zw ra.
  Hypothesis P10 : getr regs 10 = zw 0.
  Hypothesis P2 : getr regs 2 = zw (sp - FL_ZWD).
  Hypothesis SP0 : 0 <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.

  (** The walk context at the call (cvW with no window, as in TWF). *)
  Definition cvD : icv := cvW R0 sp q inp outp zc f 0 0 fa ff.

  Theorem inflate_fl_denied :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (sx : inflate_state) (cx : icall) (rx : iregs),
      let s' := iset_mode (sL (sR sx rx) (cR cx rx) rx) MEM in
      let r := zret_of_icall (cL cvD (sR sx rx) (cR cx rx) rx) Z_MEM_ERROR in
      inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx)
      /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ frame_mod mem mem' (wz (iblocks q (2 ^ is_wbits s)))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ 0 <= ir_put rx <= NO /\ zlength (zr_output r) = ir_put rx /\ - IPAD <= zr_consumed r <= n                               
      /\ FL_IREP mem' q s'
      /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + ir_put rx) (NO - ir_put rx)
                   (zr_strm r) p fa ff
      /\ holds RSX mem' outp (zr_output r)
      /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r)).   (*        (data_type, 10-30) *)
  Proof.
    pose proof ICall6.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct HT as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.   (*        PAD_OBLIV: TWF's pad pd *)
    destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp.
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp SP0 SP47; lia). exact E. }
    subst sp0. fold cvD in C, HX, WR, HMC.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q23 & Q27).   (*                    1.4's WSTR names x23 and x27 *)
    cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q23, Q27.
    pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold).
    (* E9p (      ): the leave's icall on the padded record is the model's, padded; its state is the model's *)
    assert (Ecf : cL cvD (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx) = InflatePadObliv.cpad pd (cpad (cL cvD (sR sx rx) (cR cx rx) rx)))
      by (rewrite cR_padq; apply cL_padq).
    pose proof (CCUR_cLR cvD sx (InflatePadObliv.cpad pd (cpad cx)) (rpad rx) CIv RIv) as HCC. rewrite Ecf in HCC.
    unfold CCUR in HCC. cbn [cvD cvW cv_NI cv_NO InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in HCC.
    rewrite Ecf in HMC.
    change (sL (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx)) with (sL (sR sx rx) (cR cx rx) rx) in HMC.
    destruct HCC as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    set (cf := cL cvD (sR sx rx) (cR cx rx) rx) in *.
    set (sf := sL (sR sx rx) (cR cx rx) rx) in *.
    pose proof (cL_fields cvD (sR sx rx) (cR cx rx) rx) as (J1 & J2 & J3 & J4 & J5 & J6 & J7). fold cf in J1, J2, J3, J4, J5, J6, J7.
    pose proof (cR_fields cx rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws). fold sf in Gblk.
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    assert (Hno : ic_next_out cf = ir_put rx) by (rewrite J1, K3; reflexivity).
    (* the memory facts at the call *)
    unfold LMEMC in HMC. cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r] in HMC.
    rewrite (iset_head_id0 sf) in HMC by (unfold sf; rewrite sL_head; exact (InflA_Head3.sr_head sx SR)).
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc & Lleftc).
    unfold INF_FRAME, INF_SCRATCH in Mf.
    pose proof (ic_d_fS _ C) as DfS. cbn [cvD cvW cv_sp cv_S] in DfS. unfold sep, INF_FRAME, INF_SCRATCH in DfS.
    pose proof (ic_d_ZS _ C) as DZS. cbn [cvD cvW cv_ZP cv_S] in DZS. unfold sep in DZS.
    pose proof (ic_d_SP _ C) as DSP. cbn [cvD cvW cv_S cv_P0 cv_NO] in DSP. unfold sep in DSP.
    (* 1. updatewindow's NULL path *)
    (* zlib 1.4 (                 ): the saved s0..s5 are S, pend, ZP, bits, out - left, s5 (J6U/ITok6 UWC); updatewindow's
       epilogue gives S back in x8, which is what the MEM branch needs *)
    assert (HU : UWF cvD mem (cv_S cvD) (outp + ir_put rx) strm (ir_bits rx) (ir_out rx - ir_left rx) (bv_unsigned (getr RW 21))).
    { unfold UWF. cbn [cvD cvW cv_sp]. unfold UWC in HUW. exact HUW. }
    destruct (uw_null6 cvD C regs mem _ _ _ _ _ _ P10
                ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(rewrite (EQW 18%bv ltac:(inl)); exact Q18)
                ltac:(rewrite P2, KZWD; cbn [cvD cvW cv_sp]; unfold INF_FRAME; f_equal; clear; lia) HU Ms)
      as (R1 & Hms1 & A10 & A2 & A8 & _ & _ & _ & _ & _ & Afr).
    cbn [cvD cvW cv_sp cv_S] in Hms1, A2. unfold INF_FRAME in A2.
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 0)) in *.
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 2. inflate's MEM branch *)
    assert (HF1 : iframe6 cvD M1).
    { apply (iframe6_local _ mem M1); cbn [cvD cvW cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    assert (MS1 : mapped M1 p 7176) by (intros x Hx; subst M1; apply wbytes_grows; exact (Ms x Hx)).
    destruct (lv_R1 cvD C R1 M1 HF1 ltac:(cbn [cvD cvW cv_sp]; exact A2) A10
                A8 MS1)
      as (R2 & Hms2 & B10 & B2 & Bfr).
    cbn [cvD cvW cv_S] in Hms2.
    set (M2 := wbytes M1 (zw (p + 8)) (Z_to_le_bytes 4 16210)) in *.
    assert (EQ2 : forall x : word, ~ (p + 8 <= bv_unsigned x < p + 12) -> M2 x = M1 x).
    { intros x Hx. subst M2. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 3. the epilogue *)
    assert (HF2 : iframe6 cvD M2).
    { apply (iframe6_local _ M1 M2); cbn [cvD cvW cv_sp cv_R0]; [exact HF1 | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ2. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    destruct (epi_run cvD C R2 M2 (-4) HF2 ltac:(rewrite B2; cbn [cvD cvW cv_sp]; reflexivity) B10)
      as (R3 & Hms3 & E10 & E2 & Esv & E3 & E4).
    cbn [cvD cvW cv_sp cv_R0] in Hms3, E2, Esv. rewrite G1 in Hms3.
    exists R3, M2, sx, cx, rx. cbv zeta. fold cf sf.
    split; [exact EQL|]. split; [exact LN|]. split; [exact EWB|].
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split.
    { (* only the two state scalars were written *)
      split.
      - intros a Hout. pose proof (u64_range a) as Ha.
        unfold iblocks, FL_ISTATE_N in Hout. rewrite HW0 in Hout. cbn [Z.eqb outside wz map fst snd app] in Hout.
        unfold in_rng in Hout. change (Z_to_bv 64) with zw in Hout.
        destruct Hout as (H1 & _). rewrite u_zw_small in H1 by (clear - CS; lia).
        rewrite EQ2 by (clear - H1; lia). apply EQ1. clear - H1. lia.
      - intros x Hx. subst M2 M1. apply wbytes_grows, wbytes_grows. exact Hx. }
    cbn [zret_of_icall zr_rc zr_consumed zr_output zr_strm].
    split; [exact E10|]. split; [exact E2|].
    split; [rewrite (Esv 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]].
      - rewrite E3, (Bfr 3%bv eq_refl), (Afr 3%bv eq_refl), (EQW 3%bv ltac:(inl)). exact W3.
      - rewrite E4, (Bfr 4%bv eq_refl), (Afr 4%bv eq_refl), (EQW 4%bv ltac:(inl)). exact W4.
      - apply Esv. cbn [In]. clear - Hrg. tauto. }
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
    split; [exact Hput|].
    split; [rewrite Hno, arr_slice_length; clear - Hput; lia|].
    split; [clear - V1 V2 V3; lia|].
    split.
    { (* FL_IREP: the leave state with mode = MEM, window NULL *)
      unfold FL_IREP, ISREP6, IRANGES. rewrite HW0. unfold FL_ISTATE_N, FL_WIN_N.
      split; [| split].
      - split.
        { subst M2 M1. apply (is6_upd_mode _ p (ISP strm 0) sf 16210); [| clear - CS; lia | unfold is6_SIZE; clear - CS; lia].
          exact (is6_upd_window mem p (ISP strm 0) sf 0 Lsc ltac:(clear - CS; lia) ltac:(unfold is6_SIZE; clear - CS; lia)). }
        cbn [is_lens is_work is_codes is_window is_window_blk iset_mode].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Llens | ..] | ..]; cbn; clear - CS; lia|].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Lwork | ..] | ..]; cbn; clear - CS; lia|].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Lcodes | ..] | ..]; cbn; clear - CS; lia|].
        split; [intros X; exfalso; apply X; reflexivity|].
        split; [split; [intros _; rewrite Gblk, Y15; exact EWB | intros _; reflexivity]|].
        intros X; exfalso; apply X; reflexivity.
      - cbn [is_mode iset_mode]. unfold HEAD, MEM, SYNC. clear; lia.
      - unfold IRANGES, FL_ISTATE_N, FL_WIN_N in RG. rewrite HW0 in RG. exact RG. }
    split.
    { (* the stream: untouched since the call (the leave stored it before updatewindow) *)
      unfold izs6 in Lzs. cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs.
      destruct Lzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      replace (inp - IPAD + (ic_next_in cf + IPAD)) with (inp + ic_next_in cf) in Z0 by (clear; lia).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg].
      rewrite Z.add_0_r in Z0. rewrite Hno in Z24.
      replace (n - ic_next_in cf) with (ic_avail_in cf) by (clear - V3; lia).
      replace (NO - ir_put rx) with (ic_avail_out cf) by (rewrite <- Hno; clear - V6; lia).
      subst M2 M1.
      repeat match goal with |- _ /\ _ => split end;
        (apply cell_write_other; [apply cell_write_other; [eassumption | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]). }
    split; [| unfold izs6 in Lzs; cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs;
              destruct Lzs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); subst M2 M1;
              apply cell_write_other; [apply cell_write_other; [exact Zdt | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]].   (*        (data_type, 10-30) *)
    (* the output written so far *)
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl. rewrite Hno in Hl |- *.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    assert (Lout2 : cells s6u_segs M2 outp 1 1 (ir_put rx) (arr_get (ic_outbuf cf))).
    { subst M2 M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
      apply cells_write_other; [apply cells_write_other; [exact Lout | ..] | ..].
      all: cbn; clear - CS CP0 DSP E0 Hput; lia. }
    eapply cells_extf; [exact Lout2|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.
End DEN.
End FXG.

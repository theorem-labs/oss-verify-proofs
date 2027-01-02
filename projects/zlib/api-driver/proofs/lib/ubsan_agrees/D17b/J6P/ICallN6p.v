(*         P2-B: J6U/ICallN6 on the plain image (                    ). *)
(*         P2-B: J6U/ICallN6.v ported to the plain image by renames (                ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import ICall6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv.   (*        PAD_OBLIV *)
Import InflLv Infl6A.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ICallN6p () := KReplay.lz_vm "#$^CC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!u5D!vJ>1Z!vC/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!tp@1C:!t1U4D17b3J6P9InflCtx6p4cv_SC56Stdlib6ZArith6BinInt1Z3sub!t7j5cv_sp!ssj9INF_FRAME!sw`8UpdWin6p3UWF!wzZ6MemRel6mapped!uVj6ic_ret!{oW5Hoare6ret_ok!x&nR0!sskic_sp!~\83and00!zL<2le!zh=ad!wCk9IMG6P_TOP!swj;INF_SCRATCH!uS>t!uS=pow!sC<6modulo!wdnZP!yNn!ssl4ic_S!u\nI0!u\n!sspNI!u]nP!tho!sspNO!u]nWB!thn!ssqN!#@x8or0!vlk8ic_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!ssof!ssj6cv_opq!stj9ic_nofastI!#GT<!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#HHZSymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbelow!#WT`4cell!tb\2DP5DPImg5psegsK!#a?:3nat!#_13!sE2!#]^`!#Z_';pc6p_uw_re!#?t82ex00I!#YFU6CatSim6msteps!#b{bmkst!#av@7Z_to_bv!v6i7!v6$z!#`S]D6P6Segs6p7s6p_rom!uxW7CatExec6wbytes!#j6:?!s<26BvBase=!v2$le_!sc$!#hG;4bool00!|%Z9!#eS$Tac6reg_in!zw<4lis!{??!sF%1K!tvA2C4!#Zp%9micromega9SatDivModCZ_mod_nonneg!s,&!#[I;>pow_pos!sNC:pow!sJ&K!#kD:1!v}<:comparison!#`3=7!sL%eI!uT5:ZM!s1';!s\%!wd$!#ma=!vh%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE4!sIE2!sIE!u,E3Op2!{x?!v<$1!v{<8B!um&C!yl@CZ!sT$Checker_sound!}<B1!sxA=!sx0C!z$<4findC!|b78eq_ind_r!tW,5Lists7ListDef6Forall02I!#Lu\Ex28sidecond!#5W[!so+c_denot!#6Fc3mkEC!#><;app!#7PdNoVals!snd2F!#9+d3F0'K!x1j1K!#~w?5Instr;branch_!sX&!#yic4e!~&%!u:j3!soa6region!uOm2!uOk5!#}teed!#:r?3!sD@1!#:rE8!#79H3!#5u;!$'L&2!t;F6!sJF3!#>p<add_0_r!#LA`<cell_read_a!#vH=mul!#vH<of_nat!#IX_3rdn!vrD1!#F~Rbytes_le_to_Z!#9?B1!#8N`9scs!#8Oi=!t`%_of_rev!#EI73and!u$\!t8,7pins_ok!#B^<prod00I!#3Si0K!t7A!}YG5!}YI5!#B^D!#V]`<InflArmLib6p8mod64_!$#6a!sy7hi!#66evv!yAd8vb_goal!#PV<3nat!#PUe8f!t7&!{Derg!sp$I!#<@g!#DNa7flat_ok!#C`<snd!t1a6sok!t0@fst!#6AJ>Riscv!sE+8store_ok!w[d>symex_!sv+!}\5;ZifyClasses;rew_iff_rev!#]72Peano2le!#Pl7!sk/5mkre!#:^34Znat5Nat2Z6inj_le!#\P@;bv_unsigned!t?B7!u+&!sMB9and_morph!#Lq8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#>J<to_na!#;Id8!}q&!~ce;!z-&ound!#FI`3cfg01!#3S`5aview!#5|e4RVal!uFa9sym_state!#JLl3!#6jasentry00K!smh!wsb!v?-!#8Ka3run!{0e!uK$!t_%!#82;6length!#:Jaregs!#8;\!wL+_reg!#=]echanged!soesr_pins!uMa5sr_i!#=@binv!v~d4s_pc!sia9mem!#K{_!v2+_log!$Vw=N00!#<L@5bv_eq!#j}9x01!#;h76!#a[$!#aw;tra!x\c6sr_getC3!u3%7tactics<f_equal_help!t0^Aux:zw_neg_mo!{He:!#q9$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Denied.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation spi := (cv_sp v - INF_FRAME).

  (** updatewindow + 0x50 (the store of ZALLOC's result into state->window) with a0 = NULL: the store, the taken
      `beqz a0` to + 0xfc, `mv a0, s2` (s2 = 1), the epilogue (ra, s0 .. s4 from the 48-byte frame at spi - 48), `ret`. *)
  Lemma uw_null6p : forall (R : bvmap 5 word) (M : word -> option byte) (f8 f9 f18 f19 f20 : Z),
    (*                    this lemma walks UPDATEWINDOW, whose registers 1.4 did not move (my carry had renamed them
       with inflate's map): s3 = state, s2 = 1, and the epilogue restores s0 .. s4 *)
    getr R 10 = zw 0 -> getr R 19 = zw (cv_S v) -> getr R 18 = zw 1 -> getr R 2 = zw (spi - 48) ->
    UWF v M f8 f9 f18 f19 f20 -> mapped M (cv_S v) 7176 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_zb) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 pc6p_uw_ret) (wbytes M (zw (cv_S v + 88)) (Z_to_le_bytes 8 0)) s6p_rom)
      /\ getr R1 10 = zw 1 /\ getr R1 2 = zw spi
      /\ getr R1 8 = zw f8 /\ getr R1 9 = zw f9 /\ getr R1 18 = zw f18 /\ getr R1 19 = zw f19 /\ getr R1 20 = zw f20
      /\ (forall rg, reg_in rg [1; 2; 8; 9; 10; 18; 19; 20]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ICallN6p ()) [] "#'~5p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1pB1!tg%3nS1AQ!s%-g004LS1B!se%4fS1Cf6g005hS1DQ!to$6KS1E!t]$!u&$FO1S1Gg006iS1Hg007ES1IQ15Q1GO2dO3S1JO2g007hS1Kg008mS1LO1O3Q!t5$Q1Cf7Q!t'$Q1EQ11!s%$!uY$M!u#%NQ1HQ!sy&N!sy&OO2Q!st$9KS1Pp,1v!sR%Q!s}/8!s}-2Q1MO1S1RO1S1S!sx-S!sx&T!sx$!sR$!w,&U!sr/9!sr1!sI&V!so-V!so&W!ti':WS1XQ1Xg00;4S1Y!tt%g00<AS1ZO2S1[!su'!s%+1!t%+\!s,%]O1S1^O1S1_O2O1O3g00=Rp,1vf9f8f7f6f5f4O7g00>\f:Q!v''!t$11!yd71!t=/`O1!s$%S1aO1S1b!s6'!s:%c!tG$?ap,1vp,1C!x@$@oQ1Cg00B0!tB'!vA+3O1!v9-!vr&!v>%dO2!u|$C=!ss0DJS1eg00DeS1fg00EAS1gQ1gg00E^Q1Z!sK$FoS1hO2Q!vk'O2Q!s[$HBS1iQ!w%-H^S1jQ1V!yi-1Q!u[%S1kO1S1lO1S1mO2S1nO2!xV$Ag00I;S1o!so+!sd$!|r$pO2S1qQ1LO3S1rO2S1s!t_$I[!u;,Q1eQ1iQ1Lg00JhS1t!tr-!s?$gQ!s:'!t#$!w-$uO2Q!tP,Q1o!sJ1!~D$vO2S1w!tK$O2!tE$L5!tE6!xj+O2S1x!tC-!y%+cO2S1y!t>3!sE+!u[$z!u[&{O2S1|!t<$MA!u[9NNS1}!u[6}!wM+O[S1~!sH,n!sM&f!uR$7O1Q!sD/i!s4+Q!x&,kO1S20O2S21O2!s$%g00Ph!t`9R5S22!t`5!s:'g00SBS23!t`8LQ!s?/i!s4+Q!tH0TO!tH2f!tH%U\S24!tH64!tH+ViS25!tH0g00X6S26!sU$!wU$!sG'!wJ$!s:'4!s:-!t&&!x`'!sw/f!sd-!{a24O1S27O1S28O!uC&!sj-!u,-!y&'!tB,pO2!z7+!u{+XP!u{9Y`S29!t`0!s4&!tZ$\!tJ%g00[0!sf9\?S2:!wJ0:!uH4;O1S2;O2S2<!st&]N!st2!sw,^^S2=!sw0!s4&Q!sd%!sU2_kS2>!sU0>!sU5!sR&a8S2?!sR0?!sR0!tk&bFp!#5<-cWS2@g00d3!s=0eAS2A!~X-u!s<$f!z&/2A!~#1g00g]!uo/!~a%!|^+S2B!sZ$!}C&!s@-!#><'hk!sf4!{i,S2CQ2A!|I+!s@-!sf+j9!tn1!yL+!zU,g00kG!ua0lVS2DQ1XQ1[Q1hO2S2EQ1gQ1Z!s4&F!u}04g00mX!t5/DQ2EQ2F!v'04g00ng!sL/B!sO-!ux44!u8'106!s[/C!s[,!um5!s[,1E!t^7!us54g012T!sR1!uR-!u8313c!sR>!u;5g0152!sX=!u86g016A!sX>!u887!~J/!vv%!u/-!v|@8_p!v|3!sa/!w&?9n!tv2!s^/!tv8;=!sX2!tg3!v0:<Lp!uV4!sa5!tA5!ty+=!#>A-!yZ&!t83!sg@>j!sg-1f!#?d,!#7m,2!#I4$2GO2S2HO2g01@9!s^2yQ2EO2Q1eg01AJS2Ig01BMS2Jf\!}#$X!#@g0bO1S2KO2S2LQ1vO2S2Mg01CUS2NQ!s%7g01D4S2O!tW%PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2Vg01DSS2WO5Q1eQ2IQ!tT'2L!#?O$2XQ2Vf[!sF8EQ1]O1S2YO2S2ZQ2VfZ!sN;:O1S2[O2S2\Q2VfY!sN;!#Fq$FO1S2]!u7%^O2S2_Q2VfXO5!sX3_O2S2`Q2VfWO5!#7u+1EeS2aQ1>!s%$eg01F?S2bQ2Jg01GCS2cp,2fxf_g01HES2dQ1<g01HkS2eO2S2ff^g01J9S2gO5Q!sT'0Q!sO$Q2WO2S2hg01KES2if^Q1K!#CG0!#IJ,27!#Hl'2jO2S2kO1S2lg01LHQ2VQ1LO2S2mO3Q2gO5O3!#?K&=Q1Cf0!#Hy&GQ1HO3S2nO2Q1UO3S2o!sO9V!sO&pO2Q1KQ2LO1S2qO3S2r!sW9v!sW&sO2S2tQ1Kf]!#O[$!sS7E!#N\$2u!s[&!zL$wQ1Kf\!s[=S!sS&xO2S2yQ1Kf[!sS=N!sS&zO2S2{Q1KfZ!t]?2!z>$|!s[&}O2S2~Q1KfY!s[%6Q15O1S30Q1Bg01MES31g01MeS32f0g01NmS33Q30!#M%3O3Q!s?%2p!s/'s!s/'v!s/'n!s/'x!s/'z!s/'}g01OMS34Q30O1S35O3!s$1S36!zh$OmS37O3S38!uW,2f1O2S39Q1Cfaf1O2O3!#44$i202rgpB1120!#Cp+!s$%i212R1pB0121O2fR!|9&^Q2MQ2VQ!~A1_Q!~6%^!s;2!}{$]!s;2!}h$\!s;2_!~u'!s8+`!~_&!t_'!sU,`!t<&_!sj/`!t<&^!s;2\!tQ4`!t<&\!t<+`!t<&[!t<'Q!~L-Q!~G$!}l+cQ2ffbQ!~$3hQ2ifbQ2lQ!}32!|h%!|=/!{}%a!zF1!{]%`!s;2!{E$_!s;2!{,$^!s;2~!|y,30Q!xl+!xc%e!xc/!x]9!xW+0!v2&b!w'&a!vY/c!w'&!s;3!w'$`!s;2_!wj'!s8+`!wg&!x?3d!s}&b!sh/d!s}&a!s;2_!t:'!s8+`!t7&!x$BgQ2fff!x$9f!x$Ne!x$7d!x$7c!x$7b!x$7a!x$:i!x$Vf!vl&d!vW/g!vl&!s;3!vl$c!vl+g!vl&b!vl&!sQ+h!sf&e!sf/h!sf&d!sf+h!sf&cO5!wR@kQ2ffj!wR9j!wRNi!wR7h!wR7g!wR7f!wR7e!wR:m!wRVj!vU&g!vU/k!vU&g!vU+k!vU&f!vU$!sO+l!sO&h!sO+l!sO&!sa$!v|<oQ2ffn!v|9n!v|Nm!v|7l!v|7k!v|7j!v|7i!v|:q!v|Vn!v>&j!v>+o!v>&jO5g01PMS3:!#F|,pO2S3;!#[=%!#b'-!s7%!sE$<!s4'q!#RQ&!s+%S3=g01Q>S3>Q1VQ1mO2S3?!#T-&VO2S3@!sa'm!#TG+n!sl'S3A!s/'B!sN'!s\$CQ2@g01QfS3D!t$%f1O3pB0000i222Ha!un$2S3EQ!sS$!sd'nO2S3F!vO-2S3GQ!tm%2GO2S3HQ!tb+2G!#UC+H!tb,I!s/'J!t&&!tR%2G!tR,!tL'K!tL02HO2S3L!tL1M!tL';O2S3N!tL-;!tL,<!tL,O!s/'P!tL1;!tL5Q!tL1<O2S3R!tL1S!tL'0O2S3T!tL-0!tL,!#Wo'S3U!s/'V!tL10!tL5W!tL11O2S3X!tL1YQ3:!#e'13Z!wq'!#ex+3[Q!yy,z!yy3\!sk$!#TK'vO2S3]!sT't!zn3v!s1,w!sp3^fe!uI$Cf4f0f1O2i231!y`%3S3_Q3CQ!u8$!s5$`f5g01RJS3ag01Rdg01SJ!z`'O2Q3@eS3bO1S3cQ3Ufh!t$&9!t$%!s{'d!s{$R!s{'ef:Q!s[%fQ3Ofk!s[&>!s[1g!s[$L!s['hf?!s[&iQ3Ifn!s[&C!s[1j!s[$F!s['kfD!s[&lQ3AQ1AQ34g01SkS3mO1g01TWS3nQ!s3&U7S3oQ1A!#G;$pg01UUS3qQ1A!sE$V3S3rg01VWS3s!s;'WBS3tg01WaS3uQ3ug01XAS3vg01XaS3wQ1Ag01YLS3x!s1&oS3y!tX$y!s7%ZRS3zQ1AQ13O2S3{g01[5S3|Q1AQ2KO2S3}O3S3~Q!s9%1_O2S40O3S41!s9&2^O2S42O3g01[XS43!t&%Q!sZ,vO2S44O3O4g01\?S45O7g01\_Q!u@&Q3!sI$6g01]Af0f2Q3aQ31g01^3S47O2S48Q1B!s9&Sf0f2O2Q47O3dg01_?!t4$Lf1O3O4S49i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#Jr$7!sr$!#hG$g!#WM$f0!v$%4:!uu&;!uj$Q1XQ4:!uT$O3!xa$7f0!#7d+1S4<i287__arith!t9$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&3!s7$>i2?!s7&2!s7$?!sN'@!s=&1!s7$@i2A!s7&0!s7$A!sN'B!s=%48!s7$Bi2C!s7&9!s7$C!sT-@!t0->!td-<!s+$:!s+$9i2D!t7&!sx%D!w%,2`!yX&=Q2M!y[$_^S4>!yp$M!s+$IQ2Jfrf0!#OE&i2E1z!ws$EfBQ4=f0O6!sL&qQ4=!#Ol'3;Q3=Q3?Q3BQ3EQ3GQ3HQ3JQ3KQ3MQ3NQ3PQ3QQ3SQ3TQ3VQ3WQ3YQ3ZQ3\Q3]Q3^fg!~E$_Q3`Q!#3h$j!s7$dQ3eQ!#3D$m!s7$gQ3hQ!~x%p!s7$jQ3kQ!~T-!~B$Q!~J&Q3pQ!~6&Q3r!{j,tQ!}z$Q3vQ!}p$Q!}k$Q!|w,[O2S4?O3Q!|r6pO2S4@O3O4Q45O7Q46Q!ws&!yA%!yX%6!{J64;!t$$!{5'p!{5,Q4!x3%!wz%9!x?-;!xQ-=!s8-!xo%?!s8-!y5%A!s8-B!s+$!yYT!s+$!yN2!v/$AQ2XO3Q!yI&X!yI,t!yI$fsO5!yC&@Q4A!yC-sQ4AQ2Vfr!yBhi!yB3l!yB3o!yB3r!yB~YO2S4B!yB24B!y7[Y!y7+2Y!y7~!y7s!u|$CQ2Z!y7,Z!y7,v!y7%t!y7+>Q4C!y7-uQ4C!yX&!y7fk!y73n!y73q!y73t!y7w4@!y+3?!y+Z!#||$!y+%[!y+~!y+r!#6&$DQ2\!y+,\!y+,x!y+%u!y++<Q4D!y+-wQ4D!yM&!y+fm!y+3p!y+3s!y+3v!y+x4!y+32!y+[v!y+,^!y+~!y+svO2S4EQ2_!y+,_!y+,z!y+%v!y++:Q4E!y+-yQ4E!yM&g01`<S4Fg01`]S4Gg01afS4H!sm$g01bmS4If{g01d2S4J!w6$3!t8$`!s/&!#Nm'!s5&ofy!#Pi$4K!s9,x!s9&L!s9,w!s9&M!s9,v!s9&N!s9,u!s9&OQ34!y-$!#kx0g01dOS4P!s0$eWS4Qg01f[S4RO4S4SO3S4Tg01g`Q47g01hig01i[S4UQ1LO1Q!s-&O4S4VQ33Q!uv$jdg01kmS4Wg01m4S4XQ!#w|9!s%UVO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qQ1LQ1_O3S4rQ4WQ!uO%!sB%sO1S4tQ2j!#v#&!tZ$uO1S4vO3S4wO2S4x!vB+n=S4yQ4qQ2^Q2V!vf$!$A&41!$A3,!$A<-R!#v|'4z!$@y-!s=,{O1S4|O4S4}!tA%Q!t<&[!t<$!u-%!u%$~O1S50O4S51!sP1Y!sP-!sK$2O1S53O4S54!sP01p!sP,!sK%5O1S56O4S57!sP1v!sP-!sK$8O1S59O4S5:!sP1L!sP-!sK$;O1S5<O4S5=Q34Q4GO1O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DQ3a!{n$LO!$A]'1oFS5EQ4S!z{+2S5FQ5FO3eQ!}n&!sD$VO4eQ4F!tc$TQ4xQ5C!#31&`!s+$6Q1f!#3V&_O2S5GQ2kO2S5H!s?&!~8+4vO2S5If0!#aw'E!#9Deo!#9D2r!#9D2u!#9D2x!#9D1p-0!v>$!#9J3g020K!s>$oQ1Af2O2f!s:$iS5J!#3M$4S5K!#9m&g021GS5L!#9r8!#:1D!#W;%!$Kb%2S5M!#LX&cO2S5NO3g021kS5O!#Ly3!|D$4u!{]$5PO2S5Q!#:i'g022RS5RQ3u!tr$34!tX7g023XS5S!sB7f4O6S5T!u:G!u&+!x[%UO3Q5OQ41!tZ&O7O8!#<I@i2F4__x!y6%Fi2G4__p!#WN$G!wn,!yp$f!$G6%5V!#<j%5PO2O2Q26f3!sH&2!tV$!#Wz%1Q2KO2!zd&W!zC%!#am'7!s+$!#]^$Gf0Q5H!#ax,!#X/%ffO!u$%!#=g~!#=gS!}1%LO2S5Xg024<Q2`O1S5YO6!}T,!~J&qO2S5Z!uy$!s<-tO2S5[Q2j!v]$!sW&[!vY&gQ5Z!t,$O2O2!~z1x!~z1}Q5Bg024]S5\!sK&!#W@%Q4{f8!#44&oQ2W!$5o$g025hQ1vg026ES5]!#:w$5^O2O2S5_!tA$8Q2aQ3nQ1@O1S5`Q5`!#o+&?Q5!u^$ag026eS5bQ2Jf{!$1#%5EQ4If|Q!#?RIz!#>^$5c!s9&!#?['!#?Q'!#?G'4N!#?&8Q4PO3Q4QQ4RO4S5d!w3&e!#D@$1Q2VO4g027fQ5`f0O2S5fO!$J?%g028HS5gf0O1Q5EQ5dQ4|O2O3O2i2H2bs!{e$H!wE3}!wE051Q5AQ!w@+AQ2VfyQ4Kf6!w?+fyQ!vt/!vl/5aQ!v_2e!#LO$!u/%Q!t{,Q!tv050!tv%!tp851!tp14Q5@!tp,CQ2VfxQ4Lf4!tp,x!tpQY!tpF3!tp?4!tp17Q5?!tp,DQ2VfwQ4M!#et$!#EG&!tpO1p!tpF6!tp?7!tp1:Q5>!tp,EQ2VfvQ4Nf0!tp,v!tpQv!tpF9!tp?:!tp1!#@$'!#>f0!tX:|Q1Kf1!tO=4M!tG/!#>t%!uv'!#yW$uQ4Of:!uv,u!uv,5XQ!#5^$!u~FL!u~F<!u~?=O4eg029E!v$%O2O6!s$1g029fS5h!sY+!#Cs%VQ5DO3O4S5ieQ5ig02:n!s?$!t'${Q5d!$9j$4G!v|$!s/%!#DY&!#E4'!#Eg'!#FB+!#Fu'x!t9,!#De'!s$1S5jf0O4Q!tl%{!ud$jO4S5keQ5kg02<=S5l!v3$=Q1Cf}Q2pO2S5mQ1KQ2!$5C1!sF%zO2S5nQ1QO3S5o!sD3nO2S5p!wF$L!#FD$q!sI3xO2S5r!$@d$5sQ2@O2S5tO2S5uO2fsQ5lQ5oQ5ufu!s1$qQ5tfv!s1$sQ2@ftQ1HO4!s$%!t%,!u$%!#8n$}!#8nJ{!#8n%v!s9&!#8wA!#8nEwQ4q!$g5$!ti-n!ti&5wQ4t!sD4p!sD-!#I'&!sI2r!sI1!$j$'5x!sQ&2@!#=_$O2S5yeQ5yeg02<XQ5wf}Q33g02=aS5z!#:3$>AS5{O2S5|g02?JS5}!ur${Q1VQ4qO!z-$5|Q!s=,NQ4t!s=6G!#S$+!sB4SQ5xO4Q34Q5|!vQ,S5~O3S60eQ60Q5l!uX$!#~-$`O2S61Q1iQ2`!$&V$6!$[L+3[Q1i!#C>,!sE$3O2S6!xo%!sl'1of|!x@%65O2S66Q1iQ65!s9&7O2S68!sW05vO2S69Q1iQ5!#V]%6:O2S6;!sM1cO2S6<!sM$c!sM&=O2S6>!sM04KO2S6?Q1iQ4K!sM&@O2S6A!sM1LO2S6B!sM$!$&F%6CO2S6D!{q%6EO2S6FO2S6GO2S6HO2S6IO2Q5lQ61Q62!#Mter!#Mt2u!#Mt2x!#Mt2{!#Mt8!#`==!#MI8g02?jS6J!#Me[!s+%!#M7,!s%E!#Vp-\!#VS6!s$1S6KO2Q3}O3Q5Q!#LY$3{!#ax&!#Mb93O6S6LO7Q!#NP%!uAB!u5%!xx$M!#Ma0!#M_A!#MI$S6N!#ML&e!#T>&gQ6K!#Ly$5PO2S6Of0O2f!$-K+5W!#M05GS6Pf0Q1s!#L|'p+01IO!#|m$!#M#~!#M#R!{[~!{[P!{^[Q!{Y:6LQ!{sX{g02@NS6Qg02A5S6R!yn-VO2S6SQ10Q1lO1O3S6T!yu&S6UQ5TO7O7S6V!zjI41Q6QQ!sh+!z_Ii2I4__p!#B1$I!vU,1ef1!zr$if0Q1nO2f!#:T$6WQ1iQ5W!$<},!zd/!s+$If0Q1rQ1fQ6O!$>Z,S6X!z{2!#T|~!#T|WO4Q5lQ64Q6IQ5lQ3[Q63!#7l~!#7l~!#7l$!zrX6MQ6Q!#6I+S6YQ6LO7S6Z!zHI!#6%$!sf+!zHI!#5~,iQ1Lf0O2S6[f!yO$\!#5q$f1!z27f0Q1|!#?\'p+01G!#5m~!#5m~!#5m~!#5m~!#5mU!#>\${Q5NO3S6]!#4i/S6^!#5S'_!z1+6U!y_J!#4y;Q1gf0Q1cO!$~|$S6`!#5+&aQ1if1!#5'C{Q1x!z$2!#4r~!#4r^8Q6H!s/$6Q67g02AXS6bf|O1g02BkS6cf|O1!sR&;Q6G!s/$9Q6:Q6bf{O1Q6cf{!sH+>Q6F!s/$<Q6=Q6bfz!sH%z!sH+AQ6E!s/$?Q6@Q6bfy!sH%y!sH+DQ2@!s/$BQ6CQ6bfx!sH%x!sH$!#P:+!#P@,!$~k'2D>S6dQ4If~!#PBG65!#P8&!#PA@!#P8D6eQ4pO2S6fO2Q1iQ6f!y<$O!%%0/Q6dQ6eQ4sO2S6g!sO&g!sO>~O2S6h!sO&h!%%#%!sO65!z\$i!sO&i!sO>5O2S6j!sO&j!sO>8O2S6k!sO&k!sO>;O2S6l!sO&l!sO'!#Qx+!#Q~%6meQ6meg02ECQ6eQ33Q5zg02FMS6nQ1AO2S6oQ5}Q!s4$Q4pQ1n!#Q?$!s=0s!s=9~Q2<!s=552!s=95!s=98!s=9;!s=&4Q6oO1S6p!xv1S6qO2S6reQ6rQ1HQ2@eQ2@eg02FlQ4Ip+01@!#WgJ}!#PN%s!z^I!zUDQ6!zR$teQ6tQ5lg02H6S6uQ2J!te&!tm$A!tmK~!tm&!t['!tvB!|DFwQ5}g02I?S6xQ31Q4wQ37O4S6yO4S6zQ1eQ!t}-!sU$Q!sP&r!sP&{O4S6|!sP?wQ4!sP$}O4S6~!#TD$70!#T0$!#WV%kO2S71Q1fQ5I!u[%7!#TFft!#<z2w!#<z2z!#<z2}!#CXk!#BdP!#<W&!$BD%jO2S73O3S74!#<\&75!#C$O!#Bl&!#xQ$!sw%6O2S77!#BzF!#Qi~!#QiYS78!y%~!y%Q!y+]_!#WxI!#BW'!#~[%!#QG$6SQ1<O3S79!y++:!#BMX6a!#X7$f!$,H$!}'&;!#B5OIO4S7!$<k~!$<kW!#?{%!{b&Q5EQ6!#gO$S7=!{n&>!#Zd%gQ7=!uu,O2S7?eg02JFS7@!s\$wO2eQ31p-0g02KLS7A!#5'%6yO3g02KiS7B!#5L,g02LnS7C!sL-S7DO4Q!sv%7DO2n010!s#$20101eQ6zeQ5lQ6|Q70!#rj/!u;'f0!t|%5G!wk&E!#r@+lQ61Q7E!{~~!{~NQ6NQ!#^=6K!#ON~!#ON~!#ON?!#3O~!#3OFV!#3ON41Q40O3S7FQ5OQ!#3D'!#3AYW!|K&5W!$/J$2<!#\SB!#\B1K!#NN~!#NN\!#{M%!#3D5qO2S7G!$1W%!#3A&G!ut,O2e!~A&4r!#39'Q!#34+{O3Q!#3//Q!#3&+{O3S7H!#3&+H!#3&5|!#3&$~Q!#NZ$1eQ71Q7!#J0&fQ2j!$8Y$7IQ!$iD%2MKS7J!t@+2l!#}J$47O3S7KO!#B<~!#B<~!#B<'!#X59Y!s@<^Q6LO7!#mh,!sO:75Q7:!#^LT6[!s+$`f1!#Ng&77Q7;!#^H:{!#BL~!#BLfQ5lQ7IQ7K!#9R~!#9RM!y93!$DI%!$W3H73Q5OQ5U!$VuAQ7If!$nn$!wO~!wOSg02NK!}~,kQ2VQ!#G0~!#G0~!#G0\74Q44O3S7L!#:_f!#Fz%Q76!$\C$!#:_>Q!#F`~!#F`Xg02O[g02PFS7MQ2NQ2O!$6R$!#:9$!%Gj&vO2S7Ng02P`S7O!#YE%7MQ5]Q1fg02QE!sb+!sZ'!$8+%!%nF&Q2VQ1v!s<'!sv$PO<!~p~!~p~!~p1!$%#+!u_%5OQ44!~}DN!~}~!~}ZO4Q1=!#>D&kg02QgS7QQ1<f0O2S7R!#aO$7RQ1gQ2kQ5^O2S7SO2O2fvf1g02RQ!sd+Q!s_%1O2S7TO2S7U!sb$TQ7SO2S7V!#:v%!s<'!sx%1v!#b@%7Wg02S8Q7UQ7V!sL4Af0i2J1x!}B$JQ1vO1S7XO2S7YO2g02SaS7ZQ7UO1Q7O!wb$AQ1i!s^$!sY'i!s=&7ZQ1if1f0O2O1i2K1y!sH$K!sN&7TQ7T!zr&7TO2Q7SQ7Yg02T?!s~'!s%/g!t20!s19g!sS&!s{$g02Te!s7%g02UHQ1g!t[&4O2i2L1m!s]$Li2M1n!s1$MQ2kQ2k!tb&2kO2Q5^Q7Xg02Ul!}N&!s%%5]!}T$!tT86n!sg&5]f0O!%2;&J!}Z&7PO<OBO<O6f0O4Q7W!}\fw!}\3z!}\3}!}\2!#cU$2!$m\3!#8p5!$Zp+!#{Zn74Q5OQ5M!~%'!sS@5MQ6QQ7L!$Y,'!#DJB!$+qA!tIT6]!tI+!#:hGF!y@'!$3l%f0!#Ww%[!$3_$if1Q1gQ7[!}L+!sQ%f1f!s2$if2Q5VO!$Z27f0!~]&JO2!#Es'fH!#Ep~!#EpXi2N3Hx!#7/$NO2i2O2H!#3]$O!{x%O8!#tH&7?!s+$!#M'%Q!#L~,1KQ7>O1g02VQQ1XQ4v!$Z7$1!#M:%!#O9%!#Nq/4wO4!#OA4}!#OA=}O3S7\!#OA+\!#OA5~e!#vS'g02W1!sp/33Q5z!ss%O2S7]Q6yQ33Q7]Q6{!s/'}Q34Q7]!#lW&S7^O4S7_eQ7_g02X;p,2fxQ2Jg02YHQ6pQ34Q5zQ5{Q5{O2O1!t3${Q4UQ2WO1!sD${O1!$Ly$1AQ2W!#m_+Q34g02ZLO1O5S7`Q4`Q33Q31Q47!~=$1O1O3S7a!sa$?!sn$g02[RS7b!t-'!t>%!sC&Q7bQ50!s953!s956!s959!s95<!u7%!s9&!#ob0S7cQ5~Q6qQ7^p+01BQ!#p~B!#H@%<O2S7d!s<&!#q2A!#q%6S7eQ4P!#q&$Q2eQ2f!#5|%gg02\XQ4|!wI'X!#Bk$!s4&!s=&g02]bQ4qQ4UQ1_O1O2!sU-Q!sU,XQ2R!s40S!s40T!s40U!s4+50!s/'3!s/'x!sO,4[!s]/4\!s40]!s40^!s40_!s40`!s40a!tK,6!s/'9!s/'<!sO-e!s]0f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40oO!|&-!s$aS7f!$Ok$^kS7gg02`2Q!$wu$!$wD%!$O&%4Q7g!|`%hQ2NQ5;!t_%!#}=2!$HCI!s%~!s%O;!$Ib@!s$wS7iO1S7j!$$]7!s=8~!vt&7i!sf%k!$$j7!s=85!s=98!s=9;!s=82O!s=9!#Nk%!sB8P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=84Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=%!$1/2!s$c!t6$xQ4w!s/'r!s8-4Q6x!#6:$l!sR'!#B$$6xO2S7m!tm$x!s]&4wO!#6m$!%f=$7l!sU&!s%&{Q1AO2S7nQ6nO2S7oQ5{O2S7pQ5}Q!s4$!s/$nQ6nQ5}!sV%!%,/$O4!$i`%!$4F%!sYEv!sY+9!sYKp!sY+6!sYJ2Y!sY+3!sYK[!sY+0!sYK^!sY'4|!v~&p!#<'19S7qQ5jQ3a!$9C$a9S7rQ3n!$jZ$2S7s!t%$!s9+Q!sU$O4S7tO2Q1BQ7sg02bCQ2JQ!#Ef$47Q7aQ7cg02cEQ2e!#Cy$g02dRQ1AQ7eO2Q7^O5Q!$kg&8Q7tO3dQ4!$|$$=Q1KQ2eO1O2f4f3f2f1f0OL!%mQ-g02e2S7u!$6|%C!$6|I!#C{%<O2S7!#Ds&!#E,A!$7#D7wg02f8Q7qO1S7xf0!$hv$30!#L`%!&&D$2g=g02hFQ5~g02iOO2Q7xO2O2Q37O3S7y!$iO%39Q1Cp+01E!&%&0P1rpB112P!ut%jSS7z!#Km%BQ7wQ7qO4!%p_0!v7%!#Fh$B!%pe2!$j[$!u1$kX!u1&{!&Qc$2l[S7|Q7w!s_$g02mc!sG&}!%q6'!#R7$i2Q1RpB012Q!%v61!w`+D!w`NB!w`&~!w`'!wiA!w`E80Q!wV0!w'5F!%qv3P!u5$!vy'CQ80!vy:D!vy&C!vy980Q!vo%Q7|Q80!sP%!v`4!v[%!%uk<!xw$!t7&D!%uq7!s@&!%utJ!tV$O!%uw4!wF$O!%uz4p+0!#Q-%!s>,{!s>&@O!%v$5~O!%v$7p+01G!%v'O!y_2F!y_ND!y_%8!s<1C!s<&2!yl'!y~8!ylF3!ylCH!ylBEQ83!yl:F!x[&E!yl:3!yl/3!sP%!yl4!vW0G!vWNE!vA&4!s<&!v`+!vS9!vJF5Q7xf1!vJ51Cf3!#^n$!vP$I!vPBFQ85!vP:G!vP&F!vP11!vP'5!vP/5!sP%!vP2!}6AI!t/&H!}6<H!}6QG!}6:F!}6:E!}6:D!}66p!~>+!}98K!}9P!yZ+I!yZN!$;$%86!s<0F!s<&7!yg'!yy8!$NKD7xf3!yd86!yd-L!ydBI!uM&J!uMNH!u7&8!t}'!uV'!uI9!|%F9!{7:J!z-&I!z-14!{7'9!{7/9!sP%!{73!v>57!v>-M!v>BJ!v>&K!v>N!$OY%8:!u{'!vGA!v>F;!v>:K!v>&J!v>15!v>';!v>/;!sP%!v>0!~MAM!t,&L!~M<L!~MQK!~M:J!~M:I!~M:H!~M:G!~M=Of1O2S8<!~PL!yK29!yK$!sf2!yB1M!yB&N!yBN!%'i%8=!s<0!%+N%8>!s<0J!s<&?!yS'!yw/!y\F@!y\:N!xU&M!xU18!y\'@!y\/@!sP%!y\1!u|/N!u|&O!u|NM!uP&!sT'!v,+!ux+!uk0!ubFB!ub:O!ub&N!ub19!ub'B!ub/B!sP%!ub-!|>AQ!t'&P!|><P!|>QO!|>:N!|>:M!|>:L!|>:K!|>=S!#;eP!xl'P!xl&Q!xlNO!xl&C!s<0N!s<&D!xg'!y38!#;mE!xv8R!wq&Q!wq1<!%=}'!sK%!u;MP!t}&E!tk'!uD'!u79!{%FF!zI/F!t{%!zI0!uJ3S!uJ&R!sH$S8G!uM+=Q1KQ4{O1S8H!zH&R!zH2S8I!$'a'!t$%!sf3!v5+S!v5NQ!v5&J!ur'!v>A!v5FK!%RE$!v5%!{+$RQ7h!v5>T!v5&S!xY1>Q!v&+S!v&2!{[%ef0O1Q8Ig02ngS8LQ16!s8$16f1O1!|\'6f2O1f1!#Ls$BQ1AQ7Qf3f2O2!s/%!|T$S8M!sz%!sI,!%6:$!s/$0O2!sc&6f3O1!sA$!tR&S8NQ8M!sB&4O1!t$$!sB&g02oE!#[X%3f0n20!#}b&12!s-%0i2R2b!}^%Ri2S2b!%^R$S!s+$MS8OQ!uM48N!~K$!&=\$S!s+$MS8Pf0Q1<Q1DQ1<Q4{!&^^$8QQ8H!$1{%4{O!&y>&7QQ1<Q8Q!uU$!s1$HO2O3dO4i2T1HpB212TS8R!#<J&!sz,Q1I!s2%O2dO3Q8!t3$SQ4>Q1=Q8HQ1=!xL5V!xL&U!{[&T!xO+@f0!xN&U!xN'S8!sM%O3i2U1b!u}$Uf1Q8Q!%tP$!t'3U!t'&T!yQ1?Q8Q!t%&T!yQ2g02oi!#8q=W!sx&V!#8q;V!#8qPU!#8q9T!#8q9S!#8q9R!#8q9Q!#8q<Y!#8qJf@Q5l!#3\&!wg-Q2hQ!wX+!tJ,1Cf@Q!&hi'!s>3pO2Q2q!s>5sO2!uq9!sE%v!sE+S!sE7x!sE+R!sE7z!sE+Q!sE7}!sE+P!vM41CfB!#K7,X!vSCQ8OQ!|~1!#|A+1!%EC0!s%$!%tv98!&l$%8WQ1KQ8VO1S8X!}c&8V!}c3W!}c,X!}c&!}^'Y!}^08!':Y'<!sm$!}^$XO3S8Zg030CS8[Q1=Q8WQ!}c7Xf0!{k&!{c/B!#70+W!#703012UQ8RQ8SQ!t%&Q!t%8YQ8W!t1$!~f&\!t,+C!~f+X!~f,]!t/2YQ8Z!#3o&X!t/8Z!u2%Y!u21D!~i,Y!u28f3Q8W!#3d,!tg/Q8QQ!tX+f0i2V4Hms!&Db$V!wF%Q8Hf0O6!s3'X!s3,g030_S8^!zD+1JQ30eS8_O2S8`!#=H/V!#=HMT!#=H%a!s<0S!s<&b!s<0R!s<&!%#+&!#=}/!#=bCg031=S8dQ7fQ8!%_c$1Q1Uf<Q8_O1!#of&UO2O6!zB&8`!~q%!ul+AQ1W!ul%eO2S8f!ul0W!ulNU!u@&g!u7'!uu'!uh+!u[0!#EMD!uM&e!uM'KQ5GO1S8hf=Q8e!uU+8h!uU/fQ8h!uU/B!&vT-!'AL&v!'AG$8i!uo%jO2S8k!uo0X!uoNV!uo&l!uT'!uxA!uoLj!uo,8lO1S8mf>Q8j!uo,mO2S8n!ur,kQ8m!ur/C!ur&2u!ur,2u!ur&o!ur%pO2S8q!ur0Y!urNW!ur&r!uW'!u{A!urLp!ur&8mf?Q8pO1Q!u_/q!u_2DQ1T!uE%sO2S8t!uE0Z!uENX!uE&u!u&'!uNA!uELs!uE,@Q8s!uE2t!uE2EQ1O!uE%vO2S8w!uE0[!uENY!uE&x!u&'!uNA!uELv!uE,AQ8v!uE2w!uE2F!zE'|!zE-|!zE&y!u_%zO2S8{!u_0\!u_NZ!u_&|!uD'!uhA!u_Lz!u_,BQ8z!u_2{!u_%!%ke-G!#BT9G!%k}$8}Q2qO3S8~!sD3sO2S90!#A9%[O1O3S91!sK3vO2S9!#A^&Z!sK%!t64xO2S94!sK&Y!sK%5!sK3zO2S96!sK&X!sK%7!sK3}O2S98!sK&W!sK%9!#Bx2I!#Bx,_!#Bx4S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2f6Q5lQ8~Q9?!#>y&h!s~$BQ1=f0!vK$!#>C$g032!&A9$=Q1K!#8[$Q2L!$bh&=!#P'&KO2Q3:!y&,!$w_$!vN%2Q3R!$wo&!yM$\!sI$O!&fv/!sd&\!sd2\!sd5^!sd8!$YZ@:!s_,!t&,^!t&5`!t&8!$Z@@!t&$e!t&2e!t&5g!ul=g!sd2g!sd5i!sd8]Q3^p!#;R$@Q3Cf6!&h<-Q3`f7Q3bO1Q3Up!#4F$!sL$;!sL1ef<!sL&O!wI&!sL$A!sL1hfB!sL&Ip+01_!sL&F!sL1kfG!sL&!$\Z7!&K;J7FQ43Q3~!$g/A!tD$!&J}4_O2Q4:!{w$!&Ju-i2W!&bA$6!$WZ$Wi2X!&bR%!t&%X!s+$!$Xh$D!s+$9!s8-!$YXF!$YF_!s+$!tR%Wi2Y!tz&!#G{$Yi2Z!s7&!&f/$Zi2[!s7&!$[_$[O8Q8}f5O!~:$91Q9>!~:&1K!yZ&[!yZ%1!~I/!#3l$\O1!~P/_S9@!sW$O1Q90f4!sz&3Q9=!sz,8|!sp7[!sp,Q!sk%ZO1Q92f3!sk&5Q9<!sk-x!sk7Z!sk4YO1Q94f2!sk&7Q9;!sk-u!sk7Y!sk4XO1Q96f1!sk&9Q9:!sk-r!sk7X!sk4WO1Q98f0O6!#79$fAf1g033hf1Q36Q36Q48f0O5O2i2\2Hr!sc$\!s+$P!%Sy0i2]3E2!zJ%]i2^3E1!xx%^i2_3E1!$`y$_i2`2E!s?%`i2a2E!s>%ai2b2E!x{%bi2c3E1!sq%cO4!#Rb%!#NH%i2d4__rc!s4$d!tX$Vi2e4Hinv!s4$e!$jU$n211100001012!#_w%!sF$Ti2f4Hfr!#_j$f!sTEg3H!'</%g!sSC!s+$1!sL'0!sL-12J000i2h1e!u0$hi2i4Hsok!s4$ii2j3Hfb!s3$ji2k3Hv!s3%ki2l5Hpins!s5$li2m4Hsc!v;%mi2n3Hs!v&%ni2o2Q!#3R$o!vJ'p2Q!v\%p!s8'q2Q!|q%q!s8'r2Q!w?%r!s8's2Q!}_%s!s8't2Q!#4N$t!s+$o!uY+0!v#>p!v#7!sL4q!sLHr!sLHs!sL=!'0u=^Q2ff]!#a@7f]!#a=5!#@E'0Q1J!#C/60Q!'m]%Q1!'FR68i!sC$!'GC78o!sB%!'G27!'oK$!'Fy8!'pa$!'F`&!sz1y!sB%!~]$!$CL0Q!'Fe%d!s/'W!s/&8i!s/'o!sA'J!s/'T!s/'O!sJ'yQ!'FH4!$D6%!tW&!'2{$`!#t|Lei2u3CS!{l%ui2v5Csp4!&y=$vi2w3CPW!s3$wi2x3CI!s3%xi2y3CIP!s3$yi2z3CS!s@%zi2{3CS!s@%{i2|3CSI!s3$|i2}3CZ!sM%}i2~3CZO!s3$~i303CZ!sM$30i313CZS!s3$1i323Cf!sZ$32i333Cf!t%$33i343Cf!sZ%4i353Cf!sZ%5i363CfZ!s3$6i373Co!sg%7i383Co!sg%8i393Co!sg%9i3:3Co!sg%:i3;3Co!sg%;i3<7Cnofast!s7$<i3=6Chook!}l$3=i3>5CTOT0!s5$>i3?6Cflush!s6$?i3@3CWB!s3$@i3A3CP!sP%Ai3B3CI!s3%Bi3C2C!tN%Ci3D3CZ!tu%Di3E3Csp!s3$Ei3F4Cre!tX%Fi3G2MSpB013Gi3H2HU!s2$Hi3I2G!xP$3Ii3J3G18!s3$Ji3K3G19!s3$Ki3L3G1!~5$3Li3M3f2!s3%Mi3N3f!sM&Ni3O3f!sg&Oi3P2f!s?%Pi3Q2f!s>%Qi3R1M!s1$!$IL%o").
Qed.

  (** inflate + 0x1c8c (updatewindow's return) with a0 = 1: `mv ra, s2`, the flush reload, `beqz a0` falls through,
      mode = 16209 + 1 = MEM into state->mode (s9 = the state), s4 = Z_MEM_ERROR, `j` to the epilogue (pc6p_ret). *)
  Lemma lv_R1p : forall (R : bvmap 5 word) (M : word -> option byte),
    iframe6p v M -> getr R 2 = zw (cv_sp v - 224) -> getr R 10 = zw 1 -> getr R 8 = zw (cv_S v) ->
    mapped M (cv_S v) 7176 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 pc6p_ret) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16210)) s6p_rom)
      /\ getr R1 21 = zw (-4) /\ getr R1 2 = zw (cv_sp v - 224)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 21]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M HF G2 G10 G25 MS.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr. unfold mapped in MS.
    symex DPImg.psegs (CFG [] [] [] [pc6p_ret] []) 10%nat [false] [RVal (EVar 34%nat); RVal (ELit 16209)]
      [(2, EVar 32%nat); (10, ELit 1); (8, EVar 33%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 7)] NoRegions
      [cv_sp v - 224; cv_S v; cv_flush v] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN2" G end.
    exists R1. split; [by_run Hms1|].
    symex_reg HR1 (21%bv : reg) as Q20. symex_reg HR1 (2%bv : reg) as Q2.
    split; [exact Q20|]. split; [exact Q2|].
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
      /\ cell DPImg.psegs mem' (strm + 88) 4 (zs_data_type (zr_strm r)).   (*        (data_type, 10-30) *)
  Proof.
    pose proof ICall6p.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct HT as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.   (*        PAD_OBLIV: TWF's pad pd *)
    destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp.
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp SP0 SP47; lia). exact E. }
    subst sp0. fold cvD in C, HX, WR, HMC.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q20 & Q24 & Q25).
    cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q20, Q24, Q25.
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
    rewrite (iset_head_id0 sf) in HMC by (unfold sf; rewrite sL_head; exact (sr_head6p sx SR)).
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc).
    unfold INF_FRAME, INF_SCRATCH in Mf.
    pose proof (ic_d_fS _ C) as DfS. cbn [cvD cvW cv_sp cv_S] in DfS. unfold sep, INF_FRAME, INF_SCRATCH in DfS.
    pose proof (ic_d_ZS _ C) as DZS. cbn [cvD cvW cv_ZP cv_S] in DZS. unfold sep in DZS.
    pose proof (ic_d_SP _ C) as DSP. cbn [cvD cvW cv_S cv_P0 cv_NO] in DSP. unfold sep in DSP.
    (* 1. updatewindow's NULL path *)
    (* zlib 1.4 (                 ): the saved s0..s4 are S, ret, have, left, out - left; updatewindow's epilogue gives
       S back in x8, which is what the MEM branch needs *)
    assert (HU : UWF cvD mem (cv_S cvD) (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx)).
    { unfold UWF. cbn [cvD cvW cv_sp]. unfold UWC in HUW. exact HUW. }
    destruct (uw_null6p cvD C regs mem _ _ _ _ _ P10
                ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(rewrite (EQW 18%bv ltac:(inl)); exact Q18)
                ltac:(rewrite P2, KZWD; cbn [cvD cvW cv_sp]; unfold INF_FRAME; f_equal; clear; lia) HU Ms)
      as (R1 & Hms1 & A10 & A2 & A8 & _ & _ & _ & _ & Afr).
    cbn [cvD cvW cv_sp cv_S] in Hms1, A2. unfold INF_FRAME in A2.
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 0)) in *.
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 2. inflate's MEM branch *)
    assert (HF1 : iframe6p cvD M1).
    { apply (iframe6p_local _ mem M1); cbn [cvD cvW cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    assert (MS1 : mapped M1 p 7176) by (intros x Hx; subst M1; apply wbytes_grows; exact (Ms x Hx)).
    destruct (lv_R1p cvD C R1 M1 HF1 ltac:(cbn [cvD cvW cv_sp]; exact A2) A10
                A8 MS1)
      as (R2 & Hms2 & B20 & B2 & Bfr).
    cbn [cvD cvW cv_S] in Hms2.
    set (M2 := wbytes M1 (zw (p + 8)) (Z_to_le_bytes 4 16210)) in *.
    assert (EQ2 : forall x : word, ~ (p + 8 <= bv_unsigned x < p + 12) -> M2 x = M1 x).
    { intros x Hx. subst M2. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 3. the epilogue *)
    assert (HF2 : iframe6p cvD M2).
    { apply (iframe6p_local _ M1 M2); cbn [cvD cvW cv_sp cv_R0]; [exact HF1 | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ2. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    destruct (epi_run cvD C R2 M2 (-4) HF2 ltac:(rewrite B2; cbn [cvD cvW cv_sp]; reflexivity) B20)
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
      unfold FL_IREP, ISREP6p, IRANGES. rewrite HW0. unfold FL_ISTATE_N, FL_WIN_N.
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
      unfold izs6p in Lzs. cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs.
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
    split; [| unfold izs6p in Lzs; cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs;
              destruct Lzs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); subst M2 M1;
              apply cell_write_other; [apply cell_write_other; [exact Zdt | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]].   (*        (data_type, 10-30) *)
    (* the output written so far *)
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl. rewrite Hno in Hl |- *.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    assert (Lout2 : cells DPImg.psegs M2 outp 1 1 (ir_put rx) (arr_get (ic_outbuf cf))).
    { subst M2 M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
      apply cells_write_other; [apply cells_write_other; [exact Lout | ..] | ..].
      all: cbn; clear - CS CP0 DSP E0 Hput; lia. }
    eapply cells_extf; [exact Lout2|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.
End DEN.
End FXG.

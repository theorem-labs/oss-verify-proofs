(*         P2-E13: J6U/InflHdName3.v ported to the plain image by renames (                  ), then P's NAME arm
   (                      + 0x1184 / + 0x1208 / + 0x1250 / COMMENT at + 0x126c, the skip's head store). *)
(* E13 remainder (          ): the NAME arm with a gz_header (cv_hd v = H <> 0), + 0x17a4. FNAME clear: head->name :=
   Z_NULL (+ 0x17c4), state->length := 0, mode := COMMENT, COMMENT's code (nm_skip_h, then InflHdCom3.com_core_h);
   FNAME set and no input: E12's nm_dry; else E12's entry, the loop with the buffer stores (InflHdName2.nmh_loop),
   E12's exit (crc, leave or length := 0 / COMMENT) on the state with state->length := the scan's length.
   name_core_h is the NAMEh of                             (+ amend-1541),          's EXTRA hypothesis.
   F3 (          , 10-31): the chain points carry harm_post's CLRS; the FNAME-clear one by InflHd3.chp_clear, the
   scan's by InflHdOrd (COMMENT keeps the name; the scan keeps a present buffer present). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzChkp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzNameMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzName3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdNameMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdName1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdName2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflHdOrd.   (* F3 *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdName3p () := KReplay.lz_vm "#%O>I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vuY4D17b3J6P8InflHdSp5hbufs!wki8GzHeader9gz_h!s0$!u?45Logic2eq!s@/!wY4Z00C56Stdlib6ZArith6BinInt1Z4landC!yjs8is_flags!y?>Z!xM?1Z01C!ub73notC!wr_9InflCtx6p5cv_hdC!xgjctx6!srkrep6I!u[i4LMEM00K!xPs2iw01!wOj4LFIX!xCkLVARS!{7g:!ue&Inv4RINV!z4nNI!ssoO!ssj6ic_retC8!stU5Hoare6ret_ok!sgW8PropExec4getr!v<nR0K!#8mC!#:&,!#3p,4True01C!se@4BvWf!t}kic_sp!#8073and!#7k=2le!sB<3add!toj9IMG6P_TOP!swlNF_FRAME!swj;INF_SCRATCH!y[nsp!wA>t!wA=pow!sC<6modulo!yRnZP!uin!ssl4ic_S!srkcv!srl5ic_I0!vPn!ssmic_P!thoP!thoWB!thn!ssqN!#GD8or0!uwk8ic_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!sso!#=aj6cv_opq!stj9ic_nofastI!#@7<!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZC9!suU2E16SymAux3se!#A><3sub!t|qS!suqI!suqP!suq!xXqZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbelow!swj6lm_ro!#TUeRod6p;rod6p_clea!#Y@klm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#:,U3J6S8ISLayout7is_ptrs!#bhX!#cf?9iset_hea!#j;t3w_!#G$j7lm_lens!#=oZMemRel5cell!ta]2DP5DPImg5pse!#la-!#pz13nat!#lb-!sE7!x7h6ZIface7arr_get!x/t7is!w<%!x3mwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#6N9win!~sw_wind!#8Gk5lm_!tvv8ic_input!#4jvc!wkno!tqv6ir_!uqzr!yhvc_outbuf!yhnz!#YWkizs6p!thnf!#?wj8iframe!tkl7!zK%c!#<7`4cell!{7x!|7Z!#7l9map_f!uaa6mapped!tcrZ!svrS!svrP!svrWC4!#YF%5Lists4List2In!$3v;4prod00K!sFA!$&wj;saved_slots!#{N@;bv_unsigned!sPA7Z_to_bv!$1r?3!$4V9x00I!$#DU6CatSim6msteps00!$$0`mks!}C^D6P6Segs6p7s6p_rom!t\W7CatExec6wbyte!#IvZ:SymEx2Expr2zw!$=W:?!s<26BvBase=!x7$le_!tP%!ww76eq_ind!#ak;7add_0_!#8ceRod6p8A6P_JTAB!#7%s7ir_have!t#xleft!u$yold!t#xbits!t#xnex!v%u5ir_in!zC<=pow_lt_mono_r!#6X<list01I!#7W&9micromega:ZM!s1';!t&%!u+$!$Dd=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$8X72eq01!va=bool!#=i>!sF$1!tZA=!tZ0C!yQ<4find!v^I3!|@<>pow_pos_nonneg!sN<:pow!sJ&!|eB2K!|eM2!u5D5Psatz06!sOK!tLO1!}k@3!sD@2!}kF8!{fE!#_%<!$QD&2!skE7!tZF5!#=-_5IS6hp;is6p_head_h!#8$f!$R4'8gzh_t!#8~i!s|2ime!s|p:gzh_xflags!s~p6gzh_o!#UD`!$PE'4op!$G`a!sq,hb_x!u`p9gzh_extra!s}p=!s}+_len!t%{max!vvmn!{Vuna!{Vr<!s|'!uqqc!tsp;gzh_comment!utucomm!ut[!wtAhcrc!s|udon!$Oj=opp!x5i5obuf!$]~`;InflGzCom2p;cm!$a^$_b!#XB`!#:K$<is6p!sw&h!v+=div!#Jl<mod_pos_bound!#Bg59SatDivModCZ_mod!#AW%!s,&!#DT;:comparison!$Tw=7!sL%e!#T<75proj2!wBj1p:flagb1_bit!u]Cdiv!u]1!#@P+!#^6$7ListDef6Forall02I!$9`\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!xK;3app!t0d6NoVal!#>K`<InflArmLib6p4famA!uoeF0'K!x<j5K!#]~c4e!#Gi$!t`j1!#NuA2K!$ul?5Instr;branch_!sx$2!uZk6!sok1!u:T1!#mr`<cell_read_at!#4y78!#b7$_r!#R%H1!#7r<mul!$_I<of_na!$`-<9mod_small!#5W5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;L;3nat!#l,a3rdn!#jMeed!#T4C1!#joRbytes_le_to_Z!#TqD3!#<4B1!#;C`9scs!#;Di=!t`%_o!{i$!#^c73and01!#4bj3!u%d7pins_okI!t`j!#f0F3!xcE4!zzfvv!v<d8vb_goals!spef!spk7rg!sp$!#Dj`6region00K!smh!}:b7flat_ok!#Di<snd!t1a6sok!t0@fst!#4xJ>Riscv!sE+8store_ok!xJd>symex_!sv'!#~]2Peano2le!#M144Znat5Nat2Z6inj_le!#9xA7!#=B%!#>T<to_na!#5jd8!zm&!{_e;!v;&ound!#Iul3ilS!tid4RVal!|Xa9sym!%@d%1!~9bsentry!~9d!sm&!t\b!uN-!#Q\a3run!y[e!uK$!t_%!~j<6length!#5&aregs!~s]!wL+_reg!|Ke6reg_i!v^e7changed!soesr_pi!$TB\!so%5sr_i!#8hbinv!wnd4s_pc!sia9mem!#E__!v2+_log!%F#=N00!$9s@5bv_eq!#}{9x01".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Lemma is_head_lm : forall s x m, is_head s = 0 -> is_head (iset_mode (iset_length s x) m) = 0.
Proof. intros [] x m H; exact H. Qed.

Section NameArmH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "NMSH REG" GG end ] end
          | match goal with |- ?GG => idtac "NMSH CLOSE LEFT" GG end ].

  (** FNAME clear, a header: + 0x1184 .. head->name := NULL (+ 0x1198) .. `j + 0x125c` .. length := 0, mode := COMMENT
      .. + 0x126c (COMMENT's code, LFIX restored) *)
  Lemma nm_skip_h : forall s c r R M hb g,
    Z.land (is_flags s) 2048 = 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264)))
           (wbytes (wbytes (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0))
                   (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflHdName3p ()) [] "#5PDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&!sX$@O1S1AO1pB1!ty%8Ag009Og00:hS1Bg00;BS1Cg00;`S1Dg00<>S1Ef6O1g00=XS1F!tf4;!tf%GO1!s/%HO1O2g00>6S1IO3g00>TS1JQ1BQ!t$$>mS1Kp,1vO1Q1IO3!t%$@:p,1vf3f2!sX$AFS1Lf5Q!sO'f4f3O4g00BRp,1vg00C`S1Mf:f9f8O3f6!s\$E6S1N!sn$8!tP$FBS1Op,1vQ1Mf<f;f:O3f9!sQ$GOS1Pg00HcS1Q!t2%g00J0S1R!t@&;!sN$K=p,1vp,1C!sx$LKg00MLS1Sg00NNS1T!sb+O[S1UQ15Q1F!wr$g00P>S1Vg00PZS1W!sA-O2dO3O2!sJ$Q!t/1RJS1Xg00ReS1Yg00SAS1ZQ1Zg00S^g00ToS1[!sP$V@S1\!s0$WSS1]!tV%O2Q!se$X`S1^Q!s<'g00Y<S1_Q!x+&!y`&`!s6$1!s%1!sB&aO1S1bO1S1cO1S1dO1S1eO2S1fO2!x8+YYS1g!t4+!st$!zR$hO2S1i!xK$S1jO2S1k!tw$Z9!ub,Q1XQ1^Q1Ig00[FS1l!u7'S1m!sB'ZQ!s='Q!z63!tn$n!tz%oO1S1pO1S1qO2Q!tp,Q1g!sg1!{j$rO2S1s!tk&tO2S1u!tk$\S!tk9]_S!s=$!tk&w!tk-v!tk71!s/'!t`$x!{|%!|&'yO2S1z!tr3!sn+!vW${!tj&|O2S1}!tj$^k!tj9`8S1~!tj+20!tj-!s=&Q!{D'!v8&S21!sK$Y!u'$7O1S22!sJ-S23!sg$!s7&Q1_Q!y=&cO1S24O2S25O2S26O2O2S27!tm$aE!tm9bRS28!t%,9!tm,!s='Q!|}'!tm+:!tm'I!sB-S2;!s_$!s7&Q!tR%<!tR%=!tR$c_!tR2Y!tR%dlS2>!t2,!tO+!s:&g00f9S2?!tT0g00gF!sR$!wi$!sD'!w^%2@!s='>!s=-!t&&!ur&Q!sw/Y!sg-!vm+!|{%4O1S2AO1S2BO1S2CO2O2!va-Q!u0/!yD'!tE,hO2!tJ&!s$'g00g`!u~9i0S2D!vn,E!tf$!s7&!{#'!~]+2FO1S2GO2S2H!s|$j@!s|9kOS2I!tr,^Q!s4'!ua-;O1S2JO2S2K!tr&l^!st2!sw,mnS2L!sw0!s4&Q!sd%!sU2o;S2M!sU0M!sU5!sR%10HS2N!sR0N!sR0!tk%11V!tk,g012gS2Og013C!s=04QS2P!#3d,q!s<$5!zC/2P!~8-y!sF$6m!uo/!xQ$!}2/Q!sZ$!}p5!#=E&18;!sf5!|3-RQ2P!|i7!sf+9I!tn1!yb+!zn,g01:W!ua0;fS2Sg01<hS2TQ2T!#8?,[O2S2UQ1\O2S2VQ1ZQ1[!s4&W!v;04g01=!#3+-2SQ2VQ2W!vA04g01>T!sL/Q!sO-!v644!uN+?c!s[/R!s[,!v'5!s[,A2!t^7!v154g01BA!sR1!uR-!u84CP!sR>!u;5g01D_!sX=!u86g01En!sX>!u88G!#?N,!vv&!u/-!v|@HLp!v|3!sa/!w&?I[!tv2!s^/!tv8Jj!sX2!tg3!v0:L!#?B-!uV&!sa5!tA5!ty+MHp!yZ4!t83!sg@N!|E-Q1Y!|5-!#8D,2B!#6_$XO2S2Y!|n$Of!s^2zQ2V!s@$Q7p!#F;%_f^f]O3f[fT!ud$REf[O1g01SX!sI'`f_f^O3S2Zf\fU!sL$Tef\!w9+g01V5!y?,!#9Q+S2[g01W@g01X[S2\Q2ZO1!#HH'O2!sq$Z0!t6'af`f_O3S2]f]fV!sC$[?S2^g01\CS2_f]!#ARB4O1S2`O1S2a!#AP'2bO2S2cQ1`g01]KS2dQ2dg01]jS2e!sH%f!#D332Q!sm%gO1S2hO1S2iO1S2jO1!ue$^IS2kQ1Cg01_\Q2\Q2]!t<$2O7g01a5!uH'bfaf`O3S2lf^fWO4Q2^Q2_f!#CjC!s+$!#;q$mO1S2n!#Cr-O2S2oQ1`Q!u-811!#B[%pO1S2qO1S2rO1S2s!sc%Q!u-'bD!u-$l!u--c]!u-'cfbfaO3S2tf_fX!u-+_!u-E!w?,!t{,uQ22Q!w=$Q2fO1S2vO1S2w!sg-1!s/0!#@F$!#F^/!u/-dm!u/$t!u/-fG!u/'dfcfbO3f`fYO4Q1JQ2@O1S2y!u7&a!#@r,!#MG$!tc$e!},-!t6+gUQ2\Q1MfefdfcO3S2z!tA'!}O+i!zz%2zfafZ!vE+a!~~-!t42!#36+!t4&j=g01kWS2{Q!t-,g01ll!uI'ffefdO3S2|fbf[!t3+b!#3J,!t31g01n:S2}g01oRS2~Q2|!v_/20gQ2{!s;&!t<%22B!t<'gfffeO3S30fcf\O4g023Op,1vfcQ2{Q30O1O3g024\!sX'hfgffO3fdf]!sU$5iS31!sX$dO2g0279!sP'ifhfgO3S32fef^!sS$8HS33Q2_feQ1ZQ2UQ1FQ!|y$34O!yJ+!s%%wO1S35O1S36O1S37O1S38g029KS39Q2~Q32!uH$5g02:c!tB'jfifhO3fff_!t?$<3S3:ff!#=%$!u@$=8!sR'kfjfiO3fgf`O4Q3:f!#OK-q!sS$>H!sS'lfkfjO3fhfa!sS%h!#=E/3g02?!#6@'mflfkO3fifb!sS%i!#9b53g02@h!sY'nfmflO3fjfcO4Q2yQ3:fk!#8t53!zK%f6Q!w<&k!#Er%C!x\%B8g02BOS3;!s9%!wZ$BoS3<!s6%f1f0!v8$COO3S3=Q!wV%o!wV$T!#T10xO1S3>O2S3?f1O2S3@Q!wI$DbS3AQ1<Q1SQ!#W^+2ELS3BQ15f!#G%%S3CO5!t}%i201opB1120i211r!s1$1Q1X!tM&lQ1ZQ3?!#3j22FO1S3DO1S3E!#3f'3FQ38!#K8'O5!slA2mO1S3GO1S3HO1S3I!sj%JQ38!x\+!sj@!#4G'2S3K!uv%F!#7e4!#5$'dO1S3L!sY%S3M!#5#+S3N!t6:2sO1S3OO2S3P!te$F!sv-!t3-!s}'!sz/Q!u2;oO1S3RO2S3S!vM$T!#4:,!wb$T!s`:!vE%UO2S3V!t\$!#8Q=!s%1!wo%W!ts3!vY%X!us;hO1S3YO2S3Z!tw&!#P[/4!se%[!u^;:O1S3\O2S3]!t|62j!se%^!uc;!y/$_O2S3`!tL$o!sO8hO2S3a!sG$u!sG8rO2S3b!vMC8O1S3c!x#%d!v7'eO5!st3IO2S3f!st=1Q3cO1S3gO1S3h!so'iO5!#Tn+!s$/g02FPS3jQ1>!s%$Xg02FjS3kQ2_g02GnS3lp,2fxfoQ3B!~6$F!xS4!{S21Q!tG&!s$6S3mO2S3nfng02I0S3oO5Q!t1'0!t172!s27!u_%g!t4;O1S3pO2S3qg02J<S3rQ!s%$!tD$K?S3s!v\$!#gF&!yy%tO1S3ug02LDS3v!w$$!w3$wO3Q!sW&!w543WO1S3!~d$S3yO2S3zO1S3{Q3vQ2w!sg&|!sg6!y'$}O1S3~!sR'F!vm0!~}040O2S41O3Q3oO5O3Q1XQ!#hR%!s@$2Q!#hP+rfqfpO3f0!#ZQ$i222R1pB0122O2f0!#88$Q!#8''qQ3@Q38Q!#76+!#71$!#7+2oQ!#6Z<oQ!#62<oQ3K!t-$N!s<2P!s<$Q!s<2S!s<$T!s<2V!s<$X!s<2!~r$!~\1oQ!~I%!~31oQ!}x7oQ!}m7oQ!}b%!}2-oQ!}#%!|T=!se,p!vE>p!vE>p!vE8p!vE8p!vE8p!vE8p!vE8p!vE8p!vE8p!vE8p!vE5p!vEBQ!#3l,Q3kQ2_!~W+sQ3nfrQ!~k3qQ!}o+rQ3uQ!}A%{Q!|`%~Q!{x2!{m0vfuft!{m,!{g-!t|%r!wo>s!wo>s!wo8s!wo8s!wo8s!wo8s!wo8s!wo8s!wo8s!wo8s!wo5s!woC!sc+t!v#>t!v#8t!v#8t!v#8t!v#8t!v#8t!v#8t!v#8t!v#8t!v#5t!v#@!zn>wQ3nfv!zn?v!znSzfyfx!zn>v!wQ>w!wQ8w!wQ8w!wQ8w!wQ8w!wQ8w!wQ8w!wQ8w!wQ8w!wQ5w!wQA!sa+x!ua8x!ua8x!ua8x!ua8x!ua8x!ua8x!ua8x!ua8x!ua5x!ua>!z2>{Q3nfz!z2?z!z2S~f}f|!z2>z!w38{!w38{!w38{!w38{!w38{!w38{!w38{!w38{!w35{!w3?!s_+|!uI8|!uI8|!uI8|!uI8|!uI8|!uI8|!uI8|!uI5|!uI<!yT=p+01@Q3nf~!yW?~!yWRp+01Cp+01Bp+01A!y`>~!w#7!tc&!w&5!s?&!w,5!s?&!w05!s?&!w35!s?&!w65!s?&!w95!s?&!w<2!s<&!w?;!sc/A!uI;A!uI;A!uI;A!uI;A!uI;A!uI;A!uI8A!uI:!y`ADQ3np+01C!yc>!sF&!yfTGp+01Fp+01E!yf=!t'&!w,9D!w,;D!w,;D!w,;D!w,;D!w,;D!w,8D!w,;!sa/E!u-;E!u-;E!u-;E!u-;E!u-;E!u-8E!u-8!y3AH!y3&G!y3BG!y3VKp+01Jp+01I!y3AG!vj;H!vj;H!vj;H!vj;H!vj;H!vj8H!vj9!s_/I!tk;I!tk;I!tk;I!tk;I!tk8I!tk6!xUAL!xU&K!xUBK!xUVOp+01Np+01M!xUAK!vO;L!vO;L!vO;L!vO;L!vO8L!vO7!s]/M!tP;M!tP;M!tP;M!tP8M!tP4!wwAP!ww&O!wwBO!wwVSp+01Rp+01Q!wwAO!v4;P!v4;P!v4;P!v48P!v45!s[/Q!t5;Q!t5;Q!t58Q!t52!wAAT!wA&S!wABS!wAVWp+01Vp+01U!wAAS!uq;T!uq;T!uq8T!uq3!sY/U!sr;U!sr8U!sr0!vcAX!vc&W!vcBW!vcV[p+01Zp+01Y!vcAW!uV;X!uV8X!uV1!sW/Y!sW8Y!sW-!v,A\!v,&[!v,B[!v,V!tY$^p+01]!v,A[!u;8\!u;-g02MAS43Q1CQ3f!s+$!sM'^f0!sL'i231z!t/$3f0Q3?g02M]Q3?O1O6!sW,]Q3?!sX'p+01V!#iz%!u%$!#{0%BQ1=Q!#4>$`Q!$RH%`Q1VO3S44O2Q3s!s}$S4!#jd&!sW7r!sW&6!sW%!#k|&O1S47!s]>F!$2G$48!se&9!se&l!se,:!seAAO1S4;!se&<!se%!#c#'1S4=!seAxO1S4>!se&?!se&cO1S4@!s_=24!sW&A!v=&NO1S4B!t8@11Q!$R5%4C!sd&D!uc&!#p$$b!sC%EO1S4F!u'AnO1S4G!sl&H!sl$g02N>S4IO1!saAgO1S4J!sa&K!u5&QO1S4L!u5D!$Ja$4M!sd&NO2!$$@-Q4NO2S4OO3!vR92!s]&P!s]3PO2S4Q!$L\-O!#B,Gb!~,&a!~,Ba!~,Vep+01dp+01c!~,8!uX/bQ!|5$!|,7cQ!{w$!{i7cQ!{S$!{E7cQ!{/$!zy7cQ!zc$!z[7cQ!zM$!zE7cQ!z&$!ym7cQ!yW&Q!yR9cQ!y<$!y47c!x`$Q!x`4c!xA$Q!xA:!sk2d!v@=d!v@=d!v@=d!v@=d!v@=d!v@=d!v@Bd!v@=d!v@:d!v@=!{YAf!{Y&e!{YBe!{YVip+01hp+01g!{YDf!w|=g!w|=g!w|=g!w|=g!w|=g!w|=g!w|Bg!w|=g!w|:g!w|>!si2h!u{=h!u{=h!u{=h!u{=h!u{=h!u{Bh!u{=h!u{:h!u{;!zwAj!zw&i!zwBi!zwVmp+01lp+01k!zwDj!w_=k!w_=k!w_=k!w_=k!w_=k!w_Bk!w_=k!w_:k!w_<!sg2l!u^=l!u^=l!u^=l!u^=l!u^Bl!u^=l!u^:l!u^9!z=An!z=&m!z=Bm!z=U21p+020p+01o!z=Dn!wB=o!wB=o!wB=o!wB=o!wBBo!wB=o!wB:o!wB:!se120!uA<20!uA<20!uA<20!uAA20!uA<20!uA920!uA7!y[@22!y[%21!y[A21!y[V5p+024p+023!y[C22!v}=3!v}=3!v}=3!v}B3!v}=3!v}:3!v}8!sc24!t|=4!t|=4!t|B4!t|=4!t|:4!t|5!xyA6!xy&5!xyB5!xyV9p+028p+027!xyD6!v`=7!v`=7!v`B7!v`=7!v`:7!v`6!sa28!t_=8!t_B8!t_=8!t_:8!t_3!x?A:!x?&9!x?B9!x?V=p+02<p+02;!x?D:!vC=;!vCB;!vC=;!vC:;!vC4!s_2<!tBB<!tB=<!tB:<!tB1!w]A>!w]&=!w]B=!w]VAp+02@p+02?!w]D>!u~B?!u~=?!u~:?!u~2!s]2@!sx=@!sx:@!sx/!vvAB!vv&A!vvBA!vvVEp+02Dp+02C!vvDB!u\=C!u\:C!u\0!s[2D!s[:D!s[,!v7AF!v7&E!v7BE!v7VIp+02Hp+02G!v7DF!u?:G!u?,p!zV$!t00Kp+02J!t:$!sF%H!vv5I!#aC,qO1S4R!#_~%S!{G$g02ONS4T!sp$O1!{S7I!#aL/2pO1S4UO1S4V!sp&W!|9%!%2+-2}!sw'2!syC3O1!sn&X!t`'PgS4Y!t`F2!#e0&Z!s`'R@S4[!s`F3_!s`&\!s`'SYS4]!s`0!t~93WO1S4^!se&_!uq+!$nB&g02U2S4`!uv0O!#?LGK!zK&J!zKBJ!zKVNp+02!s0$L!zKDKQ!y3&Q!y-%L!vj9LQ!xh=M!xh;LQ!xU&Q!xP%M!t&<!xB%Q!x=%!sM=!x/%Q!x&%M!x&6LQ!wl6Q!wg%M!wg4!t/2M!uZ>N!uZ;M!uZ2N!u39M!uZ2!sM=!uZ0N!uZ6M!uZ>N!uZ1!zAAO!zA&N!zABN!zAVRp+02Qp+02P!zADO!w>>P!w>;P!w>2Q!vo9P!w>2!sM=!w>0Q!w>6P!w>>Q!w>2!t,2Q!t{2R!tT9Q!t{2!sM=!t{0R!t{6Q!t{>R!t{/!y9AS!y9&R!y9BR!y9VVp+02Up+02T!y9DS!v_2T!v89T!v_2U!sM<!v_0U!v_6T!v_>U!v_0!t'2U!tR2V!tR9U!tR2V!tR6U!tR>V!tR,!x1AW!x1&V!x1BV!x1VZp+02!wW$X!x1DW!v62X!v69X!v62Y!v66X!v6>Y!v6-!t%2Y!t%2Z!t%6Y!t%>Z!#4:'!w7@[!w7&Z!w7BZ!w7V^p+02!u3$\!w7D[!ue2\!ue6\!ue>]!ue'p!~?$1P!%P/,!%&6%!ta$!x2&YQ1I!s`&_O!%N4&!s;%T!s;1!%LB$Z!sS,!sH1!%?q&!s}-!#8Z$!s}3Y!s}9!sS+!sH1R!s}0!%Wr$2VKS4a!sU'!tH2!t6$!si+Q39!ss-Y!s5,!%H@,!tl+2T!sF-!tT/!u?3!uB+]!s>-^!s5,Q2J!s}-1I!|J&!sO,!s5'!%?U%!sn-!s$9!zyA`!zy&_!zyB_!zyVcp+02bp+02a!zy9!yW-a!yW7b!yW:b!yW+b!yWBb!yW7b!yW:b!x%+b!yW;Q!yR%b!yR@b!yR+b!yR1b!yRB!tO3!u:3!yR1b!yR1b!yR<b!yR1b!yR2b!yR>!wW2c!wW:c!wW+c!wWBc!wW7c!wW:c!v-+c!wWBc!wW@c!wW+c!wW1c!wWB!tO3!u:3!wW1c!wW1c!wW<c!wW1c!wW2c!wW;!~%Ad!~%&c!~%Bc!~%Vgp+02fp+02e!~%?!xq$e!y;:f!y;+f!y;Bf!y;7f!y;:f!wj+f!y;Bf!y;@f!y;+f!y;1f!y;B!tO3!u:3!y;1f!y;1f!y;<f!y;1f!y;2f!y;<!w@5g!w@+g!w@Bg!w@7g!w@:g!uo+g!w@Bg!w@@g!w@+g!w@1g!w@B!tO3!u:3!w@1g!w@1g!w@<g!w@1g!w@2g!w@9!}SAh!}S&g!}SBg!}SVkp+02jp+02i!#DQ;!x|-i!x|+i!x|Bj!x|7j!x|:j!wS+j!x|Bj!x|@j!x|+j!x|1j!x|B!tO3!u:3!x|1j!x|1j!x|<j!x|1j!x|2j!x|:!vi2k!vi7k!vi:k!u@+k!viBk!vi@k!vi+k!vi1k!viB!tO3!u:3!vi1k!vi1k!vi<k!vi1k!vi2k!vi7!|eAl!|e&k!|eBk!|eVop+02!t+$m!#;:=!v9%m!xM7n!xM:n!v|+n!xMBn!xM@n!xM+n!xM1n!xMB!tO3!te+!xM8n!xM1n!xM<n!xM1n!xM2n!xM8!vR2o!vR:o!u%+o!vRBo!vR@o!vR+o!vR1o!vRB!tO3!te+!vR8o!vR1o!vR<o!vR1o!vR2o!vR5!{w@30!{w&o!{wBo!{wU33p+032p+031!#D3>Y!sH%!x6832!ve'32!x6A!sP$!x6<!sD$!w_$!sn'Y!s5,!x6?!tO4!te+!x67!s>'^!s5,!x69!sO-!s5'!x6/!sE%O!{`5!v;13!tj+3!v;B3!v;@3!v;+3!v;13!v;B!tO3!te+!v;83!v;13!v;<3!v;13!v;23!v;3!{IA4!{I%33!{IA33!{IV7p+036p+035!#B%@!v8%5!vN+5!wwB6!ww@6!ww+6!ww16!wwB6!tO+6!ww-6!ww:6!ww16!ww<6!ww16!ww26!ww4!ud27!ud@7!ud+7!ud17!udB7!ud+7!ud-7!ud:7!ud17!ud<7!ud17!ud27!ud1!z[A8!z[&7!z[B7!z[V;p+03:p+039!z[>!wH%9!wH@:!wH+:!wH1:!wHB:!wH+:!wH-:!wH::!wH1:!wH<:!wH1:!wH2:!wH2!uD2;!uD+;!uD1;!uDB;!uD+;!uD-;!uD:;!uD1;!uD<;!uD1;!uD2;!uD/!ydA<!yd&;!ydB;!ydV?p+03>p+03=!yd9!w$-=!w$+=!w$1=!w$B>!w$+>!w$->!w$:>!w$1>!w$<>!w$1>!w$2>!w$0!ta2?!ta+?!ta-?!ta:?!ta1?!ta<?!ta1?!ta2?!ta,!xaA@!xa&?!xaB?!xaVCp+03Bp+03A!#CG:!vE+A!vE+A!vE-A!vE:B!vE1B!vE<B!vE1B!vE2B!vE-!t45C!t41C!t4<C!t41C!t42C!t4'!wQA!%BC%3!%BCA3!%BCU3Gp+03Fp+03E!}4>!up+E!up1E!up<F!up1F!up2F!up'g02Wb!s>,G!sw$g02XIS4bg02XiS4cO1g02YUS4dQ!s3&Z5S4eQ1C!s3%SS4f!s3'[1S4gg02[US4h!s;'\@S4ig02\_S4jQ4jg02]?S4kg02]_S4l!#w9$^JS4mQ1C!$>-&O2S4ng02^mS4oQ!sA&`O2S4pO4g02_TS4qO7g02`4Q!t;&Q4kO2S4rg02`VS4sf0f2g02aHS4tg02abS4ug02bBS4vO2S4wQ1BQ!s9%bf0f2O2Q4vO3dg02cN!t?$If1O3S4xO4S4yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1^!$@K+`O2f0i277__arith!sI$7Q4b!vs$Q!v{&Q!vv&Q!vq&Q4g!uR,iQ!v]$Q4kQ!vS$!v3'IO2S4zg02cmS4{!s<&2JO2S4|O4Q4qO7Q4rQ4y!u-%!tz%!tq'!yL$!sS%}f0!td%O5!y{,!y&%!yd%!yZ/H!~n%KO!&D^'2dTS4~!sH3!&EN%`O2S50!{40I!sF/!t$-!$AG$2!%ok'00!s^'!sl%1Q2Og02e<S52!s\,KO1f1O3pB0000i282Ha!|W$8Q!sW$!sh'_!sX0!t60128Q!u6%!v,$53Q50Q4}!tp&!u`,S5!&=\%S55!t'&!tW%2J!tP,!tJ%S56!tM02KO2S57!tA/S58!x3$!&+I%e`S59Q4cg02f@S5:g02flS5;!sD%gUS5<Q1CQ35O2S5=Q!s?$Q!s:%2vO2!s1'eO2S5>O3O3g02h>S5?O2!z&'O3Q!~%,hjS5@!t'%iHS5AQ1Cf2O2S5Bf1Q!s5%3O2S5CO4Q!~E,ifS5D!zW8!s=:!{,?g02jJS5E!uz$!&\^%2S5FQ4oQ!{#+S5Gg02jmS5HQ4j!|#C!ss&1!ss+IQ4og02kOS5J!|H$pQ1<O3S5K!t-&O8Q!t$'!u99g02l2S5L!uUTQ4zQ4{!ta'!vk$M!uK+N!u>BMQ4oQ5I!ts'7!tsBQ!tn^F!#31&5G!t6/!sw9!u/J!v|'S5OO7S5PO8O8O8!#4;:i294__x!%{k$9i2:4__x!#;U$:i2;4__x3!s4$;!|@+Q1^f!#4N$S5QQ1^f3!|r&R!#3?&!#;_%f!xu$S!sV$f3!#;z/!{G%T!sd&!#<>'5TQ5R!#450!}n-9!s+$:!s+$;f0!#3_/MO1O2!s2,!#<s%MO1f5f6f7O6!#6d$i2<6__sat!#6t$<i2=!s6%1!s6$=i2>!s6%2!s6$>i2?!s6%3!s6$?i2@1H!s1$@!#>>2G!#>>0GO!&W\&g02lVp+03F!&%:+2!sJ$J!&&e'p+02Y!%>-,3FQ!&%i-3RO2S5UQ38!&Il+5p+03AQ1L!t<$!sp/!#@l&4!tq$!#8:$!&JJ'S5V!s=$!#YE$g!&+7+1rO2S5W!&_%$5X!sb'!&+Y-4O!&a:%5YQ1XQ2P!sB1S5ZQ1XQ!#S/$H!sB03!s?$!uS'H!s}01IO2S5[Q2wg02meS5\p!#Af%5!s\?!t}$]!&9/$o;S5^!s\HhO2S5_!t:$30QS5`!s\G4!{R$a!s\%1iS5b!s\G3_O2S5c!tp$33=S5dg034HS5e!wx$O1g035SS5f!ss'2!suA\O2S5g!tS%6jS5h!ugHFQ2r!xf%i!sa%8ES5j!sa;3tQ38Q!tx$9`S5k!tx,:kS5l!txJUO2S5m!t=%<AS5n!vMH!{J$o!tN+=[S5p!tN,>fS5q!tNI!#4I$r!tN%@?S5s!vHJ3d!vH%t!sa%AYS5u!u1HOO2S5v!s\%BoS5w!s\0!#3/'!zb,2Q1^!s5,!&dh5Q!xM,!sR%!s5'!#5L%!x|%x!s]5j!s]1!s5'Q!sR7n!sR1n!sR?s!sR1s!sR:g03DEQ25O1S5yQ!~%,!s\%!s5'Q25!t015yQ!}A,!sR%`!sR?b!sR1b!sR?u!sR1u!sR?w!sR1w!sR4g03DbS5zp!xs$!~%+Q!}|,3Q1XQ!sG+!|P'Q!|K,3!sD,!{F'Q!{A,3O2!s$[!#SZ@!$cK%3!$cKA3!$cKU3Np+03!s0$!$cK8!#9j$!#9K$!#92$!#8y-K!#8y=KQ5[Q2w!yQ&I!}?4KQ5]Q38!|Z&!sF8_!sf$`!sF<a!sF$b!sF<c!#4A$!x[&J!x[+I!#475KQ5g!su$h!su<i!sF$j!sF;!#7$&!yQ&J!yQ+!t=:m!su$n!t=<!#6O%!z&&J!z&+!su:r!su$s!su<t!sF$u!sF<v!sF$w!sF01!#5V0I!#5V0I!#5V>I!#5V0I!#4K9j!sR1j!sR?n!sR1n!sR?s!sR1s!sR;!#5A'I!#5A0I!#5A>I!#5A0I!#5A>I!#5A0I!#5A>I!#5A0I!#5A>I!#5A0!sR1!#4U$K!{_83!sG0!zi63!sD,!z86!#5<^!#3P=L!#3P=L!#3P/J!z{4L!#3P/!sF8!#3P,!sF8!#3P,!sF8!#3P0K!vo+J!}B6L!#3P/!su8!#3P,!sF7!#3P1K!we+!t=:!#3P,!t=8!#3P0K!x>+!su:!#3P,!su8!#3P,!sF8!#3P,J!#3P9J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P>J!#3P0J!#3P5L!{_83!sG0!zi63!sD,!z86!#3P[!#Ad@!$vn%3!$vnA3!$vnU3Rp+03Qp+03!$vn8!#54:O!#54=O!#54/M!|_4O!#54/!sF8!#54,!sF8!#54,!sF8!#540N!xS+M!~~6O!#54/!su8!#54,!sF7!#541N!yI+!t=:!#54,!t=8!#540N!yz+!su:!#54,!su8!#54,!sF8!#54,M!#549M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#54>M!#540M!#545O!{_83!sG0!zi63!sD,!z86!#54\!#3H7P!#3H=P!#3H/N!zs4P!#3H/!sF8!#3H,!sF8!#3H,!sF8!#3H0O!vg+N!}:6P!#3H/!su8!#3H,!sF7!#3H1O!w]+!t=:!#3H,!t=8!#3H0O!x6+!su:!#3H,!su8!#3H,!sF8!#3H,N!#3H9N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H>N!#3H0N!#3H5P!{_83!sG0!zi63!sD,!z86!#3HY!#AT@!%31%3!%31A3!%31U3Vp+03Up+03!%318!#5+4S!#5+=S!#5+/Q!|W4S!#5+/!sF8!#5+,!sF8!#5+,!sF8!#5+0R!xK+Q!~v6S!#5+/!su8!#5+,!sF7!#5+1R!yA+!t=:!#5+,!t=8!#5+0R!yr+!su:!#5+,!su8!#5+,!sF8!#5+,Q!#5+9Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+>Q!#5+0Q!#5+5S!{_83!sG0!zi63!sD,!z86!#5+Z!#3@1T!#3@=T!#3@/R!zk4T!#3@/!sF8!#3@,!sF8!#3@,!sF8!#3@0S!v_+R!}26T!#3@/!su8!#3@,!sF7!#3@1S!wU+!t=:!#3@,!t=8!#3@0S!x-+!su:!#3@,!su8!#3@,!sF8!#3@,R!#3@9R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@>R!#3@0R!#3@5T!{_83!sG0!zi63!sD,!z86!#3@W!#AD@!%HD%3!%HDA3!%HDU3Zp+03Yp+03!%HD8!#4|-W!#4|=W!#4|/U!|O4W!#4|/!sF8!#4|,!sF8!#4|,!sF8!#4|0V!xC+U!~n6W!#4|/!su8!#4|,!sF7!#4|1V!y9+!t=:!#4|,!t=8!#4|0V!yj+!su:!#4|,!su8!#4|,!sF8!#4|,U!#4|9U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|>U!#4|0U!#4|5W!{_83!sG0!zi63!sD,!z86!#4|X!#38'X!#38=X!#38/V!zc4X!#38/!sF8!#38,!sF8!#38,!sF8!#380W!vW+V!}&6X!#38/!su8!#38,!sF7!#381W!wM+!t=:!#38,!t=8!#380W!w~+!su:!#38,!su8!#38,!sF8!#38,V!#389V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#38>V!#380V!#385X!{_83!sG0!zi63!sD,!z86!#38U!#A4@!%^A%3!%^AA3!%^AU3!ze$]p+03!%^A8!#4t$Z!#4t=[!#4t/Y!|G4[!#4t/!sF8!#4t,!sF8!#4t,!sF8!#4t0Z!x;+Y!~f6[!#4t/!su8!#4t,!sF7!#4t1Z!y1+!t=:!#4t,!t=8!#4t0Z!yb+!su:!#4t,!su8!#4t,!sF8!#4t,Y!#4t9Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t>Y!#4t0Y!#4t5[!{_83!sG0!zi63!sD,!z86!#4tUg03!+&2%+03!vP$\g03GC!s0$!$YP2`!#3Y'!%<z$6O4!ze,\!$YR/4CO2S5{!'sa+gg03HSS5|Q1E!sr$!$P'$1GO1S5}O2Q5}O2O5g03I0Q!sL+aO1!s?$S5~Q5}Q!$k[-!%g$$!$kP1`!w@'!$j@1a!}N$!$kP0!$ig-!sL%b!$k@-!$k:AbO1O2S60!$k=0g03IWS61!'nX,hO2S62!sh'!+EF,!s7%!sE$3!s4'i!tr1S64!uj&1eO2S65!uf,1e!u_,f!$l?'66!s/'7!uV01e!$l?36!uR2fO2S69!$l?/6:!$m]&XO2S6;!tL,2X!tL+2Y!tL,<!s/'=!$me0X!tL5>!$me0YO2S6?!tL1@Q53Q55Q56Q5!$o7'4O2S6A!tX-4!tX,5!tX,B!s/'C!tX14!tX5D!tX15O2S6E!tX1FQ61!'dY,!wz$G!vW'!&wr&2S6HQ!x9,{!x93I!sk$!$Xg'rO2S6J!sT'K!sk,K!s:'!sH$L!s4&5W!sv3M!sv$l!sv0N!sb'l!sv,OQ!sk+1s!sk3Pp+03V!v?$1f5f0f1O2i2A1!$sy$AS6QQ51Q!v-$!s5$Rf6Q4tg03JHg03Jn!s|$`O2O2S6SQ50eS6TO1S6UQ6Bp+03Y!t%&:!t%%!s|%Q51Q57!sy'Vf;Q6TO1Q54!#3N$!sX%?!sX3!y5$!sX$Wf@!sX%6<!~h$!sX&D!sX49!sX'XfE!sX&6!}s$!sX&J!sX3!vE&!~F,4;!#3@'12AfK!sl%!sM%!sG-!#3y44<!#3y-!${dazQ!$~w'5}O2S6Y!${TC!t^$5}O2!${Q&i2B7__sat9!sP%Bi2C!s7&!$kM$Ci2D2z!$}e$Di2E!sC&!$l2$Ei2F!s7&!sv%F!sN'G!s=%89!s7$Gi2H!s7&8!s7$H!sN'I!s=&7!s7$Ii2J!s7&!$m[$J!sN'K!s=&!u@%Ki2L!s7&!u,%L!sN'M!s=&!tn%Mi2N!s7&!$m{$Ni2O!s7&!uU%O!se-K!tA-I!tu-G!s+$!uQ%Ei2P!uh&!sx%P!s+$C!s+$!&VP&!yE%gQ5~!w_&Z!xz%6Z!#:n$2g03KO!$m-&D!sQ$!#:z&b!#:z%!s`&[!yT'MO2S6\O!+Kj$!sa-!s[$!%p&+1ZQ4M!~U$O2S6]!sV&!z,&!s\2bO1Q!sI+!t\9c!t\1^Q!tQ+!sy%g03Kj!su-4M!#<|/`!#<|6a!|%-!#;p/!#<m8c!#<mMc!#=g1128Q62Q64Q65Q67Q68Q6:Q6;Q6=Q6>Q!#9B16AQ6CQ6DQ6Fg03M>S6_!uQ&m!u}'!tA&!s;'!s8+!v=%`!s4'!v]'o!s^&!u[26GQ6IQ6JQ6MQ6NQ6PQ61!s[+41!#@l&6a!tC/6aO2Q!t1+!wk-43!wk/!t91!#6k-7!#5,-S6bQ6Rf8Q6SO1!#7<%!#6b&<!sO1cQ6Vf=!sO%!#73$!#6Y&A!sO1dQ6WfB!sx&<!#6P-F!sO1eQ6XfG!sO&6p+03e!sO&L!sO1f!#6|8>!#6|/M!so%!#6|->!#6|9?!#6|O!%#S\!#7;$!}j%g!#7;'!s^?6g!#7s+!#=K$h!%%K+4rQ!%7R$Q4wQ4xO!#5J$!#8%1!#3~&4M!uq%!~e+!#89+Q!#4h%!#6Z$Qi2R!s7&!sk%R!s+$D!#5#,P!s8-E!#5\,!s8%!#5n$H!s8-!#64$J!s8-M!s+$N!s+$!#6jS!s+$!#6_/!s+$!tv%!&T|$3[O4!#4i+6[!uj$!#5#$6^!wK$tQ1Cf0O!+[:%f0!#56/d!|I03g03MoS6ig03NPS6jg03OYS6k!#L;%ag03P`S6l!{B$g03QeS6!#<n$9Q1CQ3?!s/&!#DC'!s5&l!s50!+2:'!s5%4T!#4i%!sE'8!sT1}!sE1!%EE$!s6-[!s62]!s61!%F#$!s6,!&:+'!sU&`!sE0f!sM+!#Ei&4b!zr$O3S6nO3!s$=g03RBS6o!s0$SJS6p!w#$!~<$O2g03TYS6qO4S6rO3S6sg03U^S6tg03VgS6u!+A00!s%a38O1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@Q4C!t\$eO1Q!uTJ!s`%AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO4S7NQ59Q!z{$X0S7Og03Y9S7Pg03YYg03ZKQ7Mg03[TS7QQ1!%$@$7RQ7QQ1IO1O4S7S!sh%Q6tQ7@Q3RQ38!u:&!t5%TO1S7UO4S7V!sP&7OQ!t0$\]Q7U!sq/WQ4bQ6j!yW$7XO3S7YO3S7Zg03]OS7[!|i'Q!#Um+f1f1f4g03^ZS7\!zS%1C!}v&2f0O!%5<$3!#?Q/c!u=%]!#?T2d!#8Y83eO!#UR3S7^!#?f5f!#?f4S7_!#?i;f!#?i4S7`!#?lXQ!#?g&40!#4V%S7a!#?j-40!uT$!#?_342O!#?_6S7b!#?bA4!t6+c!s-&d!t%&7cO2S7e!#?h86!s]+f!tE8gp!#?E&!#?]'!yY$h!#?`%_!sA$!#?O&!sA$i!#?R%b!sA$!#?A&!sA$j!#?D%e!sA$!#?3&!sA$k!#?6%h!sA$!#>}9A!#>}-S7lfM!sd&m!#?'/A!#?'9B!xP/S7nQ1C!#?13!%DH$!zP$o!#O4H5Mg03_8S7pQ!%A6'!#O-:!zD$9S7q!{},0!{}%1!s>$rf0fQO!#Lq$!#Mo$Q!#<#,!#=w~!#=woQ1gf!#LF%g03__S7sQ1rg03`<S7t!#34&O1S7uO2S7vO2S7wO2g03`\S7xf1Q7wg03a?S7yQ1XQ!%@m%Q7wO2S7zO2!s;/!xP%!t0$!%Sh,7{O2S7|O2S7}!t$$ajS7~Q5SQ7z!s+$}g03bSS80Q5SQ5SQ4tp-0Q5S!#?4%c9S8!#4k$C!y`$Cf0i2S1x!x0$S!s9%Q1Cg03c^S82!%B]$0O2O1i2T1y!sM$T!sS%S83f1f1!#@_%1O2Q7wQ7|g03d<S84!t3'!s%/_!t?$!t:'!s19_!sS&!s}$g03dbS85!td+eES86Q1_!td&4O2i2U1m!sc$Ui2V1n!s1$VS87Q1`!|2$t!sc$`O2S88Q7vQ7{Q!tl87s!tlE!sJ$!tl+Q!tg'Q86Q7s!tb,!t]%!tX'9!x1$r!tX'rO2S8:Q7u!xE'g03eiS8;g03fNS8<!ta-tQ7t!tY:8<!sw&7tf0O!#Kj&SS8=!#=|'!%Wr&!tG&!y[+8>O<OBOBO<O6Q7]Q7^Q7_Q!#8cC!#:|$7{!#SH-!s4$!#4A$7|!#42'8?!#SD57{!#S=?!{;$8@!#S1/!#9}C!#9M&!#9z/2!#9z&7e!#RDD!#8o%S8A!tV'f!#R5:8O!#R5;S8Bp+03^!#9H'Q!#9A'a!#9A'Q!#9:'d!#9:%51Q!uh$12AQ7jQ8?p+03g!#9<&WQ7k!#9P%j!#QE%K!#QE/8CQ6XfL!#8{$8D!#9a%m!sR&Q!sR1E!#9r8F!y$%F!#9u'8GfR!sx&H!#9u/!sP&I!#9x5G!#9x/8!%T`$!#9x1!#9n,!%RjP!%QqH!#bJ'S8K!%Rmk!%Vy'@O3!#R\'!%Rn<!w1$!#Ks$!#R[%f0O2S8LQ1^f0!y~&M!#856!#Rw$!#C+/9f0fVfXO!#`d$7i2W!#Rz%!#c7$Wi2X!s7&!#<@$X!s+$D!#:N,B!s8-!#<L~!#<Li!s+$!u<%WO4O3O6O8Q3jQ4dQ1AO1S8NQ8N!vx$BQ1?Q8NO1S8Og03fmS8P!#I,%b!&ci$g03gnS8QQ!#Ry$cQ!#RtjdO!#Rt?!sE,!#Rt$!s6-[!s62]!s61!#Rt$!s6,!#Rt7!sE+f2Q!#R[@Q6oO3Q!#RQ$ep+03fO2Q6qO4S8RQ7@O2S8SQ4CO2O!+nq'O4g03i3Q8N!zt%T!#eZ&g03iUS8Uf0O1Q8QQ8RQ7MO2O3O2i2Y2bs!{^$YO2eQ!#W@+Q6rQ7NO4eQ6iQ6jQ6sQ7SQ7Yf!,4Z&8Q!sI$RO2!s1'!#Nb%2S8VO3!sr4S!sr1VQ7XQ!#Nl-!%X//!s/+fJQ7\!vn$!s@+!#Ex%!sI,!#N~+!#;RL!#:8:7aQ!#LB77dQ!#K;2Q!#K45Q!#K,5Q!#J~5Q!#Jw37lQ7mQ7nQ7qQ7rf0!#wR+!#HE~!#HE~!#HE-!x,-!#G=,7t!#YO$8WO2S8XO2S8YO2Q7x!sU,8YQ!#H:$6KQ1^!s>/O2S8Z!#72$!sB2!#HH/rO2S8[O2S8\O2S8]O2Q7~Q6KQ8Z!s+$]Q80Q6KQ6K!#H9%6KO2O3Q!#H42!#CG&^Q83!ze5!#C%&!#|N'Q8YQ8\Q!#Gm^!#G$'88Q8XQ8[!#Fu_!#FD'8:Q8W!s/$;Q!#F&K=!}S$rQ8:O<S8^!#ESU!}#G!#Ew$8[!#Ew-!s4$!#@@$8\!#@1+_!#Ew58[!#Ew?!xo%`!#Ew/!~A/8AQ!#D4-QQ51Q!sU$12AQ6UQ8!#4X%!~J&RQ7i!~^&!#D=&6VQ7j!~^&!#D4;8CQ6XQ!#Ct08EQ8GQ8HQ!#BYZ!%rM@3jRS8aQ!#AN%mQ1CQ34O2O3S8b!#A^00Q1dO1O3S8c!#Bm'd!%ojB!$#;E!%q8+8e!su,P!%n[>!#Bk,^Q1Zf0!%hQ,8f!y%%f1O2S8g!#C5+2!yC$f!%{n$!#IY0!#Bs&!#9-+cfkO3S8!%~X%!s+$W!s+$!#Biv!#6F$L!s8-!#Bi~!#Bi9!#Ba-8OQ!#BT2Q8SQ3RO2O1Q38O4Q!#?%+Q!#>|0U!#>|$!#>v;V!#>&0!#f1'p+03]Q!,[s&!#>v&UO2Q8VO3O1!so4WO4eg03k5!sq%O2O6!s$%g03kVS8i!sT/!#g_%NQ7ZO3O4S8jeQ8jg03l^!se$!t%'bQ8RO3!sU'W!s/'!#hH'S!sp,!#h9'!s$%S8kf0O4Q!tF+bQ8RQ8kO4S8leQ8lg03mmS8m!uW$!''B%3dQ44O2S8n!+#D63!'|&$S8oQ47O3S8p!sG69O2S8qQ4:O3S8r!sG6<O2S8sQ4=O3S8t!sG6?O2S8uQ4@O3S8v!sG6AO2S8wQ4BO3S8x!sG6DO2S8yQ4FO3S8z!sG6HO2S8{!y`$!,;W11!+z-31!%nW$!s$8S8|!#41$}!t36KO2S8~Q4LO3S90!sG6SO2S91Q3!'Fe%3e!'/s$S92!sS6WO2S9!+yZ&!'?w0!#l>%!sa$4!sa6XO2S95Q!':G&!t6,6!sS6ZO2S97!'5i'!sS,8!sS6\O2S99!'2,'!sS,:!sS6_O2S9;!'267!u8/<Q2OO2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2p+022Q8mQ8pQ9I!'or$8mQ8rQ9Hp+01j!s4$tQ9Gp+01f!s4$vQ9Fp+01b!s4$xQ9Ep+01^!s4$zQ9Dp+01Z!s4$}Q9Cp+01VQ8mQ90Q9Bp+01R!s4$2Q9Ap+01I!s4$4Q9@p+01E!s4$6Q9?p+01A!s4$8Q9>f|!s1$:Q9=fx!s1$<Q2OfwQ1VO4!s$?!w$,8nQ3sQ!#Q8'd!#Q8ke!#Q8@e!#Q81e!#Q81e!#Q81e!#Q81e!#Q8@!sE+f3!#Q8Mfp+03g!#Q8&9JQ6uQ7>O1S9K!'I'28o!vV&9JQ7@!sD4q!sD,6uQ7AO1S9L!sL4s!sL1BO1S9M!sL4u!sL+g03nHS9NQ7@Q7QQ!'/B$S9O!sY4w!tk-Q!+=H$9P!sL4y!sL04EO1S9Q!sL4{!sL08|O1S9R!sL4~!t@1QO1S9S!sL3!#4_$!ug,CO1S9T!sL43!sL,9N!sO$D!#~J$7E!ug%U!sY45!t#1FO1S9V!sL47!sL1GO1S9W!sL49!sL1HO1S9X!sL4;!ts4J!ts&K!ts%Y!sY&2OO!$UJ?S9ZeQ9Zeg03oQQ9J!}=%59Q3!&<K$40ZS9[O2S9\Q!,B#$9[Q1`Q9KO4Q59Q!s=0rQ7@!s=548Q9L!s=6;Q9M!s=6>Q9O!s=524Q9P!sT6CQ9Q!s=6GQ9R!s=6JQ9S!s=6RQ9T!s=6VQ9U!u\6!#mF%9V!tt6CQ9W!s=53_Q9X!t/6^Q9YO4Q4bQ9\O1!#3->O3S9]O3S9^eQ9^Q8!,r=$YQ1IQ3?O2S9_Q1^!,Du3!s%~!s%[H!#?w:!s$3S9`!sKE!s$AS9aO1S9bO2S9cO!$`'&6HQ1^!#9J+!sE%dO2S9e!sH'O!sH$l!sH0fO2S9!#Ls$XQ2EQ1^!,C40!t9$hO2S9iO2S9j!sP&!#m2%Tp!$,;&S9kQ1^!s8,Q1FQ9`O1S9lO2S9mO2S9n!sc0!#:`&O2S9o!tF$8!th0pO2S9q!sY1}!t>-r!sZ$!s8'Q!t6%sO2S9t!ts1Y!s[-u!ts$Y!s[1vO2S9w!s[1[!s[-xQ!&<K'!uP&12Q9a!wR%yO2S9zO2S9{!sh1!$0O+S9|Q!&My'!'7d&S9}O2S9~!s[0!#<u$!s[%:0!{b$9!tz0:!s@$!$h;0!#=B&O2S:!,wI$~!vg/:4O2S:!$jn0!#=f$!t6&6!tk$`!t617O2S:8!s[/f!sn$9Q1^f4!#o5$::O2S:;!sK&!#_/1!tJ%<O2S:=!#Do$:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2Q8mQ9_Q9c!$6%/!u;&K!$6%2!'78'!$5%1hO!$6%4:L!$6%5i!$6%5:M!$6%;iO!$6%4:N!$6%b!$L|&S:!tB+!s>'!$6%75O!$6%7:P!$6%A7!t6+Q!s-&R!t%&:QO2S:S!#{\89!s]+T!tE8Up!#iX'!#il0b!#il5e!#il5h!#il5k!#il%!#zq7DO!$5e-:VQ!$5^1D!y,94E!x,/S:Wp-0Q!#zgn!#]~?!#_F$!s+%!&^U+!#9nF1Q3x!#8z?:XO2!#`E&!}6$YO3!t203I!sN%ZO2O3S:[Q4{!#_X+g041cS:\!u27f3O6S:]!#|^,!$PZDg042GQ!#b&$:YO3S:^!&TA+!#`Z?i2Z4__p!&P=$Z!wd&!#4I%ZQ1ZQ:X!uW$Q:ZO2S:_f0O2f!$Wy+2Tf1!uw&`!#|X0!s+$Zf0Q1k!$ny'!$'w$!$_:$!#pJ~!#pJ~12QQ:KQ:LQ:MQ!#47[:OQ!#3B7:RQ!~;~6fQ!}p%!}>$!}As:]!}[X!$+E$!#iR'Q!{|:4O6S:a!&Z]/!s}@:^!$Xz+!#;z$b!{yJ!{q%i2[4__p!#d~$[!vM,1Xf!-75$^f0Q1fO2!,fC$Q1^Q:`!t8$!{l5!s+$[f0Q1jQ1YQ:_!$ws/!|'0!t^%!|'~!|'~!|'$O4Q8mQ9eQ:JQ8mQ6HQ9d!|?~!|?~!|?4!|<p8eQ:]O7S:c!#q2+N!zYIS:d!#7O,^!$5%&:ef1O2S:fQ5S!zB5S:gf0Q1}!#L9'p+046!#73~!#73~!#73~!#73~!#73~!#73f!#z011y!#@L$h!#7I/S:iQ!#71$S:j!#74H!#83$!#7%'S:k!{QI!#6|<!#yu$1y!#yu&:l!#7/$S:m!$=[$!#8C$n!#74>|Q1w!{v2!#6~~!#6~~!#6~2gQ:IQ8mQ6OQ9f!|2~!|2~!|21Q:dQ!#4q$u!#Yb'!#Mx$!#4q~!#4q~!#4q~!#4q~!#4q~!#4quqO2S:oO3S:p!#E?1!#D|0!#4Ak!-Wx&!#DG%!#41@tQ1m!{62!#41~!#41~!#412jQ:HQ8mQ2EQ9i!#D1~!#D1~!#D1~5NQ!#U>/!#D-Lq!#D-+8Lf1O2!#Cy9rf0Q2H!#hH'p+042!#6-~!#6-~!#6-~!#6-~!#6-;!#6'r!#B_C!':4'GO2!%+f+!#CFM!#ST%h!se,!#60H!#6#-Yf0!tO%!$i>$!st$!#[~72E!zv~!zv~!zv=!#5n%nQ:G!s/$kQ9mfp!#><~!#><~!#><4!s%2!xb$!s%759Q4cQ5:!'<#/36O2!s7'!'<A1wO2Q5>O3S:sO3S:tO3Q!'<90S:u!$vS+@!s`$!s+$!%6j%f8!s<0!$vu$6O2S:vf5!s5&8O2S:wO4f8!s\'O4O4f!sv+Cf2!s{24!su07O2S:x!sd1O4S:yO4S:z!$Ia^!$H<&E!vD$E!}2+S:{!':#}!t<$2B!t<-|!#`$::O6S:}O7S:~!$Jt_!#C?%!tH%qO2S;0Q5MO3Q7p!s<'`O2S;1!#CG&!$L1b{Q;0!srJ!#6t:!v09;O6S;2!s[R<O6S;3!s[R=O6S;4!uaA;1!$Ov3!|D%;5!#8T'!'@e~!zz'1a!yd,;6!uH;>O6S;7O7S;8!t_~!t_%4!t_-9!t_;?O6S;:O7S;;!t_w!#rx%!'E4&S;<!tW;@O6S;=O7S;>!#=KUl!ub-?!'D1$S;@!s,%A!'DA@!#=b,:!s+$;i2\4__x4!s4$\i2]4__x5!s4$]i2^4__x!s\%^i2_4__x7!s4$_i2`4__x8!s4$`!#Mf-i2a4__p!$fs$ai2b4__p!t-%bi2c4__p!t-%ci2d4__p!t-%di2e4__p!t-%e!#9~P!#di$7O2S;B!$&m+!s6$Cf9O2S;DQ1!$he$Zf7f2O2f6O!%_K%f8O2S;EQ1Xf=Q1Xf>Q1Xf?Q1^f8!%k7%O!%kg&^!sU+FfA!s:%;FfC!sD&YQ:_f8O2fE!#AH$8!wq$!#~,-!s+5S;G!sA8!'G81!s+$\!s+$]!s+$^!s+$_!s+$`!#Q@-!s+$a!s+$b!s+$c!s+$d!s+$e!#wk%uQ1}Q23Q21Q20!$0G'4F!$0G&;!'Ch,!sA,4`!s0'!'oj&!%cT,!%ax'!%i%&4T!sT&fifpp+01Mp+01Up+045p+046p+047!#p9$!#BX$!#D>~!#D>~!#D>+qQ:F!s/$oQ9p!#`9~!#`9~!#`972=!$93'p+044!#`9~!#`9~!#`9~!#`9~!#`9>!#5xH!#H{,:t!#HD2;I!#HD7!#GM09!s6&:xf9!#GC+S;JO4!sB+!sX4AQ1Cf9O2O4S;K!s^/!#Ha8!t0&vf5!t0/L!#Hq':w!tJ1M!$Uo%!#HdA!#H/[:|Q;2O7S;N!#G7k4UO2S;O!#G/&gO2S;P!#GB/AO2S;Q!#GBmP!#>n'R!sugO!#H9`!#GA<!#g4H;QO3!#f~0!#M4\!w,,;4!#GbH!#FKD!#E4D!#C},:k!#C8$!s$/!#CDL!#C<$!#C4$!#C+$!#B|$!#Bt$i2f4__x!sX%f!#C&-!#Bz$!#Br$!#Bj$!#Bb$!#3WP;FQ1XQ;Ef:O2S;S!#B@-8!#B@/9O2S;TQ;T!#B9%!#k%&5f9!#k$%!so$Tf@!#BK2!s`$UfB!sH&UfD!#BK-!sD$VfF!#BN$9!$1&0!s+S!#BQTf!#BWF!#BQ/<Q29Q!#B<9Y!#Ba'}!#BF'R!#BFD!#=,&!#BE&Ap+01Ep+01Ip+044!#BJ2!#;o$!#BJ~!#BJ~!#BJ+tQ:!$h-$rQ9sfh!#_b~!#_b~!#_b\!#^h9!#<p08Q;LO4!#^u1!sC,!#^f7:y!#<?f!#\1hMQ!#;b1mO2S;W!#9wI!#;5D!#:A:2!#:[T!#Z[CWQ4oQ!#ZH'S;X!#9g1;@O8S;Y!#8Tr!#8FGB!#SzT;BQ!#S\-2f7!#8B%!#R1~!#R14S;Z!#6a/;Q2:!#6dF!#6ZG}!#Qz1!#6['!#6V4!#Qz~!#Qz~!#Qz2wQ:D!s/$uQ9vfd!#6V~!#6V~!#6V\1!#o=:8!#o=+!s7%7O2Q:sO3!#o+3!#McG;L!#MN,;Kf9Q;J!#nhD!#L`l!#LAD!#G}V!#z<$!#7S%xO2S;[!#7S&!#5t@[Q4{Q!#8$'!#Lfa!#94$;P!#n4'!#9%~!#9%%!#8g>!s@;7Q!#8T3!tDR6Q;:!sd]9Q;=!sd]!#iV;AO6!#:v-?!#LQ|!s+$f!#;%z!#LR$;S!#K8$f2f8O2Q1Yf8f6!#Km$!#;C&8f3O2f7O3!#LR,f@Q1XfA!#K`$!#go0;U!#g[&;U!#gT$XQ;VfG!#L6'l!#L6~!#L6X!#<\$!#<YM39!#L?X!#=9'fifpfx!#<e'!#L=8!#;3$!#<e~!#<e~!#<e+{Q:C!s/$xQ9z!#ga~!#ga~!#ga0qQ:rf!#mu$[!xo'8FO2!s5,fo!$9y~!$9y~!$9y~!$9y~!$9y~!$9y/5O!$9GWy!$9G^^f0!&h='^f1!st$!#5m3Zf!$zd'!zE'!zQ0n!$9T~!$9T~!$9T3~Q:B!s/$|Q9}!#3Y~!#3Y~!#3Y7;H!#9^+fp!$FE~!$FE~!$FE~!$FE~!$FE~!$FEP!+QG-;\!#EI-\!#3EZ!+K6$5Q!#3>78I!z6~!z6~!z6;!#3/$:2Q:A!s/$0Q:1!#UG~!#UG~!#UG=!#IP9I!$DX?7!s<::xO4f7!#yz-]O4S;^f!sm93!s<'AQ1Cf5O2S;_!se/O4!$D};:v!sO1S;`!#{2~Q!$C^<9O6O7S;a!#V/w!#V%$aO2S;b!%/A/Q:}!#{Ehb!#zNa6Q;2!#Sj_3!#Sj^;4!sd/N!#SNw!#SB<!#S0G^Q1If6O2S;c!$<++6O2!$;2$d!#SE%6f2O2f:O2Q;CQ1XQ;Bf=!#RZ%Bf?!#w~-7O2S;efA!sQ$!#R[{!#RO;!#RC-!+|C&!#Qu/O2!#h,D!#R?<!sv+!#R?+E!#R52!#7S$!$5u~!$5u~!$5u~!$5u~!$5uC!#9FU!#962;_O4f7Q;]!#fh2!#8+j!#7M[:}!#fYF!#ey6!#tc&!#4<~!#`X2i2g4__p!$J_$g!wqRcQ;dQ1Xf:!#`e$!#`\%Xf<!$I<-^f7!#`F2Bf@!s0+!$,j&e!$,j$^f7!#`FT!#4]g!s+$!#`-%!s+$g!#`47!,2V&!#`'0!#4y;!#`9F!#4x4!#`/4!#34$!#GK~!#GK~!#GK+5Q:@!s/$3Q:4!$Hj~!$Hj~!$Hj87!%W6'p+045!$Hj~!$Hj~!$Hj~!$Hj~!$Hj`!#9m3!#KQ3;_f3!#Jf+!#9`~!#9`M!#JIV!$22'!#JR%pO2S;f!$CSg!$ud$2O2S;gQ4{Q;f!su';2!#wGc3!#J[_4!#J[_!%-V2!#JY~!#JY1B!$D@N!#=%-!$Ce&2f6O!$Ce+1YQ2!s8$f;!#=$,c!#Jb'c!#Jb06O2!$_J$^f6!$C_N!#=%m!#<u/6Q20!#<Y:!$^ME!#7H&!$3P%!$^B4!#JP~!#JP~!#JP'!#<V%8Q:?!s/$6Q:7ft!$Bv~!$Bv~!$Bvg!$x}D!$A~~!$A~10!$/p%!$vs3!$mKT!#3W?!$?WMQ!$=R1!$h`&!#TK9T!}#O!$h|'!$hN/Qp!$hN~!$hN~!$hNE:;Q:>!s/$9Q::!$#k~!$#k~!$#k9f!%of$fTfV!#s7~!#s7~!#s7~!#s7~!#s7~!#s7/!&m2/8K!#rbT!&l,$^f!%v2$!#>R3!#~z'fT!y`~!y`~!y`5!~X&=Q2OQ8mQ6KQ:<!~X~!~X~!~X2!yqX!&V}-!%GiCQ1CQ:e!%GV1f!&V@,iO!&r<%!w1%!w=-!#3o~!#3o~!#3o~!#3o{!xyZd!#MN/!xyE8f!%TO1!xy/a!xy~!xy~!xy/O4!&M6H!#r^%g042jS;h!&M8%e!&M8kfO!&M8?!sE,!&8S+!&M8-!s6-]!s61!&7/+!&M8=!sE+f4!&M8Mg!zj$!&M8&;iQ7>O2S;jO2Q1^Q;jQ9bO!'w+/1IQ;hQ;iQ7?O2S;k!sO&k!sO>AO2S;l!sO&l!sO>BO2S;m!sO&m!%NC$!sO8CO2S;n!sO&n!%8G$!sO8DO2S;o!sO&o!tI>EO2S;p!sO&p!sx>FO2S;q!sO&q!sO>GO2S;r!sO&r!$>?$!sO8HO2S;s!sO&s!,k/-!sO2IO2S;t!sO&t!tI>JO2S;u!sO&u!ul>KO2S;v!sO&v!sx>LO2S;w!sO&w!&6n%!sO7TO2S;x!sO&x!tI'!&MIC;yeQ;yeg043oQ;iQ!&MD$8<Q1!xY$zQ3<!&rS%7>Q9bO4S;{Q59Q!s@0?!s@&|!s@4A!s@&}!s@4BQ9hO4S;~!s@4CQ9lO4S<0!s@4D!st%<1!s@4E!sZ&2!s@4F!s@&3!s@4GQ9yO4S<4!s@4HQ2JO4S<5!s@4I!st&6!s@4J!tj&7!s@4K!sZ&8!s@4LQ5}O4S<9!s@4T!st&:Q4bQ;zO1S<;!#3`>O3S<<O2S<=eQ<=Q1VQ2OeQ2Oeg0459!#6o%f!#6okg!#6o@g!#6o1g!#6o1g!#6o1g!#6o1g!#6o@!sE+f5!#6oMhp+03i!#6o%Q<;O2S<>eQ<>Q8mg046CS<?!&kk%f!vO&g!vOlh!vOAh!vO2h!vO2h!vO2h!vO2h!vOA!sE+f6!vONip+03j!#:@&<@Q3<g047LS<AQ4ug048SS<BQ7@Q1rQ1qO3S<CQ7PO4S<DO4S<EQ1XQ!vr-!sh$Q!sc$Q<BQ7UQ3YQ3UO3S<F!s^&GO4S<H!s^?FQ4vO4S<IO4S<J!t0B@Q3y!th&K!s^&LO4S<M!s^D!'MY$2mO1S<NO3S<O!sf&!tu$Q!&LJ$<RO2S<SO2S<T!&Kp$!#78$3}O2S<U!s4$!0gp-q!,vM%S<V!&L</hO1O2S<W!&L<2i!&L<9j!&L<5<X!&L<5k!&L<5<Y!&L<;k!&L<5<Z!#IZY!&L<'!&Kd&S<[!tB'!s>'!&L<$:S!u@1\!#J8561Q!&K4%S<]!sm&:T!'HF:;O!'HF<<^p!'&s'!#K#0d!#K#5g!#K#5j!#K#5m!#K#%8GQ7mQ8J!#Wp[!&6p,!$?nE!#ea'6hO3S<_!$L$&<`!#X7O:f!vc'Zf!+0@%<aO2S<b!#X>8!&7N08O3S<c!t'$!#L:~!#L:~12QS<dQ<WQ<XQ<YQ!{\\<[Q!z~8<]Q!z7~!z71!z:]!&6-I:pQ4{!,xI,<e!z+JB!&$k0:!#6/$!z2$!#5r+f!z25!#vR$f!&5k68O4S<g!t:$!#SO~!#SO~!#SO%!#IF&1ZQ8QQ<@!'HC$<h!}F&iO2S<j!#9J%<h!vP/kO2eg049ZS<lQ<@Q<CO2eQ4up-0g04:`S<m!#:{&DO3g04;=S<n!#;D,g04<BS<o!sL-S<pO4Q!sv&pO2n010!s#$20101eQ<EeQ8mQ<HQ<T!#;@,tO2S<qQ1YQ5m!tl&r!|e~!|e~!|e1!|_Y!#ar,!#7sN!&ZX%YO2S<sO3S<t!|x+u!#b`I!#7u,!sn%v!#i20!#\w-k!#\w~!#\w~!#\w+S<w!y|~!y|~!y|hd!y|I!yv3UO2S<xO3!#7s1y!#c`I!#7a&3U!-=|/!yv5cO2S<z!sh$!#7I~!#7I~!#7I;!vb${!|r&|O2!#7F&{!v5,O2S<}e!#6I&F!#7A'Q!#7<+GO3Q!#77/Q!#72+GO3S<~!#72+~!#725H!#72$JQ<SQ!&|=$<qQ<r!#[o%Y!#M~%2S=0Q!-FL%4<_S=1!t@+3u!'B^$4vO3S=2O2!|\~!|\~!|\r!#rpE!#yn8<uQ<yO7O8!|YJ!'Jo,Q1Zf2!yf$!yc'f2!yb/!$9Q4Q!'Jn/!#sY~!#sY|8mQ=0Q=!z5~!z5~!z53!z23!$GN%!z7+!#7K?<sQ4{Q<x!$5h&!yU:Q=0f!+@c%!va%!vm-!xe~!xeqg04=_S=3!#45+tQ38Q!#=b~!#=b~!#=b~!#=b8<t!#UO$=4!#=Z/!#=WNQ<v!+D_$!#=X2Q!#=I~!#=I~!#=I+Q7yg04>oS=5!+$p'3!%Af$!':X'1rO2S=6Q81!#kA%=5Q7tQ1Yg04?IS=7!+%R38>!'by,!#4_~!#4_~!#4_l4nQ4{Q!+Nj'!#4_<6!#4_~!#4_~!#4_+O4Q1=!#B2&tQ3AQ1<f0O2S=!yl$^Q=8Q1ZQ3tQ8WO2S=9O2O2f=f1g04?kS=:!sb31O2S=;O2S=<!se$;Q=9O2S=!$Q7%!s<+!s{%!'~2&S=>Q7~Q=<Q==!sJ4!'jm,rO1S=?O2S=@O2Q82Q=<O1!'m~@=;Q=;!'mr%!tg%AQ=9Q=@!'mo9Z!'lyD!sJ$!y@$!+4p31Z!+4p9=B!vB$t!sZ&3tO2Q8WQ=?Q8^!'lw$f0O4Q=>!#jf/kO!vn$C!#jf2l!#jf9m!#jf5=D!#jf5n!#jf5=E!#jf;n!#jf5=F!#jfb!+2k&S=!+pp'!s>'!'7|7:O!'7|7=H!#j}8!s^+<!t6+!+`c%=!+qC&=I!#k7:>!#k7==K!#4_+!#4s0g!#4s5j!#4s5m!#4s440!#4s%!'7v7IO!'7v-=LQ!'7v1I!y#94J!x#/S=M!zw'!#5v1!$d8%Bf1!%1&,=N!$E;Y!#D=@tQ!-_`/!$vL@FQ4oQ=4!$vL4!%/lWM!tI0S=O!tLG8!'-G'!%GUH:!#3P&!#Ln$Zf0!#SS$=P!'7/$^f1Q1ZQ=P!#5T'!sQ%f1f2O2S=QQ1^f2!#W0%4!sH%!#gg3:f0!#6o%RO2S=R!#WB+P!$H=~!$H=~!$H=+i2h3Hx!#<J$hO2i2i2H!+H+$i!#7$$O8!$<7&<}Q1XQ!#U\&Q!#UW-sQ<|O1g04@RS=SQ2TQ3U!#Q=$1!#Un%O2O2e!#WM2FO4!#Wu4I!#Wu=IO3S=T!#Wu'=T!#Wu5J!#Wu$MQ<RQ!'U4/zO2Q<V!#W}+y!&pO$=U!uG6{Q2w!#Wx'V!#Wx~!#Wx~!#Wx0!$R>r8e!$RX;iQ:]O7O7S=W!#3L_!#iQ8yO2S=XO3S=!+A{'=ZQ<e!%SjSQ:e!s+$lf1!#AP$[!#Y@/1!t9&\O2S=]Q<fO!$T09|!#zp3=^!tE$!#YL~!#YL~!#YL&UQ=V!#Kk~!#Kk~!#Kkl=XQ4{Q:o!#KkCU!#Kk~!#Kk~!#Kk+Q!#YG-zQ2w!#5P~!#5P~!#5Pg!$/v,=Z!$/;R=]!#344Q!$-i~!$-i~!$-i+!$-f~!$-f~!$-f~!$-f6!#:T$=YQ;gO3S=_!#_KO!yb&B!$-q8Q=\Q22!#_]5!$-o-Q!$-W~!$-W~!$-W+Q7yQ!#_d,2w!#_d022O2S=`!#_d4Q!#__82wQ22!#Uk%!sb%a!#_j~!#_j~!#_jt;g!#:}C`!#_j~!#_j~!#_j-S=b!#_m,zQ!#_c1zQ7t!2C~$=cO2S=dO2!+2f$of1Q!#_i+z!#]v%e!#__&dO2S=!%27%!s<+!sw%2!$X<&=gQ7~Q=eQ=f!sJ3!#^0,22O1S=hO2S=i!#__%e!#__H=AQ=dQ=i!#_T_=BQ3zQ3z!#^{&zO2Q=cQ=h!+MWQ!|{%=aO<S=j!#_\-gQ=CQ=DQ=EQ!#]m[=GQ!#\x7=JQ!#[w~fQ!#[T$!#Zz;!#Zex=Y!#ZeT_!#ZeK!#Z8H:!,;U+S=k!#Z;[yO2S=l!#Z;0l!|0+!|K$!#Z2-1y!|I'm!#Z57=R!#N8'fPO3S=n!tT$!#4O~!#4O~!u&'h!#iG%!#Yy3!$2b-<h!vm&oO2Q<!2N@%!#Ws7sQ=oO1Q!#Z7$1q!s]$!#Z7@K!#Z76L!#Z7=LO3S=!$C:+=!$C:6M!#Z7$QQ!$}p$1XQ!$WL4<N!$-&'!uc'r!s;$S=q!uP6~!#ZE-r!#ZE~!#ZE~!#ZEi!#YbD<`!$=:O!w>%s!$=:1!#Y\Q!#YJ$<b!~b&!xQ0!#M65!#Y/~!#Y/~!#Y/1qQ=r!#E0~!#E0~!#E0l6hQ4{Q=s!#E0Cq!#Y/~!#Y/~!#Y/9}Q2wQ!$Zq~!$Zq~!$Zq~!$Zq8!$3V%_!#S1%t!#S1n<a!#S1~!#S1~!#S1P!#LE/}!#LE2}Q!#L=$u!#L=8}!#L=%v!#L=&uO2S=w!#?:%v!#Kq,}!#L=,xQ7~Q=vQ=w!sJ3!#L,$y!#L,%v!#L,LuQ=y!#L,c}Q3}!#L,&}!#L,'!#KL0x!#KL~!#KL~!#KL~!#KL?<_!#KLTt!#KL4!#J[\!$;s$z!#J[0!#Se+Q!#JB6Q!#J0~!#J0~!#J0M!$en-!#Gf1!#G[7sQ<i!#J,'<N!$%Q$!#J,?O!#J,6P!#J,=PO3S={!#J,+{!#J,5Qe!%<m/g04A2!st/!%2&$!sw$O2S=|Q<DQ59Q=|Q<G!s/'I!s/'L!s/'PQ4bQ=|!+Tr-S=}O4S=~eQ=~g04B<p,2fxQ2_g04CIS>0Q6}Q59Q4uQ7P!s/,4bQ4u!sn%S>!%$P$?Q9[O1g04DWS>2Q7MO!s>/Q>2Q7UO!,`@$!s9%!se'3Q9]Q<<Q=!%&N$Q!%'YdiO!%'Y?!sE,!%'Y$!s6-[!s62]!s61!%'Y$!s6,!%'Y7!sE+f7!%'YAS>4Q6o!%'Z%jp+03kO2Q6qQ3m!-B&%gQ3og04E]Q7QQ3pO1S>5Q59Q9[Q6u!#fB$!s4%9V!s/'K!sF-v!sF+6uQ2w!s4/35!s406!s407!s4+7@!s~'Y!s/'L!s/'M!sJ'QQ40O1S>6!si,6z!sw/6{!s40|!s40}!s40~!uI,T!s/'U!s/'S!sO,73!sO,O!s/'W!s/'X!s/'R!sX-8!sX,Y!s=-:!s=,Q!s=-<!s=,!{V$!zq$3!s$aQ59g04FgS>7g04GnS>8!%-Q%2wQ>6!+_b$>7Q!s=%3yQ2w!,c5+!sB-!%0n$8!sB-4bQ>7!to'S>9Q2dQ7T!u9%;zQ!%=p'!%=_'!%=N'!%=='!%=+'!%<s'!%<b'!%<Q'!%<@'!%</'!%;v'!%;e'!%;T'!%;C'<:Q!%;L12eQ9yO!%=53!#nV&!sB8f!s=9v!s=9w!s=835!s=96!s=97!s=98!s=86!tX96!tX96x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!wd972!s=93!s=94!s=9!wd97!wd97!wd97!wd979!s=9:!s=9;!s=9<!s=9=!s=%!%COB!s$cQ59Q<AQ<C!s/'F!s/4K!s/'OQ4bQ<A!~q,:!sh$4b!#>w%<AO2O1Q>!}Q$3;!s%&9[Q1CO2S>;Q8<O2S><Q9[O2S>=Q3<Q!s4$!s/$;Q8<Q3!s5$1C!,q=$O4!$ng$7!+nK%!sYD4CO4!,K6+Q7M!#4u%=!u&&9S>>Q8kQ4tQ3;g04I5S>?Q4d!,0T$2S>@!s~$!s9+Q!sU$O4S>AO2Q1BQ>@g04J?Q2_Q!#@V$4vQ>1Q>3g04KAQ3m!#?_$g04LNQ1CQ>4O2Q=}O5Q!,1a&8Q>AO3dQ4wQ4tQ1=Q3sQ3mO1S>BO2f4f3f2f1f0OL!-Xh-g04LnS>C!%E@%i!%E@kj!sE,!#@e6!sE,!#@e$!s6-[!s62]!s61!#@e$!s6,!#@e7!sE+f8!%E@Mkp+03l!%E@&>Dg04N4Q>>O1S>Ef0!+x|%6Q15O1S>F!$u['O9S>Gf0g04PAg04QJQ9]g04RSO2Q>EO2O2Q7PO3S>H!+yb%1Sf2f!y,$I!,/8%kf1O2O3!#Lf,1!wd%SWS>J!#Gt%hQ>DQ>>O4!-]f4i!#Bb%h!-]f3sQ8QQ!uB$T\!uB&KO2O1g04U_S>LQ>D!s_$g04Vg!sG&M!-]v'!#NP$i2j1RpB012j!-_?1!yP+j!yPlk!yPAk!yP2k!yP2k!yP2k!yP2k!yPA!sE+f9!yPN!uy$m!yP+NQ!yF,>FQ!xf+!x]+l!x]8Q!xX+iQ>N!xX:!2,b%3i!xX:NQ!xN%Q>LQ>N!ss&!x?3!x:%!-dQ@k!t7&j!-dQAj!-dQU!t#$m!v$$!0Jm8!ys1l!yslm!ysAm!ys2m!ys2m!ys2m!ys2m!ysA!sE+f;!ysN!vK$o!ys+O!ysCn!ysBkQ>O!ys:!0z>%3k!ys:O!ys/O!ss&!ys3!x%0m!x%ln!x%An!x%2n!x%2n!x%2n!x%2n!x%A!sE+f<!x%Nop+040!x%+PQ>Ef1!x%51Sf3!#^L$!x/$o!x/BlQ>P!x/:!#T:&l!x/1!,6e&>P!x//P!ss&!x/1!~tAo!t/&n!~tBn!~tU42p+041!vQ%!~t7!yk+o!ykk!-2,$!yk<!sE-!&V_$0!yk1!s6/]!s61!&V?$0!yk@!sE,f>!ykM!v@%2!%ax&>Ef3!yh86!yh,42!yhBo!vw%40!vwl1!vwA1!vw21!vw21!vw21!vw21!vwA!sE+f?!vwN!z>$3!}d+Q!|r94!1$B%3!1$B14!|r'Q!|r/Q!sP%!|r3!wu57!wu-3!wuA40!wu&1!wul2!wuA2!wu22!wu22!wu22!wu22!wuA!sE+f@!wuN3p+044!wu+R!wu:1!wu%40!wu1!,DO&>R!wu/R!sP%!wu0!#5g?43!t,&2!#5g@42!#5gU6p!&Br&4!#5g8!yY19!yY-5!yYB3!yY&4!yYl5!yYA5!yY25!yY25!yY25!yY25!yYA!sE+fC!yYN!w#$7!yY+S!yY:!1'I%43!xR18!yY'S!yY/!}x%!yY2!wA/4!wA&5!wAl6!wAA6!wA26!wA26!wA26!wA26!wAA!sE+fD!wAN!&K#%!wA'T!wA:5!wA&4!wA1!,NQ&>T!wA/!v'$4!wA/!}rA7!t'&6!}rB6!}rV:p+04!v]$8!}r9!x}'6!x}&7!x}l8!x}A8!x}28!x}28!x}28!x}28!x}A!sE+fF!x}N!t$$:!#@c'!xz8!1-'%4!1-'1<!xz&!ve%8!vel9!veA9!ve29!ve29!ve29!ve29!veA!sE+fG!veN!z4$;!|d+U!|+/U!vZ%!|+0!w%39!w%&8!sH$S>V!w++!#b-$pO1S>W!|'08!|'BS>X!$1N'!t>%!s|3!x&+9!x&l:!x&A:!x&2:!x&2:!x&2:!x&2:!x&A!sE+fH!x&N;p+04<!x&+YQ>5!x&+!}_%Q>9!x&>!2I<%4!2I<1>Q!ww2!2I<B!#>r$ef0O1Q>Xg04WkS>ZQ16!s8$16f1O!+r'$BQ16f2O1f1!#W6$B!v?$Af3f2O2!s/%1O2O3S>[!sz%!sI,!,@n$!s/$0O2!sc&6f3O1!sA$!tR&S>\Q>[!sB&4O1!4Rf$!sB%g04XI!#iI%3f0n20!$,n&12!s-%0i2k2b!#6r$ki2l2b!,B`$l!s+$VS>]Q!uM4>!&j/$k!s+$l!s+$VS>^f0Q1<Q1UQ1<Q3p!2;4$>_Q>W!$9T&pO!'cz&!3z&$>_!uU$!s1$WO2O3d!+ta%@S>`!#C8&!su,Q1W!s2%O2dO3Q>WO3S>aQ7\Q1=Q>WQ1=!x]5!16'%4!16'$S>b!x`+@f0!x_0!16,;S>!1j[$O3i2m1!&be$mf1Q>_f0O6!tA5;!tA&:!yx1?Q>_!t?0:!yxBg04Xm!#=-==!t6&<!#=-A<!#=-U@p+04?p+04>!#=-2f@Q8m!#4R&!vm-Q3qQ!vH+!{`$!3op$@O!t&2!s}%!u8$O3S>df@O3O2S>eQ>]Q!y\2m!y\&fQ>B!y\'m!y\3f!y\,B!y\2g!y\1m!y\-m!y\&BO3S>hQ43!y\$f!y\8>f0!w8&!w0/B!#3:2!2PqB!yQ%Q>`Q>a!t?'_!t?8?Q>f!tG$!zu&i!tC+C!zu2>!zu=j!tE2gQ>h!|<'B!tE8@!u^%!19]1D!zx3?!u^Hf3Q>f!|1-!u;/Q>_Q!tn+f0i2n3Hms!w|$!$?h$@Q>Wf0!0vZ%@Q>B!s3-!%9]%!#O7&@!-%w$>kQ45O3S>l!sD36O2S>m!-%w$>n!sD39O2S>o!-%t$>p!sD3<O2S>q!-%q$>r!sD3?O2S>s!-%n$>t!sD3AO2S>u!-%k$>v!sD3DO2S>w!-%h$>x!sD3HO2S>yQ3!2VL&S>z!sI3KO2S>{!-${$>|!sD3NO2S>}Q4OO3S>~!sA0PO2S?0Q4QO3S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;!t93SO2S?<Q!-&3&4=!$=`$S?=!sP3WO2S?>Q!-&06!s\$2!s^%?!s^3XO2S?@Q!-&,&!t0,A!sP3ZO2S?BQ!-&&&!sP,C!sP3\O2S?DQ!-&#&!sP,E!sM0_O2S?FQ!-%y6!u%/GO2S?HO2S?IO2S?JO2S?K!&>f$>lQ?:!}-&!#Vu$<!32+$1=!t8%f0!zx$!|D%p+02JQ>kf8Q44Q4tQ4uQ>GQ4!$&`$F!2TH,pO!2Rc$!s?0<N!s:%4bQ>!0lb$3S?L!#n1$O6!t]$nQ?9!t]36!t]27!t]/FQ>mf8Q46!t]-6Q!s|2pQ?8!s|39!s|2:!s|/BQ>of8Q49!s|-9!s|3rQ?7!s|3<!s|2=!s|/>Q>qf8Q4<!s|-<!s|3tQ?6!s|3?!s|2@!s|/:Q>sf8Q4?!s|-?!s|3vQ?5!s|3A!s|2B!s|/6Q>uf8Q4A!s|-A!s|3xQ?4!s|3D!s|2F!s|/2Q>wf8Q4D!s|-D!s|3zQ?3!s|3H!s|1!#4%'!t%+1nQ>yf8Q4H!t%-H!t%3|Q?2!t%3K!u#2L!s|/jQ>{f8Q4K!s|-K!s|3~Q?1!s|3N!s|2O!s|/fQ>}f8Q4N!s|-N!s|/!ss2P!ss2Q!ss/eQ?0f8Q4P!ss-P!ss-!&d;78mQ?=Q?K!t83S!w-5Tp!/7l%!w50aQ?<f8Q4S!tD-S!v72??Q?J!t03W!t04!#6m4>!#4j&!t>,]Q?>f8Q4W!t>-W!t>3AQ?I!t>3X!uH5Y!uH8YQ?@f8Q4X!t0-X!t03CQ?H!t03Z!t05[!t08UQ?Bf8Q4Z!t0-Z!t03EQ?G!t03\!t05]!t08QQ?Df8Q4\!t0-\!yo>_!wS7!#9?1!wS6PQ?Ff8Q4_!t5-_!z1:Q1XQ!#=,-!#<{&Q2~Q>dO1S?M!u<%!sI-!#<t5Q!sM$!-1$1!#<e&Q!sj6!#<V%!sA7!#<G%!sA-!s>%!#<85!tE-!uS&!s$$eQ>eeO4!#IB%!#DD%i2o4__r!%C\$o!vL$ni2p4Hinv!s4$p!%hs$n211100001012!#RP%!sF$@i2q3Hfr!s3$q!sSEr3H!4<U%r!sSC!s+$2!sL'0!sL-12S000i2s1e!u/$si2t4Hsok!s4$ti2u4Hfb!$r2$ui2v3Hvb!s3$vi2w5Hpin!#GA$wi2x4Hsc!sP%xi2y3Hs!v&%yi2z3Ef!s]%zi2{2!s2&{i2|3H!s3&|i2}4Hfbr!s4$}i2~3C!$b+%~i302_HpB0130i315Hhmap!s5$1!uJ7!vE0325Hhoff!sU$2!sUE34Hh8!s4$33!sTE44Hhal!sT$4!sTE53Hh!t%%5!sS=i363HH'pB2136i373C48!s3$7!$'_@!3pT%3!3pTA3!3pTU3Kp+03Jp+03!3pT5ei387Rhold6!{w$38i395!s7$!ub$9i3:5Rbits!s5$:!uq+0!vF;;5Rout!xP%;!sUE<4!sU$B013<!wKE=3Rin!sS$=!sSE>3Rp!xM%>!sSE?4Rl!#dX$3?!sTE@4Rpt!sT%@!sTEA3Rnh!sS$A!sSEB4Rhv!t%%B!sTEC4Rnx!sT%C!sT?2!sT$D3G!$lM$3Di3E3G23!s3$E!wmEF3G2!yK$3F!tcEG2G1!sR$G!sREH3G18!sS$H!sSEI2G9!sR$I!ubEJ2G4!sR$Ji3K2G!u`%K!u`EL3G1!t3%L!sS'!#7m;3M3G2!t4%M!u4EN3G!$pe$3N!sSEO3G3!vc%O!tUEP3G2!sS%P!sSEQ3G1!sS%Q!tUER3G1!yu%R!sSES3G25!sS$S!sSET2G!yg%T!x:EU3Fd!s3$3U!sY$Ui3V2F!yM%V!uhEW3F1!{]%W!sSEX3F!xA&X!sSEY3F3!u<%Y!sSEZ3F4!vj%Z!sSE[3F4!uW%[!sSE\3F5!uW%\!sSE]3F7!u&%]!sSE^3F8!tU%^!sSE_3F9!tU%_!xnE`4F10!w/%`!sTEa3Fsv!sS$a!tV?!yE%b6Mmap_W!yH$bi3c!s6%P!s6$ci3d!s6%S!s6$di3e!s6%Z!s6$ei3f!s6%f!s6$fi3g5Moutc!s5$gi3h3Mfr!s3$hi3i3Mzs!s3$ii3j4Mout!s4$ji3k4Minp!s4$ki3l4Mwin!s4$li3m6Mcode!s`%mi3n5Mwork!s5$ni3o5Mle!#B|$3oi3p3M!#Bn$3pi3q4Mrod!s4$qi3r3CSb!s3$ri3s5Csp47!s5$si3t3CP!u{%ti3u3CI!s3%ui3v3CI!v,%vi3w3CS!s@%wi3x3CS!s@%xi3y3CSI!s3$yi3z3CZ!sM%zi3{3CZO!s3${i3|3CZ!sM%|i3}3CZ!vx%}i3~3Cf!sZ%~i403Cf!t%$40i413Cf!sZ$41i423Cf!sZ$42i433Cf!wQ$43i443Co!sg$44i453Co!sg%5i463Co!sg%6i473Co!sg%7i483Co!sg%8i497Cnofas!w\$49i4:6Chook!vz$4:i4;5CTOT!yR$4;i4<6Cflush!s6$<i4=3CWB!s3$=i4>3CP!sP%>i4?3CI!s3%?i4@2C!tN%@i4A3CZ!tu%Ai4B3Cs!xr$4Bi4C4Cre!tX%Ci4D2RIpB014Di4E2HV!s2$Ei4F2HF!s2$Fi4G2HM!s2$Gi4H2HH!s2$Hi4I2HC!s2$Ii4J3Hhd!s3$Ji4K2Hf!s2$Ki4L1g!s1$Li4M2hb!s2$Mi4N1!sy%N!|k$j!s+$1i4O1c!s=$Oi4P1s!s1$Po").
Qed.

  (** two stores in the state struct (length := 0 at + 92, mode := COMMENT at + 8): LMEM, RETC, hrep6, MFRAMEH *)
  Lemma nm_len_mode_facts : forall s c r M M0 hb g g0, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    MFRAMEH v hb g0 (ir_put r) (ir_put r) M0 M ->
    LMEM v (mkW (iset_mode (iset_length s 0) COMMENT) c r)
      (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187))
    /\ RETC v (mkW (iset_mode (iset_length s 0) COMMENT) c r)
      (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187))
    /\ hrep6 (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) (cv_hd v) hb g
    /\ MFRAMEH v hb g0 (ir_put r) (ir_put r) M0
         (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)).
  Proof.
    intros s c r M M0 hb g g0 HC HR HM HRC Hput HMF.
    pose proof C as C0. open_ictx C0. pose proof HC as HC1. destruct HC1 as (HF & _).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)).
    set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)).
    assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split.
    { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [subst M1 Ma; retc_tower C HRC|].
    assert (HRa : hrep6 Ma (cv_hd v) hb g).
    { assert (Hag1 : agree_out [(cv_S v + 108, 4)] M Ma).
      { subst Ma. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M Ma _ hb _ HR Hag1); [intros a Ha; subst Ma; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] Ma M1).
      { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ Ma M1 _ hb _ HRa Hag2); [intros a Ha; subst M1; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    subst M1 Ma. apply MFRAMEH_wb; [apply MFRAMEH_wb; [exact HMF | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
                                   | rewrite length_Z_to_le_bytes; cbn; lia |];
      intros x Hx; left; rewrite length_Z_to_le_bytes in Hx; cbn in Hx; lia.
  Qed.

  (** the skip's head->name store: LMEM / RETC kept, the header with name = NULL, MFRAMEH *)
  Lemma nm_null_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s c r) (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0))
    /\ RETC v (mkW s c r) (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0))
    /\ hrep6 (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (cv_hd v) hb (gzh_set_name g None)
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    set (M1 := wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)).
    assert (Hag1 : agree_out [(cv_hd v + 40, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 40, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1)|].
    split; [exact (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1)|].
    split.
    { subst M1. apply hrep6_null_name; [exact HR|]. intros a Ha. apply (hctx6_bufsep v hb g HC a).
      destruct Ha as [Ha | Ha]; [left | right; right]; exact Ha. }
    subst M1. apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End NameArmH.

Section ArmNAMEh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** NAME's code from its entry, with a gz_header *)
  Lemma name_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = NAME -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_NAME (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [F0 | F1].
    - (* FNAME clear *)
      rewrite (harm_NAME_skip_h s c r g (cv_hd v) Hhd F0).
      destruct (nm_skip_h v C s c r R M hb g F0 Hhd HC HR HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      destruct (nm_null_facts v C s c r M hb g HC HR HM HRC Hput) as (HMn & HRCn & HRn & HMFn).
      pose proof (hctx6_name_kept v hb g None I HC) as HCn.
      destruct (nm_len_mode_facts v C s c r _ M hb (gzh_set_name g None) g HCn HRn HMn HRCn Hput HMFn)
        as (HM1 & HRC1 & HR1 & HMF1).
      assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) COMMENT) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (com_core_h ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) COMMENT) c r R1 _ hb (gzh_set_name g None) C eq_refl
                  Hhd HCn HR1 (is_head_lm s 0 COMMENT Hh0) Hck ltac:(cbn; lia) HM1 HRC1 HX1 HF1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s 0) COMMENT) c r) hb g (gzh_set_name g None) M
               (wbytes (wbytes (wbytes M (zw (cv_hd v + 40)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 108)) (Z_to_le_bytes 4 0))
                       (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)));
        [unfold same_blocks; cbn [w_s]; split; [reflexivity | split; reflexivity] | exact HMF1
        | intros x Hx; exact (hfp6_name_kept _ hb g None x I Hx) | exact HP2 | exact HC
        | left; reflexivity | | left; reflexivity].
      (* F3: the name buffer, cleared by the struct store, keeps its bytes *)
      pose proof (hrep6_obufs v M hb g HR) as (_ & Bn0 & _). pose proof HR as (HH0 & _ & HH80 & _).
      pose proof (ic_S _ C) as CSx.
      apply (chp_clear v hb g _ [(cv_hd v + 40, 8); (cv_S v + 108, 4); (cv_S v + 8, 4)] M);
        [ exact HC | exact Bn0 | apply obuf_n_hfp | intros x Hx; exact (proj1 (hfp6_clear_n v hb g x HC Hx))
        | agree_wb_t | intros x Hx; apply wbytes_grows, wbytes_grows, wbytes_grows, Hx
        | intros x Hx; cbn in Hx; lia | intros x Hx; exact (proj2 (hfp6_clear_n v hb g x HC Hx))
        | exact (InflHdOrd.hkp_COMMENT (mkW (iset_head (iset_mode (iset_length s 0) COMMENT) (cv_hd v)) c r, gzh_set_name g None)) ].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FNAME set, no input *)
        rewrite (harm_NAME_dry_h s c r g (cv_hd v) F1 H0).
        destruct (nm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia) ltac:(cbn; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_name g) (gzh_name_max g))
          as [[[copy len] len'] buf'] eqn:Esc.
        (* F3: the scan keeps a present buffer present *)
        assert (Kbuf : gzh_name g <> None -> buf' <> None).
        { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                                   (gzh_name g) (gzh_name_max g) Hn) as X. rewrite Esc in X. exact X. }
        rewrite (harm_NAME_scan_h s c r g (cv_hd v) Hhd copy len len' buf' F1 H1 Esc).
        destruct (nm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        rewrite scan_store_ss in Esc.
        destruct (nmh_loop v C (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_name g) R1 M M hb g copy len len' buf'
                    Hhd HC (obuf_kept_refl _) Hlr ltac:(rewrite iset_length_same; exact HM) HRC
                    ltac:(rewrite gzh_set_name_same; exact HR) (MFRAMEH_refl v hb g _ M) RI CI ltac:(lia) ltac:(lia) HL1
                    ltac:(rewrite Z.sub_0_r; exact Esc))
          as (R2 & M2 & Hms2 & HL2 & H23 & HM2 & HRC2 & HR2 & HMF2 & K2 & Hlr2 & Hcp & Hln).
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        pose proof (hctx6_name_kept v hb g buf' K2 HC) as HC2.
        set (s' := iset_length s len') in *.
        set (s1 := cm_s1 s' c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s'); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1 s'; unfold cm_s1, same_blocks; destruct (hcrc_on _); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M2 s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M2 M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s') eqn:Hon.
          - exact (nmx_crc v C ROM ROMok CRC s' c r copy len R2 M2 Hon Hc Hln Hwr Hck HM2 HRC2 RI CI HL2 H23).
          - destruct (nmx_nocrc v C s' c r copy len R2 M2 Hon Hc Hln HM2 RI Hwr HL2 H23) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s') by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M2. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM2|]. split; [exact HRC2|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        pose proof (hrep6_mframe v hb _ (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia) ltac:(lia) HF3) as HR3.
        assert (HMF3 : MFRAMEH v hb g (ir_put r) (ir_put r) M M3)
          by exact (MFRAMEH_trans v hb g g _ _ _ M M2 M3 HMF2 (MFRAMEH_of_MFRAME v hb g _ _ M2 M3 HF3) (fun x Hx => Hx)).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HRC3r : RETC v (mkW s1 c r1) M3) by exact HRC3.
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the name ends here: length := 0, COMMENT *)
          subst len. cbn [Z.eqb negb].
          destruct (nmx_ok v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HF4 & HV4).
          destruct (nm_len_mode_facts v C s1 c r1 M3 M hb (gzh_set_name g buf') g HC2 HR3 HM3r HRC3r Hput HMF3)
            as (HM4 & HRC4 & HR4 & HMF4).
          assert (HX4 : LX v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          destruct (com_core_h ROM ROMok CRC CRCN v (iset_mode (iset_length s1 0) COMMENT) c r1 R4 _ hb (gzh_set_name g buf') C
                      eq_refl Hhd HC2 HR4 (is_head_lm s1 0 COMMENT ltac:(rewrite Es1d; exact Hh0)) Hck3 ltac:(cbn; lia)
                      HM4 HRC4 HX4 HF4 HV4 RI1 CI) as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (harm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) hb g (gzh_set_name g buf') M
                   (wbytes (wbytes M3 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)));
            [| | | exact HP5 | exact HC | left; reflexivity | | left; reflexivity].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_self_blk s1).
            change (is_window_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_window_blk s1).
            change (is_wbits (iset_mode (iset_length s1 0) COMMENT)) with (is_wbits s1). exact SB1. }
          { cbn [w_r]. change (ir_put r1) with (ir_put r). exact HMF4. }
          { intros x Hx. exact (hfp6_name_kept _ hb g buf' x K2 Hx). }
          { (* F3: the name buffer: kept present by COMMENT / HCRC, or absent all along *)
            destruct (gzh_name g) as [ln|] eqn:En.
            - right; right.
              pose proof (InflHdOrd.hkn_n_COMMENT (mkW (iset_head (iset_mode (iset_length s1 0) COMMENT) (cv_hd v)) c r1, gzh_set_name g buf'))
                as K. apply K. cbn [snd gzh_name gzh_set_name]. apply Kbuf. discriminate.
            - left. cbn [gzh_name gzh_set_name]. destruct buf' as [lb|]; [| reflexivity].
              destruct K2 as (l0 & E0 & _). discriminate E0. }
        * (* the name goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (nmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [harm_post]. rewrite (whd_whd0 (mkW s1 c r1) (cv_hd v) ltac:(cbn [w_s]; rewrite Es1d; exact Hh0)).
          split; [reflexivity|]. split.
          { cbn [loop_post]. split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4]. }
          split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
          split; [unfold whd; cbn [w_s]; apply ih_head | split; [exact HR3|]].
          (* F3: no buffer cleared *)
          apply CLRS_noclr. split; [intros E; exact E | split; [| intros E; exact E]].
          intros E. cbn [gzh_name gzh_set_name] in E. destruct (gzh_name g) as [ln|] eqn:En; [| reflexivity].
          exfalso. exact (Kbuf ltac:(discriminate) E).
  Qed.

  Lemma dispatch_h_NAME : forall v s c r g, is_mode s = NAME ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_NAME (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with NAME by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_NAME_sim : harm_stmt NAME.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_NAME by exact Hmode.
    change (arm6p_pc NAME) with (addr! (AddrP.f_inflate + 0x117c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (name_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmNAMEh.
End FXG.

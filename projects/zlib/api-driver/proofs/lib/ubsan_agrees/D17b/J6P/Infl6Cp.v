(*         P2-B: J6U/Infl6C's statement layer on P's frame and code (                     J6U renamed + J6P out10's walks, lifted). *)
(*         P2-B: J6U/Infl6C.v ported to the plain image by renames (                ). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.                            
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require CkZAgree.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflCallC.                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InfcWb0.   (*         (      's U text): win0 over WCL *)
Import InflLv Infl6A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Infl6Cp () := KReplay.lz_vm "#%C/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!w;Y4D17b3J6P9InflCtx6p4LMEM00K!x1s2iw01!uZ25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!x9>Z01C!tys6ir_putC!voi5cv_NOC!up8not!v182eq00!tNnWNC8!vCVPropExec4getrK!{%D1!wn@!|7-!u`-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!vrnZP!ss`8UpdWin6p;pc6p_uw_ret!{k<3sub!u2nsp!ssj9INF_FRAME!}v>!uM>po!wYk6ic!v`$!{NV5Hoare6ret_ok!w+nR!}ylic_sp!vd=add!x>lMG6P_TOP!swj;INF_SCRATCH!u7<6modulo!vLnZ!u6k4ic_S!srkcv!srl5ic_I!#8qn!sspNI!u]nP!thoP!}JoWB!thnWB!#>I8or!#>Ik8ic_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!ssof!ssj6cv_opq!stj9ic_nofas!#Fj8!#D0$!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#IxY6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbel!#Sdllm_ro!#PteRod6p;rod6p_clear!toj5lm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#9hU3J6S8ISLayout7is_ptrs!#c+u9iset_head!t%t3w_!#Fcnh!#WDj7lm_lens!#>GZMemRel5cell!uV]2DP5DPImg5psegsK!#k}:3nat!#c{3!sE2!y+h6ZIface7arr_get!x|t7is!w<%!x3mwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#7C9win!#3hv_wind!#9<k5lm_!tvv8ic_in!#qhY!#5_Bc!wkno!tqyr!xhvc_outbuf!xhnz!#9Jkizs6p!thnf!#?lj8iframe!tkl7!yK%c!#;7`4cell!y:t6ir!{7[!#6l9map_f!uaa6mapped!tcrZ!svrS!svrP!svrW!yCt:ic_next!#8Mv;ic_avail!t'{tota!t'|!v4$!#8gv<!v5+!t+{!v6%!~bm:msg6p_add!#:pt6ic_msg!s~t8ic_adler!w$xdata_type!$2D9x00I!$%#U6CatSim6msteps00!$2;`mkst!$16@7Z_to_bv!y>`!$/W'7!$/W%!st]D6P6Segs6p7s6p_rom!thi8!th&j!sui3JUW!vwA;bv_unsigned!$>>;4bool00!#<GY9!$5V$Tac6reg_in!#R0;4lis!#RP>!sF%1K!tvA2!#>?`9!s7$!#4Cc!}@$ArmLib6p3SCR!u+<!$B<&2C4!$-\%9micromega9SatDivModCZ_mod_nonneg!s,&!$/5;>pow_pos!sNC:pow!sJ&I!tK5:ZM!s1';!s_%!u{$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!$>CA3!t6K2!u\N1I!zqA!vP76VarMap1t!ta8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKin!#3G=uni!t\?4kind01!t|F5!sJF4K!uHL1!yc>5PExpr!sI8!st13Op2!x38!sp2!#5/=!v>$!uvG3!sJF6!u$I!urF7!spI!w[G7!yR<8B!sJ&!sH6!}#-CZ!sT$Checker_sound!$IG72eq!#8rC1!t:A=!t:0!sR6!|q&4f!{\5!tS%5Fals!$,kb5IS6hp=is6p!#_,%_hC!#mgb8q!sr&!vA,5Lists7ListDef6Forall02I!$%d\Ex28sidecond!#>w[!so+c_denot!#?fc3mkEC!#jm;app!#@pdNoVals!snd2F!#BLd3F0'K!x1j3!soa6region01!smZ!$SI,4e!#6I$!uOj5!sok1K!$aP?5Instr;branch_!sX$2!v'k1!$Zy78eq_ind_r!#85D!#:ZE4!#Dr;7add_0_r!$Xleed!#I1`<cell_read_a!$UI=mul!$Oo<of_n!sc>9mod_small!#8d5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!y&9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Dj;3nat!#V_a3rdn!#N=C1!$lI:?!s<26BvBase=bytes_le_to_Z!#<;B1!#;J`9scs!#;Ki=!t`%_o!zY$!#Ax73and!u$\!t8,7pins_ok!#J5<prod00I!#5^i0K!t7A!#Nd<:comparison!sl>!sL/2!#5Eevv!w%d8vb_go!#?Xf8f!spk7rg!sp$I!#>qg!#Dka7flat_ok!#C}<snd!t1a6sok!t0@fst!#3bJ>Riscv!sE+8store_ok!#:N<to_na!~te>symex_!t>'!#LB2Peano2le!$u|44Znat5Nat2Z6inj_le!#8=A7!#;_%!zpe!y~&!zpe;!us&ound!#D>`3cfg01!{`a5aview!#eEe4RVal!uFa9sym!%'3%!#I2k3!~wbsentry00K!smh!wsb!v?-!#4Xa3run!{0e!uK$!t_%!#4?;6length!#6Waregs_ok!#6:b_reg!#9jechang!#J^[!so-sr_pi!$Cg\!}y&sr_i!#9Mbinv!v~d4s_pc!sia9mem!#EQ_!v2+_log!#I>V7CatExec6wbytes!#HvRZ_to_le_!sc$!%40=N00!#v&@5bv_eq!#bR9x!#T596!#T5$!#TQ;tra!z+c6s!$HE[!#t]8C!sC$_scratch!#>S$!tq[!#TH$>!sx%out!#Q5$!ss`@cell_write_other!sua?!su-same!#3Jc:!#{,$_!%/Xb!wZ0BLMEM_!w_0!|ZXStoreOk<!|Z%_grows".
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent iadler32_upd UPDATE_CHECK_bytes.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section UwEnter.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  Lemma uw_enter6p : forall s c r R M pend copy,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> cv_WN v <> 0 ->
    getr R 10 = zw (cv_ZP v) -> getr R 11 = zw pend -> getr R 12 = zw copy -> getr R 1 = zw pc6p_uw_ret -> getr R 2 = zw (cv_sp v - INF_FRAME) ->
    0 <= pend < 2 ^ 63 -> 0 <= copy < 2 ^ 31 ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uw) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)
      /\ JUW v R1 M1 pend copy (bv_unsigned (getr R 8)) (bv_unsigned (getr R 9)) (bv_unsigned (getr R 18)) (bv_unsigned (getr R 19)) (bv_unsigned (getr R 20))
      /\ (forall rg, reg_in rg [2; 8; 9; 10; 12; 18; 19]%bv = false -> getr R1 rg = getr R rg)
      /\ LMEM v (mkW s c r) M1 /\ agree_out (SCR v) M M1 /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6Cp ()) [] "#3/Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1S1ApB1000S1Bg008AS1CQ1Cg008_S1Dp,1vg009mS1Ef6f5f4O3f2O3g00;CS1Fg00;^S1Gg00<:S1Hg00<XS1If5O1O2Q1GQ!s2%g00>0S1Jp,1vO1O2O2g00?=S1Kg00?VS1L!tC%@0S1M!sK%Q1HO3S1NO1S1OQ1L!u=%A=S1Pf6g00B?S1QQ!vG$BbS1R!v5$!vZ$SO1S1Tg00C@S1Ug00C\S1VQ15Q1TO2dO3S1W!tO$D?S1Xg00EDS1Y!ti&1S1ZO3!t>%Q1Pf7Q!t4$Q1RQ11!t/&[O1S1\Q1UQ!s}&\!s}$O2Q1X!up$!sf-8!sf-!x%%1!x++]O1S1^O1S1_!ss-_!ss=9!ss-3O1!s[-!s7%!uT&`!sc$g00FQS1a!si1:!t^1!tX&b!sq-b!sl&c!sl'GcS1dg00H@S1e!vE%g00IMS1fO2S1g!t/%F!x\$Hf9O2S1hg00J^S1if9g00K:S1jQ1b!vc'!s%/!tO&k!s,%lO1S1mO1S1nO2S1oO2O2!t%$hQ1if9Q!sm,!sP$pO2S1q!ye&KWp,1vp,1C!s5$LeQ1Pg00Mf!yf'`O2!u0$O3!sO,!u-%g00P@S1rQ1rg00P]Q1f!sj$QnS1sO2Q!um'!sV&i!s7+Q1oO2Q!z|'SAS1t!sB-RQ!}M%uO2S1v!{7&wO2S1x!t,$Sa!tW2iQ1HQ!zI+2S1y!s='r!s=+!y`-!s%%!vY$O1S1zO1S1{O1S1|O2!th-Q1t!sd18O1S1}O2S1~!tc%20O2S21O2S22g00Tn!tf6g00V:S23!tk+24!tk,!s='!tk11!s/'{O1S25!tv%!t|&26O2S27!tu2!sn,uO2S28!tm&9O2S2:O2S2;g00WF!tm9XSS2<!wo3rQ!s:'g00Y`S2=!sH,o!xn'!u,$7O1S2>Q!sG/i!s4+Q!y}%O2O2S2?g00Zm!tS9\:S2@!tS6!s:&Q!#5Z+!tN0H!s?0i!s4+!tF0Ag00]G!tF2G!tF%^TS2B!wb,C!tI-!s=&Q!#6X&!tI&S2Dg00_aS2E!sS$N!wM&!sV,!wB$F!t6&!z]+!sl+S2G!tM$!#7W'!~B/[O1S2HO1S2IO2S2JO2S2KO2S2L!sq,!u#/M!xs-!tO+!xs$N!tW&OO2S2P!v+,Qg00`;!v+9aKS2R!ud,GQ!s4'!tm$]!#9y$S2Sg00b[!si9cjS2T!wY/!s4'!u^-;O1S2UO2S2V!sw%Wg00e9!sw2!sz,fIS2X!sz0!s4&Q!sg'Y!sX2gVS2Z!sX0Z!sX2[!sU/hcS2\!vs,]!sX$\!sX-S2^O2S2_!#62%j1p!#62-kBS2`g00k^!s=0llS2a!#3I,|!s<$n:!u^-2a!}r,26!sF$oH!u~/!x_%!|j+S2b!sZ$!}R&!s@-!#?u$g010V!sf4!|2,S2c!sf$!|e5!sf+1d!tn2!{n5g0132!ua/14AS2dQ1dQ1gQ1sO2S2eQ1rQ1f!s4&f!u}04g015C!t5/dQ2eQ2f!v'04g016R!sL/b!sO-!ux44!u8+7!#8n-2c!s[-!um4!s[,90!t^8!us44g01:?!sR1!uR-!u84;N!sR>!u;5g01<]!sX>!u85g01=l!sX>!u88?!~_/!vv&!u/,!v|@@Jp!v|4!sa/!w&>AY!tv1!s^0!tv8Bh!sX2!tg3!v0:D7p!uV4!sa5!tA5!ty+E!#;s-!u\&!t83!sg@FU!sg-1G!#@m,!#8=,2H!#=k$gO2S2h!|X$Gd!s^127Q2eO2fZQ!#Ju$Q1Efaf`f_O3f]O3g01I5!s>'bfaf`O3f^f[!u|$JCf^O1g01KV!sI'cfbfaO3S2if_f\!sL$Lcf_!wQ+g01N3!yW,!#9a-jg01O>g01PYS2kQ2i!sT$QnS2l!sK'!sv$S;!t;'dfcfbO3S2mf`f]!sC$TJS2ng01UNS2of`!#A;?SO1S2p!#A3'2Q1bg01VVS2qQ2qg01W5S2r!v`%s!#Cf32!sg&tO1S2uO1S2v!so%g01WTS2wQ1Cg01XgQ2kQ2m!t1%O7g01Z@!u7'efdfcO3S2xfaf^O4Q2nQ2ofa!#CBB1Q1^!#C=-!u4&Q!tu91!#A{%yO1S2z!uF%{O1S2|O1O1Q!tx'[O!tx$x!tx-\h!tx'ffefdO3S2}fbf_!tx+b!txE!w$-!tx'2>Q!w%$Q2sO1S2~O1S30!sd-1!s/1[O1S3!sj1!u+,^8!u+$}!u+-_R!u+'gfffeO3fcf`O4Q1O!u+&d!|h-!#Nq%2qQ2r!|x-!t-+``Q2kQ1EfhfgffO3S32!t9'!}B+b!zP%32fdfa!v:+!~q-!t43!#3%+!t4&cHg01dbS33Q!t-,g01f7!uA'ifhfgO3S34fefb!t3+e!#3=,!uA3Ig01gES35Q34!vR0hZQ33!s;&!t7&j!~C+jfifhO3S36fffc!|c$kBS3!tW$ff!s_$6O1!~x$lO!s['kfjfiO3fgfd!sX$m\!sU$gO2g01nl!sM'lfkfjO3S38fhfeO4g020;S39Q2ofhQ1rQ1gQ1RQ2vO1S3:O2!y='!s%$30O1S3;O1S3<O1S3=O1S3>g021>Q35Q38!uE$5g022!#4='mflfkO3fiff!t<$3fS3?fi!#<l$O3g024k!sR'nfmflO3fjfgO4Q3?fj!#?;/3g026!#4%'ofnfmO3fkfh!sS%k!#=0/3g027K!sS'pfofnO3flfi!sS%l!#9M53g028[!sY'qfpfoO3fmfj!zx%3?fn!#8_53!zC%f7Q!wh&nfq!#UM$!vt%o!#QZ0HO2S3@Q3>!#N@029kS3Afr!x}$5!sd<}O2S3BQ30g02;GS3C!sX$!sV=uO2S3DQ!wk$<dS3E!sVB!~_%^O1S3FO1S3GO2S3H!t|'@!t|+>AS3I!t|DRQ1:O1S3JO2S3K!u+%?^S3L!tTD2uO1S3MO2S3N!u4%A<S3O!u4G!u/%PO1S3QO2S3R!sf%BZS3Sg02ClS3T!sn$!spBzO1S3UO2S3VQ3>!yr+!s[=2!sS$W!sS$X!sSC1RQ2{O1O2S3X!sX$Z!sXC3:O2S3Y!sS$\!t,F12Q!u|%ZO1S3[O2S3\!v%%EDS3]!vi&!xt>2Q!#8A&S3^O2S3_!x0%F^S3`!se%!#Q&&!s$1g02H<S3aQ1>Q1>Q3aQ1B!s%$Fg02HVS3bQ2og02IZS3cp,2fxfsg02J\S3dQ1<g02KBS3eO2S3ffrg02LPS3gO5Q!sT'1Q!sO'M\S3hO2S3if0Q3gO5S3j!}3$g02NkS3kp,1vf1f0fqfpg02P5S3lQ1<Q1Pfs!#a#&}Q1UO3S3mO2O2Q!sF5RQ2yO1S3n!sN&o!sN=zO1!sK&p!sK<11!sv$O1S3q!sS&r!sx=t!sx+s!v|$:Q1FQ16Q15O1S3tQ1Lg02P_S3ug02Q?S3vf0g02RGS3wQ3t!sp'b!sk&xQ!s=%3m!s/'oQ!sO0T!sO&y!s=1_!s=&z!s]'p!s/'rg02RgS3{Q3tO1O3S3|O3!s$,S3}!y$$SGS3~O3S40!#eI+3f1O2S41Q1Pfuf1O2!#6K&i202rgpB1120!uf$!#G?'vfuftO3f0!xT'SgS42g02ToS4!}Y&fr!sE%=Q1K!t;$Afsf0O1g02V=S44Q1@O1S45O3O1!sI,2f1O1Q!s<%S46!tW'11x!tV$1!{F,i222M1pB012!s4$32R!s4%3O2f0!|a&qQ!#843Q3Aft!#612rQ3BQ30Q3Cfu!~01rQ3DQ3>Q3E!s@6!#7:2Q3I!sL$!t&3K!t&$L!sh6N!t&$O!s@6R!s@$SQ3T!sC$!sE3!#5e;rQ!#5T<rQ!#5><rQ!#5,<rQ3\!t]$]!tw&!s=+_!uP$`!s=%O!#477!sm,s!w+,!t/2s!w+,!s@5!w+7v!w+3s!w+,!sh5!w+'!s@5!w+-v!w+3s!w+>s!w+>s!w+>s!w+>s!w+,v!w+-s!w+,v!w+;Q!#866Q3bQ2o!#7V'wQ3ffvQ!#7j$!#7F$Q!#7A,uft!#5R+wQ!#7-2wQ!#6p2wQ!#6]2wQ!#6B2wQ!#6/-3tQ!#4#'!#3v$y!#3v-!#3p6zfyfx!#3p'Q42Q!#3f'v!#3f3wf0!#3C'Q!#3C&!#3>2!#38&!#323u!z\,x!w_1v!z\,y!s@4!z\7y!z\3v!z\,!sh5!z\'!s@5!z\-y!z\3v!z\>v!z\>v!z\>v!z\>v!z\,y!z\-v!z\,y!z\<!sk+w!vh,z!t,1w!vh9z!vh3w!vh,!sh5!vh'!s@5!vh-z!vh3w!vh>w!vh>w!vh>w!vh>w!vh,z!vh-w!vh,z!vh9!~DG{Q3ffz!~D<yfx!}T,{!~D4{!~D4{!~D4{!~D4{!~DB}!~DC~f}f|!~D9z!~D4{!~D`y!z@,|!w]1z!z@9}!z@3z!z@,}!sh4!z@'!s@5!z@-}!z@3z!z@>z!z@>z!z@>z!z@>z!z@,}!z@-z!z@,}!z@:!si+{!vL9~!vL3{!vL,~!tS1{!vL,!s@5!vL-~!vL3{!vL>{!vL>{!vL>{!vL>{!vL,~!vL-{!vL,~!vL7!}dFp+01@Q3ff~!}g<}f|!|w+!sU&!}j1!s;&o!s;7p!s;7r!s;7!}v?p+01B!}yBp+01C!sO$p+01A!~&9~!~&3!tK$!~,`}!zE8!tR%!zH2~!zH+!tv$!xR1~!zK+!sC9!zN,!sF'!sH3!zQ<~!zQ>~!zQ>~!zQ>~!zQ+!t},!s@+!zT&!s@+O!}{;!xj&!v4-C!t50!sF&!v7-!sF8!v:1C!v:2!sK&!v=;!sE&!v@;!sE&!vC;!sE&!vF;!sE&!vI-C!vI,!sC&!vL-C!vL5!}{JDQ3f!sh$!}~;p!|%+!}00D!~+7D!~+7D!~+7D!~+7D!~+EF!~+FG!sO$p+01E!~+8!ue$!~/7D!~/_!vF$!zQ0E!x@4C!zQ0F!sF7!zQ1F!zQ6C!zQAC!zQAC!zQAC!zQAC!zQ0F!zQ1C!zQ0F!zQ6!sq/D!v&0G!t94D!v&3G!v&6D!v&AD!v&AD!v&AD!v&AD!v&0G!v&1D!v&0G!v&3!}SJH!}S&G!}S?!{P%!|W0H!}S7H!}S7H!}S7H!}S7H!}SEJ!}SFK!sO$p+01I!}S<G!}S7H!}ScF!z/0I!x>4G!z/3J!z/6G!z/AG!z/AG!z/AG!z/AG!z/0J!z/1G!z/0J!z/4!so/H!u`3K!u`6H!u`AH!u`AH!u`AH!u`AH!u`0K!u`1H!u`0K!u`1!|gJL!|g&K!|g?!zd%!{k0L!|g7L!|g7L!|g7L!|g7L!|gEN!|gF!{<$Np+01M!|g<K!|g7L!|gcJ!ye3M!ye6K!yeAK!yeAK!yeAK!yeAK!ye0N!ye1K!ye0N!ye2!sm/L!u9AL!u9AL!u9AL!u9AL!u90O!u91L!u90O!u9/!{vJP!{v&O!{v?!ys%!zz0P!{v7P!{v7P!{v7P!{v7P!{vER!{vFS!sO$p+01Q!{v<O!{v7P!{vcN!y>AO!y>AO!y>AO!y>AO!y>0R!y>1O!y>0R!y>0!sk/P!tpAP!tpAP!tpAP!tp0S!tp1P!tp0S!tp,!{-JT!{-&S!{-?!y'%!z20T!{-7T!{-7T!{-7T!{-7T!{-EV!{-FW!sO$p+01U!{-<S!{-7T!{-cR!xuAS!xuAS!xuAS!xu0V!xu1S!xu0V!xu-!si/T!tOAT!tOAT!tO0W!tO1T!tO0W!tO'!zDJX!zD&W!zD?!xA%!yH0X!zD7X!zD7X!zD7X!zD7X!zDEZ!zDF[!sO$p+01Y!zD<W!zD7X!zDcV!xTAW!xTAW!xT0Z!xT1W!xT0Z!xT+!sg/X!t-AX!t-0[!t-1X!t-0!sC$!yZL\!yZ&[!yZ?!wW%!x^0\!yZ7\!yZ7\!yZ7\!yZ7\!yZE^!yZF_!sO$p+01]!yZ<[!yZ7\!yZcZ!x3A[!x30^!x31[!x30^!x3&!se/\!se0_!se1\!se0!sC&!xpH`!xp&_!xp?!vm%!wt0`!xp7`!xp7`!xp7`!xp7`!xpEb!xpFc!sO$p+01a!xp<_!xp7`!xpc^!wj0a!wj1_!wj0bO!$Jb$V_S47!$ij148Q2C!$m-&!s7$9!s4&2NO2!te+000S4:g02WPS4;Q1bQ1nO2S4<!$d]&bO2S4=!so'n!$dv+o!sl3>!sK'!sY$?Q2`g02X8S4@!s}%f1O3pB0000i242Ha!us$4S4AQ!sS$!sd'!s~/!sF$BQ!tg%2IO2S4CQ!t\+2I!t\+2J!t\3D!s|&!tL%2I!tL,!tF'E!tF0!sh0!sF$Fp-0!s%+Q1CQ1CQ3wg02X\S4Gg02YHS4Hg02Z4S4IQ1Cg02Z]!s-%[F!s-&gS4J!$|F%g02\ES4KQ1CQ2sO2O3Q!s3&!$Rc$O2S4LO3g02\nS4MO2Q3{Q4G!$N,%]ZS4N!s5$g02^:S4O!t0%^XS4PQ1Cf2O2S4Qf1g02_6S4RQ1C!$a7$2_TS4S!s5$g02`2S4Tg02`VS4U!s;'aAS4Vg02a`S4WQ4Wg02b@S4Xg02b`S4YQ!sQ&Q4VQ!sG$Q!sB$cDS4Z!sB;hS4[!tq%dSS4\!v_$HO2S4]g02e6S4^g02e]S4_!sA$3O2S4`!t~$f@S4aO7S4bQ!tI<f`S4c!sB7f4O6S4dg02gDS4e!sI7!s|:Q!uB9Q!u=$Q!tu&!%$~%2S4fg02ghS4gQ4]O4Q!u$%hQ!td:5O6S4iO7!tJ<!s=:!st96O6S4j!u#BfQ!w%$hOS4k!s7$!wJ%!}T$lQ10!$eH$3!u2+m!tl>!t7@]g02i2S4nQ4`!st+o!u2;7O6S4pO7S4qO7!s$%Q44Q4WO1Q4T!x]:iYS4r!tR9hO6!sf,!u5:oQ4mO7O8O8g02j=!sK,XO2S4sg02j_f0f2g02kQS4tQ3ug02kkS4uO2S4vQ1L!s9%lKf0f2O2Q4uO3dg02m7!{?%f!vh$S4wi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!$G<$8i294__x!#8f$9i2:4__p!sB%:i2;4__p!sB%;i2<4__p3!s4$<i2=4__p4!s4$=!#4f5!$x-&f0O2S4xQ1Ff2Q!$}K%LQ1Cf!$}A%4yf!}?$z!s@$Ff4Q1Gf1Q2JO!#ED%1i!sl+{f5O2S4|!#:s&!sp&2!sp&}g02mVS4~!#78%50!sf,2O2S51Q1Gf3!t&&!#7c-pB1128!s+$9!s+$:!s+$;!s+$<!s+$=f0Q2OQ2GQ2FQ2D!$d9,B!#=6+S!#</$8i2>7__arith!w;$>i2?6__sat0!s6$?i2@!s6%1!s6$@i2A!s6%2!s6$Ai2B!s6%3!s6$Bi2C!s6%4!s6$!v}$2MQ2KO2S52g02n3!tI$!#YN'Q2jp+01eQ!$m5&fpO6!#=l+!$jb03^O2S53!$W$$oDQ2j!#=}$30NS54g030oS55g0328S56!si&bg033?S57p+01cg034DS58!#:Q$!xo$d!%2s/25O1S59O2S5:!sH&!tN,!sW%Y!s5/!tt%!s@&!$lR7!$i~,2|O1S5;!$X`$!s$1S5<!t='B!t=0!#Fn&!t=,`Q3{!}\$!$S&-O3O3g034aS5=!s0$5iS5>g036mS5?O4S5@O3S5Ag0382S5Bg039;S5Cg03:BS5D!$e{/!s%e3>O1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_Q3UQ2UO3S5`Q5CQ5DQ!sI%aQ4J!$]s$5b!}N%5cO2S5dQ3wQ!y[$;KS5eQ!sh%3>!s`$!s~$fO4S5g!sM%Q5B!s|$fQ3^Q3[O3S5hQ!so%i!sH'e!sE'!sj$!v@+!tn%jO1S5kO1S5lO1S5mO4S5n!tQ+<TQ4ug03=]Q5mg03>OS5oQ1HO1O4S5pQ3{Q55O1O3S5qO3S5rO3S5sO3S5tg03?XS5uQ1CQ5:!y_$EQ!#u2$1rQ5:Q5bO2S5vO2S5wQ1Gf0Q3VO2O2i2D1zpB012D!#5s&r!s%$!$tA4!s%8!{^/]!{P7!{^3xQ59O2!$bM&Z!s;%yO2S5z!%=r,S5{Q1xO!%2d+Q1Ip+01eO!%FJ'!s5&!%-,,!sU-!~\$O2S5|Q1i!s3$Q!%@P+!s;/qO2S5}O2S5~Q2QQ2SQ2WQ22Q2;Q2?Q2AQ5!%%t$d!vc$yO2S60!vq$9!s4&1!$n//4Q48Q4:Q47!#3m,uO2S62!u>'!%@N+!#KP'1v!#I+163Q4<Q4>Q4AQ4BQ4CQ4DQ4EQ4F!#Iz%1pO2S64!#Iz+1p!#KX+q!st35!#Iz/1p!#Iz366!#KB0q!#Iz167!#KB&UO2S68!#KB,U!#KB+V!tF39!#KB0U!tF5:!#KB0V!tF3;Q47!#78+!vh%<!sT'!#ks&2S6=!vk,28!tU3>!wU$!$ox/6?!ua'Y!sk,@!s:'}O!wt+~!ss3A!#?3,C!#K`&Q!#KY%Q4OQ1C!s+1PQ1Cf3O2S6Bf3Q!#KV'S6Cf2!s5,f1!s2,Q!#Kl%!#D59Q!#ID:!#Es=g03@6S6D!s1&YS6EQ1CQ!s+%4f!#G:%59O2S6FO3S6G!s9'!{K$HO3S6IQ!sf$Q6FQ!s7%JO3Q4^!#Fk+!#GE@!sc%4`!#HN&|O2O3S6KQ4^Q6I!si&!#G&C!#HhYQ4n!#L$&8O2!t~+i!t>/!vtU!uJ32U!uJ%L!uJ$!vK%!vg+bO2S6MO3S6N!vNIG!sl,!t0+3!t0&O!vN+O8O8Q4sQ4w!#H8$!#H+$!#G{$!#Gs$!#Gk&E4__x!#GO$E!#Gq$!{10!#9#$1rQ1dQ1df1!x|&P!xq&QQ61O2f0!|%&rf0!x1$S6RQ6Q!#G<0!{S$Sf4O2!s{+f2!#30%rQ1df3!t&&T!v4$!sx%6T!sM%!uX$!#G/BE!#G5$f0Q2K!#[6,!#6p'!~3&f=f>O!v&%>!#FP$!#FF$!#F<$!#F2$i2F!#FB$!vX%Fi2G!s6%!s^%Gi2H!s6%7!s6$Hi2I!s6%8!s6$Ii2J!s6%9!s6$Ji2K7!#Gj$!#G{$Ki2L!s7&!#G|$Li2M!s7&!#G}$MQ2EQ5wQ1GQ5:!#=,%S6UeQ6Uei2N3CfZ!wu$Ni2O3HWB!s3$Oi2P3CP!#6G$Pi2Q3CI!s3%Qi2R2CS!s2$Ri2S3CZP!s3$Si2T5CTOT!sN%Ti2U6Cflush!s6$Ui2V3C!t,&Vi2W5Bcopy!s5$Wi2X5Bpend!s5$Xi2Y4Hput!s4$Yi2Z3Csp!s3$Zp+01Tp!#cn&!#ua+!$-k,p!#~&0p+01Pf1p+01EO=Q6Ue!#@B%1HO2S6Vg03A<Q5:O1S6WO6!yj+g03A]S6XQ5@Q5_O2S6Y!y{+!s<&aO2S6Z!}2&[!zy'Q6Z!t&&\!s4$Y!z3+eQ!#Jg+!sg$dO4eQ54Q55Q5AQ5gQ5sg03BbS6]!sN+!#~y0!s/+fCQ!#Bn$!#:]+C!#P%$!sI,0O!}F%D!#>u%62Q!#>92!#<e$gO2S6^!#<e,g!#<e+h!#:A2_!#<e0g!#<e4`!#<e0h!#<e2a!#?Y/68Q69Q6:Q6;Q64Q65Q66Q67Q6<Q6>Q6?Q6AQ!#;R6PQ1Cf1O2S6b!#:q+!#7N?`Q4g!#9F-!#5,>S6c!vp+f0!vi%1!s>$df0!#>[+!}'%>i2[!}'%9!}~%[i2\!s7&!~#%\i2]!s7&!~$%]i2^8!~$&!~%%^i2_!s8'!s}%_i2`!s8'!~'%`i2a!s8'!#S+$ai2b!s8'!#S-$bi2c!s8'!uO%ci2d!s8'!u[%di2e!s8'!u$%ei2f!s8'!u%%fi2g!s8'!u&%gi2h!s8&!#4,%h!%Zi0jQ1bg03CmS6eQ1}g03DJS6f!#O#$6!y|$hO2S6iO2g03DjS6j!sd,6ig03EMS6kQ1FQ6=Q1i!sC/O2S6l!#8V$!sB2!%Eu$!t@$!#B]%mO2S6nO2S6o!t8$F8S6pQ6=Q6l!s+$og03FaS6q!s4$=Q4tp-0Q6=O2O3g03GGS6r!#:Y&i!xo$!y'$1!s4%!#@t$GlS6sQ1if1f0O2O1i2i1!#4}$i!sS%S6t!}m5Q4t!}Y/O2Q6iQ6ng03HJS6u!#;v+!s%,j!tO0!s19j!sS&!t+$g03I0S6v!ty+ISS6wQ1j!ty&4O2i2j1m!sc$ji2k1n!s1$kQ1bQ1b!tq&1bO2Q6hQ6mQ!tf86e!tfE!sJ$!tf+Q!ta'Q6wQ6e!t\,!tW%!tR'}Q1}!tR'!x<$xQ6g!yd%J7g03J\S6y!tV-fQ6f!tN;y!tH'ff0O1!t8&1Q3>Q1}Q6xO<S6zOBOBS6{O<O6!#5~;6^Q6_Q6`Q!#4jO!#6\$!zL%|!#6\+6m!#6\'6n!#6\2}!#6\/6m!#6\4~!#6\/!sh0124S70!#62$!#B\%!#652!#6'-!#G%Po!#GCW!#FB26O2O3S71Q4nQ!#jO%lQ10Q1mO1O3S7!#Gd&S73!#iQ:3O6S74!#ID0!th:b!#8`D!tU/<O3S75!tP+6O7S77!#G#G!#Fk'FQ4{!#F&&rf0!ug$S78!%e^$79f!#VG0f1O2S7:Q1if!%`v&!#Ej3:f0Q29!#39'p+01cO!#8K$!#EM$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#je$g!s+$hi2l!#83&!#9}$li2m!s8'!#9}$mO4O3O6O8Q3aQ4N!%4-$7;Q7;!#ia&?Q7;O1S7<g03K;S7=!#@^%cQ1X!#Ax&7p+01dQ!#dn-!#dULb!sX'!#cpKa!#cp:Q5=O3Q5>Q5?O4S7>Q5_O!#JH%1Q3>O4g03L<Q7;f0O2S7?O!%vc$Cg03L^S7!$k|$6XQ7>Q5fO2S7AO3O2i2n2bs!y3$n!#D%5g!#D%0iQ5rQ!#_G4!#i#/[O2S7BQ5vO2!#_J$53O!$$l&D!#4iq!#3I&!s%2Q!#6u'!#WA9Qf1Q6C!#VcE!}M?71!#Td/!#TbZi!s@<jQ!#zQt4O2S7CQ!#zG/7DQ4p!#z+T!#VkD7C!t1+E!#5}:8O6S7FO7!sF;9O6S7G!#xkIQ!#xf97DO6S7H!#X5n3[!#8q$I!xs$!#Wt+!u<9:O6S7J!#WO$!#WQH!s+$!#WI&B012;!s+$<!s+$=i2o4__p5!s4$oi2p4__p6!s4$p!{v?1GQ78Q6QO2!#ww%Ff5!#xI/3!#m/$7Kf6!#8O%FQ6Sf7O2f8O!#x&04!sQ&LQ!#w}&!#X8+3!v>$!#X8%4!#X8$7M!#X8%f;!#X$3!#X-=!s+$!#x=/!s+$o!s+$pf0!#V1%53O2Q2PQ2K!#xT%2C!%xX,e!#F_1p+01Dp!#TO&lO<!wG$!#:GwQ6VQ!#Ta/!#TF&fO2S7N!vG%!#TF&!#T;$7NQ3^!#T;9i!#780nQ5qQ!#T6,53Q3>!#9\+!s/'f0!#T6&!#[n'!#T6'!sI+!#T6C!#7K]Q6cQ!#QJ$!%io&1!w9~!%}K-6iO2Q6j!s7/Q!#N{$2CQ1i!sO1S7O!{]%!sB3nO2S7PO2Q6pQ2CQ7O!s+$PQ6qQ2CQ2C!#N[%2CO2O3Q!#NV<6t!wc5!#N+&!v8'!#N+%Q!#Idw6|Q6}Q6~Q!#HP,!#329!#<0$wQ4GQ4HQ4IQ1C!$9[%3=O2!s7'L!$9o&r!#5g$QO3Q!$9g0!#m/8Qf5!#lh0!#mF34O2S7R!sM05!sG05O2!#md-O4O4S7S!#JXZb!#JXa!#<O$7O2S7TO3Q4nQ!#JE,U!#=bn7T!#=W1V!#\AG!sV,W!#>+wT!t-+X!#?7@oQ7F!#=h&!#oS~!#oS%[!#oS'S7YQ7G!tA~!tA&2y!tA-ZQ7J!tAy!#pl%!z@%!#po$xO2Q6FO3!#tL$7[Q4^!u}'k!tb-\!#@7:;O6S7]!#BG\VO6S7^!sd+7!#A$%!#A+Pi2q4__x!$9x$qi2r4__x!#@z$r!#AH:!#A@$!#4{A1FQ4x!#RV,f!&92'7_!#A=%4y!#d|&!#@m%`!#A>'!#r7$1O2S7af!$Rl%4{f6!#AN&O!#r],5O2S7bf8!s:%7bf:O2S7c!#SY%5z!sG%df<!#B,'5!t>&e!#B,'S7f!#T1+!t>$if5!#T-2!s+;!#B&6q!s+$r!#B6@f0Q1xQ21Q2:Q2OQ2K!#cI,Y!#B-2!$;q7`p!$RR&dp+01ep+01nO?!x\$!#>-w!s+$l!s+$!#UJ/!#UB-7<Q!#U537A!#BF$!#SF$Q!#S:+Q!#S50mO2O3!#Qy%!#S+6n!#Br0!$3k'!#RL~!#RL3!$&d?Q!$&E:S7g!#_P]d!#RU~!#RUJ7V!#9d?7F!#9~>G!#9~L!#5,,!#5T:WO6!#5BQ!#4x<B!#O2@FQ4{f2!#O-54}!#Ny%f7Q1FQ7a!#Nw+O2Q7K!#3e,hQ7h!#3CE!#NAD2OQ2L!#N6+2K!~w5f@!#N,,;!v+$!#Iry!$^~$C!#M}&mO2!s1'!$>F%2O3O1!}{4pO4eg03M[!}}%O2O6!s$'g03N<S7i!sV/!$@8%dQ5tO3O4S7jeQ7jg03OD!s?$!t''cQ7>O3!sU'p!s/'!$@?%Q!$A&+!$AU'd!$@2+!s$'S7kf0O4Q!tQ+cQ7>Q7kO4S7leQ7lg03PSS7m!uq$=!$by%eQ3xO2S7nQ1XQ5:!&W}'!sI1yO2S7oQ1ZO3S7p!sG5!%t8%\Q1UO3O2S7qQ1X!tR$!#j%$r!sz6zO2S7s!sN&b!sN%t!t%<!&[C'!t-%u!t}$<!s\%vQ2`O2S7wO2S7!uD$yO2p+01ZQ7mQ7pQ7y!yn$!s4$rQ7xp+01]!s4$tQ7wp+01\!s4$vQ2!$nM$Q1U!#JI$O4O4!tb,!vD%!#fo'e!#foYc!#foSb!#foIzQ5aO2!x317o!u'&7zQ5_!sD4q!sD-DQ5jO1S7{!sL4s!sL0!$H8%lO1S7|O1S7}O1S7~!s\4u!t&1kO1S80!sL&2`!#3x+S81eQ81eg03PnQ7z!y8&wg03R7S82!#hp$RWS83O2S84g03S`S85Q1CQ83Q1bQ5aO4Q3wQ84Q!s=,TQ5_!s=6\Q7{!s=6_Q7~!s=6!z7&80O4Q3{Q84!}&086O3S87eQ87Q7m!#Bh'Q5:O2S88Q1iQ5:!#Dl$89!#^k+!#~41!sE$!sX$;!sH'@Q1i!#B&,!sH$<O2S8=!sH&!t6$p+01dO2S8>!$H7%d!sQ&?O2S8@!sQ/Q5!se$A!ta$<!&Rv$8BO2S8!$ZK$!#Wu3!so%DO2S8E!sE$_Q1FQ5~!|{%8FO2S8GO2S8HO2S8IO2S8JO2S8KO2Q7mQ88Q89!#@kyQ!#x\o!#SL?[!$BW/S8LQ74O7S8M!#=~+!#OWB^!$D+&`Q6FO3S8!#g/&!#w5R!#J3$0O2S8Of1O2S8P!#|%&P!#vl91x!#HV'p+01f!#vl~!#FH|!x^p74!#TiX`!#ZL08QQ4dO7O7S8R!xzI8N!sh0!xlJ!#D%$!#C]+Ff1!xz$if0!}Y&Sf!#6C%TQ1iQ6P!$u$28!#C#-f0Q1wQ5{!y,2!$6-$!y,xO4!~m$;Q8KQ7mQ6=Q8:!~v~!~vmo!~I&U!xM,b!w{IS8V!$%{-!}b%WQ7:!w\5S8Xf0Q2:!#n4/d!}]~!}]~!}]~!}]/73!}0+Y!wa+8Q!|^a79!|T'Z!$-A$!|j%[!|V>29Q24!w~2!|V~!|V&=Q8J!|V$@Q8<!#q<w8VQ!zS%!#Zk+p+01e!#92~!#92~!#92~!#92H6K!#8H/!z}+\!z}l1iQ6R!zr$!{,']Q!z{A0Q1y!xN2!z{~!z{&@Q8I!s/$>Q8?!#8S~!#8SkbQ74!#[=-!#8PK^!#8P,xf1O2!#8M9_f0!#I2$23!#=O$+023p+01i!|~~!|~{!|{s8Q!wB-!|2L!|%-8SO2!{o8!$+B$1H!w5$!w<~!w<0!{l&CQ8H!s/$AQ8B!#ej4!#eM$!$TwI]Q4^!#r6&<!$eG,!vE9Q8Af!$Qe$>Q4tg03T@g03Tf!s_$7mQ8EQ8GQ7mQ2CQ8!$<7~!#hc>!#h<\!#}4<d!#gVU!%5S>jQ!%2kK!#g:/bO8S8`!#fza!#fh8!%02+4z!#fo$!%/P,5!{U&f!%-x\L!%-x>ap+01oO!$X}$!#>`~!#>`u!s%2!vq'!$-[@<O2Q!$-E>!$,9\p!zR<!$+NR7FQ!$'LU7X!$%5$7J!$&[a7YQ!#~dG!sd:Z!$#e:<O6!s|]!$$c;=!s|G!~%-8Q!$$DV!s+$q!s+$!$$4BB012pi2s4__p!sp%s!znH1Ff5Q1FQ!$$<&f6Q!$$-,7a!$BF1!$#V$7b!$#L$FQ7df>O2Q7f!$#0$!%ML2!#riE!$#-M!s+$p!s+$s!$#:/PQ2KQ1NQ2C!$#@Sap!$#;/f!#4H$!$t9$!#=l}2_Q8F!s/$]Q2^!#4\~!#4\/!#<5vd!s@<i!#<i>j!$6i`!#5N<F!#=ST!$7#$!#5NSJO7Q7]!#5N&S8a!~M,`!#}Io!~,$i2t4__p!s^%t!xMB1Ff2Q1Ff!%Zv$xf4!}v&!~?$1Ff7!#}q+8!~L+51f9O2f:!#pw+bQ7h!#>I%3!$M8G!}rH!s+$tf0!$M322^Q2[Q2Y!}`-\!}`,^!#>x,=!vg$!#>x~!#>x~!#>x$!}B~!}BPjQ76!}BI!{G-!#;8D7!$-6r!{k$!{cTf4!#is$!$:B$!{j$!{<&if3!%:z3!{<x]!{<~!{<K!#9l$5~Q2`!s/$|Q5}!#aEx^Q!#WK,2!%?Z$+022p+01h!#WK~!#WKT!u9/!uQ/!#WK~!#s=F!$r=/lO!%][,8c!#X0-c!#X0T!#rg$q!#8Z$if1!%DB2!#X>52!x/~!x/0O4!$/o/!$/u,!'T+'3ULS8d!$/w%f!$/wYd!$/wSc!$/wH8eQ5\O2S8f!v|$Q8f!%Kd,!$&8'8dQ8eQ5]O2S8!%2M%8g!sO>^O2S8h!sO&h!sO>jO2S8i!sO&i!sO>kO2S8j!sO&j!#5q%!sO7lO2S8k!sO&k!sx=7|O2S8l!sO&l!sx=7}O2S8!$}]%8m!zH'!$1T-!s$%S8neQ8neg03VQQ8eQ3wQ82Q6yQ1CO2S8oQ85!s4%Q5\Q1o!$0Y%!s=/]!s=9^!s=9j!s=9kQ2V!s=6l!sT87|!sT87}Q1q!$2-%oO1S8p!y]3S8qO2S8reQ8rQ1UQ2`eQ2`eg03W[!{S&g!{SZe!{STd!{SHQ8pO2S8seQ8sQ7mg03XeS8t!$>K%g!u+&h!u+Zf!u+Te!}YJuQ85g03YnS8vQ3uQ5cQ3~O4S8wO4S8xQ1FQ!u<-!sU$Q!sP&`!sP&yO4S8z!sP?h!sP&{O4S8|!sP?CQ!%]Z$18O1S8}!$Sw$8~Q4uO4S90O4S91!sfH9O1S92Q8}O3S93!sf&4O4S95!sfG3FO1S96Q92O3S97!sf&8O4S99!tNH:O1S9:Q96O3S9;!sf&<O4S9=!sfG2uO1S9>Q9:O3S9?!sf&@O4S9A!sfD5bQ9>O3S9B!s^&CO4S9D!$91$9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2!$~}/!#4_'5vO2S9L!$~o$2VO2S9M!$~r'7mQ!sA$Q5:!sB&N!#p2~!#p2S!$9#QDQ!$37$6MO3S9!%Q;&S9P!#tmI9Q!tx&!$8q'1rQ6P!%Ho$9RO2S9S!#t|59T!$9&4hO3S9U!t2$!#?KwS9V!#~|~!#~|V!$7xN^Q!%5}+9W!#~DX8TQ1GQ6P!zx&X!w`5!#L]$!$7c7hO4S9Y!t3$!#D3z!$z<&!}A+!$z?$8u!%O_$9!%O_%9[O2S9\!sJ$rQ9!%Ob$!uJ&]O2eg03[5S9^!s_$cO2eQ3up-0g03\;S9_!#3H%8wO3g03\XS9`!#3i,g03]]S9a!sL-S9bO4Q!sv%9bO2n010!s#$20101eQ8xeQ7mQ8zQ9KQ7m!u2&3VO2Q!%kx$2VO2!#3+~!#3+TU!#3+OO!$DwV8W!x3+f1!%T?%!#K67!$2^1g!$2^~!$2^~!$2^V!$1Q,!$28@L!~`0!~]Z]!|A%f!'Vg$!%kd2!$1qDg!$1q~!#OX%!~V2_O2S9c!yU&!~P'c!u6,O2e!}P&5`!~H+Q!~C,yO3Q!~>0Q!~9,yO3S9d!~9,d!~96z!~9%|Q9J!~9,53!tZ%7B!~9~!~9~!~9-!%8W1^O2!#Vr'!~L_^!~L=!$EY0!$P8~!$P8~!$P8W!$Dv,!$Ud@I!~LgZ!~L+3[!~LF!$E<3f!~L~!~L:fO2S9e!yU&!~L'e!u6,!~L-h!~L7{!~L>{O3S9f!~L,f!~L6|!~L$91Q9I!#J:3!t|-5:Q8}O2S9gO2S9hQ9M!#XB%GQ!#O0$2S9iQ!&;a%3^:S9j!tb&hQ1XQ9gO1S9kg03_:S9lQ1dQ1H!sx$O1S9mO4Q4uO!%K/-!$a$$9hQ9N!t7%!t+'Q!t#+gQ9k!$y0$4uO3S9n!#4E~!#4EU!#dE98L!s@<QQ!%Vp$S9o!|D,!#o09!#LXM!#5?$!x,%pO3S9q!#G|'rQ9W!$^lT8O!s+$S!%Vf$S9s!{?1P!t:&tO2S9uQ9X!#eL:w!#L|4v!tF$!#5qx7mQ9iQ9nQ!$>V_9pQ4^!%74+!$>N;9i!$>N&g03_ZS9w!zv,gQ3>!#SJ~!#SJ^9r!#;LPPQ9u!xM5Q!#R6~!#R3~!#R3~!}H%9q!&+m&!|4$xO3S9y!#;DfT!#95&t!&1u$!#;E>Q!#R6~Q6kg03`jS9zQ2!+'\%3>!#:}%!$ye&!us${Q6r!#g`%9zQ6fQ1Gg03aD!s]+!sU'!%kq%!+VV&!%j{,!~+a!wP&!s~+4^Q9x!~9D{!~9'O4S9|Q1!$s@$G!~7$lQ1<f0O2S9}!#li$9}!w[$gQ6gO2S9~O2O2fnf1g03afS:0!sb31O2S:!s'$!se$:1Q9~O2S:3!#;O$!s<+!s{%1}!#m[%:4Q6pQ:2Q:3!sJ4!%L2,}O1S:5O2S:6O2Q6sQ:2O1!%L`@:1Q:!wH'!tg%7Q9~Q:6!%qj81r!%qjD1!t>'!%qj41r!%qj8S:8Q9gQ9g!sZ&9gO2Q6gQ:5Q6zOBO<O6f0O4Q:4!$Ms~!$Ms,1!$-N7!&;D5!s+$7Rf4!%7j,!s2/2!%M_56B!sI/O4S:9!$/NZ!#:k?qQ4^Q4f!{X+!|:@fQ4nQ9y!#4T&!%Iq~!%Iq$9O2S::!tk+j!$;I~!$;IKD!u7A::!%Nl/!$;sTE!u_%!%ddL!%dH-!w8V!$|1$8N!%K:$:;!y$T!#:u$:;Q6J!#SP+!%JX%S:<!$I;Y!$TMI!$4s%!#;A%1df0!%c5$:=!#E\$:>!%JD$if1Q1rQ:>!#9p$:?O!#}L&iQ1Hf4O2S:@!%J5%f7Q1Ff8!$>5%7LQ7e!#}x':@f6O2f9!#}S&Q!%I\+dQ7M!&>h$:A!%Ig+1rQ:AQ6!&rP%!$6?4S:B!$6H9!$Id-!$V;9P!%=I+!%,4+!$69&!#9E$AO!+gW+f?fHp!$I0%24O<S:C!#:f$!s+$!#>Dqi2u3Hx!#;o$uO2i2v2Hx!x7$v!#8T$O8O4!#iy1!#Je,9Z!x/&DO2Q9]!#Ol<1XQ:DO1Q!#PU/e!#Rs18~O4!#SC390!#SC<90O3S:E!#SC':E!#SC491!#SC$5Q9HQ!%3j-!#S7$92O2S:F!#A-$9g!$+X-GQ!#z^$2S:G!uH9FO1S:H!#R>,:I!#R>~!#R>U!#Q[v!vQ%JO3S:K!#Q[&:L!#:bF!#Gc+!#R,P!#Qs4!tR%MO2S:N!wp$t!x$&!#LT6!#Qf~7mQ:GQ:I!#F``:JQ4^Q9p!#FSB:G!$i6'!#Qa,:F!#Qa~!#Qaa:L!#}JI:O!#Qd+:N!#}45:P!#Qg~!#Qg~!#Qg~!#Qg%:KQ9xO3S:Q!#Q\[S:R!#Q_5:M!#Q_DS:S!#Qb~hQ!#N~-:FQ!#Nt0:F!#Nt$:T!#Nt&Q!#No':F!#L|%U!#N'%:TO2S:V!#Ne%U!#NA+:F!#Ne,WQ6pQ:UQ:V!sJ3!#NU$X!#NU%U!#NUH:7Q:TQ:X!#NJ_:8!tN$F!#OK&F!#Mq9W!#Mq~!#MqC!#Lqx:K!#FoS:Q!#Lq4!#Ff~!#Ff4:=!#:E%Y!#F\0Y!#F\%ZO2O2Q!#E0ZQ!#DE~!s+$u!#U2%!#D80!#D04!u[%!&&<%:D!#Ay,!#An:[O1Q!#mw$8}!se$!&gt$!#DE993!#DE64!#DE=4O3S:\!#DE+\!#DE55!#DE$9Q9G!#DE66O2S:]!uJ&F!#DE16!uj&^!uU9]O1S:_!#DE-`!#DE~!#DE~!#DEN!vQ$aO3S:b!#DE'c!~6G!#DEm!tR$dO2S:e!x$$M!#DE~!#DEA^Q:`!#DEaaQ4^Q:J!#DEC^!#DE7]!#DE~!#DEb!$[2IS:f!#DE,e!#DE6g!#DE~!#DE~!#DE~!#DE&b!#DE%h!#DE]i!#DE6d!#DEFj!#DE~!#DE1]!#DE2]!#DE%k!#DE5]!#DE%l!#DE&kO2S:m!#:U%l!#Cy,]!#DE,nQ6pQ:lQ:m!sJ3!#DE$o!#DE%l!#DELkQ:o!#DEc]Q:]!#DE&]!#DE9n!#DE~!#DE~!#DE>b!#DETh!#DE~!#DEJ6O2S:p!#DE0p!#DE%q!#DE~!#DE~!#DE2!u[$r!#Ay%[!#DE-!#An9r!#DE'92!se$!#DE@7!#DE68!#DE=8O3S:s!#DE+s!#DE59!#DE$=Q9F!#DE6:O2S:t!uJ&]!#DE1!#De&u!uU9tO1S:v!#DE-w!#DE~!#DE~!#DEN!vQ$xO3S:!#tC&S:z!~6G!#DEm!tR${O2S:|!x$$d!#DE~!#DEAuQ:w!#DEaxQ4^Q:a!#DECu!#DE7t!#DE~!#DEbz!#DEJ}!#DE,|!#DE6~!#DE~!#DE~!#DE~!#DE&y!#DE$;0!#DE\;1!#DE6{!#DEE;2!#DE~!#DE1t!#DE2t!#DE$;3!#DE5t!#DE$;4!#Cc%;3O2S;!&Dv%!s<+!sl%!#DE';6Q6pQ;4Q;5!sJ3:5O2S;7!#DE$;4!#DEK;3Q;7!#DEctQ:t!#DE&t!#DE8;6!#DE~!#DE~!#DE>y!#DES;0!#DE~!#DEJ:O2S;8!#DE/;8!#DE$;9!#DE~!#DE~!#DE2!u[$:!#Ay%r!#DE-!#An8;:!#DE+6!se$!#DE@;!#DE6<!#DE=<O3S;;!#DE';;!#DE5=!#DE$AQ9E!#DE6>O2S;<!uJ&t!#DE1>!uj&=!uU9<O1S;>!#DE,;?!#DE~!#DE~!#DEN!vQ$@O3S;A!#DE&;B!~6G!#DEm!tR$CO2S;D!x$${!#DE~!#DE@;=Q;?!#DE`;@Q4^Q:!$FXC;=!#DE6;<!#DE~!#DEa;B!#DEI;E!#DE+;D!#DE5;F!#DE~!#DE~!#DE~!#DE%;A!#DE%G!#DE]H!#DE5;C!#DEFI!#DE~!#DE0;<!#DE1;<!#DE%J!#DE4;<!#DE%K!#DE&JO2S;L!#DE%K!#Cy+;<!#DE,MQ6pQ;KQ;L!sJ3!#DE$N!#DE%K!#DELJQ;N!#DEb;<Q;<!#DE%;<!#DE9M!#DE~!#DE~!#DE=;A!#DETG!#DE~!#DEJ>O2S;O!#DE0O!#DE%P!#DE~!#DE~!#DE2!u[$Q!#Ay$;:!#Ay,!#An:Q!#DE+!#B`$!#DE@?!#DE6@!#DE=@O3S;R!#DE+R!#DE5A!#DE$D!%VD%1F!%;L%;<!#D20!%=#$2S;S!uB85vO1S;T!#D2-U!#D2~!#D2w9P!}5G!#CD`9S!v|$C!#C-~!#C-ASQ;U!#C-`6MQ4^Q;@!#C-CS!#C-65vQ3>Q!%=K~!%=K~!$j>'O!#?P%V!#?P]W!#?P59R!#?PFX!#?P~!#?P05v!#?P15v!#?P%Y!#?P45v!#?P%Z!#?P&YO2S;[!#5`%Z!#?++5v!#?P,\Q6pQ;ZQ;[!sJ3!#?P$]!#?P%Z!#?PLYQ;]!#?Pb5vQ5v!#?P%5v!#?P9\!#?P~!#?P~!#?P=9O!#?PTV!#?P~!#?PI5bO2S;^!#?P0^!#?P%_!#?P~!#?P~1FQ!%G<$;Q!#?=-!#<y89!$?B+9>!'FK$!#?=?B!#?=6C!#?==CO3S;`!#?=+`!#?=5De!%fw5O4g03bM!s|/!%a:$!t#$O2S;aQ8wQ3wQ;aQ8y!s/'{!s/&90!s/'4!s/'8!s/'<!s/'@!s/'!|8$;a!%\+4O3S;bO4S;ceQ;cg03cWp,2fxQ2og03ddQ8pQ3{!te$3Q83!''@${Q83!%]A'3hQ!%]0'Q3{g03ehO1O5S;dQ5PQ3wQ3uQ4uQ3{Q3uO1O3S;!%`B$?!sl$g03fnS;fQ5f!sy&!s>%Q;fQ5m!t<%!s9&!u4%S;gQ86Q8qQ;bp+01iQ!%_cRgQ!%_cRfQ!%_c9S;hQ5=!%_d$Q3e!+^F%hQ3gg03h4Q5o!+9H,!+9&-!s%'!+A]$S;i!+9$3;jO1S;kQ3wQ83Q5D!$}%%!s4$8!xk$83g03i>Q5aQ5oQ5b!$|S$!sU+~!sU+5DQ30!s40;!s40<!s40=!s4+7{!s/'~!sF'm!sA35_!sa,5I!so/5J!s40K!s40L!s40M!s40NO1S;l!s7'f!s@-PO1S;m!s7-Q!s_0R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[O!|%+!|t5!s$QS;n!&wV$jGS;og03kNS;p!%aA%3>Q;m!%kL$;oQ!s=%9>!+CC&OO1!sB3:!sY$l!s=36!sY'E!sY52!sB&3>!sB48}Q3>!&wg';o!ud1S;qQ2qQ7}!v9&!%o-1!+B<I!s%~!s%O!+L17!s$AS;r!sKE!s$AS;sO1S;t!%rQ7!s=8^!s=9j!s=9k!wM&;s!t<%u!%r^7!sa77|Q!sT77}Q1RQ!uo$!sB42r!sY8!%2I&!sB8s!s=9~!s=830!s=9;!s=9<!s=9=!s=9>!s=85E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!%{$4!s$c!t8$vQ5c!s/'`!s/'h!s/&8!#<r$vQ9!sS'97!s/';!s/'?!s/'BQ3{Q8v!#7C2v!t<-2!s|$vO2S;wQ!%sx$!t>%5c!up%!s=0`!s=&{Q;w!s|%Q;v!sn'!s%%3Q1CO2S;xQ6yO2S;yQ83O2S;zQ85Q!s4$!s/$xQ6y!t#$3!vq$fQ3^O4!#^j$5!#:v&!sYA_Q3U!sY+f!td&z!ub&9S;{Q7kQ4tQ82g03lUS;|Q4N!'=6$2S;}!sy$!s9+Q!sU$O4S;~O2Q1LQ;}g03m_Q2oQ!#FA$4uQ;eQ;gg03naQ3e!#EU$g03onS<0Q1CQ;hO2Q;bO5Q!'>F&8Q;~O3dQ4!#S7$=Q1XQ3eO1O2f4f3f2f1f0OL!+|N+1Fg040NS<1!&#@%j!&#@YhQ!#F[RgQ!&#@G<2g041TQ;{O1S<!+{Z'3t!#N6%!-5e$42Yg043bQ86g044kO2Q<3O2O2Q3~O3S<4!':'%1Pf2f1O2S<5!'?B%lf!+}+,i2w1!&RK$w!v9%5oS<!'B~&iQ<2Q;{O4!,#p4j!#HP%iQ!-:e/0!';@%!u:$74!u:&7!-qC$487S<8Q<2!s_$g049?!sG&9O3!sn$!#P:$O2i2x1RpB012x!,/D-1FQ!w}+k!w}Zi!w}Th!w}J:Q!ws0!wH+!w?+mf!,%E2w!uI$!w5'jQ<:!w5:k!w5&j!w5::Q!w'%Q<8Q<:!ss&!vt3!vo%!,,AIm!t@&l!-?j$<;!,,D9k!te&!,+H,m!,,D6m!,,D6m!,,D6m!,,D6m!,,DDo!{M%<O!,,G?2!u+$!w6$n!,,G;l!,,G6m!,,GY!zw2m!zwZk!zwTj!zwJ=!zw=!vl2!zn1lQ<=!zn/<;!zW5=!zW/=!s\&!zW3!v>0n!v>Zl!v>Tk!v>J>Q<3f1!v>5!z8'20!~7BmQ<>!~7:n!|u&m!~711!v^'>!v^/>!ss&!v^1!~/I21!t8%2!-Js%<?!~/:!|%%!}3/21!~/621!~/621!~/621!~/621!~/D2!-Gr$<@!~/B4p!&{K%22!~/;20!~/621!~/Z!zi'20!ziZn!ziTm!ziHQ<3f3!zf51Pf6f1O2Q!vi2!zc020!uK&1!uKZo!uKTn!}6JA!#3k/?!|3+4!|3'A!|3/!xI$0!|34!v257!#ku$!z%$4!}xA2!x`'2!v;Y20!v;To!v;JB!#3_822!~M&1!#3_05!vR'B!vR/B!sP%!vR0!#3]I5!t6&4!#3]%C!#3]8!}W&!~a05!#3]65!#3]65!#3]65!#3]65!#3]D7f!,E+C28!sO$p+026!#3Z;4!#3Z65!,E+Z!zZ19!zZ-6!zZB4!zZ&5!zZZ3!zZS22!zZJD!}o0C!zC+8!zC'D!zC/D!uC%!zC1!u_/5!u_&6!u_Z4!u_T3!u_JE!};:6!|'&5!};19!uv'E!uv/!z7$5!uv/!}9J9!t4&8!}9&F!}9:!v[&!|=/9!}979!}979!}979!}979!}9E;!}9F<!sO$p+02:!}9<8!}979!#=mZ!y~'7!y~&8!y~Z6!y~T5!#=uH!|\/F!yd+<Q!'kc,29!u'Z7!u'T6!|'JG!{K/G!vw%!{K0!{63:!{6&9!{6&H!ua+=Q1XQ;jO1S<Ig04:CS<JQ!s%1!s_%9kg04;FS<KQ3>!'g%$<LO3Q:HQ!s9%!zo/:!{k&O2O3Q:_!sH9o!sH,v!sH9p!sH+;>!sH9r!sH,T!sH9s!sH+!v;%S<M!$2:'!xg&!v+2!xg+:!xgZ8!xgT7!xgJNQ;k!xg+N!w_%;q!xg>;!xg&:!#6,0>Q<IQ!xW8:Q9kQ!xG=;!xGD;!xGD;!xGD;!xGD;!xG5!#4D$ef0O1Q<Mg04<CS<OQ16!s8$16f1O!'R?$LQ16f2O1f1!#5B$L!xR$lf3f!#6v$!-n0$O3S<P!sz%!sI,2f1!sI%2f0!tI$!ss%3O1!sA$!tR&S<QQ<P!sB&4O1!t$$!sB&g04<a!#dr%3f0n20!$0@&12!s-%0i2y2b!#6E$yi2z2b!,Lt$!,=I$kS<RQ!uM4<QpB112y!s+$z!s+$kS<Sf0!vP$QQ1<Q;j!-qS$<TQ<I!$S:&jO!/Od&!v{%<T!#9p'<IO2O3dO4i2{1HpB212{S<U!#B/&!sz,Q1V!s2%O2dO3Q<IO3S<VQ5uQ1=Q<IQ1=!zU5=!zU&<!#4>%W!zX+@f0!zW9<!zWA=!zW&S<X!zZ==!zZ&S<Y!z]==!z]&S<Z!z`==!z`&S<[!zc==!zc&S<\!yf%]!zi&i2|1b!x=$|f1Q<Tf0O6!vC5<!vC&;!}r1?Q<T!vA9;!vAA<!}rD<!}rD<!}rD<!}rD<!}r5g04=ES<^!#BzF?!v5&>!v5&!#Bw7=!t7&!tE-?!y8+_!s>3!y'&`!s>3!xv&a!s>3!xi&b!s>3!x\&c!#C-=A!#C-EB!sO$p+02@!#C-;>!#C-6?!#C-Tf@Q<^!w4>>!w4&=!zC1AQ!/&''!wE0A!wE%!#E@$!v=0>!#G>6>!#G>6>!#G>6>!#G>6>!#G>;1PfC!#OW,@!w<F!w7%!ve$!w<<=!w<7>!w<MQ<]Q7m!#?^&!#5L,Q3iQ!~}+!vn-@Q<]p!#I+'Q<XQ<YQ<ZQ<[Q<\!um8B!um-?!umF!uh%!u>$O3Q<]!un8<!s?&!uo1=!uo/!s?'!#4I8>!#4I4<_!#470<`!#3}0<a!#3k0<b!#6C$d!#3\+<cO2S<ef1O4!tU&!wC7Q<RQ!#;R0!$?~/!,Z_,!$?q5<f!#;}%gQ1XQ<fO1S<h!#<,%<f!#<,2g!#<,+hO!#<,$!#<$&i!#<$/!s}$!#<$%<f!#<$%hO3S<jg04=_S<kQ1=Q<g!#<,7?!|t%>!}J1B!#C[&!v@%e!#AP,012|Q<UQ<VQ!t#&T!t#8@Q<g!t/$!#=-%l!t'+C!#=-:?!#9k@@!#9kC@!#9kC@!#9kC@!#9kC@!#9k,S<m!v82iQ<j!#@@&h!v88!#5/%@!w91D!#<z;@!v5AA!v5DA!v5DA!v5DA!v5DA!#Gn6012|f3Q<g!#?~,!xy/!uk$!va'f0i2}3Hms!{O$}!{U%Q<If0!,HU%{Q<h!s3,g04>;S<n!#4\%@!/;e-!/uY&}!{v%3teS<oO2S<p!#NU/=!#NUY;!#NUS:!#NUGg04>YS<qQ;nQ<!wz%1!+D{$2;O1f<Q<oO1!$/q'!s=&O2S<rO6!~s&!uX$!s@'3Q!v=+A!v=&3n!v=,3n!v=-sO2S<t!v=0>!v=Z<!v=T;!#pQI!v8%s!v84=Q<sO1Q!u~/t!u~9B!u~'q!u~-q!u~-uO2S<v!u~0?!u~Z=!u~T<!u~Pu!u~+!tZ+O1S<wf>Q<u!y?+<wO2S<x!v8,vQ<w!v1/CQ1c!ur%yO2S<z!ur0@!urZ>!urT=!urPy!ur&;Tf?Q<y!ud+;TO2!ua,zQ;T!ua/DQ1W!ua%{O2S<|!ua0A!uaZ?!uaT>!uaP{!xU-B!xU,}f@Q<{!xU,}!uo/|Q<}O3g04?^S<~p!/f?%!u\%!#9Y4A!#9Y&S=0!#9\8B!#9\'S=1O3S=2!#9b8B!#9b'S=3O3S=4!#9h8B!#9h'S=5O3S=6!#9n8B!#9n'S=7O3S=8Q5!sv:!#9t%S=9Q!uh3=6Q;<Q=7!s?54Q:tQ=5!s?52Q:]Q=3!s?50Q:FQ=1!s?3!ve&gQ<Lg04A<!#Fs/A!$zVx!zk$!$tB=!%>5?;Q4^Q!&iG'!$jp@!{^$GQ1dQ:=!&Hv$=:Q:>O2pB1128f0!,nW+1S=!+]{~1GQ60Q9gO2eQ1GQ2e!s2&!v|~!v|W!&bu$!+M''!v|H:?Q:=!vq'Q!vd~!vd$!&_?%fQ<0Q1@Q<LO2O1O2S=<Q5:!v|&=<Q1gO2eO9!z|~!z|^!&Fh'!v~H=:Q:Y!v~~!v~160Q:F!zd,!s2%!vd~!vdXQ!zdVZ!zd~!zd7:F!zd,=1!zd'=!zd-=!zd~!zdgb!zdSp!zd~!zd5]!zd-]!zd~!zd\h!zdVq!zd~!zd8]!zd-3!zd'>!zd->!zd~!zdgy!zdR;8!zd~!zd5t!zd-t!zd~!zd[!%lc$!zdQ;9!zd~!zd8t!zd-5!zd'?!zd-?!zd~!zdf!%]m'!zdLO!zd~!zd4;<!zd,!s2%!zd~!zdXG!zdVP!zd~!zd7;<!zd-7!zd'@!zd-@!zd~!zdf!']r'!zdL^!zd~!zd45v!zd,!s2%!zd~!zdXV!zdV_!zd~!zd75v!zd-9!zd'A!zd-A!zd,!#uZ0AQ<JQ=8Q;TQ=9O3O3S=BeQ=BQ7m!#wT&F!#lz8B!#ZG+C!#ZG8C!$$&&=DO2S=EO3S=F!#ZJ8C!$$=&=GO2S=HO3S=I!#ZM8C!$$P&=JO2S=KO3S=L!#ZP8C!$$c&=MO2S=NO3S=O!#mI8C!$$v&=PO2S=QO3S=R!#YD'@Q=DQ=GQ=JQ=MQ=PO:S=S!#zE5H!#zE,E!#zE4S=T!#zH3F!sR$p+02DO3Q=RO3S=U!#zK5B!sB&VQ!#zN1C!#zN,S=W!#zQAD!w|,X!w|9E!#_E,YO3S=Z!wy9E!#_E,[O3S=\!wv9E!#_E,]O3S=^!ws9E!#_E,_O3S=`!wp9E!#_E,a!#{k9S=bO2S=cO2S=d!,%f$1!,4g+fF!uY$S=e!#k^%AO!,6U1fF!uS$S=f!sH&@!sH7rO2S=g!#i8$!s>/xO2S=hQ1X!-MD%3QO2S=iO1S=j!$hY-!sZ/yO2Q<}O3S=k!yn$9Q2oQ=R!sh&1}O2S=lQ3>Q1aO5S=m!sK7uO2S=nQ3>Q=DO5S=o!sK63!|n$p!sK$GO5S=q!sK7!|h$r!sK$JO5S=s!sK7!|b$t!sK$MO5S=u!sH,=i!s=$PO5S=vO2S=wO2S=!v6$yO2S=zO2S={!'t7%=!wL,!s3$!v7&f0!s>&B!wB4G!wd$!x'<G!wa$!w^2G!w^$Q=jO3S=|O2S=}O!$-@&|!tV0@!tV1!tT,!t^/S=~!tx5!tY%!t#6<w!sx&!s\-!ul/!sd,S>0!s~/!u:$=!+\V%!sy0;T!sy0!s]-Q<w!s^$S>1!sn+!z7,!sk&7m!sY0!up-!{V,S>!ze$!sm'Q;T!v]%>3O2S>4O2!#xM/AO1!|x%>2Q>4!sA0@!sA+1Q>3Q<x!sD&=jO2!%Lh$Q=hf2O6Q=gf3O6Q=ff4O6Q=ef5O6Q7mQ=kQ={f1!s1$mQ=zg04BIS>5!z-$OQ!|%'Q5vQ=QQ!s>&L!s>,;<Q=N!s>'I!s>,:tQ=K!s>'F!s>-]Q=H!s>'C!s>-FQ=Eg04CXS>!$Tu&B!sE,!%fO~!%fOR!,5YV8N!%`D$>7O!%`>O!%}%'!%l`%dQ6P!#4c$>!-W'-!%`5'!'{L32CO3S>!-=R$!#A`wS>:!%e#~!%e#~!%e#$>7!wa&;Q!'P4m>8!%d|D!'{\62CO4S>!,vp~!tn%=l!%dz$>=!tq$eS>>O7Q>:Q>!&-IwQ:OQ:PQ!zG~!&+owQ:RQ:SQ!wV~!wV'!#ix/E!#K0%>?!wc%!#Nz~!#Nz:!-+3U>!#qg2!#nVD!#5f+!#OhE!-\--:=!#5]%@!s-&AQ:YO!&>E$ZQ>@!#=$$!#P6~!#P6$!tb%>=Q!'?p&>?Q=lO2O2eO=!|^~:fQ:g!|^~2hS>B!u0yiQ:j!|a~!|a,!#ku-H!|a'C!#5F&D!|d~!|dvb!|dIh!|dZ>AQ:p!|N&q!|N~!|N=!''y%>C!|N~!|N-}Q:~!|N~2hS>E!u0x;1Q;2!|N~!|N,!#m_-K!|N'F!|N'G!|N~!|Nvy!|NH!#r@$!|NY;8!{$%;9!|N~!|N=!&p&%>F!|N~!|N,;EQ;F!|N~2hS>H!u0yHQ;I!|N~!|N+!#oI/N!|N'I!|N'J!|N~!|Nu!#w;,!#t&D!|NZO!|N&P!|N~!|N<!&\3&>I!|N~!|N,9QQ9T!|N~2hS>K!|NyWQ;X!|N~!|N+!#q3/Q!|N'L!|N'M!|N~!|Nu!#x},!#ulD!|NZ^!|N&_!|N~!|N<!-]%%Q>L!|N-7mQ=oQ=yQ!#b/+!#je%!#b/3!s>'!#b/2!s>'!#b/2!s>+!#b/$6!#b/&!s>'!#]&xQ!#ah~!#ah2!+%t%uO2O3S>N!#apfuO2S>O!#]%6!#4:~hS>P!wWz!#a[~!#a[-!#f>&Q!#a[oO!#a[D!#6h~!#6h&=n!#aC%R!#6[&SO7Q>PQ>SQ>BQ!#S1~!#S1pQ!#S1TN!#\o]!|\$T!#\o%U!#SG/T!#7#~!#7#5R!#SG/n!#@O'!x2%EQ!#Nm~!#NmpQ!#NmT!x2U>U!#Nm/!wt~!wt;!#Nm,!wt3HQ!#J;~!#J;pQ!#J;T!wtY!#J;,!wt~!wt:!#J;-!wt3KQ!#Ea~!#EapQ!#EaT!wtY!#Ea,!wt~!wt:!#Ea-n!#Ea-qQ=x!#Ea,!$0{%!#Ea3!s>'!#Ea2!s>'!#Ea%6!#Ea&!s>'!#EI~!#EI~!#EI33G!#EI$V!#EIe3GO2S>W!#EI~!#EI9X!#EI~!#EI~!#EI%V!#EI%Y!#EIoW!#EI~!#EIMp!#EI%Z!#EI&[O7Q>XQ>[!#@=~!#@=tY!#@=TV!#EI\!|\%\!#EI%]!#@S/\!#6g~!#6g5Z!#@S/p!#;]'!x2%!#@S~!#@SrY!#@ST!x2U>]!#@S/!wt~!wt:!#@S-!wt3!#@S~!#@SrY!#@ST!wtY!#@S,!wt~!wt:!#@S-p!#@S-sQ=w!#@S,!$J'%!#@S3!s>'!#@S%6!#@S&!s>'!#@;~!#@;~!#@;4J!#@;$^!#@;fJO2S>_!#@;~!#@;9`!#@;~!#@;~!#@;%^!#@;%a!#@;o_!#@;~!#@;Mr!#@;%b!#@;&cO7Q>`Q>c!#;/~!#;/ta!#;/T^!#@;]!|\$!+#U$S>e!#;E/d!#6O~!#6O5b!#;E/r!#;E'!x2%!#;E~!#;Era!#;ET!x2U>e!#;E/!wt~!wt:!#;E-r!#;E-uQ=v!#;E,!$]}%!#;E&6!#;E&!s>'!#;,~!#;,~!#;,4M!#;,$f!#;,fMO2S>g!#;,~!#;,9!'Sm~!'Sm~!'Sm%>f!#;,%i!#;,og!#;,~!#;,M!'po%>j!#;,&kO7Q>hQ>k!#5y~!#5yti!#5yTf!#;,]!|\$l!x2%!#64-l!#64~!#645j!#64/t!#;&'6!#6'&!$lk%!#5k~!#5k~!#5k5Q!#5k$m!#5kfQO2S>n!#5k~!#5k7!#5h~!#5h~!#5h%mQ9x!0;l$!#5ekn!#5e~!#5eMiQ6g!tV&eO7!'=h0Q=SeQ7mQ=TQ=d!%#T$f@f1g04Dff1Q!1~F%!2#@<!2#2'3zQ!1~[-Q3}Q4vf0O5O2i2~2H!-Fl$~i302r0pB0130!tF$UQ=cg04F2!%[h-!%$B,!$og%Rp!04\%2>f0Q1=Q=Wg04GOS>oQ=aQ=`Q;Tf1Q>oQ=_Q=^Q;>!s4&]Q=\Q:v!s4&[Q=ZQ:_!s4&YQ=XQ:H!s4%<Lp!%$M%f1!u-$!s$+!u0$!'C[%S>pO;!u/$VQ=bf0Q>p!vi'i312AGpB2131i323Q!0+G$32i332Q2!s2$3i343Q1!}=$34i352Q!s2%5i362Q8!s2$6!sv%!x3$!%r8%i374__r!x_$3!z=%}i384Hin!tg$38!,4=$n211100001012!s/$0!&Al${i393Hf!wL$39!sSE:3HR'!sS$:!sSE;2!sR&;!sR'0!sR-!sU%i3<1!zb$3<i3=4Hsok!s4$=i3>3Hf!{7$3>i3?3Hv!s3%?i3@5Hpins!s5$@i3A4Hsc!vs%Ai3B3Hs!v/%Bi3C3C7!w%%!'I\$O!&r<Ic!&hE%b!&4E=!-7s$!&3m/1c!&r96c!&/~51c!&r96c!&/~51c!&r9De!&,1D!-L_$ep!-y=$!&r69b!&r66c!&P>Vei3D3Z88!xn$Di3E3Z96!s3$E!x{+0!yO;F3Z8!~k%F!yP7!sS1G3Z7!tE$3G!sSEH3Z64!sS$H!sSEI3Z5!u&%I!sSEJ3Z4!ud%J!sSEK3Z4!uW%K!sSEL3Z3!uW%L!sSEM3Z2!uW%M!sSEN3Z1!uW%N!sSEO2Z!uV%O!sREP2Z!uU%P!sR?!#4p$Q6Mmap_W!}\$Qi3R!s6%P!s6$Ri3S!s6%S!s6$Si3T!s6%Z!s6$Ti3U!s6%f!s6$Ui3V5Mout!~`%Vi3W3Mfr!s3$Wi3X3Mz!#3=$Xi3Y4Mout!s4$Yi3Z4Minp!s4$Zi3[4Mwin!s4$[i3\6Mcode!s`%\i3]5Mwor!#4W$]i3^5Mle!#4=%^i3_3M!#4/%_i3`4Mrod!s4$`i3a3HM!#4W$ai3b3CS!#5%$bi3c5Csp47!s5$ci3d3CP!v0%di3e3CI!s3%ei3f3CI!v:%fi3g3CS!s@%gi3h3CS!s@%hi3i3CSI!s3$ii3j3CZ!sM%ji3k3CZO!s3$ki3l3CZ!sM%li3m3CZ!w,%mi3n3Cf!sZ%ni3o3Cf!t%%oi3p3Cf!sZ%pi3q3Cf!sZ%qpB212Ni3r3Co!s`%ri3s3Co!s`%si3t3Co!s`%ti3u3Co!s`%ui3v3Co!x@%vi3w7Cnofas!wb%wi3x6Chook!w$%x!t6$T!s+$!+%g$V!s+$!t4$2Q!s+$R!s+$!t+$2Zi3y4Cre!st%!0L}%!s+$Xi3z2G!|i%zi3{2G1!s2${i3|3G1!s?%|i3}3G1!s@%}i3~3G1!{B%~i403HWNpB01!~+%2Yi412HM!s8$1i424!0N?&42i434!0N>&43i441!sM%!/bG$!,9Q$wi451c!s=$5i461s!s1$6o").
Qed.
End UwEnter.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bZ_cbytes : forall a so n,
  (forall i, so <= i < so + Z.of_nat n -> 0 <= arr_get a i < 256) ->
  ZChkAdl.bZ (cbytes (arr_get a) so n) = arr_slice a so (Z.of_nat n).
Proof.
  intros a so n. unfold arr_slice. rewrite Nat2Z.id. revert so. induction n as [|n IH]; intros so Hr; [reflexivity|].
  cbn [cbytes arr_slice_nat ZChkAdl.bZ map]. unfold ZChkAdl.bZ in IH. f_equal.
  - rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn. pose proof (Hr so ltac:(lia)). lia.
  - apply IH. intros i Hi. apply Hr. lia.
Qed.

Section Call.
  Variable v : icv.
  (* [comment removed for export] *)
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis LOOP : loop_stmt.
  Hypothesis HD0 : cv_hd v = 0.   (* E13 (      ): no gz_header; with one the loop is harm's *)   (* [comment removed for export] *)
  (* E9p (      ): the model facts over pinvc / the padded view, named (       , E9p model part) *)
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis PADOBL : InflatePadOk.padobl_stmt.   (*        PAD_OBLIV: the loop over the pad pd *)
  Hypothesis RCC : rcc_stmt.
  (* E9z (      ): the windowBits 0 facts, named (       , E9z model part) *)
  Hypothesis ASKWB : askwb_stmt.
  Hypothesis CRC : crc32_run6pj ROM.   (* E12 (      ): crc32, the gzip check *)

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation TOT0 := (cv_TOT0 v).

  (* [comment removed for export] *)
  Lemma call_loop : forall s (c : icall) M,
    CMEM v s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = NI - IPAD -> ic_avail_out c = NO -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    LX v (W1Mp s c) -> pinvc NI NO WN TOT0 (W1Mp s c) ->
    let '(stop, w') := inf_loop ivar_16 (cv_flush v) (W1Mp s c) in
    exists R2 M2,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R2 (Z_to_bv 64 (stop_pc stop)) M2 s6p_rom)
      /\ loop_post v (W1Mp s c) stop (lfix stop w') R2 M2   (* zlib 1.4 (                 ): the machine's record *)
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put (w_r w')) ->
            M2 x = M x).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 HX HP.
    destruct (pro_run v C s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11) as (R1 & M1 & Hms1 & HM1 & HRC1 & HF1 & HV1 & G26 & AG1 & Gr1).
    assert (HE1 : ENTRY v (W1Mp s c) R1 M1).
    { split; [exact HM1|]. split; [exact HRC1|]. split; [exact HX|]. split; [exact HF1|]. split; [exact HV1|]. intros _; exact G26. }
    pose proof (LOOP v (W1Mp s c) R1 M1 C HD0 HE1 HP) as L.
    destruct (inf_loop ivar_16 (cv_flush v) (W1Mp s c)) as [stop w'].
    destruct L as (R2 & M2 & Hms2 & HLP & HMF).
    exists R2, M2. split.
    { eapply msteps_trans; [exact Hms1|]. change (w_s (W1Mp s c)) with (s_entryM s) in Hms2. exact Hms2. }
    split; [exact HLP|].
    destruct HMF as (_ & Hg2 & HE2). split; [intros x Hx; apply Hg2, Gr1, Hx|].
    intros x N1 N2 N3 N4. pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (HE2 x); [| lia | exact N2 | exact N3 | change (ir_put (w_r (W1Mp s c))) with (ic_next_out c); rewrite Hno; lia].
    apply AG1. intros [Hin|[Hin|Hin]]; [cbn in Hin; lia | cbn in Hin; lia | exact Hin].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition ckA (s : inflate_state) (c : icall) (r : iregs) : Z :=   (* E12 (      ): the model's UPDATE_CHECK (crc32 if flags <> 0); was adler32 only *)
    UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)).
  (* [comment removed for export] *)
  Definition sL (s : inflate_state) (c : icall) (r : iregs) : inflate_state :=
    if noupd s r then sT s r else iset_check (sT s r) (ckA s c r).
  Definition cL (s : inflate_state) (c : icall) (r : iregs) : icall :=
    icset_data_type (if noupd s r then cT v c r else icset_adler (cT v c r) (ckA s c r)) (dtv (sL s c r)).

  Lemma sL_fields : forall s c r,
    is_bits (sL s c r) = is_bits s /\ is_last (sL s c r) = is_last s /\ is_mode (sL s c r) = is_mode s
    /\ is_wrap (sL s c r) = is_wrap s /\ is_wbits (sL s c r) = is_wbits s /\ is_flags (sL s c r) = is_flags s
    /\ is_havedict (sL s c r) = is_havedict s /\ is_window (sL s c r) = is_window s /\ is_window_blk (sL s c r) = is_window_blk s
    /\ is_wsize (sL s c r) = is_wsize s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; repeat split; reflexivity. Qed.
  Lemma sL_fields2 : forall s c r,
    is_whave (sL s c r) = is_whave s /\ is_wnext (sL s c r) = is_wnext s /\ is_lens (sL s c r) = is_lens s
    /\ is_work (sL s c r) = is_work s /\ is_codes (sL s c r) = is_codes s /\ is_hold (sL s c r) = is_hold s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; repeat split; reflexivity. Qed.

  Lemma cL_fields : forall s c r,
    ic_next_out (cL s c r) = ic_next_out c /\ ic_input (cL s c r) = ic_input c /\ ic_msg (cL s c r) = ic_msg c
    /\ ic_next_in (cL s c r) = ic_next_in c /\ ic_avail_in (cL s c r) = ic_avail_in c /\ ic_avail_out (cL s c r) = ic_avail_out c
    /\ ic_outbuf (cL s c r) = ic_outbuf c.
  Proof. intros s c r. unfold cL, cT. destruct (noupd s r); destruct c; repeat split; reflexivity. Qed.

  Lemma CMEM_of_LMEM' : forall s c r M, LMEM v (mkW s c r) M -> ir_put r = ic_next_out c -> CMEM v s c M.
  Proof. intros s c r M HM Hp. destruct HM. cbn [w_s w_c w_r] in *. rewrite Hp in *. constructor; assumption. Qed.

  (* [comment removed for export] *)
  Lemma uw_s1_iset_total : forall s m, uw_s1 (iset_total s m) = iset_total (uw_s1 s) m.
  Proof. intros s m. unfold uw_s1. destruct s. cbn. destruct (_ =? 0); reflexivity. Qed.
  Lemma uw_s1_iset_check : forall s m, uw_s1 (iset_check s m) = iset_check (uw_s1 s) m.
  Proof. intros s m. unfold uw_s1. destruct s. cbn. destruct (_ =? 0); reflexivity. Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma uwc_big_total : forall s1 (wb : arr) m ws,
    iset_whave (iset_wnext (iset_window (iset_total s1 m) wb) 0) ws = iset_total (iset_whave (iset_wnext (iset_window s1 wb) 0) ws) m.
  Proof. intros s1 wb m ws. destruct s1; reflexivity. Qed.
  Lemma uwc_big_check : forall s1 (wb : arr) m ws,
    iset_whave (iset_wnext (iset_window (iset_check s1 m) wb) 0) ws = iset_check (iset_whave (iset_wnext (iset_window s1 wb) 0) ws) m.
  Proof. intros s1 wb m ws. destruct s1; reflexivity. Qed.
  Lemma uwc_big_fields : forall s1 (wb : arr) ws,
    let s2 := iset_whave (iset_wnext (iset_window s1 wb) 0) ws in
    is_bits s2 = is_bits s1 /\ is_hold s2 = is_hold s1 /\ is_mode s2 = is_mode s1 /\ is_last s2 = is_last s1
    /\ is_wrap s2 = is_wrap s1 /\ is_wbits s2 = is_wbits s1 /\ is_flags s2 = is_flags s1 /\ is_havedict s2 = is_havedict s1
    /\ is_total s2 = is_total s1 /\ is_check s2 = is_check s1 /\ is_window_blk s2 = is_window_blk s1.
  Proof. intros s1 wb ws. destruct s1; repeat split; reflexivity. Qed.
  Lemma uw_s1_fields : forall s,
    let s2 := uw_s1 s in
    is_bits s2 = is_bits s /\ is_hold s2 = is_hold s /\ is_mode s2 = is_mode s /\ is_last s2 = is_last s
    /\ is_wrap s2 = is_wrap s /\ is_wbits s2 = is_wbits s /\ is_flags s2 = is_flags s /\ is_havedict s2 = is_havedict s
    /\ is_total s2 = is_total s /\ is_check s2 = is_check s /\ is_window_blk s2 = is_window_blk s.
  Proof. intros s. unfold uw_s1. destruct (is_wsize s =? 0); destruct s; repeat split; reflexivity. Qed.
  Lemma uwc_iset_total : forall s src e copy m, uwc (iset_total s m) src e copy = iset_total (uwc s src e copy) m.
  Proof.
    intros s src e copy m. unfold uwc, uw_dist. cbv zeta. rewrite uw_s1_iset_total.
    replace (uw_ws (iset_total s m)) with (uw_ws s) by (destruct s; reflexivity).
    generalize (uw_s1 s); intros s1. generalize (uw_ws s); intros ws.
    replace (is_wnext (iset_total s1 m)) with (is_wnext s1) by (destruct s1; reflexivity).
    replace (is_whave (iset_total s1 m)) with (is_whave s1) by (destruct s1; reflexivity).
    replace (is_window (iset_total s1 m)) with (is_window s1) by (destruct s1; reflexivity).
    destruct (ws <=? copy); [apply uwc_big_total|].
    set (dist := if copy <? ws - is_wnext s1 then copy else ws - is_wnext s1).
    replace (is_window (iset_window (iset_total s1 m) (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist)))
      with (is_window (iset_window s1 (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist))) by (destruct s1; reflexivity).
    destruct (negb _); [destruct s1; reflexivity|].
    destruct (is_whave s1 <? ws); destruct s1; reflexivity.
  Qed.
  Lemma uwc_iset_check : forall s src e copy m, uwc (iset_check s m) src e copy = iset_check (uwc s src e copy) m.
  Proof.
    intros s src e copy m. unfold uwc, uw_dist. cbv zeta. rewrite uw_s1_iset_check.
    replace (uw_ws (iset_check s m)) with (uw_ws s) by (destruct s; reflexivity).
    generalize (uw_s1 s); intros s1. generalize (uw_ws s); intros ws.
    replace (is_wnext (iset_check s1 m)) with (is_wnext s1) by (destruct s1; reflexivity).
    replace (is_whave (iset_check s1 m)) with (is_whave s1) by (destruct s1; reflexivity).
    replace (is_window (iset_check s1 m)) with (is_window s1) by (destruct s1; reflexivity).
    destruct (ws <=? copy); [apply uwc_big_check|].
    set (dist := if copy <? ws - is_wnext s1 then copy else ws - is_wnext s1).
    replace (is_window (iset_window (iset_check s1 m) (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist)))
      with (is_window (iset_window s1 (arr_blit (is_window s1) (is_wnext s1) src (e - copy) dist))) by (destruct s1; reflexivity).
    destruct (negb _); [destruct s1; reflexivity|].
    destruct (is_whave s1 <? ws); destruct s1; reflexivity.
  Qed.
  (* [comment removed for export] *)
  Lemma uwc_fields : forall s src e copy,
    let s2 := uwc s src e copy in
    is_bits s2 = is_bits s /\ is_hold s2 = is_hold s /\ is_mode s2 = is_mode s /\ is_last s2 = is_last s
    /\ is_wrap s2 = is_wrap s /\ is_wbits s2 = is_wbits s /\ is_flags s2 = is_flags s /\ is_havedict s2 = is_havedict s
    /\ is_total s2 = is_total s /\ is_check s2 = is_check s /\ is_window_blk s2 = is_window_blk s.
  Proof.
    intros s src e copy. cbv zeta. unfold uwc. cbv zeta.
    destruct (uw_ws s <=? copy).
    { pose proof (uwc_big_fields (uw_s1 s) (arr_blit (is_window (uw_s1 s)) 0 src (e - uw_ws s) (uw_ws s)) (uw_ws s)) as B. cbv zeta in B.
      pose proof (uw_s1_fields s) as A. cbv zeta in A.
      destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
      destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
      rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11. repeat split; assumption. }
    destruct (negb _); [| destruct (is_whave (uw_s1 s) <? uw_ws s)]; unfold uw_s1; destruct (is_wsize s =? 0); destruct s; repeat split; reflexivity.
  Qed.
  Lemma sL_uwc : forall s c r src e copy,
    sL (uwc s src e copy) c r = uwc (sL s c r) src e copy /\ cL (uwc s src e copy) c r = cL s c r.
  Proof.
    intros s c r src e copy.
    pose proof (uwc_fields s src e copy) as U. cbv zeta in U. destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (EsT : sT (uwc s src e copy) r = uwc (sT s r) src e copy) by (unfold sT; rewrite U9, uwc_iset_total; reflexivity).
    assert (Eck : ckA (uwc s src e copy) c r = ckA s c r) by (unfold ckA, UPDATE_CHECK_bytes; rewrite U10, U7; reflexivity).
    assert (Enu : noupd (uwc s src e copy) r = noupd s r) by (unfold noupd; rewrite U5; reflexivity).
    assert (EsL : sL (uwc s src e copy) c r = uwc (sL s c r) src e copy).
    { unfold sL. rewrite EsT, Eck, Enu. destruct (noupd s r); [reflexivity | symmetry; apply uwc_iset_check]. }
    split; [exact EsL|].
    unfold cL. rewrite EsL, Eck, Enu.
    pose proof (uwc_fields (sL s c r) src e copy) as W. cbv zeta in W. destruct W as (W1 & W2 & W3 & W4 & _).
    unfold dtv. rewrite W1, W3, W4. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Definition CCUR (cf : icall) : Prop :=
    0 <= ic_next_in cf /\ 0 <= ic_avail_in cf /\ ic_next_in cf + ic_avail_in cf = NI
    /\ 0 <= ic_next_out cf /\ 0 <= ic_avail_out cf /\ ic_next_out cf + ic_avail_out cf = NO
    /\ (forall i, 0 <= i < ic_next_out cf -> 0 <= arr_get (ic_outbuf cf) i < 256).
  Lemma CCUR_cLR : forall s c r, CINV NI NO c -> RINV NI NO r -> CCUR (cL (sR s r) (cR c r) r).
  Proof.
    intros s c r HC HR. pose proof (cL_fields (sR s r) (cR c r) r) as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    pose proof (cR_fields c r) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    unfold CCUR. rewrite L1, L4, L5, L6, L7, F1, F2, F3, F4, F6. unfold CINV, RINV in *.
    destruct HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Cob & _).
    repeat match goal with |- _ /\ _ => split end; try lia. intros i Hi. apply Cob. lia.
  Qed.

  (* E9p (      ): the leave's pieces on the padded record are the unpadded ones, with the icall padded back (the leave
     never reads the input or next_in / in beyond what cpad / rpad shift) *)
  Lemma W1Mp_wpad : forall s c, W1Mp s (cpad c) = wpad (W1M s c).
  Proof. reflexivity. Qed.
  Lemma sR_rpad : forall s r, sR s (rpad r) = sR s r.
  Proof. reflexivity. Qed.
  Lemma cR_pad : forall c r, cR (cpad c) (rpad r) = cpad (cR c r).
  Proof. intros c r. destruct c; reflexivity. Qed.
  Lemma sL_pad : forall s c r, sL s (cpad c) (rpad r) = sL s c r.
  Proof. reflexivity. Qed.
  Lemma cL_pad : forall s c r, cL s (cpad c) (rpad r) = cpad (cL s c r).
  Proof. intros s c r. unfold cL. rewrite sL_pad. change (noupd s (rpad r)) with (noupd s r). destruct c. destruct (noupd s r); reflexivity. Qed.
  Lemma retv_rpad : forall fl r, retv v fl (rpad r) = retv v fl r.
  Proof. reflexivity. Qed.
  (*        PAD_OBLIV: the same with the pad pd over the 4 bytes (InflatePadObliv.cpad pd): the leave reads no input *)
  Lemma cR_padq : forall pd c r, cR (InflatePadObliv.cpad pd (cpad c)) (rpad r) = InflatePadObliv.cpad pd (cpad (cR c r)).
  Proof. intros pd c r. destruct c; reflexivity. Qed.
  Lemma sL_padq : forall pd s c r, sL s (InflatePadObliv.cpad pd (cpad c)) (rpad r) = sL s c r.
  Proof. reflexivity. Qed.
  Lemma cL_padq : forall pd s c r, cL s (InflatePadObliv.cpad pd (cpad c)) (rpad r) = InflatePadObliv.cpad pd (cpad (cL s c r)).
  Proof.
    intros pd s c r. unfold cL. rewrite sL_padq. change (noupd s (rpad r)) with (noupd s r). destruct c.
    destruct (noupd s r); reflexivity.
  Qed.
  Lemma zret_cunpadq : forall pd c rc, zret_of_icall (cunpad (InflatePadObliv.cpad pd (cpad c))) rc = zret_of_icall c rc.
  Proof. intros pd c rc. destruct c. unfold zret_of_icall, cunpad, cpad, InflatePadObliv.cpad. cbn. f_equal. lia. Qed.

(* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma iset_total_facts : forall s m,
    is_wrap (iset_total s m) = is_wrap s /\ is_flags (iset_total s m) = is_flags s /\ is_check (iset_total s m) = is_check s
    /\ is_bits (iset_total s m) = is_bits s /\ is_last (iset_total s m) = is_last s /\ is_mode (iset_total s m) = is_mode s.
  Proof. intros s m. destruct s; repeat split; reflexivity. Qed.

  Lemma leave_tail_eq : forall flush s (c : icall) r,
    ic_avail_in c = ir_have r -> ic_avail_out c = ir_left r -> ic_next_out c = ir_put r -> ir_in r = NI - IPAD ->
    0 <= ir_out r - ir_left r < 2 ^ 32 ->   (* E12 (      ): any wrap / flags: the update is UPDATE_CHECK on both sides *)
    leave_tail flush s c r = (sL s c r, zret_of_icall (cL s c r) (retv v flush r)).
  Proof.
    intros flush s c r Hai Hao Hno Hin Bout.
    pose proof (iset_total_facts s (wrap64 (is_total s + (ir_out r - ir_left r)))) as (T1 & T2 & T3 & T4 & T5 & T6).
    pose proof (icset_total_in_facts c (wrap64 (ic_total_in c + wrap32 (cv_NI v - IPAD - ir_have r)))) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    pose proof (icset_total_out_facts (icset_total_in c (wrap64 (ic_total_in c + wrap32 (cv_NI v - IPAD - ir_have r)))) (wrap64 (ic_total_out c + (ir_out r - ir_left r)))) as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11).
    unfold leave_tail. rewrite Hai, Hao, Hin. rewrite (wrap32_id (ir_out r - ir_left r)) by lia. cbv zeta. rewrite I7. rewrite T1.
    unfold cL; unfold sL; unfold noupd, sT, cT, ckA, retv, dtv.
    destruct (Z.land (is_wrap s) 4 =? 0); cbn [negb andb]; rewrite ?orb_true_r, ?orb_false_r; cbn [andb].
    - reflexivity.
    - destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0]; cbn [negb].
      + reflexivity.
      + unfold UPDATE_CHECK_bytes. rewrite T2. rewrite T3, O6, I6, O3, I3, Hno. reflexivity.
  Qed.

  Lemma srng_win : forall s, SRNGq s ->
    0 <= is_wsize s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32 /\ 0 <= is_wnext s < 2 ^ 32
    /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
    /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).
  Proof.
    intros s H. unfold SRNGq in H.
    destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hws & Hwh & Hwn & H).
    do 14 (destruct H as [_ H]). destruct H as (_ & A & B).
    repeat split; try lia; intros; try apply A; try apply B; assumption.
  Qed.


  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma LVCK : forall w w',
    pinvc NI NO WN TOT0 w -> inf_loop ivar_16 (cv_flush v) w = (SLeave, w') ->
    ir_out (w_r w') <> ir_left (w_r w') -> Z.land (is_wrap (w_s w')) 4 <> 0 -> is_flags (w_s w') = 0 ->
    ck_adl (is_check (w_s w')).
  Proof.
    intros w w' PI E. pose proof PI as ((NI32 & NO32) & _).
    exact (inf_loop_leave ivar_16 (cv_flush v) NI NO WN TOT0 NI32 NO32 DISPATCH w w' PI E).
  Qed.

  (* [comment removed for export] *)
  Lemma needv_tail : forall s c r, needv v (sL (sR s r) (cR c r) r) r = needv v s r.
  Proof.
    intros s c r. pose proof (sL_fields (sR s r) (cR c r) r) as (_ & _ & Fm & _ & _ & _ & _ & _ & _ & Fws).
    pose proof (sR_fields s r) as (_ & _ & Y3 & _ & _ & _ & _ & _ & _ & _ & Y11 & _).
    unfold needv. rewrite Fm, Fws, Y3, Y11. reflexivity.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_tail : forall s c r R M,
    LMEM v (mkW s c r) M -> LREG_leave v (mkW s c r) R -> RINV NI NO r -> CINV NI NO c ->
    ir_in r = NI -> (is_wrap s = 5 \/ is_wrap s = 1 \/ is_wrap s = 0 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) -> (is_wrap s = 5 -> is_flags s = 0 \/ ir_out r = ir_left r) ->
    HEAD <= is_mode s <= MEM -> 0 <= ir_bits r < 64 -> - 2 ^ 31 <= is_last s < 2 ^ 31 ->
    0 <= is_total s < 2 ^ 64 -> 0 <= is_check s < 2 ^ 64 -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    (is_wsize s = 0 \/ is_wsize s = WN) ->
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_leave) M s6p_rom)
                     (mkst R' (Z_to_bv 64 (if needv v s r then pc6p_uw else pc6p_ret)) M' s6p_rom)
      /\ LMEM v (mkW (sL (sR s r) (cR c r) r) (cL (sR s r) (cR c r) r) r) M'
      /\ getr R' 2 = zw (cv_sp v - 224) /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4 /\ getr R' 8 = zw (cv_S v)
      /\ (needv v s r = true ->
            getr R' 10 = zw (cv_ZP v) /\ getr R' 11 = zw (cv_P0 v + ir_put r) /\ getr R' 12 = zw (ir_out r - ir_left r)
            /\ getr R' 1 = zw pc6p_uw_ret /\ getr R' 19 = zw (ir_left r)
            /\ getr R' 9 = zw (ir_ret r) /\ getr R' 18 = zw (ir_have r) /\ getr R' 21 = zw (NI - IPAD) /\ getr R' 25 = zw (ir_out r)
            /\ getr R' 20 = zw (ir_out r - ir_left r))
      /\ (needv v s r = false -> getr R' 21 = zw (retv v (cv_flush v) r))
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> M' x = M x).
  Proof.
    intros s c r R M HM HR RI CI Hin Hw Hf Hmode Hbits Hlast Htot Hck Hret Hflr Hws.
    pose proof (pins_of_leave _ _ _ _ _ HR) as (P2 & P25 & P10 & P11 & P9 & P18 & P1 & P22 & P23 & P26 & P8 & P3 & P4).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_P0 _ C) as CP0.
    pose proof RI as RI0. open_rinv RI. pose proof CI as CI0. open_cinv CI.
    assert (Hput : 0 <= ir_put r <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    pose proof (sR_fields s r) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields c r) as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
    pose proof (sT_fields (sR s r) r) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11).
    pose proof (cT_fields v (cR c r) r) as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    rewrite <- (needv_tail s c r).
    (* [comment removed for export] *)
    let Tw := type of Hw in change (@id Prop Tw) in Hw.   (* E12: the 7 wraps, hidden from lia *)
    destruct (lv_T1 v C s c r R M HM HR RI0 CI0 Hin Hw Hf Htot Hck Hret Hflr)
      as (R1 & Hms1 & HM1 & Hfr1 & Q20 & Q24 & Q19 & Q2 & Q8 & Q9 & Q18 & Q25 & Q23 & Q3 & Q4 & Qz & Qnz).
    set (s1 := sT (sR s r) r) in *. set (c1 := cT v (cR c r) r) in *.
    assert (Enu : noupd (sR s r) r = noupd s r) by (unfold noupd; rewrite Y5; reflexivity).
    destruct (Bool.bool_dec (noupd s r) true) as [E0|E0]; [| apply not_true_is_false in E0]; rewrite E0 in Hms1.
    - (* [comment removed for export] *)
      destruct (Qz E0) as (Q10 & Q11 & Q1).
      assert (Esl : sL (sR s r) (cR c r) r = s1) by (unfold sL; rewrite Enu, E0; reflexivity).
      assert (Ecl : cL (sR s r) (cR c r) r = icset_data_type c1 (dtv s1)) by (unfold cL; rewrite Enu, E0, Esl; reflexivity).
      rewrite Esl, Ecl.
      destruct (lv_T3 v C s1 c1 r R1 (MT1 v s c r M) HM1 RI0 ltac:(subst c1; rewrite K1; exact X3)
                  ltac:(subst s1; rewrite T1, Y1; exact Hbits) ltac:(subst s1; rewrite T4, Y4; exact Hlast) ltac:(subst s1; rewrite T3, Y3; exact Hmode)
                  ltac:(subst s1; rewrite T9, Y11; exact Hws)
                  Q2 Q25 Q10 Q11 Q1 ltac:(subst s1; rewrite T1, Y1; exact Q23) Q18 Q19 Q24)
        as (R2 & bs & Hms2 & Hbl & Ebs & Q2' & Hfr2 & QT & QF).
      pose proof (LMEM_store_dt v C s1 c1 r (MT1 v s c r M) (dtv s1) bs HM1 Hput Hbl Ebs) as HM2.
      assert (FT : forall x : word, ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
                   wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs x = M x).
      { intros x N2 N3. pose proof (u64_range x). rewrite wbytes_inside; [apply (MT1_other v C); assumption | lia | rewrite Hbl; cbn; lia | rewrite Hbl; cbn; lia]. }
      destruct (needv v s1 r) eqn:EN.
      + (* [comment removed for export] *)
        destruct (QT eq_refl) as (C10 & C11 & C12 & C1 & C18).
        exists R2, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HM2|].
        split; [exact Q2'|]. split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split.
        { intros _. split; [exact C10|]. split; [exact C11|]. split; [exact C12|]. split; [exact C1|]. split; [exact C18|].
          split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
          split; [rewrite (Hfr2 (21%bv : reg) eq_refl); exact Q20|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
          rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19. }
        split; [intros X; discriminate X|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
      + (* [comment removed for export] *)
        destruct (QF eq_refl) as (C11 & C1 & C18).
        destruct (lv_ret v C r R2 (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs) RI0 Hret Q2' C11
                    ltac:(rewrite (Hfr2 (21%bv : reg) eq_refl); exact Q20) ltac:(rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9)
                    ltac:(rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24) C1 ltac:(rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8))
          as (R3 & Hms3 & A20 & A2 & Hfr3).
        exists R3, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
        split; [exact HM2|].
        split; [exact A2|]. split; [rewrite (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A20|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
    - (* [comment removed for export] *)
      assert (Eo0 : ir_out r - ir_left r <> 0).
      { unfold noupd in E0. apply Bool.orb_false_iff in E0. destruct E0 as [E0a _]. apply Z.eqb_neq in E0a. exact E0a. }
      (* E12: the check update runs when wrap & 4 (wrap 5 / 6 / 7): adler32 if flags = 0, crc32 if flags <> 0 (gzip) *)
      destruct (Qnz E0) as (Q10 & Q11 & Q12 & Q1 & Q21).
      assert (Esl : sL (sR s r) (cR c r) r = iset_check s1 (ckA (sR s r) (cR c r) r)) by (unfold sL; rewrite Enu, E0; reflexivity).
      assert (Ecl : cL (sR s r) (cR c r) r = icset_data_type (icset_adler c1 (ckA (sR s r) (cR c r) r)) (dtv (sL (sR s r) (cR c r) r)))
        by (unfold cL; rewrite Enu, E0; reflexivity).
      set (n := Z.to_nat (ir_out r - ir_left r)).
      assert (Hn : Z.of_nat n = ir_out r - ir_left r) by (subst n; apply Z2Nat.id; clear - Hout; lia).
      set (d := cbytes (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n).
      assert (Hlen : length d = n) by (subst d; apply cbytes_length).
      pose proof HM1 as HM1'. open_lmem HM1'. unfold mapped in *.
      assert (Eob : ic_outbuf c1 = ic_outbuf c) by (subst c1; rewrite K7; exact X6).
      rewrite Eob in Mout.
      pose proof (cells_rdn_bytes DPImg.psegs (MT1 v s c r M) (cv_P0 v) (ir_put r) (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n Mout
                    ltac:(clear - Hout; lia) ltac:(rewrite Hn; clear - Hout; lia) ltac:(clear - CP0; lia) ltac:(clear - CP0 Hput; lia)) as Hrdn.
      fold d in Hrdn. rewrite <- Hlen in Hrdn.
      assert (HNO : 0 < NO) by (clear - Eo0 Hout Hput; lia).
      pose proof (ic_d_fP _ C HNO) as CfP.
      assert (CALL : exists R2 M2,
          msteps DPImg.psegs (mkst R1 (Z_to_bv 64 (if is_flags s =? 0 then A6P_ADLER32 else A6P_CRC32)) (MT1 v s c r M) s6p_rom)
                          (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1c00))) M2 s6p_rom)
          /\ getr R2 10 = zw (ckA (sR s r) (cR c r) r) /\ getr R2 2 = zw (cv_sp v - 224)
          /\ (forall rg : reg, reg_in rg c_clob = false -> getr R2 rg = getr R1 rg)
          /\ agree_out [(cv_sp v - 224 - CRC_FR6pJ, CRC_FR6pJ)] (MT1 v s c r M) M2
          /\ (forall x, MT1 v s c r M x <> None -> M2 x <> None)
          /\ 0 <= ckA (sR s r) (cR c r) r < 2 ^ 64).
      { destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
        - (* adler32, returning to +0x1c04 *)
          rewrite Hf0 in Q1 |- *.
          assert (EckA : ckA (sR s r) (cR c r) r = iadler32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, Hf0; reflexivity).
          destruct (ADLER (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1c00))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold ADLER_FR6p, IMG6P_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold ADLER_FR6p in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, ADLER_FR6p, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
          { apply ROMok. exact Mrod. }
          { apply ret_ok_lit; [lia | reflexivity]. }
          { exact Q1. }
          { exact Q2. }
          { exact Q10. }
          { change (reg_get R1 11) with (getr R1 11). rewrite Q11. reflexivity. }
          { change (reg_get R1 12) with (getr R1 12). rewrite Q12, Hlen, Hn. reflexivity. }
          assert (EA : iadler32_upd (is_check s) (ZChkAdl.bZ d) = ckA (sR s r) (cR c r) r).
          { rewrite EckA. subst d.
            rewrite bZ_cbytes; [rewrite Hn; reflexivity|]. intros i Hi. apply Coutb. rewrite Hn in Hi. clear - Hi Hout Hput. lia. }
          rewrite EA in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
          exists R2, M2. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|]. split; [exact Hfr2|].
          split; [eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold CRC_FR6pJ, ADLER_FR6p in *; cbn in Hx |- *; clear - Hx; lia|].
          split; [exact Hg2|]. rewrite EckA. apply iadler32_upd_range.
        - (* crc32, returning to +0x1bfc, then `j +0x1c04` *)
          rewrite (proj2 (Z.eqb_neq _ _) Hfn) in Q1 |- *.
          assert (EckC : ckA (sR s r) (cR c r) r = icrc32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, (proj2 (Z.eqb_neq _ _) Hfn); reflexivity).
          destruct (CRC (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1bf8))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold CRC_FR6pJ, IMG6P_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
          { apply ROMok. exact Mrod. }
          { apply ret_ok_lit; [lia | reflexivity]. }
          { exact Q1. }
          { exact Q2. }
          { exact Q10. }
          { change (reg_get R1 11) with (getr R1 11). rewrite Q11. reflexivity. }
          { change (reg_get R1 12) with (getr R1 12). rewrite Q12, Hlen, Hn. reflexivity. }
          assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
          { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
            pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
          assert (EC0 : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
            by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
          assert (EC : CkModel.crc32_z_model (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) (is_check s) (map bv_unsigned d) = ckA (sR s r) (cR c r) r).
          { rewrite EC0, EckC. subst d. f_equal.
            pose proof (bZ_cbytes (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
            intros i Hi. apply Coutb. clear - Hi Hout Hput. lia. }
          rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
          symex DPImg.psegs ilL 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
            (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1bf8))) M2 s6p_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTCRCJ" G end.
          exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | by_run Hms3]|].
          split; [rewrite (Hfr3 (10%bv : reg) eq_refl); exact B10|]. split; [rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2|].
          split; [intros rg Hrg; rewrite (Hfr3 rg eq_refl); apply Hfr2; exact Hrg|].
          split; [exact AG|].
          split; [exact Hg2|]. rewrite <- EC, EC0. apply icrc32_upd_range. exact Hbm. }
      destruct CALL as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2 & HA32).
      set (A := ckA (sR s r) (cR c r) r) in *.
      assert (AG' : agree_out (SCR v) (MT1 v s c r M) M2).
      { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
      clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      pose proof (LMEM_agree_scratch v C s1 c1 r (MT1 v s c r M) M2 HM1 Hput AG' Hg2) as HM2.
      (* [comment removed for export] *)
      destruct (lv_T2 v C s1 c1 r R2 M2 A HM2 Hput ltac:(clear - HA32; lia) ltac:(subst s1; rewrite T1, Y1; reflexivity) Rbits
                  ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) B2
                  ltac:(rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25) B10 ltac:(rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21))
        as (R3 & Hms3 & HM3 & C10 & C11 & C1 & C23 & Hfr3).
      set (M3 := wbytes (wbytes M2 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A)) in *.
      set (s2 := iset_check s1 A) in *. set (c2 := icset_adler c1 A) in *.
      pose proof (icset_adler_facts c1 A) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
      (* [comment removed for export] *)
      assert (Fb2 : is_bits s2 = ir_bits r) by (subst s2 s1; transitivity (is_bits (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T1; exact Y1]).
      assert (Fl2 : is_last s2 = is_last s) by (subst s2 s1; transitivity (is_last (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T4; exact Y4]).
      assert (Fm2 : is_mode s2 = is_mode s) by (subst s2 s1; transitivity (is_mode (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T3; exact Y3]).
      assert (Fws2 : is_wsize s2 = is_wsize s) by (subst s2 s1; transitivity (is_wsize (sT (sR s r) r)); [destruct (sT (sR s r) r); reflexivity | rewrite T9; exact Y11]).
      assert (En2 : needv v s2 r = needv v s1 r) by (unfold needv; rewrite Fm2, Fws2; subst s1; rewrite T3, T9, Y3, Y11; reflexivity).
      destruct (lv_T3 v C s2 c2 r R3 M3 HM3 RI0 ltac:(subst c2 c1; rewrite U3, K1; exact X3)
                  ltac:(rewrite Fb2; exact Hbits) ltac:(rewrite Fl2; exact Hlast) ltac:(rewrite Fm2; exact Hmode) ltac:(rewrite Fws2; exact Hws)
                  ltac:(rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2)
                  ltac:(rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25) C10 C11 C1
                  ltac:(rewrite Fb2; exact C23)
                  ltac:(rewrite (Hfr3 (19%bv : reg) eq_refl), (Hfr2 (19%bv : reg) eq_refl); exact Q18)
                  ltac:(rewrite (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19)
                  ltac:(rewrite (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24))
        as (R4 & bs & Hms4 & Hbl & Ebs & Q2' & Hfr4 & QT & QF).
      rewrite En2 in Hms4, QT, QF.
      pose proof (LMEM_store_dt v C s2 c2 r M3 (dtv s2) bs HM3 Hput Hbl Ebs) as HM4.
      assert (EsL2 : sL (sR s r) (cR c r) r = s2) by (rewrite Esl; reflexivity).
      assert (EcL2 : cL (sR s r) (cR c r) r = icset_data_type c2 (dtv s2)) by (rewrite Ecl, EsL2; reflexivity).
      rewrite EsL2, EcL2, En2.
      assert (FT : forall x : word, ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) ->
                   ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
                   wbytes M3 (zw (cv_ZP v + 88)) bs x = M x).
      { intros x N1 N2 N3. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in N1.
        rewrite wbytes_inside; [| lia | rewrite Hbl; cbn; lia | rewrite Hbl; cbn; lia].
        subst M3. rewrite !wbytes_inside; [| lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia].
        rewrite (AG x); [apply (MT1_other v C); assumption|].
        unfold CRC_FR6pJ. intros [Hfr|Hfr]; [cbn in Hfr; lia | exact Hfr]. }
      assert (GR : forall x, M x <> None -> wbytes M3 (zw (cv_ZP v + 88)) bs x <> None).
      { intros x Hx. apply wbytes_grows. subst M3. apply wbytes_grows, wbytes_grows. apply Hg2. apply (MT1_grows v). exact Hx. }
      destruct (needv v s1 r) eqn:EN.
      + destruct (QT eq_refl) as (D10 & D11 & D12 & D1 & D18).
        exists R4, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | subst M3; exact Hms4]|].
        split; [exact HM4|].
        split; [exact Q2'|].
        split; [rewrite (Hfr4 (3%bv : reg) eq_refl), (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr4 (4%bv : reg) eq_refl), (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr4 (8%bv : reg) eq_refl), (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split.
        { intros _. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact D1|]. split; [exact D18|].
          split; [rewrite (Hfr4 (9%bv : reg) eq_refl), (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
          split; [rewrite (Hfr4 (18%bv : reg) eq_refl), (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
          split; [rewrite (Hfr4 (21%bv : reg) eq_refl), (Hfr3 (21%bv : reg) eq_refl), (Hfr2 (21%bv : reg) eq_refl); exact Q20|].
          split; [rewrite (Hfr4 (25%bv : reg) eq_refl), (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
          rewrite (Hfr4 (20%bv : reg) eq_refl), (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19. }
        split; [intros X; discriminate X|].
        split; [exact GR | exact FT].
      + destruct (QF eq_refl) as (D11 & D1 & D18).
        destruct (lv_ret v C r R4 (wbytes M3 (zw (cv_ZP v + 88)) bs) RI0 Hret Q2' D11
                    ltac:(rewrite (Hfr4 (21%bv : reg) eq_refl), (Hfr3 (21%bv : reg) eq_refl), (Hfr2 (21%bv : reg) eq_refl); exact Q20)
                    ltac:(rewrite (Hfr4 (18%bv : reg) eq_refl), (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q9)
                    ltac:(rewrite (Hfr4 (25%bv : reg) eq_refl), (Hfr3 (25%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl); exact Q24) D1
                    ltac:(rewrite (Hfr4 (9%bv : reg) eq_refl), (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q8))
          as (R5 & Hms5 & A20 & A2 & Hfr5).
        exists R5, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
          eapply msteps_trans; [subst M3; exact Hms4 | exact Hms5]. }
        split; [exact HM4|].
        split; [exact A2|].
        split; [rewrite (Hfr5 (3%bv : reg) eq_refl), (Hfr4 (3%bv : reg) eq_refl), (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr5 (4%bv : reg) eq_refl), (Hfr4 (4%bv : reg) eq_refl), (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr5 (8%bv : reg) eq_refl), (Hfr4 (8%bv : reg) eq_refl), (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q25|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A20|].
        split; [exact GR | exact FT].
  Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma sL_back : forall s c r, is_back (sL s c r) = is_back s.
  Proof. intros s c r. unfold sL, sT. destruct (noupd s r); destruct s; reflexivity. Qed.
  Lemma sR_back : forall s r, is_back (sR s r) = is_back s.
  Proof. intros s r. destruct s; reflexivity. Qed.
  Lemma uwc_back : forall s src e copy, is_back (uwc s src e copy) = is_back s.
  Proof.
    intros s src e copy. unfold uwc. cbv zeta.
    set (wb := arr_blit _ 0 _ _ (uw_ws s)). clearbody wb.
    destruct (uw_ws s <=? copy); [unfold uw_s1; destruct (is_wsize s =? 0); destruct s; reflexivity|].
    destruct (negb _); [| destruct (is_whave (uw_s1 s) <? uw_ws s)]; unfold uw_s1; destruct (is_wsize s =? 0); destruct s; reflexivity.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_call6p : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    InflatePadOk.pad_bytes pd -> (NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0] ->   (*        PAD_OBLIV *)
    CMEM v s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) M ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    snd (inflate_p ivar_16 ans s zc (cv_flush v)) = None ->
    let sf := fst (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    let zf := snd (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    exists R' M' (put' : Z),
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw (zr_rc zf) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ 0 <= put' <= NO
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + put') ->
            ~ (WN <> 0 /\ cv_WB v <= bv_unsigned x < cv_WB v + WN) ->
            M' x = M x)
      /\ (exists cf, zf = zret_of_icall (cunpad cf) (zr_rc zf) /\ ic_next_out cf = put'
                     /\ CMEM v sf cf M' /\ LXS sf /\ (is_wbits sf = is_wbits s \/ is_wbits s = 0) /\ - 1 <= ic_msg cf <= 27 /\ CCUR cf).
  Proof.
    intros s zc M ans pd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF PADB PADR HM G2 G10 G11 Hask. cbv zeta.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
    (* E12 (      ): the wrap / flags clauses (7 and 8 cases) hidden from lia, as open_lx hides Xwrap / Xflags *)
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 ans s zc (cv_flush v) Hchk) in Hask |- *.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
    (* E9p (      ): the machine runs on the padded call cp (4 zero bytes in front of the input, next_in at 4) *)
    set (cp := InflatePadObliv.cpad pd (cpad c)) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    (* [comment removed for export] *)
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
      (* E12 (      ): the FLAGS clause *)
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. pose proof PI as PI0.
    pose proof (InflatePadOk.pinvc_spad NI NO WN TOT0 pd _ PADB PI0) as PIs. clear PI.
    change (InflatePadObliv.spad pd (W1Mp s (cpad c))) with (W1Mp s cp) in PIs. rename PIs into PI.
    pose proof (inf_loop_exitc ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    pose proof (RCC ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) _ PI ltac:(left; reflexivity)) as RC.
    pose proof (fun w' => LVCK _ w' PI) as CKL.
    pose proof (call_loop s cp M HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI) as L.
    cbv zeta in X, RC.
    (* the padded run is the model's run with its final record padded (PADc) *)
    change (W1Mp s cp) with (InflatePadObliv.spad pd (wpad (W1M s c))) in X, RC, CKL, L.
    rewrite (PADOBL ivar_16 (cv_flush v) NI NO WN TOT0 pd (wpad (W1M s c)) ltac:(lia) ltac:(lia) PI0
               ltac:(change (ir_next (w_r (wpad (W1M s c)))) with (ic_next_in c + IPAD); rewrite Eni; lia)
               ltac:(destruct PADR as [PS|PZ]; [left; exact PS | right; rewrite PZ;
                     exact (InflatePadOk.spad_zero_wpad (W1M s c) (zc_input zc) Einp)])) in X, RC, CKL, L.
    rewrite (PADC ivar_16 (cv_flush v) (W1M s c)) in X, RC, CKL, L.
    pose proof (nd_tin_wrap ivar_16 (cv_flush v) (W1M s c)) as NDW.
    destruct (inf_loop ivar_16 (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, RC, CKL, L, NDW |- *.
    (* zlib 1.4 (                 ): PADC's right side is InflCallC.wpadS at 1.4; back to the 1.3.1 shape here. The
       model facts X / RC / CKL do not look at total_in (or are about the leave, where wpadS is wpad); the machine's
       record in L is the plain final one padded (lfix_spad_wpadS, with nd_tin_wrap). *)
    apply (exitc_spadS pd _ _ _ _ stop (mkW s' c0' r0') NDW) in X.
    apply (wpadS_leaveP (fun w => RL (retw (InflatePadObliv.spad pd w))) RR) in RC.
    pose proof (fun w' (E : (stop, InflatePadObliv.spad pd (wpad (mkW s' c0' r0'))) = (SLeave, w')) =>
                  CKL w' (wpadS_leave_pair iw (InflatePadObliv.spad pd) stop (mkW s' c0' r0') w' E)) as CKL1.
    clear CKL. rename CKL1 into CKL.
    rewrite (lfix_spad_wpadS pd stop (mkW s' c0' r0') NDW), wr_spad_wpadS in L.
    rewrite wpad_mkW in X, RC, CKL, L.
    unfold InflatePadObliv.spad in X, RC, CKL, L. cbn [w_s w_c w_r] in X, RC, CKL, L.
    set (c' := InflatePadObliv.cpad pd (cpad c0')) in *. set (r' := rpad r0') in *.
    cbn [fst snd w_s w_c w_r] in X, RC, L.
    destruct L as (R2 & M2 & Hms2 & HLP & Hg2 & HE2).
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
    pose proof RIv as RIx. open_rinv RIx.
    destruct stop as [|rc].
    - (* [comment removed for export] *)
      destruct HLP as (HM2 & HX2 & SB2 & HRL2).
      assert (SBw : is_wbits s' = is_wbits s \/ is_wbits s = 0)
        by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0;
            destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
      pose proof HX2 as HX2'. open_lx HX2'.
      pose proof SR as SRy. unfold SRNGq in SRy.
      destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
      assert (Hmode' : HEAD <= is_mode s' <= MEM).
      { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
      unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
      pose proof (ic_WB _ C) as CWB.
      assert (Hws : is_wsize s' = 0 \/ is_wsize s' = WN) by (clear - Wsz CWB; lia).
      assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
      pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
      pose proof (sR_fields s' r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
      assert (Hfl : is_wrap s' = 5 -> is_flags s' = 0 \/ ir_out r' = ir_left r').
      { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
        [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
      assert (Xw3 : is_wrap s' = 5 \/ is_wrap s' = 1 \/ is_wrap s' = 0 \/ is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7)
        by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
             | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
      assert (Hflr : - 2 ^ 31 <= is_flags s' < 2 ^ 31)
        by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
      let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.   (* E12 (      ): hidden from lia *)
      assert (Bout : 0 <= ir_out r' - ir_left r' < 2 ^ 32) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
      assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
      (* the model's leave runs on the unpadded record (its in_ is the real in - avail_in) *)
      assert (Xin0 : ir_in r0' = NI - IPAD) by (unfold r', rpad in Xin; cbn in Xin; clear - Xin; lia).   (*     (         ): lia on Xin alone *)
      pose proof (cR_fields c0' r0') as (Q01 & _ & Q03 & Q04 & _ & Q06 & _).
      (* [comment removed for export] *)
      destruct (lv_tail s' c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
        as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
      unfold inf_leave_p in Hask |- *. rewrite RESTORE_eq in Hask |- *. cbn [w_s w_c w_r] in Hask |- *.
      rewrite (needv_leave_need v (sR s' r0') (cR c0' r0') r0' Q04) in Hask |- *.
      change (sR s' r0') with (sR s' r') in Hask |- *.
      change (needv v (sR s' r') r0') with (needv v (sR s' r') r') in Hask |- *.
      assert (EN0 : needv v (sR s' r') r' = needv v s' r') by (unfold needv; rewrite Y3, Y11; reflexivity).
      rewrite EN0 in Hask |- *.
      pose proof (sL_fields (sR s' r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
      pose proof (sL_fields2 (sR s' r') (cR c' r') r') as (Fwh & Fwn & Flens & Fwork & Fcodes & Fhold).
      pose proof (cL_fields (sR s' r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
      (* the unpadded leave_tail, in the padded names the walk uses *)
      assert (ELT : forall s5,
                    leave_tail (cv_flush v) s5 (cR c0' r0') r0'
                    = (sL s5 (cR c' r') r', zret_of_icall (cunpad (cL s5 (cR c' r') r')) (retv v (cv_flush v) r'))).
      { intros s5. subst c' r'. rewrite cR_padq, sL_padq, cL_padq, zret_cunpadq, retv_rpad.
        exact (leave_tail_eq (cv_flush v) s5 (cR c0' r0') r0' Q01 Q04 Q03 Xin0 Bout). }
      set (sX := sL (sR s' r') (cR c' r') r') in *. set (cX := cL (sR s' r') (cR c' r') r') in *.
      destruct (needv v s' r') eqn:EN.
      + (* [comment removed for export] *)
        rewrite Y15 in Hask |- *.
        destruct (is_window_blk s') as [wb|] eqn:EWB; [| exfalso; discriminate Hask].
        cbn [fst snd].
        assert (HWN : WN <> 0) by (intros E; pose proof (proj1 WNiff E) as X; rewrite ?EWB in X; discriminate X).
        assert (HWNe' : WN = uw_ws (sR s' r')) by (unfold uw_ws; rewrite Y6; destruct WP as [E|E]; [exfalso; exact (HWN E) | exact E]).
        destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
        pose proof (ic_nofast _ C) as Cnofast.
        destruct (uw_enter6p v C sX cX r' R3 M3 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') HM3 Hput HWN
                    T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                    ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia))
          as (R4 & M4 & Hms4 & JUW4 & Hfr4 & HM4 & AG4 & Hg4).
        assert (HX3 : LX v (mkW sX cX r')).
        { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
        pose proof (srng_win s' SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
        pose proof CIv as CIx. unfold CINV in CIx. destruct CIx as (_ & Col' & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
        assert (HWNe : WN = uw_ws sX) by (unfold uw_ws in *; rewrite Fwb; exact HWNe').
        assert (HWK : 1 <= is_wbits sX <= 23)   (* E9z window (      ): a window exists, so LX's WN part gives wbits <> 0 *)
          by (rewrite Fwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
              destruct X as (_ & (Wr & [E | (E & _)]) & _); [exfalso; exact (HWN E) | clear - Wr E; lia]).
        destruct (uw_all6p v C MEMCPY sX cX r' R4 M4 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') _ _ _ _ _ HWNe HWK HM4 HX3 Hput
                    ltac:(rewrite Fwin, Y14, WL; reflexivity) ltac:(rewrite Fws, Y11; exact Hws)
                    ltac:(rewrite Fwn, Fws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fwh, Fws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fws, Fwh, Fwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                    ltac:(rewrite K7, Q6; exact Coutb) eq_refl JUW4)
          as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B2 & Hfr5 & UWFR5).
        rewrite K7, Q6 in HM5.
        set (s5 := uwc sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) in *.
        rewrite T18, zw_u in B19. rewrite T9, zw_u in B18. rewrite T8, zw_u in B9.
        destruct (lv_R0 v C (ir_left r') R5 M5 (lm_fr _ _ _ HM5) ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) ltac:(unfold INF_FRAME in B2; exact B2) B10 B19)
          as (R6 & Hms6 & C1 & C11 & Hfr6).
        destruct (lv_ret v C r' R6 M5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                    ltac:(rewrite (Hfr6 (21%bv : reg) eq_refl), (Hfr5 (21%bv : reg) eq_refl), (Hfr4 (21%bv : reg) eq_refl); exact T20)
                    ltac:(rewrite (Hfr6 (18%bv : reg) eq_refl); exact B18)
                    ltac:(rewrite (Hfr6 (25%bv : reg) eq_refl), (Hfr5 (25%bv : reg) eq_refl), (Hfr4 (25%bv : reg) eq_refl); exact T24) C1
                    ltac:(rewrite (Hfr6 (9%bv : reg) eq_refl), B9; first [reflexivity | symmetry; apply zw_mod | apply zw_mod]))
          as (R7 & Hms7 & D20 & D2 & Hfr7).
        destruct (epi_run v C R7 M5 (retv v (cv_flush v) r') (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D20) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
        (* [comment removed for export] *)
        rewrite Q06, Q03, Q04 in |- *.
        change (ic_outbuf c0') with (ic_outbuf c') in |- *. change (ir_put r0') with (ir_put r') in |- *.
        change (ir_out r0') with (ir_out r') in |- *. change (ir_left r0') with (ir_left r') in |- *.
        rewrite (wrap32_id (ir_out r' - ir_left r')) by (clear - Bout; lia).
        rewrite (uw_core_eq (sR s' r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r') ltac:(rewrite Y6; destruct (proj1 Xwbits); lia) ltac:(rewrite Y11, <- HWNe'; exact Hws)
                   ltac:(rewrite Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                   ltac:(rewrite Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                   ltac:(clear - Hout; lia)).
        pose proof (uwc_fields (sR s' r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as U. cbv zeta in U.
        destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
        rewrite (ELT _).
        destruct (sL_uwc (sR s' r') (cR c' r') r' (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as [EsU EcU].
        rewrite EsU, EcU. fold sX cX. fold s5.
        cbn [fst snd zret_of_icall zr_rc].
        exists R', M5, (ir_put r').
        split.
        { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
          eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7 | exact Hms8]. }
        split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
        split; [rewrite A3', (Hfr7 (3%bv : reg) eq_refl), (Hfr6 (3%bv : reg) eq_refl), (Hfr5 (3%bv : reg) eq_refl), (Hfr4 (3%bv : reg) eq_refl); exact A3|].
        split; [rewrite A4', (Hfr7 (4%bv : reg) eq_refl), (Hfr6 (4%bv : reg) eq_refl), (Hfr5 (4%bv : reg) eq_refl), (Hfr4 (4%bv : reg) eq_refl); exact A4|].
        split; [exact Hput|].
        destruct UWFR5 as [Ug5 UE5].
        split; [intros x Hx; apply Ug5, Hg4, Hg3, Hg2; exact Hx|].
        split.
        { intros x N1 N2 N3 N4 N5.
          pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_sp _ C) as Csp. pose proof (u64_range x).
          unfold INF_FRAME, INF_SCRATCH in *.
          rewrite (UE5 x); [| clear - N1; lia | exact N2 | clear - N5 HWN; intros X; apply N5; split; [exact HWN | exact X]].
          rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
          rewrite (HE3 x N1 N2 N3). apply HE2; assumption. }
        exists cX.
        split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
        split; [apply (CMEM_of_LMEM' _ _ r' _ HM5); subst cX; rewrite K1, Q3; reflexivity|].
        pose proof (uwc_fields sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as W. cbv zeta in W. fold s5 in W.
        destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
        split; [| split; [rewrite W6, Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
        unfold LXS. rewrite W3, W5, W6, W7, W8. subst sX. rewrite Fm, Fw, Fwb, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
        split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
      + (* [comment removed for export] *)
        cbn [fst snd].
        destruct (epi_run v C R3 M3 (retv v (cv_flush v) r') (lm_fr _ _ _ HM3) ltac:(unfold INF_FRAME; exact A2) (QF eq_refl)) as (R' & Hms4 & A10 & A2' & Asv & A3' & A4').
        rewrite (ELT _).
        fold sX cX. cbn [fst snd zret_of_icall zr_rc].
        exists R', M3, (ir_put r').
        split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
        split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
        split; [rewrite A3'; exact A3|]. split; [rewrite A4'; exact A4|].
        split; [exact Hput|].
        split; [intros x Hx; apply Hg3, Hg2; exact Hx|].
        split.
        { intros x N1 N2 N3 N4 N5. rewrite (HE3 x N1 N2 N3). apply HE2; assumption. }
        exists cX.
        split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
        split; [apply (CMEM_of_LMEM' _ _ r' _ HM3); subst cX; rewrite K1, Q3; reflexivity|].
        split; [| split; [rewrite Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
        unfold LXS. subst sX. rewrite Fw, Fwb, Fm, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
        split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
    - (* [comment removed for export] *)
      destruct HLP as (HM2 & HX2 & SB2 & (HRR & Hrc & Hrcr & Hput2)). destruct HRR as (P2 & P20 & P3 & P4). unfold INF_FRAME in P2.
      cbn [fst snd].
      destruct (epi_run v C R2 M2 rc (lm_fr _ _ _ HM2) ltac:(unfold INF_FRAME; exact P2) P20) as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
      exists R', M2, (ir_put r').
      split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [exact A10|]. split; [exact A2|]. split; [exact Asv|]. split; [rewrite A3; exact P3|]. split; [rewrite A4; exact P4|].
      split; [clear - Rpt0 Rpl Rlf0; lia|].
      split; [exact Hg2|].
      split; [intros x N1 N2 N3 N4 N5; apply HE2; assumption|].
      exists c'.
      split; [unfold c'; rewrite zret_cunpadq; reflexivity|].
      split; [exact Hput2|].
      split; [exact (CMEM_of_LMEM' s' c' r' M2 HM2 (eq_sym Hput2))|].
      pose proof HX2 as HX2'. open_lx HX2'.
      split.
      { unfold LXS. split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
        split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
        split; [exact Xhd|]. split; [exact Xbk | exact Xfg]. }
      split.
      { pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0.
        cbn [w_s]. destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]. }
      split; [exact Xmsg|].
      destruct CIv as (_ & _ & Cni & Cai & Cnia & Cno & Cao & Cnoa & _ & Cob).
      unfold CCUR. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      intros i Hi. apply Cob. lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition WST (s' : inflate_state) (c' : icall) (r' : iregs) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    let spi := cv_sp v - INF_FRAME in
    (* [comment removed for export] *)
    getr R' 13 = zw (cv_fa v) /\ getr R' 10 = zw (cv_opq v) /\ getr R' 11 = zw (uw_ws s') /\ getr R' 12 = zw 1
    /\ getr R' 2 = zw (spi - 48) /\ getr R' 8 = zw (cv_P0 v + ir_put r') /\ getr R' 9 = zw (ir_out r' - ir_left r')
    /\ getr R' 18 = zw 1 /\ getr R' 19 = zw (cv_S v) /\ getr R' 21 = zw (NI - IPAD) /\ getr R' 25 = zw (ir_out r')
    /\ getr R' 20 = zw (ir_out r' - ir_left r')
    /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
    (* [comment removed for export] *)
    /\ LMEM v (mkW (sL (sR s' r') (cR c' r') r') (cL (sR s' r') (cR c' r') r') r') M'
    /\ cell DPImg.psegs M' (spi - 8) 8 pc6p_uw_ret
    (* zlib 1.4 (                 ): inflate keeps the state in s0, so updatewindow's saved s0..s4 are S, ret, have, left, out - left (as J6P/ITok6p UWC) *)
    /\ cell DPImg.psegs M' (spi - 16) 8 (cv_S v)
    /\ cell DPImg.psegs M' (spi - 24) 8 (ir_ret r' mod 2 ^ 64) /\ cell DPImg.psegs M' (spi - 32) 8 (ir_have r')
    /\ cell DPImg.psegs M' (spi - 40) 8 (ir_left r') /\ cell DPImg.psegs M' (spi - 48) 8 (ir_out r' - ir_left r').

  Theorem inflate_callW6p : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    InflatePadOk.pad_bytes pd -> (NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0] ->   (*        PAD_OBLIV *)
    CMEM v s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) M ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    snd (inflate_p ivar_16 ans s zc (cv_flush v)) <> None ->
    exists R' M' s' c' r',
      inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r')
      /\ leave_need (cv_flush v) (sR s' r') (cR c' r') r' = true /\ is_window_blk s' = None /\ WN = 0
      /\ pinvc NI NO WN TOT0 (W1Mp s (cpad (icall_of_zcall zc))) /\ LX v (mkW s' (InflatePadObliv.cpad pd (cpad c')) (rpad r')) /\ (is_wbits s' = is_wbits s \/ is_wbits s = 0) /\ 8 <= is_wbits s'
      /\ (SRNGq s' /\ RINV NI NO (rpad r') /\ CINV NI NO (InflatePadObliv.cpad pd (cpad c')) /\ is_wsize s' = 0)   (* [comment removed for export] *)
      /\ msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (Z_to_bv 64 pc6p_tzw) M' s6p_rom)
      /\ WST s' (InflatePadObliv.cpad pd (cpad c')) (rpad r') R' M'
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put r') ->
            M' x = M x).
  Proof.
    intros s zc M ans pd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF PADB PADR HM G2 G10 G11 Hask.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
    (* E12 (      ): the wrap / flags clauses (7 and 8 cases) hidden from lia, as open_lx hides Xwrap / Xflags *)
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    rewrite (inflate_p_W1M ivar_16 ans s zc (cv_flush v) Hchk) in Hask.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
    set (cp := InflatePadObliv.cpad pd (cpad c)) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
      (* E12 (      ): the FLAGS clause *)
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. pose proof PI as PI0.
    pose proof (InflatePadOk.pinvc_spad NI NO WN TOT0 pd _ PADB PI0) as PIs. clear PI.
    change (InflatePadObliv.spad pd (W1Mp s (cpad c))) with (W1Mp s cp) in PIs. rename PIs into PI.
    pose proof (inf_loop_exitc ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    pose proof (RCC ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) _ PI ltac:(left; reflexivity)) as RC0.
    pose proof (fun w' => LVCK _ w' PI) as CKL.
    pose proof (call_loop s cp M HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI) as L.
    cbv zeta in X, RC0.
    change (W1Mp s cp) with (InflatePadObliv.spad pd (wpad (W1M s c))) in X, RC0, CKL, L.
    rewrite (PADOBL ivar_16 (cv_flush v) NI NO WN TOT0 pd (wpad (W1M s c)) ltac:(lia) ltac:(lia) PI0
               ltac:(change (ir_next (w_r (wpad (W1M s c)))) with (ic_next_in c + IPAD); rewrite Eni; lia)
               ltac:(destruct PADR as [PS|PZ]; [left; exact PS | right; rewrite PZ;
                     exact (InflatePadOk.spad_zero_wpad (W1M s c) (zc_input zc) Einp)])) in X, RC0, CKL, L.
    rewrite (PADC ivar_16 (cv_flush v) (W1M s c)) in X, RC0, CKL, L.
    pose proof (nd_tin_wrap ivar_16 (cv_flush v) (W1M s c)) as NDW.
    destruct (inf_loop ivar_16 (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    cbn [fst snd] in X, RC0, CKL, L, Hask, NDW |- *.
    (* zlib 1.4 (                 ): as in inflate_call6p above *)
    apply (exitc_spadS pd _ _ _ _ stop (mkW s' c0' r0') NDW) in X.
    apply (wpadS_leaveP (fun w => RL (retw (InflatePadObliv.spad pd w))) RR) in RC0.
    pose proof (fun w' (E : (stop, InflatePadObliv.spad pd (wpad (mkW s' c0' r0'))) = (SLeave, w')) =>
                  CKL w' (wpadS_leave_pair iw (InflatePadObliv.spad pd) stop (mkW s' c0' r0') w' E)) as CKL1.
    clear CKL. rename CKL1 into CKL.
    rewrite (lfix_spad_wpadS pd stop (mkW s' c0' r0') NDW), wr_spad_wpadS in L.
    rewrite wpad_mkW in X, RC0, CKL, L.
    unfold InflatePadObliv.spad in X, RC0, CKL, L. cbn [w_s w_c w_r] in X, RC0, CKL, L.
    set (c' := InflatePadObliv.cpad pd (cpad c0')) in *. set (r' := rpad r0') in *.
    cbn [fst snd w_s w_c w_r] in X, L, Hask |- *.
    destruct L as (R2 & M2 & Hms2 & HLP & Hg2 & HE2).
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
    pose proof RIv as RIx. open_rinv RIx.
    destruct stop as [|rc]; [| exfalso; apply Hask; reflexivity].
    destruct HLP as (HM2 & HX2 & SB2 & HRL2).
    assert (SBw : is_wbits s' = is_wbits s \/ is_wbits s = 0)
      by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M, InflatePadObliv.spad in SBw0; cbn [w_s] in SBw0;
            destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
    pose proof HX2 as HX2'. open_lx HX2'.
    pose proof SR as SRy. unfold SRNGq in SRy.
    destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
    assert (Hmode' : HEAD <= is_mode s' <= MEM).
    { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
    unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
    pose proof (ic_WB _ C) as CWB.
    assert (Hws : is_wsize s' = 0 \/ is_wsize s' = WN) by (clear - Wsz CWB; lia).
    assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    pose proof (sR_fields s' r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields c0' r0') as (_ & _ & _ & Q04 & _).
    assert (Hfl : is_wrap s' = 5 -> is_flags s' = 0 \/ ir_out r' = ir_left r').
    { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
      [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
    assert (Xw3 : is_wrap s' = 5 \/ is_wrap s' = 1 \/ is_wrap s' = 0 \/ is_wrap s' = 2 \/ is_wrap s' = 3 \/ is_wrap s' = 6 \/ is_wrap s' = 7)
      by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
             | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
    assert (Hflr : - 2 ^ 31 <= is_flags s' < 2 ^ 31)
      by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
      let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.   (* E12 (      ): hidden from lia *)
    unfold inf_leave_p in Hask. rewrite RESTORE_eq in Hask. cbn [w_s w_c w_r] in Hask.
    rewrite (needv_leave_need v (sR s' r0') (cR c0' r0') r0' Q04) in Hask.
    change (sR s' r0') with (sR s' r') in Hask.
    change (needv v (sR s' r') r0') with (needv v (sR s' r') r') in Hask.
    assert (EN0 : needv v (sR s' r') r' = needv v s' r') by (unfold needv; rewrite Y3, Y11; reflexivity).
    rewrite EN0 in Hask.
    destruct (needv v s' r') eqn:EN; [| exfalso; apply Hask; reflexivity].
    rewrite Y15 in Hask.
    destruct (is_window_blk s') as [wb|] eqn:EWB; [exfalso; apply Hask; reflexivity|].
    assert (HWN : WN = 0) by (apply (proj2 WNiff); reflexivity).
    (* E9z (      ): the window ask comes after output, so a header set wbits (ASKWB) *)
    assert (W8 : 8 <= is_wbits s').
    { (* E10 (      ): raw keeps its wbits (>= 8) *)
      assert (Lw0 : is_wrap s <> 0 \/ 8 <= is_wbits s)
        by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [left; clear - Lw15; lia | right; exact Lwb8 | left; clear - Lwg; lia]).
      destruct Lw0 as [Lw0 | Lwb8]; [| clear - SBw Lwb8; lia].
      assert (Hws0 : is_wsize s' = 0) by (clear - Wsz HWN; lia).
      assert (Ho : ir_out r0' <> ir_left r0').
      { change (ir_out r0') with (ir_out r'). change (ir_left r0') with (ir_left r'). unfold needv in EN.
        rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN. intros E. rewrite E, Z.sub_diag in EN. cbn in EN. discriminate EN. }
      assert (Hm0 : is_mode s' < BAD).   (* E9z window (      ): the ask happens below BAD (needv) *)
      { unfold needv in EN. rewrite Hws0 in EN. cbn [Z.eqb negb orb] in EN.
        apply andb_prop in EN. destruct EN as (EN & _). apply andb_prop in EN. destruct EN as (_ & EN). apply Z.ltb_lt in EN. exact EN. }
      exact (ASKWB ivar_16 (cv_flush v) s zc s' c0' r0' HUI WCLs ZC Hn4 Lw0 Hm0 EQL Ho). }
    assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    destruct (lv_tail s' c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
      as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
    rewrite EN in Hms3, QT. destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
    pose proof (sL_fields (sR s' r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
    pose proof (cL_fields (sR s' r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    set (sX := sL (sR s' r') (cR c' r') r') in *. set (cX := cL (sR s' r') (cR c' r') r') in *.
    assert (HX3 : LX v (mkW sX cX r')).
    { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
    destruct (uw_stop6p v C sX cX r' R3 M3 pc6p_uw_ret (cv_P0 v + ir_put r') (ir_out r' - ir_left r')
                HWN HM3 HX3 Hput T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia) ltac:(unfold pc6p_uw_ret; lia))
      as (R4 & M4 & Hms4 & A13 & A10 & A11 & A12 & UR4 & A18u & Hfr4 & UF4 & HM4 & AG4 & Hg4).
    exists R4, M4, s', c0', r0'.
    split; [reflexivity|].
    split; [unfold leave_need; rewrite Q04; change (sR s' r0') with (sR s' r'); change (ir_out r0') with (ir_out r');
            change (ir_left r0') with (ir_left r'); unfold needv in EN; rewrite Y3, Y11;
            replace (ir_out r' =? ir_left r') with (ir_out r' - ir_left r' =? 0) by (destruct (Z.eqb_spec (ir_out r') (ir_left r')) as [EQ1|EQ1]; destruct (Z.eqb_spec (ir_out r' - ir_left r') 0) as [EQ2|EQ2]; try reflexivity; clear - EQ1 EQ2; lia);   (*     (         ): lia on the two tests alone *)
            exact EN|].
    split; [exact EWB|]. split; [exact HWN|]. split; [exact PI0|]. split; [exact HX2|]. split; [exact SBw|]. split; [exact W8|].
    split; [split; [exact SR | split; [exact RIv | split; [exact CIv | clear - Wsz HWN; lia]]]|].
    split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
    split.
    { unfold WST. cbv zeta. destruct UR4 as (U8 & U9 & U19 & U2). destruct UF4 as (F8c & F16 & F24 & F32 & F40 & F48). unfold INF_FRAME in *.
      split; [exact A13|]. split; [exact A10|].
      split; [replace (uw_ws s') with (uw_ws sX) by (unfold uw_ws; rewrite Fwb, Y6; reflexivity); exact A11|]. split; [exact A12|].
      split; [exact U2|]. split; [exact U8|]. split; [exact U9|]. split; [exact A18u|]. split; [exact U19|].
      split; [rewrite (Hfr4 (21%bv : reg) eq_refl); exact T20|].
      split; [rewrite (Hfr4 (25%bv : reg) eq_refl); exact T24|].
      split; [rewrite (Hfr4 (20%bv : reg) eq_refl); exact T19|].
      split; [rewrite (Hfr4 (3%bv : reg) eq_refl); exact A3|].
      split; [rewrite (Hfr4 (4%bv : reg) eq_refl); exact A4|].
      split; [exact HM4|]. split; [exact F8c|].
      pose proof (ic_S _ C) as CS0.
      split; [rewrite A25, u_zw, Z.mod_small in F16 by (clear - CS0; lia); exact F16|].
      split; [rewrite T8, u_zw in F24; exact F24|].
      split; [rewrite T9, u_zw, Z.mod_small in F32 by (clear - Rhv0 Rnh Rnx0 CI0; lia); exact F32|].
      split; [rewrite T18, u_zw, Z.mod_small in F40 by (clear - Rlf0 Rpl Rpt0 CP0; lia); exact F40|].
      rewrite T19, u_zw, Z.mod_small in F48 by (clear - Hout; lia); exact F48. }
    split; [intros x Hx; apply Hg4, Hg3, Hg2; exact Hx|].
    intros x N1 N2 N3 N4.
    pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
    rewrite (HE3 x N1 N2 N3). apply HE2; assumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_resume6p : forall sx cx rx sF R M pend copy,
    cv_WN v = uw_ws sx ->
    (* [comment removed for export] *)
    SRNGq sx -> RINV NI NO rx -> CINV NI NO cx -> LX v (mkW sx cx rx) -> is_wsize sx = 0 ->
    (* [comment removed for export] *)
    (forall f, In f [is_mode; is_last; is_wrap; is_havedict; is_flags; is_total; is_check; is_wbits; is_wsize; is_whave; is_wnext; is_bits; is_hold; is_back] ->
               f sF = f (sL (sR sx rx) (cR cx rx) rx)) ->
    arr_len (is_window sF) = cv_WN v ->
    LMEM v (mkW sF (cL (sR sx rx) (cR cx rx) rx) rx) M ->
    (* [comment removed for export] *)
    pend = cv_P0 v + ir_put rx -> copy = ir_out rx - ir_left rx ->
    (* zlib 1.4 (                 , as the flush 1.4 twin            l.983): updatewindow's slots s0..s4 hold inflate's
       x8 S, x9 ret, x18 have, x19 left, x20 out - left; NI - IPAD sits in x21, which updatewindow does not touch *)
    JUW v R M pend copy (cv_S v) (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx) ->
    getr R 21 = zw (NI - IPAD) -> getr R 25 = zw (ir_out rx) ->
    getr R 3 = getr (cv_R0 v) 3 -> getr R 4 = getr (cv_R0 v) 4 ->
    let s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uwj) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw (retv v (cv_flush v) rx) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_WB v <= bv_unsigned x < cv_WB v + WN) ->
            M' x = M x)
      /\ CMEM v s5 (cL (sR sx rx) (cR cx rx) rx) M' /\ LXS s5
      /\ - 1 <= ic_msg (cL (sR sx rx) (cR cx rx) rx) <= 27 /\ ic_next_out (cL (sR sx rx) (cR cx rx) rx) = ir_put rx
      /\ CCUR (cL (sR sx rx) (cR cx rx) rx).
  Proof.
    intros sx cx rx sF R M pend copy HWN2 SR RIv CIv HX2 Hws0 Ef Hwl HM4 Epend Ecopy JUW4 P21 P24 P3 P4.
    cbv zeta.
    pose proof (Ef is_mode ltac:(cbn; tauto)) as Fm. pose proof (Ef is_last ltac:(cbn; tauto)) as Fl. pose proof (Ef is_wrap ltac:(cbn; tauto)) as Fw.
    pose proof (Ef is_havedict ltac:(cbn; tauto)) as Fhd. pose proof (Ef is_flags ltac:(cbn; tauto)) as Ff. pose proof (Ef is_total ltac:(cbn; tauto)) as Ft.
    pose proof (Ef is_check ltac:(cbn; tauto)) as Fck. pose proof (Ef is_wbits ltac:(cbn; tauto)) as Fwb. pose proof (Ef is_wsize ltac:(cbn; tauto)) as Fws.
    pose proof (Ef is_whave ltac:(cbn; tauto)) as Fwh. pose proof (Ef is_wnext ltac:(cbn; tauto)) as Fwn. pose proof (Ef is_bits ltac:(cbn; tauto)) as Fb.
    pose proof (Ef is_hold ltac:(cbn; tauto)) as Fho. pose proof (Ef is_back ltac:(cbn; tauto)) as Fbk. clear Ef.
    cbn beta in Fm, Fl, Fw, Fhd, Ff, Ft, Fck, Fwb, Fws, Fwh, Fwn, Fb, Fho, Fbk.
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws).
    pose proof (sL_fields2 (sR sx rx) (cR cx rx) rx) as (Gwh & Gwn & Glens & Gwork & Gcodes & Ghold).
    pose proof (cL_fields (sR sx rx) (cR cx rx) rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    pose proof HX2 as HX2'. open_lx HX2'.
    pose proof SR as SRy. unfold SRNGq in SRy.
    destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
    assert (Hmode' : HEAD <= is_mode sx <= MEM).
    { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
    pose proof RIv as RIx. open_rinv RIx.
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0. pose proof (ic_nofast _ C) as Cnofast.
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (cR_fields cx rx) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    assert (Hout : 0 <= ir_out rx - ir_left rx <= ir_put rx /\ ir_out rx - ir_left rx < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    set (cX := cL (sR sx rx) (cR cx rx) rx) in *.
    assert (HX3 : LX v (mkW sF cX rx)).
    { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, Fbk, Gm, Gw, Gwb, Gf, Ghd, Y3, Y5, Y6, Y7, Y8, sL_back, sR_back. subst cX. rewrite K3, Q10. exact HX2. }
    pose proof (srng_win sx SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
    pose proof CIv as CIx. unfold CINV in CIx. destruct CIx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
    subst pend copy.
    destruct (uw_all6p v C MEMCPY sF cX rx R M (cv_P0 v + ir_put rx) (ir_out rx - ir_left rx) _ _ _ _ _
                ltac:(unfold uw_ws; rewrite Fwb, Gwb, Y6; exact HWN2) ltac:(rewrite Fwb, Gwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
                       destruct X as (_ & (Wr & [E | (E & _)]) & _);
                       [exfalso; rewrite HWN2 in E; unfold uw_ws in E; pose proof (Z.pow_pos_nonneg 2 (is_wbits sx) ltac:(lia) ltac:(clear - Wr; lia)); lia
                       | clear - Wr E; lia]) HM4 HX3 Hput
                Hwl ltac:(rewrite Fws, Gws, Y11, Hws0; left; reflexivity)
                ltac:(rewrite Fwn, Fws, Gwn, Gws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fwh, Fws, Gwh, Gws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fws, Fwh, Fwn, Gws, Gwh, Gwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                ltac:(subst cX; rewrite K7, Q6; exact Coutb) eq_refl JUW4)
      as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B2 & Hfr5 & UWFR5).
    replace (ic_outbuf cX) with (ic_outbuf cx) in HM5 by (subst cX; rewrite K7, Q6; reflexivity).
    set (s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in *.
    destruct (lv_R0 v C (ir_left rx) R5 M5 (lm_fr _ _ _ HM5) ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) ltac:(unfold INF_FRAME in B2; exact B2) B10 B19)
      as (R6 & Hms6 & C1 & C11 & Hfr6).
    destruct (lv_ret v C rx R6 M5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                ltac:(rewrite (Hfr6 (21%bv : reg) eq_refl), (Hfr5 (21%bv : reg) eq_refl); exact P21)
                ltac:(rewrite (Hfr6 (18%bv : reg) eq_refl); exact B18)
                ltac:(rewrite (Hfr6 (25%bv : reg) eq_refl), (Hfr5 (25%bv : reg) eq_refl); exact P24) C1
                ltac:(rewrite (Hfr6 (9%bv : reg) eq_refl), B9; first [reflexivity | symmetry; apply zw_mod | apply zw_mod]))
      as (R7 & Hms7 & D20 & D2 & Hfr7).
    destruct (epi_run v C R7 M5 (retv v (cv_flush v) rx) (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D20) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
    exists R', M5.
    split; [eapply msteps_trans; [exact Hms5 | eapply msteps_trans; [exact Hms6 | eapply msteps_trans; [exact Hms7 | exact Hms8]]]|].
    split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
    split; [rewrite A3', (Hfr7 (3%bv : reg) eq_refl), (Hfr6 (3%bv : reg) eq_refl), (Hfr5 (3%bv : reg) eq_refl); exact P3|].
    split; [rewrite A4', (Hfr7 (4%bv : reg) eq_refl), (Hfr6 (4%bv : reg) eq_refl), (Hfr5 (4%bv : reg) eq_refl); exact P4|].
    destruct UWFR5 as [Ug5 UE5].
    split; [exact Ug5|].
    split.
    { intros x N1 N2 N5. pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
      apply (UE5 x); [clear - N1; lia | exact N2 | exact N5]. }
    split; [apply (CMEM_of_LMEM' _ _ rx _ HM5); subst cX; rewrite K1, Q3; reflexivity|].
    pose proof (uwc_fields sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as W. cbv zeta in W. fold s5 in W.
    destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
    split.
    { unfold LXS. rewrite W3, W5, W6, W7, W8, Fm, Fw, Fwb, Ff, Fhd, Gm, Gw, Gwb, Gf, Ghd, Y3, Y5, Y6, Y7, Y8.
      split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
      split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
      split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?Fbk, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg]. }
    pose proof (CCUR_cLR sx cx rx CIv RIv) as HCC. subst cX. rewrite K3, K1, Q10, Q3. split; [exact Xmsg | split; [reflexivity | exact HCC]].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
(* [comment removed for export] *)
End Call.
End FXG.

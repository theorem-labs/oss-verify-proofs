(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Callee6c.                            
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import CalleeAny6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6c.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6d.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflLoop6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflA_Check2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Infl6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Infl6B.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflCallC.                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.                     
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InfcWb0.   (*         win0 over WCL *)
Import InflLv Infl6A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Infl6C () := KReplay.lz_vm "#%FII:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!w;Y4D17b3J6U8InflCtx64LMEM00K!x0s2iw01!uY25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!x8>Z01C!tys6ir_putC!vnh5cv_NOC!uo8not!v082eq00!tMmWNC8!vAVPropExec4getrK!z~D1!wl@!|4-!u_-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!vqmZP!sr`7UpdWin6:pc6_uw_ret!{f<3sub!u/msp!sri9INF_FRAME!}o>!uK>po!wTj6ic!v]$!{HV5Hoare6ret_ok!w%mR!}qkic_sp!va=add!t7i8IMG6_TOP!sui;INF_SCRATCH!u4<6modulo!vHmZ!u4j4ic_S!sqjcv!sqk5ic_I!#8am!sroNI!uZmP!tfnP!}>nWB!tfmWB!#>38or!#>3j8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srnf!sri6cv_opq!ssi9ic_nofas!#FK8!#Cj$!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#ISY6SymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbel!#S4klm_ro!#PFeRod6:rod6_clear!tli5lm_sc!sr`3IS6;is6_scalarsK!#9QU3J6S8ISLayout7is_ptrs!#bFu9iset_head!t%t3w_!#FAmh!#Vgi7lm_lens!#>-ZMemRel5cell!uT^D6U6Segs6u8s6u_segsK!#kA:3nat!#cB3!sE2!y/h6ZIface7arr_get!y#t7is!wA%!x7lwork!tux!t#[!tu58lm_codes!tvt8is!t$]!#7=8win!#3hv_wind!#95j5lm_!tuv8ic_in!#q%Y!#5^Bc!wimo!tpyr!xfvc_outbuf!xfmz!{Rj4izs6!temf!#?bi7iframe6!#5wloutc!#;0`4cell!y3t6ir!{0[!#6a8leftc!tut7ir!t$$!tvmmap_f!wXa6mapped!tbqZ!suqS!suqP!suqW!y?t:ic_next!#:8v;ic_avail!t'{tota!t'|!v4$!#:Sv<!v5+!t+{!v6%!#4Uk9msg6_add!#<Zt6ic_msg!s~t8ic_adler!v~xdata_type!$3G9x00I!$&1U6CatSim6msteps00!$3?`mkst!$2:@7Z_to_bv!y<`!$0\&6!$0\$!sr]!#Ph+7s6u_rom!tfh7!tf%j!ssh3JUW!vrA;bv_unsigned!$?:;4bool00!#<<Y9!$6U$Tac6reg_in!#Sh;4lis!#T0>!sF%1K!tvA2!#>4`9!s7$!#4<c;InflArmLib63SCR!u'<!$C7&2!$/e;>pow_pos_nonneg!sN<:pow!sJ'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&I!sW5:ZM!s1';!t8%!uz$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!$?AA3!t6K2!u\N1I!zpA!vP76VarMap1t!ta8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKin!#3F=uni!t\?4kind01!t|F5!sJF4K!uHL1!yc>5PExpr!sI8!st13Op2!x38!sp2!#5-=!v>$!uvG3!sJF6!u$I!urF7!spI!w[G7!yR<8B!sJ&!sH6!}#-CZ!sT$Checker_sound!$JE72eq!#8qC1!t:A=!t:0!sR6!|q&4f!{\5!tS%5Fals!$//b3IS6:is6!#`d&!#oDb8q!sp&!v<,5Lists7ListDef6Forall02I!$'&\Ex28sidecond!#>q[!so+c_denot!#?`c3mkEC!#lG;app!#@jdNoVals!snd2F!#BFd3F0'K!x1j1K!$_+?5Instr;branch_!sX$2K!$T,c4expr0;!sok!t`l1!vtk3!soa6region!t^m5!xTT1!$Y[eed!$^%78eq_ind_r!#:@D!#<eE4!#GV;7add_0_r!#JN`<cell_read_a!$Wj=mul!$R><of_n!sc>9mod_small!#:&5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!x=9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#F0;3nat!#Wwa3rdn!#O[C1!$nb:?!s<26BvBase=bytes_le_to_ZC<!tnU!#?D'6Infl6C3FXG7UwEnter:mod16_mod8!#>aB1!#=p`9scs!#=qi=!t`%_o!{\$!#DA73a!#4_]!t8,7pins_ok!#LV<prod00I!#9di0K!t7A!#Q,<:comparison!sl>!sL/2!#7uevv!w%d8vb_go!#A~f8f!spk7rg!sp$I!#=Ig!#G9a7flat_ok!#FK<snd!t1a6sok!t0@fst!#4eJ>Riscv!sE+8store_ok!#;Q<to_na!~te>symex_!t>'!#Nc2Peano2le!$yA44Znat5Nat2Z6inj_le!#9@A7!#<b%!zpe!y~&!zpe;!us&ound!#DP`3cfg01!{`a5aview!#gee4RVal!uFa9sym!%-O%1!#J3j3!~wbsentry00K!smh!wsb!v?-!#4Xa3run!{0e!uK$!t_%!#4?;6length!#6Waregs_ok!#6:b_reg!#9jechanged!soesr_pi!$Gl\!}y&sr_i!#9Mbinv!v~d4s_pc!sia9mem!#EQ_!v2+_log!#JAV7CatExec6wbytes!#IyRZ_to_le_!sc$!%7L=N00!#xJ@5bv_eq!#ds9x01!#O476!#TK$!#Tg;tra!z+c6s!$LE[!#v}7C!sB$_scratch!#>R$!tp[!#UJ$>!sx%out!#R7$!ss`@cell_write_othe!#W6a?!su-same!#3Ic:!#}L$_!%2yb!wY/BLMEM_!w^0!|XXStoreOk<!|X%_grows".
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
  Lemma mod16_mod8 : forall a, a mod 16 = 0 -> a mod 2 ^ 3 = 0.
  Proof.
    intros a H. change (2 ^ 3) with 8. apply Z.mod_divide in H; [|lia]. destruct H as [k Hk]. subst a.
    replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia.
  Qed.
  Ltac ub_align_side :=
    lazymatch goal with
    | |- ?a mod 2 ^ 3 = 0 => first [change (2 ^ 3) with 8; lia | apply mod16_mod8; lia]
    end.

  (* [comment removed for export] *)
  Lemma uw_enter6 : forall s c r R M pend copy,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> cv_WN v <> 0 ->
    getr R 10 = zw (cv_ZP v) -> getr R 11 = zw pend -> getr R 12 = zw copy -> getr R 1 = zw pc6_uw_ret -> getr R 2 = zw (cv_sp v - INF_FRAME) ->
    0 <= pend < 2 ^ 63 -> 0 <= copy < 2 ^ 31 ->
    exists R1 M1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_uw) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_uwj) M1 s6u_rom)
      /\ JUW v R1 M1 pend copy (bv_unsigned (getr R 8)) (bv_unsigned (getr R 9)) (bv_unsigned (getr R 18)) (bv_unsigned (getr R 19))
             (bv_unsigned (getr R 20)) (bv_unsigned (getr R 21))
      /\ (forall rg, reg_in rg [2; 8; 9; 10; 12; 19]%bv = false -> getr R1 rg = getr R rg)
      /\ LMEM v (mkW s c r) M1 /\ agree_out (SCR v) M M1 /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6C ()) [] "#4^np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1S1ApB1000S1Bg008AS1CQ1Cg008_S1Dp,1vg009lS1Ef6f5f4O3f2O3g00;BS1Fg00;]S1Gg00<9S1Hg00<WS1If5O1O2Q1GQ!s2%g00=oS1Jp,1vO1O2O2g00?;S1Kg00?TS1L!tC%?nS1M!sK%Q1HO3S1NO1S1OQ1L!u=%A:S1Pf6g00B<S1QQ!vG$B_S1R!v5$!vZ$SO1S1Tg00C=S1Ug00CYS1VQ15Q1TO2dO3S1W!tO$D<S1Xg00EAS1Y!ti&1S1ZO3!t>%Q1Pf7Q!t4$Q1RQ11!t/&[O1S1\Q1UQ!s}&\!s}$O2Q1X!up$!sf-8!sf-!x%%1!x++]O1S1^O1S1_!ss-_!ss=9!ss-3O1!s[-!s7%!uT&`!sc$g00FMS1a!si1:!t^1!tX&b!sq-b!sl&c!sl'G]S1dg00H:S1e!vE%g00IFS1fO2S1g!t/%F!x\$Hf9O2S1hg00JVS1if9g00K2S1jQ1b!vc'!s%/!tO&kO1S1lO1S1mO1S1nO1S1oO2S1pO2O2!t+$hQ1if9Q!sp,!sP$qO2S1r!yh&KOp,1vp,1C!s5$L\Q1Pg00M]!yi'`O2!u3$Ni!sO,!u1%g00P5S1sQ1sg00PRQ1f!sj$QaS1tO2Q!up'!sV&i!s7+Q1pO2Q!{#'S3S1u!sB-RQ!}P%vO2S1w!{:&xO2S1y!t,$SS!tW2iQ1HQ!zL+2S1z!s='s!s=+!yc-!s%%kO1!ve%{O1S1|O1S1}O2!th$S1~!tk%Q1u!sg18O1S20O2S2!|z&22O2S23O2S24g00T_!ti6g00UjS25!tn+26!tn,!s='!tn11!s/'|!tr$27!t{%!s3%8O2S29!tx%2:!tx,!sq,vO2S2;!tp&<O2S2=O2S2>g00W5!tp9XAS2?!wu3sQ!s:'g00YMS2@!sH,p!xt'!u0$7O1S2AQ!sG/i!s4+Q!z'%O!vJ$Bg00ZY!tS9[eS2C!tS6!s:&Q!#5c+!tN0H!s?0i!s4+!tF0Dg00]1!tF2G!tF%^=S2E!we,F!tI-!s=&Q!#6a&!y9'2Gg00_IS2H!sS$N!wM&!sV,!wB$I!t6&!zc+!sl+S2J!tM$!#7`'!~K/[O1S2KO1S2LO2S2MO2S2NO2S2O!sq,!u#/P!xs-!tO+!xs$Q!tW&RO2S2S!v+,Tg00_c!v+9a2S2U!ud,GQ!s4'!tm$]!#:&$S2Vg00bA!si9cOS2W!wY/!s4'!u^-;O1S2XO2S2Y!sw%Zg00d]!sw2!sz,elS2[!sz0!s4&Q!sg'\!sX2g8S2]!sX0]!sX2^!sU/hDS2_!vs,`!sX$_!sX-S2aO2S2b!#68%iQp!#68-jaS2cg00k=!s=0lJS2d!#3L,}!s<$mW!u^-2d!}r,28!sF$nd!u~/!x_%!|j+S2e!sZ$!}R&!s@-!#?~$g0101!sf4!|2,S2f!sf$!|e5!sf+1>!tn2!{n5g012K!ua/13YS2gQ1dQ1gQ1tO2S2hQ1sQ1f!s4&i!u}04g014[!t5/gQ2hQ2i!v'04g015!#9p-2e!sO-!ux44!u8+77!s[/f!s[-!um4!s[,8E!t^8!us44g019S!sR1!uR-!u84:a!sR>!u;5g01;o!sX>!u85g01==!sX>!u88>!x,-!vv'!u/,!v|@?!#7h-!v|&!sa/!w&>@g!tv1!s^0!tv8B5!sX2!tg3!v0:CCp!uV4!sa5!tA5!ty+D!~@-!u\'!t83!sg@E!#>N/G!#@s,!#8=,2K!#=n$jO2S2k!|X$Fm!s^129Q2hO2fZQ!#J~$Q1Efaf`f_O3f]O3g01H=!s>'bfaf`O3f^f[!u|$IJf^O1g01J[!sI'cfbfaO3S2lf_f\!sL$Kgf_!wQ+g01M4!yW,!#9a-mg01N?S2ng01OZS2oQ2l!sW$PoS2p!sN'!sy$R;!t>'dfcfbO3S2qf`f]!sC$SIS2rg01TMS2sf`!#AA?SO1S2t!#A9'2Q1bg01UZS2uQ2ug01V9S2v!vc%w!#Co32!sg&xO1S2yO1S2z!so%g01VXS2{Q1Cg01WkQ2oQ2q!t1%O7g01Y!w2+efdfcO3S2|faf^O4Q2rQ2sfa!#CHB1Q1^!#CA+!u4+Q!tu91!#A~%}O1S2~O1S30O1S3!s`&Q!tx'ZR!tx$|!tx-[k!tx'ffefdO3S32fbf_!tx+b!txE!w$-!tx'2AQ!w%$Q2wO1S33O1S34!sd-1!s/1[O1S35!sl1!u++]:Q2oQ32!u+-^T!u+'gfffeO3fcf`O4Q1O!u+&!#9n-!#N}%2uQ2!|{/!t-+_aQ2oQ1EfhfgffO3S36!t9'!}E+a<!t?$36fdfa!v:+!#<8,!t43!#3++!t4&bHg01cbS37Q!t-,g01e7!uA'ifhfgO3S38fefb!t3+e!#3@,!uA3Ig01fDS39Q38!vR0gYQ37!s;&!t7&i4!t7'jfifhO3S3:fffc!|c$j@S3!}'$ff!s_$:O1!~{$kK!s['kfjfiO3fgfd!sX$lW!sU$gO2g01me!sM'lfkfjO3S3<fhfe!sP$o3S3=Q2sf!#=j$g!xu,!xa'S3>O2!yG'!s%$34O1S3?O1S3@O1S3AO1S3Bg0206Q39Q3<!s_$5g021N!tI'mflfkO3S3CfiffO4Q!tD%i!tD'}O2Q!sj$2]!sj$C!sj+46!sj'nfmflO3fjfgO4g025ES3Dfj!#=e$O3g026J!sR'ofnfmO3fkfhO4Q3Dfk!#@4/3g027Y!sS'pfofnO3flfi!sS%l!#>%/3g028h!sS'qfpfoO3fmfj!sS%m!#:F53g02:!yS+rfqfpO3fnfk!{n%3Dfo!#9X53!{9%f8Q!x^&ofr!#VO$!vL%p!#RY0HO2S3EQ3B!#O902;FS3Ffs!ys$5!sd;20O2S3GQ34g02<bS3H!sX$!sV<1vO2S3I!wk%>?S3J!sVB!y^%^O1S3KO1S3LO2S3M!t|'C!t|+?\S3N!t|C1RQ1:O1S3OO2S3P!u+%A9S3Q!tTD2yO1S3RO2S3S!u4%BWS3T!u4G!u/%UO1S3VO2S3W!sf%D5S3Xg02EES3Y!sn$!spB{O1S3ZO2S3[Q3B!yr+!wc>XO2S3\!sS$[!sSC1RQ31O1O2S3]!sX$]!sXF2z!sX%^!sX$_!sXF12Q3U!~o%_O2S3`!v'%F]S3a!vk&!s`73>O2S3b!wx%H7S3c!sS%!#Qk&!s$1g02IUS3dQ1>Q1>Q3dQ1B!s%$Fg02IoS3eQ2sg02K3S3fp,2fxftg02L5S3gQ1<g02L[S3hO2S3ifsg02MgS3jO5Q!sT'1Q!sO'O3S3kO2S3lf0Q3jO5S3m!|{$g02P@S3np,1vf1f0frfqg02QIS3oQ1<Q1Pft!#aq%20Q1UO3S3!#`&$!sF41RQ2}O1S3q!sN&r!sN=~O1!sK&s!sK<11!sv$O1S3t!sS&u!sx=x!sx+v!sK=t!sK+w!wI$;Q1FQ16Q15O1S3xQ1Lg02R3S3yg02RSS3zf0g02S[S3{Q3x!sp'b!sk&|Q!s=%3p!s/'rQ!sO0T!sO&}!s=1_!s=&~!s]'ug02T;S40Q3xO1O3!s$,S41!y?$T[S42O3S4!#fR,3f1O2S44Q1Pfvf1O2!#6R&i202rgpB1120!uX$!#D3'wfvfuO3f0!xk'U;S45g02VCS!#9r$O1fs!sE%=Q1K!t;$Aftf0O1g02WPS47Q1@O1S48O3O1!sI,2f1O1Q!s<%S49!tW'11x!tV$1!{],i222M1pB012!s4$32R!s4%3O2f0!|f&rQ!#8;3Q3Ffu!#682sQ3GQ34Q3Hf!~22sQ3IQ3BQ3J!s@6!#7A2Q3N!sL$!t&3P!t&$Q!sh6S!t&$T!s@6W!s@$XQ3Y!sC$!sE3!#5l;sQ!#5[<sQ!#5E<sQ!#5/<sQ3`!t]$a!tw&!s=+b!uP$c!s=%O!#4N7!sm,t!w+,w!t/1t!w+,!s@5!w+7w!w+3t!w+,!sh5!w+'!s@5!w+-w!w+3t!w+>t!w+>t!w+>t!w+>t!w+,w!w+-t!w+,w!w+;Q!#8M6Q3eQ2s!#7m'xQ3ifwQ!#8%$!#7]$Q!#7X,vfu!#5D+xQ!#7E2xQ!#7/2xQ!#6t2xQ!#6Y2xQ!#6F2xQ!#63-3xQ!#49'!#40$z!#40-!#4&6{fzfy!#4&'Q45Q!#3x'w!#3x3xf0!#3U'Q!#3U&!#3P2!#3J&!#3D3v!zn,y!wq1w!zn,z!s@4!zn7z!zn3w!zn,!sh5!zn'!s@5!zn-z!zn3w!zn>w!zn>w!zn>w!zn>w!zn,z!zn-w!zn,z!zn<!sk+x!vh,{!t,1x!vh9{!vh3x!vh,!sh5!vh'!s@5!vh-{!vh3x!vh>x!vh>x!vh>x!vh>x!vh,{!vh-x!vh,{!vh9!~VG|Q3if{!~V<zfy!}T,|!~V4|!~V4|!~V4|!~V4|!~V4|!~VB~!~VBp+01@f~f}!~Y9{!~Y4|!~Y`z!zU,}!wr1{!zU9~!zU3{!zU,~!sh4!zU'!s@5!zU-~!zU3{!zU>{!zU>{!zU>{!zU>{!zU,~!zU-{!zU,~!zU:!si+|!vL8!x;$!vO3|!vO+!sE'!sC1!vR&!sC9!vU,!sF'!sH3!vX<|!vX>|!vX>|!vX>|!vX+!t},!s@+!v[&!s@+!v\4!~3Ep+01AQ3i!sj$!~9<~f}!}7+!sX&!~<1!s;&r!s;7s!s;7u!s;7v!s;7!~K?p+01C!~NFD!sO$p+01B!~T8!ut$!~W3!tN$!~Z`~!zr<B!zr2!wE&!zu-C!xv0!sF&!zx-!sF8!z{1C!z{2!sK&!z~;!sE&!{%;!sE&!{+;!sE&!{/;!sE&!{2-C!{2,!sC&!{5-C!{58!ss/A!vL0D!t;4A!vL0!sF8!vL1D!vL6A!vLAA!vLAA!vLAA!vLAA!vL0D!vL1A!vL0D!vL5!~YJE!~Y&D!~Y;p!|G+!}N0E!~_7E!~_7E!~_7E!~_7E!~_7E!~_EG!~_FH!sO$p+01F!~_<D!~_7E!~__!v[$!zf0F!xU4D!zf0G!sF7!zf1G!zf6D!zfAD!zfAD!zfAD!zfAD!zf0G!zf1D!zf0G!zf6!sq/E!v&0H!t94E!v&3H!v&6E!v&AE!v&AE!v&AE!v&AE!v&0H!v&1E!v&0H!v&3!}hJI!}h&H!}h?!{P%!|W0I!}h7I!}h7I!}h7I!}h7I!}h7I!}hEK!}hFL!sO$p+01J!}h<H!}h7I!}hcG!zD0J!xS4H!zD3K!zD6H!zDAH!zDAH!zDAH!zDAH!zD0K!zD1H!zD0K!zD4!so/I!u`3L!u`6I!u`AI!u`AI!u`AI!u`AI!u`0L!u`1I!u`0L!u`1!||JM!||&L!||?!zd%!{k0M!||7M!||7M!||7M!||7M!||7M!||EO!||F!sO%p+01N!||<L!||7M!||cK!yz3N!yz6L!yzAL!yzAL!yzAL!yzAL!yz0O!yz1L!yz0O!yz2!sm/M!u9AM!u9AM!u9AM!u9AM!u90P!u91M!u90P!u9/!|3JQ!|3&P!|3?!ys%!zz0Q!|37Q!|37Q!|37Q!|37Q!|37Q!|3ES!|3FT!sO$p+01R!|3<P!|37Q!|3cO!ySAP!ySAP!ySAP!ySAP!yS0S!yS1P!yS0S!yS0!sk/Q!tpAQ!tpAQ!tpAQ!tp0T!tp1Q!tp0T!tp,!{CJU!{C&T!{C?!y'%!z20U!{C7U!{C7U!{C7U!{C7U!{C7U!{CEW!{CFX!sO$p+01V!{C<T!{C7U!{CcS!y2AT!y2AT!y2AT!y20W!y21T!y20W!y2-!si/U!tOAU!tOAU!tO0X!tO1U!tO0X!tO'!zYJY!zY&X!zY?!xA%!yH0Y!zY7Y!zY7Y!zY7Y!zY7Y!zY7Y!zYE[!zYF\!sO$p+01Z!zY<X!zY7Y!zYcW!xiAX!xiAX!xi0[!xi1X!xi0[!xi+!sg/Y!t-AY!t-0\!t-1Y!t-0!sC$!yoL]!yo&\!yo?!wW%!x^0]!yo7]!yo7]!yo7]!yo7]!yo7]!yoE_!yoF`!sO$p+01^!yo<\!yo7]!yoc[!xHA\!xH0_!xH1\!xH0_!xH&!se/]!se0`!se1]!se0!sC&!y,Ha!y,&`!y,?!vm%!wt0a!y,7a!y,7a!y,7a!y,7a!y,7a!y,Ec!y,Fd!sO$p+01b!y,<`!y,7a!y,c_!x#0b!x#1`!x#0cO!$Mx$X2S4:Q1bQ1oO2S4;!$h$&bO2S4<!$qB&o!$hA+pO2!tg+000S4=!sK'!sY$>Q2cg02XZS4?!s}%f1O3pB0000i242Ha!u/$4S4@Q!sS$!sd'!s~/!sF$AQ!tg%2LO2S4BQ!t\+2L!t\+2M!t\3C!s|&!tL%2L!tL,!tF'D!tF0!sh0!sF$Eg02Y>S4F!$q/14GQ2!$tK'!s7$H!sj'Q!tT3Ip-0!s%+Q1CQ1CQ3{g02YoS4Jg02Z[S4Kg02[GS4!${z$2\0!s-&Y!s-%]:S4M!%$^%g02]XS4NQ1CQ2wO2O3Q!s3&!$Vo$O2S4OO3g02^AS4PO2Q40Q4J!$QC%^mS4Q!s5$g02_MS4R!t0%_kS4SQ1Cf2O2S4Tf1g02`IS4UQ1C!$eF$2`gS4V!s5$g02aES4Wg02aiS4X!s;'bTS4Yg02c3S4ZQ4Zg02cSS4[g02d3S4\Q!sQ&Q4YQ!sG$Q!sB%WS4]!sB:e;S4^!tq%efS4_!v_$HO2S4`g02fIS4ag02g0S4b!sA$3O2S4c!t~$gSS4dO7S4eQ!tI<h3S4f!sB7f4O6S4gg02hWS4h!sI7!s|:Q!uB9Q!u=$Q!tu&!%,>%2S4ig02i;S4jQ4`O4Q!u$%kQ!td:5O6S4lO7!tJ<!s=:!st96O6S4m!u#BiQ!w%$ibS4n!s7$!wJ%!~@$oQ10!$iW$3!u2+p!tl>!t7@`g02jES4qQ4c!st+r!u2;7O6S4sO7S4tO7!s$%Q47Q4ZO1Q4W!x]:jlS4u!tR9kO6!sf,!u5:rQ4pO7O8O8g02kP!sK,[O2S4vg02l2f0f2g02ldS4wQ3yg02m>S4xO2S4yQ1L!s9&^f0f2O2Q4xO3dg02nJ!{?%f!vh$S4zi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!$JK$8i294__x!#8f$9i2:4__p!sB%:i2;4__p!sB%;i2<4__p3!s4$<i2=4__p4!s4$=!#4f5!$|=&f0O2S4{Q1Ff2Q!%%Z%LQ1Cf!%%P%4|f!}?$}!s@$Ff4Q1Gf1Q2MO!#En%1i!sl+~f5O2S50!#:s&!sp&2!sp%51g02niS5!#6T%S53!sf,2O2S5!t&$3!t&&!#6y-pB1128!s+$9!s+$:!s+$;!s+$<!s+$=f0Q2RQ2JQ2IQ2!%'6,!#8=&p!#ZJ&bO8i2>7__arith!w;$>i2?6__sat0!s6$?i2@!s6%1!s6$@i2A!s6%2!s6$Ai2B!s6%3!s6$Bi2C!s6%4!s6$!v}$2PQ2NO2S55g02oF!tI$!#ZJ'Q2mQ2np+01fQ!$qD+fq!#=q-!$ly03>O2S56Q3Bg030RQ2m!#>&$31\S57g032=S58g033FS59!si&cg034MS5:p+01dg035RS5;!#:V$!xt$d!%750!$m;$;O1O1S5<O1S5=O2S5>!sU&!t[,!sd%Y!s5/!u%%!s@&!$n8-1!$n8,!s5/1Q30!t8%?O1!s$7S5@!tG'E!tG0!#GG&!tG,aQ40!}x$!$VU-O3O3g035oS5A!s0$77S5Bg038;S5CO4S5DO3S5Eg039@S5FQ42g03:IS5Gg03;;S5H!$ZA%!%<x%5Ig03<DS5J!$j\/!s%e3BO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO2S5fg03=MS5gQ1HO1O4S5hQ3{Q!ys$>VS5ig03?_S5jQ5eQ3ZQ2XO3S5kQ5jQ5JQ!sy%lQ4M!$dT$5m!~]&nO2S5o!sp+@fS5p!sh&3B!s`$!tV$qO4S5r!sM%Q!wZ'AoQ5qQ!t`-s!sG/Q5GQ5HQ5IQ5qO2S5t!sP/u!sP'i!to$qQ3>Q3_O3S5vQ!tb%w!sH'p!sE'!t]$!wc+!v9%xO1S5yO1S5zO1S5{O4S5|!tT-x!tT${!tI/}Q40Q58O1O3S5~O3S60O3S61O3S62O3S63O3S64O3S65Q4F!|m,1vO2S66!#E_&!#f^&2S67Q!#Ev+;!#Ev168Q4;Q4=Q4@Q!#H6+jO2S69!#H6,j!#H6+k!sh3:!#H60j!#H636;!#H60k!#H616<Q4F!$nQ16!#Jj'Y!u?,>!sh'!sH$?!s4'1!t`3@Q4BQ4CQ4DQ4E!uJ'XO2S6A!uJ-X!uJ,Y!sh3B!uJ1X!uJ5C!uJ1Y!uJ3DQ4GQ4I!tL&1qO2S6E!tL,1q!#M^+r!tL3F!tL01q!tL5G!#MH0r!tL3H!vp$e!y10I!sT'!%HG+!y-+1w!tR3J!#>>-!#>D0!s%'!#Jw%Q!#Jp%Q4R!s<$!s+%Tf5!s1'SQ1Cf4O2S6Kf5Q!#Jr'S6LO4f!s]2!sR$3O2S6M!sR/!ss,!s8%f5!sQ&5O2S6NO4O4O4Q!#Kf%!#D/9!s=<!#Em@Q4a!#I,%2}O2S6O!#Es%!#EEA!s}H_!s}$!{4$P!s}4eO8O8!t4D!#H9WQ4q!#KQ&lO2S6Q!#H?&6RQ4s!uRF!#K-O8O6S6S!s[R9O6S6TQ!#N:t7O2S6UQ!#N0/6V!saA6Q!sV0O7S6W!#NBR!wXE6U!t^+X!wM$S6Y!v=;:O6S6Z!#LiI!y<eSO2!z^+!t_9;O6S6[!tY~Q!}0+S6\!ycR<O6S6]!t3Bc!y&2^!vxH!#P^86VO6S6_!sd+6^O8S6`O8!s$'Q4vQ4z!#OE$!#O9$!#O0$!#O$$!#Nx&D4__x!#N\$Di2E4__x!#N\$Ei2F4__x5!s4$F!#OB$!#O:$!#O2$!#O&$i2G4__p!sL%Gi2H4__p6!s4$H!#8-D!#OR$2O2S6aQ6?Q6a!#8q-!#NF+5O2S6bf6O2Q1Ff8Q1Ff9!#O}/3!#CT$6c!s6&6!s6&dO!%O,'!so$3O2S6ef!}X$ff:!#Oy+!sG'6O2S6gf<!s:%6gQ1Ff>!s{&4!s{&h!sY$6dQ!#PB&Q6d!u-/!s+>!#P>0D!s+$E!s+$F!#PP:!s+$G!s+$Hf0Q1~Q2=Q2SQ2GQ2FQ2N!#KL+!#C/+!%&+'!#P}'1f9f@p!#ij&bp!#g\&mOA!#Pz&I7__sat97!s7$Ii2J!s7&8!s7$Ji2K!s7&9!s7$Ki2L8!#QE$0!#QW$Li2M!s8'!#QY$Mi2N!s8'!#Q[$Ni2O!s8'!#Q]$Oi2P!s8'!#Q_$Pi2Q!s8'!zz%Qi2R!s8'!{-%Ri2S!s8'!u$%Si2T!s8'!u%%Ti2U!s8'!u&%Ui2V!s8&1!u&%V!xK%g03BaS6iQ5DQ5fO2Q!s1&!#G]%2S6jO3eQ!#Qy+!sD$hO4eQ57Q58Q5EQ5oQ64g03CfS6kQ1CQ5>Q1C!zf$GQ3\Q1sQ5>Q5mO2S6lO2S6mQ1Gf0Q3[O2O2i2W1z!|G$W!#XU&s!s%$!%C/4!s%1!%`+-!#Q^/6nQ5=O2!sh41!%Y<$!sO-oO2S6p!#C>,S6qQ1y!|#&!#CF$Ip+01fO!%Z2%!s5+!%Tl,!sU-p+01dO2S6rQ1i!s3$Q!%g=+!s;/rO2S6sO2S6tQ2TQ2VQ2ZQ24Q2>Q2BQ2DQ55Q!%U'$5>Q!tv%u!vg$=!s4&v!{T-}O4Q66Q!#K816=Q!#H~16EQ6FQ6GQ6HQ6AQ6BQ6CQ!#Gv'6IQ6J!#4[/!#E]?!s+$6Mf3!#EN-wf2!#E1,1!s2,!#DpCh!#:[Sg03DDS6x!s1&gS6y!ta$!s+$4i!#D2%5=O2S6zO3S6{!s9&!v_%|O3S6}Q!sf$Q6zQ!s7%~O3Q4a!#dW+!#@LA!sc$4c!#f:&}O2O3S70Q4aQ6}!#@b'!#?'~!tF$8!#?',l!t>/!vtU!uJ32X!uJ%1!uJ$!vK%!vg'!~1$7!sE$3!vNI{!sl,!t0+3ZO2S74O3S75!vQ+!#=`J!#=X$!#=<%!zz/!#4+$1sQ1dQ1df1!xw%76!xl%77Q6vO2f0!~4&sf0!x+$S78Q77!}g+ef4O2!sq+f2!#R9%sQ1df3!sx&9!u}$!sn%79!sM%3Z!#y>&!#;LC:f0!#:k/!#Pi+!~=&f=f>O!up%>!s+$@!s+$!#:]$B!s+$Ci2X!#cw$!vF%Xi2Y!s6%!s^%Yi2Z!s6%!#9$$Zi2[!s6%!#8~$[i2\!s6%!#8|$\i2]!#;9$!#8{%]i2^!s7&!#:~$^i2_!s7&!#:}$_Q2HQ6mQ1GQ5>!#8$%S7:eQ7:ei2`3CfZ!wk$`i2a3HWB!s3$ai2b3CP!#T&$bi2c3CI!s3%ci2d2CS!s2$di2e3CZP!s3$ei2f5CTOT!sN%fi2g6Cflush!s6$gi2h3C!t,&hi2i5Bcopy!s5$ii2j5Bpend!s5$ji2k4Hput!s4$ki2l3Csp!s3$lp+01U!#>t'!$;}+Pp!$Fd'p!$D[0p+01Qf1p+01FO=Q7:e!#;=%1HO2S7;g03EJQ5>O1S7<O6!z],!#<^%eO2S7=!yv+!s<&lO2S7!#<%%7?!zj'Q7!s}'@!s4$=!z-+!#=?3o!#=?0rQ63g03EkS7A!sN+!$EM0!s/+fCQ!#=d$!#B=+C!#>r$!sI,0O!#Gi$W!#9u69Q6:Q6;Q6<!#:%6!#9u4!#:;-IQ6JQ!#9x6SQ!$rk$S7B!#9I+!#KCE!#7v+!#3Z>S7C!u\+f0!uU%1!s>$Df0!#a0+1!}D-I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!%yG0jQ1bg03G6S7EQ20g03GSS7F!#ho$7GO2S7!xv$IO2g03H3S7J!sd,7Ig03HVS7KQ1FQ67Q1!%lQ,7IO2S7L!#5>%!sB1!%dS$!t@$!#Y9$7MO2S7NO2S7O!t8$IAS7PQ67Q7L!s+$Og03IjS7QQ67Q67Q4wp-0Q67O2O3g03JPS7R!#7A&i!vz$!w6$1!s4%!#=W$K5S7SQ1if1f0O2O1i2m1!}o%m!sS%S7T!zd5Q4w!zP/O2Q7IQ7Ng03KSS7UQ!#N72C!uT$!tO-!s19j!sS&!t+$g03L9S7V!ty+L\S7WQ1j!ty&4O2i2n1!tu%ni2o1n!s1$oQ1bQ1b!tq&1bO2Q7HQ7MQ!tf87E!tfE!sJ$!tf+Q!ta'Q7WQ7E!t\,!tW%!tR&!x3$!vE'!x<$XQ7G!yd%M@g03MeS7Y!tV-FQ7F!tN;Y!tH'Ff0O1!t8&1Q3BQ20Q7XO<S7ZOBOBS7[O<O6!~ux!#fv$!zR%\!#fv+7MO!#fv&7N!#eJ17]!#fv/7M!#fv37^!#fv/!sh0!sF$_!#?D%!#4@2!#46-!#CdPr!#C~W!#B}28!#B}$!#D<$!$+v$oQ10Q1nO1O3S7a!#Yl&7b!#Zb:3O6S7c!#F#0!th:e!#6kD!tU/<O3S7d!tP+eO7S7f!#C_G!#CS'FQ4~!#WM&sf0!ug$S7g!&+<$7hf!#N>0!#8i$iQ1if!&#T&!#B\3:f0Q2<!#39'p+01dO!#TA$!#7ywi2p!#T%&!#9/$pi2q!s8'!#At$qO4O3O6O8Q3dQ4Q!%Qd$7jQ7j!#[1&?Q7jO1S7kg03NDS7l!#=U%dQ1X!#>o&:p+01eQ!$#8-!#~jLc!sX'!#}{Kb!#}{:Q5AO3Q5BQ5CO4S7mQ5eO!#G:%1Q3BO4g03OEQ7jf0O2S7nO3!#W2'OgS7of0O1Q6iQ7m!#y8$7pO3O2i2r2bs!y3$r!#@x5r!#@x0sQ62!#4+v!~dv7cO7S7q!}2,!#d#9^O6S7r!|LU!{z%sQ4|!#`G'!{z9=!{z0b!{z~V!$Gy&C!#Fh&!xV$tQ6jO3O1!xK4s!xK1uQ61g03P!&16,!xYy!#fB;!#wGA4!#XS0!#v^/4!#Y1+4Q6K!#v_~!#v_+1[O2S7uO!#u`2!#v_a1vO2S7v!s}4!#v_^6RQ4m!#Y&\s!s~<S!#X]:!#sxS6X!tq%6T!#s,~!#s,$!w{+S7w!t^<ZQ!#pb1!#ow+!#Y;QE!#3F%B!#oW2!s+$G!{z?6aQ4H!#o1;4O2S7xf5O2S7yQ1Ff7!#o9$!#o4$!#o#'5!#n&$7z!#=k%FQ6ef6O2f9!#nr-6bQ1Ff;Q6c!s8$7z!#50'S7{Q7z!#nN]!#nH;f0Q2:!#n?B!#n6';f>!#n62mO!#6I$!#6OwO2!#6N0tO2Q!#l%7u!#6I0wQ60Q!#k|4!$@9/_O2S7|Q6lO2!#l#$56O!$X'&W!#6x~!#6x%!#hbFTf1Q6w!#6GE!}$?7`!#f7/!~3[l!s@<m!$&Tu!|g$}!#|P07~!$,C%\!#4<r!v:'S80Q6S!#5ZP!#@f87~O6S81!#i&n3_O2O3S82Q4aQ!#hi+6Z!#g~$!#h$U!#5e:B!#~-CGQ7gQ77O2!$N,%Ff5!#5J'!#}o%Q6ff8!#55'6h!#|N+!#hH'3!uJ$!#hH%4!#hH$83!#hH%f;!#h83!#h>=!#56:!s+$Hf0!#fA%56O2Q2SQ2N!$NA%2F!&RT,e!#5P1p+0!$e-$_!#5@$<!vn$!#Dix7;Q!#dq07t!v<%!#dP&!#dE%tQ3>!#dE9w!#5[0|Q5~Q!#d@,56Q3B!#8,,!s/&f!#6$&!#ks+!#d@'!sI+!#d@~Q7CQ!#bh$!&C`&!#bh~!&W<-7IO2Q7J!s7/Q!#b6$2FQ1i!sO1S84!{>%!sB3NO2S85O2Q7PQ2FQ84!s+$5Q7QQ2!sT$!#an$2FO2O3Q!#ai<7T!wc5!#]x&!v8'!#a?%Q!#\w}7\Q7]Q7^Q7_!#AN>!#T;$4JQ4KQ4!yD$!$g=$3AO2!s7'O!$gQ&v!#4h$6O3Q!$gI0!$CR=!#K136L!$Bt'6N!#}7-O4O4S87!#QbZe!#]H`6UO3Q4qQ!#]&+88!#;WQ6VQ6^!#:w<6Y!tp<rQ6S!#:H&!#=q[7wQ6T!sd\6\Q6Z!#JJx!#}/%!w0%!$$s$nO2Q6zO3!$$g$89!#Os,k!#~m'S8:Q!$>ZF!$;w,7f!$;rP!#<6,!#J{$F!#<BA!|YA1FQ4{!#aG,f!&fY'8;!#<G%4|!#qx&!#Jk$8<O!$:l01O2S8=f!$|A%4~f6!#<l&!#J}&f8!s0+:O2S8>!sc$GQ6pf5O2S8?f<O2Q7!tW%G!$<Y%Q1if5!#bT2!#KHT!$:pAf0Q1yQ23Q2=Q2RQ2N!#KE,Y!#=62!$df7ap!${G&ep+01fp+01oO?!x%$!#9Aw!s+$!$j>$!#cp/!#ch-7kQ!#c[37p!#=Y$!#al$Q!#a`+Q!#a[0{O2O3!#KW%!#aR6|!#>,0!$Zg'!#L&~!#L&3!#[yA!$5N9S8@!#mv]g!#L3~!#L3J6V!#KS?!$Q6=r!#J|,!#4RPr!#4NQ!#IX[FQ4~f2!#IT551!$HE&7Q1FQ8=!#IY+O2Q6c!#WX+8AQ8A!#3&E!#I0D2RQ2O!#H}+2N!~^5!#W;,mO;!v+$!#f_~!#f_+{!#W7%!#f\5}O4eg03R?!}W%O2O6!s$1g03R`S8B!s\/!$f%%hQ65O3O4S8CeQ8Cg03Sh!s?$!t1'dQ7mO3!sU'}!s/'!$fj'!$gU'!$h$'!$h['!$i,'o!t<,!$g%'!s$1S8Df0O4Q!tr+dQ7mQ8DO4S8EeQ8Eg03U7S8!#r'$=!%3o%fQ3|O2S8GQ1XQ5>!',3'!sI1}O2S8HQ1ZO3S8I!sG5!&H/%\Q1UO3O2S8JQ!$3y$dO1O3S8K!sz6~O2S8L!sN&c!sN%M!t%<!'0Q'!t-%N!t}$@!s\%OQ2cO2S8PO2S8QO2S8RO2p+01[Q8FQ8IQ8R!z0$!s4$KQ8Qp+01^!s4$MQ8!%=@%8FQ!so$p+0!u>%4!s$'!tb,!vD%!#u>'f!#u>YdQ!#u>Rc!#u>H8SQ5lO2!x318H!u'&8SQ5e!sD4J!sD-JQ5xO1S8T!sL4L!sL0!$o+%zO1S8UO1S8VO1S8W!s\4N!t&1yO1S8X!sL&2c!#4:+S8YeQ8Yeg03URQ8S!y8&{g03V[S8Z!#w?$W;S8[O2S8\g03XDS8]Q1CQ8[Q1bQ5lO4Q3{Q8\Q!s=,TQ5e!s=6\Q8T!s=6_Q8W!s=6!z7&8XO4Q40Q8\!wK/S8^O3S8_eQ8!yt$!#Bi&Q5>O2S8`Q1iQ5>!#DJ%a!#D1'!$4[2!sE$bO2S8c!sH'>Q1!&{:-!sH$dO2S8e!sH&!$Nj'eO2S8f!$NU%e!sQ&gO2S8h!sQ/Q5@O2S8i!ta$@!'#{$8jO2S8k!sM&!#S11!so%lO2S8m!sE$b!tg$t!|{&nO2S8oO2S8!sN$qO2S8rO2S8sO2!|[$`Q8a!#{E~!#{Ek!#LC>!#Kz%!%3:'8t!#{r$8u!#>I+!#tXD!$O6%cQ6zO3S8!#t[&!#|6R!#Is$0O2S8w!#J_$x!$2J&6!$,;91y!#HW'p+01g!#|?~!#FI|!x^p7c!xxX!$2v$!#V6,yQ4gO7O7S8z!xzI8v!sh0!xlJ!#DC$!#Cw+Ff1!xz$if0!}Y&{f!#6C%|Q1iQ76!%Fb28!#CA-f0Q1xQ6q!y,2!$`K$!#rux4!~m$cQ8sQ8FQ67Q8b!~v~!~vU!$-v-e!w\IS8}!t=&7sQ7i!w35S8~!$-M4e!}4~!}4~!}4~!}4/7b!|_'90!wW+8y!|5a7h!|'&91!$<?$!|A$9!|,?2<Q26!w~2!|,~!|,&eQ8r!|,$>Q8d!#gQw8}Q!zS%3!#?>'p+01f!#8a~!#8a~!#8a~!#8aH70!#7w/!z}+3!z}l1iQ78!zr$!{,'4Q!z{A2Q1z!xN2!z{~!z{&hQ8q!s/$fQ8g!#Cz~!#CzkeQ7c!$8<1!#8FG95!#Bm+4{f1O2!#8M896f0!#Ha$24!#<~$+024p+01j!|~~!|~{!|{s8y!wB-!|2L!|%-8{O2!{o8!#~z$1H!w5$!w<~!w<0!{l&kQ8p!s/$iQ8j!#eB4!#d}$!$a$I!$@/,5@!$p$,!vE9Q8if!$i\$>Q4wg03Xdg03YJ!s_$8FQ8mQ8oQ8FQ2FQ8l!#hA~!#h;=!#gl\!#xB<g!#g-U!%]x>mQ!%[8K!#fj-4eO8S97!#fka!#fY8!%XW+4}!#f`$!%Wu,53!$@;1!{r-!%W>BO!%W>>bp+020O!$pj$!#>Y~!#>Yu!s%2Q1!$%?F@O2Q!$%%>!$$@\!$ID;!$#`TS!$#`?!s\;X!#~o$!%=gc7wQ!%<r]6\Q6]!sd\8:!$a0:=O6!}bP8y!#~z~!#qd&i2s4__p!sp%s!zVH1Ff5Q1FQ!$#&&f6Q!#~t,8=f7O2!$<R,!#~N$6b!%:N&8?f>!#~N%if5!%v>3!#r;E!%:1S!s+$s!#~K/SQ2NQ1NQ2F!#~QSbp!#~L/g!#40$!%:A%!s+$!#=Mw2bQ8n!s/$`Q2a!#4D~!#4D/!#;nvg!s@<l!#<J>m!~t`!$WTV!#=4<!$4I$!#56SZO7Q6[!#56&S9!$ZW+97!#|so!~,$i2t4__p!s^%t!xMB1Ff2Q1Ff!&&|${f4!}v&!~?$1Ff7!#}C+8!~L+54f9O2!%E{+S99Q8A!$1]%3!$GQG!}rH!s+$tf0!$GL22aQ2^Q2\!}`-_!}`,_!#>`,=!vg$!#>`~!#>`~!#>`$!}B~!}BPmQ7e!}BI98!#;8M7e!$,`q!{k$!{cTf4!#i'$!$9S$!{j$!{<&if3!%dT3!{<x`!{<~!{<K!#9l$6tQ2c!s/$rQ6s!#`~w95Q!#W+,3!%fF$+023p+01i!#W+~!#W+T!u3/!uQ5!#W+y!$~EO0Q1mO!&,a,9:!}\-9:!#WiT!#qw$!&>Z$!#hh$rO!#WwA3!x/~!x/0O4!$/#/!$/,,!+$A'3Z0S9;!$//%g!$//Ye!$//Sd!$//H9<Q5bO2S9=!v|$Q9=!%Q:,!$%H'9;Q9<Q5cO2S9>!sO&>!sO>dO2S9?!sO&?!sO>xO2S9@!sO&@!sO>yO2S9A!sO&A!#5q%!sO7zO2S9B!sO&B!sx=8UO2S9C!sO&C!sx=8VO2S9D!sO&D!zH'!$0d-!s$%S9EeQ9Eeg03[5Q9<Q3{Q8ZQ7YQ1CO2S9FQ8]!s4%Q5bQ1p!$/i$!s=0c!s=9d!s=9x!s=9yQ2Y!s=6z!sT88U!sT88VQ1r!$1>$9FO1S9G!y]3S9HO2S9IeQ9IQ1UQ2ceQ2ceg03\?!{S&h!{SZf!{STe!{SHQ9GO2S9JeQ9JQ8Fg03]IS9K!$=[%h!u+&i!u+Zg!u+Tf!}YJLQ8]g03^RS9MQ3yQ5nQ42O4S9NO4S9OQ1FQ!u<-!sU$Q!sP&k!sP&PO4S9Q!sP?v!sP&RO4S9S!sP?jQ!&+Q%8O1S9T!$S}$9UQ4xO4S9VO4S9W!sfH9O1S9XQ9TO3S9Y!sf&ZO4S9[!sfG3KO1S9\Q9XO3S9]!sf&^O4S9_!tNH:O1S9`Q9\O3S9a!sf&bO4S9c!sfG2yO1S9dQ9`O3S9e!sf&fO4S9g!u6HUO1S9hQ9dO3S9i!sf&jO4S9k!sfD5mQ9hO3S9l!s^&mO4S9n!$9%$9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2!$xY/!#5L'6lO2S9w!$xK$2YO2S9x!$xN'8FQ!sA$Q5>!sB&y!#Bq_!#@^-!#@Rf!$8|QxQ!$34$72O3S9z!#@A'{!#u;J|!tx&!$8n'1sQ76!%T2$9}O2S9~!#uJ5:0!$9#4iO3S:!$lP}S:2!wpz!ws]!$7uMaQ!%DI+:3!#~jX8|Q1GQ76!zx%:4!w`5!#MJ$!$7`7iO4S:!t9%!#Dxz!$uB&!}A+!%C1$9L!%Zz$:!yn&:7O2S:8!sJ$sQ:6Q1HO2!uJ&9O2eg03_YS::!s_$nO2eQ3yp-0g03`_S:;!#3M%9NO3g03a<S:<!#3n,g03bAS:=!sL-S:>O4Q!sv%:>O2n010!s#$20101eQ9Oe!~v$QQ9vQ8!u2'3[O2Q!%r1$2YO2!#3+~!#3+S!$9~-!#3+D!%h7+!#L%N7s!x3+f1!%_Z%!#K{7!$3+1h!$%+~!$%+_!~`v!$1w,!$2^@1!~`0!~]Y94!|A%f!+&p$!&>'2!$2?Dh!$2?~!#PE%!~V2eO2S:?!yU&!~P'?!u6,O2e!}P&5k!~H+Q!~C,PO3Q!~>0Q!~9,PO3S:@!~9,@!~96Q!~9%SQ9u!~9,56!tZ%7|!~9~!~9~!~9,!%2i2>O2!#W_'!~L_>!~L=!$F#0g!~L~!~L~!~LZ0!#>-I2!~Lg1!~L+3_!~LF!$Eb3g!~L~!~L:qO2S:A!yU&!~L'A!u6,!~L-v!~L7R!~L>RO3S:B!~L,B!~L6S!~L%WQ9t!#J:3!t|-5>Q9TO2S:CO2S:DQ9x!#Y/%GQ!#Ou$2S:EQ!&dT%3b^S:F!tb&iQ1XQ:CO1S:Gg03c^S:HQ1dQ1H!sx$O1S:IO4Q4xO3O2!#K;-1FQ:DQ9!&0;%!t+'Q!t#+hQ:G!$y-$4xO3S:J!#4E~!#4EU!$'3:t!s@<yQ!%e<$S:K!|D,!#ou9!#LXM!#5?$!x,%LO3S:M!#G|'NQ:3!$^iT8w!s+${!%e2$S:O!yA076!t:&PO2S:QQ:4!#f9:x!#L|4!|L%!#5qx8!y\$:JQ!$>|_:LQ4a!%Gq+!$>t;:E!$>t&g03d>S:S!zv,CQ3B!#SJ~!#SJ^:N!x}P8xQ:Q!xM5Q!#R6~!#R3~!#R3~!}H%:MQ6PO3S:T!#;9e!#R>$1sQ:PQ20!#;:AQ!#R'~Q7Kg03eNS:UQ2!+XP%3B!#:r%!+Xh&0O2S:VQ7R!#hB%:UQ7FQ1Gg03eh!s]+!sU'!%{^%!,'V&!%y<,!}ya!%bz%!s~+4aQ!&Zc,!~-;V!~-'O4S:WQ1=!#5L%:C!'3F$f!uS$!&by%:X!w[$CQ7GO2S:YO2O2fnf1g03fJS:Z!sb31O2S:[O2S:\!se$[Q:YO2S:]!#;D%!s<'!s{%2!$E{%S:^Q7PQ:\Q:]!sJ3!%G8,20O1S:_O2S:`O2Q7SQ:\O1!%Gf@:[Q:[!wH&!tg%aQ:YQ:`!&$'81s!&%kEs!sS&!&$'41s!&$'8S:bQ:CQ:!sZ':CO2Q7GQ:_Q7ZOBO<O6f0O4Q:^!~r}!$':0!$/07!&F64!%H'%K!%lX/!s2/2!%He6M!sI/O4S:c!$00Z!#:`?MQ4aQ4i!{X+!|:@iQ4qQ:T!#4T&!%Etw!&EB/9O2S:!#5l&!%lY~!%lY6!$%G:~!vqBd!&bD1!$<UQ80!%mGR!%^O-!w8V!${{$8v!%Is$:e!y$T!#:j%eQ6~!#SE+!%^|%S:f!$IuY!$ThI!$5U%!#;A%1df0!%^0$:g!#EQ%h!%Il$if1Q1sQ:h!#9p%iO2O2Q!%mu6hQ!%mh,7x!%mh1!%I>+dQ83!&IX$:j!%II+1sQ:jQ6v!sU%!$6h4S:k!$6q9!%mpA!$6e%!%mg3!$6b'!#94$AO!,<C+f?fHp!$IY&5O<S:l!#:U$!s+$!#>3qi2u3Hx!#;^$uO2i2v2Hx!w~$v!#8C$O8O4!#i]1!#JI,:!#JI&mO2Q:9!#OP<1XQ:mO1Q!#P9/e!#RW19UO4!#S#4V!#S#=VO3S:n!#S#+n!#S#5W!#S#$[Q9sQ8!#Rs4XO2S:o!#@u$:!$,%/GQ!#{/$2S:p!uH9oO1S:q!#Qz-r!#Qz~!#QzU!#Q?w!vQ$sO3S:t!#Q?'u!#:QF!#GR+!#QiP!#QW5!tR$vO2S:w!x$$P!x$&!#L86!#QJ~8FQ:pQ:r!#QJasQ4aQ:L!#FBCp!$i@'!#QE-o!#QE~!#QEbu!#}-I:x!#QH,w!#|p6y!#QK~!#QK~!#QK~!#QK&t!#QK%z!#QK[S:{!#QN6v!#QNDS:|!#QQ~VQ!#Nm/oQ!#Nc1o!#Nc%}!#Nc&Q!#N^+o!#Lk%~!#NT&}O2S;0!#:H%~!#N0,o!#NT+;1Q7PQ:~Q;0!sJ3:_O2S;2!#ND%~!#NDH:aQ:}Q;2!#N9_:b!tN$o!#M`&o!#M`8;1!#M`~!#M`C!#L`yt!#L`Tz!#L`4!#FU~!#FU4:g!#:E$;3!#FK/;3!#FK$;4O2O2Q!#E0ZQ!#DE~!s+$u!#Ty%!#D80!#D05!u[$5!#Ay%m!#Ay,!#An9;5O1Q!#m[$9T!se$!&r_$!#DE:Y!#DE6Z!#DE=ZO3S;6!#DE';6!#DE5[!#DE$_Q9r!#DE6\O2S;7!uJ&o!#DE1\!uj&8!uU97O1S;9!#DE,;:!#DE~!#DE~!#DEN!vQ$;O3S;<!#DE&;=!~6G!#DEm!tR$>O2S;?!x$$v!#DE~!#DE@;8Q;:!#DE`;;Q4aQ:s!#DEB;8!#DE6;7!#DE~!#DEa;=!#DEI;@!#DE+;?!#DE5;A!#DE~!#DE~!#DE~!#DE%;<!#DE$;B!#DE\;C!#DE5;>!#DEE;D!#DE~!#DE0;7!#DE1;7!#DE$;E!#DE4;7!#DE$;F!#Cc%;EO2S;G!#81$!s<+!sl%!#DE+HQ7PQ;FQ;G!sJ3!#DE$I!#DE$;F!#DEK;EQ;I!#DEb;7Q;7!#DE%;7!#DE9H!#DE~!#DE~!#DE=;<!#DES;B!#DE~!#DEJ\O2S;J!#DE0J!#DE%K!#DE~!#DE~!#DE2!u[$L!#Ay$;5!#Ay,!#An:L!#DE+X!se$!#DE@]!#DE6^!#DE=^O3S;M!#DE+M!#DE5_!#DE$cQ9q!#DE6`O2S;N!uJ&7!#DE1`!uj&O!uU9NO1S;P!#DE-Q!#DE~!#DE~!#DEN!vQ$RO3S;S!#DE'T!~6G!#DEm!tR$UO2S;V!x$$>!#DE~!#DEAOQ;Q!#DEaRQ4aQ;;!#DECO!#DE7N!#DE~!#DEbT!#DEJW!#DE,V!#DE6X!#DE~!#DE~!#DE~!#DE&S!#DE%Y!#DE]Z!#DE6U!#DEF[!#DE~!#DE1N!#DE2N!#DE%\!#DE5N!#DE%]!#DE&\O2S;^!#:U%]!#Cy,N!#DE,_Q7PQ;]Q;^!sJ3!#DE$!$1&%;]!#DEL\Q;`!#DEcNQ;N!#DE&N!#DE9_!#DE~!#DE~!#DE>S!#DETY!#DE~!#DEJ`O2S;a!#DE0a!#DE%b!#DE~!#DE~!#DE2!u[$c!#Ay%L!#DE-!#An9c!#DE+\!se$!#DE@a!#DE6b!#DE=bO3S;d!#DE+d!#DE5c!#DE$gQ9p!#DE6dO2S;e!uJ&N!#DE1d!uj&f!uU9eO1S;g!#DE-h!#DE~!#DE~!#DEN!vQ$iO3S;j!#DE'k!~6G!#DEm!tR$lO2S;m!x$$U!#DE~!#DEAfQ;h!#DEaiQ4aQ;R!#DECf!#DE7e!#DE~!#DEbk!#DEJn!#DE,m!#DE6o!#DE~!#DE~!#DE~!#DE&j!#DE%p!#DE]q!#DE6l!#DEFr!#DE~!#DE1e!#DE2e!#DE%s!#DE5e!#DE%t!#DE&sO2S;u!#:U%t!#Cy,e!#DE,vQ7PQ;tQ;u!sJ3!#DE$w!#DE%t!#DELsQ;w!#DEceQ;e!#DE&e!#DE9v!#DE~!#DE~!#DE>j!#DETp!#DE~!#DEJdO2S;x!#DE0x!#DE%y!#DE~!#DE~!#DE2!u[$z!#Ay%c!#DE-!#An9z!#DE+`!se$!#DE@e!#DE6f!#DE=fO3S;{!#DE+{!#DE5g!#DE$kQ9o!#DE6hO2S;|!uJ&e!#DE1h!uj&}!uU9|O1S;~!#DE,<0!#DE~!#DE~!#DENhO2S<1O3S<!&t0'<3!~6G!#DEm!tR$4O2S<5!x$$l!#DE~!#DEA}Q<0!#DE`<1Q4aQ;i!#DEC}!#DE7|!#DE~!#DEa<!%=kIS<6!#DE+<5!#DE5<7!#DE~!#DE~!#DE~!#DE%<2!#DE$<8!#DE\<9!#DE5<4!#DEE<:!#DE~!#DE1|!#DE2|!#DE$<;!#DE5|!#DE$<<!#Cc%<;O2S<=!#81$!s<+!sl%!#DE'<>Q7PQ<<Q<=!sJ3:_O2S<?!#DE$<<!#DEK<;Q<?!#DEc|Q;|!#DE&|!#DE8<>!#DE~!#DE~!#DE=<2!#DES<8!#DE~!#DEJhO2S<@!#DE/<@!#DE$<A!#DE~!#DE~!#DE2!u[$!$y<%;z!#DE-!#An8<B!#DE+d!se$!#DE@i!#DE6j!#DE=jO3S<C!#DE'<C!#DE5k!#DE$n!%t4%1!%XO&;|!#D20!%Z/$2S<D!uB86lO1S<E!#D2-F!#D2~!#D2w9{!}5G!#CD`9~Q1GQ<4!#C-~!#C-@<DQ<F!#C-`7!v#$<1!#C-B<D!#C-66lQ3BQ!%ZN~!%ZN~!#?P&9z!#?P%G!#?P]H!#?P59}!#?PFI!#?P~!#?P06l!#?P16l!#?P%J!#?P46l!#?P%K!#?P&JO2S<!+0'%!s<+!sl%!#?P+MQ7PQ<KQ<L!sJ3!#?P$N!#?P%K!#?PLJQ<N!#?Pb6lQ6l!#?P%6l!#?P9M!#?P~!#?P~!#?P=9z!#?PTG!#?P~!#?PI5mO2S<O!#?P0O!#?P%P!#?P~!#?P~1FQ!%d?$<B!#=+,!#<y9:7!#?=+h!'^T$!#?=?l!#?=6m!#?==mO3S<Q!#?=+Q!#?=5ne!&+g5O4O4g03g1!s~/!&#+$!t%$O2S<RQ9NQ3{Q<RQ9P!s/'R!s/'V!s/'Z!s/'^!s/'b!s/'f!s/'j!s/'mQ40Q<R!%z#4O3O3S<SO4S<TeQ<Tg03h;p,2fxQ2sg03iHQ9GQ40Q8ZQ8[Q8[O2O1!s6$[!%{>'3kQ!%{,'Q40g03jLO1O5S<UQ5`Q3{Q3yQ42!s/=xQ40Q3y!tl,S<!u]$1?!t5$g03kRS<WQ5q!tB&!s>%Q<WQ5{!t]%!s9&!si%S<XQ8^Q9HQ<Sp+01jQ!%~%RhQ!%~%RgQ!%~%9S<YQ5A!%~&$Q3h!,M#%iQ3jg03lXQ5g!+\H6!s2/1Q5?O1S<ZO!+]56<[O1S<\Q3{Q8[Q5J!%Bj%!s4$8X!s/%g03mbQ5lQ5gQ4M!/6s$<]!%BD$!s]'33!s]+5JQ34!s40?!s40@!s40A!t=,T!s/'W!sF'{!sA35e!sa,5O!so/5P!s40Q!s40R!s40S!s40TO1S<^!s7'q!s@-VO1S<_!s7-WO1S<`!s7-X!sp0Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s40a!|Z,O3!s$aS<a!'=<$nkS<bg0402S<c!&#/%3BQ<`!&1z$<bQ!s=%9h!s=$_!s=3d!,1#&UO1!sB3`!sY$^!s=3\!sY'K!sY5X!sB&3B!sB5TQ3B!'=d'<b!u{3S<dQ2uQ8V!vR%!&5u2!+fOB!s%~!s%O5<!}m7!s$=S<e!sKE!s$AS<fO1S<g!&967!s=8d!s=9x!s=9y!wC&<f!t<%h!&9C7!sa78UQ!sT78VQ1RQ!uo$!sB42v!sY8!%PL&!sB8w!s=833!s=94!s=9?!s=9@!s=9A!s=9B!s=85K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9!x[95V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=%!&Ae4!s$c!t8$MQ5n!s/'k!s/'v!s/&9U!s/'Y!s/']!s/'a!s/'e!s/'i!s/'lQ40Q9M!#7D4i!tG,!#F>$9MO2S<jQ!&:$$!tI%5n!u{%!s=0k!s=%40Q<j!s~%Q<i!sn&!s%&[Q1CO2S<kQ7YO2S<lQ8[O2S<mQ8]Q!s4$!s/$kQ7YQ8]!sV%!,C$$O4!#_j$5{!tH&!sYAeQ3Z!sY+q!td&!&QV$3O9S<nQ8DQ4wQ8Zg0419S<oQ4Q!'[<$2S<p!sy$!s9+Q!sU$O4S<qO2Q1LQ<pg042CQ2sQ!#G4$4xQ<VQ<Xg043EQ3h!#F#$g044RS<rQ1CQ<YO2Q<SO5Q!'\L&8Q<qO3dQ4yQ4wQ1=Q1XQ3hO1O2f4f3f2f1f0OL!,kY+1Fg0452S<s!&F0%k!&F0YiQ!#G,RhQ!&F0G<tg0468Q<nO1S<u!,jP&3x!#O6%!/#\$47=g048FQ8^g049OO2Q<!,lF$42O3S<vQ!']6&f2f!wU$w!']B%mf!,kz,i2w1rpB112w!v9%:SS<x!#N@%jQ<tQ<!zc$!,n{2k!#Hz%jQ!/,%/0!'Y@%!u:$;X!u:&yO2O1g04<[S<zQ<t!s_$g04=c!sG&{O3!sn$!#Q:$O2i2x1RpB012x!,vd-1FQ!w}+l!w}Zj!w}Ti!w}J|Q!ws0!wH+!w?+nf!,p;2w!uI$!w5'kQ<|!w5:l!w5&k!w5:|Q!w'%Q<zQ<|!ss&!vt3!vo%!,tLIn!t@&m!/2-$<}!,tO9l!te&!,s>,n!,tO6n!,tO6n!,tO6n!,tO6n!,tO6n!,tOC20!{b%~O!,tR?21!sR$p+01o!,tR;m!,tR6n!,tRY!{42n!{4Zl!{4Tk!{4I=0!{4=!vl2!{'1mQ=0!{'/<}!zl4=0!zl-=!w<$m!zl5!v>0o!v>Zm!v>Tl!v>J1Q<uf1!v>5!z8+1!~LBnQ=1!~L:o!}2&n!~L11!v^'1!v^/!zZ$n!v^3!~DI22!t8%21!~D%=2!~D9!|%&!}3/22!~D622!~D622!~D622!~D622!~D622!~DE4!~D$=3!~DB5p!'BF%23!~D;21!~D622!~DZ!z~'21!z~Zo!z~Tn!z~HQ<uf3!z{51Pf6f1O2Q!vi2!zx021!uK&2!uKY20!uKTo!}KJ4!|_/=2!|H+4!|H'4!|H/!xx$1!|H4!v257!#mG$!z%$5!~5A22!v;&3!v;Z1!v;S20!v;J5!#3t823!~b&2!#3t05!vR'5!vR/!|Q$2!vR1!#3rI6!t6&5!#3r%6!#3r9!}W%!~a06!#3r66!#3r66!#3r66!#3r66!#3r66!#3rD8f!-4aC29!sO$p+027!#3o;5!#3o66!-4aZ!zo19!zo-7!zoB5!zo&6!zoZ4!zoT3!zoJ7!~+06!zX+8!zX'7!zX/7!uC%!zX1!u_/6!u_&7!u_Z5!u_T4!u_J8!}P:7!|@&6!}P19!uv'8!uv/!z,$6!uv/!}NJ:!t4&9!}N&9!}N:!{6%!|=0:!}N7:!}N7:!}N7:!}N7:!}N7:!}NE<!}NF=!sO$p+02;!}N<9!}N7:!#>?Z!z;'8!z;&9!z;Z7!z;T6!#>GI!|q-9!yy+<Q!+2_,2:!u'Z8!u'T7!|@J:!{`/!vw&!{`0!{K3;!{K&:!{K&;!ua+=Q1XQ<[O1S=<g04>gS==Q!s%4!sb%:Gg04?jS=!,{1$@O2S=?O3Q:qQ!s9%!zr/;!|'&O2O3Q;9!sH9r!sH,P!sH9s!sH,g!sH9u!sH,~!sH9v!sH+<E!sH9w!sH+!v`%S=@!$4['!y4&!vQ2!y4+;!y4Z9!y4T8!y4JAQ<\!y4+!}v%Q<d!y4><!y4&;!#6g0>Q=<Q!x|;;Q:GQ!xl=<!xlD<!xlD<!xlD<!xlD<!xlD<!xl5!#56$ef0O1Q=@g04@gS=BQ1!#@,$16f1O!'rV$LQ16f2O1f!#MM%L!xw$of3f!#7h$!/a{$O3S=C!sz%!sI,2f1!sI%2f0!tI$!ss%3O1!sA$!tR&S=DQ=!+fy$6f4O1!t$$!sB&g04AE!#f`%3f0n20!$3-&12!s-%0i2y2b!#77$yi2z2b!-=X$!,cK$oS=EQ!uM4=!$7O$y!s+$z!s+$oS=Ff0!vP$QQ1<Q<[!/e8$=GQ=<!$=V%<[O!+xf&!v{%=G!#:b'=<O2O3dO4i2{1HpB212{S=H!#C6&!sz,Q1V!s2%O2dO3Q=<O3S=IQ6kQ1=Q=<Q1=!zz5>!zz&=!#50%J!z}+@f0!z|<=!z|A>!z|&S=K!{#=>!{#&S=L!{&=>!{&&S=M!{,=>!{,&S=N!{0=>!{0&S=O!{3=>!{3&S=P!z6%Q!{9&i2|1b!xe$|f1Q=Gf0O6!vk5=!vk&<!~g1?Q=G!vi<<!viA=!~gD=!~gD=!~gD=!~gD=!~gD=!~g5g04AiS=R!#DvF@!vZ&?!vZ&!#Ds7>!t7&!tE-@!z&+S!s>3!yu&T!s>3!yh&U!s>3!y[&V!s>3!yN&W!s>3!yA&X!#E,=B!#E,EC!sO$p+02A!#E,;?!#E,6@!#E,Tf@Q=R!wL>?!wL&>!{$1AQ!/wB'!w]0A!w]%!{/&!v=/?!#IR6?!#IR6?!#IR6?!#IR6?!#IR6?!#IR;1PfC!#R$,A!wQF!wL%!vz$!wQ<>!wQ7?!wQMQ=QQ8!wA'!#6n-Q3lQ!#3w'!w'-@Q=Qp!#K@'Q=KQ=LQ=MQ=NQ=OQ=P!up8B!up-@!upF!uk%!uA$O3Q=Q!uq8=!s?&!ur1>!ur/!s?'!#5F;?!#5F4=S!#540=T!#4z0=U!#4h0=V!#4V0=W!#7S$Y!#4G+=XO2S=Zf1O4!th&!wY7Q=EQ!#=201!0<g1!0</0!$Cn9=!#=g&\Q1XQ=[O1S=]!#=o%=!#=o3\!#=o+]O!#=o$!#=j&^!#=j/=!#=j,=!#=j&]O3S=_g04BCS=`Q1=Q=\!#=o7@!}Q%?!~#1B!#Ej&!vJ%Z!#C:,012|Q=HQ=IQ!t#&G!t#8AQ=\!t/$!#>p%a!t'+C!#>p=@!#;,@A!#;,CA!#;,CA!#;,CA!#;,CA!#;,CA!#;,,S=b!v]2^Q=_!#BO&]!v]8B!w^%A!w^1D!#>a>A!vZAB!vZDB!vZDB!vZDB!vZDB!vZDB!#JJ6012|f3Q=\!#B2,!yk/!v8$!w-'f0i2}3Hms!|A$}!|G%Q=<f0!,v8%{Q=]!s3,g04B_S=c!#5k%@!02K-!0m1%20!|h%3xeS=dO2S=e!#QV/>!#QVY<!#QVS;!#QVGg04C=S=fQ<aQ=d!vj$1!+gE$2<O1f<Q=dO1!$4;'!s=&O2S=gO6!#3e%!uX$!s@'3Q!v=+A!v=&3q!v=,3q!v=-hO2S=i!v=0?!v=Z=!v=T<!#]$H!v8&h!v84=Q=hO1Q!u~/i!u~9B!u~'t!u~-t!u~-jO2S=k!u~0@!u~Z>!u~T=!u~Pj!u~+!tZ+O1S=lf>Q=j!y?+=lO2S=m!v8,kQ=l!v1/CQ1c!ur%nO2S=o!ur0A!urZ?!urT>!urPn!ur,!%>G$<]O2O1S=pf?Q=n!ut,pO2!uq,oQ=p!uq/DQ1W!uq%qO2S=r!uq0B!uqZ@!uqT?!uqPq!xe-E!xe,sf@Q=q!uo,s!uo/rQ=sO3g04DBS=tp!0]v%!u\%!#:67B!#:6&S=u!#:98C!#:9'S=vO3S=w!#:?8C!#:?'S=xO3S=y!#:E8C!#:E'S=zO3S={!#:K8C!#:K'S=|O3S=}!#:Q8C!#:Q'S=~O3S>0Q6l!sN9!#:W%S>1Q!v;4}Q;|Q=~!s?5{Q;eQ=|!s?5yQ;NQ=z!s?5wQ;7Q=x!s?5uQ:oQ=v!s?3!wN&CQ=?g04E_!#H~/BO!,j9wQ!$z`A!$qE>!&oH$!'4h'!$q6@!|J$GQ1dQ:g!&l[$>2Q:hO2pB1128f0!-Bo+1S>!,i<~1GQ6uQ:CO2eQ1GQ2h!s2&!v|~!v|XTQ4aQ!+pI'!v|H:iQ:g!vq'Q!vd~!vd$1!'&k$FQ<rQ1@Q=?O2O1O2S>4Q5>!v|&>4Q1gO2eO9!z|~!z|_t!v~O>2Q;3!v~~!v~16uQ:o!zd-o!zd~!zd\z!zdU;4!zd~!zd8o!zd-v!zd'5!zd-5!zd~!zdf!&Tl'!zdLJ!zd~!zd4;7!zd,!s2%!vd~!vdW!&N%$!zdRK!zd~!zd7;7!zd-x!zd'6!zd-6!zd~!zdgS!zdSa!zd~!zd5N!zd-N!zd~!zd\Y!zdVb!zd~!zd8N!zd-z!zd'7!zd-7!zd~!zdgj!zdSx!zd~!zd5e!zd-e!zd~!zd\p!zdVy!zd~!zd8e!zd-|!zd'8!zd-8!zd~!zdf<2!zdR<@!zd~!zd5|!zd-|!zd~!zd[!%e-$!zdQ<A!zd~!zd8|!zd-~!zd'9!zd-9!zd~!zdf!+0y'!zdLO!zd~!zd46l!zd,!s2%!zd~!zdXG!zdVP!zd~!zd76l!zd,>1!zd':!zd-:!zd+!$#K1BQ==Q>0Q<EQ>1O3O3S>;eQ>;Q8!$%H'F!#v%;C!#bq'><!#bq8D!$2N&>=O2S>>O3S>?!#bt8D!$2a&>@O2S>AO3S>B!#bw8D!$2t&>CO2S>DO3S>E!#bz8D!$3/&>FO2S>GO3S>H!#b}8D!$3B&>IO2S>JO3S>K!#vY8D!$3U&>LO2S>MO3S>N!#aX'AQ>=Q>@Q>CQ>FQ>IQ>LO;S>O!$+g5H!$+g,F!$+g4S>P!$+j3G!sR$p+02EO3Q>NO3S>Q!$+m5C!sB&RQ!$+p1D!$+p,S>S!$+sDE!xU,T!xU9F!#hH+>UO3S>V!xR9F!#hH+>WO3S>X!xO9F!#hH+>YO3S>Z!xL9F!#hH+>[O3S>\!xI9F!#hH+>]O3S>^!xF9F!#hH,_!$-M9S>`O2S>aO2S>b!,Un$1!,`o+f!v%%S>c!#uD%BO!,b]1f!u{%S>d!sH&A!sH7uO2S>e!#rv$!s>/|O2S>fQ1X!/#j%2XO2O1S>g!$vI-!sW/}O2Q=sO3S>h!z>$=Q2sQ>N!se'0O2S>iQ3BQ1aO5S>j!sK61vO2S>kQ3BQ>=O5S>l!sK63!{p$m!sK$@O5S>n!sK7OO2S>o!sK$CO5S>p!sK7RO2S>q!sK$FO5S>r!sK7VO2S>s!sK$IO5S>t!sH4ZO2S>u!sH$LO5S>!u<$wO2S>xO2S>yO2S>zO2S>{O2S>|!+Ht%=!w~,!s3$!vl&f0!s>&C!wt4G!x>$!x]<G!x;$!x82G!x8$Q>gO3S>}O2S>~O!$9j&|!tV0A!tV1!tT,!t^/S?0!tx5!tY%!t#6=l!sx&!s\-!ul/!sd,S?1!s~/!u:$>}!z#%!sy1p!sy0!s]-Q=l!s^$S?2!sn+!zl,!sk&8!sY1!up-!|0,S?!vv$!sm'Q=p!v]%?4O2S?5O2!$&e/BO1!}R%?3Q?5!sA0A!sA+2Q?4Q=m!sD&>gO2!%\H$Q>ff2O6Q>ef3O6Q>df4O6Q>cf5O6Q8FQ>hQ>|f1!s1$jQ>{g04FlS?6!z>$KQ!|^'Q6lQ>MQ!s>&H!s>,;|Q>J!s>'E!s>-eQ>G!s>'B!s>-NQ>D!s>'?!s>-7Q>A!s>'<!s>,:oQ>>g04H;S?7!$bs%C!te-!#BAt!&4Ff!%g?@!,bS,8v!%p>$?!&#w'!%v;N!+PO+dQ76!#5X$?9O!%p/5!+PI32DO3S?:!t%$!#CVwS?;!wdz!%ty~!%ty,?8!wa&!&z&1!%tyM!%tv5?9!%tvD!+PY62DO4S?!+~M~!tn%>i!%tt$?!&{h$eS??O7Q?;Q??!#L>w:xQ:yQ!zG~!,$vwQ:{Q:|Q!wV~!wV'!#sT->>!#L~%?!,s#$!#Pp~!#Pp;!-SBU!|P%!#{C,!#x2D?!&6_-!#Q^B!/<7-:g!#5]%A!s-&BQ;3O!&3D$4Q?A!#=@$!#R+~!#R+$!tb%?>Q!'m1&?@Q>iO2O2eO=!|^~;@Q;A!|^~2VS?C!u0yCQ;D!|a~!|a+!#uQ->A!|a'D!#5F&E!|d~!|du!#}C,!#z2D!|dV?BQ;J!|N&K!|N~!|N<!'Y:&?D!|N~!|N-WQ;X!|N~2VS?F!u0yZQ;[!|N~!|N,!#w;,>D!|N'G!|N'H!|N~!|NvS!|NIY!|N^a!|N&b!|N~!|N=!'EC%?G!|N~!|N-nQ;o!|N~2VS?I!u0yqQ;r!|N~!|N,!#x},>G!|N'J!|N'K!|N~!|Nvj!|NIp!|N^x!|N&y!|N~!|N=!'1L%?J!|N~!|N,<6Q<7!|N~2VS?L!u0y9Q<:!|N~!|N,!#zg,>J!|N'M!|N'N!|N~!|Nu!$&Y,!$#HD!|NY<@!{$%<A!|N~!|N=!&uU%?M!|N~!|N,9|Q:0!|N~2VS?O!|NyHQ<I!|N~!|N+!#|Q/M!|N'P!|N'Q!|N~!|Nu!$+C,!$%2D!|NZO!|N&P!|N~!|N<!/5&%Q?P!|N-8FQ>lQ>zQ!#ko+!#u&%!#ko3!s>'!#ko2!s>+!#ko1!s>+!#ko1!s>+!#ko$7!#ko&!tF+!yKu!#kP~!#kP67vO3S?R!#kPe1vO2S?S!#fa6!#4J~VS?T!wOz!#k;~!#k;-R!#k;%U!#k;oS!#k;D!#6x~!#6x&>k!#j{%V!#6k&WO7Q?TQ?WQ?CQ!#\i~!#\ipU!#\iTR!#fO\!|\%X!#fO%Y!#]#/X!#77~!#775V!#]#/k!#@_'!x2%FQ!#XM~!#XMpU!#XMT!x2U?Y!#XM/!wt~!wt;!#XM,!wt3IQ!#Ss~!#SspU!#SsT!wtY!#Ss,!wt~!wt;!#Ss,!wt3LQ!#OA~!#OApU!#OAT!wtX!#OA-!wt~!wt;!#OA,!wt3OQ!#Jg~!#JgpU!#JgT!wtY!#Jg,!wt~!wt:!#Jg-k!#Jg-nQ>y!#Jg,!$@F%!#Jg3!s>'!#Jg2!s>+!#Jg1!s>+!#Jg$7!#Jg&!t-+!#JO~!#JO~!#JO+!,I7%LO2O3S?Z!#JWe3LO2S?[!#JW~!#JW9\!#JW~!#JW~!#JW%Z!#JW%]!#JWo[!#JW~!#JWMm!#JW%^!#JW&_O7Q?\Q?_!#EK~!#EKt]!#EKTZ!#JW\!|\%`!#JW%a!#Ea/`!#7#~!#7#5^!#Ea/m!#;u'!x2%!#Ea~!#Ear]!#EaT!x2U?a!#Ea/!wt~!wt;!#Ea,!wt3!#Ea~!#Ear]!#EaT!wtX!#Ea-!wt~!wt;!#Ea,!wt3!#Ea~!#Ear]!#EaT!wtY!#Ea,!wt~!wt:!#Ea-m!#Ea-pQ>x!#Ea,!$^\%!#Ea3!s>'!#Ea2!s>+!#Ea$7!#Ea&!sn+!#EI~!#EI~!#EI3O!#EI$b!#EIfOO2S?c!#EI~!#EI9d!#EI~!#EI~!#EI%b!#EI%e!#EIoc!#EI~!#EIM!,$c%?f!#EI&gO7Q?dQ?g!#@=~!#@=te!#@=Tb!#EI]!|\$!,Cu%?i!#@S/h!#6g~!#6g5f!#@S/o!#;]'!x2%!#@S~!#@Sre!#@ST!x2U?i!#@S/!wt~!wt;!#@S,!wt3!#@S~!#@Sre!#@ST!wtY!#@S,!wt~!wt:!#@S-o!#@S-rQ>w!#@S,!$wd%!#@S3!s>'!#@S%7!#@S&!sV+!#@;~!#@;~!#@;3R!#@;$j!#@;fRO2S?k!#@;~!#@;9l!#@;~!#@;~!#@;%!+B8%?m!#@;ok!#@;~!#@;Mq!#@;%n!#@;&oO7Q?lQ?o!#;/~!#;/tm!#;/Tj!#@;]!|\$p!#@;%q!#;E/p!#6O~!#6O5n!#;E/q!#;E'!x2%!#;E~!#;Erm!#;ET!x2U?q!#;E/!wt~!wt:!#;E-q!#;E-tQ>v!#;E,!%3^%!#;E&7!#;E&!s>+!#;,~!#;,~!#;,3V!#;,$r!#;,fVO2S?s!#;,~!#;,9t!#;,~!#;,~!#;,%r!#;,%u!#;,os!#;,~!#;,Ms!#;,%v!#;,&wO7Q?tQ?w!#5y~!#5ytu!#5yTr!#;,]!|\$!+Qg$!#64/x!#64~!#645v!#64/s!#;&'7!#6'&!%BA%!#5k~!#5k~!#5k-74O3S?y!#5cfZO2S?z!#5c~!#5c7!#5`~!#5`~!#5`%yQ6P!1Hy$!#5]kz!#5]~!#5]MuQ7G!tV&eO7!'zk2Q>!-`j$>PQ>b!%U|$f@f1g04IIf1Q4!s%%yf0O5O2i2~2Hr!ui$~i302r0pB0130!sg$QQ>ag04JU!&9p-!%V3,!%D;%Np!1AC%2?f0Q1=Q>Sg04L1S?{Q>_Q>^Q<Ef1Q?{Q>]Q>\Q;~!s4&[Q>ZQ;g!s4&YQ>XQ;P!s4&WQ>VQ;9!s4&UQ>TQ:q!s4%=?p!%VI%f1!u<$!s$-!u@$!+$9%S?|O;!u?$RQ>`f0Q?|!vB'i312AGpB2131i323Q!1FE$32i332Q2!s2$3i343Q19!s3$4i352Q!s2%5i362Q8!s2$6!sv%!wf$!&QL%i374__rc!sF$!yp%}i384Hin!tg$38!-6%$n211100001012!s/$0!&|%${i393Hf!w\$39!sSE:3HR'!sS$:!sSE;2!sR&;!sR'0!sR-!sU%i3<1e!u5$<i3=4Hsok!s4$=i3>3Hfb!s3$>i3?3Hv!s3%?i3@5Hpins!s5$@i3A4Hsc!vs%Ai3B3Hs!v/%Bi3C3C7!w%%C!vP$a!'UrId!'Kf%c!&m@=!/M>$a!%Z%-1d!'Uo6d!&ha51d!'Uo6d!&ha51d!'Uo6d!2K@Df!&eiD1gp!/OL&e!'Ul;c!'Ul6d!'35Vei3D3Z88!y'$Di3E3Z96!s3$E!y8+0!yd;F3Z8!#38$F!ye7!sS1G3Z7!tE$3G!sSEH3Z64!sS$H!sSEI3Z5!u&%I!sSEJ3Z4!ud%J!sSEK3Z4!uW%K!sSEL3Z3!uW%L!sSEM3Z2!uW%M!sSEN3Z1!uW%N!sSEO2Z!uV%O!sREP2Z!uU%P!sR?!#5,$Q6Mmap_W!}q$Qi3R!s6%P!s6$Ri3S!s6%S!s6$Si3T!s6%Z!s6$Ti3U!s6%f!s6$Ui3V6Mleft!~v%Vi3W5Mou!s5&Wi3X3Mfr!s3$Xi3Y3Mz!#3b$Yi3Z4Mout!s4$Zi3[4Minp!s4$[i3\4Mwin!s4$\i3]6Mcode!s`%]i3^5Mwor!#4|$^i3_5Mle!#4b%_i3`3M!#4T%`i3a4Mrod!s4$ai3b3HM!#4|$bi3c3CS!#5N$ci3d5Csp47!s5$di3e3CP!v@%ei3f3CI!s3%fi3g3CI!vJ%gi3h3CS!s@%hi3i3CS!s@%ii3j3CSI!s3$ji3k3CZ!sM%ki3l3CZO!s3$li3m3CZ!sM%mi3n3CZ!w=%ni3o3Cf!sZ%oi3p3Cf!t%%pi3q3Cf!sZ%qi3r3Cf!sZ%!w'$2`i3s3Co!s`%si3t3Co!s`%ti3u3Co!s`%ui3v3Co!s`%vi3w3Co!xP%wi3x7Cnofas!wb%xi3y6Chook!w$%y!t6$!2G>$g!s+$!2Bl$!vi$2!w?$2!w7$2e!s+$li3z4Cre!st%!'0K$i!s+$ji3{2G!|y%{i3|2G1!s2$|i3}3G1!s?%}i3~3G1!s@%~i403G1!{R$40i413HWN!s3$!'1Q$ki422HM!s8$2i434!1[[&43i444!1[Z&44i451!sM%!#?R$!-;s$wi461c!s=$6i471s!s1$7o").
Qed.
End UwEnter.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Call.
  Variable v : icv.
  (* [comment removed for export] *)
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6u.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6u ROM.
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
  Hypothesis CRC : crc32_run6j ROM.   (* E12 (      ): crc32, the gzip check *)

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
      msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R2 (Z_to_bv 64 (stop_pc stop)) M2 s6u_rom)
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
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom)
                     (mkst R' (Z_to_bv 64 (if needv v s r then pc6_uw else pc6_ret)) M' s6u_rom)
      /\ LMEM v (mkW (sL (sR s r) (cR c r) r) (cL (sR s r) (cR c r) r) r) M'
      /\ getr R' 2 = zw (cv_sp v - 256) /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4 /\ getr R' 8 = zw (cv_S v)
      /\ getr R' 23 = zw (ir_have r) /\ getr R' 18 = zw (cv_ZP v) /\ getr R' 9 = zw (cv_P0 v + ir_put r) /\ getr R' 19 = zw (ir_bits r)
      /\ (needv v s r = true ->
            getr R' 10 = zw (cv_ZP v) /\ getr R' 11 = zw (cv_P0 v + ir_put r) /\ getr R' 12 = zw (ir_out r - ir_left r)
            /\ getr R' 1 = zw pc6_uw_ret /\ getr R' 20 = zw (ir_out r - ir_left r) /\ getr R' 27 = zw (ir_ret r))
      /\ (needv v s r = false -> getr R' 10 = zw (retv v (cv_flush v) r))
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> M' x = M x).
  Proof.
    intros s c r R M HM HR RI CI Hin Hw Hf Hmode Hbits Hlast Htot Hck Hret Hflr Hws.
    pose proof (pins_of_leave _ _ _ _ _ HR) as (P2 & P27 & P13 & P8 & P11 & P24 & P9 & P22 & P18 & P25 & P26 & P3 & P4).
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
    destruct (lv_T1 v C s c r R M HM HR RI0 CI0 Hin Hw Hf Htot Hck Hret Hflr)
      as (R1 & Hms1 & HM1 & Hfr1 & Q19 & Q2 & Q26 & Q24 & Q9 & Q27 & Q8 & Q18 & Q3 & Q4 & Qz & Qnz).
    set (s1 := sT (sR s r) r) in *. set (c1 := cT v (cR c r) r) in *.
    assert (Enu : noupd (sR s r) r = noupd s r) by (unfold noupd; rewrite Y5; reflexivity).
    destruct (Bool.bool_dec (noupd s r) true) as [E0|E0]; [| apply not_true_is_false in E0]; rewrite E0 in Hms1.
    - (* [comment removed for export] *)
      destruct (Qz E0) as (Q13 & Q11).
      assert (Esl : sL (sR s r) (cR c r) r = s1) by (unfold sL; rewrite Enu, E0; reflexivity).
      assert (Ecl : cL (sR s r) (cR c r) r = icset_data_type c1 (dtv s1)) by (unfold cL; rewrite Enu, E0, Esl; reflexivity).
      rewrite Esl, Ecl.
      destruct (lv_T3 v C s1 c1 r R1 (MT1 v s c r M) HM1 RI0 ltac:(subst c1; rewrite K1; exact X3)
                  ltac:(subst s1; rewrite T1, Y1; exact Hbits) ltac:(subst s1; rewrite T4, Y4; exact Hlast) ltac:(subst s1; rewrite T3, Y3; exact Hmode)
                  ltac:(subst s1; rewrite T9, Y11; exact Hws)
                  Q2 Q27 Q13 Q8 Q11 Q19)
        as (R2 & bs & Hms2 & Hbl & Ebs & Q2' & Hfr2 & QT & QF).
      pose proof (LMEM_store_dt v C s1 c1 r (MT1 v s c r M) (dtv s1) bs HM1 Hput Hbl Ebs) as HM2.
      assert (FT : forall x : word, ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
                   wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs x = M x).
      { intros x N2 N3. pose proof (u64_range x). rewrite wbytes_inside; [apply (MT1_other v C); assumption | lia | rewrite Hbl; cbn; lia | rewrite Hbl; cbn; lia]. }
      destruct (needv v s1 r) eqn:EN.
      + (* [comment removed for export] *)
        destruct (QT eq_refl) as (C10 & C11 & C12 & C1).
        exists R2, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HM2|].
        split; [exact Q2'|]. split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q27|].
        split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q24|].
        split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q8|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q9|]. split; [rewrite (Hfr2 (19%bv : reg) eq_refl); exact Q18|].
        split; [intros _; split; [exact C10 | split; [exact C11 | split; [exact C12 | split; [exact C1 | split; [rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19 | rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26]]]]]|].
        split; [intros X; discriminate X|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
      + (* [comment removed for export] *)
        pose proof (QF eq_refl) as C11.
        destruct (lv_ret v C _ _ r R2 (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs) HM2 RI0 Hret Q2' C11
                    ltac:(rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q24) ltac:(rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26))
          as (R3 & Hms3 & A10 & A2 & Hfr3).
        exists R3, (wbytes (MT1 v s c r M) (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
        split; [exact HM2|].
        split; [exact A2|]. split; [rewrite (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3|].
        split; [rewrite (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
        split; [rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q27|].
        split; [rewrite (Hfr3 (23%bv : reg) eq_refl), (Hfr2 (23%bv : reg) eq_refl); exact Q24|].
        split; [rewrite (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q8|].
        split; [rewrite (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q9|].
        split; [rewrite (Hfr3 (19%bv : reg) eq_refl), (Hfr2 (19%bv : reg) eq_refl); exact Q18|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A10|].
        split; [intros x Hx; apply wbytes_grows; apply (MT1_grows v); exact Hx|].
        intros x N1 N2 N3. apply FT; assumption.
    - (* [comment removed for export] *)
      assert (Eo0 : ir_out r - ir_left r <> 0).
      { unfold noupd in E0. apply Bool.orb_false_iff in E0. destruct E0 as [E0a _]. apply Z.eqb_neq in E0a. exact E0a. }
      (* E12 (      ): the check update runs when wrap & 4 (wrap 5 / 6 / 7): adler32 if flags = 0, crc32 if flags <> 0 *)
      destruct (Qnz E0) as (Q10 & Q11 & Q12 & Q1).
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
      pose proof (cells_rdn_bytes s6u_segs (MT1 v s c r M) (cv_P0 v) (ir_put r) (arr_get (ic_outbuf c)) (ir_put r - (ir_out r - ir_left r)) n Mout
                    ltac:(clear - Hout; lia) ltac:(rewrite Hn; clear - Hout; lia) ltac:(clear - CP0; lia) ltac:(clear - CP0 Hput; lia)) as Hrdn.
      fold d in Hrdn. rewrite <- Hlen in Hrdn.
      assert (HNO : 0 < NO) by (clear - Eo0 Hout Hput; lia).
      pose proof (ic_d_fP _ C HNO) as CfP.
      assert (Hbd : forall i, 0 <= i < ir_out r - ir_left r -> 0 <= arr_get (ic_outbuf c) (ir_put r - (ir_out r - ir_left r) + i) < 256).
      { intros i Hi. apply Coutb. clear - Hi Hout Hput. lia. }
      assert (CALL : exists R2 M2,
          msteps s6u_segs (mkst R1 (Z_to_bv 64 (if is_flags s =? 0 then A6U_ADLER32 else A6U_CRC32)) (MT1 v s c r M) s6u_rom)
                          (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26b8))) M2 s6u_rom)
          /\ getr R2 10 = zw (ckA (sR s r) (cR c r) r) /\ getr R2 2 = zw (cv_sp v - 256)
          /\ (forall rg : reg, reg_in rg c_clob = false -> getr R2 rg = getr R1 rg)
          /\ agree_out [(cv_sp v - 256 - ADLER_FR6U, ADLER_FR6U)] (MT1 v s c r M) M2
          /\ (forall x, MT1 v s c r M x <> None -> M2 x <> None)
          /\ 0 <= ckA (sR s r) (cR c r) r < 2 ^ 64).
      { destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
        - (* adler32 *)
          rewrite Hf0 in Q1 |- *.
          assert (EckA : ckA (sR s r) (cR c r) r = iadler32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, Hf0; reflexivity).
          destruct (ADLER (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x26b8))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold ADLER_FR6U, IMG6_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold ADLER_FR6U in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, ADLER_FR6U, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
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
          split; [exact AG|]. split; [exact Hg2|]. rewrite EckA. apply iadler32_upd_range.
        - (* crc32, then `j +0x26a4` *)
          rewrite (proj2 (Z.eqb_neq _ _) Hfn) in Q1 |- *.
          assert (EckC : ckA (sR s r) (cR c r) r = icrc32_upd (is_check s) (arr_slice (ic_outbuf c) (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r)))
            by (unfold ckA, UPDATE_CHECK_bytes; rewrite Y7, Y10, X6, (proj2 (Z.eqb_neq _ _) Hfn); reflexivity).
          destruct (CRC (MT1 v s c r M) R1 (is_check s) (cv_P0 v + (ir_put r - (ir_out r - ir_left r))) d (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x26a0))) Hrdn
                      ltac:(clear - Hck; lia) ltac:(clear - CP0 Hout Hput; lia)
                      ltac:(rewrite Hlen, Hn; clear - CP0 Hout Hput; lia) ltac:(rewrite Hlen, Hn; clear - Hout; lia)
                      ltac:(unfold CRC_FR6J, IMG6_TOP, INF_FRAME, INF_SCRATCH in *; clear - Csp; lia) ltac:(clear - Csp; lia))
            as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2).
          { intros x Hx. apply Mmap_f. unfold CRC_FR6J in Hx. clear - Hx. lia. }
          { rewrite Hlen, Hn. intros _. unfold sep, CRC_FR6J, INF_FRAME, INF_SCRATCH in *. clear - CfP Hout Hput Rpl CP0. lia. }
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
          symex s6u_segs ilL 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
            (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26a0))) M2 s6u_rom) R3 HR3 Hfr3 Hms3.
          all: try arm_side.
          all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTCRCJ" G end.
          exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | by_run Hms3]|].
          split; [rewrite (Hfr3 (10%bv : reg) eq_refl); exact B10|]. split; [rewrite (Hfr3 (2%bv : reg) eq_refl); exact B2|].
          split; [intros rg Hrg; rewrite (Hfr3 rg eq_refl); apply Hfr2; exact Hrg|].
          split; [eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold CRC_FR6J, ADLER_FR6U in *; cbn in Hx |- *; clear - Hx; lia|].
          split; [exact Hg2|]. rewrite <- EC, EC0. apply icrc32_upd_range. exact Hbm. }
      destruct CALL as (R2 & M2 & Hms2 & B10 & B2 & Hfr2 & AG & Hg2 & HA32).
      set (A := ckA (sR s r) (cR c r) r) in *.
      assert (AG' : agree_out (SCR v) (MT1 v s c r M) M2).
      { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, ADLER_FR6U in *. cbn in Hx |- *. clear - Hx. lia. }
      clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
      pose proof (LMEM_agree_scratch v C s1 c1 r (MT1 v s c r M) M2 HM1 Hput AG' Hg2) as HM2.
      (* [comment removed for export] *)
      destruct (lv_T2 v C s1 c1 r R2 M2 A HM2 Hput ltac:(clear - HA32; lia) B2
                  ltac:(rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q27) ltac:(rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q8) B10)
        as (R3 & Hms3 & HM3 & C13 & C11 & Hfr3).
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
                  ltac:(rewrite (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q27) C13
                  ltac:(rewrite (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q8) C11
                  ltac:(rewrite (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19))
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
        unfold ADLER_FR6U. intros [Hfr|Hfr]; [cbn in Hfr; lia | exact Hfr]. }
      assert (GR : forall x, M x <> None -> wbytes M3 (zw (cv_ZP v + 88)) bs x <> None).
      { intros x Hx. apply wbytes_grows. subst M3. apply wbytes_grows, wbytes_grows. apply Hg2. apply (MT1_grows v). exact Hx. }
      assert (Q24'' : getr R4 23 = zw (ir_have r)) by (rewrite (Hfr4 (23%bv : reg) eq_refl), (Hfr3 (23%bv : reg) eq_refl), (Hfr2 (23%bv : reg) eq_refl); exact Q24).
      assert (Q26'' : getr R4 27 = zw (ir_ret r)) by (rewrite (Hfr4 (27%bv : reg) eq_refl), (Hfr3 (27%bv : reg) eq_refl), (Hfr2 (27%bv : reg) eq_refl); exact Q26).
      assert (Q27'' : getr R4 8 = zw (cv_S v)) by (rewrite (Hfr4 (8%bv : reg) eq_refl), (Hfr3 (8%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl); exact Q27).
      assert (Q8'' : getr R4 18 = zw (cv_ZP v)) by (rewrite (Hfr4 (18%bv : reg) eq_refl), (Hfr3 (18%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl); exact Q8).
      assert (Q9'' : getr R4 9 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr4 (9%bv : reg) eq_refl), (Hfr3 (9%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl); exact Q9).
      assert (Q18'' : getr R4 19 = zw (ir_bits r)) by (rewrite (Hfr4 (19%bv : reg) eq_refl), (Hfr3 (19%bv : reg) eq_refl), (Hfr2 (19%bv : reg) eq_refl); exact Q18).
      assert (Q3'' : getr R4 3 = getr (cv_R0 v) 3) by (rewrite (Hfr4 (3%bv : reg) eq_refl), (Hfr3 (3%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl); exact Q3).
      assert (Q4'' : getr R4 4 = getr (cv_R0 v) 4) by (rewrite (Hfr4 (4%bv : reg) eq_refl), (Hfr3 (4%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl); exact Q4).
      destruct (needv v s1 r) eqn:EN.
      + destruct (QT eq_refl) as (D10 & D11 & D12 & D1).
        exists R4, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | subst M3; exact Hms4]|].
        split; [exact HM4|].
        split; [exact Q2'|]. split; [exact Q3''|]. split; [exact Q4''|]. split; [exact Q27''|]. split; [exact Q24''|].
        split; [exact Q8''|]. split; [exact Q9''|]. split; [exact Q18''|].
        split; [intros _; split; [exact D10 | split; [exact D11 | split; [exact D12 | split; [exact D1 | split; [rewrite (Hfr4 (20%bv : reg) eq_refl), (Hfr3 (20%bv : reg) eq_refl), (Hfr2 (20%bv : reg) eq_refl); exact Q19 | exact Q26'']]]]]|].
        split; [intros X; discriminate X|].
        split; [exact GR | exact FT].
      + pose proof (QF eq_refl) as D11.
        destruct (lv_ret v C _ _ r R4 (wbytes M3 (zw (cv_ZP v + 88)) bs) HM4 RI0 Hret Q2' D11 Q24'' Q26'')
          as (R5 & Hms5 & A10 & A2 & Hfr5).
        exists R5, (wbytes M3 (zw (cv_ZP v + 88)) bs).
        split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
          eapply msteps_trans; [subst M3; exact Hms4 | exact Hms5]. }
        split; [exact HM4|].
        split; [exact A2|].
        split; [rewrite (Hfr5 (3%bv : reg) eq_refl); exact Q3''|]. split; [rewrite (Hfr5 (4%bv : reg) eq_refl); exact Q4''|].
        split; [rewrite (Hfr5 (8%bv : reg) eq_refl); exact Q27''|]. split; [rewrite (Hfr5 (23%bv : reg) eq_refl); exact Q24''|].
        split; [rewrite (Hfr5 (18%bv : reg) eq_refl); exact Q8''|]. split; [rewrite (Hfr5 (9%bv : reg) eq_refl); exact Q9''|]. split; [rewrite (Hfr5 (19%bv : reg) eq_refl); exact Q18''|].
        split; [intros X; discriminate X|].
        split; [intros _; exact A10|].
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
  Theorem inflate_call6 : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    InflatePadOk.pad_bytes pd -> (NO < 258 \/ NI < 10) \/ pd = [0; 0; 0; 0] ->   (*        PAD_OBLIV *)
    CMEM v s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) M ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    snd (inflate_p ivar_16 ans s zc (cv_flush v)) = None ->
    let sf := fst (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    let zf := snd (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    exists R' M' (put' : Z),
      msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R' (getr (cv_R0 v) 1) M' s6u_rom)
      /\ getr R' 10 = zw (zr_rc zf) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 18; 9; 19; 20; 21; 22; 25; 24; 23; 26; 27; 8]%bv -> getr R' rg = getr (cv_R0 v) rg)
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
      assert (Xin0 : ir_in r0' = NI - IPAD).   (*     (             ): one 177 s sentence cut, lia on Xin alone *)
      { unfold r', rpad in Xin. cbn in Xin. clear - Xin. lia. }
      pose proof (cR_fields c0' r0') as (Q01 & _ & Q03 & Q04 & _ & Q06 & _).
      (* [comment removed for export] *)
      destruct (lv_tail s' c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
        as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A27 & A24 & A8 & A9 & A18 & QT & QF & Hg3 & HE3).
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
        destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T19 & T26).
        pose proof (ic_nofast _ C) as Cnofast.
        destruct (uw_enter6 v C sX cX r' R3 M3 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') HM3 Hput HWN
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
        destruct (uw_all6 v C MEMCPY sX cX r' R4 M4 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') _ _ _ _ _ _ HWNe HWK HM4 HX3 Hput
                    ltac:(rewrite Fwin, Y14, WL; reflexivity) ltac:(rewrite Fws, Y11; exact Hws)
                    ltac:(rewrite Fwn, Fws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fwh, Fws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                    ltac:(rewrite Fws, Fwh, Fwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                    ltac:(rewrite K7, Q6; exact Coutb) eq_refl JUW4)
          as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B2 & Hfr5 & UWFR5).
        rewrite K7, Q6 in HM5.
        set (s5 := uwc sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) in *.
        destruct (lv_R0 v C R5 M5 (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME in B2; exact B2) B10)
          as (R6 & Hms6 & C11 & C12 & Hfr6).
        destruct (lv_ret v C _ _ r' R6 M5 HM5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                    ltac:(rewrite (Hfr6 (23%bv : reg) eq_refl), (Hfr5 (23%bv : reg) eq_refl), (Hfr4 (23%bv : reg) eq_refl); exact A24)
                    ltac:(rewrite (Hfr6 (27%bv : reg) eq_refl), (Hfr5 (27%bv : reg) eq_refl), (Hfr4 (27%bv : reg) eq_refl); exact T26))
          as (R7 & Hms7 & D10 & D2 & Hfr7).
        destruct (epi_run v C R7 M5 (retv v (cv_flush v) r') (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D10) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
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
    /\ getr R' 2 = zw (spi - 64) /\ getr R' 8 = zw (cv_P0 v + ir_put r') /\ getr R' 9 = zw (ir_out r' - ir_left r')
    /\ getr R' 18 = zw 1 /\ getr R' 19 = zw (cv_S v) /\ getr R' 23 = zw (ir_have r') /\ getr R' 27 = zw (ir_ret r')
    /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
    (* [comment removed for export] *)
    /\ LMEM v (mkW (sL (sR s' r') (cR c' r') r') (cL (sR s' r') (cR c' r') r') r') M'
    /\ cell s6u_segs M' (spi - 8) 8 pc6_uw_ret
    /\ cell s6u_segs M' (spi - 16) 8 (cv_S v)
    /\ cell s6u_segs M' (spi - 24) 8 (cv_P0 v + ir_put r') /\ cell s6u_segs M' (spi - 32) 8 (cv_ZP v)
    /\ cell s6u_segs M' (spi - 40) 8 (ir_bits r')
    /\ cell s6u_segs M' (spi - 48) 8 (ir_out r' - ir_left r') /\ cell s6u_segs M' (spi - 56) 8 (bv_unsigned (getr R' 21)).

  Theorem inflate_callW6 : forall s zc M (ans : option (blk * (Z -> Z))) (pd : list Z),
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
      /\ msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R' (Z_to_bv 64 pc6_tzw) M' s6u_rom)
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
    (* zlib 1.4 (                 ): as in inflate_call6 above *)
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
      as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A27 & A24 & A8 & A9 & A18 & QT & QF & Hg3 & HE3).
    rewrite EN in Hms3, QT. destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T19 & T26).
    pose proof (sL_fields (sR s' r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
    pose proof (cL_fields (sR s' r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    set (sX := sL (sR s' r') (cR c' r') r') in *. set (cX := cL (sR s' r') (cR c' r') r') in *.
    assert (HX3 : LX v (mkW sX cX r')).
    { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
    destruct (uw_stop6 v C sX cX r' R3 M3 pc6_uw_ret (cv_P0 v + ir_put r') (ir_out r' - ir_left r')
                HWN HM3 HX3 Hput T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia) ltac:(unfold pc6_uw_ret; lia))
      as (R4 & M4 & Hms4 & A13 & A10 & A11 & A12 & UR4 & A18u & Hfr4 & UF4 & HM4 & AG4 & Hg4).
    exists R4, M4, s', c0', r0'.
    split; [reflexivity|].
    split.   (*     (             ): one 23 s sentence cut; the eqb rewrite proved on two fresh integers *)
    { unfold leave_need. rewrite Q04. change (sR s' r0') with (sR s' r'). change (ir_out r0') with (ir_out r').
      change (ir_left r0') with (ir_left r'). unfold needv in EN. rewrite Y3, Y11.
      replace (ir_out r' =? ir_left r') with (ir_out r' - ir_left r' =? 0)
        by (generalize (ir_out r') (ir_left r'); clear; intros a b; destruct (Z.eqb_spec a b); destruct (Z.eqb_spec (a - b) 0); try reflexivity; lia).
      exact EN. }
    split; [exact EWB|]. split; [exact HWN|]. split; [exact PI0|]. split; [exact HX2|]. split; [exact SBw|]. split; [exact W8|].
    split; [split; [exact SR | split; [exact RIv | split; [exact CIv | clear - Wsz HWN; lia]]]|].
    split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
    split.
    { unfold WST. cbv zeta. destruct UR4 as (U8 & U9 & U19 & U2). destruct UF4 as (F8c & F16 & F24 & F32 & F40 & F48 & F56). unfold INF_FRAME in *.
      pose proof (ic_ZP _ C) as CZP. pose proof (ic_S _ C) as CSs.
      split; [exact A13|]. split; [exact A10|].
      split; [replace (uw_ws s') with (uw_ws sX) by (unfold uw_ws; rewrite Fwb, Y6; reflexivity); exact A11|]. split; [exact A12|].
      split; [exact U2|]. split; [exact U8|]. split; [exact U9|]. split; [exact A18u|]. split; [exact U19|].
      split; [rewrite (Hfr4 (23%bv : reg) eq_refl); exact A24|].
      split; [rewrite (Hfr4 (27%bv : reg) eq_refl); exact T26|].
      split; [rewrite (Hfr4 (3%bv : reg) eq_refl); exact A3|].
      split; [rewrite (Hfr4 (4%bv : reg) eq_refl); exact A4|].
      split; [exact HM4|]. split; [exact F8c|].
      split; [rewrite A27, u_zw, Z.mod_small in F16 by (clear - CSs; lia); exact F16|].
      split; [rewrite A9, u_zw, Z.mod_small in F24 by (clear - Rlf0 Rpl Rpt0 CP0; lia); exact F24|].
      split; [rewrite A8, u_zw, Z.mod_small in F32 by (clear - CZP; lia); exact F32|].
      split; [rewrite A18, u_zw, Z.mod_small in F40 by (clear - Rbits; lia); exact F40|].
      split; [rewrite T19, u_zw, Z.mod_small in F48 by (clear - Hout; lia); exact F48 | rewrite <- (Hfr4 (21%bv : reg) eq_refl) in F56; exact F56]. }
    split; [intros x Hx; apply Hg4, Hg3, Hg2; exact Hx|].
    intros x N1 N2 N3 N4.
    pose proof (ic_sp _ C) as Csp. pose proof (u64_range x). unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
    rewrite (HE3 x N1 N2 N3). apply HE2; assumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem inflate_resume6 : forall sx cx rx sF R M pend copy f21,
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
    JUW v R M pend copy (cv_S v) (cv_P0 v + ir_put rx) (cv_ZP v) (ir_bits rx) (ir_out rx - ir_left rx) f21 ->
    getr R 23 = zw (ir_have rx) -> getr R 27 = zw (ir_ret rx) ->
    getr R 3 = getr (cv_R0 v) 3 -> getr R 4 = getr (cv_R0 v) 4 ->
    let s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    exists R' M',
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_uwj) M s6u_rom) (mkst R' (getr (cv_R0 v) 1) M' s6u_rom)
      /\ getr R' 10 = zw (retv v (cv_flush v) rx) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 18; 9; 19; 20; 21; 22; 25; 24; 23; 26; 27; 8]%bv -> getr R' rg = getr (cv_R0 v) rg)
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
    intros sx cx rx sF R M pend copy f21 HWN2 SR RIv CIv HX2 Hws0 Ef Hwl HM4 Epend Ecopy JUW4 P24 P26 P3 P4.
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
    destruct (uw_all6 v C MEMCPY sF cX rx R M (cv_P0 v + ir_put rx) (ir_out rx - ir_left rx) _ _ _ _ _ _
                ltac:(unfold uw_ws; rewrite Fwb, Gwb, Y6; exact HWN2) ltac:(rewrite Fwb, Gwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
                       destruct X as (_ & (Wr & [E | (E & _)]) & _);
                       [exfalso; rewrite HWN2 in E; unfold uw_ws in E; pose proof (Z.pow_pos_nonneg 2 (is_wbits sx) ltac:(lia) ltac:(clear - Wr; lia)); lia
                       | clear - Wr E; lia]) HM4 HX3 Hput
                Hwl ltac:(rewrite Fws, Gws, Y11, Hws0; left; reflexivity)
                ltac:(rewrite Fwn, Fws, Gwn, Gws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fwh, Fws, Gwh, Gws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                ltac:(rewrite Fws, Fwh, Fwn, Gws, Gwh, Gwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                ltac:(subst cX; rewrite K7, Q6; exact Coutb) eq_refl JUW4)
      as (R5 & M5 & Hms5 & HM5 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B2 & Hfr5 & UWFR5).
    replace (ic_outbuf cX) with (ic_outbuf cx) in HM5 by (subst cX; rewrite K7, Q6; reflexivity).
    set (s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in *.
    destruct (lv_R0 v C R5 M5 (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME in B2; exact B2) B10)
      as (R6 & Hms6 & C11 & C12 & Hfr6).
    destruct (lv_ret v C _ _ rx R6 M5 HM5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                ltac:(rewrite (Hfr6 (23%bv : reg) eq_refl), (Hfr5 (23%bv : reg) eq_refl); exact P24)
                ltac:(rewrite (Hfr6 (27%bv : reg) eq_refl), (Hfr5 (27%bv : reg) eq_refl); exact P26))
      as (R7 & Hms7 & D10 & D2 & Hfr7).
    destruct (epi_run v C R7 M5 (retv v (cv_flush v) rx) (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D10) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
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

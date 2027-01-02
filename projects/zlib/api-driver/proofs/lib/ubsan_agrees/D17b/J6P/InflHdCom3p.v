(*         P2-E13: J6U/InflHdCom3.v ported to the plain image by renames (                  ), then P's COMMENT arm
   (                     + 0x126c / + 0x1350 / + 0x12f0 / + 0x1338, the skip's head store with P's LFIX). *)
(* E13 remainder (          ): the COMMENT arm with a gz_header (cv_hd v = H <> 0), + 0x18b8. FCOMMENT clear: head->comment
   := Z_NULL (+ 0x18d4), mode := HCRC, HCRC's code (cm_skip_h, then InflHdHcrc.hcrc_core_h); FCOMMENT set and no input:
   E12's cm_dry; else E12's entry, the loop with the buffer stores (InflHdCom2.cmh_loop), E12's exit (crc, leave or
   HCRC) on the state with state->length := the scan's length. F3 (          , 10-31): the chain points carry harm_post's
   CLRS; the FCOMMENT-clear one by InflHd3.chp_clear, the scan's by InflHdOrd (HCRC keeps the comment; the scan keeps a
   present buffer present). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdCom2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflHdOrd.   (* F3 *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdCom3p () := KReplay.lz_vm "#%LoI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vuY4D17b3J6P8InflHdSp5hbufs!wki8GzHeader9gz_h!s0$!u?45Logic2eq!s@/!wY4Z00C56Stdlib6ZArith6BinInt1Z4landC!yjs8is_flags!y?>Z!xM?1Z01C!ub73notC!wr_9InflCtx6p5cv_hdC!xgjrep6I!tgi4LMEM00K!w\s2iw01!v[j4LFIX!wOkLVARS!zCg:!ue&Inv4RINV!y@nNI!ssoO!ssj6ic_retC8!stU5Hoare6ret_ok!sgW8PropExec4getr!v<nR0K!#7yC!#96,!~|-4True01C!se@4BvWf!t}kic_sp!#7<73and!#6w=2le!sB<3add!toj9IMG6P_TOP!swlNF_FRAME!swj;INF_SCRATCH!y[nsp!wA>t!wA=pow!sC<6modulo!yRnZP!uin!ssl4ic_S!srkcv!srl5ic_I0!vPn!ssmic_P!thoP!thoWB!thn!ssqN!#FP8or0!uwk8ic_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!sso!#=aj6cv_opq!stj9ic_nofastI!#@7<!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZC9!suU2E16SymAux3se!#A><3sub!t|qS!suqI!suqP!suq!xXqZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbelow!swj6lm_ro!#TUeRod6p;rod6p_clea!#Y@klm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#:,U3J6S8ISLayout7is_ptrs!#bhX!#cf?9iset_hea!#iGt3w_!#G$j7lm_lens!#=oZMemRel5cell!ta]2DP5DPImg5pse!#km-!#p-13nat!#kn-!sE7!x7h6ZIface7arr_get!x/t7is!w<%!x3mwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#6N9win!~sw_wind!#8Gk5lm_!tvv8ic_input!#4jvc!wkno!tqv6ir_!uqzr!yhvc_outbuf!yhnz!#YWkizs6p!thnf!#?wj8iframe!tkl7!zK%c!#<7`4cell!{7x!|7Z!#7l9map_f!uaa6mapped!tcrZ!svrS!svrP!svrW!wKZ:SymEx2Expr2zw!$-y?3!u%eRod6p8A6P_JTAB!$2U9x00I!#~7U6CatSim6msteps00!#~{`mkst!#}G@7Z_to_bv!v4]D6P6Segs6p7s6p_rom!u&W7CatExec6wbytes!$;7:?!s<26BvBase=!u<$le_!sc%!#3xr7ir_have!t#xleft!u$yold!t#xbit!w&ynex!v%u5ir_in!#f#;=pow_lt_mono_r!#NL;4list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$@g=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$5O72eq01!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!v^I3!|@<>pow_pos_nonneg!sN<:pow!sJ&!|eB2K!|eM2!u5D5Psatz06!sOK!tLO1!}k@3!sD@2!}kF8!{fE!#[x<!$MG&2!skE7!tZF5!#A`_5IS6hp;is6p_head_h!#8$f!$N7'8gzh_t!#8~i!s|2ime!s|p:gzh_xflags!s~p6gzh_o!#R;`!$M<'4op!$DWa!sq,hb_x!u`p9gzh_extra!s}p=!s}+_len!t%{max!vvmn!{Vuna!{Vr<!s|'!uqqc!tsp;gzh_comment!utucomm!ut[!wtAhcrc!s|udon!$La=opp!x5i5obuf6!sr`;InflGzCom2p;cm!$]a$_b!$Y2`!#:K$<is6p!sw&h!v+=div!#Jl<mod_pos_bound!#Bg59SatDivModCZ_mod!#AW%!s,&!#DT;:comparison!$Qn=7!sL%e!$`+75proj2!wBj1p:flagb1_bit!u]Cdiv!u]1!#@P+5Lists7ListDef6Forall02I!$6W\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!#x8;app!t0d6NoVal!#>K`<InflArmLib6p4famA!uoeF0'K!x<j5K!#aTc4e!#Gi$!t`j1!#NuA2K!$qo?5Instr;branch_!sx$2!uZk6!sok1!u:T1!#ji`<cell_read_at!#4y78eq_ind_r!#R%H1!#7r<mul!$\@<of_na!$\}<9mod_small!#5W5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;L;3nat!#j1a3rdn!#m{eed!#T4C1!#i:Rbytes_le_to_Z!#TqD3!#<4B1!#;C`9scs!#;Di=!t`%_o!{i$!#^c73and01!#4bj3!u%d7pins_ok!#`F<prod00I!u$j!#a7=!t7$1!#ZOE3!yKE4!{bfvv!v|d8vb_goals!spef!spk7rg!sp$!#ER`6region00K!smh!}zb7flat_ok!#EQ<snd!t1a6sok!t0@fst!#5`J>Riscv!sE+8store_ok!xJd>symex_!sv'!#}I2Peano2le!#Mq44Znat5Nat2Z6inj_le!#|=@;bv_unsigned!#;2A7!#>T%!#?f<to_na!#6|d8!{?&!|1e;!ve&ound!#K/l3ilS!tid4RVal!}&a9sym!%=y%1!~cbsentry!~cd!sm&!t\b!uN-!#Rna3run!y[e!uK$!t_%!#3<;6length!#5Taregs!#3E\!wL+_reg!|Ke6reg_i!v^e7changed!soesr_pi!$RK\!so%5sr_i!#9:binv!wnd4s_pc!sia9mem!#Fq_!v2+_log!%C<=N00!#9>@5bv_eq!$#59x!%Av96!#Ru$".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac open_hrep6 HH :=
  destruct HH as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm & Cnmm & Ccm
                  & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc & Rdone & Bx & Bn & Bc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Lemma gzh_set_comment_same : forall g, gzh_set_comment g (gzh_comment g) = g.
Proof. intros []; reflexivity. Qed.
(** InflGzExt4.hc_sr_length's text (that file is EXTRA's) *)
Lemma hc_sr_length_h : forall s, SRNGq s -> 0 <= is_length s < 2 ^ 32.
Proof. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Section ComArmH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "CMSH REG" GG end ] end
          | match goal with |- ?GG => idtac "CMSH CLOSE LEFT" GG end ].

  (** MFRAME is an MFRAMEH for any header *)
  Lemma MFRAMEH_of_MFRAME : forall hb g p0 p1 M M', MFRAME v p0 p1 M M' -> MFRAMEH v hb g p0 p1 M M'.
  Proof. intros hb g p0 p1 M M' (A & B & E). split; [exact A|]. split; [exact B|]. intros x N1 N2 N3 N4 _. exact (E x N1 N2 N3 N4). Qed.

  (** FCOMMENT clear, a header: + 0x126c .. head->comment := NULL (+ 0x1280) .. `j + 0x1344` .. mode := HCRC .. + 0x1350 *)
  Lemma cm_skip_h : forall s c r R M hb g,
    Z.land (is_flags s) 4096 = 0 -> cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348)))
           (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflHdCom3p ()) [] "#3vtp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&!sX$@O1S1AO1pB1!ty%8Ag009Og00:hS1Bg00;BS1Cg00;`S1Dg00<>S1Ef6O1g00=XS1F!ti7;!ti%GO1!s$%S1HO1O2g00>6S1IO3g00>TS1JQ1BQ!t,$>mS1Kp,1vO1Q1IO3!t-$@:S1Lf4Q!s@'f3f2O4g00AFp,1vg00BTS1Mf9f8f7O3f5!t#$CjS1Np,1vf7!tA$E6S1Op,1vQ1Mf;f:f9O3f8!sQ$FCS1Pg00GWS1Q!t2%g00HdS1R!t@&:!sN$J1p,1vp,1C!sx$K?g00L@S1Sg00MBS1T!sb+NOS1UQ15Q1F!wh$g00O2S1Vg00ONS1W!sA-O2dO3O2!sJ$P!t/1Q>S1Xg00QYS1Yg00R5S1ZQ1Zg00RRg00ScS1[!sP$U4S1\!s0$VGS1]!tV%O2Q!se$WTS1^Q!s<'g00X0S1_Q!wz&!yV&`!s6$1!s%1!sB&aO1S1bO1S1cO1S1dO1S1eO2S1fO2!x%+XMS1g!t4+!st$!zH$hO2S1i!x<$S1jO2S1k!tw$Xm!ub,Q1XQ1^Q1Ig00Z:S1l!u7'S1m!sB'ZQ!s='Q!z+3!tn$n!tz%oO1S1pO1S1qO2Q!tp,Q1g!sg1!{`$rO2S1s!tk&tO2S1u!tk$[G!tk9\SS!s=$!tk&w!tk-v!tk71!s/'!t`$x!{o'!ty%yO2S1z!tr3!sn+!vW${!tj&|O2S1}!tj$]_!tj9^lS1~!tj+20!tj-!s=&Q!{D'!v8&S21!sK$Y!u'$7O1S22!sJ-S23!sg$!s7&Q1_Q!y=&cO1S24O2S25O2S26O2O2S2!|v%`9!tm9aFS28!t%,9!tm,!s='Q!|}'!tm+:!tm'I!sB-S2;!s_$!s7&Q!tR%<!tR%=!tR$bS!tR2Y!tR%c`S2>!t2,!tO+!s:&g00dmS2?!tT0g00f!tV%!wi$!sD'!w^%2@!s='>!s=-!t&&!ur&Q!sw/Y!sg-!vm+!|{%4O1S2AO1S2BO1S2CO2O2!va-Q!u0/!yD'!tE,hO2!tJ&!s$'g00fT!u~9gdS2D!vn,E!tf$!s7&!{#'!~]+2FO1S2GO2S2H!s|$i4!s|9jCS2I!tr,^Q!s4'!ua-;O1S2JO2S2K!tr&kR!st2!sw,lbS2L!sw0!s4&Q!sd%!sU2moS2M!sU0M!sU5!sR&o<S2N!sR0N!sR0!tk%10J!tk,g011[S2Og0127!s=03ES2P!#3d,q!s<$4!zC/2P!~8-y!sF$5a!uo/!xQ$!}2/Q!sZ$!}p5!#=;&16o!sf5!|3-RQ2P!|i7!sf+8=!tn1!yb+!zn,g019K!ua0:ZS2Sg01;\S2TQ2T!#8?,[O2S2UQ1\O2S2VQ1ZQ1[!s4&W!v;04g01<!#3+-2SQ2VQ2W!vA04g01=H!sL/Q!sO-!v644!uN+>W!s[/R!s[,!v'5!s[,?f!t^7!v154g01A5!sR1!uR-!u84BD!sR>!u;5g01CS!sX=!u86g01Db!sX>!u88F!#?N,!vv&!u/-!v|@G@p!v|3!sa/!w&?HO!tv2!s^/!tv8I^!sX2!tg3!v0:J!#?B-!uV&!sa5!tA5!ty+L<p!yZ4!t83!sg@M!|E-Q1Y!|5-!#8D,2B!#6_$XO2S2Y!|n$NZ!s^2zQ2V!s@$Okp!#F;%^f]f\O3fZfT!ud$Q9fZO1g01RL!sI'_f^f]O3S2Zf[fU!sL$SYf[!w9+g01Ti!y?,!#9Q+S2[g01V4g01WOS2\Q2ZO1!#HH'O2!sq$Xd!t6'`f_f^O3S2]f\fV!sC$Z3S2^g01[7S2_f\!#ARB4O1S2`O1S2a!#AP'2bO2S2cQ1`g01\?S2dQ2dg01\^S2e!sH%f!#D332Q!sm%gO1S2hO1S2i!su%g01]=S2jQ1Cg01^PQ2\Q2]!sB$2O7g01_i!uE'af`f_O3S2kf]fWO4Q2^Q2_f]!u;C!s+$!#;n$lO1S2m!#Co-O2Q1`Q!u$811!#BU%nO1S2oO1S2pO1S2q!s`%Q!u''a8!u'$k!u'-bQ!u''bfaf`O3S2rf^fX!u'+!#ElC1Q!w9,!tx+22Q!w4$Q2fO1S2sO1S2t!sd-1!s/0!#@=$u!sl1!u++ca!u+$r!u+-e;!u+'cfbfaO3f_fYO4Q1JQ2@O1S2v!u4&`!#@i,!#M>$!tc$e!||-!t6+fIQ2\Q1MfdfcfbO3S2w!tA'!}F+g!zq%2wf`fZ!vB+`!~u-!t42!#3,+!t4&i1g01jKS2xQ!t-,g01k`!uI'efdfcO3S2yfaf[!t3+a!#3A,!t31g01lnS2zg01nFS2{Q2y!v_0o[Q2x!s;&!t<%216!t<'ffefdO3S2|fbf\O4g022Cp,1vfb!s\$|O1O3g023P!sX'gfffeO3fcf]!sU$4]!sU$cO2g025m!sM'hfgffO3S2}fdf^!sP$7<S2~Q2_fdQ1ZQ2UQ1FQ2iO1S30O!yG+!s%%tO1S31O1S32O1S33O1S34g028?S35Q2{Q2}!uE$5g029W!tB'ifhfgO3fef_!t?$:gS36fe!#<u$!u=$;l!sR'jfifhO3fff`O4Q36ff!#?D/3g02=<!sS'kfjfiO3fgfa!sS%!#Mx-y!sS$>!#64'lfkfjO3fhfb!sS%h!#9V53g02?\!sY'mflfkO3fifcO4Q2vQ36fj!#8h53!zH%fcQ!#W;%k!#Ef%BQ1=Q1SflQ!#V/%`Q1VO3S37!w]$@lS38!#BF0FQ1xO1S39O2S3:O1S3;O3!sr9r!sr&<O2Q38!up+O1S3=!sZ;F!#6F$3>!sb&?!sb&l!sb,@!sb>AO1S3A!sb&B!sb%!#K2'1S3C!sb>uO1S3D!sb&E!sb&cO1S3F!s\:24!sT&G!sT$g02B1!#5<2!#4b+dO1S3H!#4T$S3I!#4a+S3JO1S3K!tj=11Q!#V`%3L!tA&M!v7&!#5r$b!sC%NO1S3O!uZ>mO1S3P!si&Q!u++OS3RO1!s^>gO1S3S!s^&T!tI,1!#7~5!uZ'!uW/UO1S3V!uWA3O1O1!t1&WO2Q1SQ!#]j&Q3WO2S3XO3!wK62!sZ&Y!sZ3YO2S3Z!#QK-!#Mr+2C_S3[Q1>!s%$Xg02D9S3\Q2_g02E=S3]p,2fxfng02F?S3^Q1<!#:#6!s22!xa+1!#[%$3_!uz,`!v53!s=%aO2S3bfmg02FeS3cO5Q!tK'0Q!tF3!#>20!w6&!t#:dO2S3eg02H1S3fQ3ffm!w}$Z!#B/'!t#$oO1S3gO2S3hO1S3ig02I4S3jQ34Q1IO2S3kO3!s_'!#4k'rO2S3lO1S3mQ3jQ!#=<21Q!{G1nO2S3oO3Q3cO5!xu&!#48$0O2S3pQ!#dK+qfpfoO3f0!x#%i202R1pB0120O2f0!xo,nQ37O2Q!#4-3oQ!#3x$=!s>5?O2Q!#3F3oQ!#30$C!s>5!~d$F!s>5!~N$K!s>5!}K$O!s>5!|x%Q!|s6oQ!|]%V!s>5WO2Q!{Y1o!{:$Q!{:9!se0p!uz:p!uz:p!uz:p!uz:p!uz:p!uz:p!uz?p!uz:p!uz7p!uz=Q!~/-Q!~&$!|X+rQ3bfqQ!|l3eQ!|#%qQ3iQ!{N%mQ!zf2!z[0uftfs!z[,!zU7r!wA:s!wA:s!wA:s!wA:s!wA:s!wA:s!wA?s!wA:s!wA7s!wA>!sc/t!u`:t!u`:t!u`:t!u`:t!u`:t!u`?t!u`:t!u`7t!u`;!yy>vQ3bfu!yy<u!yyKyfxfw!yyAv!w#:w!w#:w!w#:w!w#:w!w#:w!w#?w!w#:w!w#7w!w#<!sa/x!uF:x!uF:x!uF:x!uF:x!uF?x!uF:x!uF7x!uF9!yE>zQ3bfy!yE<y!yEK}f|f{!yEAz!ve:{!ve:{!ve:{!ve:{!ve?{!ve:{!ve7{!ve:!s_/|!u+:|!u+:|!u+:|!u+?|!u+:|!u+7|!u+7!xi>~Q3bf}!xi<}!xiJp+01Bp+01Ap+01@!xrA~!vT9!s`$!vW9!sA&!vZ7!sA&!v]<!sF&!v`7!sA&!vc4!s>&!vf6!sc2A!t|=A!t|=A!t|BA!t|=A!t|:A!t|5!xb=p+01CQ3b!wz$!xh;!sC&!xkLFp+01Ep+01D!xk@!tK&!vU;D!vU=D!vUBD!vU=D!vU:D!vU6!sa2E!t_=E!t_BE!t_=E!t_:E!t_3!x4AG!x4&F!x4?F!x4NJp+01Ip+01H!x4DG!v8=H!v8BH!v8=H!v8:H!v84!s_2I!tBBI!tB=I!tB:I!tB1!wRAK!wR&J!wR?J!wRNNp+0!s0%L!wRDK!usBL!us=L!us:L!us2!s]2M!sx=M!sx:M!sx/!vkAO!vk&N!vk?N!vkNRp+01Qp+01P!vkDO!uQ=P!uQ:P!uQ0!s[2Q!s[:Q!s[,!v+AS!v+&R!v+?R!v+NVp+01Up+01T!v+DS!u4:T!u4,p!yE$!t00Xp+01W!t:$!sF%U!vk5V!#`b,oO1S3q!#^{%r!{1$g02J1S3s!sp$O1!{=7V!#`C/2nO1S3tO1S3u!sp&v!{{%!$5p-2z!sw'2!syC3!#a9'w!t`'KJS3x!t`F2C!s`&y!s`'LcS3z!uBJ2Q2lO1S3{O1S3|!sp&}!sp'N<S3~!sp0!v1<11!#w2$40O1S41O1S4!#c$%43!v9+!#rW&g02OUS44!v>0O!#?5GX!z`&W!z`?W!z`N[p+01Zp+01Y!z`DXQ!yH&Q!yC%Y!w#9YQ!x}=Z!x};YQ!xj&Q!xe%Z!t&<!xW%Q3z!sMA!x4%Q!x/%Z!x/6YQ!wa6Q!w\%Z!w\4!t/2Z!uZ>[!uZ;Z!uZ2[!u39Z!uZ2!sM=!uZ0[!uZ6Z!uZ>[!uZ1!z6A\!z6&[!z6?[!z6N_p+01^p+01]!z6D\!w3>]!w3;]!w32^!vd9]!w32!sM=!w30^!w36]!w3>^!w32!t,2^!t{2_!tT9^!t{2!sM=!t{0_!t{6^!t{>_!t{/!y-A`!y-&_!y-?_!y-Ncp+01!sy$a!y-D`!vT2a!v,9a!vT2b!sM<!vT0b!vT6a!vT>b!vT0!t'2b!tR2c!tR9b!tR2c!tR6b!tR>c!tR,!w~Ad!w~&c!w~?c!w~Ngp+01!s\$e!w~Dd!v'2e!v'9e!v'2f!v'6e!v'>f!v'-!t%2f!t%2g!t%6f!t%>g!#3|'!w+@h!w+&g!w+?g!w+Nkp+01jp+01i!w+Dh!uZ2i!uZ6i!uZ>j!uZ'p!|y$1P!$S\,!$,o%!ta$!x#&YQ1I!s`&lO!$Qa&!s;$!#>k$!s;,!$Oo$Z!sS,!sH1!$CF&!s}-!#89$!s}3x!s}9!sS+!sH1R!s}0!$[G$2PnS45!sU'!tH2!t6$!si+Q35!ss-Y!s5,!$Km,!tl+2T!sF-!tT/!u?3!uB+~!s>-^!s5,Q2J!s}-1I!|?&!sO,!ub+!$C&$!sn-!s$9!znAm!zn&l!zn?l!znM20p+01op+01n!zn9!yL-n!yL7o!yL:o!yL+o!yLBo!yL7o!yL:o!wv+o!yL;Q!yG%o!yG@o!yG+o!yG1o!yGB!tO3!u:3!yG1o!yG1o!yG<o!yG1o!yG2o!yG>!wW120!wW920!wW'!sH'!wW;!sh-!wW,!s}6!sS+!sH1!wW;!sP$!wW<!sn%5!sn-Y!s5,!wW?!tO4!u:3!wW0!s>'^!s5,!wW9!sO-!u]+!wW-!sE%!wU8!}v?21!}v%20!}v>20!}vN!xI$3p+022!}v>!xf%2!y0:3!y0+3!y0B3!y073!y0:3!w_+3!y0B3!y0@3!y0+3!y013!y0B!tO3!u:3!y013!y013!y0<3!y013!y023!y0<!w@54!w@+4!w@B4!w@74!w@:4!uo+4!w@B4!w@@4!w@+4!w@14!w@B!tO3!u:3!w@14!w@14!w@<4!w@14!w@24!w@9!}HA5!}H&4!}H?4!}HN8p+027p+026!#D0;!xq-6!xq+6!xqB7!xq77!xq:7!wH+7!xqB7!xq@7!xq+7!xq17!xqB!tO3!u:3!xq17!xq17!xq<7!xq17!xq27!xq:!vi28!vi78!vi:8!u@+8!viB8!vi@8!vi+8!vi18!viB!tO3!u:3!vi18!vi18!vi<8!vi18!vi28!vi7!|ZA9!|Z&8!|Z?8!|ZN<p+02;p+02:!#:|=!v-%:!xB7;!xB:;!vq+;!xBB;!xB@;!xB+;!xB1;!xBB!tO3!te+!xB8;!xB1;!xB<;!xB1;!xB2;!xB8!vR2<!vR:<!u%+<!vRB<!vR@<!vR+<!vR1<!vRB!tO3!te+!vR8<!vR1<!vR<<!vR1<!vR2<!vR5!{lA=!{l&<!{l?<!{lN@p+02?p+02>!#Cj>!tK$>!x':?!vZ+?!x'B?!x'@?!x'+?!x'1?!x'B!tO3!te+!x'8?!x'1?!x'<?!x'1?!x'2?!x'6!v;5@!tj+@!v;B@!v;@@!v;+@!v;1@!v;B!tO3!te+!v;8@!v;1@!v;<@!v;1@!v;2@!v;3!{>AA!{>&@!{>?@!{>NDp+02Cp+02B!#A`@!v,%B!vC+B!wlBC!wl@C!wl+C!wl1C!wlBC!tO+C!wl-C!wl:C!wl1C!wl<C!wl1C!wl2C!wl4!ud2D!ud@D!ud+D!ud1D!udBD!ud+D!ud-D!ud:D!ud1D!ud<D!ud1D!ud2D!ud1!zPAE!zP&D!zP?D!zPNHp+02Gp+02F!zP>!w=%F!w=@G!w=+G!w=1G!w=BG!w=+G!w=-G!w=:G!w=1G!w=<G!w=1G!w=2G!w=2!uD2H!uD+H!uD1H!uDBH!uD+H!uD-H!uD:H!uD1H!uD<H!uD1H!uD2H!uD/!yYAI!yY&H!yY?H!yYNLp+02Kp+02J!yY9!vu-J!vu+J!vu1J!vuBK!vu+K!vu-K!vu:K!vu1K!vu<K!vu1K!vu2K!vu0!ta2L!ta+L!ta-L!ta:L!ta1L!ta<L!ta1L!ta2L!ta,!xVAM!xV&L!xV?L!xVNPp+02Op+02N!#Bs:!v:+N!v:+N!v:-N!v::O!v:1O!v:<O!v:1O!v:2O!v:-!t45P!t41P!t4<P!t41P!t42P!t4'!wFAQ!wF&P!wF?P!wFNTp+02Sp+02R!|v>!ue+R!ue1R!ue<S!ue1S!ue2S!ue'g02RE!s>,T!sw$g02RlS46g02SLS47O1g02T8S48Q!s3'XS49Q1C!s3$U6S4:!s3+TS4;g02V8S4<!s;'VcS4=g02WBS4>Q4>g02WbS4?g02XBS4@!#u{$XmS4AQ1C!$<Y&O2S4Bg02YPS4CQ!sA&`O2S4DO4g02Z7S4EO7g02ZWQ!t;&Q4?O2S4Fg02[9S4Gf0f2g02[kS4Hg02\ES4Ig02\eS4JO2S4KQ1BQ!s9$]Ef0f2O2Q4JO3dg02^1!t?$If1O3S4LO4S4Mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$!%OI$!$>v&`O2f0i247__arith!sI$4Q46!vs$Q!v{&Q!vv&Q!vq&Q4;!uR,=Q!v]$Q4?Q!vS$!v3'IO2S4Ng02^PS4O!s<&2!uW$PO4Q4EO7Q4FQ4M!u-%!tz%!tq'!yL$!sS%Qf0!td%O5!y{,!y&%!yd%!yZ/U!~c%KO!%Fu'2_7S4R!sH3!%Ge%!x#$S!{40V!sF/!t$-!$?R$!s}&!s+%!s^&!sl%TQ2Og02__S4U!s\,XO1f1O3pB0000i252Ha!|W$5Q!sW$!sh'_!sX0!t60!sR$!u6$!v,%VQ4SQ4Q!tp&!u`,S4W!s/'X!t'&!tW%2J!tP,!tJ%S4Y!tM02KO2S4Z!tA/S4[!x3$C!{l%`CS4\Q47g02`cS4]g02aOS4^!sD%b8S4_Q1CQ3!|,$`Q!s?$Q!s:%2sO2!s1'eO2S4aO3O3g02baS4bO2!z&'O3Q!~%,cMS4c!t'%ckS4dQ1Cf2O2S4ef1Q!s5%3O2S4fO4Q!~E,dIS4g!zW9!s=:!{,>g02dmS4h!uz$2!~Z+iQ4CQ!{#+S4jg02ePS4kQ4>!|#D!ss%1!ss+lQ4Cg02f2S4m!sG$DQ1<O3S4n!t-&O8Q!t$+!u98g02fUS4o!uUTQ4NQ4O!ta'!vk$p!uK+q!saBp!u{$l!ts'7!tsBQ!tn^i!#31'j!t6/!sw:!u/I!v|'S4rO7S4sO8O8O8!#4;:i264__x!%&/$6i274__x!#;U$7i284__x3!s4$8!|@+Q1^f!#4N$S4tQ1^f3!|r&u!#3?&!#;_%f!xu$v!sV$f3!#;z/!{G%w!sd&!#<>'4wQ4u!#450!}n-6!s+$7!s+$8f0!#3_/ZO1O2!s2,!#<s%ZO1f5f6f7O6!#6d$i296__sat!#6t$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>>2T!#>>0TO!%Ys&g02g9p+0!%P2-2[p+02W!%0H'p+01gO6Q2~Q2_!sR&!%0,,3gO2S4xQ3!%mM+O5p+02OQ1L!t<$!sp/!#@l&4!tq$!#8:$!%La'S4y!s=$!#Xq$g!%1r,rO2S4z!%a@$4{!sb'!%2<,30O!%cQ%4|Q1XQ2P!sB1S4}Q1XQ36p+02U!sB03!sV$!uS'U!s}0!#<:$~Q2tg02hHS50p!#Af%5!s\?rO2S51Q34g02i^S52!s\HhO2S53!t:%k4S54!s\G3SO2S55!s\%lLS56!s\H|O2S57!tp%m`S58g02nkS5!x{$TO1g0306S5:!ss'2!u1AFQ1:O1S5;O2S5<!t[$31MS5=!uoHFQ2p!xn$5>!sa%2hS5?!saKh!sa%@Q34Q58g034CS5A!u>,5NS5B!u>M2Q3{O1S5C!s}%D!t`%6dS5E!t`;3h!tJ+8>S5F!tJ,9IS5G!tJI2JO2S5H!t=%:bS5I!uwJ!%:$$!%<l'2S5J!sk%<<S5K!vdKq!sa%L!sa%=RS5M!sa0!#3X'!{3,2Q1^!s5,!%gP5Q!xn,!sR%!s5'!#5u%!yE%N!s]5?!s]1!s5'Q!sR7E!sR1E!sR?I!sR1I!sR:g03>hQ25O1S5OQ!~R,!s\%!s5'Q25!t015OQ!}j,!sR%4!sR?6!sR16!sR?K!sR1K!sR?M!sR1M!sR4g03?ES5Pp!xx$!~R+Q!~M,3Q1XQ!sG+!|['Q!|V,3!sD,!{U'Q!{P,3O2!s$[!#Sx@!$b#%2!$b#>2!$b#M!#;2$Zp+02!$b#8!#:0$!#9i$!#9P$!#9?-X!#9?=XQ4~Q2t!yF&V!}94XQ51Q34!|O&!sF83!sf$4!sF<5!sF$6!sF<7!#4E$!xP&W!xP+V!#4;5XQ5<!su$=!su<>!sF$?!sF<!#7$%!yF&W!yF+!t=:D!su$E!su;!#6S&!yw&W!yw+!su:H!su$I!tl<J!sF$K!sF<L!sF$M!sF01!#5K0V!#5K0V!#5K>V!#5K0V!#4@9?!sR1?!sR?E!sR1E!sR?I!sR1I!sR;!#56'V!#560V!#56>V!#560V!#56>V!#560V!#56>V!#560V!#56>V!#560!sR1!#4J$X!{_83!sG0!zi63!sD,!z86!#51^!#3P=Y!#3P=Y!#3P/W!z{4Y!#3P/!sF8!#3P,!sF8!#3P,!sF8!#3P0X!vo+W!}B6Y!#3P/!su8!#3P,!sF8!#3P0X!we+!t=:!#3P,!su7!#3P1X!x>+!su:!#3P,!tl8!#3P,!sF8!#3P,W!#3P9W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P>W!#3P0W!#3P5Y!{_83!sG0!zi63!sD,!z86!#3P[!#AY@!$uJ%2!$uJ>2!$uJM!{=%^p+02!$uJ8!#5%:\!#5%=\!#5%/Z!|T4\!#5%/!sF8!#5%,!sF8!#5%,!sF8!#5%0[!xH+Z!~s6\!#5%/!su8!#5%,!sF8!#5%0[!y>+!t=:!#5%,!su7!#5%1[!yo+!su:!#5%,!tl8!#5%,!sF8!#5%,Z!#5%9Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%>Z!#5%0Z!#5%5\!{_83!sG0!zi63!sD,!z86!#5%\!#3H7]!#3H=]!#3H/[!zs4]!#3H/!sF8!#3H,!sF8!#3H,!sF8!#3H0\!vg+[!}:6]!#3H/!su8!#3H,!sF8!#3H0\!w]+!t=:!#3H,!su7!#3H1\!x6+!su:!#3H,!tl8!#3H,!sF8!#3H,[!#3H9[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H>[!#3H0[!#3H5]!{_83!sG0!zi63!sD,!z86!#3HY!#AI@!%1e%2!%1e>2!%1eM2cp+02!sy$!%1e8!#4y4`!#4y=`!#4y/^!|L4`!#4y/!sF8!#4y,!sF8!#4y,!sF8!#4y0_!x@+^!~k6`!#4y/!su8!#4y,!sF8!#4y0_!y6+!t=:!#4y,!su7!#4y1_!yg+!su:!#4y,!tl8!#4y,!sF8!#4y,^!#4y9^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y>^!#4y0^!#4y5`!{_83!sG0!zi63!sD,!z86!#4yZ!#3@1a!#3@=a!#3@/_!zk4a!#3@/!sF8!#3@,!sF8!#3@,!sF8!#3@0`!v_+_!}26a!#3@/!su8!#3@,!sF8!#3@0`!wU+!t=:!#3@,!su7!#3@1`!x-+!su:!#3@,!tl8!#3@,!sF8!#3@,_!#3@9_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@>_!#3@0_!#3@5a!{_83!sG0!zi63!sD,!z86!#3@W!#A9@!%Fx%2!%Fx>2!%FxM2gp+02!s\$!%Fx8!#4q-d!#4q=d!#4q/b!|D4d!#4q/!sF8!#4q,!sF8!#4q,!sF8!#4q0c!x8+b!~c6d!#4q/!su8!#4q,!sF8!#4q0c!y-+!t=:!#4q,!su7!#4q1c!y_+!su:!#4q,!tl8!#4q,!sF8!#4q,b!#4q9b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q>b!#4q0b!#4q5d!{_83!sG0!zi63!sD,!z86!#4qX!#38'e!#38=e!#38/c!zc4e!#38/!sF8!#38,!sF8!#38,!sF8!#380d!vW+c!}&6e!#38/!su8!#38,!sF8!#380d!wM+!t=:!#38,!su7!#381d!w~+!su:!#38,!tl8!#38,!sF8!#38,c!#389c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#38>c!#380c!#385e!{_83!sG0!zi63!sD,!z86!#38U!#A%@!%\u%2!%\u>2!%\uM2kp+02jp+02!%\u8!#4i$g!#4i=h!#4i/f!|<4h!#4i/!sF8!#4i,!sF8!#4i,!sF8!#4i0g!x0+f!~[6h!#4i/!su8!#4i,!sF8!#4i0g!x~+!t=:!#4i,!su7!#4i1g!yW+!su:!#4i,!tl8!#4i,!sF8!#4i,f!#4i9f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i>f!#4i0f!#4i5h!{_83!sG0!zi63!sD,!z86!#4iUg03@Qp,1vp+02mp+02ig03Af!s0$!$YB2m!#3Y'p+02=O6O4!ze,i!$YD0LO2S5Q!&us+gg03C6S5RQ1!y3$m!$O[%GO1S5SO2Q5SO2O5g03CSQ!sL+nO1!s?$S5TQ5SQ!$kM-!%e\$!$kB1m!w@'!$j21n!}N$!$kB0!$iY-!sL%o!$k2-!$k+AoO1O2S5U!$k/0g03D:S5V!&q3,hO2S5W!sh'!'GO,!s7%!sE$!|%'1i!tr1S5Y!uj&1eO2S5Z!uf,1e!u_,f!$l1'5[!s/'\!uV01e!$l135]!uR1fO2S5^!$l1/5_!$mO&XO2S5`!tL,2X!tL+2Y!tL,a!s/'b!$mW0X!tL5c!$mW0YO2S5d!tL1eQ4VQ4XQ4YQ4[!tX'4O2S5f!tX-4!tX,5!tX,g!s/'h!tX14!tX5i!tX15O2S5j!tX1kQ5V!&jg,!wz$l!vW'!&uy&2S5mQ!x9,{!x93n!sk$!$WR'rO2S5o!sT'K!sk,p!s:'!sH$q!s4&4z!sv3r!sv$l!sv0s!sb'!'L>+5tQ!sk+1s!sk3up+02d!v?$Tf5f0f1O2i2>1!$sk$>S5vQ4TQ!v-$!s5$wf6Q4Hg03Dkg03EQ!s|$`O2O2S5xQ4SeS5yO1S5zQ5gp+02g!t%&:!t%%!s|%Q4TQ4Z!sy'{f;Q5yO1Q4Wp+02j!sX&?!sX3!y5$!sX$|f@!sX%5a!#4E$!sX%D!sX4^!sX'}fE!sX&[p+030!sX&J!sX3!vE&!~F,3H!#3@'12>fK!sl%!sM%!sG-!#3y43I!#3y-!${VaNQ!$~i'!#5d$~!${FC!t^$5SO2!${C&i2?7__sat94!s7$?i2@!s7&!$k?$@i2A2z!$}W$Ai2B!sC&!s~%Bi2C!s7&!sv%C!sN'D!s=%89!s7$Di2E!s7&8!s7$E!sN'F!s=&7!s7$Fi2G!s7&!$mM$G!sN'H!s=&5!s7$Hi2I!s7&!u,%I!sN'J!s=&!tn%Ji2K!s7&!uy%Ki2L!s7&!uU%L!se-H!tA-F!tu-D!s+$!uQ%Bi2M!uh&!sx%!w,%@!s+$?!#=A$!yE&gQ5T!w_%60!xz%60!#:n$2g03F!'MT'D!sQ$!#:z&o!#:z%!s`&!$b'&22O2S62O!'Ms$!sa-E!zx$!$bS'1ZQ22!~U$O2S63!sV&!z,&!s\1!t9$!sI+!t\8!t#$!t\-4Q!tQ+!sy%g03FM!su-22!#<|/m!#<|6n!|%-!#;p/!#<m730!#<mL30!#=g1125Q5WQ5YQ5ZQ5\Q5]Q5_Q5`Q5bQ5cQ!#9B15fQ5hQ5iQ5kg03GaS65!u}&:!u}'!tA&!s;'!s8+!v=%6!s4'!v]'<!s^&!u[25lQ5nQ5oQ5rQ5sQ5uQ5V!s[,>!#@l&67!tC/67O2Q!t1+!wk/@!wk/!t91!#6k-7!#5,-S68Q5wf8Q5xO1!#7<%!#6b&<!sO19Q5{f=!sO%!#73$!#6Y&A!sO1:Q5|fB!sx&a!#6P-F!sO1;Q5}fG!sO&[p+033!sO&L!sO1<!#6|8K!#6|/M!so%!#6|-K!#6|9L!#6|P!%#E\!%3[$!}:$=!#7;'!s^?6=!#7s+1rO2S6>!%%=,FQ!%7D$Q4KQ4LO!#5J$!#8%1!#3~&2!}X$^!~e,!#89+N!#4h%!#6Z$Ni2O!s7&!#6T$O!s+$A!#5#,M!s8-B!#5\,!s8%!#5n$E!s8-!#64$G!s8-J!s+$K!s+$!#6jS!s+$!#6_/!s+$!tv%NO3p+02hO4!#4i+6!'\o,Q64!wW$HQ1Cf0O!#6m%f0!|I01!|I03g03HRS6?g03I3S6@g03J<S6A!#L;%ng03KCS6Bp+02og03LHS6C!t4$\Q1CQ3:!s/&!#DC'!s5&l!s50!']x'!s\&s!#6h&!sE&8!sT1z!sE13x!s62!sF3~!s625!s61!&8`+!s5$44!sE0f!sM+!#Ei&46!zr$O3S6DO3!s$=g03LeS6E!s0$MmS6F!w#$p+03!#;8$O<S6GO4S6HO3S6Ig03PAS6Jg03QJS6K!'CE0!s%a34O1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eQ3L!t\$eO1Q!uTJ!s`%fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO4S6sQ4\Q!z{$RSS6tg03S\S6ug03T<g03TnQ6rg03V7S6vQ1!%#G$6wQ6vQ1IO1O4S6x!sh%Q6JQ6eQ3gQ34!u:&!t5%yO1S6zO4S6{!sP'tQ!t0$W@Q6z!sq/|Q46Q6@!yW%}O3S6~O3S70g03X2S71!|i'Q!#Um+f1f1f4g03Y=S72!zS%1C!}v&2f0O3i2P1zpB012P!#?V-!#>>$S73!#?Y131!#8^92O!#UW3S74!#?k53!#?k4S7!#?n<3!#?n4S76!#?qXQ!#?l'=!#>W&77!#?o/=!uT$!#?d4?!#?d7S78!#?gAA!t6+9!s-&:!t%&79O2S7;!#?m8C!s]+<!tE8=!#?J'!#?b'yO1S7>!#?e%m!sA$!#?T&!sA$?!#?W$!#?-$!#?F'!sA$@!#?I%3!sA$!#?8&!sA$A!#?;%6!sA$!#?&9N!#?&-S7BfM!sd&C!yP0N!yP:O!xP/S7DQ1C!#?64d!zz$O2S7E!#O9Ipg03Y[S7FQ!%A,'!#O3:!zD$6S7G!|&,0f0O3!%<_$S7Hf0fQO!sY%!#>o$N!#<+,!#=|~!#=|oQ1gf!#LK%g03ZBS7IQ1rg03Z_S7J!#39&O1S7KO2S7LO2S7MO2g03[?S7Nf1Q7Mg03[bS7OQ1XQ!%@d%Q7MO2S7PO2!s;/!xP%!t0$!%S_,7QO2S7RO2S7S!t$$\MS7TQ4vQ7P!s+$Sg03]6S7UQ4v!s%$Hp-0Q4v!#?9%]\S7VQ!%B`&!wo$i2Q1x!x0$!%MH$!%L>$3^AS7W!%BT$0O2O1i2R1y!sM$R!sS%S7Xf1f1!#@d%1O2Q7MQ7Rg03^_S7Y!t3'!s%/_!t?$!t:'!s19_!sS&!s}$g03_ES7Z!td+_hS7[Q1_!td&4O2i2S1m!sc$Si2T1n!s1$TS7\Q1`Q1`!sn%!%Q7$7]Q7LQ7QQ!tl87I!tlE!sJ$!tl+Q!tg'Q7[Q7I!tb,!t]%!tX'^!x1$r!tX'rO2S7_Q7K!xE'g03`LS7`g03a1S7a!ta-JQ7J!tY;a!tS'Jf0O!#Ko&QS7b!#>%'!%Wi&!tG&!y[,cO<OBOBO<O6Q73Q74Q75Q!#8cDR!zP$Q!#SM-!s4$!#4A$7R!#42+d!#SI57Q!#SB?!{;%e!#S6/!#9}C?!#Rk6?!#9z&7;!#RID!#8o%S7f!tV'<!#R::E!#R:<S7gp+02l!#9H'Q!#9A'o!#9A'Q!#9:'2!#9:%4TQ!uh$12>Q7@Q7dp+035!#9<&|Q7A!#9P%8!#QJ%K!#QJ/7hQ5}fL!#8{%i!#9a%;!sR&Q!sR1j!#9r8S!y$%k!#9u+lfR!sx&m!#9u/!sP&n!#9x5T!#9x0oQ!#9x5!#9n-!%RaP!%QhG!#bO'S7p!%Rdk!%Vp'@O3!#Ra'!%Re<!w1$6!|z$!#R`%f0O2S7qQ1^f!#_V$S7r!#856!#R|$!#C+/6f0fVfXO!t&%4i2U!#S#%!#c<$Ui2V!s7&!#c6$V!s+$A!#:N,?!s8-!#<L~!#<Li!s+$!u<%UO4O3O6O8Q3[Q48Q1AO1S7sQ7s!vx$BQ1?Q7sO1S7tg03aPS7u!#I2%o!&bJ$g03bQS7vQ6B!#C:$!#Ryj1O!#Ry?!sE,!#Ry$!s6-!sF3~!s625!s61!#Ry7!sE+f2Q!#R`@Q6EO3Q!#RV$2p+033O2Q6GO4S7wQ6eO2S7xQ3LO2O!'q0'O4g03cVQ7s!zt%y!#e_&g03d8S7zf0O1Q7vQ7wQ6rO2O3O2i2W2bs!{^$WO2eQ!#WE+Q6HQ6sO4eQ6?Q6@Q6IQ6xQ6~f!#h:&7v!sI$wO2!s1'!#Ng%2S7{O3!sr4x!sr1{Q6}Q!#Nq,!%W~0!s/+fJQ72!vn$!s@+!#Ex%!sI,0O!}p%P!#;RN!#:8977Q!#LB77:Q!#K;2Q!#K45Q!#K,5Q!#J~5Q!#Jw37BQ7CQ7DQ7GQ7Hf0!#wW+!#HE~!#HE~!#HE-!x,-!#G=,7J!#YT$7|O2S7}O2S7~O2Q7N!sU,7~Q!#H:$5pQ1^!s>/O2S80!#72$!sB2!#HH/rO2S81O2S82O2S83O2Q7TQ5pQ80!s+$3Q7UQ5pQ5p!#H9%5pO2O3Q!#H42!#CG&^Q7X!ze5!#C%&!#|S'Q7~Q82Q!#Gm^!#G$'7]Q7}Q81!#Fu_!#FD'7_Q7|!s/$`Q!#F&Kb!}S$rQ7_O<S84!#ESV!}#F!#Ew$8!#rF/8!#S:+8!#@1+85!#Ew58!#r;@!xo%6!#Ew/!~A0fQ!#D4,!$#}$!sU$12>Q5zQ85!#D=/wQ7?!~^%!#D='5{Q7@!~^&!#D4;7h!~^$!#Ct/7jQ7lQ7mQ!#BY[!%rD?3e5S87Q!#AN%AQ1CQ30O2O3S88!#A^00Q1dO1O3S89!#Bm&8:!%oaC!$#@E!%q/'8;!su,s!%nR>!#Bk,^Q1Zf0!%hH,8<!y%%f!~7$!%kK+f!#nn$f!%{e$!#IY0!#Bs&!#9-+cfkO3S8>!t>$!#6^$U!s+$!#Biv!#6F$I!s8-!#Bi~!#Bi9!#Ba-7tQ!#BT2Q7xQ3gO2O1Q34O4Q!#?%+Q!#>|0z!#>|$!#>v;{!#>&0!#f6'!#</$!+]r&!#>v&zO2Q7{O3O1!so4|O4eg03eX!sq%O2O6!s$%g03f9S8?!sT/!#gd%sQ70O3O4S8@eQ8@g03gA!s?$!t%'oQ7wO3!sU'|!s/'!#hM'!#i$'s!#h>+!s$%S8Af0O4Q!tF+oQ7wQ8AO4S8BeQ8Bg03hPS8!#@1$!'%{%31Q37O2S8D!'yL3!sD&<O2S8EQ3=O3S8F!sG6?O2S8GQ3@O3S8H!sG6BO2S8IQ3CO3S8J!sG6EO2S8KQ3FO3S8L!sG6GO2S8MQ3KO3S8N!sG6MO2S8OQ3OO3S8P!sG6QO2S8Q!y`$!+=k11!+$i31!%nF$!s$8S8R!#41$S!t36TO2S8TQ3VO3S8U!sG6rO2S8VQ3!'Dr%32!'-T$S8W!sS6vO2S8XQ!'>76!#l>%!sa$Y!sa6wO2S8ZQ!'8j&!t6,[!sS6yO2S8\!'4?'!sS,]!sS6}O2S8^!'0f'!sS,_!sS543O2S8`!'0o7!u8/aQ2OO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO2S8kO2S8lO2S8mO2S8nO2p+022Q8CQ8FQ8np+01n!s4$HQ8mp+01j!s4$JQ8lp+01f!s4$LQ8kp+01b!s4$NQ8jp+01^!s4$PQ8ip+01Z!s4$SQ8hp+01V!s4$UQ8gp+01R!s4$WQ8fp+01I!s4$YQ8ep+01E!s4$[Q8dp+01A!s4$]Q8cf|!s1$_Q8bfx!s1$aQ2OfwQ1VO4!s$?!w$,8DQ38Q!#Q8'1!#Q8k2O!#Q8?!sE,!yn+Q!#Q8-!s6-~!s625!s61!#Q87!sE+f3!#Q8M3p+034!#Q8&8oQ6KQ6cO1S8p!'GC28E!vV&8oQ6e!sD4G!sD-KQ6fO1S8q!sL4I!sL1gO1S8r!sL4K!sL+g03hkS8sQ6eQ6vQ!$l:$S8t!sY4M!t#-vQ3JO1S8u!sL4O!sL1NO1S8v!sL4Q!sL08RO1S8w!sL4T!sr1UO1S8x!sL4V!ug1hO1S8y!sL4X!sL,8s!sO$i!#~O$6j!ug%z!sY4Z!t#1kO1S8{!sL4\!sL1lO1S8|!sL4^!sL1mO1S8}!sL4`!ts4o!ts&!&#`$8~!sY&2OO!$UO?S90eQ90eg03j4Q8o!#5H%\g03k=S91!#FY$k]S9!sS$3g03lfS94Q1CQ92Q1`Q8pO4Q4\Q93Q!s=,rQ6e!s=53>Q8q!s=6AQ8r!s=6DQ8t!s=524Q8u!sT6LQ8v!s=6PQ8w!s=6SQ8x!s=6qQ8y!s=6uQ8z!u\6!#mP%8{!tt6CQ8|!sp6|Q8}!s=542Q8~O4Q46Q93O1!#38>O3S95O3S96eQ96Q8!#du+Q3:O2S97Q1^Q3:!#>^3!s%~!s%UH!#?~:!s$1S98!sKE!s$AS99O1S9!v9$;O!$`5&5mQ1^!#9O+!sE%<O2S9=!sH't!sH$l!sH0>O2S9?!sH&2EQ1^!+n|0aO1S9@O2S9AO2S9B!sP&!we&sp!$,@&S9C!wl$!s8'Q1FQ98O1S9DO2S9EO2S9F!sc0!#:e&O2S9G!tF$8!th0HO2S9I!sY1z!t>-J!sZ$!s8'Q!t6%KO2S9L!ts1x!s[-M!ts$x!s[1NO2S9O!s[1!t8/PQ!&<G&!uP'12Q99!wR%QO2S9RO2S9S!sh1!$0T+S9TQ!&Mu&3!'6`&S9UO2S9V!s[15!s[-W!s[$5!tz1XO2S9Y!s[0!#=G&O2S9Z!xQ$~!vg0[O2S9\!sY0!#=k$!t6&]Q1^!s8,!t6&^O2S9_!s[/f4O2S9`Q1^f4!#o:$9aO2S9b!sK&!#_41!tJ%cO2S9d!#Dt$9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2Q8CQ97Q9;!$6-/!u;&r!$6-2!'64'!#tb15O!$6-49s!$6-56!$6-59t!$6-;6O!$6-49u!$6-b!$M-&S9v!tB'!s>'!$6-7B!$6-89w!$6-AD!t6+x!s-&y!t%&9xO2S9z!#{a8F!s]+{!tE8|!#i]+!#iq/!#i]%!#iq03!#iq56!#iq59!#iq%!#zv7QO!$5j-9}Q!$5c1Q!y,:R!x,/S9~p-0Q!#zlo!#^'>!#_K$!#_Q%!&^Q'!#9lF1Q12Q4!#9#B:0O2!#`O&9O2S:1O3!t735C!sS'2O2O3S:3Q4O!#_g+g03mFS:4!u<7f3O6S:5!#|m-!$PnCg03mj!s4$pQ:1O3S:6O!&TG+!#`i>i2X4__p!&PC$X!wn&!#4S%ZQ1ZQ:0!u\$Q:2O2S:7f0O2f!$X5+2Tf1!u|&8!#|g0!s+$Xf0Q1k!$o5'!{K%!$_N$!#pY~!#pY~12NQ9rQ9sQ9tQ!#4A[9vQ!#3L79yQ!~E~6<Q!}z%!}H$!}Ks:5!$XoXpQ4CQ!#ia'Q!{|:4O6S:9!&Zc0!s}?:6!$Y6+9:O2S::!{yJ!{q%i2Y4__p!#e5$Y!vM,1Xf!,9R$^f0Q1fO2f2O!$YW%:8!t8$!{l5!s+$Yf0Q1jQ1YQ:7!$x//!|'0!{}%!|'~!|'~!|'$O4Q8CQ9=Q9qQ8CQ5mQ9<!|?~!|?~!|?4!|<p8;Q:5O7S:!#qA,q!zYIS:<!#7O,^!$58&:=f1O2S:>Q4v!zB5S:?f0Q1}!#LC'p+03D!#73~!#73~!#73~!#73~!#73~!#73f!#z?11y!#@L$@!#7I/S:AQ!#71$S:B!#@4IpQ4CQ!#7%'S:C!{QI!#6|<!#z+$1y!#z+&:D!#7/$S:E!$=j$!#8C$F!#74>|Q1w!{v2!#6~~!#6~~!#6~2?Q9pQ8CQ5tQ9>!|2~!|2~!|21Q:<Q!#4q$u!#Yl'p+03E!#4q~!#4q~!#4q~!#4q~!#4q~!#4qvqO2O3!#E91!#Dv0!#4;k!,Z7&!#DA%!#4'@tQ1m!{02!#4'~!#4'~!#4'2BQ9oQ8CQ2EQ9A!#D'~!#D'~!#D'~4qQ!#U80!#D$KG!#D$+7qf1O2!#Cs9Hf0Q2H!#hL'p+03@!#6$~!#6$~!#6$~!#6$~!#6$;!#5}s!#BYB!%,W'GO2O!%+t+!#C@L!#SN%@!se,!#60H!#6#-Yf0!tO%2!#C#%@!#[x92E!zv~!zv~!zv=!#5n%FQ9n!s/$CQ9Efp!#>6~!#>6~!#>64!s%2!xb$!s%74\Q47Q4]!'<#/32O2!s7'!'<A1tO2Q4aO3S:IO3S:JO3Q!'<90S:K!$v\+c!s`$!s+%!%6x$f8!s<1dQ1Cf6O2S:Lf5!s5&8O2S:MO4f8!s\'O4O4f!sv+ff2!s{24!su07O2S:N!sd1O4S:OO4S:P!$Ij^!$HE&!'=1&4!%?t$!#MY&Q!':+}!tA$2B!t<-R!#`#::O6S:SO7S:T!$K&_!#C>%!tH%oO2S:UQ4pO3Q7F!s<'`O2S:V!#CL&!$L?bOQ:U!srK!#6y9!v09;O6S:W!s[R<O6S:X!s[R=O6S:Y!#d7AV!$P+3c!|I%Z!#8Y'!'@j~!{#+a!yd-[!uH;>O6S:\O7S:]!t_~!t_%4!t_-^!t_;?O6S:_O7S:`!t_w!#rw%!'E9&S:a!tW;@O6S:bO7S:c!#=PUD!ub-d!'D6$S:e!s,%f!'DF@!#=g,7!s+$8i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x!sV%\i2]4__x!s^%]i2^4__x8!s4$^!#Mk-i2_4__p!t:%_i2`4__p!t-%`i2a4__p!t-%ai2b4__p!t-%bi2c4__p!t-%c!#:'P!#dh$7O2S:g!$&v+!s6$hf9O2S:iQ1!$hs$Zf7f2O2f6O!'Ta%!#9+$jQ1Xf=Q1Xf>Q1Xf?Q1^f8!%kJ%O!%kz&^!sU+kfA!s:%:kfC!sD&YQ:7f8O2fE!#AM$8!wq$!#~6-!s+5S:l!sA8!'G=1!s+$!%^=$[!s+$\!s+$]!s+$^!#QE-!s+$_!s+$`!s+$a!s+$b!s+$c!#wj%uQ1}Q23Q21Q20!$0P+S!$0P&:!%k}+!sA-!$/0$SO!,bV,!%cg+!%b3'!%i<&!$4_$SO1fifpp!+|_&Up+03Cp+03Dp+03!$%b%!#Bo$!#DC~!#DC~!#DC+IQ9m!s/$GQ9H!#`8~!#`8~!#`872=!$9<'p+03B!#`8~!#`8~!#`8~!#`8~!#`8>!#5xH!#I$,:J!#HI3n!#HI8!#GR/9!s6&:Nf9!#GH+S:oO4!sB+!sX4dQ1Cf9O2O4S:p!s^/!#Hf9!t0%Lf5!t0/q!#Hv':M!tJ1r!$U}%!#HiA!#H/[:RQ:WO7S:s!#G7k3tO2S:t!#G/&gO2S:u!#GB/AO2S:v!#GBmu!#>n'w!sugt!#H9aX!#g3`:v!#g'2!#M4\!w,,:Y!#GbH!#FKD!#E4D!#C},:C!#C8$!s$/!#CDL!#C<$!#C4$!#C+$!#B|$!#Bt$i2d4__x9!s4$d!#C&-!#Bz$!#Br$!#Bj$!#Bb$!#3WP:kQ1XQ:jf:O2S:x!#B@-8!#B@/9O2S:yQ:y!#B9%!#k-&5f9!#k,%!so$yf@!#BK2!s`$zfB!sH&zfD!#BK-!sD${fF!#BN$9!$1%0!s+S!#BQTd!#BWF!#BQ/<Q29Q!#B<8!$MR$S!$ie'SO!+'z+!#BF>!#=,&!#BE&Ap!,Ie&Ip+03B!#BJ2!#<%$!#BJ~!#BJ~!#BJ+LQ9l!s/$JQ9Kfh!#_g~!#_g~!#_g\!#^m:!#<p/8Q:q!#^N$!sC9!#^k6:O!#<?f!#\1hpQ!#;b1lO2S:|!#9wI!#;5E!#:A9W!#:[T!#Z[C|Q4CQ!#ZH'S:}!#9g1:eO8S:~!#8Tr!#8FGB!#SzT:gQ!#S\-2f7!#8B%!#R1~!#R14S;0!#6a/;Q2:!#6dF!#6ZG!#70&!#6[3!#6V4!#Qz~!#Qz~!#Qz2OQ9k!s/$MQ9Nfd!#6V~!#6V~!#6V\1!#oB:4!#oB+!s7%3O2Q:IO3!#o13!#McG:q!#MN,:pf9Q:o!#nmD!#L`l!#LAE!#G}Vp!#n3,uO2S;1!#7S'!s^?;1Q4OQ!#8$'!#Lfa!#94$:u!#n4'!#9%~!#9%%!#8g?!s@:\Q!#8T3!tDR[Q:_!sd]^Q:b!sd]!#iV;AO6!#:v-d!#LQ|!s+$d!#;%z!#LR$:x!#K8$f2f8O2Q1Yf8f6!#Km$!#;C&8f3O2f7O3!#LR,f@Q1XfA!#K`$!#go0:z!#g[&:z!#gT$XQ:{fG!#L6'D!#L6~!#L6X!#<\$!#<YN5p!#L?W!#=9'fifp!,9]$A!#L=<!#;E$!#<e~!#<e~!#<e+SQ9j!s/$PQ9R!#ga~!#ga~!#ga0GQ:Hf!#mu$!xo+7kO2!s5,fo!$9~~!$9~~!$9~~!$9~~!$9~~!$9~0rO!$9LVQ!$9L^^f0!&hP'^f1!st$!#5m3Xf!+u8'!zE'!zQ0n!$9Y~!$9Y~!$9Y3VQ9i!s/$TQ9U!#3Y~!#3Y~!#3Y7:m!#9^+fp!$FJ~!$FJ~!$FJ~!$FJ~!$FJ~!$FJP!+QL-;2!#3w,;2!#3EZ!+K;$4t!#3>77n!z6~!z6~!z6;!#3/%YQ9h!s/$WQ9X!#UG~!#UG~!#UG=!#IP9n!$D]?7!s<::NO4f7!#yz,;3O4S;!#Te,!sW03!s6'dQ1Cf5O2S;5!se/O4!$E&;:L!sO1S;6!#{2~Q!$C^<9O6O7S;!$>Vx!#V%$aO2S;8!%/@/Q:S!#{Eg;8!#zNa[Q:W!#Sj_X!#Sj_Y!sd/q!#SNw!#SB<!#S0G^Q1If6O2S;9!$<++6O2f8O2S;!/:?%f6f2O2f:O2Q:hQ1XQ:gf=!#RZ%gf?!#w~-7O2S;;fA!sQ$!#R[{!#RO;!#RC-!+|2&!#Qu/O2!#h,D!#R?=!sv'!#R?+!%>%$p!#R5+!#7e$!$5u~!$5u~!$5u~!$5u~!$5uC!#9FV!#961;5O4f7Q;3!#fh2!#8+j!#7M[:S!#fYF!#ey6!#tc&!#4<~!#`X2i2e4__p!sp%e!wqQ;9Q;:Q1Xf:!#`e$!#`\%Xf<!$I<-^f7!#`F2gf@!s0+!$,j%;;!$,j$^f7!#`FT!#4]g!s+$!#`-%!s+$e!#`47!,2E&!#`'0!#4y;!#`9G!#4x3!#`/4!#3F$!#GK~!#GK~!#GK+\Q9g!s/$ZQ9[!$Hj~!$Hj~!$Hj87!%W?'p+03C!$Hj~!$Hj~!$Hj~!$Hj~!$Hj`!#9m3!#KQ3;5f3!#Jf+!#9`~!#9`N!#JIU!%'U+!#JR$nO2S;<!$CSf6=Q4OQ;<!#K@'W!#w<cX!#JP_Y!#JP_\!#=2-C!#JN~!#JN3B!$D5N!#<v-!$CZ&2f6O!$CZ+1YQ2!s8$f;!#<u+;9!#JW&;9!#JW06O2!$_?$^f6!$CTN!#<vm!#<j/6Q20!#<N:!$^BE!#7=&!$3E%!$^74!#JE~!#JE~!#JE'!#<K%_Q9f!s/$]Q9^ft!$Bk~!$Bk~!$Bkg!$xwD!$As~!$As1U!$/e%!$vh3!$m@T!#3W?!$?LMQ!$=G1!$hU&!#T@9s!}#O!$hq'!$hC/Qp!$hC~!$hC~!$hCFbQ9e!s/$`Q9a!$#`~!$#`~!$#`9f!'Fc$fTfV!#s+~!#s+~!#s+~!#s+~!#s+~!#s+/!&m5/7p!#rWT!&l0$^f!%v0$!#>R3!#~o'fT!y`~!y`~!y`5!~X&dQ2OQ8CQ5pQ9c!~X~!~X~!~X2!yqX8!%deNQ1CQ:=!%GP1f!&VC,iO!sV%!#3o~!#3o~!#3o~!#3o~!#3o1!xyZ:!#MN/!xyE8<!%TI1!xy/a!xy~!xy~!xy/O4!&M9H!#rS%g03nMS;=!&M;%2!&M;k3O!&M;?!sE,!&8Q+!&M;-!s6-~!s625!s61!&M;7!sE+f4!&M;M!sa$5!&M;&;>Q6cO2S;?O2Q1^Q;?Q9:!$nk'!&7f&;=Q;>Q6dO2S;@!sO&@!sO>fO2S;!#RP$Q;A!sO>gO2S;B!sO&B!%N=$!sO8hO2S;C!sO&!%8<%!sO8iO2S;!#iq$Q;D!tI>jO2S;!%4B$Q;E!sx>kO2S;!$qC$Q;F!sO>lO2S;!$L\$Q;G!$>4$!sO8mO2S;H!sO&H!,k%-!sO2nO2S;I!sO&I!tI>oO2S;!,ds%;J!ul>pO2S;K!sO&K!sx>qO2S;L!sO&L!&6l%!sO7yO2S;M!sO&M!tI'!&MLC;NeQ;Neg03oRQ;>Q4\Q91!&rH$O2S;OQ94!&rV%6cQ9:O4S;PQ4\Q!s@0d!s@&Q!s@4f!s@&R!s@4gQ9@O4S;S!s@4hQ9DO4S;T!s@4i!st&U!s@4j!sZ&V!s@4k!s@&W!s@4lQ9QO4S;X!s@4mQ2JO4S;Y!s@4n!st&Z!s@4o!tj&[!s@4p!sZ&\!s@4qQ5SO4S;]!s@4y!st&^Q46Q;OO1S;_!#3`>O3S;`O2S;aeQ;aQ1VQ2OeQ2Oeg040\!#6o%3!#6ok4!#6o@4!#6o14!#6o14!#6o14!#6o14!#6o@!sE+f5!#6oM!t$$6!#6o%Q;_O2S;beQ;bQ8Cg041fS;c!&kn$33!vO&4!vOl5!vOA5!vO25!vO25!vO25!vO25!vOA!sE+f6!vON6p+037!#:@'dQ94g042oS;eQ4Ig0446S;fQ6eQ1rQ2JO3S;gQ6uO4S;hO4S;iQ1XQ!vr-!sh$Q!sc$Q;fQ6zQ3g!s^&j!s^&kO4S;l!s^?jQ4!}Q$mO4S;n!t0Be!'L|%2lO1S;oO3S;p!sf&qO4S;r!&Kh$;sO2S;t!&K1$!#6S$3lO2S;u!s4$!+1|,2J!,ub%!&KR/5O1O2S;v!&KR26!&EK97!&KR5;w!&KR58!&KR5;x!&KR;8!&KR5;y!#HrY!&KR'!&Jz&S;z!tB'!s>'!&KR$9z!u@1{!#IP55VQ!&JJ%S;|!sm&9{!'Ga:H!'Ga=;}p!'&6'!#J?02!#J?55!#J?58!#J?5;!#J?%7lQ7CQ7o!#W0[!&5|-!$>{D!#dy'6>O3S;!'Ek'<0!#WOO:>!vc'Zf!+/`%<1O2S<!#WV9!&6Z0!&Fg~!&Fg~!&Fg,S<3Q;vQ;wQ;xQ!{Y\;zQ!z{8;|Q!z4~!z41!z7]!&57I!#{m+PO!%[Y$!,wc'<4!z4JB!&$,0:E!#5~$f!#5w,S<5!z:5!#ur$f!&5#6FO4S<!,v/%!xB%!xN-!#Ro~!#Ros!#Hf&1ZQ7vQ;d!'Gf$<7!}N&8O2S<9!#9O%<7!vP,O2eg045=S<:Q;dQ;gO2eQ4Ip-0g046CS<;!#:x&hO3g046`S<<!#;A,g047eS<=!sL-S<>O4Q!sv%<>O2n010!s#$20101eQ;ieQ8CQ;lQ;t!#;B,hO2S<?Q1!,S9$!x;$@!|m~!|m~!|m1Q!#a7c!#7xM!&Yn%gO2S<AO3S<B!|u+C!#a}I!#7z,!sn%D!#hO0!#\<-k!#\<~!#\<~!#\<+S<E!y|~!y|~!y|h!#b:+!#7,DQ!#b:$!#6a0!x|/cO2S<!wM%!#6L~!#6L~!#6L;zO2S<G!{x&HO2!#6I&G!#6I-S<Ie!#5O%;j!#6G'Q!#6B+kO3Q!#6=/Q!#68+kO3S<J!#68+J!#685l!#68$nQ;sQ!&zY$<?Q<!$I6%1Y!#LI%2S<!-Di'48BS<L!t@+3i!'A+$4JO3S<MO2!{b~!{b~!{br!#7&E!#x98<CQ<4O7O8!|JJ!'I=,Q1Zf2!'E`$!yc&f2!yb/!$7t4Q!'I</!#q|~!#q||8CQ<KQ<M!z5~!z5~!z52!z23!$Ef%!z7,!#=O><AQ4OQ!-LqD<Kf!+?6%!va%!vm-!xe~!xeqg049BS<N!#45+hQ34Q!#<h~!#<h~!#<hq!#MOE<B!#TZ$<O!#MR/!#3|I!#:I%DQ1r!-Rs/!#3]%!#=I~!#=I~!#=I+Q7Og04:RS<P!+#>'34!#6V%!-X1&rO2S<QQ7V!#id%<PQ7JQ1Yg04:lS<R!+#x37c!'aG,!#4_~!#4_~!#4_l4BQ4OQ!+M='!#4_<Q!#4_~!#4_~!#4_+O4Q1!#=A&3hg04;NS<SQ1<f0O2S<T!#e7$<TQ1ZQ3hQ7|O2S<UO2O2f=f1g04<8S<V!sg+Q!sb%1O2S<WO2S<X!se$WQ<UO2S<Y!#CF$!s<+!s{%!'|]&S<ZQ7TQ<XQ<Y!sJ4!'i@,rO1S<[O2S<\O2Q7WQ<XO1!'lQ@<WQ<W!'lE%!tg%]Q<UQ<\!'lB9Z!'kLD1!+34&!+3C41Z!+3C9<^Q3hQ3h!sZ&3hO2Q7|Q<[Q84!'kJ$f0O4Q<Z!#iv/8O!vn$_!#iv29!#iv9:!#iv5<`!#iv5;!#iv5<a!#iv;;!#iv5<b!#ivb!+1>&S<c!tB'!s>'!'6J7G!'6J8<d!#j58!s^+I!t6+e!s-&!+3&&<e!#jG:K!#jG=<!#4d,!#4x05!#4x58!#4x5;!#4x5>!#4x%!'6D7VO!'6D-<hQ!'6D1V!y#:W!x#/S<i!zw'!#5{2!$bU$ef1!%/G,<j!$CcY!#DB@BQ!-^&0!#76?iQ4CQ<O!$ti4!%-1Wp!tI0S<k!tLG8!%,]&!%ErI7!#3P&!#Ls$Zf0!#SX%l!'5K$^f1Q1ZQ<l!#5T'!sQ%f1f2O2S<mQ1^f2!#]3%0!sH%!#fo37f0!#6o%RO2S<n!#WG+P!#n2~!#n2~!#n2+i2f3Hx!#<O$fO2i2g2H!+FW$g!#7$$O8!$:_&<I!s+$!#Ua%Q!#U\-8Q<HO1g04<_S<oQ2TQ2J!'o|%!#Us%O2O2e!#WR1;jO4!#Wz4m!#Wz=mO3S<p!#Wz+p!#Wz5n!#Wz$rQ!$I/$1XQ!#{H4;o!#Rv'!yR'r!s;$S<q!uU6mQ2t!#X3'r!#X3~!#X3~!#X30!$Ptr8;!$Q6;AQ:5!#3WF<0!#rSJAQ1C!wv&s!#r^1!%R4SQ:=!s+$Df1!x~'<!#Y8&!y@0!#y|8|!#y|~!#y|~!#y|:Q8CQ<qQ<r!#Ki~!#Ki~!#Kil6>Q4OQ<s!#KiCq!#Ki~!#Ki~!#Ki+Q!#YE-lQ2tQ!$#t~!$#t~!$#t~!$#t>;~Q6=O3S<t!#YKO!#4=%B!$#t8Q<1!+x`$!#Y]2!$#r-Q!$#Z~!$#Z~!$#Z+Q7OQ!#Yd,2t!#Yd022O2S<u!#Yd4Q!#Y_82tQ22!#Of%!sb%v!#Yj~!#Yj~!#Yju=!#5#Cu!#Yj~!#Yj~!#Yj9lQ!#Y[1lQ7J!1>c$<wO2S<xO2!+'1$=f1Q!#Ya+l!#Wn%y!#YW&xO2S<z!#>e%y!#Y3,l!y~$O!z&${Q7TQ<yQ<z!sJ3!#X$,22O1S<|O2S<}!#YW%y!#YWH<]Q<xQ<}!#YL_<^Q3lQ3l!#Xs&lO2Q<wQ<|!+EzQ!|x%<vO<!#YQ-{Q<_Q<`Q<aQ!#Wb[<cQ!#Vm7<fQ!#Ul~<Q!#UI$!#To;!#TZx;~!#TZTt!#TZK!#T,H:@!#T,c!#j5$~!#T,0~!|&+!|E$!#S|-1y!#S|>n!#H''!#Sr~!#Sr~!#Sr-!s+$f!#c3%!#Se31XQ!$;X-!#QY1!#QN78Q<8O1Q!#Sx$;o!#X3$!#Sx?p!#Sx6q!#Sx=qO3S=0!#Sx'=0!#Sx5re!$iw,g04=?!sr/!$_2$!su$O2S=1Q;hQ4\Q=1Q;k!s/'m!s/'qQ46Q=1!+%j+S=2O4S=3eQ=3g04>Ip,2fxQ2_g04?VS=4Q6SQ4\Q4IQ6u!s/-6Q4I!sl%S=5Q4\Q1?Q92O1g04@dS=6Q6rO1!s>-Q=6Q6zO!,5E$!s9%!se'7Q95Q;`Q=2!#3g$!$XVd6O!$XV?!sE,!$XV$!s6-!sF3~!s625!s61!$XV7!sE+f7!$XVAS=8Q6E!$XW%7p+038O2Q6GQ3a!,n|$34Q3cg04AjQ6vQ3dO1S=9Q4\Q92Q6K!#Bt$!s4%8{!s/'p!sF-s!sF+6KQ2t!s4/!+f6&!s4&2!s403!s4,e!s~'~!s/'q!s/'r!sJ'vQ3nO1S=:!si,6P!sw/6Q!s40R!s40S!s40T!uI,y!s/'z!s/'x!sO-X!sO,t!s/'|!s/'}!s/'w!sX-]!sX,~!s=-_!s=,v!s=-a!s=,!{V$!zq$3!s$aQ4\g04C4S=;g04D;S=<!$]p&tQ=:O4Q4\Q=;Q=<!$]O%34!,8:+!}q$;!|D'=Q2dQ6y!ts%;OQ!$jO'!$j>'!$j,'!$it'!$ic'!$iR'!$iA'!$i0'!$hw'!$hf'!$hU'!$hD'!$h3'!$gz';^Q!$h'12eQ9Q!uG%!s=0!#Jj%!sB8f!s=9s!s=9t!s=83!t&932!s=93!s=94!s=86L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!$p-B!s$c!tF$eQ;g!s/'j!s/4pQ46Q;e!~f'>!s]%6!#>C%;eO2O1Q=!$vb&!s%&2Q1CO2S=?Q7aO2S=@Q92O2S=AQ94Q!s4$!s/$?Q7aQ94!sV%!,Eq$O4!$Dp$6!+Bp%!sYELO4!+we+Q6rO!#4h$A!#6=%9S=BQ8AQ4HQ91g04EBS=CQ48!+]'$2S=D!s~$!s9+Q!sU$O4S=EO2Q1BQ=Dg04FLQ2_Q!#@,%JQ=5Q=7g04GNQ3a!#?6$g04H[Q1CQ=8O2Q=2O5Q!+^8&8Q=EO3dQ4KQ4HQ1=Q38Q3aO1S=FO2f4f3f2f1f0OL!-,9-g04I;S=G!$ql%6!$qlk7!sE,!#@<6!sE,!#@<$!s6-!sF3~!s625!s61!#@<7!sE+f8!$qlM8p+039!$ql&=Hg04JAQ=BO1S=If!--w%16Q15O1S=J!$Kd'KFS=Kf0g04LNg04MWQ95g04N`O2Q=IO2O2Q6uO3S=L!+N9%1Sf2f!y,$M!+[g%8f1O2O!,dN%i2h1rpB112h!wi%OdS=!#e?&5Q=HQ=BO4!-2<336!#B>%5!-2<38Q7vQ!uG$Pi!uG&OO!#FW$QlS=PQ=H!s_$g04S4!sG&Q!-2W'!#N'$i2i1!,?7$i!-3m1!yU+7!yUl8!yUA8!yU28!yU28!yU28!yU28!yUA!sE+f9!yUN9p+03:!yU+RQ!yK,=JQ!xk+!xb+9!xb/!x]+Q!xX+6Q=R!xX:7!xX&6!xX:RQ!xN%Q=PQ=R!ss&!x?3!x:%!-9#?38!t7&7!-9#=37!-9#L3;!vC$!uu$!/w58!yh19!yhl:!yhA:!yh2:!yh2:!yh2:!yh2:!yhA!sE+f;!yhN!vK$<!yh+S!yhC;!yhB8Q=S!yh:!0Mi%38!yh:S!yh/!#4a$!yh5!x%0:!x%l;!x%A;!x%2;!x%2;!x%2;!x%2;!x%A!sE+f<!x%N<p+03=!x%+TQ=If1!x%51Sf3!#^5$!vr$<!x/B9Q=T!x/::!x/&9!x/11!x/'T!x//T!ss&!x/1!~iA<!t/&;!~i?;!~iN?p+03>!vF%!~i7!y`+<!y`l=!y`A=!y`2=!y`2=!y`2=!y`2=!y`A!sE+f>!y`N!v@$?!%6;&=If3!y]86!y]-?!y]B<!vw&=!vwl>!vwA>!vw2>!vw2>!vw2>!vw2>!vwA!sE+f?!vwN!z>$@!}Y+U!|g:!0Sm%3!0Sm14!|g'U!|g/U!sP%!|g3!wu57!wu-@!wuB!%Nt&>!wul?!wuA?!wu2?!wu2?!wu2?!wu2?!wuA!sE+f@!wuN@p+03A!wu+V!wu:>!wu&=!wu15!wu'V!wu/V!sP%!wu0!#5\@@!t,&?!#5\>?!#5\MCp!&6[&A!#5\8!yN19!yN-B!yNB@!yN&A!yNlB!yNAB!yN2B!yN2B!yN2B!yN2B!yNA!sE+fC!yNN!%r~$!yN+W!yN:!0Vt%3!0Vt18!yN'W!yN/W!sP%!yN1!wA/A!wA&B!wAlC!wAAC!wA2C!wA2C!wA2C!wA2C!wAA!sE+fD!wAN!%w<$!wA+X!wA:B!wA&A!wA19!wA'X!wA/X!sP%!wA-!}gAD!t'&C!}g?C!}gNGp+03!uU$E!}g9!xr'C!xr&D!xrlE!xrAE!xr2E!xr2E!xr2E!xr2E!xrA!sE+fF!xrN!s'$G!#@M'!xo8!0YV%3!0YV1<!xo&!ve%E!velF!veAF!ve2F!ve2F!ve2F!ve2F!veA!sE+fG!veN!z4$H!|Y+Y!{y/Y!vZ%!{y0!w%3F!w%&E!sH$S=Z!w++!#a_$dO1S=[!{x,E!{x:S=\!$1?'!t3%!sq3!ww+F!wwlG!wwAG!ww2G!ww2G!ww2G!ww2G!wwA!sE+fH!wwNHp+03I!ww+]Q=9!ww+]!w$%==!ww>!1s/%3!1s/1>Q!wl/!1s/:!#>Q$ef0O1Q=\g04T8S=^Q16!s8$16f1O!+El$BQ16f2O1f1!#VW$BQ1CQ<Sf3f2O2!s/%1O2O3S=_!sz%!sI,!+lQ$!s/$0O2!sc&6f3O1!sA$!tR&S=`Q=_!sB&4!3$M%!-I>'4TV!#hd%3f0n20!$+S&12!s-%0i2j2b!#6\$ji2k2b!+nC$k!s+$TS=aQ!uM4=!&=L$!-U}$k!s+$TS=bf0Q1<Q1UQ1<Q3d!1e$$=cQ=[!$:&&dO!'7^&<SQ1<Q=c!uU$!s1$[O2O3d!+HJ%=S=d!#Bo&!su,Q1W!s2%O2dO3Q=[O3S=eQ72Q1=Q=[Q1=!xR5!0aK%3!0aK$S=f!xU+@f0!xT,!0aM3S=!-qw$O3i2l1!&6=$lf1Q=cf0O6!t65H!t6&G!yb1?Q=c!t4,G!yb:g04U:!#<O=J!t'&I!#<O>I!#<OM!s'$Lp+03K!#<O2f@Q8C!#3~&!vL-Q3eQ!v2+!{?$!2IT$@O2!t&1!s}%!u,$O3S=hf@O3O2S=iQ=aQ!y;2a!y;&jQ=F!y;'a!y;3j!y;,F!y;2k!y;1a!y;-a!y;&FO3S=lg04UTS=m!y@$j!y@8Kf0!w2&!w&/B!~k0!1zH:!y5%Q=dQ=eQ!t4&c!t48LQ=j!t<$!zN&n!t8+C!zN/K!zN5o!t:2kQ=l!{b'F!t:8M!uH%!0dV1D!zQ0L!uH@f3Q=j!{W-!t}/Q=cQ!tc+f0i2m3Hms!w`$m!wf%Q=[f0!0I^%=Q=F!s3-!,:n%!#N1&@!,U+$=pQ3;O3S=q!sD3<O2S=r!,U+$=s!sD3?O2S=t!,U%$=u!sD3BO2S=v!,T~$=w!sD3EO2S=x!,T{$=y!sD3GO2S=z!,Tx$={!sD3MO2S=|!,Tu$=}!sD3QO2S=~Q3!2#e&S>0!sI3TO2S>1!,T0$>2!sD3WO2S>3Q3XO3S>4!sA0YO2S>5Q3ZO3S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@!t93rO2S>AQ!,U@'J!$;m$S>B!sP3vO2S>CQ!,U=7JO1!,Ef$S>D!s^3wO2S>EQ!,U:'!t0+F!sP3yO2S>GQ!,U7'!sP+H!sP3}O2S>IQ!,U4'!sP+J!sM/43O2S>KQ!,U-7!u%-LO2S>MO2S>NO2S>OO2S>P!%jU$=qQ>?!|{&!#Uo$I!2WA$1=!t8%f0!zx$!|D%p+02JQ=pf8Q37Q4HQ4IQ=K!s2$\Q=J!1}w,nO!1|:$!s?0;o!s:&6Q=J!$'5%>Q!#lm$O6!t]$sQ>>!t]3<!t]2=!t]/FQ=rf8Q3<!t]-<Q!s|2uQ>=!s|3?!s|2@!s|/BQ=tf8Q3?!s|-?!s|3wQ><!s|3B!s|2C!s|/>Q=vf8Q3B!s|-B!s|3yQ>;!s|3E!s|2F!s|/:Q=xf8Q3E!s|-E!s|3{Q>:!s|3G!s|2K!s|/6Q=zf8Q3G!s|-G!s|3}Q>9!s|3M!s|2O!s|/2Q=|f8Q3M!s|-M!s|2>0Q>8!s|3Q!s|2!#4%&!t%+1nQ=~f8Q3Q!t%-Q!t%32Q>7!t%3T!t%2V!s|/jQ>1f8Q3T!s|-T!s|34Q>6!s|3W!s|2X!s|/fQ>3f8Q3W!s|-W!s|/!ss2Y!ss2Z!ss/eQ>5f8Q3Y!ss-Y!ss-!&7E78CQ>BQ>P!t83r!w-5sp!-b~%!w50aQ>Af8Q3r!tD-r!v73DQ>O!t03v!t04!#6m4K!#4j&!t>,]Q>Cf8Q3v!t>-v!t>3FQ>N!t>3w!uH5x!uH8YQ>Ef8Q3w!t0-w!t03HQ>M!t03y!t05z!t08UQ>Gf8Q3y!t0-y!t03JQ>L!t03}!t05~!t08QQ>If8Q3}!t0-}!yo=43!wS7!#9?1!wS6PQ>Kf8Q43!t5,43!z1:Q1XQ!#=,-!#<{&Q2{Q=hO1S>R!u<%!sI-!#<t5Q!sM$!,\51!#<e&Q!sj6!#<V%!sA7!#<G%!sA-!s>%!#<85!tE-!uS&!s$$eQ=ieO4!#H~%!#DD%i2n4__rc!s4$!-K$$mi2o4Hinv!s4$o!%=U$n211100001012!#Qk%!sF$=i2p3Hfr!s3$p!sSEq3H!2mu%q!sSC!s+$0!sL'0!sL-12Q000i2r1e!u/$ri2s4Hsok!s4$si2t4Hfb!$j{$ti2u3Hvb!s3$ui2v5Hpin!#GA$vi2w4Hsc!sP%wi2x3Hs!v&%xi2y3Ef!s]%yi2z2!s2&zi2{3H!s3&{i2|4Hfbr!s4$|i2}3C2!-lV$}i2~2_H!u;$~i305HhmappB013!uJ8!vE0315Hhoff!sU$1!sUE24Hh8!s4$32!sTE34Hhal!sT$3!sTE43Hh!t%%4!sS=i353HH'pB2135i363C48!s3$6!/H/@U!#SS$2T!#SS=2T!/H/MXp+02Wp+02V!#h|4ei377Rhold6!{l$37i385!s7$!uW$8i395Rbits!s5$9!uf+0!v;;:5Rout!xE%:!sUE;4!sU$B013;!w@E<3Ri!}J$3<!sSE=3Rp!xB%=!sSE>4Rl!#c]$3>!sTE?4Rpt!sT%?!sTE@3Rnh!sS$@!sSEA4Rhv!t%%A!sTEB4Rnx!sT%B!sT?2!sT$C3G!$ja$3Ci3D3G!$jt$3D!wmEE3G2!yK$3E!tcEF2G1!sR$F!sREG3G18!sS$G!sSEH2G9!sR$H!ubEI2G4!sR$Ii3J2G!u`%J!u`EK3G1!t3%K!sS'!#7b;3L3G2!t4%L!u4EM3G2!t$%M!sSEN3G3!vc%N!tUEO3G2!sS%O!sSEP3G1!sS%P!tUEQ3G1!yu%Q!sSER3G25!sS$R!sSES2G!yg%S!x:ET6Mmap_WpB213Ti3U!s6%P!s6$Ui3V!s6%S!s6$Vi3W!s6%Z!s6$Wi3X!s6%f!s6$Xi3Y5Moutc!s5$Yi3Z3Mfr!s3$Zi3[3Mzs!s3$[i3\4Mout!s4$\i3]4Minp!s4$]i3^4Mwin!s4$^i3_6Mcode!s`%_i3`5Mwork!s5$`i3a5Mle!#<R$3ai3b3M!#<D$3bi3c4Mrod!s4$ci3d3CSb!s3$di3e5Csp47!s5$ei3f3CP!u{%fi3g3CI!s3%gi3h3CI!v,%hi3i3CS!s@%ii3j3CS!s@%ji3k3CSI!s3$ki3l3CZ!sM%li3m3CZO!s3$mi3n3CZ!sM%ni3o3CZ!vx%oi3p3Cf!sZ%pi3q3Cf!t%%qi3r3Cf!sZ%ri3s3Cf!sZ%si3t3Cf!wQ%ti3u3Co!sg%ui3v3Co!sg%vi3w3Co!sg%wi3x3Co!sg%xi3y3Co!sg%yi3z7Cnofas!w\%zi3{6Chook!vz%{i3|5CTOT!yR$3|i3}6Cflush!s6$}i3~3CWB!s3$~i403CP!sP$40i413CI!s3%1i422C!tN$42i433CZ!tu$43i443Cs!xr$44i454Cre!tX$45i462RIpB0146i472HV!s2$7i482HF!s2$8i492HM!s2$9i4:2HH!s2$:i4;3Hhd!s3$;i4<2Hf!s2$<i4=1g!s1$=i4>2hb!s2$>i4?1!sm%?!|^$i!s+$hi4@1c!s=$@i4A1s!s1$Ao").
Qed.

  (** the skip's two stores: LMEM / RETC at mode HCRC, the header with comment = NULL, MFRAMEH *)
  Lemma cm_skip_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (iset_mode s HCRC) c r)
      (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
    /\ RETC v (mkW (iset_mode s HCRC) c r)
      (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
    /\ hrep6 (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188))
             (cv_hd v) hb (gzh_set_comment g None)
    /\ MFRAMEH v hb g (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)).
  Proof.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof C as C0. open_ictx C0.
    pose proof (hctx6_comment_kept v hb g None I HC) as HC'. pose proof HC' as HC1. destruct HC1 as (HF' & _).
    set (M1 := wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)).
    set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)).
    assert (Hag1 : agree_out [(cv_hd v + 56, 8)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg1 : forall a, M a <> None -> M1 a <> None) by (intros a Ha; subst M1; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 56, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    pose proof (LMEM_agree_far v C _ s c r M M1 HM Hput Hfar Hag1 Hg1) as HM1.
    pose proof (RETC_agree_far v C _ _ M M1 HRC Hfar Hag1) as HRC1.
    assert (HR1 : hrep6 M1 (cv_hd v) hb (gzh_set_comment g None)).
    { subst M1. apply hrep6_null_comment; [exact HR|]. intros a Ha. apply (hctx6_bufsep v hb g HC a).
      destruct Ha as [Ha | Ha]; [left | right; left]; exact Ha. }
    assert (HMF1 : MFRAMEH v hb g (ir_put r) (ir_put r) M M1).
    { subst M1. apply MFRAMEH_wb; [apply MFRAMEH_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
      intros x Hx. right. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    split.
    { apply (LMEM_store_scalar v C s c r _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h M1 (cv_S v) _ s HCRC (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [subst M2; retc_tower C HRC1|].
    split.
    { assert (Hag2 : agree_out [(cv_S v + 8, 4)] M1 M2).
      { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
      apply (hrep6_agree _ M1 M2 _ hb _ HR1 Hag2); [intros a Ha; subst M2; apply wbytes_grows, Ha|].
      intros x Hx Hfp. destruct (HF' x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
    subst M2. apply MFRAMEH_wb; [exact HMF1 | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia.
  Qed.
End ComArmH.

Section ArmCOMMENTh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** COMMENT's code from its entry, with a gz_header *)
  Lemma com_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = COMMENT -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_COMMENT (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hck Hlr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof C as C0. open_ictx C0. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 4096) 0) as [F0 | F1].
    - (* FCOMMENT clear *)
      rewrite (harm_COMMENT_skip_h s c r g (cv_hd v) Hhd F0).
      destruct (cm_skip_h v C s c r R M hb g F0 Hhd HR HM HF HV RI) as (R1 & Hms1 & HFa1 & HV1).
      destruct (cm_skip_mem_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & HMF1).
      assert (HX1 : LX v (mkW (iset_mode s HCRC) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (hcrc_core_h ROM ROMok CRCN v (iset_mode s HCRC) c r R1 _ hb (gzh_set_comment g None) C eq_refl Hhd
                  (hctx6_comment_kept v hb g None I HC) HR1 (is_head_m s _ Hh0) Hck HM1 HRC1 HX1 HFa1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (harm_post_chain v (mkW s c r) (mkW (iset_mode s HCRC) c r) hb g (gzh_set_comment g None) M (wbytes (wbytes M (zw (cv_hd v + 56)) (Z_to_le_bytes 8 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)));
        [apply same_blocks_mode | exact HMF1 | intros x Hx; exact (hfp6_comment_kept _ hb g None x I Hx) | exact HP2 | exact HC
        | left; reflexivity | left; reflexivity |].
      (* F3: the comment buffer, cleared by the struct store, keeps its bytes *)
      pose proof (hrep6_obufs v M hb g HR) as (_ & _ & Bc0). pose proof HR as (HH0 & _ & HH80 & _).
      pose proof (ic_S _ C) as CSx.
      apply (chp_clear v hb g _ [(cv_hd v + 56, 8); (cv_S v + 8, 4)] M);
        [ exact HC | exact Bc0 | apply obuf_c_hfp | intros x Hx; exact (proj1 (hfp6_clear_c v hb g x HC Hx))
        | agree_wb_t | intros x Hx; apply wbytes_grows, wbytes_grows, Hx
        | intros x Hx; cbn in Hx; lia | intros x Hx; exact (proj2 (hfp6_clear_c v hb g x HC Hx))
        | exact (InflHdOrd.hkp_HCRC (mkW (iset_head (iset_mode s HCRC) (cv_hd v)) c r, gzh_set_comment g None)) ].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FCOMMENT set, no input *)
        rewrite (harm_COMMENT_dry_h s c r g (cv_hd v) F1 H0).
        destruct (cm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia) ltac:(cbn; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_comment g) (gzh_comm_max g))
          as [[[copy len] len'] buf'] eqn:Esc.
        (* F3: the scan keeps a present buffer present *)
        assert (Kbuf : gzh_comment g <> None -> buf' <> None).
        { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                                   (gzh_comment g) (gzh_comm_max g) Hn) as X. rewrite Esc in X. exact X. }
        rewrite (harm_COMMENT_scan_h s c r g (cv_hd v) Hhd copy len len' buf' F1 H1 Esc).
        destruct (cm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        rewrite scan_store_ss in Esc.
        destruct (cmh_loop v C (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_comment g) R1 M M hb g copy len len' buf'
                    Hhd HC (obuf_kept_refl _) Hlr ltac:(rewrite iset_length_same; exact HM) HRC
                    ltac:(rewrite gzh_set_comment_same; exact HR) (MFRAMEH_refl v hb g _ M) RI CI ltac:(lia) ltac:(lia) HL1
                    ltac:(rewrite Z.sub_0_r; exact Esc))
          as (R2 & M2 & Hms2 & HL2 & H23 & HM2 & HRC2 & HR2 & HMF2 & K2 & Hlr2 & Hcp & Hln).
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        pose proof (hctx6_comment_kept v hb g buf' K2 HC) as HC2.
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
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x12e8))) M2 s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1330))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M2 M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s') eqn:Hon.
          - exact (cmx_crc v C ROM ROMok CRC s' c r copy len R2 M2 Hon Hc Hln Hwr Hck HM2 HRC2 RI CI HL2 H23).
          - destruct (cmx_nocrc v C s' c r copy len R2 M2 Hon Hc Hln HM2 RI Hwr HL2 H23) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s') by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M2. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM2|]. split; [exact HRC2|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        pose proof (hrep6_mframe v hb _ (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia) ltac:(lia) HF3) as HR3.
        assert (HMF3 : MFRAMEH v hb g (ir_put r) (ir_put r) M M3)
          by exact (MFRAMEH_trans v hb g g _ _ _ M M2 M3 HMF2 (MFRAMEH_of_MFRAME v hb g _ _ M2 M3 HF3) (fun x Hx => Hx)).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the comment ends here: HCRC *)
          subst len. cbn [Z.eqb negb].
          destruct (cmx_hcrc v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HFa4 & HV4).
          set (M4 := wbytes M3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16188)) in *.
          assert (HM4 : LMEM v (mkW (iset_mode s1 HCRC) c r1) M4).
          { apply (LMEM_store_scalar v C s1 c r1 _ M3 8 _ HM3r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_mode_h M3 (cv_S v) _ s1 HCRC (lm_sc _ _ _ HM3r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRC4 : RETC v (mkW (iset_mode s1 HCRC) c r1) M4) by (subst M4; retc_tower C HRC3).
          assert (HX4 : LX v (mkW (iset_mode s1 HCRC) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          assert (HR4 : hrep6 M4 (cv_hd v) hb (gzh_set_comment g buf')).
          { assert (Hag4 : agree_out [(cv_S v + 8, 4)] M3 M4).
            { subst M4. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
              intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
            apply (hrep6_agree _ M3 M4 _ hb _ HR3 Hag4); [intros a Ha; subst M4; apply wbytes_grows, Ha|].
            intros x Hx Hfp. destruct HC2 as (HF2 & _). destruct (HF2 x Hfp) as (_ & N2 & _). cbn in Hx. lia. }
          destruct (hcrc_core_h ROM ROMok CRCN v (iset_mode s1 HCRC) c r1 R4 M4 hb (gzh_set_comment g buf') C eq_refl Hhd HC2 HR4
                      ltac:(apply is_head_m; rewrite Es1d; exact Hh0) Hck3 HM4 HRC4 HX4 HFa4 HV4 RI1 CI)
            as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (harm_post_chain v (mkW s c r) (mkW (iset_mode s1 HCRC) c r1) hb g (gzh_set_comment g buf') M M4);
            [| | | exact HP5 | exact HC | left; reflexivity | left; reflexivity |].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode s1 HCRC)) with (is_self_blk s1).
            change (is_window_blk (iset_mode s1 HCRC)) with (is_window_blk s1). change (is_wbits (iset_mode s1 HCRC)) with (is_wbits s1). exact SB1. }
          { cbn [w_r]. change (ir_put r1) with (ir_put r). subst M4.
            apply MFRAMEH_wb; [exact HMF3 | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
            intros x Hx. left. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
          { intros x Hx. exact (hfp6_comment_kept _ hb g buf' x K2 Hx). }
          { (* F3: the comment buffer: kept present by HCRC, or absent all along *)
            destruct (gzh_comment g) as [lc|] eqn:Ec.
            - right; right. pose proof (InflHdOrd.hkn_c_HCRC (mkW (iset_head (iset_mode s1 HCRC) (cv_hd v)) c r1, gzh_set_comment g buf'))
                as K. apply K. cbn [snd gzh_comment gzh_set_comment]. apply Kbuf. discriminate.
            - left. cbn [gzh_comment gzh_set_comment]. destruct buf' as [lb|]; [| reflexivity].
              destruct K2 as (l0 & E0 & _). discriminate E0. }
        * (* the comment goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (cmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [harm_post]. rewrite (whd_whd0 (mkW s1 c r1) (cv_hd v) ltac:(cbn [w_s]; rewrite Es1d; exact Hh0)).
          split; [reflexivity|]. split.
          { cbn [loop_post]. split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4]. }
          split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
          split; [unfold whd; cbn [w_s]; apply ih_head | split; [exact HR3|]].
          (* F3: no buffer cleared *)
          apply CLRS_noclr. split; [intros E; exact E | split; [intros E; exact E |]].
          intros E. cbn [gzh_comment gzh_set_comment] in E. destruct (gzh_comment g) as [lc|] eqn:Ec; [| reflexivity].
          exfalso. exact (Kbuf ltac:(discriminate) E).
  Qed.

  Lemma dispatch_h_COMMENT : forall v s c r g, is_mode s = COMMENT ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_COMMENT (mkW (iset_head s (cv_hd v)) c r, g).
  Proof.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with COMMENT by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_COMMENT_sim : harm_stmt COMMENT.
  Proof.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_COMMENT by exact Hmode.
    change (arm6p_pc COMMENT) with (addr! (AddrP.f_inflate + 0x1264)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (com_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) (hc_sr_length_h s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmCOMMENTh.
End FXG.

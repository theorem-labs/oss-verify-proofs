(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, HCRC with the header record,           ): harm_HCRC_simA : InflHdSA.harm_stmtA HCRC,
   the twin of           's                 The record H = ca_hd v <> 0 changes only on the two ARun paths: head->hcrc
   := (flags >> 9) & 1 (H + 68) and head->done := 1 (H + 72) (InflGzHcrcA2.ihc_tailh), the model's hcrc_g
   (J6U/InflHdHcrcM). The BAD and leave paths store nothing in it. Here:
   - ia_rd_hrec / lmemA_hrec: the two cells are apart from every range LMEMA reads (hctxA, client_not_shadow), so LMEMA
     survives the stores;
   - hrepA6_hcst: hrepA6 at hcrc_g after them; hctxA_hcrc: hctxA does not see the two scalar fields;
   - mfah_rec: a store inside the record is one of MFRAMEAH's.
   r3 (       , COMMENT): hcrc_coreAh takes LMEMAN (frame 496 stale), as hcrc_coreA does. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_ClR11a.
(* zlib 1.4 (                  ): hcA_land_mod32 now lives in       's InflGzLibA; HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzHcrc3 InflHdS InflHdHcrcM.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflHdHcrcA1 () := KReplay.lz_vm "##upI<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23J6A8InflHdSA6hbufsA00I:!s|T8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!t|o5hctxAC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!urg9InflCtx6a5ca_hdC;!sza7LayoutA8amem_rngI!vP?0!u9lMem6a5ia_rd!t@,4Init5Logic3and00!xI>t!sB<3addC9!tvT2E16MemRel:in_frangesK!tj19Datatypes4list02I!sF<prod00K!sFA1!t-B1!v:82or00!s@85False!|ttfpA6C!wl8not!{<q6fa_ofA!|9usp!szuNF!usrIA_NFR!{@=sub!t@rca_CSP!s{q7IA_CSTK!s|q4ca_S!x2uZP!szuI0!z&vI!szuP!tvwO!szuWB!szvN!|XuSCR!#9oYSymAux3sep!#9H;6option!#8H3!#9&20C!#CAph_extra!#9Iqba_x!twf6ZIface7zlength!#Cu?1!v7o8gzh_name!v6un!tvo;gzh_comment!tyuc!syp9obuf_fitA!uxo=!{%+_max!t$o<!xr'!t#xcomm!t#$!w%usepA!#4WU4LibA5ExecF3rng!#KAcShadowA9s!s-$_of!#A/;6of_nat!t@k4nshz!vvvrngA!#K@_<disj!#KB&!top8!xg%hAK!#Jp:1!t>vinAI4!xB&9micromega:ZM!s1';!xW%!t<$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#=V<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!st13Op203K!usA1!smI5!t_E3!sIE!#T+<!#BJ&2!x9<8B!v;&!sH6!{F-CZ!sT$Checker_sound!}89eq!#UD3!v;-bool!#VL>!sF$!#V+9eq!zQ8!tt-=!tt0C!|:<4find!#HYqia_am!szq9IA_LENFIX!s~q:IA_DIST!t#t8IA_ORDER!#;#j7A_SHGOT!svpVAR!umlMem6a=!#[2$_bounds!vqq7IA_SAVE!#?9<modulo!uHq6ia_f!#cX92ex!}>-5Lists4List2In!tTq;ia_shz_rngs!~'69SatDivModCZ_mod_nonneg!s,&K!#30?!#=F/!#8BD5Psatz06!sOK2!#58;3nat!sEC1!u2N!#<4F!#99E4!smF7!sJF!#e588eq_ind_r!y6lHdFrAAclient_not_!#HJ$!t-g:!z>&S6a9!z?&am!}534Znat5Nat2Z9is!z1&!tLr7ia_nfr8".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*                     lia with the context's disjunctions cleared first (plain lia as the fallback) *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HR.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** the struct's bytes are apart from every range LMEMA reads *)
  Lemma ia_rd_hrec : forall hb g, hctxA v RNG hb g -> AddrA.img_hi <= H -> amem_rng H 80 ->
    forall a n, ia_rd v a n -> disj_franges [(H, 80)] a n.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdHcrcA1 ()) [] "#&0>p%1p%2p%3p%4p'2g0000g001Fg002^p,1vp,3RNGf1f0O4g0041S10g004MS11g004kS12Q!s%Fg005PS13!s4$3!s%'!sF+3g0065S14O1O1S15O1!s$KS16g006ZS17p,1vO1O2g007nS18Q!s9'Q11!t]1!tI%!t;&9!sq,:O1S1;!sh$9?S1<Q1<g009]p,1v!uz$3!s8%;1S1=Q10f3f0!sT$;LS1>f0g00;hS1?f3f2O!s$$g00<ES1@g00=MS1Ag00=mQ!t$$O2S1Bg00>MS1C!s9%!u$-;!w6$>mS1DQ1BO1O3S1Ef1O2S!wd$?MS1GQ!tS$!s[+f2O2Q1>f2Q1?!sp02S1H!t[&?gS1IQ1If0!sc33!sc%3Q!sR%!sE$<g00@DS1J!sM,=f<f0O4Q1=g00AWS1K!so%g00B0g00CES1L!wP&1S1Mf1!s~%1Q!s=+2O2O1!s\$!sb,DYS1N!t1&!sX,?Q!s;'g00EmS1OO2S1P!sh8GBS1Qg00G_S1R!s[+I4S1SO2S1T!s}-R!tW>JJS1U!tW7U!yb73!{M2!s;'3!yt+V!yt,W!zx3XO2S1Y!tU8K]S1Z!tU7Z!tU-WO1S1[O2S1\!sk8M1S1]!sk7]!v>+NES1^!v,'S1_!sn8OYS1`!sn7`!sn+PmS1a!sn,b!sn8RAS1c!sn7c!sn+SUS1d!sn,e!sn1@g00TiS1f!sk,O1!{+$?f!w`2!wE&gO1S1hO1S1iO2Q1T!}L%!s$1S1jpB1000i201xpB1120!{F%V>S1k!|Y/g00W?S1lg00WaS1mQ1<O1!|6%XAS1nf;!u<$YWS1of=O1!sb+i211ln10112000021012100Q1lQ!sl,Q!sg+ZjQ1<f0O2S1pg00\<S1q!sd5!}=$Q!tp1!sx1g00\ZS1r!s}&]oS1s!tf0!taE!sb$Q1pQ!tP\_BS1t!tP&`ZS1u!tPRt!tPDg00amS1v!v_,cDS1wf;O1!#4x%vQ!u{+d^S1x!sA1!tl'f7S1y!sA+g00gPS1zQ1of!tZ$!t'$Q1s!s4%!sv$!uw&!sJ4u!s4%t!sJ1!s`/!sJ6g00hgS1{!#<c$!#7i/3S1|!sl$!sC&g00iiS1}!sK+O1S1~g00k;S20g00k[S21!#8T0O1S22O3S23!t:%lhS24!t:'!u5/O3Q1=Q!sB,!ug0!sB2!u;0!t#&n?S25Q!}\'Q1~Q!tF%6!sE%oIS27!sE-!tI6!sE/!tL2!sB0!tL1!~;7!s$1Q1If:!yk$!#:q,?f>!#:q$!~e&!~`+!{?@Q1nf>!u5%@O!{5O!s]&!|_[Q1r!sg%s!tFRr!tFct!sg%u!tFRt!tFFv!v5+wf>!}k1!s<$x!s<1!sy&y!s<-!}8$?O1!so+s!s4%!sg$!}\/!sJ/u!s4%t!sJ1!s`/!sJ8!}@$2!{o2!t$/!|O5!tZ-!|O4!t--!sB%6!{j4!t'6!|11!t-0!|12!t-/!|1Ef1f8g010_!ua$!#DO,8!#=H$8!#DO'Gg0119S28!{j+nf?!sO$3Q1GQ28!zb+r!s>+28!yW+t!s;'!st%!#F~$Dg012OS29O1Q1mQ29O1g013;S2:Q1<g013YS2;Q1<f!ty$g0147S2<!z+$O4g014US2=!s5$g0153S2>g015WS2?!s;'6BS2@g016aS2AQ2Ag017AS2Bg017aS2CQ!sQ&Q2@Q!sG$Q!sB$8ES2D!sB;iS2E!tn%9TS2F!uA$4O2S2Gg01:7S2HQ!s<&!#@%%2S2I!t~$:^S2JO7S2KQ!t,9Q!t$$Q2Ig01;>S2Lg01;eS2M!s<$Gg01<HS2N!t'$;O2O3O4Q2JO7O7S2Og01<kS2PQ2AO1Q2OO8g01=M!t6,BO2S2Qg01=of0f2g01>ag01?;S2Rg01?[S2SO2g01@;S2TQ!s;$@Uf0f2O2Q2SO3dg01AA!tL$qf1O3O4S2Ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6S2V!y2'=Q10f0f!v[$W!#Dk&f0!um%!#Ky&0f1f2O2S2X!#Ly&f1!sH+!#8-,5!s+$6S2Yf0f9!{L,5O3i277__arith!tn$7O3!t'&!#FI%Q1M!{t-!#LE;!#L''!sS-!#L&5Q1T!sG-!#Kb;!#KH'!sS-!#JZ5!#J@'!sM-!#J<5!#Iz'!sM-!#Is5!#IY'!sM-!#IR5!#I8'!sM-!#I12!#4A'f8!#I+,8Q!#Hg=!t11Mf9!t'%9!w:H!sS,!w::!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=9!w:-9!w:=!#Up%!w:-;!t'%;!w:H<!sS%<!w:<!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=<!w:-<!w:?!vi7=!t/%=!vi<!sG,!viF!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi==!vi-=!vi;!z{3!vi'?!t/%?!vi<@!sG%@!viH!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=@!vi-@!vi=!v@1A!t#%A!v@H!sS,!v@@!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=A!v@-A!v@9!z%3TfC!t#%C!v@HD!sS%D!v@B!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=D!v@-D!v@;!uo7E!t'%E!uoB!sM,!uo@!sM,!uo@!sM,!uo@!sM,!uo=E!uo-E!uo7!y/3!uo'G!t'%G!uoBH!sM%H!uoB!sM,!uo@!sM,!uo@!sM,!uo=H!uo-H!uo9!uF7I!t%%I!uFB!sM,!uF@!sM,!uF@!sM,!uF=I!uF-I!uF5!x53!uF'K!t%%K!uFBL!sM%L!uFB!sM,!uF@!sM,!uF=L!uF-L!uF7!tu7M!t#%M!tuB!sM,!tu@!sM,!tu=M!tu-M!tu3!w;3!tu'O!t#%O!tuBP!sM%P!tuB!sM,!tu=P!tu-P!tu5!tL7Q!s}%Q!tLB!sM,!tL=Q!tL-Q!tL1!vA3!tL'S!s}%S!tLBT!sM%T!tL?T!tL-T!tL3!s{7U!s{%U!s{?U!s{-U!s{/!uG3!s{'W!s{%W!s{?X!s{-X!s{1!sR4Y!sR-Y!sR,!tM,!sR-[!sR-\!sR,g01A!w6$p,1C!t3&8Q1TQ1SO2S2Z!s7'MQ1Q!#MD'Q1MO2O2S2[!sE'!#El%Q1OO2S2\!s='!#w~'[O2S2]!s='!#yl'XO2S2^!s='!|%&Q!#wb+!s@$>Q1qQ!#w-+!sQ$!y9&!s=-!#XT$!sW-d!sW0!wI&!s=-!sW-8g01C4!$&/3!s%/hO1S2_O1S2`O1S2aO1S2b!#{?,2!so+DLQ11Q!sC$!s;,Ee!t+'!#|6$g!s_6G!#Me&8g01H!#5F$!s$1S2cO2S2dO2S2eO2S2fO2S2g!sj%2ZQ2g!xi%!s1&=Q2[Q2f!s:&!s1%=Q2\Q2e!s:&!s1%=Q2]Q2d!s:&!s1%=Q2^Q2c!s:&^Q2cg01I\!#S7+!zz%!{F%Q!y3/g01K8O2S2h!ui$!uf%VO1S2iO1S2jO1S2kO2!yZ$!sd$MQ2h!uT%lQ2T!#bO$LN!z1$1Q!w5%mO2S2nQ1qO3S2o!uf&lQ2o!tn&!s1%!$+i'qfz!t&&?fzfyO2S2pQ16!|T%Gg01LnS2qp,1v!sE$3!sa-!#;Z&!sg&2p!#;[%!sI-U!sI5Y!sI2]!sI5_!sI2`!sI5b!sI2c!sI5e!u:,NCS2r!#a|%!s/+1=g01N]S2sQ1BQ!$0P&!$4X&1O4S2t!x/&3S2uQ!|='f0O2S2v!vv$TQ1<f|Q1}f1!#k?$!s7${Q20Q21!sq$2O1S2w!#k>&i283lenpB0128O2i291P!s3$9!wo&!sf$zQ1}!#3-'O1S2x!t%+yQ1i!#l34Q1Ifx!x@,{!x@+{fzO2S2y!x@&g01P!yD$!y<%z!sV%!yu,q!s?$!s1'n!#d^,000S2{p-0!s%+!vd'!s%%AQ29g01Q?S2|g01QkS2}!z]%RTS2~!s1%S=S30Q!s%$g01S\S3!$/-$32O1S33O2S34Q!s^$Q!sY$Q32O2S35!s:10Q!s]$2!s6'1O2S36O3O3O3g01T;S37O2Q1DQ29!#p;$!#m]$Q2:!sl$!s+%;Q1<f4O2S38f2Q!#mW'S39f1!sD&3O2O4Q!#mc%Q2>!#kc8!#mE7!#l9AGQ!#l~+gO2S3:!#kz%S3;g01TgS3<!sf7f6O6O7Q!#l='!taP!sy:7O6S3=!u#A3:Q2LQ!#n0%I!u0'!$4R%2S3>O3S3?!#n6'!toq8O6S3@!toB?!vp$!#ok$6O2S3A!t\M!t#@A!t#$G!st&!sr+!tz:9O6O8!s$%Q2QQ2U!#og$!#o[$!#oR$!#oJ$!#oB$i2:4__x3!s4$:i2;4__x!sH%;i2<4__p!#oz$<i2=4__p!#oz$=i2>4__p!s^%>i2?4__p!s^%?!}Z==!#pM$3O2f4O2Q1=f6Q1>f4Q1?f2f!#3[%Q1=f8!#3D%3!sN%!#8[%0Q16!sc$;!~t/!s+2!#pf'!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0Q1I!#4b%~!t1$f~!#4k$>f{Q1HO2f{f}f~!#qS+wfzf2p+01AO<!#qQ$i2@7__sat11!s7$@i2A2R!vT%Af0O1Q1GQ!#:_%{fz!#:_7!#6-%2y!#:_<!sI-!#:_:!sI-!#:_:!sI-!#:_:!sI-!#:_&Q!#:Z6Q!#:0$!#9~-}!#9~2|Q!#9p+!#9i&!#9d4{Q!#9V,z!#9V9!vb+|f{!vb8|!y9&?!sH$2S3B!vk=!sR&3B!vk=!sI-!vk;!sI-!vk;!sI-!vkS~!vk3}!vkH|!vk/{!vk6!#Bd%!vk%}f|O3foQ2zQ2{!}f4!#<H+Q2|!#;J3!s%/3O1S3CO1S3D!#<?$E!#7>$F!s\1EO2S3GQ!#;s$Q37O2S3H!t0336!s[1DO2S3IQ34O3S3JO3S3K!sa&L!sa&!sj+!s8+!ss,FQ3K!t:&!sT<!s8>!so/!tm9CO2S3MQ35O3S3NO3S3O!uR+P!t/4P!t/63O!sU&Q!sU4!s^4!t^6GQ3N!vn+!sV-!#?e&!s$I!#@37!#@%$;Q1<f6O2O4f1!#@L/5O2f3!#@I-RO4S3S!#@@ug01UKS3T!tc$!s+%>!#<\&!#Oo-:!$Ka'3UO2O3S3V!sM&2kO2O3!#<:1!#AZD3V!#=]Jg01UnS3W!uiP!$0ACQ2LQ3>!$/w+3XO6!#@lY!#B?CHQ2I!#D5'YQ3@O7S3Z!t<w!#CF%9O2S3[!tG0!v-G!#D5$3[!sm'5!xX%\!vD-]!wsEVRS3^!uHm!$4{%!zS'i!z+'3[!uPH3\!u}$!sl2[!uP%_!zB,!u%:!u@~!|m-2iO1S3`!|p'a!uZh!$W30!t+'!t0%b!$8\/!uEs12Q2j!t=/c!uGv!t01d!uG0!x>=!u`u13Q2_O1S3e!t^/f!x1w!t00g!x1e!#8?>3Q!$eA-S3h!uGX!#6`,!w^&!#Nqd!#SY,i!#Nt+X!#N\&!#N`J!#NX$!#NP&B4__x!s@%Bi2C4__x!sH%C!#Nd$!#CI9!#Ek$QQ1Qf2Q3UO2S3jQ2kO2f0O2Q10f0Q3j!#DK$=Q!$?^%!#NN$Q1I!#eR,0f5f3O2S3k!$;m$!s9$7!#Nc$!#O-%7f8O2S3l!#G71?f4Q1iO2!s^%!s7$8f9O2S3m!sC&[!#Eu&G!s]23a!s],!sT'!~x$!t~&!sN+c!sN6d!#Fu+!s{1f!sS6g!s{1Qf6Q3h!sN/f6!#Gn-0Q16!u~-6f7!u~%!uy$!#]Q0!#QgWB!s+$C!#Qs$f0Q1>f}Q1HO2p+01@p+01A!$RK,!#fP%f}Q1Mf7fqfyf|!#Qa$CO=!#Qa$!#QV$O!#QR1!#M^1}!wg+}f|O2S3n!#M^<!sR&3n!#M^<!sI-!#M^:!sI-!#M^:!sI-!#M^Q!vJ$!#Ma2~!#MaG}!#Ma-|!#Ma7!v\4~!v\+~f}O2S3o!v\=!sR&3o!v\=!sI-!v\;!sI-!v\;!sI-!v\VA!v\2!vp%!v_G~!v_/}!v_4!#uQ%!v_0!t'$!vb'!s3$f~O2S3!#lI&fa!#Qb<!#Lh$Q!#O2,!#Lq&S3qO3S3r!#LS139f1Q!#K{$s!#K{B!#IOw!#C_+S3t!#IOy>!#H-03=O7S3u!#dPZY!#HoM:Q3[O3S3v!u\-w!tG[;!u]BvQ2H!vo/!#=Xf!#>T&S3x!#=X+t!#=V\!#=N$!#=@<=Q!$Ul0!#;Y'!#<r03f2O2f6O2S3yQ1=Q3kQ!${=$?f5!#:@&S3z!sT+!sP${!#4E%6f7O2S3|Q1?f3!t1-0Q16!sP%}!s_&!sr$S3~Q1>f6!t'$!sU+!#:sc!#:m$!#7B%!#:p%Bp+01C!#:p'!sC&!#6W&cf{f~!#:n$EO;!#:nEU!#3W33!#xK<!sL2!#6j9!sL2!#6m9!sL2!#6pUB!#6p5A!#6pF!#7A%!#6s+~!#6s5!v@7A!#6q-A!u8&S40!vO@!s[&40!vO@!sL-!vO>!sL-!vOVC!vO6B!vOKA!vO-!v_%!vR1!#:E/!vR-B!vR/B!u;&S41!vR&fg!#:H;!#:#,!#9o~!#9o<!#O#2XO2O3S42!#7O+43!#:,D!#9<D!#8=~2HQ!u#-!tXD!#7h+43!#7h~!#7h0XO!#7h13yQ!#7@$!#77$!#7-'!sO'!#6|$!#6s0!sB&!#6smB!#6s'Dp+01E!#6s/B!#Ex+if}!{>$!#6v$G!#6vG]!|0441!#3#?!sL-!#3#=!sL-!#3#UD!#3#5C!#3#JB!#3#1A!#3#3!us7C!~}/C!u9&S44!v&@!s[&44!v&@!sL-!v&VE!v&6D!v&KC!v&2B!v&0!#6%/!v&-D!v&/D!u9&S45!v&&!#IK>!#t/33I!s/'4!#sO/46!#Ix2!sY,GQ3J!sN+7!sE&46!#p22!#7<+S!#7<~!#7<C3>O3S48!#74,9!#74E!#kpC!#j4C!#bUXG!#_US!uQ-!u&D!#^z+49!#7^>S4:!#7aK!#^k%S4;!#^n;!#7m-f!{D,!#HV/4f2O2!#[;$!s6$6!%Dp+3|!sW%!s>$3!sJ%0Q3lQ1?f3f5!sv'0Q1!#[|%!#8B0f7O!#8Ah!#\'%S4!#8J+D!#8J'Fp+01!%6c-^!}h-!#W&+cp!#\]&C!#8V$I!$-y&!#8V?`!~]445!#5+?!sL-!#5+UF!#5+5E!#5+JD!#5+1C!#5+1!uK7E!#5&-E!u7&S4=!uZ@!s[&4=!uZXG!uZ6F!uZKE!uZ2D!uZ-!#7^/!uZ-F!uZ/F!u7&S4>!uZ&f_!#7^$Q4;Q!yx-F!yx+Hp+01I!yx-a!t&-!#]Y+ap!#Gh&E!yx%K!yxHc!tw44>!vvXH!vv6G!vvKF!vv2E!vv0!t{7G!vt/G!u5+!u/VI!u/6H!u/KG!u/2F!u/+!x}0!u/-H!u//H!uA+!u/$f]!#=ZD!#=9'!#=0+M!s/'5!#=c-!sV'7Q3q!#=11!#85T!zY/H!zY+Jp+01K!zY-d!u^-!#di+_p!#@@&G!zY%M!zYA!x&MJ!x&6I!x&KH!x&2G!x&-!tSOK!tS6J!tSKI!tS2H!tS&!$8p%!tSLL!tS6K!tS?!t%MM!t%6L!t%<!{^&!s~FO!s~6N!s~6!sp1!$TV02f0O4Q!$TQ+!t56PQ1}f2!t51O!$TJ%2!$TJ$!t@1!u8+!t=54!t=ERQ1}f4!t=1Q!t=&4!t=1!t/65f1!t/4!$Vn$1!yO2SQ1}f5!t61R!t6&5!%Wy$!#47-!t627f3!t6:4!t62VQ1}f8!t61U!t6&8f4!t6/!si'5!si2WQ1}f9!si1V!si&9f5!si'!w>&!si$7!si2ZQ1}f<!si1Y!si&<!%8Y$!si%!sZ-[Q1}f=!sZ1Z!sZ&=!%4y$O3!v<&!sF']Q1}f?O1O3g01W6S4?!vO$}!%EB$!y%$10f0p+01\O2!#5g%\Q1?!s:%^!xG&!sv+_!t>&Bf>O2O1S4@!tA$!#ER$i2D2H!%[p$Di2E1a!z>$E!t3%!tC&!u?$!t8+[Q1?!s?-]!t=3^!t=&A!%/Q$O3Q!u7%4@!u3+Q1}fC!se%^!s~+^!s~&CO!$]D$!yM%!th'F1!$]B$F!sh,B!tO+!sh&]!sh&BO1Q4@!si%g01WTS4AfCf!%gp/!t@$g01Y4p!$jf%fCf?f;f7O6p+01bf7g01ZMQ21fCf?O2S4BO!$kQ$qQ20Q4B!$[@$zQ2{Q2VQ2Y!wD%a!#Yy/]O3!#9[-i2G4cstr!s4$Gf0O!#;2$D!wl$f0f1O7i2H1H!s<$H!sB,^!t&%ZO7!s@%!$`^$n20010!s#$12!s/&!sF%i2I2HL!s2$I!sREJ4Hin!$a3$J!sTC!#4L$!sL7!%Rk$!sL-9!sLB!#<Y%!#<8/!#9~0I!#9~'!#;0/!sK1J!sK$!|Q2M!sK%!z7%2x!|D2L!yH+L!|D+N!{,3O!s~'!#Nb,D!|'02x!t^$!ss+KQ1?!s;&M!st3N!st%!~%&i!{p,!sV%N!sk+N!sk%f0O2S4C!{k0!{f0!t6+!s^&M!s^%Q!$n>&Q4A!$r?-!{a3NfTp!#8w$!#Y0$!#|?+<!#Tj%!#Y,&!#V1?!#hD$qO2Q2L!$7<+2aO1S4DO!#fT&!#es:!$rS%4DO2f0!|6%!$rf&OO2e!|k5P!|k0L!|k1!v{<O!vC+OQ!vq%i2K1z!vm$Kf0!#4]$!$ud0O1g01[2!~y'O2O6!}b/O!}b%!}]3N!tt%J!}]J!{g$!sD-211000!s'$!sf&!sF%1!sF~!sF~!sF?Q1Iei2L3Fa!#@~$Li2M3Fa!#HR$M!vV?212Hi2N2_!w>%Ni2O4Am_S!s4$O!s`+1!s`5!#5C$P4Am_Z!s4$P!sTEQ4Am_N!s4$Q!sTER4Am_F!s4$R!sTES4Am_!#LI$S!sT?!uh%T3N1!sa%Ti2U2N9!s2$U!#8+DV2N8!s2$V!sREW2N!zy%W!sREX2N!#Nn$X!uaEY2N!#OH$Y!sREZ2N!#Oz$Z!sRE[2N!$hH$[!sRE\2N!z&%\!sRE]2N!zI%]!sR=i2^2a!we%^!sR$Ni2_2H!#7L$_!s^'1!s^6`3Hi!#@[$`!#;I$I!s%%f0n!w4'!|O1!#3#1!sF+`Q1KQ1FO1e!s5$!tI%0Q25Q1Ef2f1O3ei2a3Hrd!s@$!#Ca$!z^%Ei2b3Ham!s3$bi2c4Himg!s4$ci2d2H!zW%di2e1!s=%ei2f2hb!s2$fo").
Qed.

  (** a store inside the struct keeps LMEMA *)
  Lemma lmemA_hrec : forall (w : iw) hb g (M : word -> option byte) (o : Z) (bs : list byte),
    LMEMA v w M -> hctxA v RNG hb g -> AddrA.img_hi <= H -> amem_rng H 80 -> mapped M H 80 -> 0 <= o -> o + Z.of_nat (length bs) <= 80 ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw (H + o)) bs).
  Proof using C.
    intros w hb g M o bs HM HC Himg Ham Hmap Ho Hb Hput.
    pose proof Ham as Ham0. unfold amem_rng, SHB, HIGHMEM_LO in Ham0.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(H, 80)] M (wbytes M (zw (H + o)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    apply (lmemA_agree v w M _ [(H, 80)] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ia_rd_hrec hb g HC Himg Ham)
                                                                                  | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | lia |].
      intros y Hy. apply Hmap. lia.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow CS IA_CSTK H 80 y Am_C Ham ltac:(unfold IA_CSTK; lia) Hin Hy).
  Qed.

  (** the header's two scalar fields are not in hctxA *)
  Lemma hctxA_hcrc : forall hb g b d, hctxA v RNG hb g -> hctxA v RNG hb (gzh_set_done (gzh_set_hcrc g b) d).
  Proof using. intros hb g b d HC. destruct g. exact HC. Qed.

  (** a store inside the struct is one of MFRAMEAH's *)
  Lemma mfah_rec : forall hb g p (M0 M : word -> option byte) (o : Z) (bs : list byte),
    MFRAMEAH v hb g p p M0 M -> 0 <= o -> o + Z.of_nat (length bs) <= 80 -> 0 <= H -> H + 80 <= 2 ^ 64 ->
    MFRAMEAH v hb g p p M0 (wbytes M (zw (H + o)) bs).
  Proof using.
    intros hb g p M0 M o bs (Hp & HG & HE) Ho Hb HH0 HH1.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia | lia |].
    intros Hx. apply A8. left. lia.
  Qed.

  (** the record after head->hcrc := b and head->done := 1 *)
  Lemma hrepA6_hcst : forall hb g (M : word -> option byte) (b : Z),
    hctxA v RNG hb g -> hrepA6 M H hb g -> 0 <= b < 2 ->
    hrepA6 (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)) H hb
           (gzh_set_done (gzh_set_hcrc g b) 1).
  Proof using.
    intros hb g M b HC HR Hb.
    destruct HC as (_ & Sx & Sn & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_done gzh_set_hcrc] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)).
    assert (HA : agree_out [(H + 68, 8)] M M').
    { unfold M'. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (Hg : forall x, M x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, wbytes_grows, Hx).
    assert (DS : forall a n, H <= a -> a + n <= H + 68 -> disj_franges [(H + 68, 8)] a n).
    { intros a n A1 A2 x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 68, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia | exact Hin]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 68, 8)] M M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia) ltac:(lia) Hy). }
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ctext]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ctime]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxfl]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cos]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cext]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxl]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cxm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cnm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Cnmm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ccm]|].
    split; [eapply (cell_agree_out _ _ M M'); [exact HA | apply DS; cbn; lia | lia | cbn; lia | exact Ccmm]|].
    split.
    { unfold M'. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia
                                         | rewrite length_Z_to_le_bytes'; cbn; lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    split; [unfold M'; apply cell_write_same; [lia | cbn; lia]|].
    cbn [gzh_set_done gzh_set_hcrc gzh_hcrc gzh_done gzh_extra gzh_name gzh_comment].
    repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia]|] end.
    (* r2 (InflHdSA r2): the two cells are client bytes, so off every buffer's shadow *)
    assert (FC : forall y, in_franges [(H + 68, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia]. }
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ M _ _ Bx FC)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ M _ _ Bn FC)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ M _ _ Bc FC)].
  Qed.

  (** two ranges apart when no point of one lies in the other *)
  Lemma hc_apart : forall a n b e, 0 < n -> b < e -> (forall x, a <= x < a + n -> ~ (b <= x < e)) ->
    a + n <= b \/ e <= a.
  Proof using.
    intros a n b e Hn Hbe Hx. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
    destruct (Z_le_gt_dec e a) as [L'|L']; [right; exact L'|]. exfalso. apply (Hx (Z.max a b)); lia.
  Qed.

  (** the stored bit: bit 9 of the 32-bit flags *)
  Lemma hcbit : forall x, (x mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr x 9) 1.
  Proof using.
    intros x. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
    rewrite (Z.mod_mod_divide x (2 ^ 32) (2 ^ 10)) by (exists (2 ^ 22); reflexivity).
    change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
  Qed.

  Hypothesis FP : IAFP v RNG.

  (** the tail with the record, from +0x2cf4 to TYPE's arm: head->hcrc, head->done, then hcrc_crcR *)
  Lemma hcrc_tailRh : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R : bvmap 5 word)
                             (M : word -> option byte) hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g ->
    LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    getr R 23 = zw (ZP + 96) ->
    getr R 12 = zw (is_flags s mod 2 ^ 32) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEAH v hb g (ir_put r0) (ir_put r) M M'
      /\ hrepA6 M' H hb (InflHdHcrcM.hcrc_g s g).
  Proof using C FP.
    intros s c r0 r R M hb g HH0 HC HR HM HX RG Hm Ep Eo Er Ei HF HV H1 H27 H12 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (DHF : H + 80 <= FA \/ FA + 640 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (HD x ltac:(left; lia)))) as X. lia. }
    assert (DHS : H + 80 <= S \/ S + 7176 <= H).
    { exact (hc_apart H 80 S (S + 7176) ltac:(lia) ltac:(lia)
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia))))))). }
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    (* ---- zlib 1.4 (as InflGzHcrcA4.hcrc_tailR): &head's shadow (frame 504), s6 := left, the two record stores,
       `jal crc32`; frame 496 := next moved into hcrc_crcR ---- *)
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48.
    assert (C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WH68 : forall y : word, H + 68 <= bv_unsigned y < H + 76 -> M y <> None) by (intros y Hy; apply Hmap; lia).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hfl32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (HH0' : 0 < H) by lia.
    pose proof (ihc_tailh M R FA S ZP) as W. iaA_feed W.
    specialize (W (ir_left r) (is_flags s mod 2 ^ 32) H). iaA_feed W.
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B21 & Fr2).
    set (hc := (is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9) in *.
    assert (Hhc : 0 <= hc < 2) by (unfold hc; Z.div_mod_to_equations; lia).
    (* ---- LMEMA (at r0) and the record across the two stores ---- *)
    pose proof (lmemA_hrec (mkW s c r0) hb g M 68 (Z_to_le_bytes 4 hc) HM HC Himg Ham Hmap ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia) ltac:(cbn [w_r]; lia)) as HM2a.
    pose proof (lmemA_hrec (mkW s c r0) hb g _ 72 (Z_to_le_bytes 4 1) HM2a HC Himg Ham
                  ltac:(intros y Hy; apply wbytes_grows, Hmap, Hy) ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia) ltac:(cbn [w_r]; lia)) as HM1.
    pose proof (hrepA6_hcst hb g M hc HC HR Hhc) as HR1.
    replace (gzh_set_done (gzh_set_hcrc g hc) 1) with (InflHdHcrcM.hcrc_g s g) in HR1
      by (unfold InflHdHcrcM.hcrc_g, hc; rewrite hcbit; reflexivity).
    (* ---- crc32 and the rest (hcrc_crcR, zlib 1.4) ---- *)
    destruct (hcrc_crcR v C RNG FP s c r0 r R R2 _ HM1 HX RG Hm Ep Eo Er Ei HF HV H27
                ltac:(intros q Hq; apply Fr2; eapply reg_in_sub; [| exact Hq]; reflexivity) B1 B11 B21 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    split.
    - rewrite <- Ep.
      apply (MFRAMEAH_trans v hb g (InflHdHcrcM.hcrc_g s g) _ (ir_put r) _ _
               (wbytes (wbytes M (zw (H + 68)) (Z_to_le_bytes 4 hc)) (zw (H + 72)) (Z_to_le_bytes 4 1)));
        [| exact (MFRAMEAH_of v hb _ _ _ _ _ MF5) | intros x Hx; destruct g; exact Hx].
      apply (mfah_rec hb g _ M); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia | lia | lia].
      apply (mfah_rec hb g _ M); [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_refl v (ir_put r) M)) | lia
                                 | rewrite length_Z_to_le_bytes'; cbn; lia | lia | lia].
    - exact (hrepA6_mframeA v C RNG hb _ (ir_put r) (ir_put r) _ M5 (hctxA_hcrc hb g _ _ HC) HR1 ltac:(lia) ltac:(lia) MF5).
  Qed.

  Lemma hc_whd0 : forall w h, is_head (w_s w) = 0 -> whd (whd w h) 0 = w.
  Proof using. intros [[] c r] h E; cbn in E |- *; subst; reflexivity. Qed.

  Lemma hc_noclr : forall g g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g ->
    gzh_comment g' = gzh_comment g -> InflHdS.NOCLR g g'.
  Proof using. intros g g' E1 E2 E3. split; [| split]; intros X; congruence. Qed.

  (** HCRC's code from its entry with the record H <> 0 (the seam as hcrc_coreA's) *)
  Lemma hcrc_coreAh : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte)
                             hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g -> is_mode s = HCRC ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 -> is_head s = 0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm HCRC)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (harm_HCRC (mkW (iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r R M hb g HH0 HC HR Hm HMN HX HF HV H1 RG Hck Hhd0.
    (* r3 (       , COMMENT): frame 496 may be stale; run on LMEMA at r0 = irset_next r n0. The model facts read
       (RGA, the check's range, head = 0) in place of pinvc, which COMMENT's fall-through does not have *)
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    assert (HX0 : LXA v (mkW s c r0)) by exact HX.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia)) as EF.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    assert (NC : forall g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
                 forall M', CLRSA hb g g' M') by (intros g' E1 E2 E3 M'; apply CLRSA_noclr, hc_noclr; assumption).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    { (* ======== FHCRC clear ======== *)
      rewrite (InflHdHcrcM.harm_HCRC_skip_h s c r g H HH0 Hf0).
      destruct (ihc_nofl M R FA S ZP (is_flags s mod 2 ^ 32) F9 F29 F25 HFA HS HZ Hfl Zs CF32
                  C360 RNG FpF FpS FpSs ltac:(rewrite EF; exact Hf0))
        as (R1 & MS1 & B12 & B27 & Fr1).
      destruct (hcrc_tailRh s c r0 r R1 M hb g HH0 HC HR HM HX0 RG Hm eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  H1 B27 B12 Rput ltac:(lia))
        as (R2 & M2 & MS2 & HE2 & MF2 & HR2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    (* ======== FHCRC set: NEEDBITS(16) ======== *)
    destruct (hcrc_nb v C RNG FP s c r R M (is_flags s mod 2 ^ 32) HMN HF HV RG CF32 Hfl ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    2: { (* the input ran out *)
      rewrite (InflHdHcrcM.harm_HCRC_leave_h s c r g H _ Hf1 EN).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [apply LMEMANS_of; exists n0; exact (lmemA_rset v (mkW s c r0) (irset_next r1 n0) M HM eq_refl
                                             ltac:(cbn [ir_put irset_next]; exact Ep) ltac:(cbn [ir_out irset_next]; exact Eo)
                                             ltac:(cbn [ir_ret irset_next]; exact Er))|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [apply sbA_refl | exact LR1]. }
      split; [unfold whd; cbn [w_r]; rewrite Ep; exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M))|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|]. split; [exact HR|].
      apply NC; reflexivity. }
    pose proof HE1 as (HF1 & G21 & G24 & G26 & G19 & G30 & G12 & G27 & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F25a & F23a & F20a & F7a & F22a & F28a & F29a & F31a & F3a & F4a & F10a).
    cbn [w_r] in G21, G24, G26, G19, G30, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia. }
    assert (OKpost : forall R2 M2,
               ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) R2 M2 ->
               MFRAMEAH v hb g (ir_put r) (ir_put r2) M M2 -> hrepA6 M2 H hb (InflHdHcrcM.hcrc_g s g) ->
               harm_postA v (mkW s c r) hb g M
                 (HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) H,
                           InflHdHcrcM.hcrc_g s g)) R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2 HR2. cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    - (* wrap & 4 clear: no compare *)
      rewrite (InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_introl W0)). fold r2.
      destruct (ihc_chk_off M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs W0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*                     the same call in three sentences (same arguments, same order), lias with disjunctions cleared *)
      pose proof (hcrc_tailRh s c r0 r2 R2 M hb g HH0 HC HR HM HX0 RG2 Hm Ep Eo Er Ei
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        iaA_keepr; repeat split; assumption)) as TLh.
      specialize (TLh H1 ltac:(iaA_keepr; exact G27) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)).
      destruct TLh as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    - (* wrap & 4 set, hold = check & 0xffff *)
      rewrite (InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo M (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
      rewrite EK in K0.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      destruct (ihc_chk_eq M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs (is_check s mod 2 ^ 16) ltac:(apply Z.mod_pos_bound; lia)
                  C416 CK W1 K0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*                     the same call in three sentences (same arguments, same order), lias with disjunctions cleared *)
      pose proof (hcrc_tailRh s c r0 r2 R2 M hb g HH0 HC HR HM HX0 RG2 Hm Ep Eo Er Ei
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        iaA_keepr; repeat split; assumption)) as TLh.
      specialize (TLh H1 ltac:(iaA_keepr; exact G27) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_nd)).
      destruct TLh as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    - (* the mismatch: BAD, the record untouched *)
      rewrite (InflHdHcrcM.harm_HCRC_bad_h s c r g H r1 Hf1 EN W1 K1).
      destruct (hcrc_badR v C RNG FP (is_flags s mod 2 ^ 32) s c r0 r1 R1 M HM HX0 Hm Hck HE1 Ep Eo Er Ei W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF2)|]. split; [apply is_head_set|].
      split; [exact (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r1) M M2 HC HR ltac:(lia) ltac:(lia) MF2)|].
      apply NC; reflexivity.
  Qed.
End HR.

Lemma dispatch_h_HCRC : forall flush s c r g H, is_mode s = HCRC ->
  dispatch_h ivar_16 flush (whd (mkW s c r) H, g) = harm_HCRC (mkW (iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

(** HCRC's arm with the gz_header record (InflHdSA.harm_stmtA) *)
Theorem harm_HCRC_simA : harm_stmtA HCRC.
Proof.
  intros v RNG w R M hb g C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HCRC (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _ & _) & _ & H1).
  (* zlib 1.4 (driver world): next past the pad is pinvc's own bound (InflArmN6a.NPA_of_pinvc) *)
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hcrc_coreAh v C RNG FP s c r R M hb g HH0 HC HR Hm (LMEMAN_of v _ M HM) HX HF HV H1 RG
           (InflGzHcrc3.hc_sr_check s SR) Hhd0).
Qed.
End FXG.

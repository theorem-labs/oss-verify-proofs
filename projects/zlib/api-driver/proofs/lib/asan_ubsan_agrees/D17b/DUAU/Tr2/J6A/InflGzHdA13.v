                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                             
                                                                                                                    
                                                                                        
                                                                                                        
                                                                                                                  
                 
                                                                                                                       
                                                                                                       
                                                                                                                                     
                                                                                                                                                                                                    
                                                                                                                   
                                                                                                                 
                                                                                                                  
                                                                                                                   
                                                                                                     
                                                                                                 
                                                                                                                        
                              
                                                                                                    
                                                                                            
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Arr Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aNullF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzHdA13 () := KReplay.lz_vm "##jfI47Corelib7Numbers7BinNums1Z00C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A9InflMem6a5ia_rd!tG,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3addC9!uAZ2E16MemRel:in_frangesC>!v7l;InflGzHdA133FXG1K5HOLEA!wBsCtx!wB%spK!xc?2!sD=8positive!sKI1!sKG3!u^x7IA_SAVE!vcyca_sp!z+=pow!{D82eq!{C>6modulo!wb@1!s~85False!}du!yH+NF!vf|!t%z6IA_NFR!t&n!}]$A_LvR0a<ia_sep_facts!xY9or!wV{ca_ZP!vSyfa_of!#4#x4ca_S!|A=subC;!tEh7LayoutA8amem_rng!{||am!wLyca_CSP!#5m{CSTK!zX|I!{[}NI!t%}O!t%|P!v/}WN!t%}B!t%x9IA_LENFIX!t,x:IA_DIST!t-{8IA_ORDER!#4YjShadowA7A_SHGOT!s}wVA!#;Kn:I!#I;$S6a7ia_nfr8!#@^<of_nat!uKr4nshz!xLsMem6a6ia_f!#K^92ex00C4!u`&5Lists4List2In!sW29Datatypes4prod00K!sFA1!uCx;ia_shz_rngs!wHr9s!s-$_of!xi34Znat5Nat2Z9is_nonneg!y6<>pow_po!sN'!w>84True!#GZ=:pow!t6'!wd'9micromega9SatDivModCZ_mod!sP&!s,&!w^=list02I!sw5:ZM!s1';!tX%!vm$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!z'=!ur%!yX=6option!xV8!t327!#S&=N!|oF!uC$3!w+F5!sJF3!t~E4!sIE3!yi<8B!t8&!sH6!}^-CZ!sT$Checker_soundK!#:i8q!}^?bool!#:R>!sF$1!tZA=!tZ0!sR6!}P&4find!w%F6!#Lzxia_d_sIK!#9o<1C!sB73not!u+F7!u+~sP!t'~sW!um88eq_ind_r!#D~x9!#@@%!#S\o!t--=no_!#@H%inS!#g4e<disj!#g6&".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                                                      
Lemma rdn2_cellsA : forall mem a x0 x1, 0 <= a -> a + 2 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem a 1 x0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (a + 1) 1 x1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 2 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1).
Proof.
  intros mem a x0 x1 Ha Hn H0 H1. unfold cell in *.
  change 2%nat with (1 + 1)%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. exact H1.
Qed.

Lemma rdn4_cellsA : forall mem a x0 x1 x2 x3, 0 <= a -> a + 4 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem a 1 x0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (a + 1) 1 x1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (a + 2) 1 x2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (a + 3) 1 x3 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 4 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1 ++ Z_to_le_bytes 1 x2 ++ Z_to_le_bytes 1 x3).
Proof.
  intros mem a x0 x1 x2 x3 Ha Hn H0 H1 H2 H3. unfold cell in *.
  change 4%nat with (1 + (1 + (1 + 1)))%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. apply rdn_app; [exact H1|].
  rewrite <- zw_add_nat, <- Z.add_assoc. apply rdn_app; [exact H2|].
  rewrite <- zw_add_nat, <- Z.add_assoc. exact H3.
Qed.

Section K.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

                    
  Definition HOLEA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(NF + 32, 4)].

                                            
  Lemma ia_rd_hole : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges HOLEA a n.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflGzHdA13 ()) [] "#'/9p%1p%2p%3p%4p%5p'2p'3g0000S10Q10g000Np,1vf1f0O3!s8%1iS11g002DS12f3f0O2g002`S13f0g003<S14f3f2O!s$$g003Yg004gS15f1O2S16g006Jp,1vp,1CO2Q11Q12Q14Q14g007eS17g008CS18Q!s%Cg008hS19Q19!s7$9Q!s2,!s%%9g009MS1:O1O1S1;O1S1<O1S1=O1!s$GS1>g00:2O2Q17!tO4!s|&?O1S1@O1S1AO1S1BO1S1C!ut$;OS1Dp,1vO!us$E!ud$3Q!s:'g00<jS1F!t&'!sv&G!s6$9!s%1!sB&HO1S1I!tk'JO2S1KO2S1LQ!w_$=GS1M!wr%=aS1N!t9+!sy$!tm$OO2S1Pg00>AS1QO3S1R!wH$!sO+FQ!tP6!tl,SO1S1T!tP'UO2S1VO2S1WO2S1XO2S1Y!xE&EQ1Yg00>_S1Zf0!s6%!s?$LQ1XQ!s:%!s1%1Q1RQ1W!s:&RQ1Wg00?<!y=5>g00@WS1[!vs,\!yY-[!vv+B2S1]O2S1^Q!tm%_Q!v7$Q1N!sM+Q1CO2S1`Q!u}%aO2S1b!t:&\Q1b!t]&!s1%1Q1_Q1a!s:&_Q1ag00CN!tq0g00E2S1c!t]%g00ELS1d!wG-!yS/!x8$e!vf'fO1S1gO2S1hg00Fg!wV+O1S1iO2!wi1!sz&O2O2S1j!tk$!tC,HCS1k!tC7!|#+fO!{K2lO2S1mQ!t75k!t7/n!t7-h!sB-!s7$m!td2o!td/!w9-!t_%!|2$pO1S1qO2S1r!tI6[!st/s!st-r!t8-!tZ'!sS0t!sS1!tv4!sS0u!sS$1Q12g00I]S1v!|B19!s%48Q!{j%wO1S1x!vi02!u>$S1y!t9$iQ!ss3!#3F1!sc0S1z!#64$S1{!t_$!zm+i!zg&|!zg&}!{X'!}`+8Q!t\%~O1S20O2S21!tX%2!{4%W!s+$3Q1Q!vZ-S23!so'h!|3%24!tG1!zy/@O1S25O2S26!tU%27!s{-!w&+S28!s{'m!s{&9!s{1!zY+OO2S2:!ss&;g00J:S2<!vU4i!v2$2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2L!~B&jQ2L!~-&!s1%1Q1nQ2K!s:&!s1%1Q1oQ2J!s:&!s1%1Q1sQ2I!s:&!s1%1Q1tQ2H!s:&!s1%1Q1uQ2G!s:&!s1%1Q1{Q2F!s:&!s1%1Q1}Q2E!s:&!s1%1Q22Q2D!s:%!s1&!x8$2C!sN&!s1%1Q23Q2B!sN&!s1%1Q24Q2A!s:&!s1%1Q27Q2@!s:&!s1%1Q28Q2?!s:&!s1%1Q29Q2>!s:&!s1%1Q2;Q2=!s:&;Q2=g00KRp!#7E/2<Q1vg00LmS2M!x'%g00NIS2NO2S2OQ!s-%P!sR$=!sX'!~v+]O2S2Q!s='!z8+gO2S2R!s='!yR+lO2S2S!s=%g00OfS2T!tB+QAS2U!zO,VQ!zf'g00R\S2W!~o+!sc$T7S2X!t#&!sB,pB1000S2Y!sd/URS2Z!sd1VmS2!u;'!sB,!sd'\!tq+XH!~`7pO1S2]!~]$2^!#3K&S2_!s]+YgQ17Q!sI$2S2`!s>+[!~W+!#4C$?O1S2a!sh,b!sP+\eQ25!t|'^<!s3$O2S2cO2S2dO2S2eO2S2fO2S2!w4$hO2S2iO2S2jO2S2kO2S2!w6$m!xW&PQ2m!xz&!s1%!x?$2l!s:&!s1%1Q2QQ2k!s:&!s1%1Q2RQ2j!s:&!s1%1Q2SQ2i!s:&!s1%1Q2VQ2h!s:&!s1%1Q2YQ2g!s:&!s1%1Q2\Q2f!s:&!s1%1Q2_Q2e!s:&!s1%1Q2`Q2d!s:&!s1%1Q2bQ2c!s:&bQ2cg00_S!{:/!#B#%a1S2ng00aQS2o!zp1O1Q25O3Q1cQ1!#?k2!#7[$2pp+028O2Q13!s0$Q14Q2p!x'$!wz$qO2S2rO2O2Q1ZQ1Zp+026!st&!sc%9!sc+9Q!sP'!t>+Qp+02=!#:z%4!s3$p+02<O2S2sQ1>!sU&g00beS2t!uU$!sK,!u0/!}%&!sv-2sQ1h!t>2k!sL8m!sL1!}B'!sL24!s?+Q!}V/u!sc2X!sc;!}[5S2v!sc2[!sc;!}Z5S2w!v<,dAS2xQ10Q10Q!s/+11g00d[S2yg00e2!s<%O2S2zg00eRS2{!s9%f1f0O4g00f2S2|!t-&3S2!#=?$3Q1Qf!s]$~!s6$MQ10p+02?g00gSS30f1O1O3!s?,>Q2nQ2o!s|$2O1S31O3!#>Y$i203lenpB0120O2i211P!s3$1O2!t&0=Q30!#@w+1S32!t//!~c$!sy&!s$,!z;&;!yq0>!yq/>!vu&S33!yq&g00hlQ!{}0qO2S34O1S35!sm%Q2nQ!s7%6O2S37g00iQS38Q1GQ1JO2S39!#?,&GO2S3:!s]&1JO2!s?'K!#6Q&!#6W%3;!sK'!sY$<g00j9S3=g00jUS3>!t&%f1O3pB0000i222Ha!vI$2S3?Q3<Q3=!si'!t'/!sF$@Q!tl&UO2S3AQ!ta,U!ta,V!ta3B!s|&!tL&U!tL,!tF'C!tF1V!tF3Dg00k9S3E!#Cz'3F!sS'!#GF&Q!s?&G!s4'|!tV3HQ3E!#4413I!sT'!#Fz'Q!sh,`!sh3J!uv&20O2S3K!uv,20!uv+21!s\3L!uv020!uv5M!uv0!sh0!sF$N!u0$!#>:&25O2S3O!tt'!#Ij0Q!#:s$!s1&6!tZ3P!sp$!#EA/3Q!sp'!#J/0Q!sE&R!ss':!ss3S!ss$D!ss0T!sb'!#U5'Q!sh+1P!sh3Up-0!s%/!#3f&!s%3g00kjS3Vg00lJS3Wg00m6S3Xg00mbS3Y!sI%nKS3Z!s1%o4S3[Q!s%$g00oSS3\!~N%]O1S3^O2S3_Q!s^$Q!sY$Q3]O2S3`!s:1[Q!s]$2S3a!s9'\O2S3bO3S3cO3O3g0102S3dO2g010^S3eQ3WO1!s?$1>S3f!s5$g011^S3g!sh$g!tp$12<S3hQ10f4O2S3if2Q!s5%!xK$jO4f1Q!sW-!sC&6O2S3kf8!s5&8O2S3lO4f3!sL07O2S3mf8g012ZS3nQ10O1O4S3oO4O4g0138S3p!s<$g013VS3qg014:S3r!s;'4eS3sg015DS3tQ3tg015dS3ug016DS3vQ!sQ&Q3sQ!sG$Q!sB%hS3w!uV%7SS3!#8~$QO2S3yg0186S3zg018]S3!#8p$9Q1;O1S3|O2!tg$9@S3}O7S3~g019`S40Q3tO1Q3q!t?7Q!tV9Q!tQ$Q3yQ3zQ!t7&TO2S41O4Q!t,$42Q!t$^g01:B!t0$!uV%G!xk$:eQ1~O1O3S43g01;CS44!tL&2aO2S45!tL&!tIBg01;jS46!sB:<NS47!sB7f:O6S48!v2A45Q44g01=2S49!u9$!v=%;O2S4:!uG'zO2S4;O3!u#&!u%D!wNB!s{%>O2S4<Q!v3+1?O2S4=!v3IQ!v-9!wmC=US4>!un$=!tU'CO2S4?O3!tW-!#a{%2S4@!t\+!w%9;O6S4A!t|\!s|:<O6!w|B@Q3zQ!u@%!u&&:O2S4B!s4'8!u8+CO3S4D!x#L!twQ=!twDDQ44Q4<!tN5!sx:>O6O8!s$1g01>8!sS,uO2S4Eg01>ZS4Ff0f2g01?Lg01?fS4Gg01@FS4HO2S4IQ1MQ!s9%ff0f2O2Q4HO3dg01AR!vF$Qf!}V$JO4S4Ki234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__p!t>%>i2?4__p!t>%?i2@4__p!t>%@i2A4__p!t>%Ai2B4__p!t>%B!#<NI!#H[%7O2S4LQ4LQ12Q21f7O2Q11f;Q12f8Q1vf7Q!#_s&Q12Q1>!sH&!s3$4f8!|m$f7O2f>!s`%@Q13f8Q14f6f7!s_'1fB!sW&7f8O2!#GX%fD!#>Y-!s+J126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q1Z!#@7$p+0!#^J$2!s0$p+02IO!#Pz&IQ2rO2Q1y!#A},!#Z4'i!#e~4!sZ$p+02K!ss$fxp+01Ep+01Mp+01Up+026f?p+02Hf=OEi2C7__arith!z7$Ci2D6__sat9!s6$Di2E7!s6$10!s7$Ei2F!s7&1!s7$Fi2G!s7&2!s7$Gi2H!s7&3!s7$Hi2I!s7&4!s7$Ii2J!s7&5!s7$Ji2K!s7&6!s7$Ki2L!s7&7!s7$Li2M!s7&8!s7$Mi2N!s7&!tx%Ni2O4cstr!s4$Oi2P1H!zT$Pf0O1Q1cQ!#S~+!#MX%!#S~9!#N'%33!#S~?!sL-!#S~=!sL,!#Sg>!sL-!#SP=!sL-!#S9&Q!#S46Q!#RP$!#RF1@Q!#RA4?Q!#R3+!vJ$0!s-&!#R#2>Q!#Qq0=!#Qq9!w'/!y{$>!w';?O!#R0,!sQ&2S4M!w:@!s[&4M!w:@!sL,!w:?!sL-!w:>!sL-!w:VA!w:6@!w:K?!w:2>!w:6!#^v%!w:+@!u&%3Q35Q37Q39Q3;Q3?Q3@Q3AQ3BQ3CQ3DQ3FQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3SQ3TQ!#MG&!#7n;3VQ3WQ3X!#L63!s%8^O1S4NO1S4OO1O1S4PO1S4QO1S4RO1S4SO1S4TO2S4U!sw04RO2S4V!s:1QO2S4W!s:1OO2!s7'`Q3bO3S4XO3S4YO3S4ZO3O3S4[Q3dO2S4\!u3?4TO1S4!#fl$4^Q4[O3!s]&_!s]&!s/u!t_:4SO2S4`Q!u;%a!tU&b!sS34^Q4a!tt+c!s{'!s/tb!s/4!t:~!t:~!t:;!vo,!zB2PO2S4d!wM&e!w0+f!s^4^!s^1]O2Q4ZO3S4g!s[+h!tD'!s/s3XQ4g!t3&i!th<4!#Vv04NO2S4j!s:'_Q3a!|9%kO3S4l!u++m!t3-l!s:&n!tP'!s/F!tW6!~2'4WQ4dO3O3!t;+o!sd'!s/Gf!s/4n!s/|!u|'!}f+!~q~!~q'!x:+!y+Qo!s/X!uW+!vb~!vb'!tpY!t:Y!vbY!s/P!t1+!#5s~!#5s~!#5sA!t:~!t:5!y2Y!uN~!uN4!tpY!y2~!y2~!y2~!y2V!#4R~!#4R2!t:Y!y2Y!#6z~!#6z~!#6zB!#;r~!#;r2!vb~!vb'!#?V4!vb~!vb'!uN~!uN4!#4R~!#4R~!#4R~!#4RR!{Z~!{Z-!#xO&!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IQ!$%0%!$$R0if2!s1'mf6Q!$$$'!$$|-j!$$[+lf8!sJ/O4Q!$$D%!#t};!#}n_!#~p0wO2S4p!#z=I!#ul@3Q44Q4B!#{1`!#}qCB!t4$9!s2$=Q!#}VNg01B1S4!uQW!#|L$!#~x'qO2S4rO3S4s!t\$!$&P&!slH1!sl'lO2S4tO3S4u!sl$:!#znL!u:W!ty%p!tyOp!ty'gO2S4vO3S4w!ty~!ty2B!tyI=!t`~!t`+w!xVOu!w00!t`zu!vBU1!vB~!vB+!t`P!vBM!stA<!xr0!$04u!~a,4?O3S4xQ!$0#+SO2S4y!umIy!$-a+4x!|l&2qO2S4z!#4w,S4{!u:xC!vE$!tyVCQ4@O3S4|!yXc!wA^B!#4;&7Q1=O1S4}O2!$4O$4C!uHI|!sS$!st5!$iX-e!$e$,4~O2!#9U/!ua~!ua<!$[5-I!tk-50!uut8!$=1$!t0+1!uuI!u^r9!tT22!u^j2^O1S53!uJ2!u3uB!u3/4!wkw!t6%@O1S55!t;,O1S56!uT0!w|~!w|4!tb$55O1S57!t`/8!}[v!t019!x@f!#D}&!t=53|!t8,:!uBY=!wW0!#69,4A!$=l2!s$/Q4EQ4K!$<e$!$<Y$!$<P$pB012!$;`$!$;X$!$;P$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!$&5A!$:s-!$9z%;Q12f3Q1vf6!$:s,!$w>%f9Q1qO2f;!$/z&f;Q1lO2f9!sM1:!sM6gO2f:!sM1;!sM%6!sM$f9f;!sE1=!s[%!$\A'f>!t;%=!sM1?!s<%8!sl%;f?!sE4g!tp%Q12f<!sE'2Q1>f?O!$==,@!$G+$5!sh$Q13f?Q14Q5;Q2q!u}'1Q12f=f@!sF%@!ts$f>!vC-!sr'=Q4}!u11f?O2S5<!sC&~!sZ-!s]050!s],!sT'51!t0852!sQ63!ty/!s:&4!sN66O!$5c/!sU/8!sU69!s}1vf@Q5:!sN/f@!sw,fG!$@AU!$@e~?!$@S%!$@&7!$6B,K!$@5'p+02Mp+02NQ1ifzp+01Gp+01Op+01Wp+01[p+01_p+01cp+01gp+01kp+01op+028fAp+02Jf=OH!$@=$!$@3$!$@$$!$?u$!$?j$!$?_$!$?T$!$?I$!$?>$!$?3$!$?$$!$>u$!$>m$!$>h0!$:M4@!z1'!$6d,2S5=!$:M?!s[&5=!$:M?!sL,!$:M>!sL-!$:M=!sL-!$:MUB!$:M5A!$:MJ@!$:M1?!$:M7!vz7A!vz/A!u=&S5>!vz@!s[&5>!vz@!sL,!vz?!sL-!vz>!sL-!vzVC!vz6B!vzKA!vz2@!vz4!$>G$!vz5B!vz/B!u=&S5?!vz'!$>f~!$>f54eQ3dO2!s7,!$2^%dQ4k!$2Z%!#j2-S5@!#aQ=o!$c=4!#a5$f5Q!$c-&k!#a?F3~!#a?e!#T`'S5A!#a7f!#U&&S5B!#a:zp!t7$!$`$-HO2!#aB0S5C!#X3w!#Eo$yQ4rO!#cv0S5D!#GdI4vO3S5E!#T:/!#XOh!st'S5F!#XR}y!#XR$5G!#F\/!saB=!#VL+5GQ!#X<05H!#X<}!tnP!#X-+S5I!tcxB!#J^/S5J!#JaF5E!y=5!#J[6!#JQ~!#JQ<!$^S$1O2S5KQ!#J[$8O2S5L!#J^'9Q1vf8!#J^'S5MQ!#H^'8!#Ik$4O2S5N!s:&4!#Hr$8!#8o$2Q1>f9O2S5O!#8w&4f:!#Hl%P!#I@$3f9Q14Q5P!#Hl'S5Q!sT%f8f:!sI%:!t>$!#Kc$O2S5R!sG+!t+$S!t%&9f:O2S5T!tl&g!sU%fB!#E~~!#E~K!$^y9Mp+02Op+02P!#<5'f|p+01Ip+01Qp+01Yp+01ap+02:fCp+02Lf=OC!#Ee~!#Ee%k!#=m35?!#A4?!sL,!#A4>!sL-!#A4=!sL-!#A4UD!#A45C!#A4JB!#A41A!#A45!vC7C!#A2-C!u;&S5U!vR@!s[&5U!vR@!sL-!vR>!sL-!vRVE!vR6D!vRKC!vR2B!vR2!#D^/!vR-D!vR/D!u;&S5V!vR'!#D^~!#D^+!#C}:!#Ck/4!#Ck$!#D72j!#C}K!#C-a!#~>/<O2!#;g&!szB!#CUD!#BQ[!#AqLtO3S5W!#AqQ!#ADD!#?hD!#>M[!#=xIW!#=x~!#=x_2~!#=x%8O2Q5LQ!#=S$!#=B-l!#=B'5OQ5QQ!#<G$!#<>$!#<5'lO!#<5~!#<5I!$t0BOp+02Qp+02R!#3d'f~p+01Kp+01S!#[0/2<fEp+02N!#<5~!#<5+!#8;-!#5D%5V!#8;?!sL-!#8;=!sL-!#8;UF!#8;5E!#8;JD!#8;1C!#8;3!us7E!#89-E!u9&S5X!v&@!s[&5X!v&@!sL-!v&VG!v&6F!v&KE!v&2D!v&0!#;=-!v&/F!v&/F!u9&S5Y!v&&g01BUp!%Pb%!s|$g01D2S5ZQ3=!~G3!#X&2jQ4X!#X&'!sB13_Q3c!#XF5!#XC=!$:?&!#;71!$:V+!$:TC!#N,V=!#qeNC!$%$,=Q4yO3S5[!#9\K!#Ou]!#QZH5[!#uq/4@O3S5\!#9-5!#:#Y!uu$!sw-!#9f\S5]Q!#9?21Q12f3f!{]$3f1Q14f3f4!{D'!sD$1f4!{5'f4f5O!s/$1f!#o&/f2f3!si%3Q14f2!si'!#8zLS5^f!|p$Hp!%,~$U!|]-!#3o0f2O!%'L$Ci2Q;liafast_de!%4i$QO4Q11g01DNS5_!}S'O!#4?%!%/-%DQ!%bl&!tv$1Q11Q!sS+1i!sS3!%IF+!sS$!sP,!#7W2!sV'^!sP%!v?'!tV2E!sQ+E!tVE!sS/!tVG!sV0!tV+!#4X$!tV2G!sQ+G!tV2S5`!tY6H!sV+H!tYH!sV0!tY+S5a!t&6!%3j-!t&1S5b!t,9!sY0!t,&S5c!ua2!t,%K!sR+K!t,4d!t,9L!sY+L!t,-e!#Kzm!};&!#7P%!#7L8!#Kd%!%M7&2O2S5f!#Kn$!sG%!s=$1O2!#7t-!#7]Cg01Dg!#6-l:!#Iq/!sSB!#iU$s!#5#+6!#7jC!$;~+!%B%94!%B%$!#5nK>S5g!#H+,!#5>%!%Wn$f0Q14f!%]J%5!#s:%Z!#4r$!y='4f2!#^$%i!#6:-Q5i!#^$'f4!#5S?>S5j!#G$%!z2-Zf=fPO!%9|$!#F5ki2R2N!%B%$Ri2S3_H!%Yr$S!ui%n20010!s#$12!s/&i2T2!sL&Ti2U2_!%:Z$U!sX?V2a!%=&$V!sR$!#GN2!#C|,!#AU%5Y!#C|?!sL-!#C|UH!#C|5G!#C|JF!#C|1E!#C|1!uK7GO!#Cz,G!u7&S5k!uZ@!s[&5k!uZXI!uZ6H!uZKG!uZ2F!uZ-!#FV/X!#7w1!uZ'H!u7&S5l!uZ&g01EKp!#FV,FQ!#FQ$5]Q!#=u&Jp+02K!%kt'!u%%!vf0!#=u+!s+$!#=f$!#:Y2!y3$3!u-&!#<1B!sS/!#:VF!sV0!#=a2!#;_6!#<7-!t/G!sV0!#=:@!%HJ/!#=:1m!tY6J!sV+J!tYH!sV0!tY-1Q!#;^:!#<9/!sX&!#<b7M!sO+M!#<b3n!t&9N!sY+N!t&,!#<_iQ5gQ!#6r6\f=fR!#6rr!#6l$!#6eB!#6_$!#6YB!#6S=!#BK22Q5l!#3QWJ!#3Q5I!#3QJH!#3Q1G!#3Q/!t{7!{<$!#3O&I!u5'!u/WK!u/6J!u/KI!u/2H!u/+!#5X/!|=3!u/'J!uA'!u/%g01Fhp!#5U,H!#5U4Lp!{u$!%yf&!t|%!v80!#5UG!#H$-!#5U15a!}u&!~|%bQ5cO!#3a8!~#/!#6BC!#G4/!#3^1e!t@&!~3:!~f0!#37>O!sO+O!#4jGP!sV+P!#34~!#34/^f=fT!#34~!#34v!|]ML!|]6K!|]KJ!|]2I!|]-!tSOM!tS6L!tSKK!tS2J!tS&!%QR%!tSLN!tS6M!tS?!t%MO!t%6N!t%<!#49%!s~FQ!s~6P!s~6!sp1yQ2zQ!&-3'2f0O4Q!&--+!t56RQ30f2!t51Q!&,t%2!&,t$!t@1!u8+!t=54!t=ETQ30f4!t=1S!t=&4!t=1!t/65f1!t/45K!t/0UQ30f5!t/1T!t/&5f1!t/,!yY&!t/17f3!t/4!#qP$4!zX2XQ30f8!t61W!t6&8f4!t6/!si'5!si2YQ30f9!si1X!si&9f5!si'!tw%4L!sb0\Q30f<!sb1[!sb&<f8!sb,!sZ-]Q30f=!sZ1\!sZ&=f9!sZ%!xM&!sF'_Q30f?O!%~E$HES5oQ10Q30f@O1!xs&12!#;T$^!#7g'^Q14!s:%`!x9'!sv'a!t>&Bf>!#Dj$p!tA$!#S^$i2W2HxpB112Wi2X1!&1D$!&US$2!tC&!u?$!t8+]Q14!s?-_!t=3`!t=&Af=!uU&!u7%5p!u3+Q30fC!se%`!s~+`!s~&CO!&6`$!yF%!th'Y1!&6^$Y!sh,B!tO+!sh&_!sh&BO1Q5p!si%g01Hc!#?:&fCf?f;f7O6Q2<fCf?!sF$JCS5q!#:B'Q1qfDf@!vW$f{f0f8Q!#mm-!#\Z85ff1!#\++S5r!#ldw!#jA'?O3S5s!#lrY5s!$?N0!#k#h!tk,r!$eA-8S5t!#\CFQ!#6M'12!{0$!#[d%u!#[d0u!$\T2!$_w%3f2Q!#\X$!#[t4S5v!|#%c!xR+fYO!tX%!#DQ%f1O:i2Z3AmP!s7$Z!tc$W!xr%0f1O!#^3$P!s=,`!sy%\!s@'!#?[APi2[2HL!s2$[!sRE\4Hin!t<%\!sTC!#8p$!sL%i2]1x!sQ112]!sQ11!sw7!sL/!#A&$!#@a0!#>O/K!#>O'!#?Y0!sK0L!sK$!#501O!sK%!#5#%2!#4{1!#Qr/!#4{%P!#3d2Q!s~'!xW-W!u/$!#4b'2p!#GZ24!s;&O!st3P!st%!t_%25!#4O,2p!#GF24Q32f0O2S5w!#4J/!tK$Y!s^0!#HV/4Q32Q!&OE$O2Q!#3p0!s2/!t5$fjfj!#3v%!#3p3!#3e$!#3`+!$4{D4r!$4s'EQ!&%6$Q4IQ4JO4S5x!}H5!&A{&qO2f!#G-$Ci2^7!#s$%!s7$^!#5d?!#5O,!~V%!t47!vO$!~V'!}S'R!}S,H!}S1!wd<Q!w++QQ!wZ%i2_1z!t#$_f0Q36fHO6O:!}l,Q!~'9P!#Pi%!~'Kf0O1!sD-211000!s'$!sF$T!sF&1!sF~!sF~!sF?Q1Zei2`3Hi!#<|$`!#33$Z!s%%f0n!v2'!sp1!vH20000i2a2N!%~9$!#?Y$Ui2b5Am_or!s5$b!#O,Bi2c5Am_df!s5$c!sUEd5Am_l!sU%d!sU+1!sU;e4Am_!~;%e!sTEf4Am_!yi%f!sTEg4Am_I!s4$g!sTEh4Am_S!s4$h!sTEi4Am_!#:_$i!sTEj4Am_N!s4$j!sTEk4Am_F!s4$k!sTEl4Am_C!s4$l!sT?2!sT$m4AmF!xj%mi2n3CS!&3g$n!xHEo3CS!#M@$o!sSEp3CS!#r&$p!u9Eq3CZ!tU%q!sSEr3CZ!tU%r!sSEs3CZ!tU%s!sSEt3Csp!s3$t!sSEu3Fa!u&%u!sSEv3Fa!u&%v!sSEw3Fa!u&%w!sS'1!sS<x3DN!zs%x!sSEy3DN!zr%y!tUEz3DN!zC%z!sSE{3DZ!tU%{!tUE|3DS!t$%|!t$E}3DZ!sS%}!{DE~3CN!w[%~i303CN!w;$30!znD313C!#yr$31!sS?!t5$324Cs!&<y$32i334Cs!&==$33!t7E44Cs!&=y$34!sTE54Cs!&>]$35!vw?2!#_X&`Q5_Q16O1e!s5$!#6X$]g01KgQ15f2f1O3!sA%!#6E$Y!s+$Xo").
Qed.

                                          
  Lemma lmemA_hole : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> NF + 32 <= a -> a + Z.of_nat (length bs) <= NF + 36 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros w M a bs HM H1 H2 Hput.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _).
    unfold IA_NFR in *.
    assert (AG : agree_out HOLEA M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros x Hx. unfold HOLEA. cbn [in_franges]. lia_h17. }
    pose proof (la_map_N _ _ _ HM) as MN. unfold mapped, IA_NFR in MN.
    apply (lmemA_agree v w M _ HOLEA C HM AG ltac:(intros x Hx; apply wbytes_grows, Hx)).
    - apply (mem_inv_wbytes M a bs (la_inv _ _ _ HM)); [lia_h17 | lia_h17 |]. intros x Hx. apply MN. lia_h17.
    - exact ia_rd_hole.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact AG | | exact Stk].
      intros y Hy Hin. unfold HOLEA in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS NF 64 CS IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia_h17) ltac:(lia_h17) Hy).
    - exact Hput.
  Qed.

                                                     
  Lemma mfA_hole : forall p (M M' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out HOLEA M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M'.
  Proof.
    intros p M M' AG GR. split; [lia_h17|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. unfold HOLEA. cbn [in_franges]. lia_h17.
  Qed.

                                                                
  Lemma hbuf_shz : forall w M n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 1 <= n <= 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) n.
  Proof using C.
    intros w M n HM Hn.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _).
    assert (E1 : Z.shiftr (NF + 32) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia_h17; Z.div_mod_to_equations; lia_h17).
    assert (E2 : Z.shiftr (NF + 32 + n - 1) 3 = Z.shiftr NF 3 + 4)
      by (rewrite !Z.shiftr_div_pow2 by lia_h17; Z.div_mod_to_equations; lia_h17).
    assert (EN : nshz (NF + 32) n = 1%nat).
    { unfold nshz. rewrite E1, E2. replace (Z.shiftr NF 3 + 4 - (Z.shiftr NF 3 + 4) + 1) with 1 by lia_h17. reflexivity. }
    exists 4. split.
    - right. split; [lia_h17|]. Z.div_mod_to_equations. lia_h17.
    - unfold shz_bytes. rewrite EN. cbn [Nat.pred repeat app].
      unfold Arr.u8ro, Mem.bytes_at in *. destruct Hb as (B0 & B1 & B2).
      unfold shadow_of in *. rewrite E1.
      assert (L8 : length ia_hbuf_sh = 8%nat) by reflexivity. rewrite L8 in B1.
      split; [lia_h17|]. split; [cbn [length Z.of_nat Pos.of_succ_nat] in *; lia_h17|].
      intros i Hi. cbn [length] in Hi. assert (Ei : i = 0%nat) by lia_h17. subst i.
      specialize (B2 4%nat ltac:(cbn; lia_h17)).
      replace (Z.shiftr NF 3 + 4 + SHB + Z.of_nat 0) with (Z.shiftr NF 3 + SHB + Z.of_nat 4) by (cbn [Z.of_nat]; lia_h17).
      rewrite B2. reflexivity.
  Qed.

                                                                                                
  Lemma ck_tabs_agreeA : forall (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
    (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)
                                \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M'.
  Proof using C.
    intros M M' F HF HA (T1 & T2 & T3).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
      pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
      assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia_h17).
      assert (Mono : shadow_of HIGHMEM_LO <= shadow_of CS).
      { unfold shadow_of, HIGHMEM_LO, IA_CSTK in *. rewrite !Z.shiftr_div_pow2 by lia_h17. apply Z.add_le_mono_r.
        apply Z.div_le_mono; lia_h17. }
      destruct Hin as [Hin|[Hin|[Hin|[Hin|Hin]]]].
      - exact (no_shadow_inS FA (sp - FA) P len y AmFr AmP H1 ltac:(lia_h17) Hy).
      - exact (no_shadow_inS NF 64 P len y Am_N AmP H1 Hin Hy).
      - exact (no_shadow_inS ZP 112 P len y Am_Z AmP H1 Hin Hy).
      - exact (no_shadow_inS S 7176 P len y Am_S AmP H1 Hin Hy).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out in Hin. cbn [in_franges] in Hin.
        unfold IA_CSTK, HIGHMEM_LO in *.
        destruct Hin as [Hin|[Hin|[]]]; lia_h17. }
    split; [|split].
    - exact (shz0_agree s6a_segs F M M' _ _ HA
               (D OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_table 1024 ltac:(lia_h17) ltac:(lia_h17) ltac:(lia_h17)) T1).
    - exact (shz0_agree s6a_segs F M M' _ _ HA
               (D OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_crc_braid_table 4096 ltac:(lia_h17) ltac:(lia_h17) ltac:(lia_h17))
               T2).
    - exact (shz0_agree s6a_segs F M M' _ _ HA
               (D OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_x2n_table 128 ltac:(lia_h17) ltac:(lia_h17) ltac:(lia_h17)) T3).
  Qed.

                                                                    
  Lemma ck_tabs_w : forall (M : word -> option byte) (a : Z) (bs : list byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M ->
    0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (forall x, a <= x < a + Z.of_nat (length bs) ->
       (FA <= x < sp) \/ (NF <= x < NF + 64) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros M a bs T H0 H1 Hin.
    apply (ck_tabs_agreeA M _ [(a, Z.of_nat (length bs))]); [| | exact T].
    - intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]].
      destruct (Hin x Hx) as [E|[E|[E|E]]]; [left | right; left | right; right; left | right; right; right; left];
        exact E.
    - apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros x Hx. cbn [in_franges]. lia_h17.
  Qed.

                                                                             
  Lemma gz_crcnull_callA : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R1 : bvmap 5 word) (M : word -> option byte) (ret : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    exists R2 M3,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret) M3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP
      /\ (forall q : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M3 /\ (forall p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M3)
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M3).
  Proof using C FP.
    intros w R1 M ret HM Hput Hret G1 G2 G11.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia_h17).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia_h17).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aNullF.crc32_null_run6aF_ok RNG M R1 CSP (zw ret)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia_h17) ltac:(lia_h17)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia_h17)
                (la_inv _ _ _ HM)
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia_h17) Stk)))
                Hret G1 G2 G11
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia_h17
                                      | unfold CRC_FR6A, IA_CSTK in *; lia_h17]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia_h17) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia_h17) AG GR)|].
    intros T. apply (ck_tabs_agreeA M M3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP CRC_FR6A));
      [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia_h17) Hx).
  Qed.

                                                                                                          
                             
  Lemma gz_crc_callA : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R1 : bvmap 5 word) (M : word -> option byte) (d : list byte) (ret ck : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret) ->
    0 <= ck < 2 ^ 64 -> (1 <= length d <= 4)%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (length d) = Some d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ck -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.of_nat (length d)) ->
    exists R2 M3,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret) M3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd ck (map (fun b : byte => bv_unsigned b) d)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP
      /\ (forall q : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_clob6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M3 /\ (forall p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M3.
  Proof using C FP.
    intros w R1 M d ret ck T HM Hput Hret Hck Hlen Hrdn G1 G2 G10 G11 G12.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_d_NC v C) as DNC.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    unfold IA_NFR in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia_h17).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia_h17).
    assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
    { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
      unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
    assert (Hn : 1 <= Z.of_nat (length d) <= 4) by lia_h17.
    assert (Esh : shadow_of (NF + 32) = NF / 2 ^ 3 + 2147450880 + 4).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia_h17. Z.div_mod_to_equations. lia_h17. }
    assert (Ens : Z.of_nat (nshz (NF + 32) (Z.of_nat (length d))) = 1).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia_h17. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia_h17).
      Z.div_mod_to_equations. lia_h17. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aProofF.crc32_run6aF_ok RNG M R1 ck (NF + 32) d CSP (zw ret)
                Hrdn Hck ltac:(lia_h17) ltac:(lia_h17)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia_h17) ltac:(lia_h17)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia_h17)
                ltac:(unfold amem_rng in Am_N |- *; lia_h17)
                ltac:(unfold CRC_FR6A, IA_CSTK in *; lia_h17)
                (la_inv _ _ _ HM) (proj1 (la_rt _ _ _ HM)) T
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia_h17) Stk)))
                ltac:(intros _; exact (hbuf_shz w M _ HM Hn))
                Hret G1 G2 G10 G11 G12 Rimg RIs
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia_h17
                                      | unfold CRC_FR6A, IA_CSTK in *; lia_h17])
                ltac:(eapply rng_sub; [exact Rnf | lia_h17 | lia_h17])
                ltac:(intros _; rewrite Esh, Ens; eapply rng_sub; [exact Rns | lia_h17 | lia_h17]))
      as (R2 & M3 & MS & A10 & A2 & FR & AG & GR & INV & STK).
    exists R2, M3. split; [exact MS|]. split; [exact A10|]. split; [exact A2|]. split; [exact FR|].
    split; [exact (lmemA_stk v w M M3 18 C HM ltac:(lia_h17) AG GR INV STK Hput)|].
    split; [intros p; exact (mfA_stk v C p M M3 18 ltac:(lia_h17) AG GR)|].
    apply (ck_tabs_agreeA M M3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP CRC_FR6A));
      [| exact AG | exact T].
    intros x Hx. right; right; right; right.
    exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia_h17) Hx).
  Qed.
End K.
End FXG.

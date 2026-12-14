                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                       
                                                                                                                     
                                                                                                                         
                                                                                                                   
                
                                                                                                 
                                                                                                                   
                                                                                                         
                                                                                                                   
              
                                                                                                                   
                                                                                                               
                                                                                                 
                                                                                                                      
                                                                                                                      
                  
                                                                                                                       
                                                                                                                      
                                                                                                         
                                                                        
                                                                                                                       
                         
                                                                                                    
                                                                 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4.
                                                                                              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdHcrcM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdHcrcA1 () := KReplay.lz_vm "##zGI<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A8InflHdSA6hbufsA00I:!t'Z8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!u1v5hctxAC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!uyn9InflCtx6a5ca_hdC;!t%h7LayoutA8amem_rngI!v^?0!uGsMem6a5ia_rd!tG,4Init5Logic3and00!x^>t!sB<3addC9!t}Z2E16MemRel:in_frangesK!tp19Datatypes4list02I!sF<prod00K!sFA1!t-B1!v@82or00!s@85False!}>{fpA6C!wy8not!{^x6fa_ofA!|b|sp!t%|NF!v0yIA_NFR!{i=sub!tGyca_CSP!t&x7IA_CSTK!t'x4ca_S!xU|ZP!t%|I0!z[}I!t%|P!u+~O!t%|WB!t%}N!}F|SCR!#;5_SymAux3sep!#:f;6option!#9f3!#:H20C!#E/vh_extra!#:mxba_x!u+l6ZIface7zlength!#Ei?1!vJu8gzh_name!vI|n!u'u;gzh_comment!u-|c!t$w9obuf_fitA!v4u=!{]+_max!t-u<!yA'!t,~comm!t,$!wB|sepA!#5R[4LibA5ExecF3rng!#MnjShadowA9s!s-$_of!#C+;6of_nat!tGr4nshz!w9}rngA!#Mte<disj!#Mv&!t|w8!y7%hAK!#MS:1!tE}in!tE94True!#O69!sB%0I4!yD&9micromega:ZM!s1';!yY%!t{$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#?Z<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!st13Op203K!usA1!smI5!t_E3!sIE!#WN<!#DN&2!x9<8B!v;&!sH6!{F-CZ!sT$Checker_sound!}w9eq!|V4!v;-bool!#Yn>!sF$!#YN9eq!zQ8!tt-=!tt0C!|:<4find!#Jqxia_am!t%x9IA_LENFIX!t,x:IA_DIST!t-{8IA_ORDER!#<Eq7A_SHGOT!s}wVAR!v&sMem6a=!#^w$_bounds!w5x7IA_SAVE!#@s<modulo!uVx6ia_f!#gg92ex!}}-5Lists4List2In!t[x;ia_shz_rngs!~q69SatDivModCZ_mod_nonneg!s,&K!#3v?!#>4/!#90D5Psatz06!sOK2!#5~;3nat!sEC1!u2N!#<zF!#:#E4!smF7!sJF!#i>88eq_ind_r!y=sHdFrAAclient_not_!#JA$!t5n:!zL&S6a9!zM&!#8to!t--7ia_nfr8".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].
Local Ltac feed_arith :=
  lazymatch goal with
  | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac | |- _ < _ <= _ => idtac
  | |- _ < _ < _ => idtac | |- @eq Z _ _ => idtac | |- ~ (@eq Z _ _) => idtac | |- _ \/ _ => idtac
  end; first [ (hide_disj17; lia) | lia ].
Local Ltac feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ =>
      match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | feed_arith | (iaA_keepr; feed_arith)
                                       | eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HR.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                  
  Lemma ia_rd_hrec : forall hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80 ->
    forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(H, 80)] a n.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdHcrcA1 ()) [] "#&%@p%1p%2p%3p%4p'2g0000g001Mg002kp,1vp,3RNGf1f0O4g004ES10g004aS11g005?S12Q!s%Cg005dS13Q13!s7$3Q!s2,!s%%3g006IS14O1O1S15!s,%6O1!s$GS17g006nS18p,1vO1O2g008IS19Q!s9'Q11!tc1!tL%!t>&:O1S1;O1S1<!s7%=O1S1>!sn$9aS1?Q1?g00:?p,1v!v'$3!s8%;ZS1@Q10f3f0!sT$<5S1Af0g00<QS1Bf3f2O!s$$g00<nS1Cg00><S1Dg00>\Q!t$$O2S1Eg00?<S1F!s9%!u-->!w?$?\S1GQ1EO1O3S1Hf1O2S1Ig00@<S1JQ!tS$!s[+f2O2Q1Af2Q1B!sp02S1K!t[&@VS1LQ1Lf0!sc33!sc%3Q!sR%!sE$?g00A3S1M!sM,=f<f0O4Q1@g00BMS1N!so%g00Bfg00DBS1O!wV&1S1Pf1!s~%1Q!s=+2O2O1!s\$!sb,E]S1Q!t1&!sX,BQ!s;'g00G8S1RO2S1S!sh8HTS1Tg00I1S1U!s[+JMS1VO2S1W!s}-U!tW>KjS1X!tW7X!yh73!{Y2!s;'3!yz+YO1S1Z!zp'[!{%3\O2S1]!tX8MDS1^!tX7^!tX-[O1S1_O2S1`!sk8N_S1a!sk7a!vA+P:S1b!v0'S1c!sn8QUS1d!sn7d!sn+S0S1e!sn,f!sn8TKS1g!sn7g!sn+UfS1h!sn,i!sn1Cg00WAS1j!sk,O1!{/$Bf!wc2!wH&kO1S1lO1S1mO2Q1W!}O%!s$1S1npB1000i201xpB1120!{I%X]S1o!|\/g00YdS1pg00ZFS1qQ1?O1!|9%ZfS1rf;!u<$\BS1sf=O1!sb+i211ln10112000021012100Q1pQ!sl,Q!sg+]\Q1?f0O2S1tg00_4S1u!sd5!}@$Q!tp1!sx1g00_RS1v!s}&`mS1w!tf0!taE!sb$Q1tQ!tP\bGS1x!tP&ceS1y!tPRx!tPDg00e?S1z!v_,f]S1{f;O1!#4{%zQ!u{+h=S1|!sA1!tl'i\S1}!sA+g00k;S1~Q1sf<O1!t'&Q1w!s4%!sv$!uw&!sJ4y!s4%x!sJ1!s`/!sJ6g00lYS20!#<o$!#7l/3S2!{l$!sC'g00maS22!sK+O1S23g00o:S24g00oZS25!#8W0O1S26O3S27!t:$10nS28!t:'!u5/O3!t9$!sB+!ug0!sB2!u;03!t#%2LS29Q!}\'Q23Q!tF%:!sE%3\S2;!sE,!tI7!sE/!tL2!sB0!tL1!~;7!s$1Q1Lf:!yk$!#:t,?f>!#:t$!~e&!~`+!{?@Q1rf>!u5%@O!{5O!s]&!|_[Q1v!sg%w!tFRv!tFcx!sg%y!tFRx!tFFz!v5+{f>!}k1!s<$|!s<1!sy&}!s<-!}8$!tA$!so&w!s4%!sg$!}\/!sJ/y!s4%x!sJ1!s`/!sJ7!}@&7!{o1!t$/!|O5!tZ-!|O4!t--!sB%:!{j4!t'6!|11!t-0!|12!t-/!|1Ef1f8g0159!v,$!#DR,8!#=H$8!#DR'Jg015SS2<!{j+rf?!sO$3Q1JQ2<!zb+v!s>+2<!yW+x!s;'O2O2g0170S2=g017LS2>!#G9&Gg017hS2!u:$qQ2?O1g018TS2!#Ex$192S2AQ1?f!u1$g019PS2B!z<$O4g019nS2C!s5$g01:LS2Dg01;0S2E!s;';[S2Fg01<:S2GQ2Gg01<ZS2Hg01=:S2IQ!sQ&Q2FQ!sG$Q!sB%^S2J!sB:>BS2K!tn%>mS2L!uA$4O2S2Mg01?PS2NQ!s<&!#@9%2S2O!t~$@7S2PO7S2QQ!t,9Q!t$$Q2Og01@WS2Rg01A>S2S!s<$Mg01AaS2T!t'$>O2O3O4Q2PO7O7S2Ug01BDS2VQ2GO1Q2UO8g01Bf!t6,HO2S2Wg01CHf0f2g01D:g01DTS2Xg01E4S2Y!wt$ETS2ZQ!s;%nf0f2O2Q2YO3dg01FZ!tL$uf1O3O4S2[i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6S2!#MX%!z]%f0f!v[$]!#D{&f0!um%!#L4&0f1f2O2S2^!#M4&f1!sH+!#8>,5!s+$6S2_f0f:!{\,6O3i277__arith!tn$7i28;liafast_de!u:%!{-$!t@$!#Fn%Q1P!|A-!#Lm;!#LS'!sS-!#LR5Q1W!sG-!#L2;!#Kp'!sS-!#K#5!#Je'!sM-!#Ja5!#JG'!sM-!#J@5!#I~'!sM-!#Iw5!#I]'!sM-!#IV2!#4f'f8!#IQ,8Q!#I4=!t11Pf9!t'%9!w:H!sS,!w::!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=9!w:-9!w:=!#V@%!w:-;!t'%;!w:H<!sS%<!w:<!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=<!w:-<!w:?!vi7=!t/%=!vi<!sG,!viF!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi==!vi-=!vi;!z{3!vi'?!t/%?!vi<@!sG%@!viH!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=@!vi-@!vi=!v@1A!t#%A!v@H!sS,!v@@!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=A!v@-A!v@9!z%3WfC!t#%C!v@HD!sS%D!v@B!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=D!v@-D!v@;!uo7E!t'%E!uoB!sM,!uo@!sM,!uo@!sM,!uo@!sM,!uo=E!uo-E!uo7!y/3!uo'G!t'%G!uoBH!sM%H!uoB!sM,!uo@!sM,!uo@!sM,!uo=H!uo-H!uo9!uF7I!t%%I!uFB!sM,!uF@!sM,!uF@!sM,!uF=I!uF-I!uF5!x53!uF'K!t%%K!uFBL!sM%L!uFB!sM,!uF@!sM,!uF=L!uF-L!uF7!tu7M!t#%M!tuB!sM,!tu@!sM,!tu=M!tu-M!tu3!w;3!tu'O!t#%O!tuBP!sM%P!tuB!sM,!tu=P!tu-P!tu5!tL7Q!s}%Q!tLB!sM,!tL=Q!tL-Q!tL1!vA3!tL'S!s}%S!tLBT!sM%T!tL?T!tL-T!tL3!s{7U!s{%U!s{?U!s{-U!s{/!uG3!s{'W!s{%W!s{?X!s{-X!s{1!sR4Y!sR-Y!sR,!tM,!sR-[!sR-\!sR,g01G9p,1vp,1C!t3&9Q1WQ1VO2S2`!s7'PQ1T!#MD'Q1PO2O2S2a!sE'!#El%Q1RO2S2b!s='!#xK'_O2S2c!s='!#z<'\O2S2d!s='!|%&Q!#x/+!s@$AQ1uQ!#wS+!sQ$!y9&!s=-!#Xi$!sW-h!sW0!wI&!s=-!sW-9g01HT!$&]3!s%/l!#np$eO1S2fO1S2g!s7%h!#{d%2!so+J3Q11Q!sF$!s;,KS!t+'!#|^$k!#|E'!sJ,M1!w]&9g01N!#:-$!s$1S2iO2S2jO2S2kO2S2lO2S2!sZ$@Q2`Q2m!xi%!s1&@Q2aQ2l!s:&!s1%@Q2bQ2k!s:&!s1%@Q2cQ2j!s:&!s1%@Q2dQ2i!s:&dQ2ig01O_!#S7+!zz%!{F%T!y3/g01QBO2S2n!ui$!uf%YO1S2o!vQ%pO2!yW$!sa$PQ2n!uQ%qQ2Z!#ba$R_!z-$1Q!w5%rO2S2sQ1uO3S2t!uc&qQ2t!tk&!s1%!$,6'ufz!t&&BfzfyO2S2uQ17!|Q%Jg01S?S2vp,1v!sE$3!sa-!#;W&!sg&2u!#;X%!sI-X!sI5]!sI2a!sI5c!sI2d!sI5f!sI2g!sI5i!u:,T[S2w!#b6%!s/+1@g01U5S2xQ1EQ!$0u&!$5-&1ULS2y!x+&3S2zQ!|:'f0O2S2{!vv$ZQ1?f|Q22f1!#ka$!s7${Q24Q25!sq$2O1S2|!#k`&i293lenpB0129O2i2:1P!s3$:!wo&!sf$zQ22!#3''O1S2}!t%+yQ1m!#lU4Q1Lfx!x@,{!x@+{fzO2S2~!x@&g01Vm!y\$r!sI&u!yr,u!s</2s!#dm,000p-!s%,!v^'!s%%DQ2?g01W^S30g01XJS3!#~W$1Y3S32!s1&\S33Q!s%$g01Z;S3!$'G$35O1S36O2S37Q!s^$Q!sY$Q35O2S38!s:13Q!s]$2S39!s9'4O2S3:O3S3;O3O!t'$ZS3<O2Q1GQ2?!#p]$!#mo$Q2@!xn$!s+%AQ1?f!sd$=f2Q!#mi'f1!sA&3O2S3>O4Q!#mu%Q2D!#ku8!#mW7!#lKAMQ!#m8+kO2S3?!#l4%S3@g01[FS3A!sf7f6O6O7Q!#lO'!taP!sy:7O6S3B!u#A3?Q2RQ!#nB%O!u0'!$4w%2S3CO3S3D!#nH'!toq8O6!tlBD!vm$!#oz$7O2S3E!tYM!t#@E!t#$M!st&!sr+!tw:9O6O8!s$%Q2WQ2[!#ov$!#oj$!#oa$!#oY$!#oQ$i2;4__x3!s4$;i2<4__x!sH%<i2=4__p!#p1$=i2>4__p!#p1$>i2?4__p!s^%?i2@4__p!s^%@!}]=@!#p\$3O2f4O2Q1@f6Q1Af4Q1Bf2f!#3X%Q1@f8!#3A%3!|+%F!#8['0Q17!sf$;!~w0!s+1!#px'!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q1L!#4b%~!t1$f~!#4k$Af{Q1KO2f{f}f~!#qe+wfzf2p+01AO<!#qc&A7__sat11!s7$Ai2B2R!vW%Bf0O1Q1JQ!#:_%{fz!#:_7!#6-%2~!#:_<!sI-!#:_:!sI-!#:_:!sI-!#:_:!sI-!#:_&Q!#:Z6Q!#:0$!#9~-}!#9~2|Q!#9p+!#9i&!#9d4{Q!#9V,z!#9V9!vb+|f{!vb8|!y9&B!sH$2S3G!vk=!sR&3G!vk=!sI-!vk;!sI-!vk;!sI-!vkS~!vk3}!vkH|!vk/{!vk6!#Bd%!vk%}f|O3foQ2=Q2>!}i4!#<K%Q30!#;M&:!#;V36O1S3HO2S3IQ38O3S3JO3S3KQ3<O2S3L!si4!s`+3Q3HO1S3M!#7i$N!sG1MO2S3OQ3:O3O3!ss&P!ss'!s|+!s8>P!tH4NQ3K!sr&!sfFL!sf7!s/%O!s/'7Q39O3S3Q!ts+!s[=:Q3QO3S3R!uE+S!tB4S!u37R!sU&T!sL=!s8A!#?n&!s$Q!#@D8!#@5$f2!#@3%5O2!#@A$!sD$3=f3!#@X+O4S3U!#@LY!#>NB2MQ2Ng01[jS3V!tI$C!#<n&!#O{43Q1;O!$LI03W!$-8/!#=;Ag01\MS3X!u8O!$0-DQ2RQ3C!$/d+3YO6!#@GY!t8A!#Ac$:O2S3ZQ2NQ2O!#?6'!tpE!#BR$3Z!sm'5O2O3S3[!u--\!v]E]1S3]!uHm!$3R%!xa-6O1S3^O2O3Q2NQ3Z!uXH3[!v,$!st5!yQ/Z!yM/_!yM1!uJ:!ua~!{D1!#TQ$!tk'`!uuq=!s~'a!ukH!uTs3Q!$^7$!tT'b!uTj2hO1S3c!~^2!u3t2e!u3/d!zXt!vC+lO1S3!t;-O1S3f!uT0!w|~!w|4!tb$3eO1S3g!t`/h!}Qv!t01i!x@e!#9A>3Q!$g$$!t='j!uGX!#8>,!w^&!#O9'Y!#NyN!#Nq$!#Ni&C4__x!s@%C!#No$!#CQ6@f5Q10f0Q1Tf2Q3!#jm,!$?b%!#NC$Q1L!#eA,0f5!$eS,Bf5f6O2S3k!#Fn1Bf3Q3^O2f6O!#HT&6f7O2S3l!sC&_!t='J!s]3`!s],!sT+a!sT-!sQ-b!sQ6c!u>,!sN+d!sN6f!#G%-!s}1h!sU6i!s}1Tf5Q3j!sN/f5!sw/!vI$4f5!vI%!vD$!#]V1!#Q]JC!#Qc$f0!tF%!#l6/3WO2Q!#eg'p+01@p+01A!sH+f}Q1Pf7fqf|f2O:!#QX$!$D-%!#QI1!#MU1}!x#+}f|O2S3m!#MU<!sR&3m!#MU<!sI-!#MU:!sI-!#MU:!sI-!#MUQ!v:$!#MX2~!#MXG}!#MX-|!#MX7!v\4~!v\+~f}O2S3n!v\=!sR&3n!v\=!sI-!v\;!sI-!v\;!sI-!v\VA!v\2!vp&!v_F~!v_/}!v_4!#uE%!v_0!t'$!vb'!s3$f~O2S3o!ve&fa!#QY$!#5$0!#LP$T!#Np,!#LY&S3pO3S3q!#L373>!#eG2!#L+&4!#L+0r!#L+B!#J1v!#;:2_!#H?$s!#H?,t!#JGx3?!#J<Z?Q3ZO3S3u!ts-v!#e[Z@!ttBuQ2NQ!v--!#<1+t!#</X!yk1@Q!$T[0!#:W'!#;]03!$zo+3FO2O2S3w!sA&2!#c?$x!~p&4f5O2S3yQ1Bf2!sv-!sm&!sR$z!#d9'3!sH+!#9-Lf0p+0!|F%C!}]%!#4G'cf~f2O7!#8WEX!}@43o!#4P;!sL2!#4S9!sL2!#4V9!sL2!#4YUB!#4Y5A!#4YF!#5&%!#4\+~!#4\5!v@7A!#4Z-A!u8&S3{!vO@!s[&3{!vO@!sL-!vO>!sL-!vOVC!vO6B!vOKA!vO-!v_%!vR1!#8-/!vR-B!vR/!vW%O2S3|!vR&fg!#815!#7h,!#74~!#74L\!#74$}!#5?,~!#74D!#5c~2NQ!t]-!#5c+~!#5cv\O!#5c1!#5K$!#5B$!#59'!sL+@Q!#500!s?&!#50RDp+01E!zc%!#A}'i!yX$!#53Ia!zE43|!}<@!sL-!}<>!sL-!}<VD!}<6C!}<KB!}<2A!}<4!us7C!}:/C!u9&S40!v&@!s[&40!v&@!sL-!v&VE!v&6D!v&KC!v&2B!v&0!#4>/!v&-D!v&/D!u9&S41!v&&!#EI8!#oy4I!s/'8!#nk/42!#Ev30!#mV,J!sN+3!sE&42!#kp2!#5Q+U!#5Q~!#5QC3CO3S44!#5I+45!#5IE\!#iBwM!#YiS!u/-!t`+45!#5s:S46!#5v@!s+$CS47!y-4!#6&0f!z<,!#Df/4!#Df,y!sG%!s>$2!#V:$0Q3kQ1B!#Dr$O!#6C5!#Vu&!#VTRS48!#6K$Fp+01G!$BS'!|w%!#Q0'c!{n$f2O8!#6TEd!|[441!#3&?!sL-!#3&UF!#3&5E!#3&JD!#3&1C!#3&1!uK7E!#3$-E!u7&S49!uZ@!s[&49!uZXG!uZ6F!uZKE!uZ2D!uZ-!#5\/!uZ-F!uZ/F!u7&S4:!uZ&f_!#5\%47Q!yX'Hp+01I!$HZ'!tq%!#W?'a!sj$!yXJg!tW44:!vVXH!vV6G!vVKF!vV2E!vV0!t{7G!vT/G!u5+!u/VI!u/6H!u/KG!u/2F!u/+!x]0!u/-H!u//H!uA+!u/$f]!#;8>4!$$j47Q3;!$%-043Q3p!#:\1!#6PH!yt+Jp+01K!$Nw'!v-%!#]j'_!u%$!ytC!wEMJ!wE6I!wEKH!wE2G!wE-!tSOK!tS6J!tSKI!tS2H!tS&!$1^%!tSLL!tS6K!tS?!t%MM!t%6L!t%<!zy&!s~FO!s~6N!s~6!sp1!$MD02f0O4Q!$M?+!t56PQ22f2!t51O!$M8%2!$M8$!t@1!u8+!t=54!t=ERQ22f4!t=1Q!t=&4!t=1!t/65f1!t/4!$O\$1!yO2SQ22f5!t61R!t6&5!%Q1$!#3R-!t627f3!t6:4!t62VQ22f8!t61U!t6&8f4!t6/!si'5!si2WQ22f9!si1V!si&9f5!si'!w>&!si$7!si2ZQ22f<!si1Y!si&<!%1D$!si%!sZ-[Q22f=!sZ1Z!sZ&=!%,d$O3!v<&!sF']Q22f?O1O3g01]US4;!{1$2!%>R$!y%$10!#5@$\O2Q!#\'$\Q1B!s:%^!xG&!sv+_!t>&Bf!%LP$4<!tA$!#Cy$i2D2H!%U$$Di2E1a!z>$E!t3%!tC&!u?$!t8+[Q!#^l$!s?&]!t=3^!t=&A!%$<$O3Q!u7%4<!u3+Q22fC!se%^!s~+^!s~&CO!$V2$!yM%!th'F1!$V0$F!sh,B!tO+!sh&]!sh&BO1Q4<!si%g01^3S4=fCf!%au/!t@$g01_Zp!$cQ%fCf?f;f7O6p+01bf7!#:i%2\Q2_!vy%`!sh+!wC%3!#98-f0O:!tq$D!w;$f0f1O7i2G1H!s<$G!sB,^!st%ZO7!s@%!$Xs$n20010!s#$12!s/&!sF%i2H2HL!s2$H!sREI4Hin!$YH$I!sTC!#3s$!sL7!%KJ$!sL-:!sLB!#<$%!#;_0!#9M/I!#9M'!#:W0!sK0J!sK$!{x2M!sK%!{o&}!{k2L!xo+L!{k+N!zT3O!s~'!#LX,D!{R1}!t^$!ss+K!yd$!s;$M!st3N!st%!t_%1m!{?-}!tL&!sk&N!sk%f0O2S4>!{:0!{51!t6'!s^&M!s^%Q!$fP&Q4=!$jQ-!{03NfTp!#6z$!#B\$!#U\$!#ti+!#tA$!#UY+!#S#?!#c,$uO2Q2R!$4c,fO1S4?O2!#S?'!#aL8!$jk%4?O2f0!|-%i2J7!%D;%!s7$J!$k7&RO2e!|t5P!|t0L!|t1!w:<O!vZ+OQ!w0%i2K1z!w+$Kf0!#4C$!$n50O1g01a:!~_'O2O6!}y/O!}y%!}t3N!#E;%!}tJ!{~$!sD-211000!s'$!sf&!sF%1!sF~!sF~!sF?Q1Lei2L3Fa!#@d$Li2M3Fa!#H8$M!vV?212Gi2N2_!#6:$Ni2O4Am_S!s4$O!s`+1!s`5!#5Z$P4Am_Z!s4$P!sTEQ4Am_N!s4$Q!sTER4Am_F!s4$R!sTES4Am_!$5i$S!sT?!uh%T3N1!sa%Ti2U2N9!s2$U!#8CDV2N8!s2$V!sREW2N!zy%W!sREX2N!#N$$X!uaEY2N!#NZ$Y!sREZ2N!#O4$Z!sRE[2N!$`w$[!sRE\2N!z&%\!sRE]2N!zI%]!sR=i2^2a!we%^!sR$Ni2_2H!#7c$_!s^'1!s^6`3Hi!#@A$`!#;`$L!s%%f0n!w4'!|O1!#3#1!sF+`Q1NQ1IO1e!s5$!tI%0Q29Q1Hf2f1O3ei2a3Hrd!s@$!#CG$!z^%Ei2b3Ham!s3$bi2c4Himg!s4$ci2d2H!zW%di2e1!s=%ei2f2hb!s2$fo").
Qed.

                                              
  Lemma lmemA_hrec : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) hb g (Mb : word -> option byte) (o : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= H -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng H 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped Mb H 80 -> 0 <= o -> o + Z.of_nat (length bs) <= 80 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs).
  Proof using C.
    intros w hb g Mb o bs HM HC Himg Ham Hmap Ho Hb Hput.
    pose proof Ham as Ham0. unfold amem_rng, SHB, HIGHMEM_LO in Ham0.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(H, 80)] Mb (wbytes Mb (zw (H + o)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros y Hy. cbn [in_franges]. lia_h17. }
    apply (lmemA_agree v w Mb _ [(H, 80)] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| exact (ia_rd_hrec hb g HC Himg Ham)
                                                                                  | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia_h17 | lia_h17 |].
      intros y Hy. apply Hmap. lia_h17.
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow CS IA_CSTK H 80 y Am_C Ham ltac:(unfold IA_CSTK; lia_h17) Hin Hy).
  Qed.

                                                        
  Lemma hctxA_hcrc : forall hb g b d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_done (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_hcrc g b) d).
  Proof using. intros hb g b d HC. destruct g. exact HC. Qed.

                                                       
  Lemma mfah_rec : forall hb g p (M0 Mb : word -> option byte) (o : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 Mb -> 0 <= o -> o + Z.of_nat (length bs) <= 80 -> 0 <= H -> H + 80 <= 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o)) bs).
  Proof using.
    intros hb g p M0 Mb o bs (Hp & HG & HE) Ho Hb HH0 HH1.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia_h17 | lia_h17 |].
    intros Hx. apply A8. left. lia_h17.
  Qed.

                                                             
  Lemma hrepA6_hcst : forall hb g (Mb : word -> option byte) (b : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> 0 <= b < 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 68)) (Z_to_le_bytes 4 b)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 72)) (Z_to_le_bytes 4 1)) H hb
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_done (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_hcrc g b) 1).
  Proof using.
    intros hb g Mb b HC HR Hb.
    destruct HC as (_ & Sx & Sn & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_done gzh_set_hcrc] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes (wbytes Mb (zw (H + 68)) (Z_to_le_bytes 4 b)) (zw (H + 72)) (Z_to_le_bytes 4 1)).
    assert (HA : agree_out [(H + 68, 8)] Mb M').
    { unfold M'. apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
    assert (Hg : forall x, Mb x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, wbytes_grows, Hx).
    assert (DS : forall a n, H <= a -> a + n <= H + 68 -> disj_franges [(H + 68, 8)] a n).
    { intros a n A1 A2 x Hx Hin. cbn [in_franges] in Hin. lia_h17. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 68, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia_h17 | exact Hin]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 68, 8)] Mb M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia_h17) ltac:(lia_h17) Hy). }
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ctext]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ctime]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxfl]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cos]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cext]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxl]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cxm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cnm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Cnmm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ccm]|].
    split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | exact Ccmm]|].
    split.
    { unfold M'. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | lia_h17 | cbn; lia_h17 | lia_h17
                                         | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17]. }
    split; [unfold M'; apply cell_write_same; [lia_h17 | cbn; lia_h17]|].
    cbn [gzh_set_done gzh_set_hcrc gzh_hcrc gzh_done gzh_extra gzh_name gzh_comment].
    repeat match goal with |- (_ <= _ < _) /\ _ => split; [first [assumption | lia_h17]|] end.
                                                                                        
    assert (FC : forall y, in_franges [(H + 68, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia_h17]. }
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ Mb _ _ Bx FC)].
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | exact (DB _ _ Sn) | exact (obuf_shA0_client _ Mb _ _ Bn FC)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ Mb _ _ Bc FC)].
  Qed.

                                                                
  Lemma hc_apart : forall a n b e, 0 < n -> b < e -> (forall x, a <= x < a + n -> ~ (b <= x < e)) ->
    a + n <= b \/ e <= a.
  Proof using.
    intros a n b e Hn Hbe Hx. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
    destruct (Z_le_gt_dec e a) as [L'|L']; [right; exact L'|]. exfalso. apply (Hx (Z.max a b)); lia_h17.
  Qed.

                                                  
  Lemma hcbit : forall x, (x mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr x 9) 1.
  Proof using.
    intros x. change 1 with (Z.ones 1). rewrite Z.land_ones by lia_h17. rewrite Z.shiftr_div_pow2 by lia_h17.
    rewrite (Z.mod_mod_divide x (2 ^ 32) (2 ^ 10)) by (exists (2 ^ 22); reflexivity).
    change (2 ^ 1) with 2. Z.div_mod_to_equations. lia_h17.
  Qed.

  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.

                                                                                                                 
                                                                                           
  Lemma hcrc_tailRh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word)
                             (Mb : word -> option byte) hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXcp v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2 ^ 32) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r <= NI ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHcrcA2.ihc_T2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init) r) R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M' H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g).
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR HM HX RG Hm HF HV G29 H12 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & _ & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (DHF : H + 80 <= FA \/ FA + 672 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia_h17) ltac:(lia_h17)
                    (fun x Hx => proj1 (HD x ltac:(left; lia_h17)))) as X. lia_h17. }
    assert (DHS : H + 80 <= S \/ S + 7176 <= H).
    { exact (hc_apart H 80 S (S + 7176) ltac:(lia_h17) ltac:(lia_h17)
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia_h17))))))). }
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia_h17) Hhal ltac:(lia_h17) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
                                                                                                   
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48.
    assert (G29' : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia_h17; exact G29).
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia_h17).
    assert (WH68 : forall y : word, H + 68 <= bv_unsigned y < H + 76 -> Mb y <> None) by (intros y Hy; apply Hmap; lia_h17).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hfl32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia_h17).
    assert (HH0' : 0 < H) by lia_h17.
    pose proof (ihc_tailh Mb Rb FA S ZP) as W. repeat (feed1 W).
    specialize (W (ir_bits r) (ir_have r) (is_flags s mod 2 ^ 32) H). repeat (feed1 W).
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B20 & B19 & Fr2).
    set (hc := (is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9) in *.
    assert (Hhc : 0 <= hc < 2) by (unfold hc; Z.div_mod_to_equations; lia_h17).
                                                              
    pose proof (lmemA_hrec (mkW s c r) hb g Mb 68 (Z_to_le_bytes 4 hc) HM HC Himg Ham Hmap ltac:(lia_h17)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM2a.
    pose proof (lmemA_hrec (mkW s c r) hb g _ 72 (Z_to_le_bytes 4 1) HM2a HC Himg Ham
                  ltac:(intros y Hy; apply wbytes_grows, Hmap, Hy) ltac:(lia_h17)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1.
    pose proof (hrepA6_hcst hb g Mb hc HC HR Hhc) as HR1.
    replace (gzh_set_done (gzh_set_hcrc g hc) 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) in HR1
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g, hc; rewrite hcbit; reflexivity).
                                                               
    destruct (hcrc_crcR v C RNG FP s c r Rb R2 _ HM1 HX RG Hm HF V23 Fr2 B1 B11 B20 B19 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    split.
    - apply (MFRAMEAH_trans v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) _ (ir_put r) _ _
               (wbytes (wbytes Mb (zw (H + 68)) (Z_to_le_bytes 4 hc)) (zw (H + 72)) (Z_to_le_bytes 4 1)));
        [| exact (MFRAMEAH_of v hb _ _ _ _ _ MF5) | intros x Hx; destruct g; exact Hx].
      apply (mfah_rec hb g _ Mb); [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | lia_h17 | lia_h17].
      apply (mfah_rec hb g _ Mb); [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_refl v (ir_put r) Mb)) | lia_h17
                                  | rewrite length_Z_to_le_bytes'; cbn; lia_h17 | lia_h17 | lia_h17].
    - exact (hrepA6_mframeA v C RNG hb _ (ir_put r) (ir_put r) _ M5 (hctxA_hcrc hb g _ _ HC) HR1 ltac:(lia_h17) ltac:(lia_h17) MF5).
  Qed.
  Lemma hc_whd0 : forall w h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd w h) 0 = w.
  Proof using. intros [[] c r] h E; cbn in E |- *; subst; reflexivity. Qed.

  Lemma hc_noclr : forall g g', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR g g'.
  Proof using. intros g g' E1 E2 E3. split; [| split]; intros X; congruence. Qed.

                                                                                                                  
                                            
  Lemma hcrc_coreAh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word)
                             (Mb : word -> option byte) hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) hb g Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_HCRC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR Hm HM HX HF HV G29 RG Hck Hhd0.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia_h17).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs Mb (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia_h17. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia_h17).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia_h17)) as EF.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    assert (NC : forall g', gzh_extra g' = gzh_extra g -> gzh_name g' = gzh_name g -> gzh_comment g' = gzh_comment g ->
                 forall M', CLRSA hb g g' M') by (intros g' E1 E2 E3 M'; apply CLRSA_noclr, hc_noclr; assumption).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    {                                    
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_skip_h s c r g H HH0 Hf0).
      assert (FL0 : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite EF; exact Hf0).
      pose proof (ihc_nofl Mb Rb FA S (is_flags s mod 2 ^ 32) (ir_bits r) (I0 + ir_next r) (ir_have r)) as W.
      repeat (feed1 W).
      destruct W as (R1 & MS1 & B12 & Fr1).
      destruct (hcrc_tailRh s c r R1 Mb hb g HH0 HC HR HM HX RG Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G29) B12 Rput ltac:(lia_h17))
        as (R2 & M2 & MS2 & HE2 & MF2 & HR2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact MF2|]. split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
                                                                                                   
    assert (MFw : forall x, MFRAMEA v (ir_put r) (ir_put r) Mb (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 x))).
    { intros x. assert (L8 : Z.of_nat (length (Z_to_le_bytes 8 x)) = 8) by reflexivity.
      apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros y Hy; rewrite L8 in Hy; left; lia_h17]. }
                                                   
    destruct (hcrc_nb v C RNG FP s c r Rb Mb (is_flags s mod 2 ^ 32) HM HF HV RG G29 CF32 Hfl
                ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1 & LM1)] & Ep & Eo & Er & Ei & El).
    2: {                                                      
      set (M1 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      pose proof (MFw (I0 + ir_next r1)) as MF1. fold M1 in MF1.
      pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia_h17) ltac:(lia_h17) MF1) as HRm1.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_leave_h s c r g H _ Hf1 EN).
      exists R1, M1, pca_leave. split; [exact MS1|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') M1 -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) M1)
                  by (intros [] K; exact K);
                exact (Eta r1 LM1)|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [apply sbA_refl | exact LR1]. }
      split; [unfold whd; cbn [w_r]; rewrite Ep; exact (MFRAMEAH_of v hb g _ _ _ _ MF1)|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|]. split; [exact HRm1|].
      apply NC; reflexivity. }
    set (M1 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    pose proof (MFw (I0 + ir_next r1)) as MF1. fold M1 in MF1.
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia_h17) ltac:(lia_h17) MF1) as HRm1.
    pose proof HE1 as (HF1 & G15 & G13 & G23 & G14 & G12 & G29a & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F21a & F27a & F24a & F3a & F4a & F1a).
    cbn [w_r] in G15, G13, G23, G14, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)). lia_h17. }
    assert (Hw256 : 0 <= is_wrap s < 256) by lia_h17.
    pose proof (cell_lo Mb (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia_h17)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia_h17).
    pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia_h17).
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia_h17. }
    assert (HM2 : LMEMA v (mkW s c r2) M1).
    { exact (lmemA_next v (mkW s c r) r2 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia_h17)). }
    assert (HX2 : LXA v (mkW s c r2)).
    { exact (LXA_rset v (mkW s c r) r2 HX Ei Er Eo El). }
    assert (OKpost : forall R2 M2,
               ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) R2 M2 ->
               MFRAMEAH v hb g (ir_put r2) (ir_put r2) M1 M2 -> hrepA6 M2 H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g) ->
               harm_postA v (mkW s c r) hb g Mb
                 (HRun tt (whd (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2) H,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.hcrc_g s g)) R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2 HR2. cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split.
      { change (ir_put r2) with (ir_put r1) in MF2 |- *. rewrite Ep in MF2 |- *.
        apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ _ M1);
          [exact (MFRAMEAH_of v hb g _ _ _ _ MF1) | exact MF2 | intros x Hx; exact Hx]. }
      split; [apply is_head_set|]. split; [exact HR2|].
      apply NC; destruct g; reflexivity. }
    assert (Hx15 : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia_h17.
    assert (Hhv1 : 0 <= ir_have r1 < 2 ^ 64) by lia_h17.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    -                                 
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_introl W0)). fold r2.
      pose proof (ihc_chk_off Mb R1 FA S (ir_hold r1) (is_wrap s)) as W. repeat (feed1 W).
      specialize (W (I0 + ir_next r1) (ir_have r1)). repeat (feed1 W).
      destruct W as (R2 & MS2 & B23 & B5 & B17 & Fr2).
      fold M1 in MS2.
      destruct (hcrc_tailRh s c r2 R2 M1 hb g HH0 HC HRm1 HM2 HX2 RG2 Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        repeat split; assumption)
                  ltac:(iaA_keepr; exact G29a) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17))
        as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    -                                          
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_ok_h s c r g H HH0 r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo Mb (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia_h17)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia_h17. }
      rewrite EK in K0.
      assert (Hc16 : 0 <= is_check s mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia_h17).
      pose proof (ia_fs v _ _ 352 _ HM ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ihc_chk_eq Mb R1 FA S (ir_hold r1) (is_wrap s)) as W. repeat (feed1 W).
      specialize (W (is_check s mod 2 ^ 16)). repeat (feed1 W).
      specialize (W (I0 + ir_next r1) (ir_have r1)). repeat (feed1 W).
      destruct W as (R2 & MS2 & B23 & B5 & B17 & Fr2).
      fold M1 in MS2.
      destruct (hcrc_tailRh s c r2 R2 M1 hb g HH0 HC HRm1 HM2 HX2 RG2 Hm
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
                        repeat split; assumption)
                  ltac:(iaA_keepr; exact G29a) ltac:(iaA_keepr; exact G12)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17)
                  ltac:(unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia_h17))
        as (R3 & M3 & MS3 & HE3 & MF3 & HR3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      apply OKpost; [exact HE3 | exact MF3 | exact HR3].
    -                                              
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHcrcM.harm_HCRC_bad_h s c r g H r1 Hf1 EN W1 K1).
      destruct (hcrc_badR v C RNG FP (is_flags s mod 2 ^ 32) s c r r1 R1 Mb HM HX Hm Hck HE1 Ep Eo Er Ei El W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [harm_postA]. rewrite hc_whd0 by (cbn; exact Hhd0). unfold whd. cbn [w_s w_c w_r].
      split; [reflexivity|]. split; [exact HE2|].
      split; [apply same_blocksA_head; split; [reflexivity | split; reflexivity]|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF2)|]. split; [apply is_head_set|].
      split; [exact (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r1) Mb M2 HC HR ltac:(lia_h17) ltac:(lia_h17) MF2)|].
      apply NC; reflexivity.
  Qed.
End HR.

Lemma dispatch_h_HCRC : forall flush s c r g H, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) H, g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_HCRC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

                                                                 
Theorem harm_HCRC_simA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HCRC.
Proof.
  intros v RNG w Rb Mb hb g C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HCRC (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _) & _ & H29).
                                                                                                 
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hcrc_coreAh v C RNG FP s c r Rb Mb hb g HH0 HC HR Hm HM HX HF HV H29 RG
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHcrc3.hc_sr_check s SR) Hhd0).
Qed.
End FXG.

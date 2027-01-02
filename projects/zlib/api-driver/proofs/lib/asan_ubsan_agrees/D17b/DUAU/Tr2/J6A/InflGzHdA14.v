                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                                                  
                                                                                                                   
                                                                                                     
                                                                                                        
                                                                                                                 
                                                                                                                       
                                                                                                                   
                          
                                                                                                                    
                                                     
                                                                                                                
                                                                                                                  
                                                                                            
                                                                                                                                                                                                    
                                                                                                                 
                                                                                                                     
                                                                                                                     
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzHdA14 () := KReplay.lz_vm "##g+I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00C<!t+Z4D17b4DUAU3Tr23J6A9InflCtx6a3LXAK!u,x2iw01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s]+7Numbers7BinNums1Z01C!t~x7is_wrap!tJ@2!sD=8positive!sKI3C!v98not!vR82eq00I!ti?!vo=4landC!zZ{_in!t&y6ir_retC>!{]l;InflGzHdA143FXG2P67wrap_gz!w;9or00!x;G1!{3>e!v<y8is_wbits!{t}mod!u3z4HEAD!t%y3BAD!#6$w5ca_WN!xW<3pow!tFx:live!wR$A!y`}flags!#5P?3!~C}out!{'{r_left!w{=opp!yC|NI!vQ{c_msg!t'y;is_havedict!v8x6bk_okA!#4d|back!#;3yFLAGS!t&y9iset!#6p}:!t-$check!#;119Datatypes4bool!#?-=3eqb!tl~!#:m~;icrc32_ini!#3ry:!t0&updK!w#<list02!tOl6ZIface5wrap8!w}<6shiftr!tdB!#@Q<8eqb_spec!yO<7reflect!#Ac-!#If21K!#B@:2!s@84True!#J_9!sB%0I4!u$&9micromega:ZM!s1';!u=%!v~$!#Ga-!ut80K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!wN%!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_soundK!#N&:1K!#5|@1!t:A=!t:0C!yU<4fi!tS;o!vX9!z6,3!sD@2!xVF8!x'E2!x'I!vM=6option!t^H6!t^E7!#E{=N!t3H7!#3Y75False!|L8!#3Z:!v9E5Psatz!uM8!sO84!uv>3Pol!|YF!sp&2!wV<3nat!sEC1!u|N!~_F6!yZI5!x'F!#Y+88eq_ind_r!sD86!sD%!#Y3<!#Tv+0!sg89!y2$_i!#Y;]4D17b3J6U9I!#W%%15hd_gz!#Rcyw_s!t$|r!t$|c".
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

Section P6.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                  
  Lemma wrap_gz : forall wrap, 0 < wrap < 8 -> Z.land wrap 2 <> 0 -> wrap = 2 \/ wrap = 3 \/ wrap = 6 \/ wrap = 7.
  Proof.
    intros wrap Hw W2.
    assert (E : wrap = 1 \/ wrap = 2 \/ wrap = 3 \/ wrap = 4 \/ wrap = 5 \/ wrap = 6 \/ wrap = 7) by lia_h17.
    destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]]; first [lia_h17 | exfalso; apply W2; reflexivity].
  Qed.

                                        
  Lemma LXA_hgz : forall s c r r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 2 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS) c r').
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflGzHdA14 ()) [] "#'?;p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g001Vg0034S11Q11g004RS12p,1vg005kS13f3f2f1O3O2g007FS14g007aS15g008=S16g008[S17f4O1O2Q15Q!s2%g00:9S18g00:WS19Q!s%$g00;<S1:O1O1O1S1;O1S1<O2!t-$;aS1=g00<:S1>g00<TS1?g00=2Q17f5O1Q18!sm$!se$S1@O2Q16O3O1Q1>Q!sQ%PS1Af!s8$A!t`$3!sA+>lS1Bf4O1Q1Bf5O1O3g00@IQ17f8O1f3f2!s8$AoS1C!s[%!sA&Q1@O3Q!s;48g00BIS1D!t^+E!sM8!u$$!sK,FO1S1G!tf'!sM/D!sM/HO1S1IO3O2O2O2Q14!t$$C!t-09!s_,!v3,JO1S1K!t-/!sM':O!x7$!sr$!sB06O3S1Lg00BnS1MQ1<g00CJS1Nf9O1O2S1O!tR%!tI3!v53!s;$E!s;7G!t^4!uQ+S1P!tb&!uY%!tk+N!tk+!sv+g00DiS1Qf9!yv$FGS1R!t$,!s='GbS1SO3O2S1T!t%&OQ1M!sx+!w1+J!zD'U!w+'!t6,I<S1Vp,1v!v?+W!sp$M!vi'!su&O2!tM'!sT&g00JWS1XQ1@!sI+!x5-g00K4S1Y!t}&O1!un'!tF&LTS1Z!up1!v0+Z!uW&N3S1[!x>&S1\!sH$T!sh+NQS1]f7!sP$OnS1^f7!sO%_!uZ+4Q1\Q1L!v;&P!uO%g00QLQ!u/&!vB+!zF$`O1S1a!xz%bO1S1c!t[&!~O&!u#&b!u\%!zq-!u-%A!t\&QiS1d!vD%O3S1e!xd'MQ1cQ1B!tv$!sw%!s2$!sw&S1f!sO-!un%g00SDS1gf8!sY%MQ!s2%!u/-F!xK'h!sk%i!w/2TaS1j!w/-!ty%jf!|<5g00VCS1k!yx,W_S1l!xl1!sA'Y=S1m!{i2:!|;7:!|;7:!|;4:!|;0pB1000!w,/O!~|;g00ZYS1ng00\9S1oQ1og00]ZS1pQ10g00^:S1qQ1N!t1%6O2g00^WS1rf:!uw$!xc$sO2f:n010!s#$20000g00`8S1t!sW$aZQ1tg00c;S1u!vw%c[S1v!wO-!s%+!#8Q%!s5-DQ1;!wm%!s$7S1wO1Q!s}$Q1vg00e1Q1wQ1<O2!w1$eQS1xQ1?!wo$!~M$yO2Q1mO2S1zO1S1{Q!#5_-{!#5[9{!~>&|!y]$<Q1NQ!se%}O2S1~O!#5Q0{!x83{!x43{!x00{!#5A-20O!#5A7}!#5=0Q1Q!tQ%21Q!#57,21Q!#5-%2!xc'~!u&$}Q!#4p/!#4W3}O!#4S2!~E'}!#4J/Q1YQ2!#4A1Q1Z!tZ&3!#4@423Q!#47+2!uN$22Q!#3o/24Q1|!t+%20!tg'cQ2!wJ$5!sh$!#3=4!~x%!~U5Q1g!}+'M!s2&Q!~>%!u%1j!u%&5!~:/25!xo4k!vr$l!sT$!vB+21Q!}x3Q1nQ!|P$Q!|K$Q!|F%;!|F&Q1rf;Q!|9$;!|91Q1tO2Q!zU+O1S26!yV226!yV226!yV/26!~\DO2f5!~]5!tl%!#>F/;O!#>F<;!#5^'!{j&f;O1O!yj,!sN0!#4y2;!#4y6;!#4y3;!#4y/O!#>39<O1!{t4!s;%!#>%/!s8$!{t&7!sr&!u1'<!y9+!su&!|+@!sV+!t%%!|02!sD&!|42!tO%O!|83!u314!s>2!|8,8Q14Q27!sF']!#7%$^f!w`&O!|K+8!v\,!t%'!{R3!s@&!wZ3<!wZ7<!wZ4<!wZ0!v9'c!u&&O!#=u&!sM$!#=u<!u5$!#=p'Q1!#=m0:!#=m,:!so+!sL-!~;,;!~;-!yE$!~;7!w+-!s80!~;4!y='l!xP1!s<&!#=<2=!ve7=!ve7=!ve4=!ve0S29!#=?=!{X4=O!{X6!s;$!{X0!s8$!{X&:O!{X1=!{X-!sN$!{XB=!{X@=!{X9=!{X7!u304!s>2!{X,;Q14Q2:!sF']!xL%^!x_$3S2<O!{[-;!vv2!{[+29!yn-Z!u;'5!t=+!z_=!t<$!#EQ+2=Q!zb2;!zb-;!sr+S2>Q!ze7!#3g+!s2$!ze:!v9,!s80!ze7!s?$l!w]1!s<&!ze3>O!ze6!s;$E!s;7!ze0!s8$!#9E?!u:'!#9B/!#;E8!ss$!#;E%>!#;E$>!#;E?S2?O1S2@!#:5-2@!#:182@!#Bt$2A!{K+Q!se%BO2S2CO!#:7/2@!#<D2@!#<D2@!#<D/@!}d0DO!}P72B!#Bt4!tQ%E!#Bt/E!}L+F!ze&CQ1M!se$!}<?2BO!}8:2B!#Bt4EO!#Bt3!tZ%G!#Bt5G!}0/H!ta$FQ!|r1HQ2A!t|&D!tg'cQ2GO!#Bt$G!|[6!|C%!{x:!#4/+!s2$!#Bt9!u%%I!#Bt/I!#Bt6EQ1l!sT$!vB+2E!#BtI?!zU-?!zU%?!#BtCJ!yV3J!yV3J!yV0J!#BtF0Q1!#8:3?O!#8:5!s;$!#8:/!s8$S!#>J&!#87,?!#87,!sK$!#87A?!#87??!#873!t|1@!t|7@!t|4@!t|;@!t|-@!t|F@!t|@@!t|,!sa$YQ1QfA!#:36AO!#:38!s>$!|%,K!s^1!ss$!uQ2A!uQ+!s:']!w>%^!v[$3S2LO!|e-K!sL'7!tR+O!{l2!s@&!#7h2!s;$E!s;7!#7h/!s8$!#C68A!#;U,!sM$!#;U<!u8$!#;U,M!sD$!#;U,?!#;U,?!sr+S2N!sO-!~[,!xU,!s2$!#;U9!w[,!s80!#;U6!s?$l!uH'!wR0!#;U2B!vk7B!vk7B!vk4BO!#;Um!ss$!#3~%B!#3~$B!#;UAOO1S2P!#;U/P!#;U9P!#;U%Q!#;U,!se$RO2S2SO!zB'!sT+!#4}0P!#4}2P!#4}/P!#;U/!#dc&!#;U1R!#;U5!tQ$U!#;U/U!#;U'V!sn%2SQ1M!se$!#;U?RO!#;U:R!#;U4UO!#;U4!tZ$W!#;U5W!~R/X!ta$VQ!}n1XQ2Q!t|&T!tg'cQ2WO!#;U$W!#;U6!|C$!{x:A!{x-A!{x;!u%&Y!#;U/Y!#;U6UQ1l!sT$!vB+2U!#;UIC!zU-C!zU%C!#;UCZ!yV3Z!yV3Z!yV0Z!#;UE!s>%f0!wb0!|F,!#9Z0!s;$!#7//!s8$!#9Z6B!#9Z,!sK$!#9ZAC!#9Z?C!#9Z6D!#9Z6DO!#9Z8!s>$!z-,[!s^1!ss$!uQ2DO!#9Z4!u@$^!uS$3O!zg-[!x]+!tO+!yn3!s@&!#5j2!s;$E!s;7!#5j/!s8$!#9W8D!#9W,!sM$!#9W<!u5$!#Ug;B!#9T,BO!#Ug?C!|W-!{1$!#9Q7!wR,!s80!#9Q6!s?$l!uB'!wI0!#9Q2E!ve7E!ve7E!ve4E!ve0S2\!#9T;!yx$E!yx7EO!yx9!s>$!yx,]!yx3!sF$!yx0!s8$!yx2!vl$^!w#$3S2^O!y{-]!u>2!#T/+\!y#0E!y#-!sO$!y#=!t<$!#?X,_!y&3C!y&-C!sr+S2`!y,8D!y,-!x&$!y,8!v_,!s80!y,7!s?$l!uH'!vV0!y,3FO!y,6!s;$E!s;7!y,0!s8$!#6%=!u8'!#?VE!sq$!#8#%F!#8#$F!#?VAaO1S2b!#?V/b!#?V9b!#?V%c!#6g'Q!se%dO2S2e!yD+!sT+!#8~0b!#8~2b!#8~/b!|&0fO!~Z+!#=M-d!#?V5!tQ$g!#?V/g!#?V'h!zc&eQ1M!se$!#?V?dO!#?V:d!#?V4gO!#?V4!tZ$i!#?V5i!}T/j!ta$hQ!|p1jQ2c!t|&f!tg'cQ2iO!#?V$i!#?V6!|A$!{v:E!{v-E!{v;!u%&k!#?V/k!#?V6gQ1l!sT$!vB+2g!#?VIG!zU-G!zU%G!#?VCl!yV3l!yV3l!yV0l!#T,IYQ1QfG!#6Z6HO!#6Z8!s>$!x+,m!s^1Q!sF%!#6Z/!s8$!#6Z1!}R$^fF!#=T2m!v[+!tO+!wl3!s@&!#3f2!s;$E!s;7!#3f/!s8$!#=T8H!#7S,!sM$!#7S<!u5$!#=T;F!#7P,FO!#=T?G!zU-!y/$!#7M7!wR,!s80!#7M6!s?$l!uB'!wI0!#7M2I!ve7I!ve7I!ve4I!ve0S2n!#7P<!sY%Z!sY%!yg6!s>$!yg,o!yg3!sF$!yg0!s8$!yg2!v[$^!vn$3S2pO!yj-o!u,2!#=C+n!xn0I!xn-!sO$!xn=!t<$!#=C,q!xq3G!xq-G!sr+S2r!xt8H!xt-!wq$!xt8!v_,!s80!xt7!s?$l!uH'!vV0!xt3JO!xt6!s;$E!s;7!xt0!s8$!#3n;!u6'!#=AE!so$!#5j%J!#5j$J!#=AAsO1S2t!#=A/t!#=A9t!#=A%u!#=A,!se$vO2S2wO!#=A0t!#6i2t!#6i2t!#6i/t!{o0xO!~G+!#;8-v!#=A5!tQ$y!#=A/y!#=A'z!za&wQ1M!se$!#=A?vO!#=A:v!#=A4yO!#=A4!tZ${!#=A5{!}R/|!ta$zQ!|n1|Q2u!t|&x!tg'cQ2{O!#=A${!#=A6!|?$!{t:I!{t-I!{t;!u%&}!#=A/}!#=A6yQ1l!sT$!vB+2y!#=AIK!zU-K!zU%K!#=AC~!yV3~!yV3~!yV0~!#=AI!#6I,KO!#6I8!s>$!wu+30!vR1Q!sF%!#6I/!s8$!#6I1!w:$^!wM$!#=2-30!vL+!tO+!w]3!s@&!#3U2K!#3U6K!#3U3KO!#=2;K!#7B,!sM$!#7B<JO!#=2>J!#7?,JO!#=2?K!zF-K!zF;fLO!#7<2!s8$!#7<6!s?$lfL!#7<0!s<$!#7<2M!ve7M!ve7M!ve4MO!#7<C!vJ'K!vJ0S31!vM3!w>,B!w>-S3!vP9L!vP-L!vP<M!vP4M!vP;!s?$lfM!vP1M!vP7N!vP7N!vP7N!vP4N!vP>!u4'!#:dE!sm$!#35%N!#35$N!#:d@33O1S34!#:d-34!#:d834!#:d$35!#:d+!se%6O2S37O!#:d/34!v'234!v#234!u{/34!#:d-38O!xO+!#3h,36!#:d4!tQ%9!#3]-39!#:d&3!$0T%37Q1M!se$!#:d>36O!#:d936!#:d339O!#:d3!tZ%;!#5q43;!#5m-<!ta$!$08,!{?$^!{R$!#5G/<Q35!u7&8!tz'cQ3;O!{x$3;!#445!|P%!|,:M!|,-M!|,;!u<&=!|1/3=!|,639Q1l!sT$!vU+39!#:wIO!zh-O!zh%O!#:wB3>!yi3>!yi3>!yi0>!#:wI!tx%A!v1%!#7_;N!#48,!|w$!#7_<O!w--O!w-;fPO!#452!s8$!#456!s?$lfP!#450!s<$!#452QO!#455!s;$E!s;7!#45/!s8$!#45>!v,-O!v,-O!v,+S3?!v08P!v0-P!v0<Q!v04Q!v0;!s?$lfQ!v01Q!v07R!v07R!v07R!v04R!v0<!u2'!#7=E!sk$!{S&R!{S%R!#7=A@O1S3A!#7=/A!#7=9A!#7=%B!#7=,!se$CO2S3DO!#7=0A!|R3A!|R3A!|R0A!#7=/EO!#7=7C!#7=5!tQ$F!#7=/F!#7='G!sn%3DQ1M!se$!#7=?CO!#7=:C!#7=4FO!#7=4!tZ$H!#7=5H!#7=-I!ta$G!s^']!{=%^!{P$!#7=/IQ3B!u7&E!tz'cQ3HO!#7=$H!#DK>!sz$!#3j/!|@:Q!|@-Q!|@;!uQ&J!#7R/J!#7R6FQ1l!sT$!vj+3F!#7RIS!z}-S!z}%S!#7RCK!y~3K!y~3K!y~0K!#7RI!#40,Q!#40,!v@$!#77<S!vk-S!vk;fTO!#4,2!s8$!#4,6!s?$lfT!#4,0!s<$!#4,2UO!#4,5!s;$E!s;7!#4,/!s8$!#4,<!u]3T!u]-T!u]<U!u]4U!u];!s?$lfU!u]1U!u]7V!u]7V!u]7V!u]4V!u]:!u0'!#6bE!si$!zc&V!zc%V!#6bALO1S3M!#6b/M!#6b9M!#6b%N!#6b,!se$OO2S3PO!#6b0M!{b3M!{b3M!{b0M!#6b/QO!#6b7O!#6b5!tQ$R!#6b/R!#6b'S!sn%3PQ1M!se$!#6b?OO!#6b:O!#6b4RO!#6b4!tZ$T!#6b5T!#6b-U!ta$S!s^']!}D%^!}W$!#6b/UQ3N!u7&Q!tz'cQ3TO!#6b$T!#6b>!sz$!#CN;S!#3=,!sP$!#3=<U!|^-U!|^;!uq&V!#7&/V!#7&6RQ1l!sT$!w2+3R!#7&IW!{E-W!{E%W!#7&CW!zF3W!zF3W!zF0W!#7&O!vE,V!vE-V!vE;fXO!#3}2!s8$!#3}6!s?$lfX!#3}0!s<$!#3}2YO!#3}5!s;$E!s;7!#3}/!s8$!#3}=!tv'Y!u04Y!u0;!s?$lfY!u01Y!u07Z!u07Z!u07Z!u04Z!u08!u-'!#6,E!sg$!yf&Z!yf%Z!#6,AXO1S3Y!#6,/Y!#6,9!$;6$S3Z!#6,,!se$[O2S3\O!#6,0Y!ze3Y!ze3Y!ze0Y!#6,/]O!#6,7[!#6,5!tQ$^!#6,/^!#6,'_!sn%3\Q1M!se$!#6,?[O!#6,:[!#6,4^O!#6,4!tZ$`!#6,5`!#6,-a!ta$_!s^']!~f%^fW!#6,2aQ3Z!u7&]!tz'cQ3`O!#6,$`!#6,>!sz$!#6,;W!#6,,!sP$!#6,<Y!~f-!{Y$!#6,8!uq$b!#6,/b!#6,6^Q1l!sT$!w2+3^!#6,I[!{E-[!{E%[!#6,Cc!zF3c!zF3c!zF0c!#6,I!#3P,!tf&3!s82!#3P6\O1Q1lf\!#3P0!s<$!#3P2]O!#3P5!s;$E!s;7!#3P/!s8$!#3P8!tU$!sF$lf]!tU1]!tU7^!tU7^!tU7^!tU4^!tU6!yO'!#4}E^!x^-^!x^%^!#4}AdO1S3e!#4}/e!#4}9e!#4}%f!#4},!se$gO2S3!{K&C!sT-!y]1e!y]3e!y]0e!#4}/iO!#4}7g!#4}5!tQ$j!#4}/j!#4}'k!sn%3hQ1M!se$!#4}?gO!#4}:g!#4}4jO!#4}4!tZ$l!#4}5l!#4}-m!ta$k!s^']!{d%^f[!#4}2mQ3!$9%%3i!tz'cQ3lO!#4}$l!#4}>!sz$!#4};[!#4},!sP$!#4}<]!#4},!{W$!#4}8!uq$n!#4}/n!#4}6jQ1l!sT$!w2+3j!#4}I_!{E-_!{E%_!#4}Co!zF3o!zF3o!zF0o!#4}I!~u$!t`$lf_!~u1`!~u7a!~u7a!~u7a!~u4a!~u6g00f1Q1N!sC%!%4C$fSS3p!s]'!s@+3!v]&!sO'O2!s7&b!vn+pQ!s^/c!s^+!#4$Df1Q1rfe!wT$S3qfe!#3vArO1S3s!#3v/s!#3v9s!#3v%t!#3v,!se$uO2S3vO!#3v0s!xV3s!xV3s!xV0s!#3v/wO!#3v7u!#3v5!tQ$x!#3v/x!#3v'!u_$4Q3vQ1M!se$!#3v?uO!#3v:u!#3v4xO!#3v4!tZ$z!#3v5z!#3v-{!ta$y!s^']!xg%^fb!sE%|O!#3y,{Q3t!u:&w!t}'cQ3zO!#3y$z!#3y>!s}$!#zd,}Q1!#3|0b!#3|,!sS$!#jK%~!sO-!#4#+d!#4#,dO!#4#&S4!$&,1j!u}%4!#?9/4!#?563xQ1l!sT$!w>+3x!#4&Bf2Q1rff!{G%42ff!#3xB43!zH243!zH243!zH/43!#3xF!%Nw%Q1N!v&%6O3S44g00g6S4!%5+6eO!%5+2!s8$!v3,S46!x+-!sE&!s}$7!}#'!ui$8!w<%9!t+5!#4|2!s;$E!s;7G!tV4!}2,4:!}281s!}23m!$/Z/m!}&'4;O2S4<Q14Q48!u0$s!},&S4=O2S4>!}38!uS%?!su'!$^^1!sC$@!t-%AO2S4BO2S4!tm%YQ1m!}B4!v]-D!u>1!sA&!}E+4E!ty$;Q!}/04EQ4!%7D%4:Q!|C,!sd$!|C&!sp&!}7+S4F!s,%GQ14Q!|}%!|Z%!|24!tm+!s82!x}/H!sZ$k!vy$l!tE%S4I!w6-mO3S4J!xL0f!xv7f!xv7f!xv4f!xv2K!{c%S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2g00gQS4TQ49Q4:f\O3Q45Q4CQ4S!s/$>Q4BQ4TQ4<Q4=g00gkS4Ug00hGS4VQ1xg00hcS4WO1g00iOS4XQ!s3'oS4YQ1?!s3$jMS4Z!s3+kS4[g00kOS4\!s;'l:S4]g00lYS4^Q4^g00m9S4_g00mYS4`Q!sQ&Q4]Q!sG$Q!sB$n=S4a!%J#$nhS4b!v4$<O2S4cg00oKS4dQ!s<&!zL$eO4g0102S4fO7Q!s}9Q!sx$Q4eQ!sc,UO2O4Q4fO7O7g010R!s_,_O2S4gg0114f0f2g011fQ1pg012@S4h!#5|%!s6$`f0f2O2Q4hO3dg013L!t'$6f1O3O4S4ii204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q4=f0i237__arith!s<$3i247liafas!sM%4!y[&!$iT5e!#BR-!$iT3!sD$!{=%jQ4BfQQ1Wg013kS4kQ1WQ4Af0O3i251WpB0125f0!~1&!t30f!t3@f!t3'!s_5g!s_@!sD$O3Q4Bf0!s_2i!s_@j!s_'UQ4V!sI$?Q1x!zv$Q!z~+14ES4l!yp$14cS4mQ1?f!|p$nf1Q!{@&O4Q!{=+15AS4o!yf9!y}>g015eS4p!tS$!%_=%2S4qg016HS4r!z?'6O2S4s!zB&g016oS4tQ4^O1Q!tDV!s|'8!t?+u!{S$q!t/&Q!t&&g017QS4v!t/V!uH%:O2S4wQ4rQ!u3+S4xQ4[!sxV!tq%e!tq+!sS@wQ4rg0185S4y!ug-@O2S4zg018XS4{Q1`O!}1$!~8&O7O8O8Q4gQ4i!}9%!},%!||%i264__x1!{R$6i274__x2!s4$7!y]'>Q1?f!#:b&|!zU-f!#H7-f2!#J9'!#<'&f2Q!#;q$!#@M&!s++126!s+$7f0Q1NfmO1!{:+f8f3O4!~T'8;!~T&_de!#36$8i292_H!tq$9i2:2W!u3%:f1f0O2n20!#Be&12!s/&i2;1!sW%;f0O1!sI-!sH%11000O4Q45!#=Z'4R!|Y'!|S1!|4'!|2-96S4}!zl_!%Zg'9!%[,0DQ1aO1O1S4~!%Zv350O2Q!|X,8!s`4!s+$!s_%S5!sb22!#8G+6!y/;!#3p%50Q52O3g019ZS53!x/%f!sP%3!#70$!vR'eS5!va$4GQ4QQ1CQ!#@~'!#@g$!#>2+Q!#?I$!$Kn/!s8$!#C>$55!s=']!#Q$$^fcO1O3S5!#QZ$4FO2S57!#BC/fO!z_&58!#BC2!sA$!#BC'59!#BC%!ss&!sS%59!#?d1!$Li'4K!#BR/f!#BR,!sO$!#BR+5:!s,%;fIQ58Q4!#Ze'Zfg!sy&!ti3g!ti1!#F%$!%I2']!#IG$^fd!sE%=!u#/<!u#,g!u#0!#B9-!s@$!#Bc2!s;$E!s;7!#Bc/!s8$I!#Pz/!u{'g!u{-g!u{2>O2!#</$<1F!}%$<f0O1S5?!w0-!xz1f!xz4f!xz-@Q!un&5:O2S5A!uv-!sm1g!sm4g!sm-B!vs,!z$$^fe!vs%C!u,%DQ5>!yg0h!wy:h!wy1!#I%&5C!wc/E!ve,h!wc<h!wc7h!wc7h!wc4h!wc=h!wc-h!wc2!#J4$5G!#zC$5!}M4h!vb4hO!$V=4!we$^!{q$3O!#UA0Zfi!v>1H!t13i!t14i!t16!x%$^!z#$3S5I!#9],Q1Zfj!wb:j!tJ1J!wb'I!wb/J!vd,!sn'O2S5!%@W1!sC&!we3j!we7j!we4j!we=j!we-j!we-S5L!s/'M!$GZ+Zfk!uJ1N!vn3l!vn4l!vn6!t8$^!tK$3S5OO2Q4T!t2,m!vn:m!tJ1P!vn'O!tv%Q!vq'P!up,m!vq-R!vq3m!vq7m!vq7m!vq4m!vq0S5S!vt0m!vt-m!vt+S5TO2S5UO2S5V!uj%5QQ5V!s/$RQ5UQ45Q5SQ5Tfd!#G`,uQ4Wg01:7S5!s-$cS5X!#FT$;LS5Y!s1%<5!sR$!v<&2S5Zg01<VS5[!sF%=?S5\g01=^S5]!sH%^O3Q!sE$Q5]O2S5_O3g01>=S5`O2!#?O&O3!#?Q+mQ1?f!sa$a!#?V&!#G?Xw!#>i,!u$'!#F8&5b!#G?&!#F@Vg01>i!t2$!#Eh$zQ4{!#@E$3S5cO2Q4dQ4w!#F]Ig01?LS5dQ5c!#F='S5e!#F<<!#F4$!uM$>Q1?f0!zm,!y5+f!y0%f!y''!#EZ-f0Q1ZfoO1f3O2!#@b,8O4O3O3O3!#E<$!#:f%!#E601!#E6+!#E1+S5fQ5F!{~'H!z},i!{~-g!{~3i!{~7i!{~7i!{~4iO!#3q;i!{{-iO!#3q-hQ5Mf0Q!#5K$5N!st,k!tu&S5i!#6p/l!#3$9l!#3$0jQ!#@O1!tE$^!tX$!#tn-5j!tA,!t%'O!#;g3l!v57l!v57l!v54l!v5=l!v5-l!v5-!v;'kf0!#5%/n!v2+l!#3'$p-0!sA$!#31%Q5WQ5XQ1?Q!~z$Q5Z!~D'\!s%']!#HH&mO2S5nO3S5oQ5_O3Q5`O2S5p!spL!s%+mO1S5q!s|%r!#IQ%2O3S5sQ5n!t#+t!t#4oQ!#46$!sE$u!tFCrO2!#4c+q!s3%!s`$v!s`'!u15s!t0/w!sE'!tX+!tB+v!s/Fu!se4w!tG4!sS>p!#6T+O3S5x!~3%!s$A!#6}+lQ1?!#OV&f!s632Q4nO4!#X{+!#7?;!#Vf\HO2S5yQ4rQ4z!#6@'!suV!sj&!#8M$E!#8H'!sreG!sr-!s[LI!#bT,!#8/$zQ!#[<B!#YPVsQ5dQ5y!toK5dQ4!#9l+!t`C!#;{-!vd:x!s@:g01@3S5{!sB7f4O6!sw<[!tX<!wBFs!uQ-!so:zQ5e!w['O8!#[{8S5|!#<h-!#[n$i2=4__p!#Y}$=!#5t,!#7H%f!#7m1f!#7h1f!#7c-f!#7^35Q16!#\X$5f2!&4%$!#FX%f2!#>--!st'!&03'!&'Z%4!s>,!sS,!s8$4!#9o5f!$pf1f!$pe1f!$pd-f4!#9[6f!sy$5f!&0f2!#^B1!#^H1!s+$=S5}!$Ix%!#9u$Zfq!#<Q-!#<N2n!#<N$n!#<N+7!sW%!s^$fhflf3O6S5~!#@k-!#@cRQ5L!#=12k!#=16k!#=16k!#=13k!#=1<k!#=1,k!#=1'Q!#=%$!#Ih0n!sQ-n!sQ,!#LE-oO!#@C8o!vp/S60!vs3l!vs%l!vs'S61!si&6!%%X,!t+'O2S6!#@I3o!v>7o!v>7o!v>4o!v>0S63!un0o!un-o!un+S64O2S65O2S66!u}%61Q66!s/$2Q65Q45Q63Q64fff0!#F\/<!x}%!#F\G67n2!#d\$0102!s/$!s'$!#e2/!sFVQ45Q3}Q4Pg01@WS68!v%$A!#a4$!#IS,!$+q'i2>1z!s|$>fE!$,8%f^O6!so$~Q4OQ!sj&B!sj+!}S'0!}S%0!#J,'!sk$A!$,P%f]!sk%40Q4Nf=!s1$HQ4Mf9!s1$IQ4LQ4!#b~&50!#f>,!#eM&!#eC&S69!s/':O3S6;!tQ'6Q1l!#a~$S6<!s8$!s5$!sq$!&B~'!&Br%S6=O1S6>!#3E+!tI1!tC$!t7,?O3S6@!zh$!t$56=!sK%A!ss-6;g01A5S6B!s{'?Q1?p-0f0Q53g01AQS6C!s6%!s-'53!s1+4VQ53Q53i2?1pn0112?0003!xO&!s#$S6DQ53!sB/12?!s'$0!sq$!sB>!s?$>0003!zN%!sA%i2@1e!w|$@Q4UQ6:f0O6!t{%B6S6E!w,0g!w,%F!v'&gO1Q!vk%f0!#OW%;i2A1E!sv$AQ6@Q!v$9Q!u<,!t_4!tZ-?!tZ&Q!tU%!tF1A!tF1!tA%O4Q4IeQ4Jf]!}>%O4!s$'S6G!s1'!#3e&!$;v93q!$;T26HO1S6I!$1^-6!%~d4!s>+6O3S6J!t{$<Q1NQ!se%KO2S6!%lR+!sT+!#5-/6I!#5&16I!#4~-6I!#4z/M!tH&4!#7:/6K!#7N+!uS%Q!tQ&N!#]r-6N!#fM&6O!sn%6LQ1M!se$!$;T>6KO!#|#96K!$;T36NO!$;T3!tZ%P!#9C46P!#9?-Q!ta$O!$1506QQ6J!t|&M!tg'cQ6P!#7l$6P!$;>5!$1#?!t\&!%sQ&!tV%R!xJ4k!vM$l!sT$!uu+6N!$:3=42!$9i46S!x]3S!x]3S!x]0S!$9iEei2B2H!#7e$B!$&=$=Q44O1Q!$9f'!$98$!$8~+!$'>%S6TO!y^$UQ!$8':N!$6-+6VQ4;!wA&T!sp$!sC&!$7j$6WO2S6X!yI&4jO2S6YO2S6ZQ4S!#<2%U!$2_,!s>$!s/$XQ6Y!xM'VQ55O2Q6W!tU3!#t@'6[!tU+!uD+!#sM%M!sO+!ta&\O2fR!s~$[Q5@O2!sx0!#rF&S6]Q5B!t>3!#no'!t;4h!t;-h!t;+!%0i-N!#]6'!}:/!#g\$!#h&/!s8$!#h&$!#XY/!#UY1^!#VG,_O3!#Ud%!#ci5!#c_E!#|I9xO6!#PECx!sH+!#N,93O6!$%S>!z`$!#LS$!#LE'>!#?q%6O3Q!#{V&Q4|f3!#IN9=f!%wU3m!wp<m!wp-m!wp-!s6&!$%Q-!#IA-i2C2W!#BC$C!$%<<!#Bc+Q6\Q4T!y}$]!tS5g!tS-g!tS+f0!#D^%5!$%y3!#CM'fQ!$%{3!#~Q457Q!#{i$?Q!#wt$!#vz$5Gf0Q!#dl'5gQ!#c'35i!#J#%PQ!#_p;p!#[I6!s8;w!sAOt!#\]3!t$5!#]2=pQ!#\lQ!#So6!zH%Q5}Q!#O7a!#I>{!#@AJfe!#@@3^O1S6_!#@@/_!#@@9_!#5]%`!#@@,!se$aO2S6!#Oo$!#:?+_!#:a2_!#:a2_!#:a/_!#@@/!%mz%!#9]16a!#@@5!tQ$d!#@@/d!#@@'e!sn%6bQ1M!se$!#@@?aO!#@@:a!#@@4d!#@@5!tZ$f!#@@5f!#@@-g!ta$e!#@@1gQ6`!t|&c!tg'cQ6fO!#@@$f!#@@T!t\$h!#@@/h!#@@6dQ1l!sT$!uu+6d!#@@<ff!#@?5i!x\3i!x\3i!x\0i!#@?F!#@9+i2D1bi2E1ri2F1nn10212D12E!{o%12@1112F!}N$Di2G2r!#9H$Gi2H3X1!|P%Hi2I2X!}g%I!}gCi2J2X!~A%J!sR+1!sR;K2X!#3,$K!sREL2X!#3_$L!sREM2X5!s2$M!sREN2X4!s2$N!sR'1!sR<O2X!#9M$O!s~EP3X2b!s3$Pi2Q3X2a!s3$Q!#5IC!tTDR2X!#cD$R!sR=Q!#5#9g01BUS6!&td%mO2S6kO1S6l!#4y/l!#4y9!$lA$S6m!#4y,!se$nO2S6oO!#4y0!%x326!%x326!%x3/6!%x3-S6p!#4y8n!#4y5!tQ$q!#4y/q!#4y'r!~{&oQ1M!se$!#4y?n!#4y;n!#4y4q!#4y5!tZ$s!#4y5s!#4y-t!ta$r!s^']f6O1Q1^f6O!#yq06tQ6m!u7&pQ!#54+s!#54%s!#545!sz&A!sz%!$oa;6!#`%'!s2$!#bq&14Q!&{@0Q1j!uL&u!#5i/u!#5i6qQ1l!sT$!ve+6q!#5i76j!&fX$!z@$vO1S6w!yD3w!yD3w!yD0w!#5aFQ!{m7g01CgS6xQ13Q6kf8f!{:$yO1S6zO1S6!&xT/6!&xT96!&xT%6!&xT,!se%}O2S6!&xT16!&xT26!&xT26!&xT/6!&xT/7!&xT86!&xT5!tQ$7!#Lw/7!$>V'7!xO&6~!{r$!&xTA6!&xT;6!&xT47!&xT5!tZ%!&xT57!&xT-7!uN$7!$7e+g01EAQ!wV$75!{}$Q75!{~274Q6!&xs%7!%I=,7!#o2$!t/$!{~<!st$!|#=!sE$S76!sp&6!|#/!sL%!u1%Q1gg01F[!tx$O1S77O2Q1MQ77!$xi9!v,%8!|S/78!|S671!|S$!&yX-7!$vG4Q!z~&vf9f7O3!tQ%9!y|279!y|279!y|/79!|RI2p,1vQ6yO2ei2S2WgpB212Si2T2ErpB012Ti2U2Ei!s2$Ui2V2W!#J%$Vi2W2Hw!s2$Wi2X2HX!s2$Xi2Y2r'!s2$Y!s+$Ei2Z1c!s1$Zi2[1s!s1$[o").
Qed.

                                       
  Lemma gz_c1 : forall d : list byte, d = Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd 0 (map (fun b : byte => bv_unsigned b) d)
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 35615; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (Z.shiftr 35615 8)].
  Proof. intros d ->. unfold icrc32_init. f_equal; vm_compute; reflexivity. Qed.

                        
  Lemma hd_gzP : forall s c r r1 (Rb : bvmap 5 word) (Mb : word -> option byte) R1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 2 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 = 35615 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP.
    intros s c r r1 Rb Mb R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    assert (Hput : 0 <= ir_put r <= NO) by lia_h17.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    assert (L4 : forall z, Z.of_nat (length (Z_to_le_bytes 4 z)) = 4) by (intros z; reflexivity).
    assert (L8 : forall z, Z.of_nat (length (Z_to_le_bytes 8 z)) = 8) by (intros z; reflexivity).
                                                             
    pose proof (ihd_t0_gz Mb R1 (is_wrap s) (ir_hold r1)) as W. repeat (feed1 W).
    destruct W as (R2 & MS2 & FR2).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_wbits s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    assert (Hwb : 0 <= is_wbits s < 2 ^ 31) by lia_h17.
    pose proof (ia_fs v _ _ 40 _ HM ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    assert (W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
                                                        
    assert (G1W : exists R3 M2, mstepsF s6a_segs RNG (mkst R2 (zw ihd_G) Mb s6a_rom) (mkst R3 (zw ihd_CRC) M2 s6a_rom)
       /\ getr R3 1 = zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21fc))
       /\ getr R3 10 = zw 0 /\ getr R3 11 = zw 0 /\ getr R3 12 = zw 0
       /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R3 q = getr R2 q)
       /\ LMEMA v (mkW (if is_wbits s =? 0 then iset_wbits s 15 else s) c r) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) Mb M2 /\ ck_tabs_shz0 M2).
    { destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      - pose proof (ihd_g1_w0 Mb R2 FA S (is_wbits s)) as W. repeat (feed1 W).
        destruct W as (R3 & MS3 & D1 & D10 & D11 & D12 & FR3).
        pose proof (lmemA_upd_wbitsA v C (mkW s c r) Mb 15 HM Hput) as K1. cbn [wset_s w_s] in K1.
        exists R3. eexists. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|].
        split; [exact FR3|]. split; [exact K1|].
        split; [apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]|].
        exact (ck_tabs_w v C Mb (S + 68) (Z_to_le_bytes 4 15) T ltac:(lia_h17) ltac:(rewrite L4; lia_h17)
                 ltac:(intros x Hx; rewrite L4 in Hx; right; right; right; lia_h17)).
      - pose proof (ihd_g1_wn Mb R2 FA S (is_wbits s)) as W. repeat (feed1 W).
        destruct W as (R3 & MS3 & D1 & D10 & D11 & D12 & FR3).
        exists R3, Mb. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|].
        split; [exact FR3|]. split; [exact HM|]. split; [apply MFRAMEA_refl | exact T]. }
    destruct G1W as (R3 & M2 & MS3 & D1 & D10 & D11 & D12 & FR3 & HM2 & MF2 & T2).
    set (s1 := if is_wbits s =? 0 then iset_wbits s 15 else s) in HM2.
                             
    destruct (gz_crcnull_callA v C RNG FP (mkW s1 c r) R3 M2
                (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21fc)) HM2 Hput
                ltac:(apply ret_ok_even; reflexivity) D1 ltac:(iaA_keepr; exact F2) D11)
      as (R4 & M3 & MS4 & E10 & E2 & FR4 & HM3 & MF3 & T3f).
    pose proof (T3f T2) as T3.
                                                                        
    pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
    pose proof (ia_fs v _ _ 160 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C160.
    pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_N _ _ _ HM3) as MN3. unfold mapped, IA_NFR in MN3.
    assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None) by (intros y Hy; apply MS3'; lia_h17).
    assert (WN3 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M3 y <> None) by (intros y Hy; apply MN3; lia_h17).
    pose proof (ihd_g2 M3 R4 FA S NF 0) as W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W.
    destruct W as (R5 & MS5 & H1 & H10 & H11 & H12 & H19 & FR5).
    pose proof (lmemA_upd_check v (mkW s1 c r) M3 icrc32_init C HM3 Hput) as K1. cbn [wset_s w_s] in K1.
    pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 31) K1 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput) as K2.
    pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 139) K2 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput) as K3.
    set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 icrc32_init)) (zw (NF + 32))
                              (Z_to_le_bytes 1 31)) (zw (NF + 33)) (Z_to_le_bytes 1 139)) in K3.
    assert (T4 : ck_tabs_shz0 M4).
    { unfold M4.
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [exact T3 | lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; lia_h17]. }
    assert (Hrdn : rdn s6a_segs M4 (zw (NF + 32)) 2 = Some (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139)).
    { apply rdn2_cellsA; [lia_h17 | lia_h17 | |].
      - unfold M4. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | lia_h17 | cbn; lia_h17 | lia_h17 | cbn; lia_h17
                                           | left; cbn; lia_h17].
      - unfold M4. replace (NF + 32 + 1) with (NF + 33) by lia_h17. apply cell_write_same; [lia_h17 | cbn; lia_h17]. }
    destruct (gz_crc_callA v C RNG FP (mkW (iset_check s1 icrc32_init) c r) R5 M4
                (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139)
                (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2244)) 0 T4 K3 Hput
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia_h17) ltac:(cbn; lia_h17) Hrdn H1
                ltac:(iaA_keepr; exact F2) H10 H11 H12)
      as (R6 & M5 & MS6 & A10 & A2 & FR6 & HM5 & MF5 & T5).
    rewrite (gz_c1 _ eq_refl) in A10.
    set (c1 := icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) in A10.
    assert (Hc1 : 0 <= c1 < 2 ^ 64).
    { unfold c1. apply InflateInvRun.icrc32_upd_range. vm_compute. repeat constructor; discriminate. }
                                                                                                               
    pose proof (la_sh _ _ _ HM5) as (Zs5 & _).
    pose proof (ia_fs v _ _ 352 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C352'.
    pose proof (ia_fs v _ _ 408 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ _ 480 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 504 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504; unfold SHB in C504.
    pose proof (ia_fs v _ _ 488 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (la_map_S _ _ _ HM5) as MS5'. unfold mapped in MS5'.
    pose proof (la_map_f _ _ _ HM5) as MF5m. unfold mapped in MF5m.
    assert (WS5 : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M5 y <> None) by (intros y Hy; apply MS5'; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M5 y <> None)
      by (intros y Hy; apply MF5m; lia_h17).
    pose proof (ihd_g3 M5 R6 FA S FK c1 (I0 + ir_next r1) (ir_have r1)) as W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W.
    destruct W as (R7 & MS7 & B1 & B15 & B23 & B5 & B17 & FR7).
                                                                                  
    pose proof (lmemA_upd_check v (mkW (iset_check s1 icrc32_init) c r) M5 c1 C HM5 Hput) as K4.
    cbn [wset_s w_s] in K4.
    pose proof (lmemA_upd_mode v _ _ FLAGS C K4 Hput) as K5. cbn [wset_s w_s] in K5.
    set (r' := irset_bits (irset_hold r1 0) 0).
    pose proof (lmemA_next v _ r' _ C K5 Ep Eo Er El Hput) as K6. cbn [wset_r] in K6.
    pose proof (LXA_hgz s c r r' HX Hw W2 Ei Er) as HX6.
    apply (hd_disp v C RNG FP (mkW s c r) (mkW (iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) FLAGS) c r') Rb Mb R7
             (wbytes (wbytes (wbytes M5 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (zw (S + 8)) (Z_to_le_bytes 4 16181))
                     (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1)))).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7)))))).
    - exact K6.
    - exact HX6.
    - unfold LFIXA. iaA_keepr. repeat split; first [exact B15 | exact B1 | assumption].
    - exact B17.
    - exact B23.
    - exact B5.
    - cbn [w_s is_mode iset_mode]. unfold HEAD, FLAGS, MEM. lia_h17.
    - change (0 <= ir_put r1 <= NO). lia_h17.
    - change (0 <= ir_next r1 <= NI). lia_h17.
    - unfold same_blocksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz. cbn [w_s].
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
        cbn [iset_mode iset_check iset_wbits is_self_blk is_window_blk is_wbits];
        (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia_h17 | reflexivity].
    - exact Ep.
    - cbn [w_r].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF5 (ir_put r))].
      unfold M4.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF3 (ir_put r))].
      exact MF2.
  Qed.
End P6.
End FXG.

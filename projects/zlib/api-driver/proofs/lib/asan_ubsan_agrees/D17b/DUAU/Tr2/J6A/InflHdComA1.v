                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                                   
                                                                                                                    
                                                                                                                   
                                                                                                                    
                                                                                                                 
                                                                                                                     
                                                                                                 
                                                                                                                   
                                                                                                                  
                                                                                                  
                                                                                                             
                
                                                                                                    
                                                           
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdCom2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdComA1 () := KReplay.lz_vm "##}#I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A8InflHdSA6hbufsA00I:!t'Z8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!u1v5hctxA!t$w6hrepA6!t%n9InflCtx6a5ca_hdI!yk=Z!vLp!tG$Mem6a5ia_rd!wOyfpA6!z~25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3addC!t>8not!w}x6fa_ofA!y%|sp!t%|NF!v0yIA_NFR!wj=sub!tGyca_CSP!t&x7IA_CSTK!t'x4ca_S!#9E=Z!#8xH1!y@|ZP!t%|I0!{F}I!t%|P!u+~O!t%|WB!t%}NC9!t%Z2E16MemRel:in_franges!#3#{SCR!tx`SymAux3sep!#Bv;4list00C!#Aovh_extra!#=Dxba_x!u+l6ZIface7zlength!#55?1!vJu8gzh_name!vI|n!u'u;gzh_comment!u-|c!t$w9obuf_fitA!v4u=!{]+_max!t-u<!yA'!t,~comm!t,$!wB|sepA!#50[4LibA5ExecF3rngC;!tth7ShadowA9s!s-$_of!#DC;6of_nat!tGr4nshz!w9}rngA!#;=e<disj!#;?u!t|+8!y7%hA!#NI75False00C=!tHl;!tH%ComA13FXG7hfp_img!#=lrHdFrA:hfpA6_amem!uV82ex00!yokLayoutA8amem_rng!#B/xia_am!t%x9IA_LENFIX!t,x:IA_DIST!t-{8IA_ORDER!#3/q7A_SHGOT!s}wVAR!v&sMem6a=!#Vx$_bound!#GWx7IA_SAVE!|f:q!#Z`=6modulo!s`9or!#]by6ia_frdC4!td&5Lists4List2In!#I$<prod!#fP-!sF81!u%x;ia_shz_rngs!u-+9micromega9SatDivModCZ_mod_nonneg!s,&K!#KJ@2I!sw5:ZM!s1';!wz%!u@$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!{T=uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wI8!sp2!yE=!ur%!xr=!#pb&2!utF5!sJF3!uJI5!uJE3!x]<8B!t<&!sH6!{l-CZ!sT$Checker_soundK!#8#:1!yT=bool!#6&>!sF$1!tZA=!tZ0!sR6!|D&4fi!ts:4True!tu4!sB/0!}a@!zNF4!xNF7!sJF6!#nP78eq_ind_r!#G;wAclient_not_!#N<$!t5n:!#:[%S6a9!#:\%!#F,o!t--7ia_nfr8".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                         
Lemma hfp_img : forall Mb H hb g x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= x.
Proof.
  intros Mb H hb g x HH Hx.
  destruct HH as (_ & _ & _ & Himg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & Bn & Bc).
  destruct Hx as [Hx|[Hx|[Hx|Hx]]]; [lia_h17 | | |].
  - destruct (gzh_extra g) as [l|]; cbn [obufA obuf_inA] in Bx, Hx; [| contradiction].
    destruct Bx as (_ & _ & _ & B & _). lia_h17.
  - destruct (gzh_name g) as [l|]; cbn [obufA obuf_inA] in Bn, Hx; [| contradiction].
    destruct Bn as (_ & _ & _ & B & _). lia_h17.
  - destruct (gzh_comment g) as [l|]; cbn [obufA obuf_inA] in Bc, Hx; [| contradiction].
    destruct Bc as (_ & _ & _ & B & _). lia_h17.
Qed.

                                              
Lemma obufA_st1 : forall Mb p l i b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA Mb p (Some l) -> 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> 0 <= b < 256 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i)) (Z_to_le_bytes 1 b)) p (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.buf_upd l i [b])).
Proof.
  intros Mb p l i b HB Hi Hb. cbn [obufA] in *. destruct HB as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  set (M1 := wbytes Mb (zw (p + i)) (Z_to_le_bytes 1 b)).
  assert (Hag : agree_out [(p + i, 1)] Mb M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
    intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia_h17. }
  assert (Hg : forall x, Mb x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.zlength_upd1 l i b Hi).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.buf_upd1_eq; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.Forall_upd1; [exact P5 | lia_h17]|].
  split.
  - intros j Hj. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.buf_upd1_eq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.nth_upd1 by (unfold zlength in *; lia_h17).
    destruct (Z.eq_dec j i) as [-> | Nj].
    + rewrite Nat.eqb_refl. rewrite Z.mul_1_l. subst M1. apply cell_write_same; cbn; lia_h17.
    + replace (Nat.eqb (Z.to_nat j) (Z.to_nat i)) with false by (symmetry; apply Nat.eqb_neq; lia_h17).
      subst M1. apply cell_write_other; [exact (P6 j Hj) | lia_h17 | cbn; lia_h17 | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17
                                         | rewrite length_Z_to_le_bytes'; cbn; lia_h17].
  - split; [intros x Hx; apply Hg, P7, Hx|].
    split; [intros Hn; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdFrA.asan_win_grow Mb M1 p (zlength l) (P8 Hn) Hg)|].
    intros Hn. apply (shz_agree s6a_segs [(p + i, 1)] Mb M1 p (zlength l) ltac:(lia_h17) Hn Hag); [| exact (P9 Hn)].
    intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    assert (Am1 : amem_rng (p + i) 1) by (unfold amem_rng in *; lia_h17).
    exact (client_not_shadow p (zlength l) (p + i) 1 y P4 Am1 Hn Hin Hy).
Qed.

Section HC.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                                                               
  Lemma ia_rd_hfp : forall Mb hb g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g ->
    forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x -> ~ (a <= x < a + n).
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdComA1 ()) [] "#&#Qp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1O1g002;S18Q10Q11Q!sG%O1pB1000g002]g004:g005Xp,1vp,3RNGf1f0O4g0072f3g008MS19p,1vO1f2f1!sA$9hS1:Q1:g00:Fp,1v!s[$3!s8%;aS1;Q!sZ+7f6!sw&=;S1<g00=VS1=f4f1O2g00>2S1>f1g00>NS1?f4f3O2O2O2S1@Q1<Q1:Q!su/:f9f0O4Q!sp$>kS1A!sK$=g00?Dg00@`S1B!sR%O1S1Cf1O2Q1>f1Q!s=+2O2O1!s\$!sb,B;S1D!t1&!sX,?Q!s;'g00CVS1EO2S1F!sh8E2S1Gg00EOS1H!s[+FkS1IO2S1J!s}-H!tW>HHS1K!tW7K!sz+IbS1L!xx/J@S1MQ!y:4Q1M!s%$!y;&NO1S1O!xr%S1P!s/%!s$'S1QO2S1R!tb8JeS1S!tb7!s;&Q1LQ1PO1S1TO2S1U!sk8L@S1V!sk7V!uO+M[S1W!v:'S1X!sn8O6S1Y!sn7Y!sn+PQS1Z!sn,[!sn8QlS1\!sn7\!sn+SGS1]!sn,^!sn/g00TbS1_g00V0S1`!sp,O1Q1=Q1?f!v6%5O1S1aO2Q1J!{>%!s$1S1b!}G%i201xpB1120!{C%WLS1c!{_+Q!xa-!xJ'2!xJ+dO1S1eO1S1f!s7%gO1S1hQ18g00XSS1iQ1:O1!}W%Y3S1jf8!uY$ZOS1kf!sA$!t7&i211ln10112000021012100Q18Q!sl,Q!sg+[iQ1:f0O2S1lg00]AS1m!sd5!}g$Q!uE0h!sx1g00]_S1n!s}&_:S1o!tf0!taE!sb$Q1lQ!tP\`TS1p!tP&b2S1q!tPRp!tPDg00cLS1r!v_,djS1sf8O!zB$<Q1rQ!u{+fJS1t!sA1!tl'giS1u!sA+g00iHS1vQ1kf9O1!t'&Q1o!s4%!sv$!uw&!sJ4q!s4%p!sJ1!s`/!sJ6g00jfS1w!#9%$!vr/O3S1x!sl$!sC&g00knS1y!sK+O1S1zg00mGS1{g00mgS1|!si02O1S1}O3S1~!t:%o;S20!t:'!u5/O3Q1<Q!sB,!ug0!sB2!u;03!t#$10YQ!}q'Q1zQ!tC$21!sB%1iS22!sE-!tF6!sE/!tI2!sB0!tI1!~e7!s$1g013FS23f7!#;E2<f;!#;E$!#3<%!#37'!{A@Q1jf;!u:%=O!{7O!s]&!|a[Q1n!sg%o!tFRn!tFcp!sg%q!tFRp!tFFr!v5+sf;!}m1!s<$t!s<1!sy&u!s<-!}:$<O1!so+o!s4%!sg$!}^/!sJ/q!s4%p!sJ1!s`/!sJ8!}B%~!{q1!t$/!|Q5!tZ-!|Q4!t--!sB%1!{o4!t'6!|61!t-0!|62!t-/!|6Ef1f6f5!vt&!#=q%Q1Cf6!#=f$6!#Cz=!#C`'!sS-!#C_5Q1J!sG-!#C?;!#B}'!sS-!#B&5!#Ah'!sM-!#Ad5!#AJ'!sM-!#AC5!#A%'!sM-!#@z5!#@`'!sM-!#@Y/Q1_!wJ+f6!#@O,6Q!#@G=!t11Cf7!t'%7!w:H!sS,!w::!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=7!w:-7!w:=Q23f0!w:09!t'%9!w:H:!sS%:!w:<!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=:!w:-:!w:>!vi8;!t/%;!vi<!sG,!viF!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=;!vi-;!vi;!z{3!vi'=!t/%=!vi<>!sG%>!viH!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=>!vi->!vi<!v@2?!t#%?!v@H!sS,!v@@!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=?!v@-?!v@9!z%3JfA!t#%A!v@HB!sS%B!v@B!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=B!v@-B!v@:!uo8C!t'%C!uoB!sM,!uo@!sM,!uo@!sM,!uo@!sM,!uo=C!uo-C!uo7!y/3!uo'E!t'%E!uoBF!sM%F!uoB!sM,!uo@!sM,!uo@!sM,!uo=F!uo-F!uo8!uF8G!t%%G!uFB!sM,!uF@!sM,!uF@!sM,!uF=G!uF-G!uF5!x53!uF'I!t%%I!uFBJ!sM%J!uFB!sM,!uF@!sM,!uF=J!uF-J!uF6!tu8K!t#%K!tuB!sM,!tu@!sM,!tu=K!tu-K!tu3!w;3!tu'M!t#%M!tuBN!sM%N!tuB!sM,!tu=N!tu-N!tu4!tL8O!s}%O!tLB!sM,!tL=O!tL-O!tL1!vA3!tL'Q!s}%Q!tLBR!sM%R!tL?R!tL-R!tL2!s{8S!s{%S!s{?S!s{-S!s{/!uG3!s{'U!s{%U!s{?V!s{-V!s{0!sR5W!sR-W!sR,!tM,!sR-Y!sR-Z!sR,g013cf!#[Y+fbfaf[f_fZO7!sT$L!#p-6!#p@:!s/+M!sA1!#k4$24!s,%5!#pQ0!s$;S26f[!tp$5Ffd!tp,cfbf\f`f[O7g016fS2!#`|$:Q!s/+1<g017@S28f1f0O2S29!wR%f1f^!wK%^Q1?!sC':!xx%i221npB012!s3$31a!s3$3O2Q!t17Q!s{-_!s{%_Q!sr'!sm'!sh%!wX&!se<!wT$>fa!se4!sW18f2f0!xx&=f2fb!s]%bQ1?!s@%!sc/!tB+!s`%4!s`-4fd!s`%dQ1?!s@%!{r,28f5f!#_X&=f5fe!sR%eQ1?!s@%!{I,28f7f3!sR+8fh!sR%hQ1?f8f4!sR%g018!#{o%1C!t3'Q1JQ1IO2S2;!s7'CQ1G!#T@'Q1CO2O2S2<!sE'!#Lh%Q1EO2S2=!s='!#vJ'TO2S2>!s='!#@2%Q1QO2S2?!s='!#6}%Q!#v-+!u2$>Q1mQ!#uR+!sQ$!#45%!s=-!#ga$!sW-]!sW0!~E&!s=-!sW,28g01:3!|^77O1S2@!{X%A!{c&2!sZ+;RQ1LQ!sF$!s;,=2!so'!|z%4!|D+!sJ,>P!~D%!s3$?g!s3$!s$1S2BO2S2CO2S2DO2S2!vw$F!sj&;Q2F!xT&!s1$1<Q2<Q2E!s:&!s1$1<Q2=Q2D!s:&!s1$1<Q2>Q2C!s:&!s1$1<Q2?Q2B!s:&?Q2Bg01A>!#Yv+!#5a$!#6,$G!xv/g01BaO2S2G!ui$!uf%NO1S2H!vQ%IO2!yB$!sa$CQ2G!uQ%Jg01D>S2KQ1:g01DX!yv$LQ16O1S2LO2S2MQ1mO3S2N!uh&JQ2N!tp&JQ2Ng01E8S2O!te'mp+01G!t7&?!s3$p+01FO2S2PQ26!{}%Og01ERS2Q!{W$!sK,3Q!sp,!zq&!sv-2P!#B[%!sL-K!sL8R!sL2V!sL8X!sL2Y!sL8[!sL2\!sL8^!sL'!#6f9FnS2Rg01GE!s<%O2S2Sg01GeS2T!s9%!$/B&1HES2U!xa&3S2VQ!|Z'!#7/$W!wN$KQ1:p+01IQ1yf1!#id$!s:'HQ1{Q1|!#7`$O1S2X!#if&i243le!#7f$4O2i251P!s3$!#i^%!si+GQ1y!#3T'O1S2Y!t//FQ1a!#ja4Q23p+01E!xz0H!xz/H!vT&S2Z!xz&g01If!zQ$L!sO&m!zg,m!s</2M!#31&!s+&-!s%&!w,':g01JWS2[g01K7S2\g01KcS2]g01LOS2^!sI%M8S2_!s1&aS2`Q2`g01N@S2a!u`%bO2S2cQ!sV$Q!sQ$Q2`Q!sD$2S2d!s9'!|~$eO3S2fO3g01N_S2g!uG$OKS2hQ2\!#n`$i!s0$g01OkS2i!tG%PIS2jQ1:f2O2f1Q!s2%3O2S2k!xp$PgS2lQ1:!s^$QES2mg01QiS2n!s;'RTS2og01S3S2pQ2pg01SSS2qg01T3S2rQ!sQ&Q2oQ!sG$Q!sB%WS2s!tR%UBS2t!u@$6O2S2ug01UeS2vg01VLS2w!vr$!#?}%2S2x!tg$VoS2yO7g01WOS2zQ2pO1Q2m!t<:X1S2{!sB;US2|!sB7f5O6Q!u79Q!u2$Q2xg01Y9S2}g01Y`S2~!s<$!u$%3O2S30!s4'!$-C%2S31O3S32O4Q2yO7O7Q!u3AQ!u-9Q!u%:6!u%C32Q2vQ2u!tN6!sx97O6S33O8O8O8g01ZC!sL,qO2S34g01Zef0f2g01[Wg01\1S35g01\QS36O2Q2KQ!s6$]1f0f2O2Q36O3dg01]]!v9$mf1O3O4S37i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#B-$:i2;4__x3!s4$;i2<4__p!sP%<i2=4__p!sP%=i2>4__p!sP%>!~'5Q1=Q26!u/$1<f4Q1>f3!#Ed$!#3t&1<f6!#3a$f2f3O2!#3X%f8!#3+/!$$W+9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q23!#4f+KO2Q1=!s0$!#4u%!#4o'J!s<$f[p+01Ff2O9i2?7__arith!vA$?i2@7__sat11!s7$@i2A2R!u~%Af0O1Q2OQ!#;D+!#5m%!#;D9!#6@%2Z!#;D?!sL-!#;D=!sL-!#;D=!sL-!#;D=!sL-!#;D?Q!#:`$!#:V1J!#:V5IQ!#:H+!#:A&!#:<7HQ!#:-0G!#:-9!w'/I!u&%!w':I!#:E-!sQ&2S38!w:@!s[&38!w:@!sL-!w:>!sL-!w:>!sL-!w:VK!w:6J!w:KI!w:2H!w:6!#DG%!w:+!|8$IO3f}g01^<S39g01^XS3:!~I1!u5%[Q2\Q2]!#<h&e!#<q3`Q2bO1S3;O1S3<O2S3=Q2cO3S3>O3S3?Q2gO2S3@!sq4!sh-3<O1S3A!#8c$B!sG03AO2S3CQ2eO3O3!ss&D!ss&!s|+!s8?D!tH33BQ3?!sr&!sf<!sT,CQ3>!tH+E!t6<!t,/!vK83;O2S3FQ2dO3O3S3G!s{+H!tT4H!t+63G!sU&I!sL<!s8B!#A6&!s$Q!#Ad&Q2i!uC$!s+%jQ1:f4O2f2g01_4S3JQ1:O1O4S3Kf1!sL05O2f3Q!sG+O4S3LQ!#B%%!#>%Q33!#=iA0Q2vg01_RS3M!tP$xQ!#B/$!#Qu5MQ1e!#ZW13NO2O3!#?wJg01`5S3O!#@;O!u5DQ31!tO&S3P!sVB1Q2}Q2x!u#+S3QO6!#A}Z!#Ce?!#CA$4O2S3R!ts0!tpH~!s2$R!sm'dO2O3S3S!u--T!w2FYS3U!uHm~!w8'!y6'25O1S3VO2O3!uX$R!uXISQ2v!st6!y~0O!yz/W!yz1!uJ:!ua~!{q1!#W5$!tk'X!uuqg!s~'Y!ukH!uTsMQ!$R=$!tT'Z!uTj2AO1S3[!#331!u3u6!u3/\!zXt!t6+!{`$]!t;,O1S3^!uT0!w|~!w|4!tb$3]O1S3_!t`/`!}Qv!t01a!x@e!#9n>MQ24!t=/b!uGYx!w\0!#:E,3Q!#QS$O8Q34Q37!#PK$!#P?$!#P6$!#P-$!#O~$!#Ov&B4__x4!s4$Bi2C4__x5!s4$C!#P2$!#DE51<f5Q1=f0Q1Gf2Q3N!#EA%1<!#m,$!s2$>!#Oi$!#\r$!#hO+=f5!#k@$!#PK%5f6O2S3c!#H/1?f3Q3VO2!$EZ$!s7$6f7O2S3d!sC&WO!#Jp+!s]1X!s],!sT+Y!sT,!sQ/Z!sQ6[!uD/!s:&\!sN6^!#H3-!s}1`!sU6a!s}1Gf5Q3b!sN/f5!sw-!vI%4!$Ks$>!vD%!#_S1!#SSDB!s+$C!#S_$f0!tF%!#nk/3NO2Q!#hY'p+01Lp+01M!sH+!#KV$1Cf7p+01@p+01Hf2O:!#S[&D;liafast_de!#WB$DO!#S[1!#O@4JO!#O@,!#KW%2S3e!#O@?!s[&3e!#O@?!sL-!#O@=!sL-!#O@=!sL-!#O@UL!#O@5K!#O@JJ!#O@1I!#O@7!vz7K!vz/K!u=&S3f!vz@!s[&3f!vz@!sL-!vz>!sL-!vz>!sL-!vzVM!vz6L!vzKK!vz2J!vz4!#yy%!vz4L!vz/L!u=&S3g!vz&foQ39Q3!#SI6!#Nt+@!#NG+S3hO3S3i!#My1!#MX$kO4S3j!#M?B!#KDP!#JoI!#;x1T!#H}$k!#H},l!#K,yx!#JzY2xQ3RO3S3m!ts-n!tqw!#Nb$!#<r'S3o!sVBm!uI$!v[,!#=D+l!#=BR!#=:$!yt0!#8u$0f1O2S3pQ!$tB%f0!w|%!{1%!#<k/3!#=3'Q1?f3!$$y&S3q!sG&2f4O2S3r!{O%!#9x$S3sQ1?f2!s|,!ss'!sR$tQ1>f4!#;,$!sH'!#:BLf0p+01Np+01O!}~%!$=7'q!}U$f2O!v1%?!#9V?K!}^43g!#4}?!sL-!#4}=!sL-!#4}=!sL-!#4}UN!#4}5M!#4}JL!#4}1K!#4}5!vC7M!#4{-M!u;&S3u!vR@!s[&3u!vR@!sL-!vR>!sL-!vRVO!vR6N!vRKM!vR2L!vR2!#8O/!vR-N!vR/N!u;&S3v!vR&fu!#8O5!#8-,!#7v~!#7vLQ!#7v$w!#6%,x!#7vD!#6M[!#5xIw!#5x5x!#5xh!#5o0QO!#5o1!#5Q$!#5H$!#5?'!sL'1<Q!#560!s?&!#56RPp+01Q!zc%!$PV'w!z:$!#56IV!zE43v!}<@!sL-!}<>!sL-!}<VP!}<6O!}<KN!}<2M!}<4!us7O!}:/O!u9&S3y!v&@!s[&3y!v&@!sL-!v&VQ!v&6P!v&KO!v&2N!v&0!#4>/!v&-P!v&/P!u9&S3z!v&&!#Eg71!#r533=!#nh&c!#pw0{!#F<3!#og'{!#mf2!#5;+L!#5;~!#5;DxO3S3|!#53,}!#53ET!#DZ|!#Z{O!u/-!#5]+}!#5]:S3~!#5`@!s+$CS4!#Z`5!#5l/!$'G'!#D\14!#D\+3sO!#5f%1=f2!#W>$=Q3cQ1?!#Db$O!#6,5!#Wy&!#WXRS41!#65$Rp+01S!$F4'!|a%!$VJ'q!|8$f2O8!#6>EY!|E43z!~l@!sL-!~lVR!~l6Q!~lKP!~l2O!~l2!uK7Q!~j/Q!u7&S42!uZ@!s[&42!uZXS!uZ6R!uZKQ!uZ2P!uZ-!#5F/!uZ-R!uZ/R!u7&S43!uZ&fm!#5F%40Q!yX'Tp+01U!$L;'!tq%!$Ya'o!tH$!yXJ\!tW443!vVXT!vV6S!vVKR!vV2Q!vV0!t{7S!vT/S!u5+!u/VU!u/6T!u/KS!u/2R!u/+!x]0!u/-T!u//T!uA+!u/$fk!#:z>!#:Y'!#;'+FQ2fO!$'}0EQ3h!#:\2!#6PG!yt+Vp+01W!$RX'!xK&!$^6&m!u]$!ytC!wEMV!wE6U!wEKT!wE2S!wE-!tSOW!tS6V!tSKU!tS2T!tS&!$3l%!tSLX!tS6W!tS?!t%MY!t%6X!t%<!$]x8!s~7[!s~6Z!s~6!sp1RQ2SQ!$P]'2f0O4Q!$PX+!t56\Q1yf2!t51[!$PK%!$^j$1!t@1!$^n/!t=14!t=E^Q1yf4!t=1]!t=&4!t=1!t/65f1!t/4!$Ru$1!yO2_Q1yf5!t61^!t6&!$`'$1!#3R-!t627f3!t6:4!t62bQ1y!%Gx&!s:'a!t6&!$`g$!t6'!si+!{J3cQ1yf9!si1b!si&9f5!si'!w>&!si$7!si2fQ1yf<!si1e!si&<f8!si+!sZ/gQ1yf=!sZ1f!sZ&=f9!sZ%!v<&!sF'iQ1yf?O1O3g01a=S44!vO$yf@O!%Ev$<Q1=!#5@$!$ch$!s0$Q1?!s:%j!xG&!sv+k!t>&B!%,o$S45!tA$!#Cy$i2E3HinpB112E!z:$!wN%=!t?&!u;$!t4+gQ1?!s?-i!t93j!t9&Af=!uQ&!u3%45!u/+Q1yfC!se%j!s~+j!s~&CO1!$f~&!tp%!tc'2!sc,B!tJ+!sc&i!sc&BO1Q4!#FZ%g01a[S46fCf?fyfu!t3$g01cBp!$fy%!s@$;f7O6fqf7fpf0O!#9J$E!vR$f0f1O7i2F1H!s<$F!sB,j!w-%eO7!s@%!$[E$n20010!s#$12!s/&!sF%i2G2HL!s2$G!sREH4Hin!$[r$H!sTC!#32$!sL7!%Kz$!sL-5!sLB!#;?$!zy/V!#8d1U!#8d&!sK/W!sK2V!sK$!{72Y!sK%!xy%2Y!{&2X!x7+X!{&+Z!yo3[!s~'!#Ko,!zm12Y!t^$!ss+WQ1?!s;&Y!st3Z!st%!|g&a!zZ,!sV%Z!sk+Z!sk%f0O2S47!zU=!t6+!s^&Y!s^%Q!$i]&Q46!$mI-fife!t,$fTfa!#Ah%!#Th%!#A&+!$B:$!#Te+!#qZ?!#a{$mO2Q2}!$-d,7O1S48O!$Z,&!#`B:!$mX%48O2f0!#AL$i2I7!$#'%!s7$I!$m|&EO2ef`!vZ<[!uz+[Q!vP%i2J1z!vL$Jf0!~~%!$pM0O1g01db!}O'O2O6!}A/[!}A%!}<3Z!y@%U!}<J!{F$!sD-211000!s'$!sf&!sF%1!sF~!sF~!sF?Q23ei2K3Fa!#?C$Ki2L3Fa!#Fo$L!vV?212Fi2M2_!#5Z$Mi2N4Am_S!s4$N!s`+1!s`5!#4z$O4Am_Z!s4$O!sTEP4Am_N!s4$P!sTEQ4Am_!x~%Q!sTER4Am_!$5R$R!sT?!uh%S3Hx!sa%Si2T3Ha!s3%T!#7dDU2n!s2%U!#7<Bi2V2!s~&V!sR=i2W1e!te$Wi2X2Hi!s2$Xi2Y3N1!sd%Yi2Z2N!#M+$Z!tpE[2N!#M^$[!sRE\2N!|l%\!sRE]2N6!s2$]!wTE^2N!$:+$^!sRE_2N!$:f$_!sRE`2N!$cn$`!sREa2N!{u%a!sREb2N!|<%b!yRBV!sL$Mi2c2HD!s2$c!sX'1!t+9EQ1AQ1@O1ei2d2Hx!s;$d!s+$0i2e3Hr!s3%e!s+$!u$%3i2f2HR!s2$fi2g2H!{@%gi2h1g!s1$hi2i2hb!s2$ii2j2M!s2%jo").
Qed.

                                              
  Lemma lmemA_hfp : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) hb g (Mb : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x) ->
    (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> Mb x <> None) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros w hb g Mb a bs HM HC HR Hin Hmap Ha Hab Hput.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] Mb (wbytes Mb (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros y Hy. cbn [in_franges]. lia_h17. }
    apply (lmemA_agree v w Mb _ [(a, Z.of_nat (length bs))] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia_h17 | lia_h17 |]. intros y Hy. apply Hmap. lia_h17.
    - intros a' n' Hrd y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      exact (ia_rd_hfp Mb hb g HC HR a' n' Hrd y (Hin y Hy') Hy).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      destruct (hfpA6_amem Mb H hb g y HR (Hin y Hy')) as (a0 & n0 & Ha0 & Hy0).
      exact (client_not_shadow CS IA_CSTK a0 n0 y Am_C Ha0 ltac:(unfold IA_CSTK; lia_h17) Hy0 Hy).
  Qed.

                                                                   
  Lemma mfah_wb : forall hb g p (M0 Mb : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 Mb ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> (S <= x < S + 7176) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hfpA6 H hb g x) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using.
    intros hb g p M0 Mb a bs (Hp & HG & HE) Hin Ha Hab.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia_h17 | lia_h17 |].
    intros Hx. destruct (Hin _ Hx) as [Y|Y]; [exact (A5 Y) | exact (A8 Y)].
  Qed.

                                               
  Lemma hrepA6_S : forall hb g (Mb : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) H hb g.
  Proof using C.
    intros hb g Mb a bs HC HR H1 H2.
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof HR as (Hh0 & _ & _ & _ & Ham & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] Mb (wbytes Mb (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | lia_h17 |]. intros y Hy. cbn [in_franges]. lia_h17. }
    destruct HC as (HD & _).
    apply (hrepA6_agree _ Mb _ H hb g HR HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hin Hfp. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (HD x Hfp) as (_ & _ & _ & N4 & _). apply N4. lia_h17.
    - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng a (Z.of_nat (length bs))) by (unfold amem_rng in *; lia_h17).
      exact (client_not_shadow H 80 a (Z.of_nat (length bs)) y Ham Am1 ltac:(lia_h17) Hin Hy).
    - apply (obufs_shA_of _ Mb H hb g HR). intros q o Bo _.
      apply (obuf_shA0_client _ Mb q o Bo). intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact Am_S | lia_h17].
  Qed.

                                         
  Lemma hrepA6_stc : forall hb g (Mb : word -> option byte) l i b,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g = Some l -> 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l -> 0 <= b < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_c hb + i)) (Z_to_le_bytes 1 b)) H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_comment g (Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.buf_upd l i [b]))).
  Proof using.
    intros hb g Mb l i b HC HR Ec Hi Hb.
    destruct HC as (_ & Sx & Sn & Sc & _ & _ & _ & P1 & P2 & P3 & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. cbn [gzh_comment gzh_set_comment] in *. subst gc.
    cbn [gzh_extra gzh_name gzh_comment] in Sx, Sn, Sc, P1, P2, P3.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done optrA] in *.
    pose proof Bc as Bc0. cbn [obufA] in Bc0. destruct Bc0 as (P0' & P1' & P2' & P3' & P4' & _).
    set (M1 := wbytes Mb (zw (hba_c hb + i)) (Z_to_le_bytes 1 b)).
    assert (HA : agree_out [(hba_c hb + i, 1)] Mb M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
      intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia_h17. }
    assert (Hg : forall x, Mb x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
    unfold sep in Sc.
    assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hba_c hb + i, 1)] a n).
    { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia_h17. }
    assert (FC : forall y, in_franges [(hba_c hb + i, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists (hba_c hb), (zlength l). cbn [in_franges] in Hy. split; [exact P4' | lia_h17]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(hba_c hb + i, 1)] Mb M1 H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng (hba_c hb + i) 1) by (unfold amem_rng in *; unfold zlength in *; lia_h17).
      exact (client_not_shadow H 80 (hba_c hb + i) 1 y Ham Am1 ltac:(lia_h17) Hin Hy). }
    repeat match goal with
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ Mb M1); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | | exact (obuf_shA0_client _ Mb _ _ Bx FC)].
      intros a Hin Hbx. cbn in Hin. destruct gx as [lx|]; cbn in Hbx, P2; [| contradiction]. unfold sep, zlength in *. lia_h17.
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | | exact (obuf_shA0_client _ Mb _ _ Bn FC)].
      intros a Hin Hbn. cbn in Hin. destruct gn as [ln|]; cbn in Hbn, P3; [| contradiction]. unfold sep, zlength in *. lia_h17.
    - exact (obufA_st1 Mb (hba_c hb) l i b Bc Hi Hb).
  Qed.

                                    
  Lemma hctxA_setc : forall hb g o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g) o ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_comment g o).
  Proof using.
    intros hb g o HC K. apply (hctxA_kept3 v RNG hb g _); [| exact HC].
    unfold ZiHdKept.hbufs_kept. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_comment gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *.
    split; [destruct gx as [lx|]; cbn; [exists lx; split; reflexivity | exact I]|].
    split; [destruct gn as [ln|]; cbn; [exists ln; split; reflexivity | exact I]|].
    split; [exact K|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HC.
End FXG.

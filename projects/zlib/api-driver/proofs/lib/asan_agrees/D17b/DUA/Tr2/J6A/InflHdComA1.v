(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, COMMENT with the header record,           ): the record's facts across COMMENT's
   stores with head = H <> 0, the twins of           's J6U/InflHd3 (the stores). InflHdComA2 holds the byte loop.
   - hfp_img / ia_rd_hfp: a record byte is above the image and apart from every range LMEMA reads;
   - lmemA_hfp / mfah_wb: a store inside the record keeps LMEMA; a store in the state or the record is one of
     MFRAMEAH's;
   - obufA_st1 / hrepA6_stc: the record after comment[i] := b; hrepA6_S: after a store in the state;
   - hctxA_setc: hctxA with the comment kept or cleared. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd3 InflHdCom2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflHdComA1 () := KReplay.lz_vm "##wuI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23J6A8InflHdSA6hbufsA00I:!s|T8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!t|o5hctxA!syp6hrepA6!szg9InflCtx6a5ca_hdI!yI=Z!v7i!t@$Mem6a5ia_rd!w3rfpA6!zN25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3addC!t>8not!whq6fa_ofA!xeusp!szuNF!usrIA_NFR!wN=sub!t@rca_CSP!s{q7IA_CSTK!s|q4ca_S!#8<=Z!#7oH1!xuuZP!szuI0!zmvI!szuP!tvwO!szuWB!szvNC9!szT2E16MemRel:in_franges!~3uSCR!tkZSymAux3sep!#A%;4list00C!#@%ph_extra!#;rqba_x!twf6ZIface7zlength!#46?1!v7o8gzh_name!v6un!tvo;gzh_comment!tyuc!syp9obuf_fitA!uxo=!{%+_max!t$o<!xr'!t#xcomm!t#$!w%usepA!#45U4LibA5ExecF3rngC;!tga7ShadowA9s!s-$_of!#B@;6of_nat!t@k4nshz!vvvrngA!#9r_<disj!#9tn!to+8!xg%hA!#Kg75False00C=!tAe;!tA%ComA13FXG7hfp_img!#<;kHdFrA:hfpA6_amem!uH82ex00!yFdLayoutA8amem_rng!#@;qia_am!szq9IA_LENFIX!s~q:IA_DIST!t#t8IA_ORDER!~;k7A_SHGOT!svpVAR!umlMem6a=!#SW$_bound!#E?q7IA_SAVE!|#:q!#W1=6modulo!s`9or!#Y}r6ia_frdC4!t]&5Lists4List2In!#Fg<prod!#bB-!sF81!tzq;ia_shz_rngs!u#+9micromega9SatDivModCZ_mod_nonneg!s,&K!#I&@2I!sw5:ZM!s1';!wl%!u9$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!{M=uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wI8!sp2!yE=!ur%!xr=!#lM&2!utF5!sJF3!uJI5!uJE3!x]<8B!t<&!sH6!{l-CZ!sT$Checker_soundK!#7q:1!yT=bool!#5{>!sF$1!tZA=!tZ0!sR6!|D&4find!}%@!ynF4!wnF7!sJF6!#j378eq_ind_r!#E_pAclient_not_!#L7$!t-g:!#9m%S6a9!#9n%!#DXh!t#-7ia_nfr8".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a record byte lies above the image *)
Lemma hfp_img : forall M H hb g x, hrepA6 M H hb g -> hfpA6 H hb g x -> AddrA.img_hi <= x.
Proof.
  intros M H hb g x HH Hx.
  destruct HH as (_ & _ & _ & Himg & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & Bn & Bc).
  destruct Hx as [Hx|[Hx|[Hx|Hx]]]; [lia | | |].
  - destruct (gzh_extra g) as [l|]; cbn [obufA obuf_inA] in Bx, Hx; [| contradiction].
    destruct Bx as (_ & _ & _ & B & _). lia.
  - destruct (gzh_name g) as [l|]; cbn [obufA obuf_inA] in Bn, Hx; [| contradiction].
    destruct Bn as (_ & _ & _ & B & _). lia.
  - destruct (gzh_comment g) as [l|]; cbn [obufA obuf_inA] in Bc, Hx; [| contradiction].
    destruct Bc as (_ & _ & _ & B & _). lia.
Qed.

(** one byte stored inside a present buffer *)
Lemma obufA_st1 : forall M p l i b, obufA M p (Some l) -> 0 <= i < zlength l -> 0 <= b < 256 ->
  obufA (wbytes M (zw (p + i)) (Z_to_le_bytes 1 b)) p (Some (buf_upd l i [b])).
Proof.
  intros M p l i b HB Hi Hb. cbn [obufA] in *. destruct HB as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  set (M1 := wbytes M (zw (p + i)) (Z_to_le_bytes 1 b)).
  assert (Hag : agree_out [(p + i, 1)] M M1).
  { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
    intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia. }
  assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
  rewrite (InflHd3.zlength_upd1 l i b Hi).
  split; [exact P0|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
  split; [rewrite InflHd3.buf_upd1_eq; apply InflHd3.Forall_upd1; [exact P5 | lia]|].
  split.
  - intros j Hj. rewrite InflHd3.buf_upd1_eq, InflHd3.nth_upd1 by (unfold zlength in *; lia).
    destruct (Z.eq_dec j i) as [-> | Nj].
    + rewrite Nat.eqb_refl. rewrite Z.mul_1_l. subst M1. apply cell_write_same; cbn; lia.
    + replace (Nat.eqb (Z.to_nat j) (Z.to_nat i)) with false by (symmetry; apply Nat.eqb_neq; lia).
      subst M1. apply cell_write_other; [exact (P6 j Hj) | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                         | rewrite length_Z_to_le_bytes'; cbn; lia].
  - split; [intros x Hx; apply Hg, P7, Hx|].
    split; [intros Hn; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflHdFrA.asan_win_grow M M1 p (zlength l) (P8 Hn) Hg)|].
    intros Hn. apply (shz_agree s6a_segs [(p + i, 1)] M M1 p (zlength l) ltac:(lia) Hn Hag); [| exact (P9 Hn)].
    intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    assert (Am1 : amem_rng (p + i) 1) by (unfold amem_rng in *; lia).
    exact (client_not_shadow p (zlength l) (p + i) 1 y P4 Am1 Hn Hin Hy).
Qed.

Section HC.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Abbreviation H := (ca_hd v).

  (** a record byte is apart from every range LMEMA reads (InflHdHcrcA1.ia_rd_hrec, for the whole footprint) *)
  Lemma ia_rd_hfp : forall M hb g, hctxA v RNG hb g -> hrepA6 M H hb g ->
    forall a n, ia_rd v a n -> forall x, hfpA6 H hb g x -> ~ (a <= x < a + n).
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdComA1 ()) [] "#%}kp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;S19Q10Q11Q15O1O1O1pB1000g002]g0043g005Kp,1vp,3RNGf1f0O4g006^f3g0082S1:p,1vO1f2f1!sA$9FS1;Q1;g009dp,1v!s[$3!s8%;8S1<Q!sZ+7f6!sw&<KS1=g00<fS1>f4f1O2g00=BS1?f1g00=^S1@f4f3O2O2O2S1AQ1=Q1;Q!su/:f9f0O4Q!sp$>;S1B!sK$>g00>Tg00?iS1C!sR%O1S1Df1O2Q1?f1Q!s=+2O2O1!s\$!sb,A=S1E!t1&!sX,@Q!s;'g00BQS1FO2S1G!sh8CfS1Hg00DCS1I!s[+EXS1JO2S1K!s}-I!tW>FnS1L!tW7L!sz+HAS1M!x{/H_S1NQ!y=4Q1N!s%$!y>&O!xm%O1S1P!s1'!s7'QO2S1R!t_8IDS1S!t_7!s;&Q1MQ1PO1S1TO2S1U!sk8JXS1V!sk7V!uL+KlS1W!v7'S1X!sn8M@S1Y!sn7Y!sn+NTS1Z!sn,[!sn8OhS1\!sn7\!sn+Q<S1]!sn,^!sn/g00RPS1_g00SXS1`!sp,O1Q1>Q1@f!v6%!}M$aO2Q1K!{;%!s$1S1b!}D%i201xpB1120!{@%TmS1c!{\+Q!x^-!xG'2!xG+d!x6,eO1S1fQ19g00UnS1gQ1;O1!}N%VNS1hf8!uS$WdS1if:O1!t1+i211ln10112000021012100Q19Q!sl,Q!sg+Y7Q1;f0O2S1jg00ZIS1k!sd5!}^$Q!u?0f!sx1g00ZgS1l!s}&\<S1m!tf0!taE!sb$Q1jQ!tP\]OS1n!tP&^gS1o!tPRn!tPDg00`:S1p!v_,aQS1qf8O!z<$=Q1pQ!u{+bkS1r!sA1!tl'dDS1s!sA+g00e]S1tQ1if9O1!t'&Q1m!s4%!sv$!uw&!sJ4o!s4%n!sJ1!s`/!sJ6g00g4S1u!#8x$!vr/O3S1v!sl$!sC&g00h6S1w!sK+O1S1xg00iHS1yg00ihS1z!si02O1S1{O3S1|!t:%k5S1}!t:'!u5/O3!t9$!sB+!ug0!sB2!u;03!t#%lLQ!}k'Q1xQ!tC%~!sB%mVS20!sE-!tF5!sE0!tI2!sB0!tI1!~_7!s$1g00nlS21f7!#;<2<f;!#;<$!#36%!#31'!{A@Q1hf!s0$if=O!{7O!s]&!|a[Q1l!sg%m!tFRl!tFcn!sg%o!tFRn!tFFp!v5+qf;!}m1!s<$r!s<1!sy&s!s<-!}:$<O1!so+m!s4%!sg$!}^/!sJ/o!s4%n!sJ1!s`/!sJ8!}B%|!{q1!t$/!|Q5!tZ-!|Q4!t--!sB%~!{o4!t'5!|62!t-0!|62!t-/!|6Ef1f6f5!vt&!#=k%Q1Df6!#=`$6!#Cq=!#CW'!sS-!#CV5Q1K!sG-!#C6;!#Bt'!sS-!#A|5!#Ab'!sM-!#A^5!#AD'!sM-!#A=5!#@{'!sM-!#@t5!#@Z'!sM-!#@S/Q1_!wJ+f6!#@I,6Q!#@A=!t11Df7!t'%7!w:H!sS,!w::!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=7!w:-7!w:=Q21f0!w:09!t'%9!w:H:!sS%:!w:<!sG,!w:F!sS,!w:@!sM,!w:@!sM,!w:@!sM,!w:@!sM,!w:=:!w:-:!w:>!vi8;!t/%;!vi<!sG,!viF!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=;!vi-;!vi;!z{3!vi'=!t/%=!vi<>!sG%>!viH!sS,!vi@!sM,!vi@!sM,!vi@!sM,!vi@!sM,!vi=>!vi->!vi<!v@2?!t#%?!v@H!sS,!v@@!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=?!v@-?!v@9!z%3KfA!t#%A!v@HB!sS%B!v@B!sM,!v@@!sM,!v@@!sM,!v@@!sM,!v@=B!v@-B!v@:!uo8C!t'%C!uoB!sM,!uo@!sM,!uo@!sM,!uo@!sM,!uo=C!uo-C!uo7!y/3!uo'E!t'%E!uoBF!sM%F!uoB!sM,!uo@!sM,!uo@!sM,!uo=F!uo-F!uo8!uF8G!t%%G!uFB!sM,!uF@!sM,!uF@!sM,!uF=G!uF-G!uF5!x53!uF'I!t%%I!uFBJ!sM%J!uFB!sM,!uF@!sM,!uF=J!uF-J!uF6!tu8K!t#%K!tuB!sM,!tu@!sM,!tu=K!tu-K!tu3!w;3!tu'M!t#%M!tuBN!sM%N!tuB!sM,!tu=N!tu-N!tu4!tL8O!s}%O!tLB!sM,!tL=O!tL-O!tL1!vA3!tL'Q!s}%Q!tLBR!sM%R!tL?R!tL-R!tL2!s{8S!s{%S!s{?S!s{-S!s{/!uG3!s{'U!s{%U!s{?V!s{-V!s{0!sR5W!sR-W!sR,!tM,!sR-Y!sR-Z!sR,g00oIf!#[Y+fbfaf[f_fZO7!sT$M!#o}6!s%8N!s+'NQ!#p[/!#pO'22!#pD0!s$?S23f[O2g010efd!tm,cfbf\f`f[O7g012>S24Q1;Q1;Q!s/+1=g012XS25f1f0O2S26!wO%f1f^!wH%^Q1@!sC'7!xu%i221npB012!s3$31a!s3$3O2Q!t17Q!s{-_!s{%_Q!sr'!sm'!sh%!wU&!se<!wQ$?fa!se4!sW15f2f0!xu&>f2fb!s]%bQ1@!s@%!sc/!tB+!s`%4!s`-4fd!s`%dQ1@!s@%!{o,25f5f!#_U&>f5fe!sR%eQ1@!s@%!{F,25f7f3!sR+8fh!sR%hQ1@f8f4!sR%g013ip,1vp,1C!t3'Q1KQ1JO2S28!s7'DQ1H!#T='Q1DO2O2S29!sE'!#Le%Q1FO2S2:!s='!#vA'TO2S2!ue&!#@/'Q1QO2S2<!s='!#6z%Q!#u}+!u2$?Q1kQ!#uI+!sQ$!#42%!s=-!#g^$!sW-]!sW0!~B&!s=-!sW,25g015=!|[78O1S2=!{`-2!sW+6UQ1MQ!sC$!s;,7n!sl'!|t%4!s_69E!~>%!s3$:U!s3$!s$1S2>O2S2?O2S2@O2S2AO2S2B!sj&8Q2B!xQ&!s1$1=Q29Q2A!s:&!s1$1=Q2:Q2@!s:&!s1$1=Q2;Q2?!s:&!s1$1=Q2<Q2>!s:&<Q2>g01;e!#Yp+!#5[$!#6#$H!xs/g01=!tf$C!ui$!uf%OO1S2DO1S2EO1S2FO2!yB$!sd$DQ2C!uT%Gg01>WS2HQ1;g01?1!yv$MQ17O1S2IO2S2JQ1kO3S2K!uk&GQ2K!ts&GQ2Kg01?QS2L!th'kp+01G!t7&@!s3$p+0!zL%MQ23!{}%Lg01?kS2N!{W$!sK,3Q!sp,!zq&!sv-2M!#BX%!sL-L!sL8R!sL2V!sL8X!sL2Y!sL8[!sL2\!sL8^!sL'!#6f9A@S2Og01AW!s<%O2S2Pg01B7S2Q!s9%!$/6&1BWS2R!xd&3S2SQ!|Z'!#7/$T!wN$HQ1;p+01IQ1wf1!#ia$!s:'HQ1yQ1z!#7`$O1S2U!#ic&i243le!#7f$4O2i251P!s3$!#i[%!si+GQ1w!#3T'O1S2V!t//FQ1a!#j^4Q2!v4$E!xz0H!xz/H!vT&S2W!xz&g01D!z4$!z+%X!s_%!zj,k!s?$!s1'J!#34&!s+%S2Yp-0!s%%!w3';g01DbS2Zg01EBS2[g01EnS2\g01FZS2]!sI%GCS2^!s1&lS2_Q2_g01HKS2`!uf%aO2S2bQ!sV$Q!sQ$Q2_Q!sD$2S2c!s9'`O2S2dO3S2eO3g01HjS2f!uM$IVS2gQ2[!#nc$!s0%g01J6S2h!tG%JTS2iQ1;f2O2f1Q!s2%3O2S2j!xv$K2S2kQ1;!s^$KPS2lg01L4S2m!s;'L_S2ng01M>S2oQ2og01M^S2pg01N>S2qQ!sQ&Q2nQ!sG$Q!sB%bS2r!tR%OMS2s!u@$!tG$tg01P0S2ug01PWS2v!vr$!#@$%2S2w!tg$Q:S2xO7g01QZS2yQ2oO1Q2l!t<:R<S2z!sB;`S2{!sB7f5O6Q!u79Q!u2$Q2wg01SDS2|g01SkS2}!s<$!u$%!uC$~!s4'!$-@%2S30O3S31O4Q2xO7O7Q!u3AQ!u-9Q!u%:6!u%C31Q2uQ2t!tN6!sx97O6O8O8O8g01TN!sI,pO2S32g01U0f0f!s/$bg01V<S33g01V\S34O2Q2HQ!s6$W<f0f2O2Q34O3dg01Wh!v6$kf1O3O4S35i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#B1$:i2;4__x3!s4$;i2<4__p!sP%<i2=4__p!sP%=i2>4__p!sP%>!~$5Q1>Q23f2O2S36Q1=f4Q1?f3!#Ej$!#3z&1=f6!#3g$f2f3O2!#3^%f8!#3/-!$$Z,9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q21!#4l+KO2Q1>!s0$!#4{%!#4u'J!s<$f[p+01Ff2O9i2?7__arith!vD$?i2@7__sat11!s7$@i2A2R!v%%Af0O1Q2LQ!#;J+!#5s%!#;J9!#6F%2W!#;J?!sL-!#;J=!sL-!#;J=!sL-!#;J=!sL-!#;J?Q!#:f$!#:\1J!#:\5IQ!#:N+!#:G&!#:B7HQ!#:40G!#:49!w'/I!u&%!w':I!#:K-!sQ&2S37!w:@!s[&37!w:@!sL-!w:>!sL-!w:>!sL-!w:VK!w:6J!w:KI!w:2H!w:6!#DM%!w:+!|8$IO3f}Q2XQ2Y!~?-!u$%ZQ2[Q2\!#<[3!s%/aO1S38O1S39O1S3:!#IB$S3;!s\03:O2S3<Q2dO3O3Q2fO2S3=!t03!s[,d!sd18O2S3>Q2cO3O3S3?!si+@!si&!sr+!s852\Q3?!sU&A!sL<!s^8!t[99O2S3BQ2bO3S3CO3S3D!t,&E!uG4<Q3C!t{+F!t1'E!tL4!v%73D!s`&!sT4E!s87!#@b&!s$I!#A0&Q2h!uQ$!s+%iQ1;f4O2f2g01XGS3GQ1;O1O4S3Hf1!sL05O2f3Q!sG+O4S3IQ!#AM%!#=MR!#=2=g01XeS3J!v2$!s+$2wQ!#AP$!#QD/e!#Yo'3KO2O3S3L!sM&2FO2O3Q2uQ2~!#=w%!#@OA~Q2uQ3L!#?tL!st@t!st$0!st&S3MQ!#BxCYHS3N!v`k!uF'!tP,O!#ADA0Q2|Q2w!uv+S3PO6!#BqZ!th@!#D5$4O2S3Q!ts0!tpH}!s2$Q!sm'd!xf%R!u--S!w2FlS3T!uHm}!w8'!za%a!z:'3Q!uPIR!zg$!sl2T!uP%U!zP,!u%:!u@~!|{-2DO1S3V!|~'W!uZh!~'/NQ!t+'!t0%XO2O3!}E-!uEq12Q2E!t=/Y!uGv!t01Z!uG0!x>=!u`u1NQ16O1S3[!t^/\!x1w!t00]!x1e!#8M>NQ!#kc-S3^!uGY!#5J+!w^&!#3E&3P!#OV$O8O8Q32Q35!#NP$!#ND$!#N;$!#N3$!#N'$!#M{&B4__x4!s4$Bi2C4__x5!s4$CQ!#BK1!#D|%HQ1Hf2Q3KO2S3_Q2FO!#jT%>f0Q3_O2O2Q3!#kB&!#Mo$1?f3!#h|$Q21!#fd,>f6f4!sF%4Q1@f6f7O2S3`!#F>1@f4Q1aO2!$?X$!s7$7f8O2S3a!sC&TO2S3b!#FO'!s`03W!s`,!sW'!}f$2!#Ew$!sN+Y!sN6Z!#Ep+!s{1\!sS6]!s{1Hf6Q3^!sN/f6!#Fi,!uw%5!$F9'f7O2!#];0!#Q>KB!s+$Cf0p+01Lp+01M!#fb'!#Hr$1Df7f]p+0!#_4%f2O:!#Py$!#Pn$O!#Pj1!#LO4JO!#LO,!#Hf%2S3c!#LO?!s[&3c!#LO?!sL-!#LO=!sL-!#LO=!sL-!#LOUL!#LO5K!#LOJJ!#LO1I!#LO7!vz7K!vz/K!u=&S3d!vz@!s[&3d!vz@!sL-!vz>!sL-!vz>!sL-!vzVM!vz6L!vzKK!vz2J!vz4!#w6%!vz4L!vz/L!u=&S3e!vz&fo!#Ph5!#L32A!#L&-S3f!#Ka1!#K@$jO4S3g!#K#B!#H'CQ!#G~P!#GQH!#Bw,S3h!#GQyw!#GFY2wQ3QO3S3i!ts-j!tqx~!#<2/S3k!ttBi!uI$!#FT,!#<\'h!#<ZT!#<R$!z#0!#c,$1O2S3l!zz%!#b~$S3mQ1?f2Q!$pt$T!{I+!#<'/4!#<K'!$#N$5!sM%S3n!sG&3f5O2S3o!{g%!#9b$S3pQ1@f3!s|,!ss'!sR$qQ1?f5Q!#<;$!#9}R!#9w$Np+01O!~=%!$:`'_fq!}n$f2O8!#9oEL!}w43e!#5>?!sL-!#5>=!sL-!#5>=!sL-!#5>UN!#5>5M!#5>JL!#5>1K!#5>5!vC7M!#5<-M!u;&S3r!vR@!s[&3r!vR@!sL-!vR>!sL-!vRVO!vR6N!vRKM!vR2L!vR2!#8h/!vR-N!vR/N!u;&S3s!vR&fu!#8h5!#8J,!#8:~!#8:^!#Lb2Q!#TI$!#sA+S3u!#8PD!#7#[!#6RI!#tx53u!#6Rg!#6H$!#6?0QO!#6?1!#5y$!#5p$!#5g'!sL'1=Q!#5^&!#J}$!s?&!#5eXPp+01Q!{8%!$NV'afw!zi$!#5eIV!zt43s!}k@!sL-!}k>!sL-!}kVP!}k6O!}kKN!}k2M!}k4!us7O!}i/O!u9&S3v!v&@!s[&3v!v&@!sL-!v&VQ!v&6P!v&KO!v&2N!v&0!#4m/!v&-P!v&/P!u9&S3w!v&&!#FW71!#pA33B!#mQ&b!#oa0x!#F{&F!#G+,!s/%x!#G5+S3y!#kt1!#k&D!#5m~!#5mFwO3S3z!#5e,{!#5eES!#Ef|!#[GO!u/-!#67+{!#67<S3|!#6:@!s+$CS3}!y?3!#6F4!%?\&!#E^25!#E^+3pO!#6@%1>f3!#X&$>Q3`Q1@!#Ed$O!#6_5!#Xe&!#XDXS3~!#6g$Rp+01S!$Di'!}9%!$T|'c!#EW$Nf2O9!#6pEY!|w43w!#3F?!sL-!#3FUR!#3F5Q!#3FJP!#3F1O!#3F1!uK7Q!#3D-Q!u7&S40!uZ@!s[&40!uZXS!uZ6R!uZKQ!uZ2P!uZ-!#5x/!uZ-R!uZ/R!u7&S41!uZ&fm!#5x%3}Q!yZ'Tp+01U!$Jr'!tq%!$X='efo!tJ$!yZJ\!tY441!vXXT!vX6S!vXKR!vX2Q!vX0!t{7S!vV/S!u5+!u/VU!u/6T!u/KS!u/2R!u/+!x_0!u/-T!u//T!uA+!u/$fk!#;V>!#[2+F!#;h3>Q2e!#;]%Q!#;54!#6]G!yv+Vp+01W!$Q9'!xK&!$\l&gfm!u_$!yvC!wGMV!wG6U!wGKT!wG2S!wG-!tSOW!tS6V!tSKU!tS2T!tS&!$2I%!tSLX!tS6W!tS?!t%MY!t%6X!t%<!$\[8!s~7[!s~6Z!s~6!sp1OQ2PQ!$O@'2f0O4Q!$O;+!t56\Q1wf2!t51[!$O-%!$]M$1!t@1!$]Q/!t=14!t=E^Q1wf4!t=1]!t=&4!t=1!t/65f1!t/4!$QX$1!yO2_Q1wf5!t61^!t6&!$^f$1!#3T-!t627f3!t6:4!t62bQ1w!%FX&!s:'a!t6&!$_J$!t6'!si+!{J3cQ1wf9!si1b!si&9f5!si'!w>&!si$7!si2fQ1wf<!si1e!si&<f8!si+!sZ/gQ1wf=!sZ1f!sZ&=f9!sZ%!v<&!sF'iQ1wf?O1O3g01ZPS42!vO$wf@O!%DV$=Q1>!#5B$!$bK$!s0$Q1@!s:%j!xG&!sv+k!t>&B!%+O$S43!tA$!#D#$i2D3HinpB112D!z:$!wN%>!t?&!u;$!t4+gQ1@!s?-i!t93j!t9&Af=!uQ&!u3%43!u/+Q1wfC!se%j!s~+j!s~&CO1!$ea&!tp%!tc'2!sc,B!tJ+!sc&i!sc&BO1Q4!{=&g01ZnS44fCf?fyfu!t3$g01\!$@F$,1C!s@$;f7O6fqf7fpf0O!#9L$D!vR$f0f1O7i2E1H!s<$E!sB,j!w-%eO7!s@%!$Z$$n20010!s#$12!s/&!sF%i2F2HL!s2$F!sREG4Hin!$ZU$G!sTC!#32$!sL7!%JZ$!sL-5!sLB!#;?$!zy/V!#8d1U!#8d&!sK/W!sK2V!sK$!{72Y!sK%!xy%2V!{&2X!x7+X!{&+Z!yo3[!s~'!#Ku,!zm12!#>6$!ss+WQ1@!s;&Y!st3Z!st%!|g&a!zZ,!sV%Z!sk+Z!sk%f0O2S45!zU=!t6+!s^&Y!s^%Q!$hC&Q44!$l+-fife!t,$fTfa!#U@&!#@~+!$AE$!#U:+!#R>?!#b`$kO2Q2|!$/;,8O1S46O2!#RV&!#`}9!$l5%46O2f0!#AF$!$lH&FO2ef`!vC<[!uc+[Q!v9%i2H1z!v5$Hf0!~g%!$nq0O1g01]g!}8'O2O6!}&/[!}&%!|}3Z!y%%U!|}J!{/$!sD-211000!s'$!sf&!sF%1!sF~!sF~!sF?Q21ei2I3Fa!#?+$Ii2J3Fa!#FX$J!vV?212Ei2K2_!#5C$Ki2L4Am_S!s4$L!s`+1!s`5!#4c$M4Am_Z!s4$M!sTEN4Am_N!s4$N!sTEO4Am_F!s4$O!sTEP4Am_C!s4$P!sT?!uh%Q3Hx!sa%Qi2R3Ha!s3%R!#7MDS2n!s2%S!#6}Bi2T2!s~&T!sR=i2U1e!te$Ui2V2Hi!s2$Vi2W3N1!sd%Wi2X2N!#Lo$X!tpEY2N!#MI$Y!sREZ2N!|l%Z!sRE[2N6!s2$[!wTE\2N!$:H$\!sRE]2N!$;&$]!sRE^2N!$b7$^!sRE_2N!{u%_!sRE`2N!|<%`!yRBT!sL$Ki2a2H!#8Y$a!sX'1!t+9DQ1BQ1AO1ei2b2Hx!s;$b!s+$0i2c3Hrd!s3$c!s+$!u$%3i2d2HR!s2$di2e2H!{@%ei2f1g!s1$fi2g2h!sn%gi2h1M!s1$ho").
Qed.

  (** a store inside the record keeps LMEMA *)
  Lemma lmemA_hfp : forall (w : iw) hb g (M : word -> option byte) (a : Z) (bs : list byte),
    LMEMA v w M -> hctxA v RNG hb g -> hrepA6 M H hb g ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> hfpA6 H hb g x) ->
    (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> M x <> None) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw a) bs).
  Proof using C.
    intros w hb g M a bs HM HC HR Hin Hmap Ha Hab Hput.
    pose proof (ia_am v C) as (Am_C & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    apply (lmemA_agree v w M _ [(a, Z.of_nat (length bs))] C HM HA (fun x Hx => wbytes_grows _ _ _ x Hx)); [| | | exact Hput].
    - apply mem_inv_wbytes; [exact (la_inv _ _ _ HM) | lia | lia |]. intros y Hy. apply Hmap. lia.
    - intros a' n' Hrd y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      exact (ia_rd_hfp M hb g HC HR a' n' Hrd y (Hin y Hy') Hy).
    - pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hy'. cbn [in_franges] in Hy'. destruct Hy' as [Hy'|[]].
      destruct (hfpA6_amem M H hb g y HR (Hin y Hy')) as (a0 & n0 & Ha0 & Hy0).
      exact (client_not_shadow CS IA_CSTK a0 n0 y Am_C Ha0 ltac:(unfold IA_CSTK; lia) Hy0 Hy).
  Qed.

  (** a store in the state or in the record is one of MFRAMEAH's *)
  Lemma mfah_wb : forall hb g p (M0 M : word -> option byte) (a : Z) (bs : list byte),
    MFRAMEAH v hb g p p M0 M ->
    (forall x, a <= x < a + Z.of_nat (length bs) -> (S <= x < S + 7176) \/ hfpA6 H hb g x) -> 0 <= a ->
    a + Z.of_nat (length bs) <= 2 ^ 64 -> MFRAMEAH v hb g p p M0 (wbytes M (zw a) bs).
  Proof using.
    intros hb g p M0 M a bs (Hp & HG & HE) Hin Ha Hab.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7 A8 A9. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7 A8 A9) | lia | lia |].
    intros Hx. destruct (Hin _ Hx) as [Y|Y]; [exact (A5 Y) | exact (A8 Y)].
  Qed.

  (** the record across a store in the state *)
  Lemma hrepA6_S : forall hb g (M : word -> option byte) (a : Z) (bs : list byte),
    hctxA v RNG hb g -> hrepA6 M H hb g -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    hrepA6 (wbytes M (zw a) bs) H hb g.
  Proof using C.
    intros hb g M a bs HC HR H1 H2.
    pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof HR as (Hh0 & _ & _ & _ & Ham & _).
    assert (HA : agree_out [(a, Z.of_nat (length bs))] M (wbytes M (zw a) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros y Hy. cbn [in_franges]. lia. }
    destruct HC as (HD & _).
    apply (hrepA6_agree _ M _ H hb g HR HA (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hin Hfp. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (HD x Hfp) as (_ & _ & _ & N4 & _). apply N4. lia.
    - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng a (Z.of_nat (length bs))) by (unfold amem_rng in *; lia).
      exact (client_not_shadow H 80 a (Z.of_nat (length bs)) y Ham Am1 ltac:(lia) Hin Hy).
    - apply (obufs_shA_of _ M H hb g HR). intros q o Bo _.
      apply (obuf_shA0_client _ M q o Bo). intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact Am_S | lia].
  Qed.

  (** the record after comment[i] := b *)
  Lemma hrepA6_stc : forall hb g (M : word -> option byte) l i b,
    hctxA v RNG hb g -> hrepA6 M H hb g -> gzh_comment g = Some l -> 0 <= i < zlength l -> 0 <= b < 256 ->
    hrepA6 (wbytes M (zw (hba_c hb + i)) (Z_to_le_bytes 1 b)) H hb (gzh_set_comment g (Some (buf_upd l i [b]))).
  Proof using.
    intros hb g M l i b HC HR Ec Hi Hb.
    destruct HC as (_ & Sx & Sn & Sc & _ & _ & _ & P1 & P2 & P3 & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd]. cbn [gzh_comment gzh_set_comment] in *. subst gc.
    cbn [gzh_extra gzh_name gzh_comment] in Sx, Sn, Sc, P1, P2, P3.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done optrA] in *.
    pose proof Bc as Bc0. cbn [obufA] in Bc0. destruct Bc0 as (P0' & P1' & P2' & P3' & P4' & _).
    set (M1 := wbytes M (zw (hba_c hb + i)) (Z_to_le_bytes 1 b)).
    assert (HA : agree_out [(hba_c hb + i, 1)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros a Ha; rewrite ?length_Z_to_le_bytes' in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall x, M x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows, Hx).
    unfold sep in Sc.
    assert (DS : forall a n, H <= a -> a + n <= H + 80 -> disj_franges [(hba_c hb + i, 1)] a n).
    { intros a n A1 A2 y Hy Hin. cbn in Hin. unfold zlength in *. lia. }
    assert (FC : forall y, in_franges [(hba_c hb + i, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists (hba_c hb), (zlength l). cbn [in_franges] in Hy. split; [exact P4' | lia]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(hba_c hb + i, 1)] M M1 H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      assert (Am1 : amem_rng (hba_c hb + i) 1) by (unfold amem_rng in *; unfold zlength in *; lia).
      exact (client_not_shadow H 80 (hba_c hb + i) 1 y Ham Am1 ltac:(lia) Hin Hy). }
    repeat match goal with
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ M M1); [exact HA | apply DS; cbn; lia | lia | cbn; lia | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bx FC)].
      intros a Hin Hbx. cbn in Hin. destruct gx as [lx|]; cbn in Hbx, P2; [| contradiction]. unfold sep, zlength in *. lia.
    - eapply obufA_agree; [exact Bn | exact HA | exact Hg | | exact (obuf_shA0_client _ M _ _ Bn FC)].
      intros a Hin Hbn. cbn in Hin. destruct gn as [ln|]; cbn in Hbn, P3; [| contradiction]. unfold sep, zlength in *. lia.
    - exact (obufA_st1 M (hba_c hb) l i b Bc Hi Hb).
  Qed.

  (** hctxA with the comment kept *)
  Lemma hctxA_setc : forall hb g o, hctxA v RNG hb g -> ZiHdKept.hbuf_kept (gzh_comment g) o ->
    hctxA v RNG hb (gzh_set_comment g o).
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

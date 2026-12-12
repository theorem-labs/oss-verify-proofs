(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Fb: the output-budget laws for a block flush and for the block functions' tail ([DeflateBlk.deflate_tail])

    For the four modes that buffer symbols (huff, rle, fast, slow): a flush of a block with a symbol does not raise
    [E_Pot.EG] ([EG_fboW], [EG_bflush0]); the tail raises it by at most 5, and only when it ends the stream
    ([EG_tail]: finish_started / finish_done, after which deflate_blocks sets FINISH_STATE and [Rres] drops by 5). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeFB RefDeflSafeI1 RefDeflSafeI6 RefDeflSafeL2
  RefDeflSafeLF BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzDA Require Import E_Pot.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_E_Fb () := KReplay.lz_vm "##bPI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1Z<DeflateState5cstrm00!szo=d!s3%_state00I47Corelib7Numbers7BinNums1Z!tHd=RefDeflSafeI14C0OK00C!szo2DC!u8,4Init5Logic3and!t9tD!v,p2SV!wE/!u3-2eq!u2d!xc0:ds_pendingK!x^?1C!vj8not!vhp5dmode!uWo9ds!{7$us!s|o<FINISH_STATEC56Stdlib6ZArith6BinInt1Z2l!uAp;!uA$rstart!vAsw_siz!t|a4GzDA5E_Pot2EG!yF29Datatypes3fst!|<b9!u4&Lz;block!#4`&!v3b:!s}&Blk<!#5b&tail!|~pset_insert!yM<3addI!v];4bool!uab!wp$4E_Fb4efin!wq=snd!~t@2!sD=8positive01!sKG!spH3!#6diateRel3dwf!#:fq2DX!#9QoL2=DD_!yI,K!y+<list01I4!yi&9micromega:ZM!s1';!y~%!ta$!#9V3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKin!|v>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A1!sF<6option02!wG<8B!uI&C!zt@CZ!sT$Checker_sou!#4C-!#AR1!t^=!#66$1!t:A=!t:0C!zf<4find!#A/o7SV_strm!#9bn7!#>n$m!#8zi7EG_fboW!#56nF6DX_DXX!szp;DC_fb_entry!y@83and01C!#?kj@flush_!#?q$only!#=p<eqb!tEb>!tE&Overlay4nsym!t><8eqb_spec!tCb6ZIface8Z_!#Fv$!#64;7reflect!#9U>prod!sF>!#3?&!#CTm;!wg-K!tfA1K!#Eqw4!#BB;4negb!#JDsym_next!uCy2!#Or78eq_ind_r!uCo<cs_avail_out!#9bC!x'z3!s}y1!#CTA!#A|6!#CT:2!#>0C5Psatz06!sOK!#>8<3nat!sEC1!u2N!#@_E3!#@_H1!#9=o?!#7}-eq'!#?AA2!#7+;7eqb_neq!#>oo5dx_sn!#9`<mul".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the block states after which deflate_blocks sets FINISH_STATE *)
Definition efin (bs : block_state) : bool := block_state_eqb bs finish_started || block_state_eqb bs finish_done.

Lemma EG_fboW : forall c0 x last, C0OK c0 -> dwf x -> SV c0 x -> DXX x -> fb_entry x last -> ds_status x <> FINISH_STATE ->
  dmode x <> 0 -> EG (flush_block_only x last) <= EG x + (if nsym x =? 0 then 5 else 0).
Proof.
  intros c0 x last HC D V XX FE Hst Hm.
  pose proof (flush_block_only_factsW c0 x last FB_CALL_ok HC D V XX FE Hst Hm) as F. cbv zeta in F.
  destruct F as (_ & _ & _ & _ & EPF & Estr & Elook & Ebs & _ & _ & Esn & _ & _ & Enin).
  destruct (FB_CALL_ok x last FE) as [_ FP].
  exact (EG_fbo x last FE FP (sv_aout _ _ V) (fe_lbs _ _ FE) EPF Estr Ebs Elook Esn Enin).
Qed.

Lemma EG_bflush0 : forall s7 (bf : bool), (bf = true -> EG (flush_block_only s7 0) <= EG s7) ->
  EG (fst (st_bflush0 s7 bf)) <= EG s7.
Proof.
  intros s7 bf H. unfold st_bflush0. destruct bf; [| cbn [fst]; lia].
  specialize (H eq_refl). rewrite flush_block_eq'. revert H. generalize (flush_block_only s7 0). intros sf H.
  destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst]; exact H.
Qed.

(** the tail after [set_insert s v], from a state with no lookahead left (the kit's [huff_tail] and its siblings'
    entry; huff and rle insert 0, fast and slow [min strstart 2]) *)
Lemma EG_tailv : forall c0 s v fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= v <= ds_strstart s -> v <= ds_w_size s ->
  EG (fst (deflate_tail (set_insert s v) fl)) <= EG s + (if efin (snd (deflate_tail (set_insert s v) fl)) then 5 else 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_E_Fb ()) [] "#$6Jp%1p%2p%3p'2g0000S10g001DS11g002`S12Q12g003>f3O1g004Rf4f3O2g005bS13g006=S14f4!sE$7MS15f5f4!sH$8_S16!sg%99S17f5!sK$:PS18O3g00:nS19Q!sJ';GS1:f6O1Q18O3O1Q!sB-<ZS1;f7!sf$>0S1<!sG%3g00?IS1=Q18f7O2Q1=f7g00?eS1>f8O1O2!s;%8g00A=S1?f9O1!s9$g00BSS1@g00C^S1AQ!uj$D;S1Bg00ERS1Cg00FiS1Df:f9O2f8O2S1EO!v#%H@S1FQ1@f:!s5%]S1G!ty%I=S1Hg00JIS1IQ11Q1BQ!s]+JfS1Jg00KDS1Kg00KiS1Lg00LNS1MO1O1S1NO1S1OQ18n010!s#$20000O2O2pB1000!s+;f0Q14!v^%3g00M3S1P!vQ&NFS1Qf7O1Q15f9f8O2!vx%Q17f9!w7&!w5+Q1:f:!wL5Q1;f;O1Q!wB+Q!w=%;!w$%;Q1>f<!w8,<Q1?f=!w3&Q1@Q!w%$!v'$CQ1Df>f=O2f<O2S1R!sw%!vm$>O1Q!vh$Q1HQ!v^,!sI&!v5W!v;,P!ub%Q!uT%5f<!u2%!v#'<!v#7=!v#9>!v#6>!uo%>Q1>f?!v#,?Q1?f@!v#%DfAf@O2!z&%OXfBfAf8f7Q!|v'Q3S1Sg00QSS1T!x$$R?S1UQ!s3'_S1V!sP%S=S1WQ12f2O2f1g00S[S1XQ12O1O4S1Yg00T9S1Z!s8$g00TWS1[g00U;S1\!s;'UfS1]g00VES1^Q1^g00VeS1_g00WES1`Q!sQ&Q1]Q!sG$Q!sB%iS1a!sB:XMS1b!tq%Y8S1c!uQ$!|H$dg00Y[S1eg00ZBS1f!sA$MO2S1gO4g00ZeS1hO7Q!t&9Q!s}$Q1gQ1eQ!sc&LQ!|C$2S1iO4Q1hO7S1jO7S1kg00[ES1lQ1^O1Q1kO8g00[g!t#,_O2S1mg00\If0f2g00];S1nQ1Gg00]US1o!y1&Gg00^5f0f!x=$oO3dg00^a!uN%f1O3O4S1pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!x{%!ym,0O2S1qQ1=f0f!ub$rO!sD-!|n%f1f2O2S1s!{s-123!s+$4f0Q1>fCO1fBf3O3i257__arith!t[$5!t?'S!y}$Q!z,&Q1YQ!yU&Q1[!wX9jQ!w$+jO8Q1mQ1!uf%0!ul%!uc%!u[%!uS1rQ1s!tx9?!tx&2O3!tm%O6!ud$PQ1DfBfAO2S1tO1Q1QQ1t!|d%!sD'CfBO2S1u!sD&!s-$!#4%2f2!sK%v!#3z,DO!#3z7v!#3z>f0!tC&EfDO2!t@&DfFfEO!|j%_@fHfGf5Q1nQ10g00`US1wf5O1O2f;O5Q15fHf5O2!sG$2Q1@fH!uE%!#3j$@!#7p$!s<%3!y$'!xv%Q1J!{`&O2S1xg00aifLf9f1fHf5f3g00c8f9!#<u%dL!sB'g00eeS1y!vQ%!#5d&!#;X%5fLf9O2Q1y!sB1f5f4O4f3O4f>f=f0O8f<f=O:i262Hl!xE$6i274last!s4$!#4}$x!wB%g00f@S1zf9f1!vF%!w9$9!w9'g00gZS1{g00h7S1|!#:,&2!#8;C127g00iJS1}!uP$ilS1~!ug$k;S20!vf%fHQ1~O3Q1{!s0%!}{${fI!s2$Q1GQ!sO+J!sO&!yG2Gg00k^S21!s7%O2S22f1Q!s6$g00l>S23Q1BO1Q22g00l`S24f<!wg,S25Q!sH$Q22f0g00n6S26!ss%f2f0O4S27Q!s8+1g00nVS28O4i281ri292bsn10112800021012900S29i2:1xi2;1sn200112:00012012;128!tp%Q!tk,!uc$!s:/O2S2:g00omS2;Q1{g010KS2<!#;N&2S2=O1Q!uE%8O2!ts&!sd&f<!~Z$BO1O4!wk1!ue-Q!uQ211cS2>O4!uF7?!u<7!t$1S2@!}l-N!}l8!sI'!}l:1!x\&K!x\$S2Ag013:S2BQ2:!uW1Q1z!x61C!v`$!sC'{g013XS2DQ1wQ2CO1!vS&g0151S2E!yS%!t`$;Q1{!so'!sJ$O1g015SS2Fg016jS2G!u^3HO2S2I!w$'!u>24Q2:!zf3!x\3f0Q29!vp7S2J!vb-O!vb9J!vb?i2<1p!~G$<f4!uN,!#942!#?r$!#99+!#?37!#>&AdQ1eQ!#?&%!wO,K!#>&&2L!sfA2KQ1eQ!sV+O7!#:@:!#<='!t5/M!s9$!uU'!#6o+f!sa%5O!#FW&2C!vn+<!vn,{Q1|!|Y+!vj;!sM&!#E;%2S2N!se$G!xM'zf?!tI-!t4'?!t4'f0!t#7S2O!#ER%!sL&!x98Q1OO2i2=3FBOpB112=f0!tE,>!v$/PO1S2Q!#Ho-!t/&!xbC!xK@!xE%OO2S2R!wn$R!wn&!wl==!u?$O!wJ,!zE$=Q1=Q!tn18!tnfd!tcM8!tc6i2>1bn0112>!w9$101f1O!s\%>!wb+Q2N!wc<!}D$=Q1@f0!xi5!yP&?O!ywE2DQ1wf1!#4Q'S2S!y|1!#3K'!#7_%!#5?,f0Q!#46:!#8$+4!#:e$T!s8,3Q28!#858U!#4+,TO!#4+7U!#BVB2!s%+g018AS2VQ1Tg018aS2Wg019MS2X!sD%:6S2Y!s1&_S2ZQ!s%$g01;>S2[O1O1S2\O1O2Q!sX$Q!sS$Q2\!s73ZQ!sT$!s6+[O2O3O3S2]O3g01;]S2^!z0,O3!z2,V!tx$!s+%!z>%f!s6+WQ12f3O2S2_f4!sE'O4O4f!s_94!sY&4O2O4!sX1!#HzC!#MkCg01<IS2`!s7$!#Mv'N!~a%a!s9'K!s<$K!~z%1!sC%bO3!|4+!#J-&!tTV2b!}$2!sr_ag01<lS2cQ!#P&+2d!sz,!#PrD!v$&iQ2R!uV+O8O8!#LWHi2?4__x!s4%?i2@4__x4!s4$@Q!{$-!#IF%Ff!xw$O!s6$4!~]&6!xZ$f3O3Q1=f3Q1F!sA&!#XA9!#M^'!s+$?!s+$@f0!#37/B!~c+e!#928fQ1@!sL%!}W&@f3O1f2f4f;O7!#58$S2g!#3B3!#FR'Q2HO4S2h!~G-SO!~G8h!~G?eQ!t3A8O4S2i!t3Ei!t3@!#7G%1!#7G$!#7C$!#7f&A2sf!s2$AQ2Pf1O2i2B1K!sJ$B!s+$=Q25g01=SS2j!#DZ-O6i2C1F!sb$C!#7c$9Q2AO1Q1}Q!#H/,!#KC'!s;-3Q2=!#7]%<!#>V'Q!#Ko,Q2<!#;&&3!#D4B!s^$:Q2;f1!#I@$@!xj&k!#IC1@!#IC+S2l!#862!#Hi7S2m!wC-R!wC9m!#H[FQ2<!#:f&3S2n!{~'!#W5T!~2B!~j/!~gX1d!~g+S2o!#X?P!~&$0f1!~&%1!~P$!wS&p!#ZS:!{:&@fAO1f:!#X^&!{{<@Q2>O4S2q!w^Eq!}0A!ymKQ1oO1Q2kQ!yJLr!tjEr!tj@i2D2N0!vz$D!|i+nO1Q!#O%9!{X'sQ!#N|/!#AK$Q2s!#AL'Q!#Nr58!#Nm%Q2FQ!#Nc4tO2S2u!#Nca!vF:v!#5/D!#]5?!#N^%8!u:$!#NY|d!|]'2L!#MtG!w-$M!#MZ6s!ue+@O!#Fa0@O!#FaB!#d^'6!s_${f1f0O2g01?0S2w!#l?,f2f1O3O1S2x!}$%!s@,1f0!vn%!sj'2f1O2Q2wO3!sQ%S2yQ2x!sF,3f2!sF0g01?P!tH%f0!xC$!tv%1!tw$000i2E1y!w^$E!s+$:!u/&2y!~P$E!s+$:f0!#=<+g01@1fBf=!#>K&Q2<fBO1g01ADS2zQ1J!#Bi+S2!#=v&O2O3!#a|&|fCO!#6X&|f4Q2B!sm$zQ!sT%D!#a1$!#4N'!sP$i2F1z!tq$F!sV&18!sJ+!sb%f0O2!sR$!sM&!#cI%!|x$}!t#&f0O6Q2<!s1$1O6O1i2G1N!sW$G!}l$|O1ei2H3Esn!x|$HO3i2I1H!s3$I!w0+Q1|fA!}[+wO3!tc$GQ2w!sF$!u^%8Q2O!t\&>Q2}Q2e!tM$!sD,f!s^&2!yr0C!yr>!sL$!#Rn&D!uS&~O!#g[,f!|y,!#7t$!tB%!sZ'C!#3D&!sW%!t:'!#O?8E!sD,!#N]Q!#409Q!#NN1!#_]830!#3o,ZO!#3o6!sI'!#NND2VQ1TQ2WQ2]Q!#L}U2_f3!#Ls2!s4'!#LMd!#=]%2a!#=]-!#K&B!#JP,2o!#IqJ!s+$?!v5,1=f0Q2p!#IH'3f!}W$=f2Q1Ff3!xe&!#IB@!#>M$HO1!wn+!#He&AO5!#6J$S31!#GV>tO4S32!x\-Y!x\92!#>Y@!t3A>O4S33!t3E3!#HcY!s+$AQ2~f0O2!#HR$!#34$i2J2N!#3M$J!s>%Q2kQ2j!#>>%!}M,!#@bD2w!#@bP34!#@bC!sI'!uf:!#@\+i2K1ei2L1nn10212>12801021112K1112L!v+'2128!s^$Cf0O1!sTG!ux31Cf8fHO2S35!u7-J!u795!u7B212=i2M4EGs!#{%$Mi2N3V!s3&Ni2O3X!#r}%Oi2P3D!s3&!#;x%!#;v/!s/&i2Q1a!se$Qi2R2!sq&Ri2S3Hws!sd$Si2T3Hs!s3%Ti2U3H!s~&Ui2V2Hm!s2$Vi2W2H!#i%$Wi2X1V!s1$Xi2Y1X!s1$Yi2Z1D!s1$Z!t_21!t_,!sF$I!sFCi2[2HC!s2$[i2\2f!#uy$\i2]1v!s1$]!s+$;i2^2c!s[%^o").
Qed.

Lemma EG_tail : forall c0 s fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= ds_strstart s -> 0 <= ds_w_size s ->
  EG (fst (tail0 s fl)) <= EG s + (if efin (snd (tail0 s fl)) then 5 else 0).
Proof. intros c0 s fl HC HD Hp Hm Hst Hss Hws. exact (EG_tailv c0 s 0 fl HC HD Hp Hm Hst ltac:(lia) ltac:(lia)). Qed.

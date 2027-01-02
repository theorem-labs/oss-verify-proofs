(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Fb: the output-budget laws for a block flush and for the block functions' tail ([DeflateBlk.deflate_tail])

    For the four modes that buffer symbols (huff, rle, fast, slow): a flush of a block with a symbol does not raise
    [E_Pot.EG] ([EG_fboW], [EG_bflush0]); the tail raises it by at most 5, and only when it ends the stream
    ([EG_tail]: finish_started / finish_done, after which deflate_blocks sets FINISH_STATE and [Rres] drops by 5). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeFB RefDeflSafeI1 RefDeflSafeI6 RefDeflSafeL2
  RefDeflSafeLF BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_E_Fb () := KReplay.lz_vm "##hkI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm00!t1~=d!s3%_state00I47Corelib7Numbers7BinNums1Z!tWs=RefDeflSafeI14C0OK00C!t1~2DC!uV,4Init5Logic3and!tH~!tH$D!vZ~12SV!x%/!uQ-2eq!uPs!yV0:ds_pendingK!yQ?1C!w?8not!w=~15dmode!uu~9ds!|H$us!t3~<FINISH_STATEC56Stdlib6ZArith6BinInt1Z2l!u_~e;!u_$rstart!vn~9ds_w_siz!uBp4GzDA5E_Pot2EG!zH29Datatypes3fst!}\q9!uR&Lz;block!#6d&!v`q:!t4&Blk<!#7u&tail!~U~:set_insert!zO<3addI!w2;4bool!v#q!xT$4E_Fb4efin!xU=snd!#4Z?2!sD=8positive01!sKG!spH3!#8hxateRel3dwf!#=N~I12DX!#<&~L2=DD_!z,,K!yh<list01I4!zM&9micromega:ZM!s1';!zb%!tp$!#;x3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKin!}Z>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A1!sF<6option02!wG<8B!uI&C!zt@CZ!sT$Checker_sou!#4p-!#Ct1!t^=!#6r$1!t:A=!t:0C!zf<4find!#CB~7SV_strm!#:d}7!#@c$m!#9|x7EG_fboW!#5r}F6DX_DXX!t1~F;DC_fb_entry!z383and01C!#Aoy@flush_!#Au$only!#?V<eqb!tTq>!tT&Overlay4nsym!tM<8eqb_spec!tRq6ZIface8Z_!#I|$!#7T;7reflect!#:u>prod!sF>!#4_&!#Ev|;!x<-K!tuA1K!#HY~!#HY&4!#DU;4negb!#Mh~ds_sym_next!ua~!ua,2!#T178eq_ind_r!ua~<cs_avail_out!#;uC!xg~!xg-3!t4~!t4,1!#F,A!#DU6!#F,:2!#@aC5Psatz06!sOK!#@i<3nat!sEC1!u2N!#C8E3!#C8H1!#;2~?!#9c-eq'!#B%A2!#8[;7eqb_neq!#AW~5dx_sn!#;U<mul".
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
  ltac2:(KReplay.run1z (kr_t_E_Fb ()) [] "#$6Jp%1p%2p%3p'2g0000S10g001SS11g003>S12Q12g003\f3O1g005?f4f3O2g006^S13g0079S14f4!sE$8XS15f5f4!sH$:9S16!sg%:SS17f5!sK$<9S18O3g00<WS19Q!sJ'=0S1:f6O1Q18O3O1Q!sB->RS1;f7!sf$@7S1<!sG%3g00A_S1=Q18f7O2Q1=f7g00B;S1>f8O1O2!s;%8g00CbS1?f9O1!s9$g00EGS1@g00FaS1AQ!uj$G>S1Bg00HdS1Cg00JJS1Df:f9O2f8O2S1EO!v#%L0S1FQ1@f:!s5%MS1G!ty%LmS1Hg00NHS1IQ11Q1BQ!s]+NeS1Jg00OCS1Kg00OhS1Lg00PMS1MO1O1S1NO1S1OQ18n010!s#$20000O2O2pB1000!s+;f0Q14!v^%3g00Q2S1P!vQ&RTS1Qf7O1Q15f9f8O2!vx%Q17f9!w7&!w5+Q1:f:!wL5Q1;f;O1Q!wB+Q!w=%;!w$%;Q1>f<!w8,<Q1?f=!w3&Q1@Q!w%$!v'$CQ1Df>f=O2f<O2S1R!sw%!vm$>O1Q!vh$Q1HQ!v^,!sI&!v5W!v;,P!ub%Q!uT%5f<!u2%!v#'<!v#7=!v#9>!v#6>!uo%>Q1>f?!v#,?Q1?f@!v#%DfAf@O2!z&%T5fBfAf8f7Q!|v'U_S1Sg00V?S1T!x$$VkS1UQ!s3&WKS1V!sP%WiS1WQ12f2O2f1g00XGS1XQ12O1O4S1Yg00XeS1Z!s8$g00YCS1[g00YgS1\!s;'ZRS1]g00[1S1^Q1^g00[QS1_g00\1S1`Q!sQ&Q1]Q!sG$Q!sB%US1a!sB:]9S1b!tq%]dS1c!uQ$!|H$dg00^GS1eg00^nS1f!sA$MO2S1gO4g00_QS1hO7Q!t&9Q!s}$Q1gQ1eQ!sc&LQ!|C$2S1iO4Q1hO7S1jO7S1kg00`1S1lQ1^O1Q1kO8g00`S!t#,_O2S1mg00a5f0f2g00agS1nQ1Gg00bAS1o!y1&!s6$af0f!x=$oO3dg00cM!uN%f1O3O4S1pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!x{%!ym,0O2S1qQ1=f0f!ub$rO!sD-!|n%f1f2O2S1s!{s-123!s+$4f0Q1>fCO1fBf3O3i257__arith!t[$5!t?'S!y}$Q!z,&Q1YQ!yU&Q1[!wX9jQ!w$+jO8Q1mQ1!uf%0!ul%!uc%!u[%!uS1rQ1s!tx9?!tx&2O3!tm%O6!ud$PQ1DfBfAO2S1tO1Q1QQ1t!|d%!sD'CfBO2S1u!sD&!s-$!#4%2f2!sK%v!#3z,DO!#3z7v!#3z>f0!tC&EfDO2!t@&DfFfEO!|j%clfHfGf5Q1nQ10g00ePS1wf5O1O2f;O5Q15fHf5O2!sG$2Q1@fH!uE%!#3j$@!#7p$!s<%3!y$'!xv%Q1J!{`&O2S1xg00g3fLf9f1fHf5f3g00hQf9!#<u%j4!sB'g00k\S1y!vQ%!#5d&!#;X%5fLf9O2Q1y!sB1f5f4O4f3O4f>f=f0O8f<f=O:i262Hl!xE$6i274last!s4$!#4}$x!wB%g00l7S1zf9f1!vF%!w9$9!w9'g00m`S1{g00n=S1|!#:,&2!#8;C127g00o_S1}fHg010AS1~O2g011_S20!vf%fHQ1~O3Q1{!s0%!}{${fI!s2$Q1GQ!sO+J!sO&!yG2Gg012BS21!s7%O2S22f1Q!s6$g012bS23Q1BO1Q22g013DS24f<!wg,S25Q!sH$Q22f0g014iS26!ss%f2f0O4S27Q!s8+1g015IS28O4i281ri292bsn10112800021012900S29i2:1xi2;1sn200112:00012012;128!tp%Q!tk,!uc$!s:/O2S2:g016oS2;Q1{g017MS2<!#;N&2S2=O1Q!uE%8O2!ts&!sd&f<!~Z$BO1O4!wk1!ue-Q!uQ394S2>O4!uF7?!u<7!t$1S2@!}l-N!}l8!sI'!}l:1!x\&K!x\$S2Ag01:ZS2BQ2:!uW1Q1z!x61C!v`$!sC'{g01;8S2DQ1wQ2CO1!vS&g01<`S2E!yS%!t`$;Q1{!so'!sJ$O1g01=BS2Fg01>hS2G!u^3HO2S2I!w$'!u>24Q2:!zf3!x\3f0Q29!vp7S2J!vb-O!vb9J!vb?i2<1p!~G$<f4!uN,!#942!#?r$!#99+!#?37!#>&AdQ1eQ!#?&%!wO,K!#>&&2L!sfA2KQ1eQ!sV+O7!#:@:!#<='!t5/M!s9$!uU'!#6o+f!sa%5O!#FW&2C!vn+<!vn,{Q1|!|Y+!vj;!sM&!#E;%2S2N!se$G!xM'zf?!tI-!t4'?!t4'f0!t#7S2O!#ER%!sL&!x98Q1OO2i2=3FBOpB112=f0!tE,>!v$/PO1S2Q!#Ho-!t/&!xbC!xK@!xE%OO2S2R!wn$R!wn&!wl==!u?$O!wJ,!zE$=Q1=Q!tn18!tnfd!tcM8!tc6i2>1bn0112>!w9$101f1O!s\%>!wb+Q2N!wc<!}D$=Q1@f0!xi5!yP&?O!ywE2DQ1wf1!#4Q'S2S!y|1!#3K'!#7_%!#5?,f0Q!#46:!#8$+4!#:e$T!s8,3Q28!#858U!#4+,TO!#4+7U!#BVB2!s%+g01@NS2VQ1Tg01@nS2Wg01AZS2X!sD%BCS2Y!s1&lS2ZQ!s%$g01CKS2[O1O1S2\O1O2Q!sX$Q!sS$Q2\!s73ZQ!sT$!s6+[O2O3O3S2]O3g01CjS2^!z0,O3!z2,V!tx$!s+%!z>%f!s6+WQ12f3O2S2_f4!sE'O4O4f!s_94!sY&4O2O4!sX1!#HzC!#MkCg01DVS2`!s7$!#Mv'N!~a%a!s9'K!s<$K!~z%1!sC%bO3!|4+!#J-&!tTV2b!}$2!sr_ag01E9S2cQ!#P&+2d!sz,!#PrD!v$&iQ2R!uV+O8O8!#LWHi2?4__x!s4%?i2@4__x4!s4$@Q!{$-!#IF%Ff!xw$O!s6$4!~]&6!xZ$f3O3Q1=f3Q1F!sA&!#XA9!#M^'!s+$?!s+$@f0!#37/B!~c+e!#928fQ1@!sL%!}W&@f3O1f2f4f;O7!#58$S2g!#3B3!#FR'Q2HO4S2h!~G-SO!~G8h!~G?eQ!t3A8O4S2i!t3Ei!t3@!#7G%1!#7G$!#7C$!#7f&A2sf!s2$AQ2Pf1O2i2B1K!sJ$B!s+$=Q25g01E`S2j!#DZ-O6i2C1F!sb$C!#7c$9Q2AO1Q1}Q!#H/,!#KC'!s;-3Q2=!#7]%<!#>V'Q!#Ko,Q2<!#;&&3!#D4B!s^$:Q2;f1!#I@$@!xj&k!#IC1@!#IC+S2l!#862!#Hi7S2m!wC-R!wC9m!#H[FQ2<!#:f&3S2n!{~'!#W5T!~2B!~j/!~gX1d!~g+S2o!#X?P!~&$0f1!~&%1!~P$!wS&p!#ZS:!{:&@fAO1f:!#X^&!{{<@Q2>O4S2q!w^Eq!}0A!ymKQ1oO1Q2kQ!yJLr!tjEr!tj@i2D2N0!vz$D!|i+nO1Q!#O%9!{X'sQ!#N|/!#AK$Q2s!#AL'Q!#Nr58!#Nm%Q2FQ!#Nc4tO2S2u!#Nca!vF:v!#5/D!#]5?!#N^%8!u:$!#NY|d!|]'2L!#MtG!w-$M!#MZ6s!ue+@O!#Fa0@O!#FaB!#d^'6!s_${f1f0O2g01GLS2w!#l?,f2f1O3O1S2x!}$%!s@,1f0!vn%!sj'2f1O2Q2wO3!sQ%S2yQ2x!sF,3f2!sF0g01Gl!tH%f0!xC$!tv%1!tw$000i2E1y!w^$E!s+$:!u/&2y!~P$E!s+$:f0!#=<+g01HMfBf=!#>K&Q2<fBO1g01IoS2zQ1J!#Bi+S2!#=v&O2O3!#a|&|fCO!#6X&|f4Q2B!sm$zQ!sT%D!#a1$!#4N'!sP$i2F1z!tq$F!sV&18!sJ+!sb%f0O2!sR$!sM&!#cI%!|x$}!t#&f0O6Q2<!s1$1O6O1i2G1N!sW$G!}l$|O1ei2H3Esn!x|$HO3i2I1H!s3$I!w0+Q1|fA!}[+wO3!tc$GQ2w!sF$!u^%8Q2O!t\&>Q2}Q2e!tM$!sD,f!s^&2!yr0C!yr>!sL$!#Rn&D!uS&~O!#g[,f!|y,!#7t$!tB%!sZ'C!#3D&!sW%!t:'!#O?8E!sD,!#N]Q!#409Q!#NN1!#_]830!#3o,ZO!#3o6!sI'!#NND2VQ1TQ2WQ2]Q!#L}U2_f3!#Ls2!s4'!#LMd!#=]%2a!#=]-!#K&B!#JP,2o!#IqJ!s+$?!v5,1=f0Q2p!#IH'3f!}W$=f2Q1Ff3!xe&!#IB@!#>M$HO1!wn+!#He&AO5!#6J$S31!#GV>tO4S32!x\-Y!x\92!#>Y@!t3A>O4S33!t3E3!#HcY!s+$AQ2~f0O2!#HR$!#34$i2J2N!#3M$J!s>%Q2kQ2j!#>>%!}M,!#@bD2w!#@bP34!#@bC!sI'!uf:!#@\+i2K1ei2L1nn10212>12801021112K1112L!v+'2128!s^$Cf0O1!sTG!ux31Cf8fHO2S35!u7-J!u795!u7B212=i2M4EGs!#{%$Mi2N3V!s3&Ni2O3X!#r}%Oi2P3D!s3&P!#;x$!#;v/!s/&i2Q1a!se$Qi2R2!sq&Ri2S3Hws!sd$Si2T3Hs!s3%Ti2U3H!s~&Ui2V2Hm!s2$Vi2W2H!#i%$Wi2X1V!s1$Xi2Y1X!s1$Yi2Z1D!s1$Z!t_21!t_,!sF$I!sFCi2[2HC!s2$[i2\2f!#uy$\i2]1v!s1$]!s+$;i2^2c!s[%^o").
Qed.

Lemma EG_tail : forall c0 s fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= ds_strstart s -> 0 <= ds_w_size s ->
  EG (fst (tail0 s fl)) <= EG s + (if efin (snd (tail0 s fl)) then 5 else 0).
Proof. intros c0 s fl HC HD Hp Hm Hst Hss Hws. exact (EG_tailv c0 s 0 fl HC HD Hp Hm Hst ltac:(lia) ltac:(lia)). Qed.

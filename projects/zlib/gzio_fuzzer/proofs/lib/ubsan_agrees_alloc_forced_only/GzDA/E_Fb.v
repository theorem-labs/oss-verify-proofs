(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Fb: the output-budget laws for a block flush and for the block functions' tail ([DeflateBlk.deflate_tail])

    For the four modes that buffer symbols (huff, rle, fast, slow): a flush of a block with a symbol does not raise
    [E_Pot.EG] ([EG_fboW], [EG_bflush0]); the tail raises it by at most 5, and only when it ends the stream
    ([EG_tail]: finish_started / finish_done, after which deflate_blocks sets FINISH_STATE and [Rres] drops by 5). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeFB RefDeflSafeI1 RefDeflSafeI6 RefDeflSafeL2
  RefDeflSafeLF BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_E_Fb () := KReplay.lz_vm "##fbI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm00!t+y=d!s3%_state00I47Corelib7Numbers7BinNums1Z!tRn=RefDeflSafeI14C0OK00C!t+y2DC!uL,4Init5Logic3and!tC~D!vKz2SV!wm/!uG-2eq!uFn!y=0:ds_pendingK!y8?1C!w08not!w-z5dmode!uky9ds!{}$us!t-y<FINISH_STATEC56Stdlib6ZArith6BinInt1Z2l!uUz;!uU$rstart!v_}w_siz!u8k4GzDA5E_Pot2EG!z&29Datatypes3fst!}4l9!uH&Lz;block!#6$&!vQl:!t/&Blk<!#74&tail!~$zset_insert!z1<3addI!v{;4bool!uul!x@$4E_Fb4efin!xA=snd!#4$?2!sD=8positive01!sKG!spH3!#8+sateRel3dwf!#<V{2DX!#;7yL2=DD_!yq,K!yT<list01I4!z9&9micromega:ZM!s1';!zN%!tk$!#;23!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKin!}F>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A1!sF<6option02!wG<8B!uI&C!zt@CZ!sT$Checker_sou!#4a-!#C-1!t^=!#6^$1!t:A=!t:0C!zf<4find!#BYy7SV_strm!#:Fx7!#@+$m!#9^s7EG_fboW!#5^xF6DX_DXX!t+z;DC_fb_entry!yr83and01C!#A3t@flush_!#A9$only!#>|<eqb!tOl>!tO&Overlay4nsym!tH<8eqb_spec!tMl6ZIface8Z_!#Hz$!#7+;7reflect!#:M>prod!sF>!#47&!#E0w;!x,-K!tpA1K!#Ga~te04!#Cl;4negb!#L\}ym_next!uW~!uW$2!#Rd78eq_ind_r!uWy<cs_avail_out!#;4C!xS~!xS%3!t/~!t/$1!#E:A!#Cb6!#E::2!#?nC5Psatz06!sOK!#?v<3nat!sEC1!u2N!#BEE3!#BEH1!#:Sy?!#91-eq'!#A1A2!#8-;7eqb_neq!#@_y5dx_sn!#:v<mul".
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
  ltac2:(KReplay.run1z (kr_t_E_Fb ()) [] "#$6Jp%1p%2p%3p'2g0000S10g001NS11g0034S12Q12g003Rf3O1g0050f4f3O2g006JS13g006eS14f4!sE$8?S15f5f4!sH$9[S16!sg%:5S17f5!sK$;VS18O3g00<4S19Q!sJ'<MS1:f6O1Q18O3O1Q!sB-=jS1;f7!sf$?JS1<!sG%3g00@mS1=Q18f7O2Q1=f7g00AIS1>f8O1O2!s;%8g00BkS1?f9O1!s9$g00DKS1@g00E`S1AQ!uj$F=S1Bg00G^S1Cg00I?S1Df:f9O2f8O2S1EO!v#%J`S1FQ1@f:!s5$K=S1G!ty%K]S1Hg00M3S1IQ11Q1BQ!s]+MPS1Jg00MnS1Kg00NSS1Lg00O8S1MO1O1S1NO1S1OQ18n010!s#$20000O2O2pB1000!s+;f0Q14!v^%3g00O]S1P!vQ&Q:S1Qf7O1Q15f9f8O2!vx%Q17f9!w7&!w5+Q1:f:!wL5Q1;f;O1Q!wB+Q!w=%;!w$%;Q1>f<!w8,<Q1?f=!w3&Q1@Q!w%$!v'$CQ1Df>f=O2f<O2S1R!sw%!vm$>O1Q!vh$Q1HQ!v^,!sI&!v5W!v;,P!ub%Q!uT%5f<!u2%!v#'<!v#7=!v#9>!v#6>!uo%>Q1>f?!v#,?Q1?f@!v#%DfAf@O2!z&%RVfBfAf8f7Q!|v'T;S1Sg00T[S1T!x$$UGS1UQ!s3'gS1V!sP%VES1WQ12f2O2f1g00VcS1XQ12O1O4S1Yg00WAS1Z!s8$g00W_S1[g00XCS1\!s;'XnS1]g00YMS1^Q1^g00YmS1_g00ZMS1`Q!sQ&Q1]Q!sG$Q!sB$[1S1a!sB;US1b!tq%\@S1c!uQ$!|H$dg00\cS1eg00]JS1f!sA$MO2S1gO4g00]mS1hO7Q!t&9Q!s}$Q1gQ1eQ!sc&LQ!|C$2S1iO4Q1hO7S1jO7S1kg00^MS1lQ1^O1Q1kO8g00^o!t#,_O2S1mg00_Qf0f2g00`CS1nQ1Gg00`]S1o!y1&Gg00a=f0f!x=$oO3dg00ai!uN%f1O3O4S1pi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!x{%!ym,0O2S1qQ1=f0f!ub$rO!sD-!|n%f1f2O2S1s!{s-123!s+$4f0Q1>fCO1fBf3O3i257__arith!t[$5!t?'S!y}$Q!z,&Q1YQ!yU&Q1[!wX9jQ!w$+jO8Q1mQ1!uf%0!ul%!uc%!u[%!uS1rQ1s!tx9?!tx&2O3!tm%O6!ud$PQ1DfBfAO2S1tO1Q1QQ1t!|d%!sD'CfBO2S1u!sD&!s-$!#4%2f2!sK%v!#3z,DO!#3z7v!#3z>f0!tC&EfDO2!t@&DfFfEO!|j%bHfHfGf5Q1nQ10g00cgS1wf5O1O2f;O5Q15fHf5O2!sG$2Q1@fH!uE%!#3j$@!#7p$!s<%3!y$'!xv%Q1J!{`&O2S1xg00eEfLf9f1fHf5f3g00f^f9!#<u%h<!sB'g00i_S1y!vQ%!#5d&!#;X%5fLf9O2Q1y!sB1f5f4O4f3O4f>f=f0O8f<f=O:i262Hl!xE$6i274last!s4$!#4}$x!wB%g00j:S1zf9f1!vF%!w9$9!w9'g00k^S1{g00l;S1|!#:,&2!#8;C127g00mXS1}!uP$n:S1~!ug$oSS20!vf%fHQ1~O3Q1{!s0%!}{${fI!s2$Q1GQ!sO+J!sO&!yG2Gg0106S21!s7%O2S22f1Q!s6$g010VS23Q1BO1Q22g0118S24f<!wg,S25Q!sH$Q22f0g012XS26!ss%f2f0O4S27Q!s8+1g0138S28O4i281ri292bsn10112800021012900S29i2:1xi2;1sn200112:00012012;128!tp%Q!tk,!uc$!s:/O2S2:g014YS2;Q1{g0157S2<!#;N&2S2=O1Q!uE%8O2!ts&!sd&f<!~Z$BO1O4!wk1!ue-Q!uQ36YS2>O4!uF7?!u<7!t$1S2@!}l-N!}l8!sI'!}l:1!x\&K!x\$S2Ag018:S2BQ2:!uW1Q1z!x61C!v`$!sC'{g018XS2DQ1wQ2CO1!vS&g01:;S2E!yS%!t`$;Q1{!so'!sJ$O1g01:]S2Fg01<>S2G!u^3HO2S2I!w$'!u>24Q2:!zf3!x\3f0Q29!vp7S2J!vb-O!vb9J!vb?i2<1p!~G$<f4!uN,!#942!#?r$!#99+!#?37!#>&AdQ1eQ!#?&%!wO,K!#>&&2L!sfA2KQ1eQ!sV+O7!#:@:!#<='!t5/M!s9$!uU'!#6o+f!sa%5O!#FW&2C!vn+<!vn,{Q1|!|Y+!vj;!sM&!#E;%2S2N!se$G!xM'zf?!tI-!t4'?!t4'f0!t#7S2O!#ER%!sL&!x98Q1OO2i2=3FBOpB112=f0!tE,>!v$/PO1S2Q!#Ho-!t/&!xbC!xK@!xE%OO2S2R!wn$R!wn&!wl==!u?$O!wJ,!zE$=Q1=Q!tn18!tnfd!tcM8!tc6i2>1bn0112>!w9$101f1O!s\%>!wb+Q2N!wc<!}D$=Q1@f0!xi5!yP&?O!ywE2DQ1wf1!#4Q'S2S!y|1!#3K'!#7_%!#5?,f0Q!#46:!#8$+4!#:e$T!s8,3Q28!#858U!#4+,TO!#4+7U!#BVB2!s%+g01=_S2VQ1Tg01>?S2Wg01>kS2X!sD%?TS2Y!s1%@=S2ZQ!s%$g01@\S2[O1O1S2\O1O2Q!sX$Q!sS$Q2\!s73ZQ!sT$!s6+[O2O3O3S2]O3g01A;S2^!z0,O3!z2,V!tx$!s+%!z>%f!s6+WQ12f3O2S2_f4!sE'O4O4f!s_94!sY&4O2O4!sX1!#HzC!#MkCg01AgS2`!s7$!#Mv'N!~a%a!s9'K!s<$K!~z%1!sC%bO3!|4+!#J-&!tTV2b!}$2!sr_ag01BJS2cQ!#P&+2d!sz,!#PrD!v$&iQ2R!uV+O8O8!#LWHi2?4__x!s4%?i2@4__x4!s4$@Q!{$-!#IF%Ff!xw$O!s6$4!~]&6!xZ$f3O3Q1=f3Q1F!sA&!#XA9!#M^'!s+$?!s+$@f0!#37/B!~c+e!#928fQ1@!sL%!}W&@f3O1f2f4f;O7!#58$S2g!#3B3!#FR'Q2HO4S2h!~G-SO!~G8h!~G?eQ!t3A8O4S2i!t3Ei!t3@!#7G%1!#7G$!#7C$!#7f&A2sf!s2$AQ2Pf1O2i2B1K!sJ$B!s+$=Q25g01C1S2j!#DZ-O6i2C1F!sb$C!#7c$9Q2AO1Q1}Q!#H/,!#KC'!s;-3Q2=!#7]%<!#>V'Q!#Ko,Q2<!#;&&3!#D4B!s^$:Q2;f1!#I@$@!xj&k!#IC1@!#IC+S2l!#862!#Hi7S2m!wC-R!wC9m!#H[FQ2<!#:f&3S2n!{~'!#W5T!~2B!~j/!~gX1d!~g+S2o!#X?P!~&$0f1!~&%1!~P$!wS&p!#ZS:!{:&@fAO1f:!#X^&!{{<@Q2>O4S2q!w^Eq!}0A!ymKQ1oO1Q2kQ!yJLr!tjEr!tj@i2D2N0!vz$D!|i+nO1Q!#O%9!{X'sQ!#N|/!#AK$Q2s!#AL'Q!#Nr58!#Nm%Q2FQ!#Nc4tO2S2u!#Nca!vF:v!#5/D!#]5?!#N^%8!u:$!#NY|d!|]'2L!#MtG!w-$M!#MZ6s!ue+@O!#Fa0@O!#FaB!#d^'6!s_${f1f0O2g01DXS2w!#l?,f2f1O3O1S2x!}$%!s@,1f0!vn%!sj'2f1O2Q2wO3!sQ%S2yQ2x!sF,3f2!sF0g01E8!tH%f0!xC$!tv%1!tw$000i2E1y!w^$E!s+$:!u/&2y!~P$E!s+$:f0!#=<+g01EYfBf=!#>K&Q2<fBO1g01G6S2zQ1J!#Bi+S2!#=v&O2O3!#a|&|fCO!#6X&|f4Q2B!sm$zQ!sT%D!#a1$!#4N'!sP$i2F1z!tq$F!sV&18!sJ+!sb%f0O2!sR$!sM&!#cI%!|x$}!t#&f0O6Q2<!s1$1O6O1i2G1N!sW$G!}l$|O1ei2H3Esn!x|$HO3i2I1H!s3$I!w0+Q1|fA!}[+wO3!tc$GQ2w!sF$!u^%8Q2O!t\&>Q2}Q2e!tM$!sD,f!s^&2!yr0C!yr>!sL$!#Rn&D!uS&~O!#g[,f!|y,!#7t$!tB%!sZ'C!#3D&!sW%!t:'!#O?8E!sD,!#N]Q!#409Q!#NN1!#_]830!#3o,ZO!#3o6!sI'!#NND2VQ1TQ2WQ2]Q!#L}U2_f3!#Ls2!s4'!#LMd!#=]%2a!#=]-!#K&B!#JP,2o!#IqJ!s+$?!v5,1=f0Q2p!#IH'3f!}W$=f2Q1Ff3!xe&!#IB@!#>M$HO1!wn+!#He&AO5!#6J$S31!#GV>tO4S32!x\-Y!x\92!#>Y@!t3A>O4S33!t3E3!#HcY!s+$AQ2~f0O2!#HR$!#34$i2J2N!#3M$J!s>%Q2kQ2j!#>>%!}M,!#@bD2w!#@bP34!#@bC!sI'!uf:!#@\+i2K1ei2L1nn10212>12801021112K1112L!v+'2128!s^$Cf0O1!sTG!ux31Cf8fHO2S35!u7-J!u795!u7B212=i2M4EGs!#{%$Mi2N3V!s3&Ni2O3X!#r}%Oi2P3D!s3&P!#;x$!#;v/!s/&i2Q1a!se$Qi2R2!sq&Ri2S3Hws!sd$Si2T3Hs!s3%Ti2U3H!s~&Ui2V2Hm!s2$Vi2W2H!#i%$Wi2X1V!s1$Xi2Y1X!s1$Yi2Z1D!s1$Z!t_21!t_,!sF$I!sFCi2[2HC!s2$[i2\2f!#uy$\i2]1v!s1$]!s+$;i2^2c!s[%^o").
Qed.

Lemma EG_tail : forall c0 s fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= ds_strstart s -> 0 <= ds_w_size s ->
  EG (fst (tail0 s fl)) <= EG s + (if efin (snd (tail0 s fl)) then 5 else 0).
Proof. intros c0 s fl HC HD Hp Hm Hst Hss Hws. exact (EG_tailv c0 s 0 fl HC HD Hp Hm Hst ltac:(lia) ltac:(lia)). Qed.

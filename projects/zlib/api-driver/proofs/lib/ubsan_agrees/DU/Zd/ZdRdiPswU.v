(*         (RDI r3,          ;           ): RDI_PARAMS_SWITCH on             's r17g text (ZdRdiStmtU         ):
   deflateParams' switch keeps dsk_rdi. The switch is put in one canonical form [swU] (level, strategy, matches, head,
   prev and the four tuning fields replaced; every other field kept), whose DI / dwf follow from per-field premises
   ([dcfg_swU], [dinv_swU], [dwf_swU]). The theorem supplies them per branch of the switch: the level kept; the level
   changed without a hash change; from level 0 with one match (slide_hash: HZ1's chain at strstart + w_size, then
   hc_inv_slide); from level 0 with two (clear_hash: an empty chain). A func-class or strategy change brings
   ss = bs /\ la = 0 /\ (level = 0 -> sym_next = 0), and with it LZ0s' short lengths and no pending match; without one,
   the level stays in its class and the strategy is kept. Model-level, image free. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateParams DeflateInv DeflateInvKeep DeflateInvHash
     RefDeflateRel DeflateDeqLz DeflInvTally FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdDeqBaseU.   (* ZdDeqBaseU: pj only *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiPswU () := KReplay.lz_vm "##uDI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tMf6ZIface4parr!uEg=Ref!uH&Rel3dwf!u</4Init5Logic2eq!u8p7arr_lenC!wZs<ds_hash_size!t+t9ds_w!t%l>!t%&InvKeep4u16a!wD83and00C56Stdlib6ZArith6BinInt1Z2leK!z9?1!sD@2!sD=8positive!si?!sK,!spH3!y\oZ_FIXED!syW2DU2Zd9ZdRdiPswU3swU!tin3arr!sug4Prog3blk!y/29Datatypes6option00!#56s5cstrm00K!#67~te01!uR<4bool!#4#h7!tO&Ad!tW-CheckK!tLA2C!}I8not!#3es=ds_window_bl!tf=!x`'2!tOt;ds_prev_blk!t'xhead!t'xBds_pending_buf!t2x!#8L$bits!#71;3pow!tFzmask!tF=sub!tFt>!zM,size!tK=mul!#=_|!w6$!t+|!vt$!}~w!#?k$hift!vV=div!sC=add!y`uMIN_MATCH!yCxlit_buf!#BYwC!~?2!t3x:ds_sym_end!}|y!|\$!t%t7!#7]%!t#xhead!yDx!x<-!t-g9TreeM!s0$tree_lens!x3xgz!v1x9ds_metho!t%h!#E]%:Z_DEFLAT!#GKX!u#@8ds_leve!#8Jt;ds_strategy!#L&?3!{Xxwrap!uJ{star!#8`<2lt!ynxinser!t%u<ds_looka!#3&{match_!vS%!z~wins_h!t$t=ds_high_water!#=y<opp!vTxblock!vTm!#ZR-get!#Ouf!#\g51!vF<>pow_pos_nonneg!#Xq74True!#Xr=:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sW'!s{;7div_mod!sG<6modulo!sF<=mod!uP$bound!sMAneg!sM25!u2$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#RZ<list02I!vJ5:ZM!s1';!tv%!xr$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!sp8!u|;1!wDB!#Xf=!sF$!w876VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vpC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L1!xp>5PExpr!{DF3Op2!spG!y8>!ur$!siF4!sIE3!t~I5!vgF5!sqI3!sqF7!u/E!t`G3!yt<8B!sJ&!sH6!}i-CZ!sT$Checker_soundK!#9y62eq!ww?bool01!t:A=!t:0!sR6!};&4f!{~5!tS%5False00".
Local Open Scope Z_scope.

(** the switch's canonical form: the fields it may write, all at once *)
Definition swU (t : deflate_state) (l st m : Z) (h p : arr) (g lz n c : Z) : deflate_state :=
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
    (set_level (set_matches (set_prev (set_head t h) p) m) l) lz) g) n) c) st.

(** clear_hash zeroes the whole head table *)
Definition clrh (t : deflate_state) : arr :=
  arr_fill (arr_set (ds_head t) (ds_hash_size t - 1) NIL) 0 (ds_hash_size t - 1) 0.
Definition slh (t : deflate_state) : arr :=
  slide_hash_loop (Z.to_nat (ds_hash_size t)) (ds_head t) (ds_hash_size t) (ds_w_size t).
Definition slp (t : deflate_state) : arr :=
  slide_hash_loop (Z.to_nat (ds_w_size t)) (ds_prev t) (ds_w_size t) (ds_w_size t).

Lemma sw_form : forall t l st, DeflateParams.deflateParams_switch t l st =
  if ds_level t =? l then
    swU t l st (ds_matches t) (ds_head t) (ds_prev t) (ds_good_match t) (ds_max_lazy_match t) (ds_nice_match t)
        (ds_max_chain_length t)
  else
    let '(g, lz, n, c) := configuration_table l in
    if (ds_level t =? 0) && negb (ds_matches t =? 0) then
      (* zlib 1.4 (                 , the slid landing): slide_hash ends slid := 1, CLEAR_HASH slid := 0 *)
      if ds_matches t =? 1 then set_slid (swU t l st 0 (slh t) (slp t) g lz n c) 1
      else set_slid (swU t l st 0 (clrh t) (ds_prev t) g lz n c) 0
    else swU t l st (ds_matches t) (ds_head t) (ds_prev t) g lz n c.
Proof.
  intros t l st. unfold DeflateParams.deflateParams_switch.
  destruct (ds_level t =? l) eqn:EL; cbn [negb].
  - apply Z.eqb_eq in EL. subst l. destruct t; reflexivity.
  - destruct (configuration_table l) as [[[g lz] n] c].
    destruct ((ds_level t =? 0) && negb (ds_matches t =? 0)); [destruct (ds_matches t =? 1)|];
      destruct t; reflexivity.
Qed.

Lemma zin_swU : forall t l st m h p g lz n c,
  DeflateInv.zin (swU t l st m h p g lz n c) = swU (DeflateInv.zin t) l st m h p g lz n c.
Proof. intros. destruct t; reflexivity. Qed.

(** zlib 1.4 (                 ): a store to slid keeps dcfg / dinv / DI / dwf (none of them reads the field) *)
Lemma dcfg_set_slid : forall s v, DeflateInv.dcfg s -> DeflateInv.dcfg (set_slid s v).
Proof. intros s v C. destruct C; constructor; assumption. Qed.

Lemma dinv_set_slid : forall rm hb fz s v, DeflateInv.dinvR rm hb fz s -> DeflateInv.dinvR rm hb fz (set_slid s v).
Proof.
  intros rm hb fz s v I. pose proof (DeflateInv.di_syms _ _ _ _ I) as (sy & Dy & Cv).
  pose proof (DeflateInvKeep.cty_set_slid s v (DeflateInv.di_cty _ _ _ _ I)) as CT.
  assert (DS : DeflateInv.dsyms sy (set_slid s v)) by (eapply DeflInvTally.dsyms_keep; [exact Dy | reflexivity ..]).
  destruct I; constructor; try exact CT; try (exists sy; split; [exact DS | exact Cv]); assumption.
Qed.

Lemma DI_set_slid : forall s v, DeflateInv.DI s -> DeflateInv.DI (set_slid s v).
Proof.
  intros s v [C I]. split; [exact (dcfg_set_slid s v C)|].
  replace (DeflateInv.zin (set_slid s v)) with (set_slid (DeflateInv.zin s) v) by (destruct s; reflexivity).
  exact (dinv_set_slid _ _ _ _ v I).
Qed.

Lemma dwf_set_slid : forall s v, RefDeflateRel.dwf s -> RefDeflateRel.dwf (set_slid s v).
Proof. intros s v W. destruct W; constructor; assumption. Qed.

Lemma clrh_len : forall t, arr_len (clrh t) = arr_len (ds_head t).
Proof. intros t. unfold clrh. rewrite arr_len_fill, arr_len_set. reflexivity. Qed.
Lemma clrh_get : forall t j, arr_len (ds_head t) = ds_hash_size t -> 0 <= j < ds_hash_size t -> arr_get (clrh t) j = 0.
Proof.
  intros t j L Hj. unfold clrh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, L.
  destruct (Z.ltb_spec j (0 + Z.max 0 (ds_hash_size t - 1))) as [Lt|Ge].
  - replace ((0 <=? j) && true && ((0 <=? j) && (j <? ds_hash_size t))) with true; [reflexivity|].
    symmetry. repeat (apply andb_true_iff; split); try apply Z.leb_le; try apply Z.ltb_lt; lia.
  - replace ((0 <=? j) && false && ((0 <=? j) && (j <? ds_hash_size t))) with false by (rewrite andb_false_r; reflexivity).
    replace j with (ds_hash_size t - 1) by lia. rewrite arr_get_set_same by lia. reflexivity.
Qed.
Lemma clrh_u16 : forall t, arr_len (ds_head t) = ds_hash_size t -> DeflateInvKeep.u16a (clrh t).
Proof. intros t L i Hi. rewrite clrh_len, L in Hi. rewrite (clrh_get t i L Hi). lia. Qed.
Lemma slh_len : forall t, arr_len (slh t) = arr_len (ds_head t).
Proof. intros t. unfold slh. apply FillWinModel.slide_hash_loop_len. Qed.
Lemma slp_len : forall t, arr_len (slp t) = arr_len (ds_prev t).
Proof. intros t. unfold slp. apply FillWinModel.slide_hash_loop_len. Qed.
Lemma slh_u16 : forall t, arr_len (ds_head t) = ds_hash_size t -> 0 <= ds_hash_size t ->
  DeflateInvKeep.u16a (ds_head t) -> DeflateInvKeep.u16a (slh t).
Proof.
  intros t L H0 U i Hi. rewrite slh_len in Hi. unfold slh.
  apply FillWinModel.slide_hash_loop_wf16; [rewrite Z2Nat.id by lia; reflexivity| lia| exact U| exact Hi].
Qed.
Lemma slp_u16 : forall t, arr_len (ds_prev t) = ds_w_size t -> 0 <= ds_w_size t ->
  DeflateInvKeep.u16a (ds_prev t) -> DeflateInvKeep.u16a (slp t).
Proof.
  intros t L H0 U i Hi. rewrite slp_len in Hi. unfold slp.
  apply FillWinModel.slide_hash_loop_wf16; [rewrite Z2Nat.id by lia; reflexivity| lia| exact U| exact Hi].
Qed.

(** dcfg through the canonical form *)
Lemma dcfg_swU : forall t l st m h p g lz n c, DeflateInv.dcfg t ->
  arr_len h = ds_hash_size t -> arr_len p = ds_w_size t -> DeflateInv.cfg_okt g lz n c l ->
  0 <= l <= 9 -> 0 <= st <= 4 ->
  DeflateInv.dcfg (swU t l st m h p g lz n c).
Proof.
  intros t l st m h p g lz n c C HL PL OK LR SR. destruct t.
  destruct C as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27].
  cbn in HL, PL.
  eapply DeflateInv.MkDCFG;
    [ exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7 | exact c8 | exact c9 | exact c10
    | exact c11 | exact c12 | exact c13 | exact c14 | exact c15 | exact c16 | exact c17
    | cbn; exact PL | cbn; exact HL
    | exact c20 | exact c21 | exact c22 | exact c23 | cbn; exact LR | cbn; exact SR | exact c26
    | unfold DeflateInv.cfg_ok; cbn; exact OK ].
Qed.

(** dwf through the canonical form *)
Lemma dwf_swU : forall t l st m h p g lz n c, RefDeflateRel.dwf t ->
  arr_len h = ds_hash_size t -> arr_len p = ds_w_size t -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  0 <= l <= 9 -> 0 <= st <= Z_FIXED ->
  RefDeflateRel.dwf (swU t l st m h p g lz n c).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdRdiPswU ()) [] "#'W-p%1p%2p%3p%4p'2p'3p'4g0000S10g001QS11Q!s%$g001oS12Q11O1Q!s-+!s%,g003?S13f9O1g004WS14!s=%51S15Q11f6O2S16g006DS17f:O1O3Q!sL$Q!s=$7bS18f;O1O3g009=S19f8O1Q!s,%g00:US1:g00;0S1;g00;LS1<f=O2S1=Q1;f=g00;jS1>g00<HS1?g00<mS1@Q1@g00=RS1AO1O1S1BO1S1CO1S1DO2O2Q1:Q!si,>7S1E!s=%0Q13f0O1!tu'!u>$>O2S1FQ17f1!u9/FQ18f2!s8%3g00?JS1Gf3fCfBfAf@f?f>f=f<f;O:O1i202PLpB1120i212H!s2%1i221W!s1$2f@!v^%@RS1H!w1/!s%:H!s+'!sSG!s%;H!s%4!sA2!s2+!sn?g00AaS1Ig00BnS1JQ1IO1Q!s-:g00CP!s^$3g00DiS1Kfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfD!wX5f:f9f8f7f6f5f4f3f2f1f0Os!xg1p+02DO2S1LQ17Q1Kfs!tv~!tvLOs!zC/LQ18Q1Kft!tk~!tkL!ti'3Q1Kfu!tb~!tbLOs!t\$GQ1Kfv!ta~!taLOsp+02Jp+02Ip+02Hp+02Gp+02Fp+02E!z2$p+02Cp+02BO:O1f2Q14g00FJS1Mg00FjQ1Kp+01[p+01Zp+01Yp+01Xp+01Wp+01Vp+01Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+0!s{%Jp+01Ip+01Hp+01Gp+01Fp+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{fzfyfxfw!w0aOsO1g00HHO3g00HhS1N!{S$!#3C'IA!uv&\p!u{~!u{~!u{D!uy&J`S1O!ul$O3O1Q!u~3KB!u~&]p!v'~!v'~!v'G!#7:$!u|>L_!u|&^p!v%~!v%~!v%J!v#DN<!v#&_p!v+~!v+~!v+M!v&5:Q1;Q1Dg00O`S1P!v$&`p!v,~!v,~!v,POsO1S1QO2!uy$QQ1>Q1?!s%'AO1!#G#$RO1S1S!#Fc$!#>x$8!vC&ap!vH~!vH~!vHSOsS1T!|8$Q;S1U!vF$@!v@&S1VQ1PQ1TO1O2!#B;&g00QX!vC&bp!vH~!vH~!vHVOsS1W!vF$S3S1X!y?$WO1!vN$A!v>2S!|x'cp!vC~!vC~!vCYOsS1Y!vA$U0S1ZQ1V!vD$Y!v<'!#4<$!yv%BO1S1[O1S1\g00UMS1]!vR&dp!vW~!vW~!vW\!#4X$^!#4X%^!v@'!v;$_O1S1`!#4N-7!vE&ep!vJ~!vJ~!vJ_OsS1aO1Q1U!yr$]Q1a!}02Vk!v=&fp!vB~!vB~!vBbOsS1bO1Q1X!y@$b!#4O9XI!vE&gp!vJ~!vJ~!vJeOsS1cO1g00YhS1dQ1Xg00ZES1e!yo$!sA%ZbS1fO2!vb,Q1f!vg0\=S1g!vj&hp!vo~!vo~!vohOsS1h!}Q,X!vc$h!z=0!vV/]!#8<&ip!vX~!vX~!vXkOsS1iO1Q1ZQ1gQ!s1%>!#;e%j!vQ0_!#R6&jp!vV~!vV~!vVnOsS1k!vT&X!vW$k!z%/!#Ic&!#I]$!vc+!#cE$g00`^S1l!vl&kp!vq~!vq~!vqqOsS1m!vY%!#C>'m!vZ8b9S1n!vZ&lp!v_~!v_~!v_tOsS1o!v]%8Q!s0$!vU3cRS1p!vU&mp!vZ~!vZ~!vZwOsS1q!vX%7Q!s0$!vX3d!#CY&np!vZ~!vZ~!vZzOsS1r!}i+gQ1rO1Q!#9&$g00fK!vT&op!vY~!vY~!vY}!#t~+g00gc!vF%20p!vK~!vK~!vK~fm!vI%<!#?l,i>!vN&1!vS~!vS~!vS~!vS%!#nc%jY!#X@+<g00koS1s!vY&2!v^~!v^~!v^~!v^+!#XZ$t!#XZ%tQ!$,n,!vg&mIS1u!vg&3!vl~!vl~!vl~!vl/!vj%v!vj&vQ!$1C&:Q1;g00nfS1w!#fj+g00oD!vv&4!v{~!v{~!v{~!v{2!vy%x!vy&xQ1V!ze210]S1y!vm&5!vr~!vr~!vr~!vr5!vp%zO2g012:S1{Q1z!#VK&!#d>$_O1S1|O1S1}O2S1~!w832V!w5&6!w:~!w:~!w:~!w:8OsS20O1S21!{,%21Q1yQ20!#ZJ$!vu+41S22!vx&7!v}~!v}~!v}~!v};Os!#Hh$;Q1eQ!~g+8!vc~!vc~!vc~!vc>OsS23O1Q22Q23!#WA0!s6%!~]15OS24!w-&9!w3~!w3~!w3~!w3AOsO1S25O2Q1{Q25Q!#6[46oS26!v|&:!w%~!w%~!w%~!w%D!w#%7!w#&7!w#68IS2!$,Q%2;!w+~!w+~!w+~!w+G!w&%9!w&&9!#>{0|O1S2:O1S2;O2S2<!#G0-19h!sS-!$2?$R!$2?%2=O2S2>O1g01:E!wf&<!wk~!wk~!wk~!wkJ!wi%?!wi&?Q2>!wN%!$9`'<f0O2S2@Q1{f0!#hY,!w=$>p+02=!wG~!wG~!wG~!wGK!#?y$!#3~2;eS2A!wH$!#ow%2?!w2~!w2~!w2~!w2SOsS2BO1f1O3S2C!{T&C!#49&@Q2:!#3b$D!wW%pB1000i231ipB1123!{w&!{m+8Q2B!#A#1Q!w{&!#q@%2@p!x$~!x$~!x$~!x$UOsS2E!w~'F!w~&F!w~,!s%5!x1$!s$2S2G!xD,!x?97Q2E!x?:!#s&%2Ap!xD~!xD~!xD~!xDXOsS2H!xB'I!xB&IQ!wj5g01=8Q1GQ2Ep+03Sp+03Rp+03Qp+03Pp+03Op+03Np+03Mp+03Lp+03KO:S2J!$]WEz!#u,-Q1nQ2J!#y#&!s0$3ef{!sI1p!sI+7!sI+!$^A%p+03E!yR,1s!sG$S2KO!#Ty$K!#dg%ep+03D!sO-u!sO&L!sO&L!#aL%e!$bV6!zu1!yz$!vT$+03Hf1g01>PS2MQ1VQ!#A]$NQ1{!t4$VO2S2O!{?'=!w<%1<Q2>!w:-000S2P!tg'!sY$Qg01?8S2Rg01?TS2S!t&%f1O3pB0000i242HapB0124S2TQ2QQ2R!t6'!t'/!sF$UQ!tl%1}O2S2VQ!ta+1}!ta+1~!ta3W!s|&!tL%1}!tL,!tF'X!tF0!sh0!sF$Y!tF'!$4t$!~-$Fp!$be5p!~G~!~G~!~G~!~GG!#tC$!$8e+S2Z!xI-!w:-Gp!w?~!w?~!w?~!w?[!w:3!|L'U!{N3Hp!w?~!w?~!w?~!w?[!w:3!#4W2[!#4W0!wK-Ip!wP~!wP~!wP~!wP[!wK1S2\!#8]4]!#8]0!{y$2\!#?F14S2^!#8e%!#W%$_!#4b+2;!#;h+<!xT3`!xT02;!tN5a!#;M0<!tF3bg01@8!y7$e!y:,Jp!y?~!y?~!y?~!y?[!y:%!$ON/S2c!s8$S2d!w^'c!#BQ$1<!sQ&!s1%d!w^3Lp+02!wh~!wh~!wh~!whX!#\]$eQ!$T16!|t2f!#C9&!wM'!|2~!|2~!|2~!|2]!#\g$S2g!#5H,e!#?%2!w>'Mp!{j~!{j~!{j~!{j[OsS2h!#\Q-!{S'i!#>w0!wA'Np!wF~!wF~!wF~!wF[OsS2jO1S2k!#=E4l!#>m6k!#>m4m!#4A&PQ!x5%S2n!#LV,PQ2j!#4}$!|U/!$s?%2Op!x?~!x?~!x?~!x?[OsS2o!|U7p!|U1!wA'Pp!wF~!wF~!wF~!wF[OsS2qO1S2r!|U5s!|U7r!|U5tg01@i!#BD+2o!#C33!#C0%u!%1r&1Q1fQ1<O3S2v!$OQ&!sg-q!#Ct5w!sC$Z!s_$dQ2w!#?K%g01AJS2x!s8,O3!yU'yg01Aj!s@'S2z!~$'!t%$!#g='x!#DO2Qp!y{~!y{~!y{~!y{[!#I/7{!wV&|!#6Z$2|!#D_/S2}g01BQQ!sN+~!w~$!yG$!w~%!s4$!w~5Rp!x'~!x'~!x'~!x'[!w~730!wV%3!$;~%31!wX$!w~+32g01C8Q!sN+3Q2v!~:'!#ND3Sp!wx~!wx~!wx~!wx[!ws84!s8&<!#5f'35g01C^Q!sA&S36!wf,!|[5Tp!wk~!wk~!wk~!wk[!wf87!s8%37!wf,8Q1dQ!s?&S39!w^9Up!wc~!wc~!wc~!wc[!w^6!wB&:!$5H/EO2S3;Q1{f!vK$L!#>|,fFO2S3<Q1{fF!%^z'3!#?n$2fD!sK&GO2S3=Q1{f!wC$O!#?e/!$6;&Zp+02Yp+02Xp+02Wp+02Vp!x`~!x`~!x`~!x`GOsO1S3>O2S3?Q1{Q3>Q2<O2S3@!x#,JO2S3AQ1{fJ!x#,j!x#&N!wc3\p+02[p!wm~!wm~!wm~!wmV!#]C%3BQ1{!w#,]p!w+~!w+~!w+~!w+[OsO1!{V&C!#3n,!$P'&^p!w5~!w5~!w5~!w5[!#3n$DO2S3EQ1{Q3DQ1~O2S3F!#3n+NO2S3GQ1{fN!#3n+n!#3n%S!wc3`p+02_p!wm~!wm~!wm~!wmV!#3n&HQ1{!w#,ap!w+~!w+~!w+~!w+[!#Au$!{V$I!#3n,!$`q&bp!w5~!w5~!w5~!w5[!#3n$JO2S3KQ1{Q3J!w>&L!#3n+RO2S3MQ1{fR!#3n'42!#3n%X!wc3dp+02cp!wm~!wm~!wm~!wmV!#3n&NQ1{!w#,ep!w+~!w+~!w+~!w+[!#3n,O!$GO,!$qi&fp!w5~!w5~!w5~!w5[!#3n$PO2S3QQ1{Q3P!w>&R!#3n+VO2S3SQ1{fV!#3n+6!#3n%`!wc3hp+02gp!wm~!wm~!wm~!wmV!#3n&TQ1{!w#,ip!w+~!w+~!w+~!w+[!#3n,Up-0p-0Q1!&=L:1DDS3Vg01DdS3Wg01EPS3Xg01F<S3Y!sI%FeS3Z!s1%GNS3[Q!s%=g01GmS3\!$]6%3]!s,%^O1S3_!$]M'3`O2g01HLS3a!s~%I!$W-$w!#b4'bQ!tA$Q3_O2O3S3cO3g01IVS3dO2Q3VQ3WQ3XQ!tq$!sQ'^O2!s7'a!s+$!sk+]O2O3!s3'\O2O3O3Q3dO2S3e!ss'e!s|:[Q3`O1O2Q3c!s[&!sX4!s/ug01JBQ3WO1O3!s$?S3fg01JbS3g!sT$g01KBS3h!u0$!s+,g01K`S3iQ11f4O2S3jf8g01L>S3kQ11O1O4f2!sW/Q!s>&f8!s6'!sb$8O2f8!sB'O4O4S3l!sI,!sO-6!sO1!s2/S3mO4O4f!to0!tD@7!tD3f8!s@&5O2O4f3!t'/nO4g01L\S3o!s:$g01M:S3pg01M^S3q!s;'NIS3rg01NhS3sQ3sg01OHS3tQ3pQ!sL&Q3rQ!sB$Q3tg01OhS3u!sB:PLS3v!w/%Q7S3wQ11Q1?!$f<&?!%@J+O1S3x!s/$2S3yg01QZS3zg01RAS3{!s]$<O2S3|!u=$RdS3}O7S3~Q1OQ3sO1Q!tQ9Q!tL$Q!tG&!tA$!t5+40Q!t0$SD!to%SgS41!sT-[O2S42Q3yO3Q!tQ&!$Op'3S43O4Q3}O7O8S44!tU,!vD8!s=<!u6Q?!vT'!vQ&O2S45Q3zQ3|!t[-6!t[[!tP@yg01TJS47!t;,!t6'g01U1S48!s|WQ47Q40!sw'!sS@40g01UUS49!uf-!uh$:!uhx|Q47Q3y!uc2Q!u^X|Q49!u^M!tG0!uY%;!uYYg01V<!z9:O6!z;I43Q3zQ4!#;^%V`!x#'5O3Q40O!{n/<!ttD!{LFAO2S4=!uz$!}m-1C!{X'>!wX3!xL[9Q4=!sr&S4?!u1g!#4|%2S4@!vR$!tyK!yjX!#4A$\O2!u@$2!t9&g01WCS4A!s`7f:O6!t[~Q1D!t[%!#4]+!#6+$!u{&!tc:;!tc0!tL:4?!zcB!yG$4@!|C-O8S4BO8!s$1g01Wg!sn,tO2S4Cg01XIf0f2g01Y;Q1Mg01YUS4DO!&1&$Mg01Z5f0f2O2Q4DO3dg01Za!u[$<f1O3O4S4Ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__p!t>%@i2A4__p!t>%A!#G4@!$+q$f6!$=#$4F!s6&!$]f%f4f7!#|P-!$$}&!sL&7!%b[$4F!s<'{f8!$7O,f9f:O2Q1;f:!$33/!$<x$f9!#|y-!$`2$f;f:!sN/!t4$!sc$3g01[@!s>/!tp&8!sa%!#~B+eQ1Zf;f9O2f<!u$/{f5!t]&Q1<f6!xm&1f8f<!%aB+\f;O2f@!th,D!s7$B!ty/!sk${f:f;O!$F31!s+V128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$AS4Gf0!t`$!$G@&kp+02jp!#Pf~!#Pf~!#Pf~!#PfROsS4HO1S4IQ1SO2S4J!w0$]Q!s<%KQ1`O2S4LfEQ1!v|$afFQ4KQ4I!#YM+:O2fZfGfHfIfJfKfAfBp+01ffvfzODi2B7__arithpB212Bi2C3H1!~t%Ci2D3H1!}w%Df1f0O2n21110!s#$12!s/&i2E3H1!~T%Ei2F3H1!$I7$F!sZ?G2H9!sL$Gi2H2H!#3I$H!sX?I2H!#3}$Ii2J2H!#4?$J!sX?K2H!#4s$Ki2L2H!#55$L!sX'00!sX5M1r!v#$Mi2N1q!s1$Ni2O2H3!s2$Oi2P2H2!s2$Pi2Q2H1!s2$Qi2R2H0!s2$Ri2S1H!s1$Si2T7__sat38!s7$Ti2U!s7&9!s7$Ui2V!s7%4!sd%Vi2W!s7&!t%%Wi2X!s7&!tF%Xi2Y!s7&!tc%Yi2Z!s7&4!s7$Zi2[!s7&5!s7$[i2\!s7&6!s7$\i2]!s7&7!s7$]i2^!s7&!tx%^i2_!s7&!tx%_i2`!s7%5!tx%`O2i2a2Hi!vt$!%'6$!%:451GQ!|s$3T!%0@JO:S4MO!%:i;G!#3o%!$=Z~!$=Z~!$=Z[p!%5X{Osp+03U!wlKO:S4N!%6,%4OO2Q1{Q4O!%6,5e!x}1p+01oO!%2{%If1Q2NQ2PQ2TQ2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2]Q2^Q2_Q2`Q2aQ2bQ2dQ2fQ2gQ2iQ2lQ2mQ2nQ2pQ2sQ2tQ2uQ2yQ2zQ2}Q2~Q32Q33Q35Q36Q38Q!$@[$!$<E'!$<;,D!y~%!$<13g!$<1'!$<#,G!sS&?Q!$7p$!$7f3k!$7f'3BQ!$/d$3EQ!$'U$!$'K3o!$'K'3HQ!#{I$3KQ!#w:$!#w033!#w0'3NQ!#o-$3QQ!#jw$!#jm37!#jm'3TQ!#bkBQ3fQ!#]]%!#[a6jf8Q3m!#]?-l!#[\11Q3nO4Q!#[?%!#Im;!#WkC!#VXD!#T8D!#R#D!#PSa!#PH2@!#PH,P!#NMJ!#Os`!#Oc%!t<4!#KT4Q4CQ4EpB212!#8Z$!#8O$!#<7$!#<c$!#<u$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$AQ4Gf0Q4JQ!#?a,Y!#?a4;!#?a8g!#?a$!tU$B!sw$C!s+$!#?H=!sF$E!s+$F!sLBG!s+$H!sLBI!s+$J!sLBK!s+$!#>n=!u:$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`O!#Br$!#<b97Q!#<,;pQ!#7_+Q!#7_%Q!#7_6OVi2b3f3!y>%bi2c3f3!#BP$ci2d3f3!#B7$di2e3f3!#B8$ei2f3f3!#Dl$fi2g3f3!tx%gi2h3f3!#DR$hi2i3f3!w&%ii2j3f!zB&ji2k3f!zU&ki2l3f!zh&li2m3f2!tP%mi2n3f2!tP%ni2o3f2!tP%oi2p3f2!tP%pi2q3f2!tP%qi2r3f2!tP%ri2s3f2!tP%si2t3f1!tP%ti2u3f1!tP%ui2v3f1!tP%vi2w3f1!tP%wi2x3f1!tP%xi2y3f1!tP%yi2z3f!#Gh%zi2{3f!#Gh%{i2|3f!#GN%|i2}3f!#GN%}i2~2f!tO%~i302f!tN$30i312f!tM$31i322f!tL$32i332f!tK$33i342f!tJ$34i352f!tI$35i362f!tH$36i372f!tG$37!'1%mUi389df_statusi397df_blkwi3:!s1&pi3;!s1&hi3<!s1&bi3=8df_wbitsi3>!s2$sizei3?!s2$maski3@6!s>$zi3A8df_h!sT%B!s2$!sT%C!s2$!sT%D9!s>$hifti3E6df_lbsi3F6df_pbsi3G!tz$ymendi3H5df_wli3I5df_pli3J5df_hli3K5!tt$i3L5df_tli3M9df_gzheadi3N9df_methodi3O8df_leveli3P;!v&$rategyi3Q7df_wrapi3R!s@&starti3S6df_insi3T7df_looki3U5df_sli3V5df_msi3W5df_ihi3X!th$wi3Y!th$si3Z!v8$bvi3[!uU%vi3\6!vB$vn!#4|%101U113813913:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\!{%$!{;%!{N%2i3]7ds_slid!z>$]i3^!s7$trm!s7$^i3_Bds_pending_bu!yO%B013_i3`;ds_head!s;+`i3a;ds_prev!s;+ai3b=ds_window!s=+bi3c;ds_sel!s|,ci3d=ds_high_water!s=$di3e;ds_bi_va!t}'ei3f9!s;%buf!s9$fi3g9ds_insert!s9$gi3h:ds_matches!s:$hi3i=!u_$atic_len!s=$ii3j:ds_opt!s:+ji3k:ds_sym_en!tG%ki3l;!s:&nex!t6%li3m>ds_lit_bufsize!s>$mi3n8ds_depth!s8$ni3o!vX&p_max!s;$oi3p!s;+!tK'pi3q7!s;&!s7$qi3r!u~$l_coun!tH%ri3s>!s;%max_cod!tH%si3t=ds_d!s=1ti3u=ds_!sT2ui3v=!sl%tree_dl!s=$vi3w!s=/fc!s=$wi3x?ds_dyn_d!sV/xi3y!s?1!sX&yi3z!s?'l!sX/zi3{!s?1!sX&{i3|=ds_nice!x,%!s=$|i3}=ds_good!s=-}i3~!w[$!~C&!s;$~i408ds!~d%pB0140i41A!x}$x_lazy!sh,41i42C!sA&chain_leng!w{%42i43>!{@'!s>-3i44<ds_lookahea!y8$44i45>!z3'_sta!zK%45i46!ts&!s;,6i47B!sS+availabl!w\$47i48=!tE'!ty,8i49?!sY+!t]-9i4:!xz%ock!tG-:i4;!|f$ash_shif!s=%;i4<<!s='mas!};$4<i4=!s<+bit!|C$4=i4>!s<+!{E'4>i4?8!}$%_!tQ%?i4@!zs&!v'%@i4A7!u:&!s7$Ai4B>!~o,!sr+Bi4C9!s>+!s9$Ci4D!s9$!tl,Di4E!s9%!ti+Ei4F!s9%!sr+Fi4G!{L$ast_flus!tk%Gi4H9ds!#8r%!s9$Hi4I:ds_gzinde!}D$4Ii4J9!s:$!u<+Ji4K7ds_wr!}B%4Ki4L:!#5s+!s:$Li4M>!#6/,ou!w-%Mi4NC!#6G1!ty+Ni4O>!sC1!s>$Oi4P9!#4T%u!u_%P!&uyD!'IG~!'IG+i4Q1dn0114Q0001s114P14O14N14M14L14K14J14I14H14G14F14E14D14C14B14A14@14?14>14=14<14;14:14914814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13b13a13`13_13^13]!'D}%3i4R2SR!w<$Ri4S2L!s2%Si4T2PU!s2$Ti4U2H!s2%!s+$!#<M14V1c!sC$Vi4W1n!s1$Wi4X2lz!s2$Xi4Y1!yO%Yi4Z1!yn%Zi4[1!zl%[i4\1m!s1$\i4]2s!yd%]i4^1!#4}$^i4_1!s<%_o").
Qed.

(** dinv through the canonical form: the fields that read level / strategy / matches / head / prev get their facts as
    premises; every other field is the old one *)
Lemma dinv_swU : forall t l st m h p g lz n c, DeflateInv.dinv t ->
  0 <= m <= 2 -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  (l = 0 -> 0 <= ds_block_start t) ->
  (ds_match_available t = 1 -> l <> 0 -> 1 <= ds_strstart t) ->
  (1 <= l <= 3 -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> ds_match_length t < MIN_MATCH) ->
  (1 <= l <= 3 -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> ds_prev_length t = 0 \/ ds_prev_length t = MIN_MATCH - 1) ->
  (4 <= l -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE -> MIN_MATCH <= ds_match_length t ->
     1 <= ds_strstart t
     /\ 1 <= wrap32 (ds_strstart t - 1 - ds_match_start t) <= ds_w_size t - MIN_LOOKAHEAD
     /\ ds_match_length t <= ds_lookahead t + 1) ->
  (l <> 0 -> exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart t + 0) (ds_w_size t) h p (ds_hash_size t)) ->
  (exists syms, DeflateInv.dsyms syms t
     /\ (l <> 0 -> ds_strstart t - ds_block_start t <= DeflateInv.zcovS syms + ds_match_available t)) ->
  (l = 0 -> ds_lookahead t = 0) ->
  (l = 0 -> ds_sym_next t = 0) ->
  (ds_match_available t <> 0 -> 4 <= l /\ (st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE)) ->
  DeflateInv.dinv (swU t l st m h p g lz n c).
Proof.
  intros t l st m h p g lz n c D MR HU PU PBS PMA PFA PFL PSL PHA PSY PLK PSN PMS.
  destruct t.
  destruct D as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
                 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41].
  cbn in PBS, PMA, PFA, PFL, PSL, PHA, PLK, PSN, PMS.
  eapply (DeflateInv.MkDINV 3 0 true);
    [ (* di_cty: the new head / prev tables *)
      destruct H1 as [k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13];
      eapply DeflateInvKeep.CTY;
        [ exact k1 | exact k2 | exact k3 | exact k4 | exact k5 | exact k6 | exact k7 | exact k8 | exact k9
        | exact k10 | exact PU | exact HU | exact k13 ]
    | exact H2 | exact H3 | exact H4 | exact H5 | exact H6
    | cbn; exact PBS
    | exact H8 | exact H9 | exact H10 | exact H11 | exact H12 | exact H13 | exact H14
    | cbn; exact PMA
    | cbn; exact MR
    | unfold DeflateInv.lz_strat; cbn; intros _; exact PFA
    | unfold DeflateInv.fastpl_ok, DeflateInv.lz_strat; cbn; exact PFL
    | unfold DeflateInv.lz_strat; cbn; intros _; exact PSL
    | unfold DeflateInv.slow1_ok; cbn; intros _ _; exact (proj1 H12)
    | unfold DeflateInv.dhashb; cbn; exact PHA
    | destruct PSY as (syms & DS & COV); exists syms; split;
        [ eapply DeflInvTally.dsyms_keep;
            [ exact DS | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
            | reflexivity | reflexivity ]
        | cbn; exact COV ]
    | exact H23 | exact H24 | exact H25 | exact H26 | exact H27 | exact H28 | exact H29 | exact H30 | exact H31
    | exact H32 | exact H33 | exact H34 | exact H35
    | cbn; exact PLK
    | cbn; exact PSN
    | exact H38 | exact H39
    | unfold DeflateInv.lz_strat; cbn; exact PMS
    | exact H41 ].
Qed.

(** a level in the same func class *)
Lemma cls_same : forall L l, 0 <= L <= 9 -> 0 <= l <= 9 -> DeflateParams.cfg_func l = DeflateParams.cfg_func L ->
  (l = 0 <-> L = 0) /\ (1 <= l <= 3 <-> 1 <= L <= 3) /\ (4 <= l <-> 4 <= L).
Proof.
  intros L l HL Hl E. unfold DeflateParams.cfg_func in E.
  destruct (Z.eqb_spec l 0), (Z.eqb_spec L 0), (Z.leb_spec l 3), (Z.leb_spec L 3); try discriminate E; lia.
Qed.

(** the class-change premise of RDI_PARAMS_SWITCH (r17g) *)
Definition swcc (ds : deflate_state) (l st : Z) : Prop :=
  (negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func l =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (l = 0 -> ds_sym_next ds = 0).

(** what a class or strategy change gives (CC and LZ0s), and what keeping both gives *)
Lemma sw_cases : forall ds l st, 0 <= ds_level ds <= 9 -> ZdRdiDefU.r_lz0s ds -> 0 <= l <= 9 -> swcc ds l st ->
  (ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (l = 0 -> ds_sym_next ds = 0)
   /\ ds_match_length ds < MIN_MATCH /\ (ds_prev_length ds = 0 \/ ds_prev_length ds = MIN_MATCH - 1)
   /\ ds_match_available ds = 0)
  \/ (st = ds_strategy ds /\ (l = 0 <-> ds_level ds = 0) /\ (1 <= l <= 3 <-> 1 <= ds_level ds <= 3)
      /\ (4 <= l <-> 4 <= ds_level ds)).
Proof.
  intros ds l st LvR (LZ1 & LZ2 & LZ3 & LZ4 & LZ5) LR CC.
  destruct (negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func l =? DeflateParams.cfg_func (ds_level ds))) eqn:CH.
  - left. destruct (CC CH) as (SS & LA & SN). destruct (LZ3 (or_introl LA)) as (ML & PL).
    split; [exact SS|]. split; [exact LA|]. split; [exact SN|]. split; [exact ML|].
    split; [unfold MIN_MATCH in *; lia|].
    destruct (Z.eq_dec (ds_match_available ds) 0) as [M0|M0]; [exact M0|]. specialize (LZ4 M0). lia.
  - right. apply orb_false_iff in CH as [C1 C2]. apply negb_false_iff, Z.eqb_eq in C1. apply negb_false_iff, Z.eqb_eq in C2.
    split; [exact C1|]. exact (cls_same (ds_level ds) l LvR LR C2).
Qed.

(** dinv through the switch's canonical form, the level-dependent premises discharged from DI, LZ0s and the class-change
    premise; the branch supplies the matches, the tables and their chain *)
Lemma dinv_sw_gen : forall ds l st m h p g lz n c, DeflateInv.DI ds -> ZdRdiDefU.r_lz0s ds -> 0 <= l <= 9 ->
  swcc ds l st -> 0 <= m <= 2 -> DeflateInvKeep.u16a h -> DeflateInvKeep.u16a p ->
  (l <> 0 -> exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart ds + 0) (ds_w_size ds) h p (ds_hash_size ds)) ->
  DeflateInv.dinv (DeflateInv.zin (swU ds l st m h p g lz n c)).
Proof.
  intros ds l st m h p g lz n c DI0 LZ LR CC MR HU PU HA.
  pose proof (sw_cases ds l st (DeflateInv.cf_level _ (proj1 DI0)) LZ LR CC) as CS.
  destruct DI0 as [C D]. rewrite zin_swU.
  pose proof (DeflateInv.di_str _ _ _ _ D) as STR. pose proof (DeflateInv.di_bs0 _ _ _ _ D) as BS0.
  pose proof (DeflateInv.di_ma _ _ _ _ D) as MA. pose proof (DeflateInv.di_ma1 _ _ _ _ D) as MA1.
  pose proof (DeflateInv.di_fast _ _ _ _ D) as FA. pose proof (DeflateInv.di_fastpl _ _ _ _ D) as FPL.
  pose proof (DeflateInv.di_slow _ _ _ _ D) as SL. pose proof (DeflateInv.di_syms _ _ _ _ D) as SY.
  pose proof (DeflateInv.di_look0 _ _ _ _ D) as LK0. pose proof (DeflateInv.di_sn0 _ _ _ _ D) as SN0.
  pose proof (DeflateInv.di_maslow _ _ _ _ D) as MS.
  unfold DeflateInv.fastpl_ok, DeflateInv.lz_strat in FPL. unfold DeflateInv.lz_strat in FA, SL, MS.
  unfold DeflateInv.zin in STR, BS0, MA, MA1, FA, FPL, SL, LK0, SN0, MS.
  ZdDeqBaseU.pj_in STR. ZdDeqBaseU.pj_in BS0. ZdDeqBaseU.pj_in MA. ZdDeqBaseU.pj_in MA1. ZdDeqBaseU.pj_in FA.
  ZdDeqBaseU.pj_in FPL. ZdDeqBaseU.pj_in SL. ZdDeqBaseU.pj_in LK0. ZdDeqBaseU.pj_in SN0. ZdDeqBaseU.pj_in MS.
  apply dinv_swU; [exact D | exact MR | exact HU | exact PU | | | | | | exact HA | | | | ];
    unfold DeflateInv.zin; ZdDeqBaseU.pj.
  - (* bs0 *) intros L0. destruct CS as [(SS & _)|(_ & E0 & _)]; [rewrite <- SS; exact STR| exact (BS0 (proj1 E0 L0))].
  - (* ma1 *) intros M1 Hl. destruct CS as [(_ & _ & _ & _ & _ & M0)|(_ & E0 & _)]; [lia|].
    apply MA1; [exact M1|]. intros L0. apply Hl. exact (proj2 E0 L0).
  - (* fast *) intros Hl Hs. destruct CS as [(_ & _ & _ & ML & _)|(ES & _ & E1 & _)]; [exact ML|].
    subst st. exact (FA eq_refl (proj1 E1 Hl) Hs).
  - (* fastpl *) intros Hl Hs. destruct CS as [(_ & _ & _ & _ & PL & _)|(ES & _ & E1 & _)]; [exact PL|].
    subst st. exact (FPL (proj1 E1 Hl) Hs).
  - (* slow *) intros Hl Hs Hm. destruct CS as [(_ & _ & _ & ML & _)|(ES & _ & _ & E2)]; [clear -ML Hm; lia|].
    subst st. exact (SL eq_refl (proj1 E2 Hl) Hs Hm).
  - (* syms and the coverage *) destruct SY as (syms & DS & COV). exists syms. split; [exact DS|].
    intros Hl. unfold DeflateInv.zin in COV. ZdDeqBaseU.pj_in COV.
    destruct CS as [(SS & _)|(_ & E0 & _)].
    + (*                (      G12,     speed fix): lia on the two facts it needs (was: the whole context, up to 4.6 s u) *)
      pose proof (DeflInvTally.zcovS_nonneg syms (DeflateInv.sy_valid _ _ DS)) as ZN. rewrite SS. clear -ZN MA. lia.
    + apply COV. intros L0. apply Hl. exact (proj2 E0 L0).
  - (* look0 *) intros L0. destruct CS as [(_ & LA & _)|(_ & E0 & _)]; [exact LA| exact (LK0 (proj1 E0 L0))].
  - (* sn0 *) intros L0. destruct CS as [(_ & _ & SN & _)|(_ & E0 & _)]; [exact (SN L0)| exact (SN0 (proj1 E0 L0))].
  - (* maslow *) intros M.
    (*                (      G12,      cold re-measure       ): lia on the case fact and M only, the old lia as fallback
       (lia over the whole context: 3.7 s u in a COLD build; the 0.88 of z15 was a warm lia cache) *)
    destruct CS as [(_ & _ & _ & _ & _ & M0)|(ES & _ & _ & E2)]; [first [ (clear - M M0; lia) | lia ]|].
    subst st. destruct (MS M) as (L4 & LS). split; [exact (proj2 E2 L4)| exact LS].
Qed.

(** DI through the switch *)
Lemma DI_switch : forall ds l st, DeflateInv.DI ds -> ZdRdiStmtU.HZ1 ds -> ZdRdiDefU.r_lz0s ds ->
  0 <= l <= 9 -> 0 <= st <= Z_FIXED -> swcc ds l st ->
  DeflateInv.DI (DeflateParams.deflateParams_switch ds l st).
Proof.
  intros ds l st DI0 HZ LZ LR SR CC. pose proof DI0 as [C D].
  pose proof (DeflateInv.cf_hl _ C) as HL. pose proof (DeflateInv.cf_pl _ C) as PL.
  pose proof (DeflateInv.cf_hsize _ C) as HS. pose proof (DeflateInv.cf_wsize _ C) as WS.
  pose proof (DeflateInv.cf_hbits _ C) as HB. pose proof (DeflateInv.cf_wbits _ C) as WB.
  pose proof (DeflateInv.cf_table _ C) as TB.
  pose proof (DeflateInv.di_cty _ _ _ _ D) as CT.
  pose proof (DeflateInvKeep.ct_head _ CT) as CTH. pose proof (DeflateInvKeep.ct_prev _ CT) as CTP.
  pose proof (DeflateInv.di_hash _ _ _ _ D) as HH. pose proof (DeflateInv.di_matches _ _ _ _ D) as MT.
  pose proof (DeflateInv.di_str _ _ _ _ D) as STR.
  unfold DeflateInv.zin in CTH, CTP, HH, MT, STR. ZdDeqBaseU.pj_in CTH. ZdDeqBaseU.pj_in CTP.
  ZdDeqBaseU.pj_in MT. ZdDeqBaseU.pj_in STR.
  assert (HSP : 0 < ds_hash_size ds) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (WSP : 0 < ds_w_size ds) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  assert (SR4 : 0 <= st <= 4) by (unfold Z_FIXED in SR; lia).
  rewrite sw_form.
  destruct (Z.eqb_spec (ds_level ds) l) as [EL|NEL].
  - (* the level kept: only the strategy changes *)
    split.
    + apply dcfg_swU; [exact C | exact HL | exact PL | | exact LR | exact SR4]. rewrite <- EL. exact TB.
    + apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
      intros Hl. rewrite <- EL in Hl. exact (HH Hl).
  - destruct (configuration_table l) as [[[g lz] n] c] eqn:ECT.
    pose proof (DeflateInv.cfg_table_ok l LR) as TOK. rewrite ECT in TOK.
    assert (OK : DeflateInv.cfg_okt g lz n c l) by exact TOK.
    destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)) eqn:EZ.
    + apply andb_true_iff in EZ as [L0 M0]. apply Z.eqb_eq in L0. apply negb_true_iff, Z.eqb_neq in M0.
      destruct (Z.eqb_spec (ds_matches ds) 1) as [M1|M1].
      * (* from level 0 with one match: slide_hash *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite slh_len; exact HL | rewrite slp_len; exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | apply slh_u16; [exact HL| lia| exact CTH]
             | apply slp_u16; [exact PL| lia| exact CTP] |].
           intros Hl. destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M1 in HC.
           exists (fun q => Ins (q + ds_w_size ds) /\ 0 < q).
           replace (ds_strstart ds + 0) with (ds_strstart ds + 1 * ds_w_size ds - ds_w_size ds) by lia.
           unfold slh, slp.
           apply DeflateInvHash.hc_inv_slide;
             [ exact HC | exact WSP | lia | lia | symmetry; exact HL | symmetry; exact PL
             | intros j Hj; apply CTH; lia | intros j Hj; apply CTP; lia ].
      * (* from level 0 with two matches: clear_hash *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite clrh_len; exact HL | exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | exact (clrh_u16 ds HL) | exact CTP |].
           intros Hl. exists (fun _ => False). apply DeflateInvHash.hc_inv_empty.
           intros j Hj. exact (clrh_get ds j HL Hj).
    + (* the tables kept *)
      split.
      * apply dcfg_swU; [exact C | exact HL | exact PL | exact OK | exact LR | exact SR4].
      * apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
        intros Hl. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0].
        -- assert (M0 : ds_matches ds = 0).
           { rewrite L0 in EZ. cbn [Z.eqb andb] in EZ. apply negb_false_iff, Z.eqb_eq in EZ. exact EZ. }
           destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M0, Z.mul_0_l in HC. exists Ins. exact HC.
        -- exact (HH L0).
Qed.

(** dwf through the switch: the tables keep their lengths and their u16 cells *)
Lemma dwf_switch : forall ds l st, RefDeflateRel.dwf ds -> 0 <= l <= 9 -> 0 <= st <= Z_FIXED ->
  RefDeflateRel.dwf (DeflateParams.deflateParams_switch ds l st).
Proof.
  intros ds l st W LR SR.
  pose proof (RefDeflateRel.df_hl _ W) as HL. pose proof (RefDeflateRel.df_pl _ W) as PL.
  pose proof (RefDeflateRel.df_hsize _ W) as HS. pose proof (RefDeflateRel.df_wsize _ W) as WS.
  pose proof (RefDeflateRel.df_hbits _ W) as HB. pose proof (RefDeflateRel.df_wbits _ W) as WB.
  assert (UH : DeflateInvKeep.u16a (ds_head ds)).
  { intros i Hi. apply (RefDeflateRel.df_hbv _ W). rewrite <- HL. exact Hi. }
  assert (UP : DeflateInvKeep.u16a (ds_prev ds)).
  { intros i Hi. apply (RefDeflateRel.df_pbv _ W). rewrite <- PL. exact Hi. }
  assert (HSP : 0 < ds_hash_size ds) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (WSP : 0 < ds_w_size ds) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  rewrite sw_form.
  destruct (ds_level ds =? l); [apply dwf_swU; [exact W | exact HL | exact PL | exact UH | exact UP | exact LR | exact SR]|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|].
  - apply dwf_set_slid.
    apply dwf_swU; [exact W | rewrite slh_len; exact HL | rewrite slp_len; exact PL | apply slh_u16; [exact HL| lia| exact UH]
                   | apply slp_u16; [exact PL| lia| exact UP] | exact LR | exact SR].
  - apply dwf_set_slid.
    apply dwf_swU; [exact W | rewrite clrh_len; exact HL | exact PL | exact (clrh_u16 ds HL) | exact UP | exact LR | exact SR].
  - apply dwf_swU; [exact W | exact HL | exact PL | exact UH | exact UP | exact LR | exact SR].
Qed.

(** the fields the switch keeps, and its level / strategy *)
Lemma sw_keep : forall ds l st,
  ds_level (DeflateParams.deflateParams_switch ds l st) = l
  /\ ds_strategy (DeflateParams.deflateParams_switch ds l st) = st
  /\ ds_gzhead (DeflateParams.deflateParams_switch ds l st) = ds_gzhead ds
  /\ ds_wrap (DeflateParams.deflateParams_switch ds l st) = ds_wrap ds
  /\ ds_status (DeflateParams.deflateParams_switch ds l st) = ds_status ds
  /\ ds_strstart (DeflateParams.deflateParams_switch ds l st) = ds_strstart ds
  /\ ds_block_start (DeflateParams.deflateParams_switch ds l st) = ds_block_start ds
  /\ ds_lookahead (DeflateParams.deflateParams_switch ds l st) = ds_lookahead ds
  /\ ds_high_water (DeflateParams.deflateParams_switch ds l st) = ds_high_water ds
  /\ ds_window_size (DeflateParams.deflateParams_switch ds l st) = ds_window_size ds
  /\ ds_match_length (DeflateParams.deflateParams_switch ds l st) = ds_match_length ds
  /\ ds_prev_length (DeflateParams.deflateParams_switch ds l st) = ds_prev_length ds
  /\ ds_match_available (DeflateParams.deflateParams_switch ds l st) = ds_match_available ds
  /\ ds_pending (DeflateParams.deflateParams_switch ds l st) = ds_pending ds
  /\ ds_bi_valid (DeflateParams.deflateParams_switch ds l st) = ds_bi_valid ds
  /\ ds_bi_buf (DeflateParams.deflateParams_switch ds l st) = ds_bi_buf ds
  /\ ds_sym_next (DeflateParams.deflateParams_switch ds l st) = ds_sym_next ds.
Proof.
  intros ds l st. rewrite sw_form.
  destruct (Z.eqb_spec (ds_level ds) l) as [EL|NEL].
  - unfold swU. ZdDeqBaseU.pj. repeat split; reflexivity.
  - destruct (configuration_table l) as [[[g lz] n] c].
    destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|];
      unfold swU; ZdDeqBaseU.pj; repeat split; reflexivity.
Qed.

(** the header normalization r_hn commutes with the switch (they write disjoint fields) *)
Lemma rhs_sw : forall ds l st,
  ZdRdiDefU.r_hs (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_hs ds) l st.
Proof.
  intros ds l st. rewrite !sw_form. unfold ZdRdiDefU.r_hs, ZdRdiDefU.r_sg. ZdDeqBaseU.pj.
  destruct (ds_level ds =? l); [destruct ds; reflexivity|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|]; destruct ds; reflexivity.
Qed.
Lemma rzb_sw : forall ds l st,
  ZdRdiDefU.r_zb (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_zb ds) l st.
Proof.
  intros ds l st. rewrite !sw_form. unfold ZdRdiDefU.r_zb. ZdDeqBaseU.pj.
  destruct (ds_level ds =? l); [destruct ds; reflexivity|].
  destruct (configuration_table l) as [[[g lz] n] c].
  destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)); [destruct (ds_matches ds =? 1)|]; destruct ds; reflexivity.
Qed.
Lemma rhn_sw : forall ds l st,
  ZdRdiDefU.r_hn (DeflateParams.deflateParams_switch ds l st) = DeflateParams.deflateParams_switch (ZdRdiDefU.r_hn ds) l st.
Proof.
  intros ds l st.
  pose proof (sw_keep ds l st) as (_ & _ & _ & _ & KST & _ & _ & _ & _ & _ & _ & _ & _ & KP & KBV & _).
  assert (HZ : ZdRdiDefU.r_hz (DeflateParams.deflateParams_switch ds l st) = ZdRdiDefU.r_hz ds)
    by (unfold ZdRdiDefU.r_hz, ZdRdiDefU.r_hdr4; rewrite KST, KP, KBV; reflexivity).
  unfold ZdRdiDefU.r_hn. rewrite HZ.
  destruct (ZdRdiDefU.r_hz ds); [rewrite rhs_sw, rzb_sw; reflexivity| apply rhs_sw].
Qed.

(** the fields the switch's premises read, through r_hn *)
Lemma rhn_keep : forall ds,
  ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_matches (ZdRdiDefU.r_hn ds) = ds_matches ds
  /\ ds_strategy (ZdRdiDefU.r_hn ds) = ds_strategy ds /\ ds_strstart (ZdRdiDefU.r_hn ds) = ds_strstart ds
  /\ ds_block_start (ZdRdiDefU.r_hn ds) = ds_block_start ds /\ ds_lookahead (ZdRdiDefU.r_hn ds) = ds_lookahead ds
  /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds /\ ds_w_size (ZdRdiDefU.r_hn ds) = ds_w_size ds
  /\ ds_head (ZdRdiDefU.r_hn ds) = ds_head ds /\ ds_prev (ZdRdiDefU.r_hn ds) = ds_prev ds
  /\ ds_hash_size (ZdRdiDefU.r_hn ds) = ds_hash_size ds /\ ds_match_length (ZdRdiDefU.r_hn ds) = ds_match_length ds
  /\ ds_prev_length (ZdRdiDefU.r_hn ds) = ds_prev_length ds
  /\ ds_match_available (ZdRdiDefU.r_hn ds) = ds_match_available ds.
Proof.
  intros ds. unfold ZdRdiDefU.r_hn.
  destruct (ZdRdiDefU.r_hz ds); unfold ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg; ZdDeqBaseU.pj;
    repeat split; reflexivity.
Qed.

Theorem rdi_params_switch : ZdRdiStmtU.RDI_PARAMS_SWITCH.
Proof.
  intros ds z level strategy R4 RD HZ LR SR CC.
  change (swcc ds level strategy) in CC.
  destruct RD as (DW & DI0 & DG & HW & DA & LZ).
  pose proof (sw_keep ds level strategy)
    as (KL & KS & KG & KW & KST & KSS & KBS & KLA & KHW & KWS & KML & KPL & KMA & KP & KBV & KBB & KSN).
  (* the old level's range, from DI or from the header's DI *)
  assert (LvR : 0 <= ds_level ds <= 9).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
    - exact (DeflateInv.cf_level _ (proj1 (DI0 G))).
    - destruct (DG G) as ((DIG & _) & _). pose proof (DeflateInv.cf_level _ (proj1 DIG)) as X.
      pose proof (rhn_keep ds) as (E & _). rewrite E in X. exact X. }
  split; [| split; [| split; [| split; [| split]]]].
  - (* dwf *) intros G. rewrite KG in G. exact (dwf_switch ds level strategy (DW G) LR SR).
  - (* DI *) intros G. rewrite KG in G. exact (DI_switch ds level strategy (DI0 G) HZ LZ LR SR CC).
  - (* a header record: DIG through r_hn, the wrap facts kept *)
    intros G. rewrite KG in G. destruct (DG G) as ((DIG & BV & BB & H4 & GZ) & FW & W2).
    rewrite KST, KW. split; [| split; [exact FW| exact W2]].
    pose proof (rhn_keep ds) as (EL & EM & ES & ESS & EBS & ELA & ESN & EWS & EH & EP & EHS & EML & EPL & EMA).
    unfold ZdRdiDefU.r_DIG. rewrite rhn_sw, KBV, KBB, KST, KSN, KW.
    split; [| split; [exact BV| split; [exact BB| split; [exact H4| exact GZ]]]].
    apply DI_switch; [exact DIG | | | exact LR | exact SR |].
    + unfold ZdRdiStmtU.HZ1. rewrite EL, EM, ESS, EWS, EH, EP, EHS. exact HZ.
    + unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite EML, EPL, ELA, EL, ES, EMA, EBS, ESS. exact LZ.
    + unfold swcc. rewrite ES, EL, ESS, EBS, ELA, ESN. exact CC.
  - (* HWI *)
    unfold DeflateDeqLz.HWI. rewrite KSS, KLA, KHW, KWS, KL. destruct HW as (HW1 & HW2). split; [exact HW1|].
    intros Hl Hla. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0]; [| exact (HW2 L0 Hla)].
    exfalso.
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & LA & _)|(_ & E0 & _)]; [unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hla; lia|].
    exact (Hl (proj2 E0 L0)).
  - (* the stream's adler: the wrap is kept *) rewrite KW. exact DA.
  - (* LZ0s: the lengths and the pending match are kept; the slow class may change only with no lookahead *)
    unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite KML, KPL, KLA, KMA, KBS, KSS, KL, KS.
    pose proof LZ as (LZ1 & LZ2 & LZ3 & LZ4 & LZ5). unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in LZ3.
    split; [exact LZ1|]. split; [exact LZ2|]. split; [| split; [exact LZ4| exact LZ5]].
    intros [LA|NS]; [exact (LZ3 (or_introl LA))|].
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & _ & _ & ML & PL & _)|(EST & _ & _ & E2)].
    + split; [exact ML|]. unfold MIN_MATCH in *. lia.
    + apply LZ3. right. intros (L4 & LS). apply NS. split; [exact (proj2 E2 L4)| rewrite EST; exact LS].
Qed.


(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarbBase InflateGarbFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvFastA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflateInvFastB () := KReplay.lz_vm "##drI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateFast7fromptr00C!t#e6ZIface3arr!u;,4Init5Logic2eq00!s@29Datatypes4bool!tVh:!uW&Inv7term_okK!s|e<!s|&State8codetype02K!uGA1C!v%73notC56Stdlib6ZArith6BinInt1Z4landC!u$r7code_opK!yu?2!sD=8positive!sKI3!t6@1!ur<2le!ups9!up$bits!zT83and00!t_>!wo=3pow!s_=ge!s_=sub!sC=add!sC=mul!wFG1!vdf=!|V,Tab<!|Y&_LENS!~>9o!#3Nh!|x5_val!v1<6shiftl!#3y9x!#62s3ffs!u^h?!s{&GarbFast7len_preK!t~v!#4589False_ind!sE86eq_indK!#7s:!y{u=op_base_tests!xa<>pow_pos_nonneg!xi84True!~7>:pow!sf&!#7i<list01I4!sj&9micromega:ZM!s1';!t#%!uu$!#:~>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#>7=!v>$!t8J5!sm<6option02!wn<8B!up&C!z_@CZ!sT$Checker_sound!sXA=!sX0C!zS<4fin!#:J<:!#7?$_1_l!{\@!y@G!wWF4!#4r78!#4r$_rC!#6Tp9fpull2_ifC!xv<neg!#=}=eqb!tbr5fdrop!s{r8fset_len!u@=lt!u@s6f_bits!v>tpull!#LXl6wrap32!ttt!w4$!vothold!tyszmask!#AAmInvFastB8!{0$_eq!#3??3!#DBAr!sF<8eqb_spec!#;';7reflect00C;!uUt4Trip>!#3H'!tX$!#?kA2K!#7X?!#?k/2!#9qC5Psatz06!sOK4!#6}=3Pol01!#OV?3!t6K!#<C<3nat!sEC1!vBN!#9kF7!#=YH1!#EV75False!#A]7!#:W1!#:zE5!tXI4!{w=modulo!#IA9x!x-/!s@-3and!#T[=8lt!|TB8BoolSpec!#MGo!#3++pull!#3+8!yu85!sOK7!#8sl7arr_get!#6yq7x_input!vuv;extra_bou!#\ug!u~&9!#;s$_id!{UE7!#3T=N!#_YC2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Ltac fred :=
  cbv beta iota zeta delta [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob
                            fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fsf].
Tactic Notation "fred" "in" hyp(H) :=
  cbv beta iota zeta delta [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob
                            fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fsf] in H.
Ltac bsimp := cbn [andb orb negb xorb Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Pos.eqb].

(* [comment removed for export] *)
Definition FB (f : ffs) : Prop := 0 <= f_bits f < 64 /\ 0 <= f_hold f < 2 ^ f_bits f.

Lemma fpull_eq : forall x i o h b l d op fr ob,
  0 <= b -> b + 8 <= 64 -> 0 <= h < 2 ^ b -> 0 <= arr_get (x_input x) i < 256 ->
  fpull x (mkF i o h b l d op fr ob) = mkF (i + 1) o (h + arr_get (x_input x) i * 2 ^ b) (b + 8) l d op fr ob
  /\ 0 <= h + arr_get (x_input x) i * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros x i o h b l d op fr ob Hb Hb8 Hh Hby. unfold fpull. fred.
  destruct (pull_acc h b (arr_get (x_input x) i) Hb Hb8 Hh Hby) as [EW RG]. rewrite EW. rewrite (wrap32_id (b + 8)) by lia.
  split; [reflexivity | exact RG].
Qed.

Lemma fdrop_eq : forall i o h b l d op fr ob n,
  0 <= n <= b -> b < 64 -> 0 <= h < 2 ^ b ->
  fdrop (mkF i o h b l d op fr ob) n = mkF i o (Z.shiftr h n) (b - n) l d op fr ob /\ 0 <= Z.shiftr h n < 2 ^ (b - n).
Proof.
  intros i o h b l d op fr ob n Hn Hb Hh. unfold fdrop. fred.
  destruct (drop_acc h b n Hn Hb Hh) as [EW RG]. rewrite EW. split; [reflexivity | exact RG].
Qed.

(* [comment removed for export] *)
Lemma extra_bound : forall h n, 0 <= n -> 0 <= Z.land (wrap32 h) (zmask n) < 2 ^ n.
Proof. intros h n Hn. apply (BITSv_bound h n Hn). Qed.

(* [comment removed for export] *)
Lemma ones_index : forall h n, 0 <= n -> 0 <= Z.land h (Z.ones n) < 2 ^ n.
Proof. intros h n Hn. apply land_ones_bound. exact Hn. Qed.
Lemma zmask_index : forall h n, 0 <= n <= 15 -> 0 <= Z.land h (zmask n) < 2 ^ n.
Proof. intros h n Hn. rewrite zmask_ones by lia. rewrite Z.min_l by lia. apply land_ones_bound. lia. Qed.

Lemma obytes_set : forall ON ob k v, obytes ON ob -> 0 <= v < 256 -> obytes ON (arr_set ob k v).
Proof.
  intros ON ob k v [L B] Hv. split; [rewrite arr_len_set; exact L|].
  intros i Hi. rewrite arr_get_set. destruct ((k =? i) && arr_inb ob k); [exact Hv | apply B; exact Hi].
Qed.
Lemma wrap8_range : forall z, 0 <= wrap8 z < 256.
Proof. intros z. unfold wrap8. change 255 with (Z.ones 8). apply land_ones_bound. lia. Qed.

Section Trip.
  Variables (x : ffx) (s : inflate_state) (NI NO : Z).
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis NIpos : 0 <= NI.
  Hypothesis Xinb : forall i, 0 <= i < NI -> 0 <= arr_get (x_input x) i < 256.
  Hypothesis Xwinb : forall i, 0 <= i < arr_len (x_window x) -> 0 <= arr_get (x_window x) i < 256.
  Hypothesis Xbeg : x_beg x = 0.
  Hypothesis Xsane : x_sane x <> 0.
  Hypothesis Xwh : 0 <= x_whave x <= x_wsize x.
  Hypothesis Xwn : 0 <= x_wnext x <= x_wsize x.
  Hypothesis Xwlen : x_wsize x <> 0 -> arr_len (x_window x) = x_wsize x.
  Hypothesis Xws32 : x_wsize x < 2 ^ 32.
  Hypothesis Xlmask : x_lmask x = Z.ones (is_lenbits s).
  Hypothesis Xdmask : x_dmask x = Z.ones (is_distbits s).
  Variables extL extD : Z.
  Hypothesis TL : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true.
  Hypothesis TD : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma dist_pre_spec : forall here i o h b l d op fr ob m,
    term_ok DISTS m here = true -> Z.land (code_op here) 16 <> 0 -> code_bits here <= b ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= i <= NI -> 8 * (NI - i) + b - code_bits here >= 13 ->
    exists i1 h1 b1 d1,
      dist_pre x here (mkF i o h b l d op fr ob) = mkF i1 o h1 b1 l d1 op fr ob
      /\ 0 <= b1 < 64 /\ 0 <= h1 < 2 ^ b1 /\ i <= i1 <= NI
      /\ 8 * i1 - b1 = 8 * i - b + code_bits here + (code_op here - 16)
      /\ 1 <= d1 <= 32768.
  Proof.
    intros here i o h b l d op fr ob m TM O16 HB Bb Hh Hi BUD.
    pose proof (term_ok_DISTS _ _ TM) as (Hbits & [(O1 & V1 & V2 & O2) | (I64 & I16 & _)]); [| exfalso; exact (O16 I16)].
    destruct (op_base_tests (code_op here) ltac:(lia)) as (E16 & E64 & E32 & E240 & E15 & NZ).
    rewrite Z.shiftl_1_l in V2.
    assert (P2 : 2 ^ (code_op here - 16) <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia). change (2 ^ 13) with 8192 in P2.
    assert (P0 : 0 < 2 ^ (code_op here - 16)) by (apply Z.pow_pos_nonneg; lia).
    unfold dist_pre. rewrite E15.
    destruct (fdrop_eq i o h b l d op fr ob (code_bits here) ltac:(lia) ltac:(lia) Hh) as [-> R1]. fred.
    destruct (Z.ltb_spec (b - code_bits here) (code_op here - 16)) as [L1|L1].
    - destruct (fpull_eq x i o (Z.shiftr h (code_bits here)) (b - code_bits here) l (code_val here) op fr ob
                 ltac:(lia) ltac:(lia) R1 ltac:(apply Xinb; lia)) as [-> R2]. fred.
      destruct (Z.ltb_spec (b - code_bits here + 8) (code_op here - 16)) as [L2|L2].
      + destruct (fpull_eq x (i + 1) o (Z.shiftr h (code_bits here) + arr_get (x_input x) i * 2 ^ (b - code_bits here)) (b - code_bits here + 8)
                   l (code_val here) op fr ob ltac:(lia) ltac:(lia) R2 ltac:(apply Xinb; lia)) as [-> R3]. fred.
        match goal with |- context [Z.land (wrap32 ?hh) (zmask ?n)] => pose proof (extra_bound hh n ltac:(lia)) as EB end.
        match goal with |- context [wrap32 (code_val here + ?v)] => rewrite (wrap32_id (code_val here + v)) by lia end.
        match goal with |- context [fdrop (mkF ?i' ?o' ?h' ?b' ?l' ?d' ?op' ?fr' ?ob') ?n] =>
          destruct (fdrop_eq i' o' h' b' l' d' op' fr' ob' n ltac:(lia) ltac:(lia) R3) as [-> R4] end.
        do 4 eexists. split; [reflexivity|]. repeat split; lia.
      + match goal with |- context [Z.land (wrap32 ?hh) (zmask ?n)] => pose proof (extra_bound hh n ltac:(lia)) as EB end.
        match goal with |- context [wrap32 (code_val here + ?v)] => rewrite (wrap32_id (code_val here + v)) by lia end.
        match goal with |- context [fdrop (mkF ?i' ?o' ?h' ?b' ?l' ?d' ?op' ?fr' ?ob') ?n] =>
          destruct (fdrop_eq i' o' h' b' l' d' op' fr' ob' n ltac:(lia) ltac:(lia) R2) as [-> R4] end.
        do 4 eexists. split; [reflexivity|]. repeat split; lia.
    - match goal with |- context [Z.land (wrap32 ?hh) (zmask ?n)] => pose proof (extra_bound hh n ltac:(lia)) as EB end.
      match goal with |- context [wrap32 (code_val here + ?v)] => rewrite (wrap32_id (code_val here + v)) by lia end.
      match goal with |- context [fdrop (mkF ?i' ?o' ?h' ?b' ?l' ?d' ?op' ?fr' ?ob') ?n] =>
        destruct (fdrop_eq i' o' h' b' l' d' op' fr' ob' n ltac:(lia) ltac:(lia) R1) as [-> R4] end.
      do 4 eexists. split; [reflexivity|]. repeat split; lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma fpull2_if_spec : forall i o h b l d op fr ob,
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= i <= NI -> 8 * (NI - i) + b >= 23 ->
    exists i1 h1 b1,
      fpull2_if x (mkF i o h b l d op fr ob) = mkF i1 o h1 b1 l d op fr ob
      /\ 0 <= b1 < 64 /\ 0 <= h1 < 2 ^ b1 /\ i <= i1 <= NI /\ 15 <= b1
      /\ 8 * i1 - b1 = 8 * i - b /\ h1 mod 2 ^ b = h /\ (b1 = b \/ b1 < 31).
  Proof.
    intros i o h b l d op fr ob Bb Hh Hi BUD. unfold fpull2_if. fred.
    destruct (Z.ltb_spec b 15) as [L|L].
    - destruct (fpull_eq x i o h b l d op fr ob ltac:(lia) ltac:(lia) Hh ltac:(apply Xinb; lia)) as [-> R2].
      destruct (fpull_eq x (i + 1) o (h + arr_get (x_input x) i * 2 ^ b) (b + 8) l d op fr ob ltac:(lia) ltac:(lia) R2 ltac:(apply Xinb; lia)) as [-> R3].
      do 3 eexists. split; [reflexivity|]. split; [lia|]. split; [exact R3|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [|lia].
      pose proof (Xinb i ltac:(lia)). pose proof (Xinb (i + 1) ltac:(lia)).
      assert (P : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
      rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
      replace (h + arr_get (x_input x) i * 2 ^ b + arr_get (x_input x) (i + 1) * (2 ^ b * 256))
        with (h + (arr_get (x_input x) i + arr_get (x_input x) (i + 1) * 256) * 2 ^ b) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia.
    - do 3 eexists. split; [reflexivity|]. repeat split; try lia. apply Z.mod_small. lia.
  Qed.

  Lemma len_pre_spec : forall here i o h b l d op fr ob m,
    term_ok LENS m here = true -> Z.land (code_op here) 16 <> 0 -> code_bits here <= b ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= i <= NI -> 8 * (NI - i) + b - code_bits here >= 33 ->
    exists i1 h1 b1 l1,
      len_pre x here (mkF i o h b l d op fr ob) = mkF i1 o h1 b1 l1 d op fr ob
      /\ 0 <= b1 < 64 /\ 0 <= h1 < 2 ^ b1 /\ i <= i1 <= NI /\ 15 <= b1
      /\ 8 * i1 - b1 = 8 * i - b + code_bits here + (code_op here - 16)
      /\ 3 <= l1 <= 258.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvFastB ()) [] "#86op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3g0000S10Q!s%7g000NS11g001gS12!s9%35S13g003OS14g003og005Ef0f:O3g006`S15!s0$7@S16Q13!s^%7YS17g0087S18f;O1g009OS19g009mS1:Q!s%'g00:RS1;O1O1S1<O1S1=O1S1>O1S1?O2g00;7S1@O3!sk$;US1Ag00<1S1Bf<O1f8!sJ$=KS1CQ1AQ1@f9O2S1Dg00=fS1Ef9Q19!t='!s|$FO1S1GO1S1HO2O2Q!s_+;O2Q1Ef;g00>BS1I!s_'!tk&Jf:O2!sX1>O2Q1Af>p,2NIO2!tY$>_S1Kg00?;S1Lg00?XS1Mg00@5S1N!sy$!uW$OQ1L!s]$f?O2O2f<O2Q1Bf@O1O2Q!vG$@RS1P!u&$O1S1Q!t'$A7f7fAf6O3!tS$!tV%9!tq$Q1BfA!sd%A!s2&f7!tb&BUS1R!sU$3!x]$8fAO1Q1@O3Q1Eg00BoS1S!s:%!vJ+GO1!tH%T!uj%R!t@-?!si&!vO$!su+9Q!vz%U!vC/9Q1P!va+VQ!t5%!sE,LQ1M!s;&g00DHS1W!uG,L!t%+?!w@'!sA%!s0&:!t&$!tw+X!ur&!t],P!sJ'!x4,YO1S1ZO1S1[O1S1\!t#%!t_&!{$&Q17!sl+HO2!vG$O1!sB5?!sB'!sj/!wZ3B!wZ-B!zo%!vm,!wU'B!wU,Q1S!s5%!w>;B!w>-!sO$!w60V!sf&!w%5!sR$!v|3B!v|:!vj,!sH$!vE?B!vE>B!vE5g00DhS1]!#4%&!s/>CQ13g00EBS1^g00FWS1_p,1xfGg00H2S1`fFfEfDfCfBfAf@f?f>O9O3Q1`f3fEf2f1f0!s?1!vi+@f1O2S1aQ1Ef!u6%S1bO2S1c!sK02O2S1dQ1Ef2Q1IQ1J!s]%eO!s?$f!sR+fFf3!vQ$f3!~k&S1gO!{l2P!{r/hO1S1iO1S1j!sz%k!y$-LQ1NQ1Of3O2S1l!sF%m!x6$M!sC,FO2fCO2Q1BfG!w|%!xA$G!w:&S1nO2!uj&AQ1Vf0O2S1oQ1Af0!xO$O2S1p!xG'O2O2i202l1pB0120O2i212b!s4%1O2i222h!s4%!sP$32i!s4%3O2f0!u^-!{]&D!{]-DO1!#6:$!{]3E!{]1E!{]?E!{]-E!{]9E!{]7E!{]7E!{]DE!{]CE!{]>E!{]5!uq3F!uq1F!uq?F!uq-F!uq9F!uq7F!uq7F!uqDF!uqCF!uq>F!uq3Q!~ILQ1^Q!~?&KQ1`fJfIfHfG!~B,!~:,I!~:&!s?0CQ!}s&!}M-J!}M%!}A'!|r/!|^4JO2fGO!|^$K!|^-K!vO,3Q!|?1!|9'!|3'!|,'!|#2!xb'G!xb1G!xb-!sL-H!sL1H!sL&!vfXMQ1`fLfK!vj1!vf,K!vf&!s?0!vf7L!vfNLO2S1qfI!vi%M!vi-M!vi&S1r!vlVS1sf0!vF,J!vF1K!vF&g00IGS1t!vNXPQ1`fOfNfM!vT/!vN,N!vN&!s?0!vN7O!vNNOO2S1ufL!vN%P!vN-P!z9]g00IfS1v!vK&LO1!s0$!~#,f0!}^-1i241z!sb$4f@!#;d$6!~U1@!sU/f0g00JBS1w!sE$@O2O1i253O16pB2125O2i262_H!sy$6i272O0!s2$7f1f0O2n200100001012!s/$00i281!sW%8f0O1!#5_5G!#5_,!|L$!#5_4G!#5_6!sR$!#5_,nO!#5S;!sQ$!#5S>!sG$!#5S9!#<i&!#5S,!u:4H!u:-H!u:9H!u:7HO!#7s5HO!#7sBH!uFCH!uF>H!uF1Q!}7%!uF1I!uF-I!uF9I!uF7I!uF7I!uFDI!uF5!t[-J!t[-J!t[9J!t[7J!t[7J!t[DJ!t[-!#3vWOQ1`!#3t2fF!#3v+M!#3v%!s?0!#3v6N!#3vMNO2fKO2Q1BfO!#3s,OO!#3s[S1x!#D2+!wO$L!wO-L!wO9M!wO7M!wO2r!wC=M!wC0!t#-N!t#7N!xP7N!xPDN!t3+!xNXSQ1`fRfQfP!#9L-!xN,Q!xN&!s?0!xN7R!xNNRO2fO!xN%S!xN-SO!#@V_!v|'P!v|7Q!v|7Q!v|DQ!v|-!sw1R!sw7R!sw&S1y!sz=R!sz&!wvXWQ1`fVfUfTfS!w~,!wv,U!wv&!s?0!wv7V!wvNVO2S1zfS!wy%W!wy-W!ug+{!w|]!vq'T!vq7T!wjDU!vn&g00J\Q18fVO1g00L;S1|Q1J!~8$S1}!~J$@Q1JO2S1~!sb$@!sB$!s?'I!sS+!u&%1000S21!s/'2!sY'JO2S23g00LcS24g00M?S25!sc%f1O3pB!#>j$92Ha!u`$9S26Q23Q24!si&!t-,pB1!sF$7Q!tz$fTO2S28Q!tn'f!tm2!wP$29!sd-!ti$:!t+&!tT$fW!tS,!tM';!tM0!sq%W!wh%!tT/<!{K'@fW!tG$fWQ29!{b,?Q18f[!#67,[O!#67&fK!s_&Y!s_%Z!t4&YO2S2=!si,@fZO2S2>!sJ&HO2S2?!t-0_!t--_!t-,P!se&\O2S2@Q1Ef]!se&Ap,4NO3!t1,p,2NOO2S2BQ1E!s3$!w8$S2CO2S2DQ1CQ2BQ2!#=/0d!tE-d!tE,0!sQ'~f?f0f7O2i2:1!xF%:S2E!wq$!wg-dO2S2F!vw$12:!#h;$McS2Gg00NCS2H!zZ$NoS2IQ!s3&OOS2JQ10f1O2S2Kg00OmS2LQ10!sE$PKS2Mg00PoS2N!s;'QZS2Og00R9S2PQ2Pg00RYS2Qg00S9S2RQ!sQ&Q2OQ!sG$Q!sB%]S2S!sB:TAS2T!u#%TlS2U!~i$?O2S2Vg00UOS2Wg00V6S2X!sA$;O2S2YO4g00VYS2ZO7S2[Q!t,9Q!t$$Q2Yg00W9S2\Q!t-&UO2O4Q2ZO7O7S2]g00W`S2^Q2PO1Q2]O8g00XB!sy,QO2S2_g00Xdf0f2Q1wQ14Q15O2Q13Q14g00YVf0f2O2Q15O3dg00ZB!t9$@f1O3O4S2`i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#\;$>!#7;&AQ1?f!yl$aQ1Ef0!#?#1?f!ye%f!y`'!|x->f0Q18fiO1fLO2i2?7__arith!t>$?i2@7__sat34!s7$@i2A2H4!tM$Ai2B2H3!s2$B!#Ko10!#Ko+!s^$:i2C2H!#6k$Ci2D2H!u9%D!s^=i2E2H!#3<$E!s+$8!sR?F!tu&3!t=$F!t{'G!s=&5!s7$Gi2H!s7&!#N8$H!vC&!#I<,V!#82%Q1?!#:M%!sC3!#Iu&!sC8U!sC?!#mE'!s%%i!#kR$O1O1S2b!tA?jO!#;'&!tm'O3!#Ka,!s=&@O3O1!#;8+!sp3W!uP?W!uP?W!uP?WO1Q!u4<W!u4+{!u$2W!u$4!#?jW\Q1`f[fZfYfXfW!#?t&!#?j+Z!#?j%!s?0!#?j6[!#?jM[O2fXO2Q1Bf\!#?g,\O!#Db_!vU-Y!wq?Z!wq?Z!wq?Z!wq?Z!z#1Z!z#9Z!w}6!sn1[!tm?[!tm?[!tm?[!tm1[!tm9[!tm2!yjX`Q1`f_f^f]f\!yr,!yj,^!yj&!s?0!yj7_!yjN_O2f\!yj%`!yj-`!yjl]!w^?^!w^?^!w^?^!w^1^!w^9^!w^4!sl1_!tN?_!tN?_!tN1_!tN9_!tN0!y+XdQ1`fcfbfaf!y4-!y+,b!y+&!s?0!y+7c!y+NcO2S2cf`!y/%d!y/-d!y/la!wB?b!wB?b!wB1b!wB9b!wB2!sj1c!t/?c!t/1c!t/9c!t/-!xIXhQ1`fgfffefd!xQ,!xI,f!xI&!s?0!xI7g!xINgO2S2dfd!xI%h!xI-h!xIle!v{?f!v{1f!v{9f!v{0!sh1g!sh1g!sh9g!sh+!wcXlQ1`fkfjfifh!wk,!wc,j!wc&!s?0!wc7k!wcNkO2S2efh!wc%l!wc-l!u[&S2f!wfei!v_1i!v_9j!v_-!#na$!#W?2k!tc+!uT$!#Wq0lO1f0O!#WW2!t`$4fF!#Vj%2!zM$hg00ZaQ2gO1O6!sk0kO1Q2h!sl4!#V%$Q2f!s/+O2S2i!#V3'!tn&m!tn+!uc$!#X2-!sF$n!sF+kO!#Kf-000S2l!#VP-!sW&o!sW+m!#V`4n!#V`4Q2mO2S2oO!#Vd1pQ1}Q22Q26Q!#XF'lO2S2q!#XF+m!u%1fnO2S2r!tt3s!#XF/o!td5t!#XF5oO2S2u!tc3v!zo%Q1@!sG%wQ1EfoQ2rO2S2xQ1~fc!sE&qO2S2yQ1Efr!sx&qO2O2S2z!si,!s\${!sJ&HO2S2|Q1~fh!sE&tO2S2}Q1Efu!sE&~!#Wj&!#WE/~!#V}'!#Vg4|O2S3!#\6$12:S31Q2GQ2HO1Q!#VX+[ES32!#S@%!#VN$!#TNA!#TC$@O2S33Q!#TT+JO2S34!#TW%Q2_Q2`!#SB$!#S6$!#S,$!t}$!#Qx&I8__sat242!s8$I!wW$A!s+$!#QmC!sL$C!s+$!#Qa=!sF$!#Q[EJ!tX'1!t+$J!t^%i2K!s>'!#Qt$Ki2L!s8'!#S}$Li2M!s8'!#R%$Mi2N!s8'!#R&$NQ2iQ2lQ2nQ!{=22qQ2sQ2tQ!yp%2wQ2x!}U0s!|\'35O2fcQ2yQ!yX%2{Q2|!sQ0w!sQ+6O2S37fhQ2}Q!yJ:!s^-|!s^+8O2S39!yd/31p-0!xb$!yL1Q2K!yB,M!yB9!#\L7Q2[g00[cS3:!sE7f3O6O7Q!#Zy'!zE?33Q2Wg00\GS3;!tr$YQ2VO3S3<!zB&S3=O8!zG;!y&$>i2O4__p!#XA$OS3>!uf&1CQ2a!#Z;$!vI&f!vD'?!~s0>!s+$OS3@f0!#aN$p+01!$?v&!s5,fdO!yY%?!{Q~!{QF!{E/!{9%!{,%!zy%!zm%O4!#8W/2fO!$@>$\jS3A!w0$jQ!#>hA!#>q2g00]HS3Bp,1xQ14!s8%^aS3Cg00_?S3Df4Q!$&^$g00_\S3Eg00a1S3F!sU+bIS3Gg00bfS3HQ3FQ3EQ1`fqfpfofnfmfl!#?s$O9Q1Bfr!#;P$S!s/%S3IO1f4!u=$d<S3J!tW$3IO2Q3In!vD'20000S3Kg00eQS3LQ1Mg00fbS3MQ3KO1Q17Q3Lg00h7S3N!s9$!t~$iMS3Of4!#MY%1O2f4!t#3100O2!#AM$p!#AM%!t}+!#AM:q!#AMMqO2fnO2!up-!~;$r!~;+P!#AJU!s-$4g00jbS3Q!u#'!#Cs+Q1B!#?#$!#?H$jO2S3R!#?H+2k!#=6'!#=v/!w'$S!#>z5p!t|+T!#=<33U!#>z53TO!#n]23V!#>w5mO2S3W!#>w+nO2S3X!tj'u!tj3Y!#>p/p!tZ5Z!#>p5pO2S3[!t\3\!#>,+!sG$]Q1Efp!tB$S3^!sC+Q1BftO!#3v&!s2$f!wq$fdQ!#>a$s!t5&rO2S3_O2S3`!t%,sO2S3a!sM&HO2S3b!t%0x!t%-xO1ft!t%$i!sd&!tZ$cQ1Efv!sd&d!#9'7!sw-}!sw-}O1fyO!#om-!#?n4}O2S3e!#?n+f!#6f&0!#?w5l>S3g!sA$JQ10f2O2S3hf1Q!#@4%O4S3i!#9uZ!#@gE!#Gm&S3jQ2WQ2Y!#@a&!#:R94O6S3k!#:U-M!tJVY!t:$!#pC$:!tP+l!#:i'm!t,,!uQV33!uA0S3nQ3mO7S3oO8!#;jDP4__x!~l%P!#;p$!x,,!y+&!vS%f0O2!#pd$Af1!x#%p!sH$dQ1Af2f3!#Jb2!#<2,P!#<8$!#~+%Bp+01CO1fxO2f~!s6-mfuO5!#<8~!#<8nQ3RQ3SQ3UQ!#4E13WQ3YQ3ZQ!#3#$3]Q3^!~x%!}7%q!~V%!~B%3aQ3bQ1Eft!sD&rfiQ3cQ!}]:Efy!sN$!#CO/fQ!#CLX!zrC!#It'!tg$s!yv+t!zm+3t!ywC!sf$Ef!sk'uQ1b!#u^0f~f7O2!xc~!xcpf^O=!#=A&^!#@3%!#<%3!#@3$m!#6E$!sF$g00l\S3vfj!s@+S3wQ1Lfi!s7-x!si/!#>w%AQ1@Q3w!#<[$3w!#;b&x!#=}&!t[3m!t]3!t[%n!t['mflQ3vfk!s;+S3yQ1L!tg%!s7&z!sd/!tV0y!tV&y!tV'z!tT'!#\QN!#DY-Q3CQ3DQ35!#Q'%{O1Q3EQ!#DI&Q3GQ!#D?-r!#DA2!uU%s!#D?&!s/$S3|O1Q35O2Q!#D;&|O2Q3|!#D;2}Q3LQ1MQ3MQ3}!#D1&Q3N!s4$O1Q3OQ35!#D$+!sy&|!#D%8q!#D%%!tg+!#D%:r!#D%MrO2S3~foO2!u],35!#^A\!y='!#G{/fhfg!vf%p!y='ofnQ3vfm!s;-Lfl!s4+!s^/O3Q3AQ1^Q1`fpfoQ3vfnQ1Bfq!wQ$40Q1L!sn%!s7&1!tE,O9!s^$!yu+vfoQ!#Fc&S4!yn$EQ42!#]K'!t#%rO!#z[Y!z676!#K`%!z38f5Q1Sfw!t]%3O1Q36!yj,43O2Q43!yj244!yj,44!yj/44!yj+6!yj/6!sm3!yj-u!yj&!{[&!yj=v!yjNvO2S45fs!yj%w!tT+!#JaU1000i2Q1f!s9$Q!x9,40!x'&0!x'&4!wz&g00m<Q3P!w=$g00m^S4!#eK&!s<%3!w^$!sG%O2Q3{Q14Q!sJ+!#Jk$t!#Jk%!#pK%!xs^f5!xj%1`!zI$0!xp,1LfvQ1Bfz!xm%7!tI&z!#L6&48!xz,1`fyfxQ3vfw!sY-9Q47Q1SfzO1ftfsfrfqO9S4:O2S4;Q4:!yQ3<f8i2R4f_ini2S5f_outi2T6f_holdi2U6f_bitsi2V5f_leni2W6f_disti2X4f_opi2Y6f_fromi2Z4f_obn0112Q00019012R12S12T12U12V12W12X12Y12Z!ut&4<f7!sXT6!sXJS4=!s[,5!t5K!|]%!s^+4!tmL!}/$4=!}&%48O1S4>!},%!st,3!ucT2!sXO1Q4<f1!sXO2Q4<f0!sXJO9Q48O2S4?!yd1!#3H,x!#3H%!z>-@!#3K:y!#3KMyO2S4Afv!#3K$!{W$!tZ$!#3K1S4B!#::E1!~;0u!~;/S4Cg00nAS4DfuftQ3vfsQ1Bfv!|q%EQ1Lfr!s7-FQ1SfvO1!#>d&!#Wf%!t$%v!}r+GO2S4HQ1~Q37!#p$5x!sO+IO!#p$24J!#X+5y!sW+K!#VP34L!#X+54KO!#X+24M!#X+4Q47O2S4N!#r9-!#3j${!uf%OO!#r82fxQ1Bf|!sE%PO2S4Q!u83R!u82fyQ!#UN&S4S!u75T!u77SO2S4U!u:3V!#Z4%xO2S4!#Z4,y!tv1fz!vv5X!#Z8/{!tU5Y!#Z85{O2S4Z!tT3[!#?;/{Q1Bf~!uT%\O2S4]Q1EQ4\!vQ,z!sH-^O2S4_O2S4!#Y{+Q1L!sl$p+01@!sM%aO2S4b!so$aQ1HO2O2f<!tB,}!sT&A!sT%cO2S4dQ1EQ3v!#RQ'B!sB%e!tV,}!s@1fO2S4gO2S4h!tY+!tQ%2S4iQ1E!s3$!v$&~O2S4jO2S4k!u-/!sI&!s}$D!s}%lO2S4m!u1$l!u1's!t+,BO2S4n!t+&C!t+%!s>+oO2S4p!t\0CO2S4q!sV,HO2S4r!tR3D!tR&H!tR%sO2S4t!tR$s!tR'x!sz,EO2S4u!sz&F!sz&v!#]P@!t5$I!t5&M!t5%wO2S4x!t5$w!sl&y!$NR0C!$NR$!yz$:S4z!#]t1!sr%2S4{O!#]w&4|p-0!#Xs,0!$La$ohS4}Q2Hg010HS4~g0114S5!sD%11]S51!s1%2F!s-&g!#[Q&52g013ES53!s@%3nS54Q!s%1g014MS55O1O1S56O1S57O1S58O1S59O1S5:O2S5;O3S5<Q!sp$!s_$5!t0%=O3g014lS5>O2S5?Q!tz$Q4~Q!tp$!sW'8O2S5@!s:17O2S5A!s4'5O2S5BO3S5CO3S5DQ5>O2!#V|&O3O3!#W$'!#`v$!s+&!#`m$f2!s624!#a>%3O2S5EO4O4f1!sI4!so/!sU%4O2S5Ff4!#am+!s2/O4O4S5G!#XNAg015XS5H!#XjU!#`X$!%-i$<O1S5I!w'%Jg016<S5KQ33!$QK&6S5L!#at`!#an'h!t4%MQ5KQ2V!#Z,&5N!t,D!#d^VVQ2WQ5J!t4+O!#dQ:6O6S5PO7S5Q!tWw!#f#$!#d['!tT;7O6O7S5R!tQC!#]S,!wSW3l!#eB05S!suC!ywW!xQ%!yZ0T!#gIe!#|9'3lO3S5U!u;+V!t]BUQ2\Q!#a7+5WO7O8!s$/!#a:@!s+$Pi2[4__x!$Vx$[i2\4__x!$W:$\!s+$Oi2]4__p!#72$]!#6c4!#DT$f3Q1@O3g016cS5X!#>|%5Y!sD,?O3S5Z!#8h&?f5O2S5[f6O2S5!#qj'!#iK%4O2f8O2Q1Ef4!#8o$5]Q1Af6f!$[X&0f8!#Pu$!t:,!#r:-Lf7f8O2S5_!#@p$5_!sm&`O!#j+2!s+A!#jJ0[!s+$\!#jV$!s+$]!#j\-RO1!#<;$!$bO%!s:&!$$#-!s5$7!s3/?O2!se1NfVfgftf|f7p+0!#<[%O=!#ec-i2^2H6!wX$^i2_2H5!s2$_!#eoG!#fCE!#f=~!#f=4i2`!$15&7!s8$`i2a!s8'8!s8$af4Q4HQ4JQ4LQ!#Ha14NQ4RQ4TQ4VQ4WQ4XQ4YQ!#EC$4]Q!#D^,f~O2S5aQ1Af~!%Lg'f<Q4dQ!#CQ$4iQ!#C,$4qQ1Ap+01C!sN,sQ4nQ!#BC$4qQ!#B%,p+01GO2S5b!s[&G!s[,xQ4uQ!#AY@p+01LO2S5c!se&L!%Bf&5d!#AK,4zQ4|!}$&!#ml2!#wCD3o!#m4+o!~xIS5eQ!#ZD+!v^$0O2S5fQ1Af!$iK$5!#QK&aQ3pO!$0s4PS5hf0!uE$p+01Qp+01B!$0d5^!z|~!z|~!z|%!zp%!zd%!zb^KQ1M!#Tt$!%Sf'~O2O2Q4aO!$DX$!#@h$YO1S5i!#EF$j!z}8!sp5!{0$!ss%lO2Q!s^$!{55!s^9G!s^%s!s^'!{8?!sh9L!sh%w!sh'!{87!{>:!#E9,5Ff2!$#v,5kf1Q5EO4!#vN_3;!#IQ$7@S5l!s1&cS5mQ!$$&+OO2S5nQ5UO3S5o!#E<,!#JC%pO3!s;'<O2S5qO3g018FS5r!si'QO2S5!#=>+t!$;tH!t_$Q5o!#>_%5pQ5qO3S5uO3Q!t&+5jO2S5v!#?y&!~7H!s+$[!s+$\!wE01KQ1L!x1/!~E'w!$#J$!#\w$QO2!xX2!$#_%5xO2Q1Lf3!#J#$y!x^&!#<9@f0!#;C1!#3/$!yR'A!$#`5!#34~!#34~!#343O=!#j:O`fxfwQ3v!#iw$y!z=%zQ1Lfu!s7-{Q1SfyO1!#b8$fpO9O2Q1`f2fwf1f0!sD5!#bU$CQ5fQ3uO2S5|!s7&!%Va'IQ1J!#8J$}O!xW$~!sH'Afx!$,S&2!#:T&60!#8c%AQ1j!s]$61!uC'!%Uw,2O2S62!sF%3!s=,xO2S64Q5!%,M%!s]&g018mS65!t\'!sF%2Q5zO3Q1R!#D@%0Q5{O3!$$g%!#6/$!#6#$66O2S67O2!s$1!x>$!#d$5!w\O4:!v}'x!v}'!#mo/!u;%!vr%!vV/y!vV$!vJ'!v@/!v+%4AQ47!uz0Q!uu-47O2S68O2Q49!ux147O3Q!uaK!#qZX`f{fzQ3v!#b~$!#cY$69Q4PQ1Sf|O1fvfuftfsO9O2S6:!#ih$z!#ih%!sB,!#ie9{!#ieM{O2S6;fxO2!tX+Q38!#|vY!ur@!u=%2fz!xS'!u^1!xS:{!xSB6;Q4P!xS64QO2Q6!xH3P!xHH!x0I|f{Q3v!#e8$!#h0$6<Q4SQ1Sf}O1fw!uR%O9S6=!{F%3f{!uq'!sG0!uq;|!x50!~`3l!~V%>!x9,|O2S6?Q4S!v,7UO2Q6<!v,2S!v,F!{GZp+01@f~Q4cQ1Lf|!#g[/6@Q1S!s5&fzfyfxfwO9S6AO2S6B!vI%~!{S&!sE-C!{V:!t9%!{YLp!#h6%6Df|O2!tg/!#oY$!s5&!#o\$6E!#rX46F!{tU!yU5~f}Q3v!v8+!#kC$6GQ4a!v;&@O1!ur%fv!#9w&5f}!yX&!sG5!y[:~!#UE$Af5!#9S'H!yg9!yZ$5O!#9F%I!s:,~!#Gh%!#6G:aO2S6JO2Q6G!yv2a!yv@!#3&6!xl$6!xl$0!y;7!u]/1!$BA$Ef2Q!#<D%6K!y'26!ur%6!ur+L!ur>6O2S6M!uu%NQ1LQ6DQ6@!un4!$1+&6!y[$OO2Q4c!un16@!un>!|^^Dp+01CQ3vp+01B!yO&E!yO%P!#m=%A!s=1Q!vc&EO1f~f}f|f{!yc'3!st$!|u&!sB+S6R!|u>D!|uQDO2S6!x3&2!tg/!|x,!%jL&S6T!|x6U!|xL!vO8!~9%!vO&!#s2&C!v8%VQ1L!$H2-O2S6W!vL&CO1f|f{fzfy!vL'!~u%f4!zU+!sJ1!zU2AQ1@f4O2S6X!#_g$!z_'Y!vm0B!#`0$Af8!z_+Z!z_>8O2S6[!z_%\!w/0BO2Q6W!zi44!zi'WO2S6]O2Q6V!zi2W!zi8!vn:C!t:$!vn&A!#vz/6^Q4l!v9&DO1!ye%fz!v]'9!ue%5f1!sJ8!z0/!v]'5O2S6_Q1Ef5Q!%vr%6`!v]0Cf!t+$Af9!v]+a!zX6!v]'9O2f!ty$b!vZ0CO2S6cQ4l!v]45!#58&lO2S6dO2Q6^!v]/1Q4lO3!#IX$!#GF$e!ve3!~J\Hp+01G!w1&F!w1&!#qD$6f!~J&E!s=1g!vy&I!#Om$!ws%!wp$p+01@!~V0G!~V%!sN:!~_=H!~_QHO2!tw$!~\+I!~\1!%a%&S6h!$CA_!vX/Ep+01D!vX&C!tF&F!vA%i!vX&B!s=1j!vX&F!vX%@!#5e$!vO';!sw$f7f3!sM;!$Co,<!tQ$f8f4!sS&G!sS%A!sX+!$Cb+CQ!{F+HO2S6kO2S6l!w6'DQ!&4/$IQ1Jf5!v0%S6m!wU0Gf=!{h%=!{h+nO!#PI,!|R$o!{r6=O2!sC%p!wv0GO2S6qQ4s!{r4!tW&!sA$S6rO2!w#&!zB'!$%4$6s!|-/5Q4!s6$Ef5!|-&t!xM/S6u!|1Rf5!{#+K!{#,G!wZ$p!xi+O9S6v!{&>L!{&QLO2S6wp!zl$!{,'M!{,1!%u1'6x!#:c5y!{0E!#[#&!$DZ'CQ6XQ5]O2S6z!u3+Q1@!#r1&8!y-&4!t3'{!uY0F!&8a$Af<!y-+|!y-/4O2S6}!y-6<!$l5$S6~!uz0FO2S70!|K&!|b'G!xa$71!yB4!tk&Q7!sF$2!yB+D!s_13!yB/4Q71!yB%4!yB%74!yB/!u3%6lQ6u!#6SP1`f!tB$Kf>f:!}I&M!}I%!yN5Q!yN$!wwGf!#lA,7O2S75Q1Ef7!$1g%S76!w{0!wS$Ef<!w{&8!w{&77!w{0Jf@!w{%@!w{'78!w{/8O2S79!w{6@!#x9$S7:!w{0JO2S7;!w{&G!wB&K!wB%<!w{4!tk&Q7<O2S7=!w{+H!s_1>!w{/8Q7<!w{%8!w{&?!wy3!uz+=!uz%=!uz&9!uz'@!uz0KfA!uz%A!uz+A!uz/9O2S7B!uz6AO2!sC%C!uz0KO2S7D!uz&!uA'L!uA%E!uz4!tk&Q7EO2S7F!uz+I!s_1!#LU/9Q7E!uz%9!uz&H!ux/!zjR!zM$OfBf>!zj&Q!zj%K!x?$!tZ$!u@$O9!#5`'O!#5`+!sL5!#5]=P!#5]PPO2S7!s}$M!#5]'Q!#5]0!%lb&S7J!#=dY!yC'?!yC%?!yC&;!yC'!#OF0NfD!yC%D!yC+L!yC/!{0$M!yC6D!&GZ$S7N!uY0NO2S7O!yC&K!uZ&O!xb%!#\R4!$Cv&7!v8$Q!yC+L!s_1R!yC/<Q7P!yC%<!yC&SO!|=5!xD%E!uR%E!uR+T!uR/=O2S7U!uR6EO2!sC%V!uR0OO2S7W!uR&!tq'P!tq%X!uR4A!uR'XO2S7Y!uR+M!s_1Z!uR/=Q7X!uR%=!uR&[!{m\!{&$SfFfB!{m&U!{m%!wm%!tX$!u>$!{m-S!{m,!sL5!{m>T!{mQTO2S7\p!{T$!{m'U!{m1U!{m+]!{m^!t1$!&9I$Af!$%E&S7^!xs/@O2S7_!xs6HO2!sC%`!u30RO2S7a!xs&O!u4&S!x:%b!xs4D!xs'bO2S7c!xs+P!s_1d!xs/@Q7b!xs%@!xs&e!{E0!u,$AO2S7f!u,6IO2!sC%g!u,0SO2S7h!u,&!tL'T!tL%i!u,4E!u,'iO2S7j!u,+Q!s_1k!u,/AQ7i!u,%A!u,&l!zxZ!z5$WfJfF!zx&Y!zx%!s2$Rp!$'I&P!zx-W!zx,!sL5!zx>X!zxQ!~%$mp!z_$!zx'Y!zx1!%`6&S7n!zxZ!xN$CO2S7!#K<1qfDO2S7!#K50VO2S7q!xG&S!tb&W!wf%r!xG4H!xG'rO2S7s!xG+T!s_1t!xG/DQ7r!xG%D!xG&u!zL-!z<1MO2fEO2S7v!ts0WO2S7w!ts&!t:'X!t:%x!ts4I!ts'xO2S7y!ts+U!s_1!#vs/EQ7x!ts%E!ts&{!z:X!yO$[fNfJ!z:&]!z:%W!w2$!tT$!u:$!z:-[!z:,!sL5!z:>\!z:Q\O2S7|p!yy$!z:']!z:1]!z:+}!#Ua\!x<%ufGO2S7!#L10YO2S8!#L1&V!tR&Z!wT$8!#L14L!x5&!sU%W!sU&[!sU%2O2S83!xI+X!sD14!xI/HQ8!t%$EfH!xI%85!z<165fM!t:0!st'\!st%!sZ$7!t:+Y!sD18!t:/IQ86!t:%I!t:&9!y[V!xp$_fRfN!y[&a!y[%[!vN$!tR$!tu$O9S8:!y^+_!y^,!sO5!y^>`!y^Q`O2S8;p!yE$!y^'a!v%%<!ya,a!ya'8=O2S8>!yd]65fO!wd0Z!tC&^!tC%!t3$@!wd+[!sD1A!wd/L!sh&!sJ'_!sJ%B!wx%L!wx&CO2g019MS8D!w}Q!w2$bfUf!#l`&d!w}%^!vK$p+01\!tL$!~Z-b!wz,!sL5S8E!w}>c!w}QcO2S8Fp!x/%!uv&d!~]1!%f~&S8G!#Y948H!wzCfUQ!vP?!vG-Xp+01afTfP!vG&c!vG%!ut-p!~x$9!sT-!vG+!sL5!vD>b!%vT$AfX!#CE&8I!vP6!#9v&X!#hn%8J!va6b!#dx$_!v^+c!v^1!%gr&S8KO2S8L!{ZJfQ!vV7!vM-Wp!}\$SfO!vM&b!vM%!uz-p+01Y!vM%!sT+!vM&!sL5!vM0!#OU&SO2Q1EfS!#lV&8M!vf0a!&5I$AfW!vf+N!vf>W!vf'O!vf6aO2S8Pp!}[$!vi'b!vi1!%lf&S8Q!#:$CfM!v^-!vU'!#5n$!#6G+!#5nA!u|'NO2S8RQ1EfN!#g7$8SO2S8T!sK0RO2S8UQ1EfR!#R{%N!vQ%VO2S8W!vV0`f!s;$XQ1AfV!vY+YO2S8!$U['j!tE%[!vf1z!s<%\Q!#6;;!x|&`O1g019gS8]!yJ,U!v}$fQfM!sL,!us2p+01WO9S8^Q8^!u~2MO2S8_Q1EfM!u~&`O2S8a!sK0QO2S8bQ1EfQ!u~&M!u~%cO2S8d!u~0_!&=B$AfU!u{+eO!#KV,!t?$!#KV6UO2!sC%g!y`6_!}H%\!y]+`!y]1!%{1&S8hO2S8i!u\&!&G1%!sW-A!s5,!&jy%!s$,Q1w!yh$^O2Q!%VE$1@!z&&!y/%!xa%!x>%!x4/8\Q1MQ8<f0!#@j'!tH-!#;z%j!tK,a!tK&S8kO2S8l!x^24!%kq%8h!tL$EQ1@Q5}!sC'fbQ1@fYO6!$vp0@O2S8mO2S8nQ8]!u#J!%-]$3S8oQ8lO2S8pO2S8qO2S8rO2!sn$RQ8S!$xT%!#=x$s!$xT+8QO!$xF08!$yF0000S8t!$x5/8G!$vP38u!$x#58G!sp0!sN$v!$z85!un%w!$z8,@O2Q8n!tL'x!s/'y!$yd0@!tU5z!tU08m!tM3{Q28Q2:Q2;Q2<!$}h'p+01e!zS&i!xX%|O2S8}!${s-p+01f!sK&j!sK%~!vY2!sK%g!sK&k!sK$90O2S91!vp292!$|#1p+01h!s_&l!s_%3!uU494!w+693O2S95!u`296!uT%!t_$O2S97!uB+!t9$!u01!uo%!xe398!ts/!un$!ta59!ta5!v@%!xi39:!#4;+^O2S9;Q1Ef^!#4;%ZO2O2S9!${>%f[O2fN!s2&`O2S9=Q1Efa!sS&]!sS%>Q1CQ!sm+HO2S9?!sZ&_O2S9@fVQ!s_+!sE$A!tQ+!#EW$2!#49%2!$u2$9BO2S9CQ1EQ9B!xB/21!sN1D!tO%E!t<&cO2S9Ffr!t%04!sY&7!sY%GO2S9H!$}N$!sp$!sE&8!#5&$!t:-4!s@/S9I!t:%J!u1+p+026O2S9K!$zt$26!w=+25!sS%L!tg&!xh$M!wV$!sb,8O2S9N!sb&9!sb,!s>$OO2S9P!t:09O2S9Q!sV,!vh$R!t0&kO2S9Sp+01o!sX,;O2S9T!sX&<!sX&U!$Yu63]!$YQ&fJ!&R[$!sj'B!z`42C!yj,S9VfM!&@D$A!}U+2!#vg%2!#v-$9W!}U72!#vS%2!#|o$9XO2S9Y!s~,ZfPfWO1Q3c!sb/fv!vw%[!sM'\f0fEO1Q9[fTfYO1Q8xfW!&;g$1fZ!&9>$!th&!#:}$2L!#:}&9]!tf4!sI&!#{]&!u^/^f6f=O1!v&3IO2S9!{L$`!%]{;!${~0!$|+8h!$]8-O4!s4/!%^J/9a!$f,Cn!$tov!$zR+!#Vy$9b!$u#29c!$zT|9b!$^@&9dQ3kO7S9e!$hc+nO8O8S9f!$]YMOS9g!wv,5f!#RJ%2!$rv19!%0t'?f3O2S9if4O2S9!}|&f3O!$rp8!%]|1S9kf!%s6+2OO!$r5$S9l!s8,f|fKp+01Tp+022O6!$]Q-i2b!$o9%5!%Xf$bi2c!s8'!$\%$c!$[]$!$[o,N!$\/,Ii2d3H1!#8{$di2e2H9!s2$ef!$^HAi2f2H8!sR$fi2g2H7!s2$gf!$^-@!$_NE!$_H~!$_Hfi2h!$sN&9!s8$!&SQ$ci2i!wA'!%~}$i!s+$bQ8sQ8tQ8uQ!#B;18wQ8yQ8zQ!#A+18}Q92Q94Q96Q97Q98Q99Q!#=4$9;Q9<Q1Ef[Q1HO2fNQ9=Q!#<V'9?Q1Ef!$z4%9m!#<L$!#<B$9CQ9EQ1Efc!s_%rQ9HQ!#:R$9KQ9LQ1EfgQ!$:=&jQ9NQ!#9\$9QQ9RQ1Efk!sD+oQ9TQ!#8}9q!#8}1!#8U'!#7^'!#7@F!#6S'!#6;>!#5HE!%+0C!#4JD!#3V-t!#3V$n!#3VN!u6,3uQ9hQ9jQ1Ef3!vk%!#3%Ef0Q!~l2J!~l;!z,%!zK%!zi%!z{-!~T0!~M%!~GI!~A%!~;~!~;~!~;U!s+$h!vb-!}{&O4Q8]Q8WQ8r!s/$UQ8V!~7u9@!~059F!}~59M!}w5!#Ck$!}p42w!}iB2}!}isQ9gQ9k!zw2p+01AfO!zz~!zz~!zz~!zz~!zz'!#9ww_!#HF%[!#HF$o!#:%7c!sK&_O2O2!#:,7g!sH&c!sH$!#:46k!sH&gO2!#:;<o!sK&k!sK'!{W>1EftQ3[O2S9p!#:L|!#Id<hf!%Fo83!%#{&Ef3!#IO-qO4S9r!s:/O4S9s!%wZe!&#>+9t!#J:}!w1$u!#J53v!#J5}u!uO+w!%D5:5O6S9x!&'6,9!#=u%y!%%$SO!%?d0E!%$q%9zQ5!$]u$AQ1?!#J?${f5O2S9|Q1E!%$b$!#>BE[!#>H7Q30!#6R$N!#6R,!%:I$!#>N~!#>N~!#>N~!#>NxZQ8q!s/$XQ8Y!#6fuAp+01mfc!#Ia7Ap+021fg!#6Y7!sC$5fk!#6T7!sC$9fo!#6O:!sF$=fs!#6JD!sP$Bfx!%6A+!#6Im!#6LF!s+$9r!#Xf<}!&82Y3mQ9xO7S9~!#Jcd!t1:9dQ5P!#40,3mO8O8S:0!#40UB!%Lw7CQ5gf3O2S:1!#4:%9{!$rb&!#4,3S:!%5n@!%J{+9l!zY&!$HZ&!#Cn0Ep+02Nfl!#4G,!%GX$!#Cs~!#Cs~!#Cs~!#Cs~!#CshAfc!xU&!#436fg!sC'!#435fk!sC'!#435fo!sC&!#439fs!sF-!#43?fx!#{N&:3!#46~!#466!#3g[9x!&As$:4!~_+!~Xof3Q5gO2S:5Q!~6T2Np!$nc&!~6+,!%A4%E!~6~!~6~!~6~!~6~!~6,!#?W%[Q8p!~AwQ1j!#wz%!~?4Q1jf_!~=9Q1jfc!~;9Q1jfg!~9<Q1jfk!~7FQ1jfpO2S:6!#b6~!#b6R!#KH@!%Mv$jO2!%f~0:7!#bko:7!#>j$8!#bkX61!#bk&!w&$3!#bkZhp!#Zo~!#Zo~!#Zo~!#Zo~12b!~h$oQ8l!~hv!$8>&2cf[O2!$845m!~3&!$84'!&IA$:9!$4V%!#3I5!sz+df_!sz721!sz%n!sz'22!sz%:!sz'!#4&4!sz+efc!sz85!sz$!%ET$!sz$6!$'O$!sw%!#4`4!$;/0oO2fg!s~89!s~%6!s~+:!s~-!#5E8!t%1sO2fk!t%8=!t%%:!t%+>!u}%;!t+-!#6,>!t6'64!#63$<!t26B!t2%!%lO'2!%7P$:=!v8'!#^P~!s%/!&#<2<Q5BO3Q5>O2S:>!sE&:>!%~n=5kf!$%y6!%~6$6O2S:?f7!#Oq,:@f5!sJ07O2S:A!sJ1BO4!#_Q0!%`ZdQ!%`J$5nQ2YO3!%vQ$:CQ5K!sE35pO3S:D!s='q!#_#&YO2S:EO3S:FO!#_$&!#8yC!#_ED!#`IEPQ1=!y6%G!&#1/!#ROZ!#_t;9O6S:HO7S:I!u-`:EQ2WQ5q!#<d'J!#c_v!v+%!#cT,!t3,!s]@!xc$!%dr%l!y6,:DQ5qO3Q!xR%!t#$!t%+!%|%Q!s+$!%dv%i2j4__x!%w,$ji2k4__x!%wG$ki2l4__x!$';$l!s+$O!}a<!#4o10!$P]%:LQ1LQ62Q5y!$Gy$3!|c$!$/Q1:M!s?,?O3S:NQ!#dA'9O2S:Of:!#W7$8!}G%P!sV&:!so3Q!#58,Mf7!#6A-6[!sr%R!sr%!#6+$!#@_6!#@qB!%|;-j!s+$k!s+$l!#A77!%{|'2!'rM&S:!$k|%!#XZ%2Kp+02Nf|!#MQ$d!#Ae&1ep+022p+02!#7+%>!x;$!#At~!#At~!#At~!#AtvjQ8k!#M^x!$P`&nO1!#Mf:!sI&!#@t$!#Mn8!sI'6!sI$!#Mv7!sI':O1!#M~=!sL'>!sL'!#N-A!sV'C!tG$!#~Xr1!&mTt!#N,$VO2S:T!#N01U!#MD+U!&mTG!$Fa$Vf!$O4-!'d1%S!~2,1nO!&m\1!#cU~!#cU~!#cU~!#cU~!#cU`!}W,Q1X!}Z;!}W'!sI%!}Z8!}W'!sI%!}Z8!}W'!'Gx$!}Z;!}W'!sL+!}ZB!}W'!tG%!#I#~!#I#'!&I:84Q5:O1S:!}4$W!sB'@Q5BO3S:X!#IE'Y!#IE&Y!&I5D!$%J/6!#H~/5O2S:Zf6!#H~-[O4!sL+!s\,5EO4S:\!&IZ-!s~8:?!$M51!sq6FO4S:]!#J%G!#J@V!&Af,9b!'>y$:^!#H53!siC\!$%&+O8!#t_e!#J:H:!+SI,:!$wf$:`!&JR0:a!t:`!#Ly%l!tF$YQ9uO3Q3jO!',^$!#8I$XO2S:b!#K_ad!#K_:8O6S:c!'0ea5M!'0e,iO2S:d!v>+e!#Kgw`!$0=2:f!ycI!'2`$!vn+!&HKT!s+$!#KH%!s+$j!s+$k!s+$!#K&:!$Y@%f4!#Gk%gO2S:h!$Xb$f6!#<|&!#J7%5!#J72iQ5Z!sj$LQ1Mf3!%U%$!'W,1!#K9&8O2f:O2S:jQ1A!&Gw$Q:M!s2$!'XE%1!#JB4!s+;!#JZH!#JT&!$[R0!#JP+kO!#|-02K!#Ja+Q:S!#?b+f2!#J]/!#:B%p!#Jb~!#Jb~!#Jb~!#Jb~12b!&[@$!s$%i2m2P!t$%mQ8hfYO6!sC/n3_!+$4%n!s+$6!tl21!u:28i2o2E!'Oq$o!sREp2F!sR%p!sR+1!sR;q2I!sR%q!sRC!w42!sx<r2B!sx%r!sRC!%gy0!%[k$Q73Q7!%n~&!%fU5O2f0O6!xB2!u$?1!sL%i2s1x!sQ112s!sQ12!sw7!sL43!sL=i2t1e!xd$!+X'Q!'+J215O1Q!&vV84@O3Q!&u-Fei2u2EZ!s5$u!+T]$6Q4CO1g01:BQ4FQ4GO2g01:dS:lQ1E!s9'Q1AQ4GQ4FO2Q3G!s<'O3!'#}%s!''>0Q14Q!se%1LftQ!'II&S:mQ4I!ss&IQ:mO!%q_X!'%S3f5!'%,,}f|Q4\Q4^Q1Sf~O1!&'/$fuO9S:nO2S:oQ:n!'$w1:pf8!&|fP:p!'#}R:p!'#}L:q!s[,!'#}W:p!'#}R:q!'#}$1LQ18f~!#9l'rO1S:sO2!'$4,:p!'$4R:p!'$4R:p!'$4R:p!'$4N:!+QZ%`f3f|!&&j%!y?+!%9Q9f}!&=6M}O2fzO2!&wm'!t@%!%AGS1Q1EQ5{Q4K!}N$;Hp,1xfyfxQ!'1C6!&}9&8O2S:t!'pL2{!xC+uO!$t$038O!$~32:v!'#;5}!sh+w!$~@3:x!%#{5:wO2S:y!#Xv/9S:z!'#>6^O2S:{Q1~Q!&zd$1@Q6O!td3|!td04f!tU5}!tU04g!tJ3~!&~N%|O2S;0!&~N+}O2S;!$v^&4j!tG2;2!%%:2!%,L4;3!%%:8@O2S;4!tV2;5!#EC&@Q6VO2S;6Q1EQ6VQ6]O2S;7Q4mf@!sG'PO2S;8!sG$i!vy&6jO2S;9O2S;!%&0+p!&1s%;;!&zH%D!tU,CO2O2S;<Q4tfw!sU,FO2S;=!sU&G!sU,!s>$>O2S;?Q1CQ5b!sI,HO2S;!tj'7EO2f|!sv,IO2S;A!sS&J!sS&B!'lF>p!%cg,QO1O2S;C!&Xz0!&{H4QO2S;D!vr$12:S;E!#8z%!&aUT!&p?,5V!#L&H!#:6&A!#>5$!u?&5xO!$;G5f!&U;&V!#@G$R!vB%!&a?~!&a?~!&a?F:tQ:vQ:xQ!~F2:{Q:|Q:}Q:~Q;0Q;2Q;3Q!{n%;6Q;7!vf$MQ4l!&\h$;!'&D$f@Q;8Q!{J%;;Q;<!sM's!sM&!zO%fwQ;=Q!zj+!z]&MQ7E!sM&H!sM%|Q;AQ!zN=MQ;C!sW&I!sW%!zE-;E!#QN/!#^'8!}H$J!s:16O2!#^'$;K!#^'%!#]w+S;L!$`I=!$`C19q!$#\0O4S;M!#j7_!&vI%!#Y6$J!#\G$;N!#Vu&;O!#Vuv;N!#Vu2;P!t6D!'$B`5J!#[Q,\O2S;Q!uZ+R!#[TY5O!$Ti$;S!#Y&H!#}h%UQ5nO3S;TQ2W!&zb+!#Y4[!$aL2Q5wQ1Lf2!#=?$;UO2S;V!#{Y'!&z+$!%,>2;W!#Y&%4!s?3XQ1Af5!vQ&!$bD,6O2S;Zf7O2S;[!|H&1Lf5!s?%\!|Q&]!$yv<!s+/!$bf:!%-0&1!+R1&S;^!s8/!#6V/fKfOfZfofxO9!#6[~!#6[~!#6[Df8p,4Xinbfy!#6f]!&x4$!':}$!$R1%!#6g7!#>5-!sN,!#6h4!#?d,KO2S;_!s[&K!s[,!#6v>!se-PO2!sb&P!sb,!#7%2!#n:H1!s+$2Q:WO3Q5=!#6w&!#na;!s%$:VO1S;`O1S;!%Nj$;b!sO';!#nw'g01<d!&eq$=M!tL$O!#8/%!s$%!'983S;c!'9;A:]!#nC,:\!#mw+!#n>&!#o4-;df6Q:Z!#8O&e!$92e:dQ5MO3Q2\Q!#8L,f!#5pB!#7^f!#liD!#7H^:cO7S;g!#mtk!$<4'!s;%3lQ2Y!xb$:dO3!vb%5rQ!&uI+;h!u2Z3nQ:HO7S;i!v_D!#m2C!#lD-!t<<9t!#l62!#l<kB!'5U:!#:R&1Lf4!#Sc$Lf5!#:X%jO2S;k!#:X+6!s>&l!#:B2mQ!$8K'!sb$3S;nQ1Af9!#:U%o!#:U+:O2S;pf;O2S;q!&xC57f6O2!#li$!&QZ$QO2S;rQ1CQ75f>O2S;sQ1Af;f<O2S;t!tE&;!ta3u!#5''!$8x$Ef:!&5c$!#;RC!#;pT!#m`5!s+$!'6]$p+01!%_e&Q!#<,-p+01R!#<2+!'6X+!+fY&!$_q'U!#<I%kfofxp!&BU&Fp!&:M&JOB!#<_~!#<_~!#<_DO2O>Q!#b`'4;Q1`Q1Mfy!#s@+fxQ1MQ49Q1Ng01>6S;v!#8j$?HS;wp,1xO1fyO3Q68!#T0$!sV%7!#AZ%y!&v69!#Pc$;x!#ZI$;x!#UM%;y!#\&&!td,!#d'+zfyQ3v!'Y#$!'YF$;zQ4OQ1Sf{O1!&qj$fr!&S#%Q1Mfz!u>-yQ1MQ;zQ1NQ!u9$Q!u4+zO3!tM&4O!tK%S;{!u<$O!u<&|!t15!u</{!u<&{!u<'|!u:'!#f~a!uq&6AO2S;}!#fDR;}!#fDR;}!#fDL;~!s[,!#fDW;}!#fDR;~!#fD$6EO1S<0O!#f5-;}!#f5R;}!#f5R;}!#f5R;}!#f5N6E!yL$6CO3Q!&r,J!|1/!&wy%Q1Mf|!{`-!{2$6<!{`6|O3Q4!+zd%MQ4S!#Cq$!&xX5!&\7&Q1Mf}!t%-|!s^$\!t%6}O3Q4_!|[$<1!sL$^!|[%<2!#ny3!t&$!#^p'MQ6G!sw6~O3Q6J!sw%3!}#%<!}n'1MQ4a!t,$!}/if5!|zRf5!|yRf5!|xM<4!sZ+!|wWf5!|vS<4!|v&TO1S<5!|v/f5!|uRf5!|tRf5!|sRf5!|rP!,WD$6RO3Q!&r#F!#@'&!'{v0<1!z@&!&ye&<!z8&g01@_S<6!zZ$!%wZ&@!#mo&<!#l}&<7O2!#o#+6EO!%cr81!,h;&S<!#o&3!#o#4p!&r^$!sW&9!#l02!#o#5<9O2S<:!#l'0!#n|6l!t}0!%uc+;9!tc>71!tQ@7!%ob1!%qA+B!t<%4q!#j62DO2S<;!tA=p+01E!unE!sM$O2S<<!tP7Q;G!ud/1MQ6g!#4i%=!wn3M!#lO%!&oq&JO1O2S<>!sV&!wO$@!w~?MQ7<!sS&A!wwGAO2S<B!u,3!#6:,!&8A$G!t^1C!#6N4p!#ko$!s~'!'|X$2S<D!{?&DQ<!&a-$Q1!%ke+1!,ao&S<EO2f:!tE,7G!t19KO3Q7F!t%%F!v\&!ts'J!ts&!'lj$<!sh:L!#B|+w!ts'H!#8F,w!v]&IO!&O4,!%se%!&X}'N!t1%J!uS&J!|v+!tV/!sK&KO2S<L!ur5!$9b'<M!,@L+Q7Z!sz%!t>%N!#rG/<N!#D?&CO2S<O!tn-!sw%2S<P!#[W%O!zY,N!u@%!tL1!,LY&S<Q!$LM$!so-!}F%p+01RQ;D!t42R!sC-1H!t#5!,3w&S<R!t#%H!sb,TO2S<S!se&U!#cu$!#uA=!sx&!,0p&S<!sf$U!'qu-I!'qu-!#uP5\!#5=%12:Q3>Q!+_q0!+|2+!s5'p!~s$!#su-L!t%$!$<JE!#N_'!$<P~!$<P~!$<P9!#K`-!#=e%3!#=e$<7O1S<VO2S<!%xC%<W!~^'!'&J%!&2+&!&5y&AO!+:p&1MQ4c!}X9@O3Q6O!}P%XO1Q!#Hh$S<Y!#B_B!#BhAMp!&wp$!+Ts'<Z!x^$Q1MQ6i!tZ9EO3Q;9!tN%[!sO$j!~~&\f4p!&{e-!zn,!,r>&S<]O!$/]&!t7$!&B?+!s\+S<^O!&B9<E!&EWPE!}#%BO!$~D&!,uI$<!&`/4S<_!#@9F0124Q3Q!vY&@!vY/`f~Q<X!v0$@!v0&aQ<Y!'9z&Q6E!#;D%6EO2S<b!#;G+<!&x'$!s1$:!#:j0S<c!#?m8D!vq+d!$+w3<e!#:w6dO2S<f!#:w0S<g!#?s56QO2S<h!#?v,!+{5+7!$1_2<i!$/y0s!t]5j!t]06r!tR3k!#@#+CO2S<lQ1~Q;;!v1'<!t@3m!#?x2F!tB5!+|'0;>!tB3o!#DV&=O2S<p!wS-?!wS,B!tH3q!ub0;H!tF5r!wA6;HO!#Bh1S<s!#3J21MQ7>!}%9JO3Q7=!zf$!#3m$EO1S<tO2S<uO2S<vQ1EQ<u!xW'E!{6%w!t0-!yL'!&+''<xO2S<yQ1AQ<x!to&!#?T+!#5'$H!#Kj%xO1S<zO2S<{O2S<|!v<$!u&'<J!u&9MO3Q<L!u&,!tQ+!,dm&S<}O1S<~O!&3<&<!';1$=0!#BL/7R!t-9NO3Q7Q!sX%1O2S=!w{$=1!#@F+7P!}<%=3!sL%4!v-6P!t['=!'Fl$Q=5!sa$X!sa&!#fL$?!t],<N!t]9PO3Q<!#]r&=7!#Bd/!&k7&RO!tw$8!sh9Q!#Bd'!#Aj$N!s\1!&{~&=:!uX,=9!tu&;O2S=<O2S==!u[,7dO2S=>Q1EQ7dQ7cO2S=?!uz6!,`\&S=!#Ee%=!w?%i!t'&A!uz$!,[2%!uI&!#fw&U!tk%BO2S=C!#C'+S!#g>+O2S=D!uO0R!sC1EO2S=FO2S=GQ1CQ!#AC'T!#@A+S!up%H!u36X!u3+!$IO%=I!u3$x!u3&JO2!#BR3VO2S=!&9k%1W!t5,!s>$LO2S=MQ!#Cf-WO2S=N!sV,HO2S=O!t{$U!|O$TQ1MQ86!tA&P!tA'M!si,YO2S=!&9r%1!,_J%=R!#zk>Q8!'7H$Q8=Q!#Ls']!vY&!#yQ$=!#\<$S=TO!#{+-1~fM!+7%/=U!#D55aO2S=V!#D8&S=W!#pj2!#{-2@Q!$3C'S=X!sE&=X!$3O,=Y!$jK4!$3Q<!s6'4Q5F!#z$%=Z!$;sC!$2LU3<!$2L2=[!$3\v2Y!t64\!#y,_:d!$hr0=]!su`!$da$!$3~'!#yMY2[!%`[0!tXW5p!+400!wSv!vZ%!wS0^!#zbC=!y_D2W!%5$/3l!%:k$=_Q5n!%4{+!$h]f!$hQ4!#zf&!,g%%=`!#y'0!#yA%1!s<2!#zi$3!,u4%CQ9{!'PJ&7f6O2S=a!s_&9!su3!#6j+!%5&$2S=b!#6b%b!#4A$f8!#{'$OO2S=cO!#z=R!#z'<!$6{/f!#QJ%S=d!#y[+!,Ht&S=!&RO&f!#<5$b!sG,f_fjf{p+0!$J7%p!&\t&ZO<!#R-3!$g~~!$g~~!$g~>1!u:8!#RTYQ<bQ<cQ<eQ!#JR1<hQ<iQ<jQ<kQ<lQ<mQ<nQ<oQ<pQ<qQ<rQ!#Fj$<vQ<wQ1EQ!$G0&:Q<|Q!#Ct$=2Q=4Q1EQ=6!sB%?Q=7Q!#@[$=>Q=?!sB$A!sB%PQ=CQ!#>k'=H!sB$J!&<e'HQ=KQ!#=X$=NQ=O!sE$P!sE+MQ=QQ!#<i9EQ=T!$HC0=UQ!#;`1!$GT,!$FxD!$F=D!$4of!$4MD!$DPJ;T!+?~/O!$DBh;VQ;WQ;XQ;YQ;[!xq$!$Bwa=d!~e/!~]0f[f_fj!~S,!$Bk/!~I~!~I~!~I~!~I9f1!+}&3Q!#X,&!#Wz/!#|@%!sF+3vQ<X!#X-$=fQ1LQ<a!s4&g!s\0!#_$-=f!#Sv$=f!#JD%=gO!#y['!tR1!#Yk$A!#Yk,=h!xX$Q1MQ4e!#Mn8AO3Q4!sy$S=i!sO$f!#:P%jQ!#_l'B!#_l'=i!#Sj%8O1S=k!s^%l!'f-$fxO9!#ZK%`Q!tI'3vQ=i!s<$S=mQ1LQ=j!s4&nQ!s_/!uj0!,SR%=m!uj'nO!#|Ec!v;$F!v;,p!#`j$MQ73!v89FO3Q7!#Pd%o!sO$1!v8$!v5,G!v5,o!#Tu1!-[7'=pO1S=q!#Lc&!$uo-Q=pO!#`}-E!#`}+!sM/S=r!#a$=F!#a$G7!'bq$O!#`v&!-H`$!tN$!#`v1=sO!$'}M!vy-C!z6/t!yL$Q1MQ6^!v|9CO3Q6d!tA%uQ;F!vt,D!vt,u!z'&dO1S=!&`&$=w!'iV+Q<d!z'&!t>&3vQ=u!s<&LQ;F!s1%!sY/!$+y0!t=$!u-/x!u@%3v!u1$P!u19D!#W1'6Q!vT'yQ6TO2S=z!xq$MQ6Q!|T&{!s?&|!uW,E!uW,yO1Q!$$n$S=}!'s4+Q!$,f-3vQ<[Q<]O2S=!&nI%=~!#V1'Q<\!sB%>0!|2]f5O2S>1!zH+I!zH,E!uh$p!'iG'O9S>2!zN>!-Z{H7;!zD%!zN'!-Zz$<!'~T5>3O!$%YY=z!vK&z!#3L&!$:t&4DQ!#l8&=~Q>!#n,,F!wa+<[!z:&]O1S>4O!}v&!#kN%!#dL&!w?$5!#dL+=pO!#}71!~o'H!~o'>6O!#gJ2>7!#df/6h!#df3>8!#df56hO!#df2>!$#%&1LQ;GQ!t:%S>:!$sr/<=!sa$S>;!t{5<?!u%,!-N&&S><O2S>=O2S>>!u13?!#kF2<A!x6$S>!$q84>A!u<6>@!u<5B!#k<57!s{$CQ1~Q!+k#$1@Q<L!t]3D!t]07P!tR5E!tR07Q!tJ3F!#k4+JO2S>GQ1~Q;_!#[g2L!x45H!#k>2M!tL5I!tL0!+lS%!tL-J!ud&=6O2S>K!w~,;I!ws+=!#l`2>L!wK1MQ7b!#4,$>!tQ6N!wK7M!wK5O!#41/=:!y/,!-Ij'>PO2S>QO2S>RQ1EQ>Q!y`,=;Q!sE%SO2S>TO2S>U!sx,1LQ>MQ<!sa$V!uP%>VQ1!+u,2!uB$k!#7,8SO3Q7j!{G%WQ=@O2S>XO2S>YQ1E!sb&=B!sb9T!#gt1Q!#f//>Z!#4'&[Q7!~A$!+wa+Q1MQ>Z!#>G$!sB%!&zE$>!$>@-!#ll&=D!tM9UO3Q=!$,k$>_!#>x1!$OF&S>`O1S>aO2S>bO2S>c!vC$b!wx'`!se%d!vr01MQ7r!tk%<RO2S>e!vz&e!vz'E!tr37z!tr9WO3Q7y!t3%f!tr%=!'{X$>gO2S>!%Bv$!sl'!#iO$!'Iv&Y!sN%!#{i9X!wC2U!s\1!xA$!#o~&7!,D7%!sU$7n!t]%k!uj-!tI'!'Jj&!&sF$>l!tI9Y!tI+8!,8-%S>mO2S>n!vD$!#EF&1MQ8!#Cs$S>o!sL%p!w-38!#Zx$!x#,!-32&S>qO2S>r!w@&r!w@'J!u%,8!#oK9[O3Q87!t?%sO2S>tQ!#p8-!'GL&]!uZ%u!sk9\!v}2Y!s\1v!un%!u`,>v!u?$!tD%!#ul,8AO2S>xQ1EQ8AQ8!|n$y!u|4B!u|2!-0$&S>zO2S>!$Ph%>{!u|'[!~:+p!#kx,`!tj%|O2S>}Q!#p7'^!#l?/>!#A+&=SO2S?0O2S?1!t_+!tK%2S?2!#m^%_!#7S+^!uS$?3!u43!v?%_!t4&c!t4$?4!uH%8KO2S?5!u6%?!+#2$!#>B$S!t?,aO2S?6!t?&bQ=VO2S?7!tb0bO2S?8!sI+1HO2S?9!tX9c!tX&g!tX%:!vz2!-%p&S?;O2S?!'uU$Q?<!tj-X!tG,dO2S?!%+h&!~^%S?>!#pc?!tZ%93!tF2!-$['?!s'$@!tF&@!xB'!#pi,Q!#pi/?A!#pi5l!tz$!#pf$?B!#pfB!$m=&;J!$m=-S?CQ!#p^/!#p&D!$|ULp!$|U$?D!#kG}?D!#kG2?E!t6w5p!t64F!t6C!#pWa!#n}$!#pWc!#qb?!+~k$p!t1'5PO7S?G!v_D!+|'C!#olD!#oi@!%`U,;TQ?DO3S?H!v#+!y#@H!#b:0!$lZ3!#p5h!#bK'!#o<$6Q1?O3S?IQ1Af6!#ol'1AQ1?f7!$k+%=aQ:Q!#3'/=cQ1Lf:!~s$O2S?!$Em%?J!#48&!#Et,!s+J!#oTH21O!#oT%?K!#oT'!s;%?O2S?L!s8/B!s0&p+01mfffjfup!+,v&!'/3'1dp+01e!+y{/Li2v3H1!#4t$vi2w3H1!%R?$w!#bV11!#dD7!#dp8!%Qc2!#dj81!#djG1!#djG1!#djA!%SK8!#dj81!#djh!s+$!%Y5%f0Q>5Q>7Q>8Q>9Q>:Q>?Q>AQ!#Oe1>CQ>DQ>EQ>FQ>GQ>HQ>IQ>JQ>KQ>LQ>NQ!#Kp$>RQ!#K#/Mp!$/s$!#Z{'?MO2Q1AQ?M!%$I+<Q>YQ!#I1$>cQ!#Gs/!sf$V!sf/N!sf&N!sf,EQ>hQ!#Ef$>nQ!#DS/!sf$Z!sf/O!sf&O!sf,JQ>tQ!#BS$>xQ!#B=/!sf$^!sf/P!sf&!%&Y,[Q>}Q!#A;$?2Q!#@o/!sf$b!sf/Q!sf&Q!sf+p+01SQ?6Q!#@B$?8Q!#@$/!si$f!si/R!si&R!si0XQ?=Q!#?AB!ss$k!ss/S!ss&S!%+y4?AQ?B!$z0;!%'5,!%&<D!%%\~!%%\p!%%=D!%$<D!%#u~!%#u+!#;KE!%qc'3jO3S?T!#;KHT!$-x/S?U!%%&~!%%&=;kQ!%$F$;nQ;oQ;qQ;rQ;sQ;tQ!$~{,Q1Mf:!{8/V!{8&V!%#4~!%#4@20!%#4&?K!#;S+p+01m!#;X+Q?!,$R'20!#;`;`p+01ap!#;j+!%#--!#xz$v!s+$w!#xzG!#yNE!#yH~!#yHK1!sL8!#yH~!&-j0!#;Zt!,-;4Q?MO2O2Q>V!,-9&!#;P4!s\7!$`h$>e!s\'!#;F4!s\7O!s\%r!s\'!#;<4!s\7P!s\%{!s\'!#;24!s\7Q!s\$?5!,'%&!#;$7!s_7R!s_%<!s_-!#:v>!si7S!si%@!,2,2!#:l&!#3o5!#RM1;JQ5C!#RB'W!sE&?W!%?T/?X!&/Z=;d!,Pt/!&zo1!%?U$Z!'29/?YO4S?!$DJx!%?c$E!#SW%[!#QB3!$CHC!$@'WE!t64!$Caa!&'9$!wZ$^!$Dc0?_!t$`!&Pw$!%Qc+?`!suD!#S5[:E!#<r&:cO7S?!#@@C5!,Q1`5q!#TS/S?b!x[w!wW%!x[0!&4F,!tn@!%Cw62Y!$EX&lQ3j!%If%!%DO/uQ5nO3Q?[!%J%$rQ!,9Z,!#@4s!%B/83Q10Q:g!$E$1:iQ:N!&-A%\O2Q:j!%A82;\O2f7!,PO&!#J,$f9!s4%3Q10f<!$E{2!,:k08Q1M!/q2%;O!-pq'!#cF%!%A9$!#ap&f<!#Us%!,;12!#A5sf0Q?KQ!#UP=!#AK+!#@v>!#@q%!#@k$!#@qD!#UO~!#UO~!#UO~!#UOK!,=tR!#PK%H!#H9-!wv$G!$0x&f!#oq8H!$0x+!$;<%S?e!$%3$?fQ>;Q!$+#'I!$+#'?e!$en%hO1S?!$:x$?hp!+qp=2!tY$f1f0Q!sO<3Q!,+56Q?d!,5^A!}2%?dO2Q>;O!+AE2!$ee&!sA$2Q?fO!+y</>;!,;8MO2!w[XI!w[/i!wm%3vQ<DQ><O2S?jQ>=!w,,J!$0-+D!w,%><O1S?!$>G$?lp!$330!va$!w,0H!w,%!sO;!w,;i!w,IiO2Q>=!w,6>>O2Q?j!v}2=!,?7~!,?7$!w+&K!w+/m!vh$!w+$FQ<xO2S?nQ1LQ;H!s4&o!w7,L!w7,F!$4?%x!#7a$S?pp!+k/0!vm$O9O2S?q!$7q'J!$7q+!sQ6!$7n<K!$7nH!sp$HO!$7n&!/Va$<xO!+K1X!vr@!uK%!y\$J!y\%p!uL?!y\6m!y\ImO2Q?o!}c<!sA$2Q?n!yd1?o!,@Sl!yL&L!yL/r!w\$!yL$HQ6!y>$sQ1LQ<I!s4&t!yL,MO1Q<{O2S?!#;v+!+qH/O!$EL+K!vj%!sO;!vj;!-DC0!vj0!,A2+Q?rO2Q?t!vj=t!vj%s!vj2t!,A8|!vz&O!vz/!%5Q%!$3v%Z!#:'8OO3Q7YO!}1$wQ=5O2S?xQ1LQ=6!s4&y!wH,P!#:-+w!$0K%5O1S?z!sf%{p!+mh0!wC$!}q%|!w`+N!}q,!sQ6!}q=!/oNH7Wp!$:e$!}q&!/\2$=5!}qf!w:;N!w:/}p+01MQ3vQ=1Q<MO2S?~!vl$3!s4%@!$Bu,O!vl+=!-Ei%<MO1S@!#5_$@2!v<2p+01F!,B{'!t6$!{K$!sO<!{K;}f5O2Q!,Bx6!,Bg,Q?}O2Q@0!{K<!sA$2Q?~!{K1@0!,BeR!y2%6p!y2&0Q!y^<!uG-!,B[,Q?vf6O2Q!,BM66!+qj+Q?vO2Q?y!uG4!$3;&!sA$2Q?x!}l2y!,B>t!yP&S!yP,p+01RQ>X!yB$AQ!$}+$!y?'T!y?+>W!},&@!#;u%@!|b%p!+n}'p+01K!#5a/R!}#,!sN6!}#=S!}#Ihp!%v@&B!tz&O2!u6$!}#[!vL;Q!|v-@4!tD$Q>QQ>S!vG,R!|`,:!#CO%PO1S@!$QB$@6!up,p!yx+!,BR/Pf4f0Q!sO<!z?/!,B;+Q@4f8O2Q!,B,6!,Aq,Q@4O2Q>!,S744Q>TO2Q>Q!z71>S!,AdJQ?!v?&!#89%d!#898RO3Q7c!v%%7!$E|$@8Q>V!v^,S!v^+@7!#4@%QO1S@!%=P$@:p!yU1!v:$!,BS/Qf5f1Q!sO<!z'-!,B<,Q?Mf9O2Q!,B-6!,Au,Q?M!#gB%!v^2!,Ap&!sA$2Q@!+cn/1Q>VO3Q!,Aci!zI&W!}o1VQ3vQ>fQ!%,e$LQ=J!s1&!vv'XO1Q>gO2S@;p+!+qj/p+01O!}e0V!}e,!sN6!}e=W!}eIwp!%J_$!}e&X!}e%I!}eZ!v<8T!v<1SQ>\Q>]!v+,U!#4}+!$W5%7]!#4}&<p!+}%8!v>$!v[$Sf7f3Q!sO<!,AT2T!,AT$!tJ'VO1Q>bO2S@=p!vv+!sl,!$];'!,AP$!,A7,Q?Nf=O2Q!,A%&!,@w-!,@f,Q?N!#nI%!zc2!,@a&!sA$2!}`'t!}`9VO3Q7s!sO$<R!sq%!{6'5Q>eO3Q!,@k1@>O!,@k[Z!z/,!+r/,!w1$O9S@?!z2>[!%H#P[!#o#%!z<+!/[G$<!,T;5@@!z?E!#_z&!$^_&!,@K$!,@',!zN&U!#9/-Af<O2Q!,@/&!,?}-!,?l,Q@AO!#az&=!&Bj$Q>`O2S@B!xG4!,?f&!sA$!xG$>_!sS&C!x#/4Q@BO3Q!,?P9@>!#4@P!,?P&Z!,?P$!{E'\!|i,s!#7g%T!|i'D!xP9Q!xP$!w6Gf0Q!,?Q$!,?1,!w%&Y!w%/Ef@O2Q!,?5&!,?'-!,>r,Q@E!w%%>o!s:$8!uD$!$;9&@FO2S@G!w34!,>v&!sA$!w3%mQ@F!|118Q@GO3Q!,>]4!,>=,Q?OfAO2Q!,>/&!,=}-!,=l,Q?O!#xr%!tW2!,=S&!sA$!~,'84!~,9ZO3Q8!06d$>q!tz19Q>rO3Q!,=]d^!,=]$!xw'`O!%Ux,>|!tf9_O!$SZ0\!$Qn-!s$&!y[$8h!s8%p!+en7!#3P'^!#3P+!sL5!#3M=!/`y?!+d:$!#:8R!,=S,!za&]!za/HfDO2Q!,=W&!,=M-!,=<,Q@H!~d+8?!$PL1!/`:&S@IO2S@J!y84!$bc&!sA$!y8+A!wP9]O3Q8!-k0$@I!y81<Q@JO3Q!,=R7Q?PfEO2Q!,=D&!,=:-!,=%,Q?P!$$B%!tr2!,<h&!sA$!tr'!$WK$!xz'!'%0$@K!u-9^!yX+8B!tj&>z!u61=Q>{O3Q!,=6bb!,=6$!{F'd!{F/!u$%a!u$&!+xz%!t}7c!{W2`!sY/S@!%Q0$!{Z'G!{Z,!+{^58EO3Q!+yaD!#A]$!zE-`!zE,fGO2Q!,<R&!,<H-!,<7,!s\&a!#u5-!zQ&!u9%!$\;&b!u9%M!$[,%QO2S@N!x_4!%Mk&!sA$!x_1_!so1O!v`9a!v`+@M!x=&!+uO&!x_'@Q@NO3Q!,<z0!,<p-!,<_,Q?Q!$/>%!tw2!,<F&!sA$!tw1`!$]o/@!$zm9b!tw+?!#<`%!+lK$!tw-AQ?5O3Q!,<l`f!,<l$!zV'h!zV5!%?R&!-V6$@Q!t~9g!zY2d!s\1R!zY/!#43'!/cs&S@S!zk,bp!$;#&`p!}w$!#7G+f!#7G+!sL5!#7G=g!#CnP!'oB%!/et$!u;+Q@S!#Cn3!#7rH!#H9,!,=j,!|%&e!|%<b!tL&f!va%T!#7h1!%D<'@UO2S@!#Pf4!%t}&!sA$!zB1c!t%1W!xB9e!|;,T!ud%S@XQ@U!zE1DQ@VO3Q!,>j4!,>Y,Q?R!$7m%!tr2!,>@&!sA$!tr1!yX'!$eM$@Y!tr9f!|6,!0s;&?;!to1EQ?<O3Q!,>f^j!,>f$!|4'l!|45i!t|&!+r^$@!#h|9kO3Q9!&-x&3OQ??O1S@[O!{a&fp!'2]&d!wl$!{a-j!{a,!sL5!{a>k!{aQ!'w_%h!{a+!/iu$?!y~$\O!,8j[!,?F,!{^&h!{^68|!{J2!/j3&S@]!t?$!yS1!,?^+!sc$~!sc2j!sc+^O2S@_!yx4!+x;&!+x`$@`!wz9i!yx+8~!yx&@^!yx1HQ@_O3Q!,@=?Q1MQ90!tq2!/l&'@aO2S@b!tq4!+yM&!+z-$@!%v%9jO3Q9!vg%@a!ti1IQ@bO3Q!,@l\n!,@l$!{a&20!{a5!$L1&0O!#@G;o!#8l1l!sY/S@dO!#8l5!t9%!v;$e!#8l+j!wY$!v9$!x1$O9S@f!|4+n!|4,!sO5!|4>o!|4Q!+AS%l!|4'!uq&@eO2S@g!|4]!,Ax/!#8W+!#3b&!/C#$@h!y[2!/po'@i!z^&!yX/j!sc1j!wg9l!#89+h!{K'i!y`1L!tb0!s}'!$~H%!t_0!/r0'@k!si$8CO2Q!,C&V21!,C&$!z;'3!z;42!&x8%23!z;<22!z;2o!sY/S@lO2S@m!z>63!u=+n!z>,m!vL$p+01k!u}$!#7I+21!z;,!sL5!z;=22!z;P2!tW&o!z;+!uq%@!,W+T!,D6P20!,D6$!wS'2!~h5!vx'2!wS=1!wS2n!sY/S@oO2S@p!wS62!wS+q!wS,!w$-p+01i!,E]+20!wS,!sL5!wS>1fXO2Q!,EQ6!,E@$::Q@q!w0L!,D`Ho!,D`$!vw'1!vw5!vD'1!vw=0!vw2!$\G,O2S@r!tw&!vt1!$qZ'@s!vt,!vI-p+01h!,F+,o!,F++!sL5!vt/!,Ek020fWO2Q!,E_6!,EN6!vf$!+,e$!un0@s!w?D!,E97!#8o$!#:l+!#8o@!,<h-1!#8o+VO2Q8Y!u7%!,<y1!#8A;!xB+1o!xB5!#;J%1o!xB<1n!xB2k!sY/!x?71!0%R'@t!sJ%S@uQ!,EE3mfQfMQ@u!ux2p+01fO9S@vQ@!-+B%!,Dw$!,DQ1nfUO2S@wQ8eO2S@x!sI$!#S#,!,D07n!ys&!xB'!un&@tO2O3S@!$ps'VQ@uO2S@zQ1AQ@u!'[J$@{O2S@|O2S@}O2S@~O2SA0O2SA!vZ$w!xT$v!,A$%aQA1!s/$_Q8`!%BX%@tO2SA!&Gf,@!%<2%!%/&&!ys%!%B`0A3!%B`/@q!%BU3A!,='6!~~$!%BU0A5!%I8+1MQ@!%=d%!tB%SA6!%I@/1MQ@o!sG&!sq$Q!%KB2MQ@!'0~$!#8D$!u-47!%I52!#=M&!#;u'4!~t$A8!#=P024!yU'A9O2SA:!ug5!0_h5QA:!ug5<!%Ic4fSO2SA=!ub+fT!uQ1fU!u@5>!u@/fV!t^5?!t^0!0b1/!sF$@!w?+p+023!uu&!,=-$AAO2SAB!wC,9I!w34p!,=E,9!},'!tr1C!w42p!,=,$!sY$:!t7%D!u/5E!vg7D!vg5!%L$+25O2SAGQ1~Q9K!%6~127!tf5!%L$228!tT5!%L$09O!tL3!%L$&!yW+7!uO&;O!#C~&O2SA!%LA,!sP+8!sP&<!sP-!v{1!sP'9!sP&=!sP-!uC3!%L{3!sa%:!sa&!+;T$A!#au$SAN!u`5O!w67N!w65!'qv$@Q9oQ2@fO!zi&aO2SAQQ1Ef!%Hy%f!%?d$AR!sU'mQ9=fWQ!sK+HO2SAS!#5+&@!#Hb-2!-AH%2!-PF$AT!#=h8D!#8L02A!s\1!|<$!}s/!-OD'AVO2SAWO2SAXQ1EQAW!#3B/AU!~T%AV!sh%SAY!u\&dO2SAZfo!u%6!,Ap&!,B=$A[!u%9F!u%+9W!tm3!%dk'A\!tD%]Q!%O8'!t2%!-@m%2!,B|$A!%bB82GO3Q9Y!t&1!%Y~'A_O2!uc09!&:4$QA_!uc'!/Gv-!#Jj0!&X}%2!%M#$Aa!tN9H!w]2E!s\/O2SAbO!#=-32!-HJ'A!#fu$A!w1$e!wd$d!zL'!$4J$Af!wT&hO2SAg!/Ef&!t{3!-6^%2!-8y$Ah!t{9J!t{2G!s\/O!#?$52!&YB'AiO1SA!%T9$AkQ!%O~32!-7O%2!1#h%!tM7K!tM2H!sY/!tM/9!,u7%!yR%!%T'$Al!wp-!tC'!&Xd%2M!tC=L!tC2I!sY/SAm!xw'nO2SAo!wI$n!#4A+Am!#40'SAp!wQ&lO2SAqf}!t\3!-2:%2!-4,$Ar!t_9N!t_2!'lr,!u|+2SAsQ!%O},2!'Ms%2P!u_=O!s~2L!sY/SA!$01%!uQ-t!uQ-!%%g,!t?%!&Ar%2!&[k$AvO2SAw!v<$v!t40M!sN/!sr%xQ3]p!$N=$!sw-!-,S%2!#lJ%SAyQ!,R`'!%Z9%2!-,6$Az!t00P!sC/!sa%{!t|+p+02RO2SA|!%Ls$2!,fY%!ta%!sS$}Q2}p!~-%!sX'TO2SA~!sX&U!sX,T!sX$B0!t,0UO2SB1!sS,HO2SB!&]8%fxO2SB3p!x5%!sX'WO2SB4!sX&X!sX&5!$zA6;1!%Mo-]f0fO!#JL%:SB6!%Mo+4!04=$!s=$7Q1~fZf0f8!sQ,8!%NB42`O2!s[,9!$ne+!,@lU!,O6w:!$rt3B:!t6+9f!$qTOOSB;!uX,!,Mc&Q;U!'241B<Q5YQ9|Q6X!#?7-!s+2!$o<0OSB=!%Eu-eO!%Eu%B>!s8,p+01DfQp+01_p!#P]%2H!,&D/!$kI$ai2x3H1!'oR$xi2y3H1!+HF$yf!%0pAi2z3H1!/Et$zi2{3H13!s3${f!%/d@!%1xE!%1r~!%0~;!$p#2!sL9!'x_~!'x_Ui2|!,N;&!&fQ$|i2}!s8'!0Mz$}QA2QA3QA4QA5QA6QA7QA;Q!#Lt1A=QA>QA?QA@QABQACQAEQAFQAGQAHQAIQAJQAKQALQAOQ!#E_-1Ef\!&6b$OQAQQ!#EK-1Ef`!#3v%?!#EU$!#EK$AXQAYQ1Efd!s_%oQA]Q!#A2$AeQAfQ1Efh!sA%xQAkQ!#<[$AoQApQ1Ef!/_x$f}QAsQ!#8y$AwQAxQ3q!#86$AyQ!#7:$A|QA}Q3r!#6n$A~Q!#6J$B1QB2Q1Efx!so$!#6,$B4Q!#5k81Ef}!t?%!#5r&B6QB7QB8Q!#4va!%%cC!#40-n!#40R@!tj,3uQ!#3q'5]!#3qNAf0Q!#3_4P!#3_E!tU$x!s+$!#3QC!sL$!1PF$!#3C~!#3C~!#3C~!#3C{!s+$|!s+$}!+wN%dQA0!s/$bQ8c!#3?~oQ9=!#384AZ!#3-4Ag!#3#4Aq!~x53]!~q52}!~q8!#AZ$!~q5AQ1@f|!~qD4n!~j7QB;QB=!|?6H!#c_$!|?~!|?~!|?~!|?~!|?~!|?'!#<D~o!#<%%IQ1Jf!#W8$BB!#<N7!#TN%f`O2O2!#<R7hQ2F!#<R9!+=r%fh!sc$!#<Y6p!sH&l!sH$!|m49p!|m8!#<I$!s_$tO!#qo$!#<n7|!sK&x!sK'!#<u?p!&;w$e!#<xB!#<{6!,PDC!,Oox!+M5%u!%Ed$BC!#K%3D!#=w+y!%=WUOSB!'sH09z!%k3%5\Q1Ef4f5O2!#>-K!&NM%SBF!#4s1Q<;!#4v$T!#4v2!,5]-!#>7~!#>7~!#>7~!#>7~!#>7o@xQ@~!s/$wQ8e!#52~o!#|e%=fd!#JR7!sC$Afh!#4}7!sC$Efl!#5#7!sC$Ifp!#4z7!sC$Mft!#4u6!sC%Qfx!#xU$!#4~4!sF$U!#>X&!#>v5p+02Yp+01A!#4wD!sS$^p+01F!#4y;!#4|@!,BXZ?UQ!,[@/!#K=D:0O8SBGO!,B|kQ1AQ1Mf!0a^,f1!/]c%!%xt%CQ5[!+u{$A!#4n:SBH!#4q@!s+$]!#4t$5d!#Bl0Lp+02dfs!#4y2!&\E1!#Bq~!#Bq~!#Bq~!#Bq~!#Bq~!#BqiAfd!%i`%!#4e6fh!sC'!#4e5fl!sC'!#4e5fp!sC'!#4e5ft!sC'!#4e3:3!#4\9f|!sZ&!#4\<1A!sI-!#4\B1F!sS&SBI!#4_x!,Or,!#3t\SBJ!tX3:5Q!#32HSBK!#A'%!$aC%2d!${p0LO2!#3N,,!/p]&!#3N~!#3N~!#3N~!#3N~!#3N~!#3N'!#XZ%fQ@!#3Y~9!$$Y$jf\!#3W8Q1jf`!#3U8Q1jfd!#3S8Q1jfh!#3Q8Q1jfl!#3O76!#3O9Q1jft!#3M;Q1j!#Ai%!#3H@Q1jf}!#dnt:!#@WO8!#dnRL!tj,61!#dn+6}!#dnNM!#dn7op!#[U~!#[U~!#[U~!#[U~!#[U~!#[U%8]Q@yQ@|!#38~o!$SB&!$ER%!~c$\O2Q1MQ:;!$/N+>!$/N&BNO2O3!#3d5!sm1hO2!1YA$!$Kt3!#L>%>O!$Kt&!2U'%!t8'!'jL'BO!t8$!#4[4!t81lO2!1U0$!t84!'TH$2!'TH'2F!t81!'V1'BP!t8$!#5R4!t81pO2SBQ!1Q`$!t;4!#AR&!t;+J!t;1!&go'BR!t;$!#6L4!t;1tO2fl!t88M!t8%J!t8+N!t81!'Ll'BS!t8$!#QS4!t8$!,R27!'bu$2N!t&+R!t&1!&c|'BTO!,SM%!#834!u?'6?ft!u88U!t4%R!t4+V!t41!&a5'BU!t4&!#8{5!vM0p!#S/$SBV!/x}$!tA4Y!tA%V!tA+Z!tA1!%3R'BW!tA'!#9x>!tK'70f}!t>8^!t>%[!t>+_!t>1!&[i'BXO!,V&,!#b^;!s%/!&&/%C!&U~;!+Cw$;`O2SBYO3!,Ue+!'Gp,BZ!,3=9!06H$!&&C$B!+Br-O4f1Q?YO4SB[!&Vg_!,T`8!%z8$p!%zP%!%zN/:F!%zN$!%z}%X!s:$_O2SB\!#d6%]O3!,T~K!#eMVB]!#e?3^!t6x\!t64!&&{`!-[['!0X=%B!,3[1B!,3[`B\!&X6~!&X6,B\!&+#'H!t6E!,WRxB!,2i2!t3,!{UE!{0&KQ!zj$!&&K-SBb!&&Nm!,W$H!,Vo$1N!$yW$f2!$yT55y!$J%$;!&nJ$3Q!+E[-9Q1?O3Q!+EN$;p!/`a&:f9O2SBc!sL&=!$9T2d!tM'R!#611f:O2f;!2s5&Lf=!#5s%eO!,V}7SBf!#GZ=!#G`6!,W4DB>Q!&YC'e!#7D'g!s8/Bp!#HB'2ap+02dp!%q%&Lfk!#HQ0;p+02?p+02Hp+02Xp+02YO@!x<$!#He~!#He~!#He~!#He~!#HetzQ@{!#Tw~!#Tw$!%_R+!#HN$!$P_0;!zO&!$Zk$B!$R19=!$Ld'A!%<q%!$PQ$BN!$K-%Bi!#V':!tM-B!tM5?!#I5-SB!${p82A!$N31>!s\/!t^0OO1SB!&%z$Bl!#WK:!ta-F!ta5C!#I^-SBm!ta9E!ta2B!s\/O2SBn!td-P!s;'o!#Xk:!ta-J!ta5G!#J+0!t^7I!t^2F!sY/!vA0R!t['!#t?9!t[0N!t[5K!#JO0!t[7M!t[2J!sY/!t[0!$Q^&Bq!#uW8!t[0R!t[5O!#K$0!t[7!'nn12N!sY/!t[0!%W]&Br!#vo;!t^0V!t^5S!#KR0!t^7U!t^2R!sY/!t^0U!t^'s!#^&=!t^-Z!t^5W!#Ko-SB!%a282Y!ta2V!s\/!ta0WO1SBu!td%v!#_JG!tn-_!tn5!%OY%!#LG&!tk7^!tk2[!sY/!tk0X!vN'w!$0ZE!#Lw1!+i^1;aO2Q!,Y$+Bx!sM&5?!&PO/By!&PO=:[!#Lg-f2Q!,XO?;dO4f6Q!,X$$SBz!+hz`3!&a50B{!#brCD!sHC!,z`D!0z-E!u'?9u!&O%0B|!#HpCU!#JJY9wQ!,VCc:dQ2WQ?!,[b&SB}!v>DT!#IbIT!&fv0lO3SB~!&M21SC0O!&M7~!&M7$a!&f</!~-$!0GV$!~;%?f;O2SC1!#I1+!s6$2Q:Q!~[+f9f:O2SC3!$7Y<SC4!#HXiO!#iO42!%ZC%2eO1QBg!#402b!sD,!#40:d!#401!sw-!#400!#Z7'!#Iq'C!/9w$C6!#5Y%eO1fI!#IZ:Dp!#I__1!#I_M1!#I_G1!#I_G!&NTh1!sL8!#I_81!#I_G1!#I_G1!#I_~!$+&~!$+&$QBi!,n5$!#HK6Bl!sB%!#G+6Bo!sB%!#Ee6Bp!sB%!#DL6Bq!sB%!#C36Br!,pA'!#Ar6Bs!sE'!#@Y7Bv!sE+!#?:@Bw!,px/!#cuG!#=@?!&fL'!-91,!s20!19s27!sY'A!,8u2!#=v97Q:@!sz%!s=2!+,&'C7!#>0`lQ2\!#`7,!/M,$C8!#:<&C9!#>@~!#>@L!#=kD!$K@E!#;a'C8!,n>,!,jC'SC:!#>xC!-:5C!#=elB~Q!,l16SC;!#`@~!#`@2Ef1f6O2SC<!#=i3LQ1Mf5!&bS$!#`P&!%=Z$C=Q1CQC1f=O2Q!#=m'C3!,ka?SC>!#=di!#_>0IQ1JQC5O2!#=u?!#<Y/H!#<Y91i!#<Y2A!w6$!#<Y~!#<Y~!#<Y~!#<Y~!#<Yo!,lT+!s$/!tX$!,lY11!u+9!,h2$!,lS'11!sL>!,lMC!s+$!,lGi!s+$!,lAMQ@Ap+01TQ@CQ@BQ!&9-:O!,l>5!uk@1!tQ7!,l9t!x=$ti2~2R!x,%~!'u6%!'rt&=yQ={Q!'q^/6T!uDK212:Q3LQ<YO1g01B>SC?Q<Y!+2Ui!%1V&?!'n>%?pQ20O2!+2e7!sR+!'Z:%?{!sR'!+2u4!sR'@3!sR%@3!sR'!+3,4!sR+!'mm%@;!sR&p!+3=7!sU+!+kw%@D!sU-!+3M>!%87,!%S8$a!#[#->~!#Md71`O3Q?0!#MK+8=!#ZU%C!'Wu%C@!uQ'!+4L<!s%/!#Z8$!#ZA'!'+1+b!'+:,B!,D^'SCA!sP&!s/+Bx!#Zt/CB!-4}/!#BxD!#B;E!#Yw~!#YwM!#APEU!#Ar~!#Ar6!'@h[!#Xb'!#B^D\g01CR!sa$4g01D5Q1F!x\$!#Br%!'@kISCC!s/$!#BvlC<Q1!#zo&=b!#{11CDQ5^Q?IQC=!|y$V!/'r$!#Yr&<O2f>O2!'AB6!#Y~$!+~K%CE!~/'!#BuB!s+A!#C;OSCF!+:_%IQ1JQ@!+p{+!+F?+B!s5&Q=e!#3>%@X!~s%@!0JQ%S!sH&fGfH!+Fe$fip!&j4&!+Fg-!'AH4!#AxE!+;DA!#;K2!'#/~!#A~H!#:m8!+r=Z2O6i302E!vZ$30!%ybP!+7:/!+1m&!+2_$3LQ=w!0tm-Q<dO2O!&V-+B!,xW%!0u68!%x50C!%pxG6cp!,r_$!yk&!3j?$!tE$!%x$Rei312R!s5$31Q:o!#?<Li322L1!s_$2!-'{$AQ4KQ5{O2Q<6Q49Q48!,k{`@!uI$!,kp8@Q>6!,[{6<y!,kRB@Q7JO2SCG!#<_'4zQ;E!+{|'!,L<-fxO!,pa~!,pa~!,paE!zF&!#6E$7Q3LQ49O1Q4>O2SC!1^q%C!&6b&4!0hu%!+{0-!,~:$!s`$;z!#4y$:u!#@n&I!|jC!|s@!{G$!18?$6@f4!+Eq1!,C3N!s-$4Q3QfzfyQ!,L#$CI!,Jp&Q:u!%aw%:uO2SCJQ1~Q39!%L#%!-#J/000SCK!%`t/:r!%`U3C!2$T6!-+F$!#9Q,9SC!2$T7aO2SC!2$T,6!#DT%!-#Z2!tZ$O!tZ06!3Jl4CP!tZ06]!tR3Q!%in%}O2SCRQ1~Q5a!t=&;!/AV2CS!%f+11!,673SC!2%85!sP$!uu5U!z:36^O1Q=vO2SCVO2SCW!z=$VQ<fO2SCX!sU,6TO2Q1AQ6T!+@W%f8!so1iO1Q!+;A$SCYQ!%[]'73O1Q=qO2SC!3Lb%!+FH%SC!2%>,6sO2SC\Q1EQ6sQ6rO2SC]!sE-h!tK&h!'8&%!+-X'<CO2SC^Q1EQ7>Q7=O2SC_Q1CQ!-$E'I!v/,!0rv$C!%`x,6x!t#&x!,6n%f|Q!,ih'L!s`,K!s`%aQ1CQ5c!sF,HO2SCbQ1CQCGQ1AQ7!,5T$!#LF$B!t3%p!,5;$SC!s^'O!s^&!2]B@>`!ti%>`Q=!}3$!%Uw-G!'|h/Ce!%UL+=!+;+$!s=$f!$mq?!#gM%h!1\/g<Q2WQ=_!#dL'!'cdC!+mND!+l`E!+ju;!$}B0!+hq;Cg!#Hd+!+Z5_1AQ=`Q!1[@$3!v/$?!'H+1!/}U$9i!#H,&:hQ1AQ:gQ;\O!#G]@!$q17!+fS-[O!%W-%C!&=m&[!#F}$W!sG,fPfTf_f}!/At2!$A'H!#<H'!+Z;~!+Z;H!#<ncQCJQCKQCLQ!#8[1CNQCOQCPQCQQCRQCSQCTQ!#60$CWQCXQ1EQ6Q!%QF$8QCYQ!#4o$C\QC]!sB$!/zk$fEQC^Q!#43'C`Q4y!#3\$!#3E'CbQ1EQ;C!%Rb&1BQCcQ!~n:EQ=E!%Rc0CeQ!~9$!#OW2!$3+2A!+y\+!$YA+!$Xg+Ci!#W#,!2,gC!'pGg!#V;D!2',D!2%|f!#Uq,5W!#T?B!~e@!+&X&B!'mx9!+&^-4!$PZ%!#;>'!#oo$f5!+&Y%6kQ5^Q5`!~j>!~|I!1}/;!~v&QO2QCh!#3D-7!s3/?O2SCj!#3Q1fTf_fpf}p+01F!1}$$O!1|{0!#3S~!#3S~!#3S^f9!2d`4!#Fo6O9Q!-H7$!,lE&Q;z!#Fz%kQ1LQ4O!s4&l!s[0!#JJ-C!2z2%C!/tL%QC!0P-'!tP3{fzQ!1bh%M!1`3%!#C+&9!#JO$38!#JO&m!1`M+Q3!+ee$!1c^%Q6!s8%SCn!tq$P!s4&oQ!s[/!tq0n!tq&!%v6&Co!to'!#KX^Ap+01@Q4eQ4f!#g/+!$Nh+4eO1Q!+h,$!+h&1O!#Uf+@!#Uf%!+gj2!#Uf6A!#UfGBV!$j1$B!t\&O2!tB%!'+_\!x'$!-WZ,M!,gb%!u^'\O1Q!-T-$SCp!,gw,:r!u_%}f|Q3vQ4\!s8&LQ4^!s1%!sU/!'+:-!1]W$Q6GQ<7O2SCq!s[$a!s4&r!w4,@!yY,GO1Q<V!tT%s!1]S+!sx$!xx'3vQ4c!+nm$Ct!y'&t!$:?'Q6!,a<$SCu!y6W>1Q<^O3Q!,JDH1!~['!+:4,Cq!tb&q!zg'!&FF%Q4D!yC%~QCtQCu!uw,!,P&+4c!,O\'!,Jn'!#r7R!&=L'6g!+`$%SCv!&=D/<>!'YJ$C!2p+%!&55+LQ7<!+^t$CxO2SC!#S43z!&==27E!'V&$C!2Q,4C|!#S?5C{O!#PH3}!xK07>!tP&~O2SD0!vj$~QCyO2SD!+M|+!so$!sB$!+O8':!sj,<G!'QB$D2O2SD3Q!&1l$<!,ES$SD4!uf,<K!s:&5O2SD6O2SD!+MM+!#Pv&RO1Q@1O2SD8O2SD9Q1EQD!',\&<!0bw$D!-R|+!v6$X!'NJ$D!#ts%D;!tu'!t&1<N!#64$7!,b?$D<O2SD=Q!#RB'=8O1Q@5O!&&2&>P!t<%>Q!#v[41LQ7i!+\o$D!,LL%D?!tE'!#vf<1LQ7xQ=IO2SD!#WD%D!+Mi&p!#vq?1LQ86Q<TO2SDA!s`&A!s`-!#v|GLQ=S!0`v$D!0SK%DB!u''!#v@2!#EmABYQ5D!#u~&D!$x&&D!#Ep,!+Nhl?DQ2WQ!2D:'!#DEB!+MlD!+L~f!+KAE!#Faf!+L,~!+L,25U!+L,$DD!#v+GDD!+L,A!#HUs1AQ;UQ5w!%RJ'?IQ1CQ;Zf!1N\,!#H]%6!-8B$Q1Ef!,5X$Q:P!#uS0LQ1L!$PA%DEQ1Lf;Q1!+LK$D!,ld%DF!|p'!#IBN!s+/!#INO!#uE%\O2Q=dQ=e!#u\+!sG1!,1H%!,<w$Ip+01Q!#IA$!#u8%!'ug4!#u8~!#u8~!#u8>!u:9!#u8Yf0!#>;SCvQCzQC|Q!#<C$D0Q!#;z$;_!#EV%!-MA,:QD3Q!#;4$D9Q!#:^$<P!sN&!+J:,CQD=Q!#9g6p!,Tb$!sX&!+Gd,!#9b6=N!sN&!0}{&!#9SAp!'ET$!s[&[!s[0!#9NEp+!1,c%!se$`!tj,!#9I/Q5eQ!2F~/ep!'IB$!zkJ0!zkN0!zkH!#QY~!#QYs!zk/!zij!2Ev8KO2O2!#Cy$5j!zy8!s^9!&Tp$D;!s^'!{15!s^9!+</$D?!s^'!{75!s^9W!s^%@!+=R,!{G5!sa9[!sa%A!sa-!{M?!sk9`!sk%B!+>72!$98=!+=[,?!#AHa[Q2WQ5u!#AHJ!#kJC!+;tD!+;<D!+:gD!+9vf!+9ID!+8[Q!2Jq'u!+8/F!$ix}AQ:gQ1L!3K,&!#WR%;j!,W;76!s<88!#bz$1Af8!+fW':O!$Sv$!-Rx36!5#>$f8!-Rx,QBcQB!+J#0D!'QA%1L!-S&$QB!'ZC$!+81Y!s+%!$k&L!#A@@!#9?$,2NI!#AJ-!,WC+Up!#AM+@!#9`~!#9`~!#9`~!#9`@!+7\Rp+!2,p,Q6^!,{i$DGQ1LQ4l!s4&H!#Z,+DO1QCVO2SDI!2,}2!#p`$f1f0Q!sC03Q!'w^6!tG$!2E6BcQDHO!'852!'wX&!sA$2QD!2;?1DH!+6N}p+!28X,Q6P!,C~$D!#\A$Q!s4&K!vM,!,D4+6P!,D4+DL!28^2!vZ$C!vZ%!sC/!vZ=D!vZCSQDK!vZ=!#>s$DJ!vZ2K!+6'~!+6'$p!+-<'Q3vQ73Q=pO2SDMQ1LQ71!s4&!'9X+1GO1QCZO2SD!%SK$p!,MK+O2SDPQ=rO3Q!,L@J!tr@DP!wR+E!wR%!tA5!wX=F!wXB70QDN!wX=!'Qy$DM!wX2N!+3wlp!+&+'!z{$sQ>6O2SDQ!~J$!s4'R!w@,H!z{,!'eT%>!3JB%SD!#ly$!v</!'rT/F!v]%!sL8!v`=G!+3uA6qQDR!v`=!+[c$D!'yn1DRO!2N#~!'|<%QC~QCx!vZ,!3qr'Q7>O1Q<t!vU%Tp!,N+7O2SDUQ>2O3Q!,LyFf!tfG!+,B$Q3vQ<C!#iI$DVQCw!tq,!+Cm,CO1Q!+Ce%DWp!+Ce=5p!+Ce'!sO<!xN=I!+0xF!sO$O2QCw!xX<!sA$2QD!2B-1Cw!+0zRDUQ!+0z&If2f0Q!wg<!uK-!2LW1J!+0|A7;QC!1ia42QCyO2QC!+351CxO!2L+w!$fU$Q3vQ7RQ<M!#DN$7P!s1&!y$'OO1QD8!#Mv$!+6h:!~=$M!'<<+!+6g:!#x/7!4v'H7!xr$!4v#$!te&O2!#ma$!+0Rjp!+'R'QD!#wW$w!#o{%X!v,,M!|/,GO1Q<!+=m$DYp!+BL=8!s{$f4f0Q!sO<!yb/!2KZ0L!+0GA6wQD!2#W4!#qh&!sA$2QD2!#5W1XO!2K,M!+#`$QD4QD5!v%,!%Hz+<JO1Q<~!v%%Zp!xk1!u]$!+/h/Lf5f1Q!sO<!yA-!2J~1!+/jG!sO$O2QD!'eH45QD6O2QD!1mh/1QD5!+/dlp!+-R'!|g$dQ<Q!|g&b!s1&!v]'!+3O+7dO1Q!+3G$p!+3D=!|t$Q!|t,!+3C@!|t2!4zQH7ap!#[K$!|t&!4zP$<Q!$&$_!v9/!$sV$!v9$ZQ=5O2QD!+Zj,P!v1,ZO1Q!+GZ%D[p!+GZ9Q!+/W&Nf7f3Q!sO<!+/W2O!+/W0QO1Q!#y>$\p+!28%8!+/W8!sc$!+/YFp!-X9&LQ=9!,Xl$D]!z]4!+/f&!sA$2Q3vQ=8!#z^$!zm-5QD]!+/C4D^O!+/C[U!yi,!+6G,p!~@$9SD_!yl>!4|GH7qp!#io&!yl$!4|C$!+1l&!+/9-D`!yoE!#V|&!+/9;!u:$!+/%A7IQ1LQ;C!$]`$D!2d{4!$$;&!sA$!wR$<N!sS&b!wU/4QDa!+-q<D^!#3MP!+-q&U!+-q0W!{~,t!#HC$<!%VL%!w{9Q!w{$!vkG!+-n6p+01T!+-^A7\Q1LQ>Z!,^H$Dc!v^4!+-D&!sA$!{2%BQ!26~&!v['8QDc!+-DB!v,%!+-FE!sO$!|r&E!+3d$Dd!tf4!+-S&!sA$!tf%D!,_9$!tf-9QDd!+-0gY!+-00[!x6+8!-tV%>!3sq$De!x9%!+3|,p+01R!'lK,Y!}\,!sL5!}Y>Z!'c=PZ!tW%W!}c+!5%9$>q!#8QX!2DO1X!+,jA7m!ym$jQ7nO2SDf!x,4!$5+&!sA$!+53$iQ!25s&!x,'<QDf!++}:!vi%!+,#@80!s+$1Q@FO2SDg!tT4!+,&&!sA$!tT%l!+6a3=QDg!++Ce]!++C0!%]j+@K!yY&z!~i,!+3T,p+01V!yV-]!yV,!sL5!yV>^!yVQ!&+q$1!&+q'!+0'$!+/X'!#?%S!tU'[!++xA7|!yP$vQ7}O2SDh!wz4!++E&!sA$!wz%uQ!251&!wz'@QDh!+'^Jp!2/[&LQ8?Q@IO2SD!2A3<!sA$!tE$8A!+4n3AQDi!+'+ca!+'+0c!y?,P!%/_%K!y?,!2&{8!y?$!2&{\!+:@>LO!+%Lg8;QD!+E64!$pp&D!+E6+~Q8=!w'1DQDB!+#j=8PQ1LQ@M!+2v$Dj!t34!+#m&!sA$!t3$@O!+273EQDj!+#-ae!+#-0g!x6,Y!x6%?;!x6,!+-\,p!}4$!x6,e!x6,!sL5!x6>f!~OQf!tW%c!~O+g!~O$!+&?&!'~I^8F!wY$L!1xw%!wV2!'}p-Lp!+:{,!%_@%!%^Z%1!%^Z'DkO2SDl!x+'3vp!%,+,!s[%Dk!x=1HQDl!'}KC@TQ@UO2SDm!y/+W!+/$3IQDm!'|R_i!'|R/!'~T$!y,%c!%/%%a!y,,!++$,!u[$O9SDn!y0+i!y0,!sO5!y0>j!y0Q!$&s%g!y0+k!w&$@aO2SDoO!'{Hi@R!+63$!wA'Q!+6B'!wA'L!yb$|Q@!#ET$!'y`[1l!'y`/!'za$!wI$!ya%!'k@&!'xX$!wZ%k!wZ,!'j^,!w@$!}a-l!wW,!sL5!wW>m!wWB:9Q!'|M%!'xA|1k!'xA/!+#P$!zW%j!u{&i!u{,!uP-p+01d!'w4+1k!u{,!sL5!u{>l!'w4A!zT2l!tW%i!zT+!4F<$!+$X&!'wWkj!'wW/!+7u,@ZO1Q!+76B!si+!+76G!2=51k!'vH>!+6`C!'uu7!#3D$!#47+!#3D@!'uu7j!'uu>!~n<!v`,j!v`,`!yo&^!yo%SDp!'tn4hfQfMQDp!tq2p+01aO9SDqQDq!t|&!'tn6ifUO2SDr!'tn$DsQ!'tnFi!xA&!yr+j!yr%^O2O3SDt!t,%Q1VQDpO2SDuQ1AQD!%is$SDvO2SDwO2SDxO2SDyO2SDzO2SD{O!'tn&Dq!'tn'D{!'tn3^O2SD|!'tn,aO!$\]0??!vw%!$1;+SD}!$\O/@i!$\D3D~!$\D5@!22+0129SE0!%0]4fQO2SE1Q1~Q8U!tY/fS!tX4E!00X/f!4dj4E!00U5f!4di4E4!v-'dO2SE!-BB,@r!v-+@p!tL36!u~1l!tM57!tM0@!28J2E8!->>+nO2SE9!tH+p!+0Z&!'Z&0!%GJ3SE:!%2@12!/Dw3SE;!%2@721!v$5!29x+QA8QA!+tQ$E=!$bz/9D!#Aa'25!#Aa%O2O!$c-3!%z%$!&U/&6!#BB/!0cL$!#Zd'!uI1>!$cH2AA!s_,7!#B{&E!s'$!-D$4E!-D$6E!-D$4EB!|k'@f]O2SECQ1Ef]Q2=O2SEDQ2>fMQ9@QB!sN$ECQ2AQ9;fU!s:$!$`a,3vQBhQBNO2SEEO2SEFQ1EQEE!v#,AM!sE$!vj%G!tA&bO2SEHfm!sl,!%~+$=!vN&@!vN1@!vN-SEI!$d]%!sY%!&>k&!3L002!3L0'EJO2!w]3=!sZ0EJ!t$'K!uO,!#69$BjO1QBkO2SELO2SEM!uT$!#Gq&B!'wQ$E!2;`&fO2SEOfv!si0!tt%!'so&D!#@{+!ty+!/5Y&!#7D%EP!$e4+AT!sR%A!&9g%!tE$!'sk$SE!$lC,BmO2SERQ1EQBmQB!|^$!-6<%fjO2SETp+01D!sT&A^O2SEUQ1EQAaQA!wS$V!ss+p+02GO2SEW!'eS%!0:k+2!-B%$EXQ3Xp!&E4$!sX'IO2SEY!sX&JQ9_O2SEZ!s{0JO2SE[!sI+1HO2SE\Q2{p+02@!sN,!w0$]!sN&!2MY%E^!%GD;fw!%8-0Yf0fK!#;V%:SE_!'g#,!4>M$!s=$`Q1~fV!'g#/Ea!'g#5!+%w&!sG$b!'MC'!%3G&!&='$UO2SEc!s8,f}f!+zU$p!#PR%2=!&p{;!&NhE!$B,'!&Nn~!&NnH!$By~!$By~!$By%!s+$!,mV&D|QD}QD~Q!#<y1E1QE2QE3QE4QE5QE6QE7QE8QE9QE:QE;QE<QE=QE>QEAQE!#5w&EDQ2?!#635?!#63-EFQEGQASfmQEIQ!#3v$EMQENQ1Eff!%4Y$vQEPQ!~;%ERQESQ1Efj!%5E'DQEUQ!}d%EWQEXQ1Efn!sD'2;QEYQ!},%E[QE\Q2|!|k%E]Q!|Q:Efw!%5y0E_QE`QEaQEbQB@QBAf0Q!{C2L!{C~!{C~!{C~!{C~!{CX!'^V'Dz!'^V+!{Wt9;!{W5EH!{W5EO!{W5ET!{P53X!{I8!#8p$!{B4!#8L$!&Km%!{I?!sN${!{I;!#7x%!{I/p+01B!'t7$!#7i~!#7i~!#7i~!#7i~!#7i~!#7iE9<!{85AR!{85!#7U$IQ1JfbO2O2!#7w7j!sH&f!sH$!#7~6!%8;%f!2Z=$!#8,9rQ2r!#8,91EfvQ3_!{iEEf!0#Y%f!%TY$!{p8EQBF!{p2Q3e!{s%P!{s38!{s~!{s~!{s~!{s~!{sG!#8A$DsQDy!s/$rQ8e!|/u1Ap+026fbO2!|85!sC%:ffO2!|A6!sC$>fj!|<8!sC$Bfn!|78!sC$Ffr!|2;!sF$J!#8Y&!#8w5p+02Nfz!#8yEp+02Sp!%nk$!|47!'JSd!2$0,!'WIl:1Q!'V\KEcQBI!#;30Fp+02Yfm!~C3!'J4:!#;8~!#;8~!#;8~!#;8~!#;8}1Afb!%#d%!~/7ff!sC'!~/6fj!sC'!~/6fn!sC'!~/6fr!sC&!~/:fv!sF,!~/7fz!sF-!~/C1!3\?&!#;=8JQBK!#;=%!~]$Y!{x$O2!|1-!$z^&F!|1~!|1~!|1~!|1~!|1Z!'Re'Dx!|<wQ1jfZ!|:9Q1jf^!|89Q1jfb!|69Q1jff!|49Q1jfj!|2<Q1jfn!|0<Q1j!#;w%!#M2Bj!#_$/!|%0LQBM!#UU4ip!#M/~!#M/~!#M/~!#M/~!#M/S8]QDtQDw!{hv!$%g$!'6R&bO2fZO!'Et66!z;%3!#x+&!+f`$QE?O2O3!|M6!s~1fO2f^!s~8:!s~%7!s~+;!#lh0;!#lh'd!t8$!}D5!t81jO2fb!t88>!|k&!t8+?!t81?!t8+e!t8$!~;5!t81nO2ff!t8%:=!sm,!0<8'Ef!sm$!~g5!sm'3~fj!tx8F!tx%!/Df'!+aJ$QA\O!'MW%!#3E4!sz'45!5a9$!sz4J!sz%!/>:'!+]7$QAi!sz&!#3{5!ue1zO2fr!t%8N!t%%!$h,'!+Ym$Q:k!t%'!#4`>!t3'6Dfw!t+8S!t+%!,r_'!+W[$!w6,!/s/'EgO!'M,-!#I\0!#H&+!s%/!'L|;@O!0j;-!'Lg/!'L8m!1yd':FQ!'KVO!&Gh@]Q2WQ:F!srJ!'K\D!'JnD!'J1,!'Ep~!'Ep?6!y&$5y!'ET+1AQ;lQ1L!'}X$O2Q!&Hp$!s[$!-w+$3Q!'DDuEcQ!'DD'!'Uz'Eh!s8/Bp!#Nk'2Vp+02Y!%sU&ep!$\}&!#=$+0p+02=p+02M!|}%!&y`:!#=7~!#=7~!#=7~!#=7~!#=70uQDv!#Eyx!'6T,7!$7n'9G!$#3$E?!$#P&i!#FF:!sf-;O!$BU/!+y:';!$$X+Ed!sw'j!#F|:!sw-?!sw2<!#<K-!sw&!'&Y%SEk!#GZ:!sw-C!sw2!4F#%!1uj$!sw&f!sw'l!#H8:!sw-!/[u+A!,x\%A\!sf'm!#H]=!si-!%,R+AhO1Q!+qj%E!#H}>!sd-!-6E+Ar!tO%:!$FX%SEo!#IJG!ss-!-0y+A!&F1%Eg!ss'p!#]{;Q!#;B:BxQCiO3SEq!#;#+!':+C!&^^D!#:?@C!%d^+?^Q:d!#;>'SEr!#9aC!&_`p!'6V~!'6V,!#:%'5!4:B$SEsQ!&[v+!'5fn!#uO1!'Cd-QEh!$4w&tO1QBuO2SEt!yn&ZO1fE!#9s:9p!#9x~!#9x~!#9x~!#9x~!#9xS!#9ovE!'3t%!#9K6Ej!sB%!#8n6Ek!sB%!#896E!'4T%!#7\6Em!'3X'!#786En!'39'!#6q6Eo!sE+!#6M@Ep!'3X0!#JHF!#5v,!&mxf!#5>~!#5>8!'-=~!'-=2C<Q!#56/>!#H2w!$BS$WO2!#5G?!#57/D!#5791^!#572!',8:!#g-~!#g-~!#g-~!#g-~!#g-,!'+^J!tR&!%uR2!'+^10!'+^~!'+^~`!{&+OQDbQDaQ!%67:O!'+`~!'+`c!sL$!'+Z%f~f}Q!4rL$!&;O/<7O!'+VQCIO1QC?QCI!&QT]!$M^&DLO!&$R$L!'$r&!&Qd4!$P0'!$_P&!-oy+6fO1Q!-oq%E!1gC%Eu!sq'!&R;3!tE,!7-X$QDY!sR'!&RS4!sR+\!sR&\!'+5,!&Rc>!t~4!'c^+=DO1Q>a!t~%v!t~&v!''e2!&S:&!#8I8!'^w'!s/+!'&~2!&}&YQCFf0QCh!#8F%>q!#8F&!&ZA,B!s5&QCjQDe!uV&[O1fCfD!&N4%^fy!#Ya$N!|P$!1<R5!&'BE!&N6A!&'H~!&'HsO!2li%3!t-$!&ua$i331bn2002133!t-%2!}&$!s'$!s^$1i342b!s2$34!$w:P!#4w&!1|q%g01DS!1|sf353NZ'!u<$5!u<%61ri371nn1!u@$136!u@%12t11137!u4%!s+$6!u:`Q3DQ4GQ1!6+Q<Q1`fuftQ4EQ4F!63c+O9Q!5t6$O2SEwO1!1~U$!16U%EwO2QEw!1|D1ExQ!']h%MQEx!#X{+N!s4$!#Ui$4!-8i%O1O2!sy%!sm0!5xF,t!&O3%!t^+!$s29fu!$z]Lfu!#mA&!5vm%!2$e&!&}qS82R!&}8$8!#8v%!6TU1fhO9SEyQ!62T&!2-05!}u:!#ey$!6Q0$jO2f3O!xpR!6n~%qQEyO!6nj%o!vj&!ti+!vj;p!&RtHQ!6hk$!uR&!#oX$fqO!$d''!voT!uq$mi392V2!{\$9i3:2NZ!w%$:i3;3E!,A/$3;!#45A8i3<4E24!#3;$<!sTE=3E3!tW$3=!#@xBi3>3E64!sS$>!sSE?3E!,CA$3?!sS?212:i3@!v,&3@!s+$9!u/EA2V!zA%A!tYEB2O!sR%B!sRC!',G$!7\/3IO!7\/<!,WG&!sB%2!sd6J!sd>J!sd/Q!7Vb$!sd1L!sd>M!sd1!7g7XRQ1`!7Tm2f!-i'%`f3fP!|M&!s?0!|M7Q!#49MQO2f!+Jy$f!'~t%y!|HVfBf0O1O2i3C3I!z+&Ci3D3I!zf&!#=MB!x_$!'QA,!#<=/!sF,!yE+!sF4i3E5Hbits!t=$E!{PB8i3F3BUD!sS$Fi3G2Hi!s2$Gi3H2Hh!s2$Hi3I2Bb!s2$Ii3J2HB!s2$J!t@$5i3K2TM!s8$Ki3L1m!s1$Li3M2o!s[%Mi3N2fr!s2$Ni3O2op!s2$Oi3P1d!s1$Pi3Q1l!s1$Q!s+$3i3R1!tN%Ri3S1o!s1$Si3T1!tp%Ti3U4here!s4$Uo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Definition TPOST (i o b c : Z) (r : fstep) : Prop :=
    let f' := fsf r in
    FB f' /\ obytes NO (f_ob f') /\ o <= f_out f' <= NO /\ i <= f_in f' <= NI
    /\ 8 * f_in f' - f_bits f' >= 8 * i - b + c
    /\ match r with FCont _ => o + 1 <= f_out f' | FBreak _ md _ => md = BAD \/ md = TYPE end.

  Lemma TPOST_w : forall i o b c i' b' c' r, TPOST i' o b' c' r -> i <= i' -> 8 * i' - b' + c' >= 8 * i - b + c -> TPOST i o b c r.
  Proof.
    intros i o b c i' b' c' r (A & B & C & D & E & F) H1 H2. unfold TPOST.
    split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [lia|]. split; [lia | exact F].
  Qed.

  (* [comment removed for export] *)
  Ltac run_cpn OB OB' side :=
    match goal with |- context [cpn x ?k ?F] =>
      let G := fresh "G" in let CF := fresh "cf" in
      let ci := fresh "ci" in let co := fresh "co" in let ch := fresh "ch" in let cb := fresh "cb" in let cl := fresh "cl" in
      let cd := fresh "cd" in let cop := fresh "cop" in let cfr := fresh "cfr" in let cob := fresh "ob" in
      pose proof (cpn_obytes x NO k F Xwinb OB ltac:(rewrite ?Z2Nat.id by lia; first [assumption | (unfold src_ok; fred; side; lia)])) as OB';
      pose proof (cpn_fields x k F) as G; fred in G;
      set (CF := cpn x k F) in *; clearbody CF;
      destruct CF as [ci co ch cb cl cd cop cfr cob]; fred in G; fred in OB'; fred;
      destruct G as (-> & -> & -> & -> & -> & -> & -> & -> & ?Elen); rewrite ?Z2Nat.id in * by lia
    end.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma place_spec : forall i1 o h1 b1 l d1 opw fr ob,
    obytes NO ob -> 0 <= o -> 1 <= l <= 258 -> o + l <= NO -> 1 <= opw <= x_whave x -> d1 = o + opw ->
    let f := mkF i1 o h1 b1 l d1 opw fr ob in
    placeG x NO f = true /\
    exists o2 l2 op2 fr2 ob2, place x f = mkF i1 o2 h1 b1 l2 d1 op2 fr2 ob2
      /\ obytes NO ob2 /\ 0 <= l2 < 2 ^ 32 /\ o2 + l2 = o + l /\ o <= o2
      /\ cps_ok x NO (mkF i1 o2 h1 b1 l2 d1 op2 fr2 ob2) (Z.to_nat l2)
      /\ src_ok x NO (mkF i1 o2 h1 b1 l2 d1 op2 fr2 ob2) l2.
  Proof.
    intros i1 o h1 b1 l d1 opw fr ob OB Ho Hl Hol Hopw Hd. cbv zeta.
    assert (WS : x_wsize x <> 0) by lia. pose proof (Xwlen WS) as WL.
    unfold placeG, place. fred.
    destruct (Z.eqb_spec (x_wnext x) 0) as [W0|W0]; bsimp.
    - destruct (Z.ltb_spec opw l) as [L1|L1].
      + rewrite (wrap32_id (l - opw)) by lia. split.
        { apply copy_opG_ok; [fred; lia|]. fred. apply cps_ok_intro; fred; [lia | rewrite Z2Nat.id by lia; lia | exact I]. }
        match goal with |- context [copy_op x ?F] => rewrite (copy_op_eq x F) by (fred; lia) end. fred.
        run_cpn OB OB0 ltac:(rewrite WL).
        do 5 eexists. split; [reflexivity|]. split; [exact OB0|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
        * apply cps_ok_intro; fred; lia.
        * unfold src_ok; fred. lia.
      + split; [reflexivity|].
        do 5 eexists. split; [reflexivity|]. split; [exact OB|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
        * apply cps_ok_intro; fred; [lia | lia | exact I].
        * unfold src_ok; fred. rewrite WL. lia.
    - destruct (Z.ltb_spec (x_wnext x) opw) as [L2|L2].
      + rewrite (wrap32_id (opw - x_wnext x)) by lia.
        destruct (Z.ltb_spec (opw - x_wnext x) l) as [L3|L3].
        * rewrite (wrap32_id (l - (opw - x_wnext x))) by lia.
          match goal with |- context [copy_op x ?F] => rewrite (copy_op_eq x F) by (fred; lia) end. fred.
          assert (CP1 : cps_ok x NO (mkF i1 o h1 b1 (l - (opw - x_wnext x)) d1 (opw - x_wnext x) (FWin (x_wsize x + x_wnext x - opw)) ob) (Z.to_nat (opw - x_wnext x))).
          { apply cps_ok_intro; fred; [lia | rewrite Z2Nat.id by lia; lia | exact I]. }
          run_cpn OB OB0 ltac:(rewrite WL).
          destruct (Z.ltb_spec (x_wnext x) (l - (opw - x_wnext x))) as [L4|L4].
          -- rewrite (wrap32_id (l - (opw - x_wnext x) - x_wnext x)) by lia. split.
             { apply andb_true_intro; split; [apply copy_opG_ok; [fred; lia | fred; exact CP1] |].
               apply copy_opG_ok; [fred; lia|]. fred. apply cps_ok_intro; fred; [lia | rewrite Z2Nat.id by lia; lia | exact I]. }
             match goal with |- context [copy_op x ?F] => rewrite (copy_op_eq x F) by (fred; lia) end. fred.
             run_cpn OB0 OB1 ltac:(rewrite WL).
             do 5 eexists. split; [reflexivity|]. split; [exact OB1|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
             ++ apply cps_ok_intro; fred; lia.
             ++ unfold src_ok; fred. lia.
          -- split.
             { apply andb_true_intro; split; [apply copy_opG_ok; [fred; lia | fred; exact CP1] | reflexivity]. }
             do 5 eexists. split; [reflexivity|]. split; [exact OB0|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
             ++ apply cps_ok_intro; fred; [lia | lia | exact I].
             ++ unfold src_ok; fred. rewrite WL. lia.
        * split; [reflexivity|].
          do 5 eexists. split; [reflexivity|]. split; [exact OB|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
          -- apply cps_ok_intro; fred; [lia | lia | exact I].
          -- unfold src_ok; fred. rewrite WL. lia.
      + destruct (Z.ltb_spec opw l) as [L5|L5].
        * rewrite (wrap32_id (l - opw)) by lia. split.
          { apply copy_opG_ok; [fred; lia|]. fred. apply cps_ok_intro; fred; [lia | rewrite Z2Nat.id by lia; lia | exact I]. }
          match goal with |- context [copy_op x ?F] => rewrite (copy_op_eq x F) by (fred; lia) end. fred.
          run_cpn OB OB0 ltac:(rewrite WL).
          do 5 eexists. split; [reflexivity|]. split; [exact OB0|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
          -- apply cps_ok_intro; fred; lia.
          -- unfold src_ok; fred. lia.
        * split; [reflexivity|].
          do 5 eexists. split; [reflexivity|]. split; [exact OB|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
          -- apply cps_ok_intro; fred; [lia | lia | exact I].
          -- unfold src_ok; fred. rewrite WL. lia.
  Qed.

  Ltac tpost OB :=
    unfold TPOST, FB; fred; split; [lia|]; split; [exact OB|]; split; [lia|]; split; [lia|]; split; [lia|];
    first [exact I | left; reflexivity | right; reflexivity | lia].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma dodist_term : forall k here i o h b l d op fr ob m,
    term_ok DISTS m here = true -> code_bits here <= b ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> obytes NO ob -> 0 <= i <= NI -> 8 * (NI - i) + b - code_bits here >= 13 ->
    0 <= o -> 3 <= l <= 258 -> o + l <= NO ->
    let f := mkF i o h b l d op fr ob in
    dodistG x s NO (S k) here f = true /\ TPOST i o b (code_bits here) (dodist (S k) x s here f).
  Proof.
    intros k here i o h b l d op fr ob m TM HB Bb Hh OB Hi BUD Ho Hl Hol. cbv zeta.
    rewrite dodist_S, dodistG_S.
    pose proof (term_ok_DISTS _ _ TM) as (Hbits & CL).
    destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [I16|O16]; bsimp.
    - (* [comment removed for export] *)
      destruct CL as [(O1 & _) | (I64 & _ & _)]; [exfalso; destruct (op_base_tests (code_op here) ltac:(lia)) as (E16 & _); lia|].
      destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [?|_]; [lia|]. bsimp.
      destruct (fdrop_eq i o h b l d op fr ob (code_bits here) ltac:(lia) ltac:(lia) Hh) as [-> R1].
      split; [reflexivity|]. tpost OB.
    - (* [comment removed for export] *)
      destruct (dist_pre_spec here i o h b l d op fr ob m TM O16 HB Bb Hh Hi BUD) as (i1 & h1 & b1 & d1 & EP & B1 & H1 & I1 & E1 & D1).
      rewrite EP. cbv zeta. fred. rewrite Xbeg, Z.sub_0_r. rewrite (wrap32_id o) by lia.
      destruct (Z.ltb_spec o d1) as [LT|GE].
      + rewrite (wrap32_id (d1 - o)) by lia.
        destruct (Z.ltb_spec (x_whave x) (d1 - o)) as [FAR|NEAR]; bsimp.
        * destruct (Z.eqb_spec (x_sane x) 0) as [?|_]; [contradiction|]. bsimp.
          split; [reflexivity|]. tpost OB.
        * destruct (place_spec i1 o h1 b1 l d1 (d1 - o) fr ob OB Ho ltac:(lia) Hol ltac:(lia) ltac:(lia))
            as (PG & o2 & l2 & op2 & fr2 & ob2 & EPl & OB2 & L2 & SUM & LE & CPS & SRC).
          rewrite PG, EPl.
          destruct (copy_w3_tailG x NO (mkF i1 o2 h1 b1 l2 d1 op2 fr2 ob2) ltac:(fred; lia) ltac:(fred; exact CPS)) as [G1 G2].
          rewrite G1, G2. split; [reflexivity|].
          rewrite (copy_w3_tail x (mkF i1 o2 h1 b1 l2 d1 op2 fr2 ob2)) by (fred; lia). fred.
          run_cpn OB2 OB3 ltac:(idtac).
          pose proof (Z.mod_pos_bound l2 3 ltac:(lia)). tpost OB3.
      + destruct (copy_d3_tailG x NO (mkF i1 o h1 b1 l d1 op (FOut (o - d1)) ob) ltac:(fred; lia)
                    ltac:(apply cps_ok_intro; fred; [lia | rewrite Z2Nat.id by lia; lia | lia])) as [G1 G2].
        rewrite G1, G2. split; [reflexivity|].
        rewrite (copy_d3_tail x (mkF i1 o h1 b1 l d1 op (FOut (o - d1)) ob)) by (fred; lia). fred.
        run_cpn OB OB3 ltac:(idtac).
        pose proof (Z.mod_pos_bound l 3 ltac:(lia)). tpost OB3.
  Qed.

  Lemma dodist_root : forall i o h b l d op fr ob,
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 15 <= b -> obytes NO ob -> 0 <= i <= NI -> 8 * (NI - i) + b >= 28 ->
    0 <= o -> 3 <= l <= 258 -> o + l <= NO ->
    let here := code_at s (is_distcode s) (Z.land h (x_dmask x)) in
    let f := mkF i o h b l d op fr ob in
    dodistG x s NO 4 here f = true /\ TPOST i o b 1 (dodist 4 x s here f).
  Proof.
    intros i o h b l d op fr ob Bb Hh B15 OB Hi BUD Ho Hl Hol. cbv zeta. rewrite Xdmask.
    destruct (tab_ok_root _ _ _ _ TD) as (RR0 & _ & _).
    pose proof (ones_index h (is_distbits s) ltac:(lia)) as IX.
    pose proof (tab_root_entry DISTS _ _ _ _ TD IX) as RT. cbv beta in RT.
    set (here := code_at s (is_distcode s) (Z.land h (Z.ones (is_distbits s)))) in *.
    destruct RT as (RB & RR & RE & [[NL TM] | (OP & BR & VR & XR & SUB)]).
    - destruct (dodist_term 3 here i o h b l d op fr ob _ TM ltac:(lia) Bb Hh OB Hi ltac:(lia) Ho Hl Hol) as [G P].
      split; [exact G | eapply TPOST_w; [exact P | lia | lia]].
    - rewrite dodist_S, dodistG_S.
      destruct (op_link_tests (code_op here) ltac:(lia)) as (E16 & E64 & E240 & NZ). rewrite E16, E64. bsimp.
      destruct (fdrop_eq i o h b l d op fr ob (code_bits here) ltac:(lia) ltac:(lia) Hh) as [-> R1]. fred.
      pose proof (zmask_index (Z.shiftr h (code_bits here)) (code_op here) ltac:(lia)) as JX.
      destruct (SUB _ JX) as [NL2 TM2]. pose proof (term_ok_DISTS _ _ TM2) as (HB2 & _).
      set (here2 := code_at s (is_distcode s) (code_val here + Z.land (Z.shiftr h (code_bits here)) (zmask (code_op here)))) in *.
      destruct (dodist_term 2 here2 i o (Z.shiftr h (code_bits here)) (b - code_bits here) l d op fr ob _ TM2
                 ltac:(lia) ltac:(lia) R1 OB Hi ltac:(lia) Ho Hl Hol) as [G P].
      split; [exact G | eapply TPOST_w; [exact P | lia | lia]].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma dolen_term : forall k here i o h b l d op fr ob m,
    term_ok LENS m here = true -> code_bits here <= b ->
    0 <= b < 64 -> 0 <= h < 2 ^ b -> obytes NO ob -> 0 <= i <= NI -> 8 * (NI - i) + b - code_bits here >= 33 ->
    0 <= o -> o + 258 <= NO ->
    let f := mkF i o h b l d op fr ob in
    dolenG x s NO (S k) here f = true /\ TPOST i o b (code_bits here) (dolen (S k) x s here f).
  Proof.
    intros k here i o h b l d op fr ob m TM HB Bb Hh OB Hi BUD Ho Hol. cbv zeta.
    rewrite dolen_S, dolenG_S.
    pose proof (term_ok_LENS _ _ TM) as (Hbits & CL).
    destruct (fdrop_eq i o h b l d op fr ob (code_bits here) ltac:(lia) ltac:(lia) Hh) as [EF R1]. rewrite EF.
    destruct (Z.eqb_spec (code_op here) 0) as [O0|O0]; bsimp.
    - (* [comment removed for export] *)
      cbv zeta. fred. pose proof (wrap8_range (code_val here)) as W8.
      split; [apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia|].
      pose proof (obytes_set NO ob o (wrap8 (code_val here)) OB W8) as OB1. tpost OB1.
    - destruct CL as [(O0' & _) | [(O1 & V1 & V2 & O2) | (I64 & I16)]]; [lia| |].
      + (* [comment removed for export] *)
        destruct (op_base_tests (code_op here) ltac:(lia)) as (E16 & E64 & E32 & E240 & E15 & NZ).
        destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [?|O16]; [lia|]. bsimp.
        destruct (len_pre_spec here i o h b l d op fr ob m TM O16 HB Bb Hh Hi BUD) as (i1 & h1 & b1 & l1 & EP & B1 & H1 & I1 & B15 & E1 & L1).
        rewrite EP. cbv zeta. fred.
        destruct (dodist_root i1 o h1 b1 l1 d op fr ob B1 H1 B15 OB ltac:(lia) ltac:(lia) Ho L1 ltac:(lia)) as [G P].
        split; [exact G | eapply TPOST_w; [exact P | lia | lia]].
      + (* [comment removed for export] *)
        destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [_|?]; [| contradiction]. bsimp.
        destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [?|_]; [lia|]. bsimp. cbv zeta.
        split; [reflexivity|].
        destruct (Z.eqb_spec (Z.land (code_op here) 32) 0); bsimp; tpost OB.
  Qed.

  Lemma dolen_root : forall i o h b l d op fr ob,
    0 <= b < 64 -> 0 <= h < 2 ^ b -> 15 <= b -> obytes NO ob -> 0 <= i <= NI -> 8 * (NI - i) + b >= 48 ->
    0 <= o -> o + 258 <= NO ->
    let here := code_at s (is_lencode s) (Z.land h (x_lmask x)) in
    let f := mkF i o h b l d op fr ob in
    dolenG x s NO 4 here f = true /\ TPOST i o b (lcons s h) (dolen 4 x s here f) /\ 1 <= lcons s h.
  Proof.
    intros i o h b l d op fr ob Bb Hh B15 OB Hi BUD Ho Hol. cbv zeta. rewrite Xlmask. unfold lcons.
    destruct (tab_ok_root _ _ _ _ TL) as (RR0 & _ & _).
    pose proof (ones_index h (is_lenbits s) ltac:(lia)) as IX.
    pose proof (tab_root_entry LENS _ _ _ _ TL IX) as RT. cbv beta in RT.
    set (here := code_at s (is_lencode s) (Z.land h (Z.ones (is_lenbits s)))) in *.
    destruct RT as (RB & RR & RE & [[NL TM] | (OP & BR & VR & XR & SUB)]).
    - rewrite NL. destruct (dolen_term 3 here i o h b l d op fr ob _ TM ltac:(lia) Bb Hh OB Hi ltac:(lia) Ho Hol) as [G P].
      split; [exact G|]. split; [exact P | lia].
    - replace (is_linkop (code_op here)) with true by (symmetry; apply is_linkop_true; lia).
      rewrite dolen_S, dolenG_S.
      destruct (op_link_tests (code_op here) ltac:(lia)) as (E16 & E64 & E240 & NZ).
      destruct (Z.eqb_spec (code_op here) 0); [lia|]. rewrite E16, E64. bsimp.
      destruct (fdrop_eq i o h b l d op fr ob (code_bits here) ltac:(lia) ltac:(lia) Hh) as [-> R1]. cbv zeta. fred.
      pose proof (zmask_index (Z.shiftr h (code_bits here)) (code_op here) ltac:(lia)) as JX.
      destruct (SUB _ JX) as [NL2 TM2]. pose proof (term_ok_LENS _ _ TM2) as (HB2 & _).
      set (here2 := code_at s (is_lencode s) (code_val here + Z.land (Z.shiftr h (code_bits here)) (zmask (code_op here)))) in *.
      destruct (dolen_term 2 here2 i o (Z.shiftr h (code_bits here)) (b - code_bits here) l d op fr ob _ TM2
                 ltac:(lia) ltac:(lia) R1 OB Hi ltac:(lia) Ho Hol) as [G P].
      split; [exact G|]. split; [eapply TPOST_w; [exact P | lia | lia] | lia].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Theorem trip_spec : forall i o h b l d op fr ob,
    0 <= b < 64 -> 0 <= h < 2 ^ b -> obytes NO ob -> 0 <= i -> i + 6 <= NI -> 0 <= o -> o + 258 <= NO ->
    let f := mkF i o h b l d op fr ob in
    exists h1, 0 <= h1 /\ h1 mod 2 ^ b = h /\ 1 <= lcons s h1 /\
      fast_tripG x s NO f = true /\ TPOST i o b (lcons s h1) (fast_trip x s f).
  Proof.
    intros i o h b l d op fr ob Bb Hh OB Hi0 Hi6 Ho Hol. cbv zeta. unfold fast_trip, fast_tripG.
    destruct (fpull2_if_spec i o h b l d op fr ob Bb Hh ltac:(lia) ltac:(lia)) as (i1 & h1 & b1 & -> & B1 & H1 & I1 & B15 & E1 & M1 & _).
    cbv zeta. fred.
    destruct (dolen_root i1 o h1 b1 l d op fr ob B1 H1 B15 OB ltac:(lia) ltac:(lia) Ho Hol) as (G & P & L1).
    exists h1. split; [lia|]. split; [exact M1|]. split; [exact L1|]. split; [exact G|]. eapply TPOST_w; [exact P | lia | lia].
  Qed.
End Trip.

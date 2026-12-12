(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 5, part 2 of 2): deflateSetDictionary keeps the
   new pair ZdHzNewU.HZ14. The twin of the HZ part of                                  , which keeps the old HZ.
   - the two error returns: only the stream is stored: the frame;
   - the run: part 1's HCV m, carried here through setdict's two insert loops (sdi_hcv, sdo_hcv) and its pieces
     (sd_pre, sd_cut: CLEAR_HASH leaves the empty set), for m = 1 (level 0 with one slide pending) and for m = 0
     (a level <> 0, where the entry clause is the intersection of PH's set and DRELh's; level 0 with no slide
     pending). SECOND EDITION (      ): the third bound `Ins p -> p + MIN_MATCH <= strstart + lookahead` rides in
     HCV; setdict's own loop inserts strstart .. strstart + lookahead - 3, each with its three bytes inside the data;
   - the SHARP BOUND of the result is free: setdict ends with `strstart += lookahead; insert = lookahead`, so
     strstart - insert of the result is the loop's strstart, and hc_inv bounds its set by that (sd_fin_hz14);
   - the result has lookahead = 0: FWQ14; matches is not written: HZ14's third conjunct is the entry's.
   Closing lemma: [setdict_hz14], from DREL, HZ14, strstart <= high_water and the shape SDS that the old row takes.
   A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3 ZdDeqDictU4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U ZdHzSwitchU ZdHzDictU1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdHzDictU2 () := KReplay.lz_vm "##a#I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tR,4Init9Datatypes4list00C!tT[2DU2Zd;ZdDeqDictU15DRELxI!swl43SDS!tpd:ZdHz!to%3HCV!ufm29!uf$_eqs!w'25Logic3and!wF4!sA%2eq!uN^!xn@>ds_window_size!t3y<ds_lookahead!t1y;ds_strstart!t0y9ds_!vC%!}@y5cstrm!xV{7!v>%m!v:}inse!wB{8ds_level!t,y=ds_high_waterC!#5Y:3fst!#5v<bool!#6>>prod00C56Stdlib6ZArith6BinInt1Z3leb!uTl6ZIface7zlengthK!tcA1!tc=eqbK!#:4>1!wWy:set!yg~te?set_block_!#39}<set!#4Dt9!t1&Lz:clear_hash!yQs6zskipn!y0=subC!#:J68eq_ind_r!#5|k=!uf&DeqLz23HCF!|U>2le!zo@2!sD=8positive!sKI3!v:=mul!~%tarr_len!#:z}indow!uK=ad!#=Q\!#AC$6ZdDeqU6dcell!#A;82ex!#5z>pow!#=s~mask!#<m|prev!#3nyds!~c$!#CI~!t1'!vB~ds_!#DO_!#J04@!#HA$!#5}+K!#LM@2I4!z9&9micromega:ZM!s1';!zN%!tb$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#5]?3!t6K2!vP<3nat!sEC1!vBN1!wbB!sr76VarMap1t!uG8!sD,!sbA!xd7!sD,!xV75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#Do<uni!t\?4kind!u`8!t|34K!t|L1!y}>5PExpr!{BF3Op2!zN?!#<B+!xr>!ut$!sF=6option02!v}<8B!uK&C!zR@CZ!sT$Checker_soundK!#:I8q!t~?bool01!t:A=!t:0C!zD<4find!#A%=t!#?Twget!#71a!#YB,8HCV_zero!z^F5!z3E1!z3I3!t<F3!sqI5!#:5m6sd_cut".
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** setdict_inner: n inserts from str on (ZdDeqDictU3.sdi_rel's twin for the hash clause) *)
Lemma sdi_hcv : forall f m sh ws hs s1 s2 str n X, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 ->
  (exists Ins, hc_inv Ins X ws (pend_view m ws hs (ds_head s1)) (pend_view m ws ws (ds_prev s1)) hs
               /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
               /\ prev_agree Ins X ws (ds_prev s1) (ds_prev s2)) ->
  0 <= str -> str <= X -> 1 <= n -> Z.of_nat f = n ->
  str + n + 2 <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1) -> str + n <= 65536 ->
  str + n + 2 <= ds_strstart s1 + ds_lookahead s1 ->
  exists Ins,
    hc_inv Ins (Z.max X (str + n)) ws (pend_view m ws hs (ds_head (fst (setdict_inner f s1 str n))))
      (pend_view m ws ws (ds_prev (fst (setdict_inner f s1 str n)))) hs
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (Z.max X (str + n)) ws (ds_prev (fst (setdict_inner f s1 str n)))
         (ds_prev (fst (setdict_inner f s2 str n))).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 str n X MS DX WG SD HC S0 SX N1 Nf Wn Wc WE.
  - exfalso. cbn in Nf. lia.
  - rewrite !sdi_step_eq.
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    assert (WG3 : WAG (hash_ins s1 str) (hash_ins s2 str)) by exact WG.
    assert (SD3 : SDI ws hs (hash_ins s1 str)) by (apply SDI_hash_ins; [exact SD | lia]).
    pose proof (sd_ws _ _ _ SD) as Bw.
    assert (Sh0 : 0 <= sh) by (destruct MS as [[_ E] | [_ E]]; lia).
    assert (Sh : ds_strstart (hash_ins s1 str) = ds_strstart s1) by reflexivity.
    assert (Lh : ds_lookahead (hash_ins s1 str) = ds_lookahead s1) by reflexivity.
    assert (Hh : ds_high_water (hash_ins s1 str) = ds_high_water s1) by reflexivity.
    assert (HC3 : exists Ins,
              hc_inv Ins (Z.max X (str + 1)) ws (pend_view m ws hs (ds_head (hash_ins s1 str)))
                (pend_view m ws ws (ds_prev (hash_ins s1 str))) hs
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart (hash_ins s1 str) + ds_lookahead (hash_ins s1 str))
              /\ prev_agree Ins (Z.max X (str + 1)) ws (ds_prev (hash_ins s1 str)) (ds_prev (hash_ins s2 str))).
    { destruct HC as (Ins & HCi & HE & PA).
      destruct (hash_ins_hcv m sh ws hs s1 s2 str Ins X (Z.max X (str + 1)) MS DX (sd_hcf _ _ _ SD) EW
                  ltac:(lia) ltac:(lia) ltac:(lia) HCi PA) as (HCi' & PA').
      exists (fun q => Ins q \/ (sh < str /\ q = str - sh)).
      split; [exact HCi' | split; [| exact PA']].
      (* the third bound: the new position has its three bytes below strstart + lookahead *)
      rewrite Sh, Lh. intros q [Iq | [_ ->]]; [exact (HE q Iq) | unfold MIN_MATCH; lia]. }
    destruct (Z.eqb_spec (n - 1) 0) as [E0 | E0]; cbn [negb].
    + cbv beta iota. cbn [fst snd]. replace (Z.max X (str + n)) with (Z.max X (str + 1)) by lia.
      rewrite Sh, Lh in HC3. exact HC3.
    + cbv beta iota.
      pose proof (IH m sh ws hs _ _ (str + 1) (n - 1) (Z.max X (str + 1)) MS DX3 WG3 SD3 HC3 ltac:(lia) ltac:(lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite Hh, Sh, Lh; lia) ltac:(lia) ltac:(rewrite Sh, Lh; lia))
        as HCr.
      replace (Z.max (Z.max X (str + 1)) (str + 1 + (n - 1))) with (Z.max X (str + n)) in HCr by lia.
      rewrite Sh, Lh in HCr. exact HCr.
Qed.

(* ===================================================================== *)
(** ** setdict_outer (ZdDeqDictU3.sdo_rel's twin for the hash clause) *)
Lemma sdo_hcv : forall f m sh ws hs s1 s2, MSH m sh ws ->
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 -> (ds_level s1 <> 0 -> m = 0) ->
  ds_strstart s1 + ds_lookahead s1 <= ds_high_water s1 ->
  HCV m s1 s2 -> HCV m (setdict_outer f s1) (setdict_outer f s2).
Proof.
  induction f as [| f IH]; intros m sh ws hs s1 s2 MS DX WG SD LM SH HV.
  - exact HV.
  - rewrite !sdo_step_eq.
    destruct (DRELx_eqs _ _ DX) as (_ & Q2 & Q3 & _). rewrite Q2, Q3. clear Q2 Q3.
    destruct (MIN_MATCH <=? ds_lookahead s1) eqn:LA; [| exact HV].
    apply Z.leb_le in LA.
    pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
    pose proof (hc_ws _ _ _ HF) as Hws. pose proof (hc_hs _ _ _ HF) as Hhs.
    set (n := ds_lookahead s1 - (MIN_MATCH - 1)) in *.
    assert (Nv : n = ds_lookahead s1 - 2) by (unfold n, MIN_MATCH; lia).
    assert (HC0 : exists Ins,
              hc_inv Ins (ds_strstart s1) ws (pend_view m ws hs (ds_head s1)) (pend_view m ws ws (ds_prev s1)) hs
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
              /\ prev_agree Ins (ds_strstart s1) ws (ds_prev s1) (ds_prev s2)).
    { destruct HV as (Ins & HCi & HE & PA). exists Ins. rewrite <- Hws, <- Hhs. exact (conj HCi (conj HE PA)). }
    unfold MIN_MATCH in LA.
    (* the inner loop's other facts, from the old row with no hash clause carried *)
    destruct (sdi_rel (Z.to_nat n) False ws hs s1 s2 (ds_strstart s1) n (ds_strstart s1) DX WG SD
                (fun q : False => False_ind _ q)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia) ltac:(lia) ltac:(lia))
      as (Er & Sr & DXi & WGi & SDi & _ & Fi & Ssi & Li & Hi & Ii).
    pose proof (sdi_hcv (Z.to_nat n) m sh ws hs s1 s2 (ds_strstart s1) n (ds_strstart s1) MS DX WG SD HC0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as HCi.
    cbv zeta in Er, Sr, DXi, WGi, SDi, Fi, Ssi, Li, Hi, Ii.
    set (i1 := setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n) in *.
    set (i2 := setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n) in *.
    rewrite Er, Sr.
    set (u1 := set_lookahead (set_strstart (fst i1) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    set (u2 := set_lookahead (set_strstart (fst i2) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    assert (DXu : DRELx u1 u2) by (apply DRELx_set_lookahead, DRELx_set_strstart; exact DXi).
    assert (HVu : HCV m u1 u2).
    { destruct HCi as (Ins & HCx & HEx & PAx). exists Ins. unfold u1, u2. pj.
      rewrite (hc_ws _ _ _ (sd_hcf _ _ _ SDi)), (hc_hs _ _ _ (sd_hcf _ _ _ SDi)). split; [| split].
      - apply (hc_inv_str_le _ _ _ _ _ _ _ HCx). lia.
      - (* strstart + lookahead is what it was: strstart + n + (MIN_MATCH - 1) *)
        intros p Ip. pose proof (HEx p Ip). unfold MIN_MATCH in *. lia.
      - apply (prev_agree_mono _ _ _ _ _ _ PAx). lia. }
    assert (WGu : WAG u1 u2).
    { unfold WAG in *. unfold u1, u2. pj. rewrite Hi, Ssi, Li in WGi.
      replace (ds_strstart s1 + n + (MIN_MATCH - 1)) with (ds_strstart s1 + ds_lookahead s1) by (unfold MIN_MATCH; lia).
      rewrite Hi. exact WGi. }
    assert (SDu : SDI ws hs u1) by (apply SDI_set_ss_la; [exact SDi | lia | unfold MIN_MATCH; lia | unfold MIN_MATCH; lia | lia]).
    assert (LMu : ds_level u1 <> 0 -> m = 0).
    { change (ds_level u1) with (ds_level (fst i1)). rewrite (sdf_level _ _ Fi). exact LM. }
    (* fill_window's other facts, from the old row: Q := (m = 0), with the clause HCB 0 that HCV 0 holds *)
    assert (HCq : m = 0 -> HCB 0 u1 u2).
    { intros E. clear - E HVu. subst m. exact (HCB_of_HCV0 _ _ HVu). }
    destruct (fw_rel (m = 0) 0 ws hs u1 u2 DXu HCq WGu SDu ltac:(lia) (fun N => conj (LMu N) eq_refl))
      as (DXf & _ & WGf & SDf & SFf & SLf).
    pose proof (fw_hcv m sh ws hs u1 u2 MS DXu WGu SDu LMu HVu) as HVf.
    assert (LMf : ds_level (fill_window u1) <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFf); exact LMu).
    exact (IH m sh ws hs _ _ MS DXf WGf SDf LMf SLf HVf).
Qed.

(* ===================================================================== *)
(** ** the pieces before the loops *)
Lemma sd_pre_hcv : forall m s1 s2 wrap d, HCV m s1 s2 -> HCV m (sd_pre s1 wrap d) (sd_pre s2 wrap d).
Proof. intros m s1 s2 wrap d HV. unfold sd_pre. cbv zeta. destruct (wrap =? 1); exact HV. Qed.

Lemma sd_cut_hcv : forall m ws hs s1 s2 wrap d, DRELx s1 s2 -> SDS ws hs s1 -> HCV m s1 s2 ->
  HCV m (fst (sd_cut s1 wrap d)) (fst (sd_cut s2 wrap d)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdHzDictU2 ()) [] "#$3Fp%1p%2p'2g0000S10Q!s%$g000NS11Q11!s4%24S12Q10O1g002TS13f3f2O2g003eS14f6f5f4O3g0056S15f8!s6+6D!sC$2!s3$7YS16g0084S17!t%%8NS18f5O1Q18f6O1O3Q16Q!sD':3S19!sD%9!sD5;VS1:!sD%:!sD5=8S1;!sD%;!sD/g00>XS1<g00@6S1=!sI%=!sg5ATS1>!sD%>!sD5C4S1?!sD%?!sD'!sA&DSS1@!sA%@!sA%O2!s$/!sm+!uj&Q18f7!t-0!ue&Q19!s?4!u`$Q1:!s?4!u[$Q1;!s?1<!uQ&Q1=!sX4!uL$Q1>!s?4!uG$Q1?!s?'!s<%!uB$Q1@!s<%!uG15f;g00F7S1A!yL$!yD+FTS1Bg00G4!s>-O2S1Cg00GTS1DQ1;f8!sR$H1S1EQ10f5O2S1F!yv$IIS1G!sa-Q1BQ11g00IiS1Hf6g00JFS1IO2S1Jg00JdS1Kg00LES1Lg00MkS1Mg00ONS1Nf8O1Q1IO2!s',f8n010!s#$2!{k%Og00PlS1P!x;%RCS1QQ1FQ1;Q1OO1O2f5O3O4Q!te0f8f5O4!sq1O3Q!v+0!u1$CQ!uh%7O1Q1FO2Q!uT6Q1JQ1KQ1LQ1MQ1N!sR%!u+17!u+3RQ!u#$Q!tz,R!tz<7!tz7O3f0!zT,!vG$8f9!zT49!zT%:!zT4!s?$:!s?4;!s?%;!s?1!zT$!s?$=!sX4>!s?%>!s?4?!s?%?!s?'!zT'!s<$@!s<%!|u:!u#$Q19f;!u-4!s?$:!s?4!u#$Q1;!s?1<!u#&Q1=!sX4!u#$Q1>!s?4!u#$Q1?!s?'!u-'!s<$@!s<%!|Z1?!yO><O1Q!|4%9O2S1S!yY;Hf:!yA$S1T!yc0!sf$!yc1<!yc3U!yc-S!yc$U!yc$9!yc6<f9!{_P;O1Q!u+=!tz1;!tz5;!tz3V!tz4V!tz<;!tz7!{_/9!v=%9f=!y>4=!y>%>!y>4!s?$;!s?1!y>$!s?$=!sX4>!s?%>!s?4?!s?%?!s?'!y>'!s<$@!s<%!{D8!td$Q1:f?!tk4!s?$;!s?1<!td&Q1=!sX4!td$Q1>!s?4!td$Q1?!s?'!tk'!s<$@!s<%!{%/C!xq>@O!{%'=O2S1W!{%=>!{%&X!y,0!sf$!y,1@!y,3Y!y,-W!y,$Y!y,$=!y,6@f=!{%P?O1Q!u+=!tz1?!tz5?!tz3Z!tz4Z!tz<?!tz7!{%/:!v=%:fA!x{4A!x{%B!x{4!s?$=!s?1!x{$!s?$>!s?4?!s?%?!s?'!x{'!s<$@!s<%!zf6!tI$Q1;fC!tP4!s?$=!s?10!tI&Q1>!s?4!tI$Q1?!s?'!tP'!s<$@!s<%!zK,G!x;>DO!zK'AO2S1[!zK=B!zK&\!xO0D!xO5D!xO3]!xO-[!xO$]!xO$A!xO6DfA!zKPCO1Q!u+=!tz1C!tz5C!tz3^!tz4^!tz<C!tz7!zK/!v}&;fE!x`4E!x`%F!x`4!s?$>!s?4?!s?%?!s?'!x`'!s<$@!s<%!x`%g00R`!tM&GO1!s0$5fK!vb>H!xr+EO2S1_!xr=F!xr&`!vv0H!vv4S1afH!vy3b!vy-_!vy$b!vy$E!vy6HfE!xuLf0Q!u&=!tx1G!xp5G!tu3c!tu4c!tu<G!tu7O3i201zpB0120fBQ14fIfHfGO3Q14fJfIfHQ15fL!wX>I!wX+FO2S1dO2S1e!w[;G!w9&f!ua0I!ua5I!ua3g!ua-d!ua$g!ua$F!ua6IfF!wXK!tx:fQ!y+7h!tR4h!tR<H!tR7O3f0g00S>S1ifTfSfR!|G$g00T[S1jg00U7S1kg00UUS1lQ!s%:g00V:S1mO1!s$3S1nO1S1ofUO2Q1jfUQ1k!si7n!s]3p!#7#$!}a%8fTO1g00V_S1q!sh'!t<$S1rfVO2O!#SH+W<S1s!s1%XTfUO1O2Q1qQ1rfW!sN%jQ1IQ1:fV!sA%!s5%9fW!s5&g00Z4Q1:fXO1Q19fX!sh-Z!#:4'!s\%>fY!sk+!s2$Q1:!s9%!sM0@fZ!sM+!s2$!su&\!#3{'ZQf[O1f9Q1if^f]f\O3Q1if_f^f]Q15fa!{V>^!{V+[O2S1tO2S1u!{V;\!{V&v!{V0^!{V5^!z&3w!z&-t!z&$w!z&$[!z&6^f[!{VK!tx:!tn1]!tn5]!tn3x!tn4x!tn<]!tn7!#9s0eO1fgO3g00[^!s9$0!x?+f0O2S1y!sR%fig00\8Q1rf0O2O3O2i211kpB0121!{$'g00\UfgO1Q1Qfi!{#$m!y<$!#:''!zp&^5f!}x%j!{8-_SS1zfiO1!s<%j!sf'fk!t--a6fk!t-%l!t->bYS1{fl!t1$mO3!yX&m!yX+j!zx%B!s%$5fr!wz7f0!ys;m!ys&|!x'0o!x'4S1}fo!x-3~!x--!tZ$lO2S20!x8$~!u#$l!x86ofl!z$I!u+;!tz1n!tz521fn!tz222!tz,!tp%22!tp<n!tp7!z&%Hfl!t2&3!w:,s!th%f0!tg0p!tg64fp!s~1!s`,!v~4!#87%d7fofnfk!{8'0g00eSS25g00f3S26g00f_S27g00gKS28!sI%h4S29!s1&]!s-%i>!yz&S2:g00i\S2;!s@%jES2<Q2<g00jdS2=O1!sM%>O3Q!sw$Q!sP$Q2<Q!sC$2S2?!s9'=O2S2@O3!}/$kCS2AO2S2BQ25Q26Q27!sg'>!s/'9!s+$:Q2?O3Q!s`%Q2AO2g00koS2CQ2!#ds$3Q12!s2$g00lOS2D!s^$D!u$%lmS2E!wt%2!s;%Q!s6'3g00mKS2FQ10f3O2O4O4f1!sE'O4g00miS2G!s5$g00nGS2Hg00nkS2I!s;'oVS2Jg0105S2KQ2Kg010US2Lg0115S2MQ!sQ&Q2JQ!sG$Q!sB%YS2N!tp$12DS2O!wx$mO2S2Pg012gS2QQ!s<&lg013NS2RQ2RQ!#<v'2S2SO4g0143S2TO7g014SS2UQ2KO1Q2H!tF7Q!t]9Q!tX$!t=+!xj+VQ2QQ2SO4Q2TO7Q!t&+!sk@P!s[$V!s[&O8O8g0155!sY,LO2S2Wg015Wf0f2g016IQ1Bg016cS2X!#5M%Bg017Cf0f2O2Q2XO3dg017o!tp$If1O3O4S2Yi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7!|R+!#8W%0f!#6n'f2f3O3S2ZQ2ZpB1000!s++125!s+$6!s+$7f0fqQ1z!~>%s!ss${fpO1O2f3f6O5i287__arith!tn$8O4Q16Q13!#6X'Nfn!#?C$!#:?$yg018NS2[f0!s~&!#B#+g018jS2\!t5%Q1NfqO1O1f1O3Q1IO3!ts%i291h!tl$9O2!t;,!tp$!tB$!t;-Q!t6'q!t6/Q!t1/r!t16!t+%Q15ft!#5</q!#5<3Q24!#6&$3!sr&!u+'!tR6t!tR<u!tR<g01:Bfw!tT0t!tT5!sE/s!sE4p-!xx'!#4V%BQ!#4$'!#3~&!#3^11Q!#3Y$2O2O4Q!#3F%!}IY!|\%!}O$!~['2S2]!}I4H!#3m9;U!tCTg01<9S2!#AO$oO2g01<\Q!tB+g01=C!sd7f4O6!#3+K!t+%I!t+$=gQ2P!#36,Q2WQ2Y!~1%!}}%!}t%!}l%!}d':4__p!~$%:!wj,!}d'!#Uz&jQ1of2O2f3O2Q2[Q1If2O2!}m@:f0Q1jfwQ1pO2fwQ1;fuO1f?fQO5!}]%f0O5i2;2Zc!tM$;i2<2_H!s2$<f1f0O2n20!#=8&12!s/&i2=1a!sg$=!#B]%}Q21O3S2_eQ2_efi!s=$fofnO3S2`eQ2`ei2>1bn0112>00020100!si$>Q15fq!#AB2!#A:523Q!#@s6a!#Bo2kO2S2bQ1;Q2aO1O2fkO3O4!#BM4!t19!|Q/m!|Q4fm!tM3!#VI,!tC&c!tC/O3efh!uXDfnfk!tqCfm!sJ%O3e!vd&1!vd/i2?3Hhl!x%$?i2@3Hhm!s3$@i2A4Hhsr!s4$Ai2B3Hhs!s3$Bi2C3Hp!s[%Ci2D3Hw!s[%Di2E4Hpow!s4$Ei2F3Hw!s[%Ff7!$%C$f3f2!y:$8i2G5hc_wsi2H6hc_powi2I!s9$mi2J5hc_pli2K5hc_hsi2L6!s/$ri2M!s9$mi2N!s/$ln30!z,&1018112G12H12I12J12K12L12M12Ni2O1H!un$Oi2P2B9!th$Pi2Q2B8!s2$Qi2R2B7!s2$Ri2S2B6!s2$Si2T2B!}1%Ti2U2B!}C%Ui2V2B!#;y$Vi2W2B!#<;$Wi2X2B!}S%Xi2Y2HF!s2$Yf9f8!v$4:i2Z6ss_hcfi2[5ss!v2$\6!s/$zi2]!s9$li2^5ss_ssi2_5ss_lai2`!s8$li2a6ss_insi2b5ss_hwi2c5ss_dc!v;0:112Z12[12\12]12^12_12`12a12b12c!v<%Q1;fFO1f1O6i2d3_H!uL%di2e2Q!up%e!~F21!~F,!sF$Oi2f3_H!uy%f!sSEg3_H!s3%g!sS+1!sS9!s+$<!sL?!#3i&9!|$1g01>NS2df6f4f3!#G^$!|H02d!w^%O!s$$ei2h2HV!t=$hi2i2SD!s2$ii2j2DX!s2$ji2k1d!s1$ki2l4wrap!s4$li2m2s!vV%mi2n2s!v%%ni2o2!|W&oi2p2!|-&pi2q1!|T%qo").
Qed.

(* ===================================================================== *)
(** ** the last setters: the pair of the result, the sharp bound for free *)

(** the fields the pair reads, after setdict's last setters *)
Lemma sd_fin_proj : forall o sv wrap,
  ds_level (sd_fin2 (sd_fin1 o) sv wrap) = ds_level o
  /\ ds_matches (sd_fin2 (sd_fin1 o) sv wrap) = ds_matches o
  /\ ds_strstart (sd_fin2 (sd_fin1 o) sv wrap) = ds_strstart o + ds_lookahead o
  /\ ds_insert (sd_fin2 (sd_fin1 o) sv wrap) = ds_lookahead o
  /\ ds_w_size (sd_fin2 (sd_fin1 o) sv wrap) = ds_w_size o
  /\ ds_hash_size (sd_fin2 (sd_fin1 o) sv wrap) = ds_hash_size o
  /\ ds_head (sd_fin2 (sd_fin1 o) sv wrap) = ds_head o
  /\ ds_prev (sd_fin2 (sd_fin1 o) sv wrap) = ds_prev o
  /\ ds_lookahead (sd_fin2 (sd_fin1 o) sv wrap) = 0.
Proof.
  intros o sv wrap.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [reflexivity | split; [reflexivity | split; reflexivity]]]]]]].
Qed.

Lemma sd_fin_hz14 : forall o1 o2 sv1 sv2 w1 w2,
  0 <= ds_lookahead o1 ->
  (ds_level o1 <> 0 -> HCV 0 o1 o2) ->
  (ds_level o1 = 0 -> ds_matches o1 = 0 -> HCV 0 o1 o2) ->
  (ds_level o1 = 0 -> ds_matches o1 = 1 -> HCV 1 o1 o2) ->
  (ds_level o1 <> 0 -> ds_matches o1 = 0) ->
  HZ14 (sd_fin2 (sd_fin1 o1) sv1 w1) (sd_fin2 (sd_fin1 o2) sv2 w2).
Proof.
  intros o1 o2 sv1 sv2 w1 w2 LA HN H0 H1 HM.
  destruct (sd_fin_proj o1 sv1 w1) as (El & Em & Es & Ei & Ew & Eh & Ehd & Epv & Elk).
  destruct (sd_fin_proj o2 sv2 w2) as (_ & _ & _ & _ & _ & _ & _ & Epv2 & _).
  set (r1 := sd_fin2 (sd_fin1 o1) sv1 w1) in *. set (r2 := sd_fin2 (sd_fin1 o2) sv2 w2) in *. clearbody r1 r2.
  split; [| split; [| split]].
  - unfold HZn. rewrite El, Em, Es, Ei, Ew, Eh, Ehd, Epv, Epv2, Elk. intros L M.
    destruct (Z.eq_dec (ds_matches o1) 0) as [M0 | M0].
    + rewrite M0. destruct (H0 L M0) as (Ins & HC & HE & PA).
      exists Ins. split; [| split; [| split]].
      * apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
      * intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
      * intros p Ip. pose proof (HE p Ip). lia.
      * apply (prev_agree_mono' _ _ _ _ _ _ PA). lia.
    + assert (M1 : ds_matches o1 = 1) by lia. rewrite M1. destruct (H1 L M1) as (Ins & HC & HE & PA).
      exists Ins. split; [| split; [| split]].
      * apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
      * intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
      * intros p Ip. pose proof (HE p Ip). lia.
      * apply (prev_agree_mono' _ _ _ _ _ _ PA). lia.
  - unfold PH. rewrite El, Es, Ei, Ew, Eh, Ehd, Epv, Elk. intros N.
    destruct (HN N) as (Ins & HC & HE & PA). rewrite !pend_view_0 in HC.
    exists Ins. split; [| split].
    + apply (hc_inv_mono _ _ _ _ _ _ _ HC). lia.
    + intros p Ip. destruct HC as (B & _). pose proof (B p Ip). lia.
    + intros p Ip. pose proof (HE p Ip). lia.
  - rewrite El, Em. exact HM.
  - intros _. exact (FWQ14_look0 r1 Elk).
Qed.

(* ===================================================================== *)
(** ** from the dictionary's cut to the result (ZdDeqDictU.sd_after_cut's twin) *)
Lemma sd_after_cut_hz14 : forall ws hs k1 k2 d w1 w2,
  DRELx k1 k2 -> SDS ws hs k1 -> ds_lookahead k1 = 0 -> ds_strstart k1 <= ds_high_water k1 ->
  (ds_level k1 <> 0 -> HCV 0 k1 k2) ->
  (ds_level k1 = 0 -> ds_matches k1 = 0 -> HCV 0 k1 k2) ->
  (ds_level k1 = 0 -> ds_matches k1 = 1 -> HCV 1 k1 k2) ->
  (ds_level k1 <> 0 -> ds_matches k1 = 0) ->
  (forall x, In x d -> 0 <= x < 256) ->
  HZ14 (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))) (ds_strm k1) w1)
       (sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))) (ds_strm k2) w2).
Proof.
  intros ws hs k1 k2 d w1 w2 DX SD L0 SH HN H0 H1 HM DB.
  pose proof (ss_ws _ _ _ SD) as Bw.
  assert (B0 : 0 <= 0 <= ws) by lia.
  (* the walk's other facts, from the old rows: Q := "no slide is pending", with the clause HCB 0 of HCV 0 *)
  set (Q := (ds_level k1 <> 0 \/ ds_matches k1 = 0) : Prop).
  assert (HC : Q -> HCB 0 k1 k2).
  { intros q. apply HCB_of_HCV0. destruct (Z.eq_dec (ds_level k1) 0) as [Lz | N]; [| exact (HN N)].
    destruct q as [N | M0]; [exfalso; exact (N Lz) | exact (H0 Lz M0)]. }
  assert (LQ : ds_level k1 <> 0 -> Q /\ 0 = 0) by (intros N; split; [left; exact N | reflexivity]).
  destruct (sd_load_rel Q 0 ws hs k1 k2 d DX HC SD L0 SH DB) as (DXl & HCl & WGl & SDl & SGl).
  assert (Gl1 : ds_level (sd_load k1 d) = ds_level k1) by reflexivity.
  assert (Gl2 : ds_matches (sd_load k1 d) = ds_matches k1) by reflexivity.
  assert (LQl : ds_level (sd_load k1 d) <> 0 -> Q /\ 0 = 0) by (rewrite Gl1; exact LQ).
  destruct (fw_rel Q 0 ws hs _ _ DXl HCl WGl SDl B0 LQl) as (DXf & HCf & WGf & SDf & SFf & SHf).
  assert (LQf : ds_level (fill_window (sd_load k1 d)) <> 0 -> Q /\ 0 = 0) by (rewrite (sdf_level _ _ SFf); exact LQl).
  destruct (sdo_rel (Z.to_nat (zlength d + 2)) Q 0 ws hs _ _ DXf HCf WGf SDf B0 LQf SHf)
    as (DXo & HCo & WGo & SDo & SFo & SHo).
  assert (SFall : sdf (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = sdf (sd_load k1 d))
    by (rewrite SFo, SFf; reflexivity).
  assert (Glv : ds_level (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = ds_level k1)
    by (rewrite (sdf_level _ _ SFall); exact Gl1).
  assert (Gmt : ds_matches (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = ds_matches k1)
    by (unfold sdf in SFall; injection SFall; intros; congruence).
  (* the clause in the view of m pending slides, through the load, fill_window and the outer loop *)
  assert (GEN : forall m sh, MSH m sh ws -> (ds_level k1 <> 0 -> m = 0) -> HCV m k1 k2 ->
                HCV m (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))
                      (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))).
  { intros m sh MS LM HV.
    assert (HVl : HCV m (sd_load k1 d) (sd_load k2 d)) by exact HV.
    assert (LMl : ds_level (sd_load k1 d) <> 0 -> m = 0) by (rewrite Gl1; exact LM).
    pose proof (fw_hcv m sh ws hs _ _ MS DXl WGl SDl LMl HVl) as HVf.
    assert (LMf : ds_level (fill_window (sd_load k1 d)) <> 0 -> m = 0) by (rewrite (sdf_level _ _ SFf); exact LMl).
    exact (sdo_hcv (Z.to_nat (zlength d + 2)) m sh ws hs _ _ MS DXf WGf SDf LMf SHf HVf). }
  assert (MS0 : MSH 0 0 ws) by (left; split; reflexivity).
  assert (MS1 : MSH 1 ws ws) by (right; split; reflexivity).
  set (o1 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) in *.
  set (o2 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d))) in *.
  clearbody o1 o2.
  apply sd_fin_hz14.
  - exact (sd_la _ _ _ SDo).
  - intros N. rewrite Glv in N. exact (GEN 0 0 MS0 (fun _ => eq_refl) (HN N)).
  - intros Lz M0. rewrite Glv in Lz. rewrite Gmt in M0. exact (GEN 0 0 MS0 (fun _ => eq_refl) (H0 Lz M0)).
  - intros Lz M1. rewrite Glv in Lz. rewrite Gmt in M1.
    exact (GEN 1 ws MS1 (fun N => False_ind _ (N Lz)) (H1 Lz M1)).
  - intros N. rewrite Glv in N. rewrite Gmt. exact (HM N).
Qed.

(* ===================================================================== *)
(** ** the row: deflateSetDictionary keeps the pair *)
Theorem setdict_hz14 : forall ds1 ds2 zc dict ws hs,
  DREL ds1 ds2 -> HZ14 ds1 ds2 -> ds_strstart ds1 <= ds_high_water ds1 ->
  (ds_lookahead ds1 = 0 -> SDS ws hs ds1) ->
  (forall x, In x dict -> 0 <= x < 256) ->
  HZ14 (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict ws hs DR (HN & HP & HM & HQ) SH SD0 DB.
  rewrite !sdm_eq. cbv zeta.
  set (cs := cstrm_of_call zc).
  assert (DX : DREL (set_strm ds1 cs) (set_strm ds2 cs)) by (apply set_strm_relh; exact DR).
  rewrite (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck (set_strm ds1 cs)) eqn:Ck.
  { cbn [fst snd]. apply (HZ14_by ds1 ds2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  pose proof (DRELx_of _ _ _ DX) as DXx.
  destruct (DRELx_eqs _ _ DXx) as (_ & El & _).
  destruct (DRELx_eqs2 _ _ DXx) as (Ew & Es & _).
  rewrite El, Ew, Es. clear El Ew Es.
  destruct (_ || _) eqn:RF.
  { cbn [fst snd]. apply (HZ14_by ds1 ds2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  apply orb_false_iff in RF. destruct RF as [_ RF]. apply negb_false_iff, Z.eqb_eq in RF.
  pose proof (SD0 RF) as SD.
  (* the entry clause in the three cases, on the states as they come *)
  assert (HVn : ds_level ds1 <> 0 -> HCV 0 ds1 ds2).
  { (* PH's set (the bounds) and DRELh's (the agreement), intersected *)
    intros N. destruct (HP N) as (I1 & HC1 & _ & HE1).
    destruct (HCB_of_DRELh 0 ds1 ds2 DR N) as (I2 & HC2 & PA2). rewrite Z.add_0_r in HC2, PA2.
    exists (fun p => I1 p /\ I2 p). rewrite !pend_view_0. split; [| split].
    - exact (hc_inv_inter' _ _ _ _ _ _ _ HC1 HC2).
    - intros p [P1 _]. exact (HE1 p P1).
    - intros p [_ P2] W. exact (PA2 p P2 W). }
  assert (HV0 : ds_level ds1 = 0 -> ds_matches ds1 = 0 -> HCV 0 ds1 ds2).
  { intros L0 M0. destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & HE & PA). rewrite M0 in HC.
    exists Ins. exact (conj HC (conj HE PA)). }
  assert (HV1 : ds_level ds1 = 0 -> ds_matches ds1 = 1 -> HCV 1 ds1 ds2).
  { intros L0 M1. destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & HE & PA). rewrite M1 in HC.
    exists Ins. exact (conj HC (conj HE PA)). }
  set (x1 := set_strm ds1 cs) in *. set (x2 := set_strm ds2 cs) in *.
  set (wrap := ds_wrap x1).
  (* the hash clause the old rows carry: offset 0 on the raw arrays, at a level <> 0 and with no slide pending *)
  set (Q := (ds_level ds1 <> 0 \/ ds_matches ds1 = 0) : Prop).
  assert (HC0 : Q -> HCB 0 x1 x2).
  { intros q. destruct (Z.eq_dec (ds_level ds1) 0) as [L0 | N]; [| exact (HCB_of_DRELh 0 x1 x2 DX N)].
    destruct q as [N | M0]; [exfalso; exact (N L0) |].
    destruct (HN L0 ltac:(lia)) as (Ins & HC & _ & _ & PA).
    rewrite M0, !pend_view_0 in HC.
    exists Ins. rewrite Z.add_0_r. exact (conj HC PA). }
  assert (SDx : SDS ws hs x1) by (apply (SDS_by ws hs ds1); [exact SD | reflexivity]).
  destruct (sd_pre_rel Q 0 ws hs x1 x2 wrap dict DXx HC0 SDx) as (DXp & HCp & SDp & SGp & Lp & Sp & Hp).
  cbv zeta in DXp, HCp, SDp, SGp, Lp, Sp, Hp.
  set (p1 := sd_pre x1 wrap dict) in *. set (p2 := sd_pre x2 wrap dict) in *.
  destruct (sd_cut_rel Q 0 ws hs p1 p2 wrap dict DXp HCp SDp ltac:(rewrite Lp; exact RF) ltac:(rewrite Sp, Hp; exact SH))
    as (Ec & DXc & HCc & SDc & SGc & Lc & SHc & INc).
  cbv zeta in Ec, DXc, HCc, SDc, SGc, Lc, SHc, INc.
  (* the clause in the view of m pending slides, through the adler store and the cut *)
  assert (GEN : forall m, HCV m ds1 ds2 -> HCV m (fst (sd_cut p1 wrap dict)) (fst (sd_cut p2 wrap dict))).
  { intros m HV. apply (sd_cut_hcv m ws hs p1 p2 wrap dict DXp SDp). unfold p1, p2. apply sd_pre_hcv. exact HV. }
  assert (SGk : sdg (fst (sd_cut p1 wrap dict)) = sdg ds1) by (rewrite SGc, SGp; reflexivity).
  unfold sdg in SGk. injection SGk as G1 G2 G3 G4 G5 G6.
  rewrite !sd_mainp_eq. fold p1 p2. rewrite Ec. cbn [fst snd].
  apply (sd_after_cut_hz14 ws hs _ _ _ wrap wrap DXc SDc Lc SHc).
  - intros N. apply GEN. apply HVn. congruence.
  - intros L0 M0. apply GEN. apply HV0; congruence.
  - intros L0 M1. apply GEN. apply HV1; congruence.
  - intros N. rewrite G2. apply HM. congruence.
  - exact (fun x H => DB x (INc x H)).
Qed.

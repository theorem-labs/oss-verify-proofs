(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits DeflateDeqLz DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateDeqLm () := KReplay.lz_vm "##x8I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/f:!t/&Deq5DRELh!uJ,4Init5Logic3and00!sA82eq!s@49Datatypes4prod!txi4Prog3blk!t;<6option!w@v5cstrm!w8t6dcoreq!vv9or00C56Stdlib6ZArith6BinInt1Z2leC!u[s9MIN_MATCH!t%t?ds_match_length!t/t>ds_prev!t-~!u7&start!t-t=!u6'!t3$!t,g6ZIface7arr_len!yDuds_window!t%t7!v'&!t#xhead!z=yending_buf!|Nxdyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!|f{p!t#t8ds_dep!#7wh!#@y-!sH$K!#CE>1!uCt<ds_hash_size!yVxhigh_water!#58~_out!#@#;3ad!#6]t:!tK,!uOxlit_buf!w^x;ds_sym_nex!}/vL_CODES!t#uD!t#z8B!u%'!#K-7not!#3Kwlevel!#L-9x!#INh>!tB&InvHash6hc_inv!yfytr!#E]x9ds_w!#4Nk!#6o,:prev!sM%!u'zmask!yj87f_equalK!#QZ@1!tfxstatus!t%tC!#EF0!#9Hx7ds_wr!#=lu9ds_gz!#HWw9ds_metho!t%u=ds_last_flush!{+zbit!yDu>!#Ni'!y?y8ds_ins_!v3u!#Ai'!v6x!t++mask!yFx!#Cu$hift!xCxblock!#W8yB!#X@'availab!#\`u<ds_looka!~jxC!u8$x_chain!#[_zA!t3&lazy!#Z[l!t10!#>0%ategy!zdxgood!u2z=ds_nice!t,z:!#H'%en!#K;xopt!#^{w=!#>Y%ic!t,x:!}r'e!#63t9!#8;$e!#ETybi!#_#w;!t%%valid!}Wyelf_bl!#9=x!#=S%!t,w;!#hG&!t'{head!t'xB!#G&1!t2w7!#6y$m".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[global] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lm_cmpk_rel : forall k w1 w2 scan mtch K,
  agree 0 K w1 w2 -> 0 <= mtch -> 0 <= scan -> scan + Z.of_nat k < K -> mtch + Z.of_nat k < K ->
  lm_cmpk k w2 scan mtch = lm_cmpk k w1 scan mtch
  /\ (let '(scan', mtch', ok) := lm_cmpk k w1 scan mtch in
      scan <= scan' <= scan + Z.of_nat k /\ mtch' - mtch = scan' - scan /\ (ok = true -> scan' = scan + Z.of_nat k)).
Proof.
  induction k as [|k IH]; intros w1 w2 scan mtch K A Hm Hs HKs HKm; cbn [lm_cmpk].
  - split; [reflexivity|]. lia.
  - rewrite Nat2Z.inj_succ in HKs, HKm.
    rewrite (A (scan + 1)), (A (mtch + 1)) by lia.
    destruct (arr_get w1 (scan + 1) =? arr_get w1 (mtch + 1)).
    + assert (B1 : 0 <= mtch + 1) by lia. assert (B2 : 0 <= scan + 1) by lia.
      assert (B3 : scan + 1 + Z.of_nat k < K) by lia. assert (B4 : mtch + 1 + Z.of_nat k < K) by lia.
      destruct (IH w1 w2 (scan + 1) (mtch + 1) K A B1 B2 B3 B4) as [E P].
      split; [exact E|]. destruct (lm_cmpk k w1 (scan + 1) (mtch + 1)) as [[sc mt] ok]. rewrite Nat2Z.inj_succ.
      destruct P as (P1 & P2 & P3). split; [lia|]. split; [lia|]. intros Hok. specialize (P3 Hok). lia.
    + split; [reflexivity|]. rewrite Nat2Z.inj_succ. split; [lia|]. split; [lia|]. intros; discriminate.
Qed.

Lemma lm_cmp_loop_rel : forall f w1 w2 scan mtch strend K,
  agree 0 K w1 w2 -> 0 <= mtch <= scan -> (exists m, 1 <= m /\ strend - scan = 8 * m) -> strend < K ->
  lm_cmp_loop f w2 scan mtch strend = lm_cmp_loop f w1 scan mtch strend
  /\ scan <= lm_cmp_loop f w1 scan mtch strend <= strend.
Proof.
  induction f as [|f IH]; intros w1 w2 scan mtch strend K A Hm [m [Hm0 Hmm]] HK; cbn [lm_cmp_loop].
  - split; [reflexivity | lia].
  - assert (B1 : 0 <= mtch) by lia. assert (B2 : 0 <= scan) by lia.
    assert (B3 : scan + Z.of_nat 8 < K) by (cbn; lia). assert (B4 : mtch + Z.of_nat 8 < K) by (cbn; lia).
    destruct (lm_cmpk_rel 8 w1 w2 scan mtch K A B1 B2 B3 B4) as [E P].
    rewrite E. destruct (lm_cmpk 8 w1 scan mtch) as [[sc mt] ok]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in P.
    destruct ok; cbn [andb].
    + destruct P as (P1 & P2 & P3). specialize (P3 eq_refl).
      destruct (Z.ltb_spec sc strend).
      * assert (B5 : 0 <= mt <= sc) by lia. assert (B6 : exists m', 1 <= m' /\ strend - sc = 8 * m') by (exists (m - 1); lia).
        destruct (IH w1 w2 sc mt strend K A B5 B6 HK) as [E' R']. split; [exact E' | lia].
      * split; [reflexivity | lia].
    + split; [reflexivity | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition wms (s : deflate_state) (o : option Z) : deflate_state :=
  match o with None => s | Some m => set_match_start s m end.

Lemma wms_fields : forall s o,
  ds_window (wms s o) = ds_window s /\ ds_prev (wms s o) = ds_prev s /\ ds_strstart (wms s o) = ds_strstart s
  /\ ds_w_mask (wms s o) = ds_w_mask s /\ ds_lookahead (wms s o) = ds_lookahead s
  /\ (forall m, set_match_start (wms s o) m = wms s (Some m)).
Proof. intros s [m|]; destruct s; cbn; repeat split; reflexivity. Qed.

Lemma set_match_start_relh : forall hb s1 s2 m, DRELh hb s1 s2 -> DRELh hb (set_match_start s1 m) (set_match_start s2 m).
Proof. intros hb s1 s2 m DR. ddst1 s1. ddst2 s2. drel_openS DR. dwred. drel_close. all: intros _; reflexivity. Qed.

Lemma wms_relh : forall hb s1 s2 o, DRELh hb s1 s2 -> DRELh hb (wms s1 o) (wms s2 o).
Proof. intros hb s1 s2 [m|] DR; cbn; [apply set_match_start_relh; exact DR | exact DR]. Qed.

Section LM.
  Variables (s1 s2 : deflate_state) (Ins : Z -> Prop) (ws hb K lim : Z).
  Hypothesis AW : agree 0 K (ds_window s1) (ds_window s2).
  Hypothesis HK : ds_strstart s1 + MAX_MATCH < K.
  Hypothesis Hstr : 0 <= ds_strstart s1.
  Hypothesis PA : prev_agree Ins (ds_strstart s1 + hb) ws (ds_prev s1) (ds_prev s2).
  Hypothesis HC : hc_inv Ins (ds_strstart s1 + hb) ws (ds_head s1) (ds_prev s1) (ds_hash_size s1).
  Hypothesis Hhb : hb <= 1.
  Hypothesis Hwm : ds_w_mask s1 = ws - 1.
  Hypothesis POW : exists k, 0 <= k /\ ws = 2 ^ k.
  Hypothesis Hlim0 : 0 <= lim.
  Hypothesis Hlim : ds_strstart s1 + hb - ws <= lim.
  (* [comment removed for export] *)
  Hypothesis Es : ds_strstart s2 = ds_strstart s1.
  Hypothesis Ewm : ds_w_mask s2 = ds_w_mask s1.

  Lemma land_cur : forall c, Z.land c (ws - 1) = c mod ws.
  Proof. intros c. destruct POW as (k & Hk & ->). apply land_mask_mod. exact Hk. Qed.

  Lemma lm_body_rel : forall o cur cl bl nm se1 se,
    Ins cur -> 1 <= cur /\ ds_strstart s1 + hb - ws < cur -> 0 <= bl <= MAX_MATCH ->
    let '(t1, bl1, a1, b1, c1, l1, k1) := longest_match_body (wms s1 o) cur cl bl nm lim se1 se in
    let '(t2, bl2, a2, b2, c2, l2, k2) := longest_match_body (wms s2 o) cur cl bl nm lim se1 se in
    exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ bl2 = bl1 /\ a2 = a1 /\ b2 = b1 /\ c2 = c1 /\ l2 = l1 /\ k2 = k1
      /\ 0 <= bl1 <= MAX_MATCH /\ ((o' = o /\ bl1 = bl) \/ (o' = Some cur /\ bl < bl1))
      /\ (k1 = true -> Ins c1 /\ lim < c1).
  Proof.
    intros o cur cl bl nm se1 se Hcur Hlc Hbl.
    pose proof (wms_fields s1 o) as (W1 & P1 & S1 & M1 & L1 & U1). pose proof (wms_fields s2 o) as (W2 & P2 & S2 & M2 & L2 & U2).
    pose proof (proj1 HC cur Hcur) as Rcur. unfold MAX_MATCH in *.
    unfold longest_match_body. unfold MAX_MATCH. cbv zeta. rewrite !W1, !S1, !W2, !S2, !Es.
    rewrite !(AW (cur + bl)), !(AW (cur + bl - 1)), !(AW cur), !(AW (ds_strstart s1)), !(AW (cur + 1)), !(AW (ds_strstart s1 + 1)) by lia.
    (* [comment removed for export] *)
    assert (CHAIN : forall (o2 : option Z) (bl2 a2 b2 : Z), 0 <= bl2 <= 258 -> ((o2 = o /\ bl2 = bl) \/ (o2 = Some cur /\ bl < bl2)) ->
      let '(t1, bl1, a1, b1, c1, l1, k1) :=
        (let cur_match := arr_get (ds_prev (wms s1 o2)) (Z.land cur (ds_w_mask (wms s1 o2))) in
         if lim <? cur_match
         then let chain_length := wrap32 (cl - 1) in
              if negb (chain_length =? 0) then (wms s1 o2, bl2, a2, b2, cur_match, chain_length, true)
              else (wms s1 o2, bl2, a2, b2, cur_match, chain_length, false)
         else (wms s1 o2, bl2, a2, b2, cur_match, cl, false)) in
      let '(t2, bl2', a2', b2', c2, l2, k2) :=
        (let cur_match := arr_get (ds_prev (wms s2 o2)) (Z.land cur (ds_w_mask (wms s2 o2))) in
         if lim <? cur_match
         then let chain_length := wrap32 (cl - 1) in
              if negb (chain_length =? 0) then (wms s2 o2, bl2, a2, b2, cur_match, chain_length, true)
              else (wms s2 o2, bl2, a2, b2, cur_match, chain_length, false)
         else (wms s2 o2, bl2, a2, b2, cur_match, cl, false)) in
      exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ bl2' = bl1 /\ a2' = a1 /\ b2' = b1 /\ c2 = c1 /\ l2 = l1 /\ k2 = k1
        /\ 0 <= bl1 <= 258 /\ ((o' = o /\ bl1 = bl) \/ (o' = Some cur /\ bl < bl1))
        /\ (k1 = true -> Ins c1 /\ lim < c1)).
    { intros o2 bl2 a2 b2 Hbl2 Ho2.
      pose proof (wms_fields s1 o2) as (_ & Q1 & _ & N1 & _). pose proof (wms_fields s2 o2) as (_ & Q2 & _ & N2 & _).
      cbv zeta. rewrite Q1, Q2, N1, N2, Ewm, Hwm. rewrite land_cur. rewrite (PA cur Hcur) by lia.
      set (cur' := arr_get (ds_prev s1) (cur mod ws)).
      assert (Hc' : cur' = 0 \/ Ins cur') by (subst cur'; apply (proj2 (proj2 HC)); [exact Hcur | lia]).
      destruct (Z.ltb_spec lim cur') as [LT|GE].
      - destruct (negb (wrap32 (cl - 1) =? 0)); exists o2; repeat (split; [reflexivity|]); (split; [exact Hbl2|]); (split; [exact Ho2|]);
          intros _; (split; [destruct Hc' as [Z0|I]; [exfalso; lia | exact I] | exact LT]).
      - exists o2; repeat (split; [reflexivity|]); split; [exact Hbl2|]; split; [exact Ho2 | intros; discriminate]. }
    destruct (negb (arr_get (ds_window s1) (cur + bl) =? se) || negb (arr_get (ds_window s1) (cur + bl - 1) =? se1)
              || negb (arr_get (ds_window s1) cur =? arr_get (ds_window s1) (ds_strstart s1))
              || negb (arr_get (ds_window s1) (cur + 1) =? arr_get (ds_window s1) (ds_strstart s1 + 1))) eqn:C4.
    - cbv beta iota zeta. apply CHAIN; [lia | left; split; reflexivity].
    - destruct (lm_cmp_loop_rel 33 (ds_window s1) (ds_window s2) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258) K AW
                  ltac:(lia) ltac:(exists 32; lia) ltac:(lia)) as [EL RL].
      rewrite EL. set (sc := lm_cmp_loop 33 (ds_window s1) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)) in *.
      destruct (Z.ltb_spec bl (258 - (ds_strstart s1 + 258 - sc))) as [Better|NotBetter].
      + rewrite !U1, !U2.
        destruct (Z.leb_spec nm (258 - (ds_strstart s1 + 258 - sc))) as [Nice|NotNice].
        * cbv beta iota zeta. exists (Some cur). repeat (split; [reflexivity|]). split; [lia|]. split; [right; split; [reflexivity | lia] | intros; discriminate].
        * rewrite !(AW (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - sc)) - 1)), !(AW (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - sc)))) by lia.
          cbv beta iota zeta. apply CHAIN; [lia | right; split; [reflexivity | lia]].
      + cbv beta iota zeta. apply CHAIN; [lia | left; split; reflexivity].
  Qed.

  Lemma lm_loop_rel : forall f o cur cl bl nm se1 se,
    Ins cur -> 1 <= cur /\ ds_strstart s1 + hb - ws < cur -> 0 <= bl <= MAX_MATCH ->
    let '(t1, b1) := longest_match_loop f (wms s1 o) cur cl bl nm lim se1 se in
    let '(t2, b2) := longest_match_loop f (wms s2 o) cur cl bl nm lim se1 se in
    exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ b2 = b1 /\ 0 <= b1 <= MAX_MATCH
      /\ ((o' = o /\ b1 = bl) \/ (exists c, o' = Some c /\ bl < b1)).
  Proof.
    induction f as [|f IH]; intros o cur cl bl nm se1 se Hcur Hlc Hbl; cbn [longest_match_loop].
    - exists o. repeat (split; [reflexivity|]). split; [exact Hbl|]. left; split; reflexivity.
    - pose proof (lm_body_rel o cur cl bl nm se1 se Hcur Hlc Hbl) as B.
      destruct (longest_match_body (wms s1 o) cur cl bl nm lim se1 se) as [[[[[[t1 bl1] a1] b1] c1] l1] k1].
      destruct (longest_match_body (wms s2 o) cur cl bl nm lim se1 se) as [[[[[[t2 bl2] a2] b2] c2] l2] k2].
      destruct B as (o1 & -> & -> & -> & -> & -> & -> & -> & -> & Hbl1 & Ho1 & Hk).
      destruct k1.
      + destruct (Hk eq_refl) as [I1 L1].
        pose proof (IH o1 c1 l1 bl1 nm a1 b1 I1 ltac:(lia) Hbl1) as R.
        destruct (longest_match_loop f (wms s1 o1) c1 l1 bl1 nm lim a1 b1) as [u1 r1].
        destruct (longest_match_loop f (wms s2 o1) c1 l1 bl1 nm lim a1 b1) as [u2 r2].
        destruct R as (o' & E1 & E2 & E3 & R1 & R2). exists o'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact R1|].
        destruct R2 as [[-> ->]|[c [-> Hlt]]].
        * destruct Ho1 as [[-> ->]|[-> Hlt]]; [left; split; reflexivity | right; exists cur; split; [reflexivity | exact Hlt]].
        * right. exists c. split; [reflexivity|]. destruct Ho1 as [[_ ->]|[_ Hlt']]; lia.
      + exists o1. repeat (split; [reflexivity|]). split; [exact Hbl1|].
        destruct Ho1 as [[-> ->]|[-> Hlt]]; [left; split; reflexivity | right; exists cur; split; [reflexivity | exact Hlt]].
  Qed.
End LM.

Lemma DRELh_wmask : forall hb s1 s2, DRELh hb s1 s2 -> ds_w_mask s2 = ds_w_mask s1.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateDeqLm ()) [] "##z?p%1p%2p%3p'2g0000S10g000NS11Q11g001of2f1f0O3g003DS12g003_S13g0049S14Q!s%~!s%J0Q10O2S15!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Zg004YS1[O2S1\g005fS1]Q1[O1O2S1^Q!s3-_!s3/`!s3/ag006HS1bO2S1cg007aS1df1O1Q1df2O1O3Q!yE$97S1eg009QS1fg009mS1gg00;HS1h!sO$2Q1fQ!s:$<iS1i!s:%S1jO2Q13Q!zR$>IS1kf2O1Q1kf3O1O3pB1000Q12Q1j!sM+?iS1l!sM%l!sM4!st,AHS1m!s1%B[S1nf1!tT%m!yc$n!tO%!u6$!sY%Q!sT'D6S1o!sT1o!sT=EOS1p!sT1p!sT=FhS1q!sT1q!sT=HHS1r!sT1r!sT=IiS1s!sT1s!sT=KJS1t!sT1t!sT=LkS1u!sT1u!sT=NLS1v!sT1v!sT=OkS1w!sT1w!sT=QJS1x!sT1x!sT=RgS1y!sT1y!sT,!sQ0T@S1z!sQ1z!sQ'O2!s$9!{c%UZS1{g00VoS1|g00WMS1}!z_%p!s,'1O1O4!tn${Q!sK$XkS1~!sD%n!s,'!sK-g00ZJS20f2O1g00[jS21Q!s5+\GS22!tk%!yW&Q!ym&!se,]cS23!sA$21Q!s0%g00_CS24!s`?!tl%``S25!z+&Q!zB&!sG0b9S26!yI&Q!y_&!sG0cRS27!xf&Q!x|&4g00dlS28!}[+eES29!sI%|O3!tp$f_S2:Q10p-0!~6'!s2/2g00g9S2;f0Q21g00hSS2<f4O1f5O2S2=g00j0S2>f4!w@%!s,$o!s,%}f4O1O6g00kKS2?f0Q2=Q!sQ'!sJ&of3O1O5O2i203InspB0120O2!tO%!xt9!uD&leS2@!w9%@!#4H$f0!sC$cQ1df3O1Q1d!tP$!zh%e!#5i$Q1hf5O!#5x'Q1i!s5%S2A!t&'Q1kf5O1Q1kf6!#5G02A!sH'l!sH%l!sH3!{z1Q1n!tP$!#5_,5!|K8!v-&!sO,o!sO<p!sO1p!sO<q!sO1q!sO<r!sO1r!sO<s!sO1s!sO<t!sO1t!sO<u!sO1u!sO<v!sO1v!sO<w!sO1w!sO<x!sO1x!sO<y!sO1y!sO,!sL/z!sL1z!sL'!{%7!{,%!}t&Q1}!yb%p!s,'4!~<0Q1~!s?%n!s,'!sF/20!s<$!#4]$!s0$2!tH%!x_&!xu'!sV+3!sV+!s0&4!sV@1|Q!#4I$!sB$r!sB46!xL&!xb'!sB/7!wn&!x+'4Q!#4:&Q29!s?%|O3O1Q!#40?Q!#4'%Q2<f7O1f8O2S2BQ2>f7!vM%!s,$o!s,%}f7O1O6Q!#3t$!sL,!sE&o!}e$5O2!#3mDg00n@S2CQ1>!x?$>Q14Q1=!s2$0f0f0i211pn2001121000120!s#%i221t!t/$!sk$]S2D!s_&2DQ1<!s/';!s/':!s/'9!s/'8!s/'7!s/'6!s/'5!s/'0!#5[$o=S2Ef5O1g010XS2F!x<$4!x|&O4!x~'4g012=S2G!s4+3VS2H!s4+51S2I!s4+6LS2J!sg'>!s=+7kS2K!s='@!s/%S2LQ!uW|Q2Ef6O1Q2F!x#$!uM$!s/&2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'@!s/%S2MQ2CQ1?!xO$?!xR$!x^&f0f1!xM7!xH%!tq$!sP$2Lg019FS2N!v/'O!sC-MQ2N!t9'P!t9$@!t6$@!t9$?!t9$?!t9F!sP$2Og01:fS2Q!t9'R!sC-PQ2Q!t9'S!t9$A!t6$A!t9$@!t9$@!t9F!sP$2R!#4F%O4S2T!s>-SQ1}!t4'U!t4$B!t1$B!t4$A!t4$A!t4F!sP$2Tg01<@S2V!t9'W!sC-UQ2V!t9'X!t9$!t<%C!t9$B!t9$B!t9F!sP$2Wg01=^S2Y!t9'Z!sC-XQ2Y!t9'[!t9$D!t6$D!t9$C!t9$C!t9F!sP$2Zg01?<S2\!t9']!sC-[Q2\!t9'^!t9$E!t6$E!t9$!{_%D!t9F!sP$2]g01@[S2_!t9'`!sC-^Q2_!t9'a!t9$F!t6$F!t9$E!t9$E!t9F!sP$2`!#Aq&4S2b!s>-aQ1h!t4'c!t4$G!t1$G!t4$F!t4$F!t4F!sP$2bg01B;S2d!t9'e!sC-cQ2d!t9'f!t9$H!t6$H!t9$G!t9$G!t9F!sP$2eQ2<!t4'g!s>-fQ2<!t4'h!t4$I!t1$I!t4$H!t4$H!t4F!sP$2gg01C_S2i!t9'j!sC-hQ2i!t9'k!t9$J!t6$J!t9$I!t9$I!t9%1!t9%1!t98!sP$2j!#FL&4S2l!s>-kQ1!t4+m!t4$K!t1$K!t4$J!t4$J!t4F!sP$2lg01E=S2n!t9'o!sC-mQ2n!t9'p!t9$L!t6$L!t9$K!t9$K!t9F!sP$2og01FbS2q!t9'r!sC-pQ2q!t9's!t9$M!t6$M!t9$L!t9$L!t9F!sP$2r!#?z%O4S2t!s>-sQ29!t4'u!t4$N!t1$N!t4$M!t4$M!t4F!sP$2tg01HES2v!t9'w!sC-uQ2v!t9'x!t9$O!t6$O!t9$N!t9$N!t9F!sP$2wg01IbS2y!t9'z!sC-xQ2y!t9'{!t9$P!t6$P!t9$O!t9$O!t9F!sP$2zg01KAS2|!t9'}!sC-{Q2|!t9'~!t9$Q!t6$Q!t9$P!t9$P!t9F!sP$2}!#F6%O4S30!s>-~Q23!t4&31!t4$R!t1$R!t4$Q!t4$Q!t4F!sP$30!#G=&4S3!s>/1Q24!t4'3!t4$S!t1$S!t4$R!t4$R!t4F!sP$32g01L`S3!t9+5!sC-3Q3!t9+6!t9$T!t6$T!t9$S!t9$S!t9F!sP$35g01N<S37!t9'8!sC-6Q37!t9'9!t9$U!t6$U!t9$T!t9$T!t9F!sP$38g01OXS3:!t9';!sC-9Q3:!t9'<!t9$V!t6$V!t9$U!t9$U!t9F!sP$3;g01Q7S3=!t9'>!sC-<Q3=!t9'?!t9$W!t6$W!t9$V!t9$V!t9F!sP$3>g01RSS3!#Ft&3A!sC-?Q3!#D~&3B!t9$X!t6$X!t9$W!t9$W!t9F!sP$3Ag01SnS3C!t9'D!sC-BQ3C!t9'E!t9$Y!t6$Y!t9$X!t9$X!t9F!sP$3Dg01UIS3!#JT%S3G!sC-EQ3!#HE%S3H!t9$Z!t6$Z!t9$Y!t9$Y!t9F!sP$3G!#Q~%O4S3I!s>-HQ1~!t4'J!t4$\!t1$\!t4$ZQ1[Q1Z!t4F!sP$3Ig01VfS3!#Kl%S3L!sC-JQ3!#Iv%S3!#Im$^!t6$^!t9$\!#kQ&Q1\!t>F!sU,3Lg01XCS3!#Iw&3O!sH3MQ3!#I|&3!#I|$_!tE$_!tH$!#m5'Q1^!tHF!sU,3Og01YbS3!#J-&3R!sH3PQ3!#J3&3!#J3$`!tE$`!tH$!#nJ'Q1_!tHF!sU,3Rg01[?S3T!tH'U!sH3SQ3T!tH'V!tH$a!tE$a!tH$!#o_'Q1`!tHF!sU,3Ug01\\S3W!tH'X!sH3VQ3W!tH'Y!tH$c!tE$c!tH$aQ1bQ1a!tCF!sP$3Xg01^@S3Z!t>%!s@-YQ3Z!t6%f1O6!s$gi232_H!tQ$3i241C!s1$4f1f0O2n2111!ts%12!s/&i251!sV%5i262s!#X#$6i272s1!s2$7i282hb!s2$8o").
Qed.

Theorem longest_match_rel : forall ws hs hb s1 s2 cur Ins,
  DRELh hb s1 s2 -> HCF ws hs s1 -> hb <= 1 ->
  ds_strstart s1 + MAX_MATCH < ds_high_water s1 -> 0 <= ds_strstart s1 -> 0 <= ds_lookahead s1 -> 0 <= ds_prev_length s1 <= MAX_MATCH ->
  cur <> 0 -> ds_strstart s1 - cur <= ds_w_size s1 - MIN_LOOKAHEAD ->
  hc_inv Ins (ds_strstart s1 + hb) ws (ds_head s1) (ds_prev s1) hs -> prev_agree Ins (ds_strstart s1 + hb) ws (ds_prev s1) (ds_prev s2) -> Ins cur ->
  let r1 := longest_match s1 cur in let r2 := longest_match s2 cur in
  snd r2 = snd r1 /\ DRELh hb (fst r1) (fst r2)
  /\ (MIN_MATCH <= snd r1 -> ds_match_start (fst r2) = ds_match_start (fst r1))
  /\ (exists o, fst r1 = wms s1 o /\ fst r2 = wms s2 o) /\ 0 <= snd r1 <= MAX_MATCH
  /\ Z.min (ds_prev_length s1) (ds_lookahead s1) <= snd r1 <= ds_lookahead s1.
Proof.
  intros ws hs hb s1 s2 cur Ins DR CF Hhb HK Hstr Hlook Hpl Hc0 Hdist HC PA Icur.
  destruct CF as [Cws POW Cwm Cpl Chs Chsr Chm Chl].
  pose proof DR as (_ & MS & _ & _ & _ & WIN & _ & _ & _ & _ & _ & PRV). rewrite <- Chs in HC.
  pose proof (proj1 HC cur Icur) as Rcur.
  cbv zeta. unfold longest_match. dreq DR. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  rewrite !(WIN (ds_strstart s1 + ds_prev_length s1 - 1)), !(WIN (ds_strstart s1 + ds_prev_length s1)) by lia.
  rewrite Cws in Hdist |- *.
  set (lim := if ws - (258 + 3 + 1) <? ds_strstart s1 then ds_strstart s1 - (ws - (258 + 3 + 1)) else NIL).
  assert (Hlim : 0 <= lim /\ ds_strstart s1 + hb - ws <= lim) by (subst lim; unfold NIL; destruct (Z.ltb_spec (ws - (258 + 3 + 1)) (ds_strstart s1)); lia).
  clearbody lim.
  set (cl := if ds_good_match s1 <=? ds_prev_length s1 then Z.shiftr (ds_max_chain_length s1) 2 else ds_max_chain_length s1).
  set (nm := if ds_lookahead s1 <? ds_nice_match s1 then ds_lookahead s1 else ds_nice_match s1).
  pose proof (lm_loop_rel s1 s2 Ins ws hb (ds_high_water s1) lim WIN ltac:(unfold MAX_MATCH; lia) Hstr PA HC Hhb Cwm POW (proj1 Hlim) (proj2 Hlim) (proj1 (DRELh_eq _ _ _ DR)) (DRELh_wmask _ _ _ DR)
                (lm_fuel cl) None cur cl (ds_prev_length s1) nm
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1 - 1)) (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1))
                Icur ltac:(lia) ltac:(unfold MAX_MATCH; lia)) as R.
  cbn [wms] in R.
  rewrite !lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel cl) s1 cur cl (ds_prev_length s1) nm lim _ _) as [t1 b1].
  destruct (longest_match_loop (lm_fuel cl) s2 cur cl (ds_prev_length s1) nm lim _ _) as [t2 b2].
  destruct R as (o & -> & -> & -> & Rb & Ro). unfold MAX_MATCH in Rb.
  pose proof (wms_fields s1 o) as (_ & _ & _ & _ & L1 & _). pose proof (wms_fields s2 o) as (_ & _ & _ & _ & L2 & _). rewrite L1, L2.
  replace (ds_lookahead s2) with (ds_lookahead s1) by (symmetry; apply (DRELh_eq _ _ _ DR)).
  assert (MSo : 3 <= (if b1 <=? ds_lookahead s1 then b1 else ds_lookahead s1) -> ds_match_start (wms s2 o) = ds_match_start (wms s1 o)).
  { intros H3. destruct Ro as [[-> ->]|[c [-> _]]]; cbn; [| destruct s1, s2; reflexivity].
    apply MS. right. destruct (Z.leb_spec (ds_prev_length s1) (ds_lookahead s1)); lia. }
  destruct (Z.leb_spec b1 (ds_lookahead s1)); cbn [fst snd].
  - split; [reflexivity|]. split; [apply wms_relh; exact DR|]. split; [exact MSo|]. split; [exists o; split; reflexivity |].
    split; [lia|]. destruct Ro as [[_ ->]|[c [_ Hlt]]]; lia.
  - split; [reflexivity|]. split; [apply wms_relh; exact DR|]. split; [exact MSo|]. split; [exists o; split; reflexivity |].
    split; [lia|]. lia.
Qed.


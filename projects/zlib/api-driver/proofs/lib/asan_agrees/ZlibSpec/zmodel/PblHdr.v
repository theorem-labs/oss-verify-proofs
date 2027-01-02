(*         (PBL P4,            lane C absorbed, P4 to        ): P4_obl, the header split. The bl symbols scan_tree
   counts, weighed by the reference code R plus the repeat codes' extra bits, cost at most hsplit3 per tree: R'(len) per
   used code and Z(gap) per zero run before a used code. OverlayHdr's emits / cover lemmas are the template.
   - a block of k equal nonzero lengths: k literals (k < min_count), or the length once plus REP_3_6 (k >= 4, a new
     length), or REP_3_6 alone (k >= 3, the run goes on); each costs at most k R'(len), R' = max (R len, (R 16 + 2) / 3);
   - a zero run of g codes: chunks of 138 (REPZ_11_138), then the rest as 1 / 2 literal zeros, REPZ_3_10 or
     REPZ_11_138: exactly zgap g. Its cost is owed until the next used code pays Z(g) (pend11's debt), and a run of
     equal nonzero lengths carries its codes' R' as credit until its block is sent. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffFib
     HuffSpec HuffFlush HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayHdr PblShare PblDepth
     PblAsm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_PblHdr () := KReplay.lz_vm "##d~I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00!t+25Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3sub!sC=addK!t`?2!sD=8positive03!u,83and!u->2le!tH@1!sD@3!s~>t!u&G!uOH1C!uO8not!wo9or!ug>3mulC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel8HuffTree4zsum!to,5Lists7ListDef3map!zi<4prod00!t[f6PblHdr7ecost11!uUkSend3blx!svo5emitsC;!ujk5Split6pend!uoiPblShare:hsplit3_goK!#3s?1C4!z%&9micromega;ZifyClasses7rew_iff!zP>ax!sjB5mkrel!#4'<of_nat!|587iff_sym!sc34Znat5Nat2Z7inj_iffK!#5M:1!tmEapp!sK68ZifyInst@!tp%_!#5|$_eq!uB<8max_spec!w<<4list02I!t=5:ZM!tm,!s}$!xs$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#73-!zH72!u]N1!v}B1I!sFA!vq76VarMap1t03!sD@1!sD@!xG7!sD,!tF75Tauto8GFormula08I!w7C7!sQ'0C!su;5eK!#>f/!u|3uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!z#>5PExpr!sI8!st13Op2!tg8!sp24!sIE3!sIE2K!wPA!t~J!sMJ3!w6F3!t`<6option!}F8!sl37!z?<8B!sJ&!sH6!~4-CZ!sT$Checker_sou!zt?bool00K!sFA1!t@A=!t@0!sR6!}d&4f!|O5!#9J$5False!#Gt>eq_dec!sc26Specif7sum!u>%!#;779!t'$_ind!ylE5!sh88eq_ind_r!yCD!#7_%5!sOK7!#A/r9pend_q0!#A2p4zgap!v986!v9%!u=s8zgap0_11!v>yc011!#B]<opp!v[o3Rp3!v>tRp3_nn11!z#K!#6P>3Pol!#4J7!sG0!#7:E6!wtz1!wt5!#F+,8inj_succ!sJ>9is_nonneg!#F8A;!#Hk%_rev!{W<!#Gd5!yT,le!#U-<6leb_le!#W4;4and!#Ul=lt!sC>eqb!ztf5Trees;tree_counts!#8j<prod!#8j,4Bool!s'$=andb_true!#LV?6ltb_lt!#8C>b!#J8?eqb_sp!#8e3!#Z|,reflect!#;$3!#XY,1!#;CA2!uW6>!uW$f!#9N$!#M>:or01!urAge!s`<2!s`<7eqb_neq!#U}l:tc_shape!#9'p5zgap!#JU<:comparison!#>7=7!sL%e!#3`r=zgap_chunks1!#HdF:!sJ<!#IP$!#CbF2!wzm9ecost_z!wyh!xv'!sz%nz11".
Local Open Scope Z_scope.

(** the weight of one emitted block: ScanModel.st_upd's counts, weighed by w *)
Definition ecost11 (w : Z -> Z) (e : Z * Z * Z * Z) : Z :=
  let '(mn, cu, pr, ct) := e in
  if ct <? mn then ct * w cu
  else if negb (cu =? 0) then (if negb (cu =? pr) then w cu else 0) + w REP_3_6
  else if ct <=? 10 then w REPZ_3_10 else w REPZ_11_138.

Lemma emit_w11 : forall w mn cu pr ct b,
  arr_len b = 39 -> bnn b -> 0 <= cu <= 15 -> (mn = 3 \/ mn = 4) -> 1 <= ct -> bsum b + ct < 65536 ->
  wsum w (st_upd mn b cu pr ct) = wsum w b + ecost11 w (mn, cu, pr, ct).
Proof.
  intros w mn cu pr ct b L NN Hcu Hmn Hct Hs.
  pose proof (bsum_ge b) as BG.
  unfold st_upd, ecost11, REP_3_6, REPZ_3_10, REPZ_11_138.
  destruct (Z.ltb_spec ct mn).
  - rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN cu); pose proof (BG cu NN ltac:(lia)); lia). ring.
  - destruct (Z.eqb_spec cu 0); cbn [negb].
    + destruct (Z.leb_spec ct 10).
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 17); pose proof (BG 17 NN ltac:(lia)); lia). ring.
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 18); pose proof (BG 18 NN ltac:(lia)); lia). ring.
    + destruct (Z.eqb_spec cu pr); cbn [negb].
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 16); pose proof (BG 16 NN ltac:(lia)); lia). ring.
      * pose proof (NN cu) as N1. pose proof (BG cu NN ltac:(lia)) as G1. pose proof (NN 16) as N2.
        pose proof (BG 16 NN ltac:(lia)) as G2.
        rewrite (wrap16_id (arr_get b cu + 1)) by lia.
        rewrite wsum_set; [| rewrite arr_len_set; exact L| lia].
        rewrite arr_get_set_other by lia. rewrite (wrap16_id (arr_get b 16 + 1)) by lia.
        rewrite wsum_set by lia. ring.
Qed.

Lemma cover_nn11 : forall E, Forall (fun e => 1 <= snd e) E -> 0 <= cover E.
Proof.
  induction E as [|[[[a b] c] d] E IH]; intros H; cbn [cover]; [lia|].
  apply Forall_cons_iff in H. destruct H as (H1 & H2). cbn [snd] in H1. specialize (IH H2). lia.
Qed.

Lemma fold_w11 : forall w E b, arr_len b = 39 -> bnn b ->
  Forall (fun e => let '(mn0, cu, pr, ct) := e in (mn0 = 3 \/ mn0 = 4) /\ 0 <= cu <= 15) E ->
  Forall (fun e => 1 <= snd e) E ->
  bsum b + cover E < 65536 ->
  wsum w (fold_left em_upd E b) = wsum w b + zsum (map (ecost11 w) E).
Proof.
  intros w E. induction E as [|[[[mn0 cu] pr] ct] E IH]; intros b L NN SH CT BS; cbn [fold_left map zsum]; [lia|].
  apply Forall_cons_iff in SH. destruct SH as ((M & C) & SH).
  apply Forall_cons_iff in CT. destruct CT as (C1 & CT). cbn [snd] in C1.
  cbn [cover] in BS. pose proof (cover_nn11 E CT) as CN.
  change (em_upd b (mn0, cu, pr, ct)) with (st_upd mn0 b cu pr ct).
  pose proof (st_upd_ok mn0 b cu pr ct L NN C M C1 ltac:(lia)) as (L1 & NN1 & S1 & _).
  rewrite (IH _ L1 NN1 SH CT ltac:(lia)).
  rewrite (emit_w11 w mn0 cu pr ct b L NN C M C1 ltac:(lia)). ring.
Qed.

(** scan_tree's bl counts are the emitted blocks' st_upd, folded *)
Lemma scan_fold11 : forall s t mc, 0 <= mc -> mc + 1 < arr_len (tree_dl s t) ->
  scan_tree s t mc = set_bl_tree_fc (set_Len s t (mc + 1) 65535) (fold_left em_upd (scan_E s t mc) (ds_bl_tree_fc s)).
Proof.
  intros s t mc Hmc Hmc1.
  set (s1 := set_Len s t (mc + 1) 65535).
  assert (B1 : ds_bl_tree_fc s1 = ds_bl_tree_fc s) by (subst s1; unfold set_Len, set_Dad; destruct t; reflexivity).
  assert (L0 : Len s t 0 = Len s1 t 0).
  { subst s1. rewrite Len_set_Len by lia. destruct (Z.eqb_spec (mc + 1) 0); [lia| reflexivity]. }
  assert (SE : forall f mc0 n p q c mx0 mn0, scan_tree_loop f s1 t mc0 n p q c mx0 mn0
              = set_bl_tree_fc s1 (fold_left em_upd (emits f (Len s1 t) mc0 n p q c mx0 mn0) (ds_bl_tree_fc s))).
  { intros. rewrite <- B1, <- scan_emits, sbf_self. reflexivity. }
  unfold scan_tree, scan_E. cbv zeta. rewrite L0. fold s1. destruct (Len s1 t 0 =? 0); apply SE.
Qed.

Lemma tc_shape11 : forall a b mx mn, tree_counts a b = (mx, mn) ->
  (b = 0 -> mx = 138 /\ mn = 3) /\ (b <> 0 -> (b = a /\ mx = 6 /\ mn = 3) \/ (b <> a /\ mx = 7 /\ mn = 4)).
Proof.
  intros a b mx mn H. unfold tree_counts in H.
  destruct (Z.eqb_spec b 0) as [B|B]; [| destruct (Z.eqb_spec a b) as [E|E]]; injection H as <- <-.
  - split; intros; lia.
  - split; [intros; lia| intros; left; lia].
  - split; [intros; lia| intros; right; lia].
Qed.

Lemma blx_small11 : forall y, 0 <= y <= 15 -> blx y = 0.
Proof.
  intros y Hy. unfold blx, REP_3_6, REPZ_3_10, REPZ_11_138.
  destruct (Z.eqb_spec y 16); [lia|]. destruct (Z.eqb_spec y 17); [lia|]. destruct (Z.eqb_spec y 18); [lia| reflexivity].
Qed.

(** a block of k >= 1 equal nonzero lengths q costs at most k R'(q) (x 3) *)
Lemma ecost_nz11 : forall (R : Z -> Z) mn q p k, (forall y, 0 <= R y) -> 1 <= q <= 15 -> 1 <= k ->
  (q = p /\ mn = 3) \/ (q <> p /\ mn = 4) ->
  3 * ecost11 (fun y => R y + blx y) (mn, q, p, k) <= k * Rp3 R q.
Proof.
  intros R mn q p k RNN Hq Hk SH. unfold ecost11, Rp3, REP_3_6. cbv beta iota.
  rewrite (blx_small11 q) by lia. change (blx 16) with 2.
  pose proof (RNN q). pose proof (RNN 16).
  assert (M1 : 3 * R q <= Z.max (3 * R q) (R 16 + 2)) by lia.
  assert (M2 : R 16 + 2 <= Z.max (3 * R q) (R 16 + 2)) by lia.
  set (M := Z.max (3 * R q) (R 16 + 2)) in *.
  destruct SH as [(QP & M3)|(QP & M4)]; subst mn.
  - destruct (Z.ltb_spec k 3); [nia|]. destruct (Z.eqb_spec q 0); [lia|]. destruct (Z.eqb_spec q p); [|contradiction].
    cbn [negb]. nia.
  - destruct (Z.ltb_spec k 4); [nia|]. destruct (Z.eqb_spec q 0); [lia|]. destruct (Z.eqb_spec q p); [contradiction|].
    cbn [negb]. nia.
Qed.

(** a block of 1 .. 138 zeros costs exactly zgap1 *)
Lemma ecost_z11 : forall (R : Z -> Z) p k, 1 <= k <= 138 ->
  ecost11 (fun y => R y + blx y) (3, 0, p, k) = zgap1 R k.
Proof.
  intros R p k Hk. unfold ecost11, zgap1, REPZ_3_10, REPZ_11_138. cbv beta iota.
  rewrite (blx_small11 0) by lia. change (blx 17) with 3. change (blx 18) with 7.
  destruct (Z.ltb_spec k 3).
  - destruct (Z.leb_spec k 0); [lia|]. destruct (Z.leb_spec k 2); [ring| lia].
  - change (negb (0 =? 0)) with false. cbv iota.
    destruct (Z.leb_spec k 0); [lia|]. destruct (Z.leb_spec k 2); [lia|]. destruct (Z.leb_spec k 10); ring.
Qed.

Lemma hsplit3_go_ext11 : forall R L L' f n u, (forall i, n <= i < n + Z.of_nat f -> L i = L' i) ->
  hsplit3_go R L f n u = hsplit3_go R L' f n u.
Proof.
  intros R L L'. induction f as [|f IH]; intros n u H; cbn [hsplit3_go]; [reflexivity|].
  rewrite (H n) by lia. destruct (L' n =? 0).
  - apply IH. intros i Hi. apply H. lia.
  - rewrite (IH (n + 1) n) by (intros i Hi; apply H; lia). reflexivity.
Qed.

Lemma hsplit3_ext11 : forall R L L' mx, 0 <= mx -> (forall i, 0 <= i <= mx -> L i = L' i) ->
  hsplit3 R L mx = hsplit3 R L' mx.
Proof. intros R L L' mx Hmx H. unfold hsplit3. apply hsplit3_go_ext11. intros i Hi. apply H. lia. Qed.

Section Split.
  Variables (R lens : Z -> Z) (mc : Z).
  Hypothesis RNN : forall y, 0 <= R y.
  Hypothesis MC : 0 <= mc <= 285.
  Hypothesis LR : forall i, 0 <= i <= mc -> 0 <= lens i <= 15.
  Hypothesis LMC : lens mc <> 0.

  (** what the state at position n owes (> 0) or holds (< 0): a zero run's sent chunks; a fresh nonzero run's zero
      gap before it; a nonzero run's c pending codes' R' *)
  Definition pend11 (n q c u j : Z) : Z :=
    if q =? 0 then 3 * j * (R 18 + 7) else if c =? 0 then 3 * zgap R (n - u - 1) else - c * Rp3 R q.

  Lemma pend_q011 : forall n q c u j, q = 0 -> pend11 n q c u j = 3 * j * (R 18 + 7).
  Proof. intros n q c u j Q. unfold pend11. destruct (Z.eqb_spec q 0); [reflexivity| contradiction]. Qed.
  Lemma pend_c011 : forall n q c u j, q <> 0 -> c = 0 -> pend11 n q c u j = 3 * zgap R (n - u - 1).
  Proof.
    intros n q c u j Q C. unfold pend11. destruct (Z.eqb_spec q 0); [contradiction|].
    destruct (Z.eqb_spec c 0); [reflexivity| contradiction].
  Qed.
  Lemma pend_c111 : forall n q c u j, q <> 0 -> c <> 0 -> pend11 n q c u j = - c * Rp3 R q.
  Proof.
    intros n q c u j Q C. unfold pend11. destruct (Z.eqb_spec q 0); [contradiction|].
    destruct (Z.eqb_spec c 0); [contradiction| reflexivity].
  Qed.

  Lemma zgap0_11 : zgap R 0 = 0.
  Proof. reflexivity. Qed.

  Lemma Rp3_nn11 : forall q, 0 <= Rp3 R q.
  Proof. intros q. unfold Rp3. pose proof (RNN 16). lia. Qed.

  Lemma zgap_chunks11 : forall j k, 0 <= j <= 2 -> 1 <= k <= 138 -> zgap R (138 * j + k) = j * (R 18 + 7) + zgap1 R k.
  Proof.
    intros j k Hj Hk. unfold zgap.
    assert (J : j = 0 \/ j = 1 \/ j = 2) by lia.
    destruct J as [ -> | [ -> | -> ] ]; cbn [zgapn].
    - replace (138 * 0 + k) with k by lia. destruct (Z.leb_spec k 138); lia.
    - replace (138 * 1 + k - 138) with k by lia. destruct (Z.leb_spec (138 * 1 + k) 138); [lia|].
      destruct (Z.leb_spec k 138); lia.
    - replace (138 * 2 + k - 138 - 138) with k by lia. destruct (Z.leb_spec (138 * 2 + k) 138); [lia|].
      destruct (Z.leb_spec (138 * 2 + k - 138) 138); lia.
  Qed.

  Lemma emits_split11 : forall f n p q c mx mn u j,
    f = Z.to_nat (mc + 1 - n) -> 0 <= n <= mc + 1 -> q = lens n -> -1 <= u < n -> 0 <= c -> 0 <= j ->
    (forall i, u < i < n -> lens i = 0) ->
    (n <= mc -> (q = 0 -> mx = 138 /\ mn = 3) /\ (q <> 0 -> (q = p /\ mx = 6 /\ mn = 3) \/ (q <> p /\ mx = 7 /\ mn = 4))) ->
    (q <> 0 -> 1 <= c -> u = n - 1) ->
    (q = 0 -> c <= 137 /\ n - 1 - u = 138 * j + c) ->
    3 * zsum (map (ecost11 (fun y => R y + blx y)) (emits f lens mc n p q c mx mn)) + pend11 n q c u j
    <= hsplit3_go R lens f n u.
  Proof.
    ltac2:(KReplay.run1z (kr_t_PblHdr ()) [] "#4Ohp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000S10g000OQ!s-$10S11Q!s%7g001NS12Q10f8g001hS13g002HS14g002eS15p,2mcg003BS16g003`S17O1O2S18f7O2O1S19O3g004ES1:g004`S1;g005<S1<f8O2S1=Q1;f8Q18O2O2S1>Q12Q11f7p,4lensf9O1O3S1?Q1:Q!sb%ZS1@Q17O1f4O2g0068S1Af4f:!sh%BQ!sz$Q1<f5O2S1C!uH$:Q1Af8f0O2Q1Af0f>O2O2!t:%!t8'1O1Q1<O3S1DpB1000i201ipB1120S1EQ1;f>!ui$O2!sv$!tv$=!sY&F!s9,<Q!v+$6TS1Gg0079S1HQ1GQ!s+&!s%%7O1O1S1IO1S1JO1S1KO1S1LO1!s>%MO3S1N!sw&;Q16!sd$!s[&OO3S1PO2!tt%g007^S1QQ1FO1S1Rg0087S1S!t_,>f?O3S1T!tq1!ta'!s{&UO1S1VO3S1WQ1P!v<%:Q1QQ1TO1!s`3H!s`/XO1S1YO3S1Z!u#0!uR$[O3O2O2!t{'!s-'S1\Q1R!wm$6!x:%=!wU'f;Q14fA!s?'O2S1]O3!s]%!sc'^!uP'!wD$!y1%f>!ti'GQ!vg,_!s}'Q14Q1]f;O2Q15g008QS1`Q1Mf:O2!x|$3!tj,a!tg$5Q1`Q1Og008nS1bg00:?S1cg00:[S1dQ!s%&1Q1!ts$e!s-&f!s-&g!|U%;;S1h!sL$5p,1Rf0O1g00<Mf0O1O2i211ypB0121S1iO1S1jg00=]S1kfB!zW&!z2$fAf@f?f>f=f<O9O4O1!{b$>oS1lfA!s@$;f:O5!s<$@FS1mp,1R!{A'BfAf;O5!uX'!s+Yi221j!{u$2i231u!s1$3i242mn!s2$4i252mx!s2$5i261c!s1$6i271q!s1$7i281p!s1$8i291!s^%9S1ni2:1f!v#$:Q!#4B9!x6$0g00A]S1oQ19O3Q1>Q1?Q!~R&CQ1EQ1\Q1^Q1ag00B<S1p!s\%Q1oQ13!xr$8fAO2S1qO1S1rO3!y4'<g00BcS1sQ1<Q1qO2S1tO3S1ug00C@S1v!sl$!tS&!x2$CeS1w!se%O1!sD$0g00DE!sx'w!#3X$w!xX$!t6%0f1f0O3g00Db!s1$2O3!xl%i2;1x!s1$;S1x!t}$<g00EES1y!tn%O2S1zQ1r!s4$sQ1<f!|\$!sX%{Q!uG%|g00E_S1}!sL$0!vW'3Q11f0!sS%Q1wQ1{g00FDS1~Q1q!s%$!t3%qO2O<S20O<f9O4Q!us$G1S21!v3$!v[$BO2S2!~|$!#3h$AQ1<Q2!#6K'!ti%!s7$S23Q2!|f$!}W%Q22!u=$!sO&23!}s$!#3p$s!t/,CO2S24O2S25Q11p-0!s%2!y+2g00GSS26g00H3S27g00H_S28g00IKS29!sI%J4S!yo&oO2S2;Q!s?+]S2<!s1%KFS2=!sJ$@!#4$&2>Q!s]$g00KgS2?Q!s%/1oO1O1S2@O1S2AO1S2BO1S2!u6$DO3S2EQ!t%$Q!sl'Q2!v[$FO3S2GO3!xv$LFS2HO2S2IQ26Q27Q!s/[g00M2S2JQ27O1O3!s$1g00MRS2K!sC$g00N2S2L!t`$!s+,g00NPS2M!{5$f3g00NnS2NQ11f5O2S2OO4f2Q!sF&O4f!sc0Q!sO%!w}$Pf5!sM-!s2-O4g00OLS2Q!s7$g00OjS2Rg00PNS2S!s;'Q9S2Tg00QXS2UQ2Ug00R8S2Vg00RXS2WQ!sQ&Q2TQ!sG$Q!sB$S<S2X!sB;`S2Y!sB:TDS2Z!uv%ToS2[Q!||'2\g00URS2]g00V9S2^!sL%V\S2_!s1%W?S2`!sW$G!yI+aQ!sj&!#:^'2bO3S2cQ!sQ&7O2S2dO3S2e!v0$WbS2fO7S2gQ!ts9Q!tn$Q!t8,U!s}%hg00XBS2iQ2eO4Q2fO7O7Q!u{9!t%Beg00XiS2jQ2\!sq&g00YPS2k!s]7f7O6S2lO7!sM$Z4S2mQ2UO1Q2R!tKV\Q2iQ2h!tF&Q!srC!t1WdQ2jQ2a!t1&S2n!t4,X!t4m!wg%IO2S2o!uJ$!vj'S2p!t?D!t$FH!#B3$2qO2S2r!t0$!z%%MO2S2s!t;+tQ!w}:8O6S2uO7O8!uW:g00ZVS2v!tZ9pO6!u=,!}>8!uT<!t^99O6S2w!v1Y!uv/VO2S2x!uv+yQ!u[$7!t\R:O6S2z!t\eYO2S2{!t\+|!t>;;O6S2}O7O7S2~O7O8!w_%!{eB!uIP<O6S30!|'Hc!u#'31!};/!s`Ci!s`,O8!s$%g00[:!s],VO2S32g00[\S33f0f2Q1yg00\NS34g00\nS35O2S36Q12Q!s9$]Nf0f2O2Q35O3dg00^!#=S$<f1O3S37O4S38i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#Aw$@i2A4__x!#Bj$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__p!sl%Di2E4__p!sl%Ei2F4__p!sl%Fi2G4__p!sl%Gi2H4__p!sl%Hi2I4__p6!s4$I!#@rC!#BJ/14Q15f!#9V-39f0O2S3:O2S3;!#M1%4Q3:!#BZ,3:Q1<O2f5!#RV+!#S$$3Q1;f2f3O2S3<!#ON+5!#R6$3=!s9,7Q1MO3S3>f:!#Jg&Q3=g00^YS3?!#MR%3@!t{%f;!s_0VO3S3A!#TQ$Q1:f<!sD0YO3S3Bf=!#P86Q1:f=Q1;f3Q15f4!um/CO2S3D!#PF'!v6$5!sG/E!#PF0!s+212?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0!#Vd%E!tP+@Q1[O3S3FQ1Q!s9&CfDO3S3GO1S3HQ3G!sP,OO3S3I!s6&!#Vx%3Jf1fAfC!#OY$Ef2f3f6f<O?i2J7__arith!{4$Ji2K2z0!s2$Ki2L2H!s2%Li2M3Ef!s3%M!t'&AQ18O3g00_6S3Kf<!#Wk%g00_VS3L!sL&!s=&3S3MQ1QQ3MO1O2Q!sE+=!sE+N!sE$NO!#Lz$1!#Xc&3S3Of0Q3Of0i2N1E!{B$Nf0O1!sV$OO1g00`6S3P!s^&?!s^&p,3LMCf7!s5$Q!#Np7EO2S3QO1S3R!#Np,!#JU%3QO2O3S3SQ!#Nc2Q!#N^-!#Mk%Q1zQ3RQ1{Q3QO1Q!#M@DQ1~Q3QQ3Q!#M;%!t=$<O<f=O4Q3SQ!#M3-FO2S3TO2S3U!}j03T!#M61!sK%VQ3T!}Z/T!#EO$3W!sR&3V!#M9'S3X!#M</G!s;%Y!#M97!#3K9!s%$!#JN%8!#Lp$!#K_&!#LE'CO1S3ZO1S3[O1S3\O2S3]!sR03[O2S3^!s`,1o!||%_O3O3Q2HO2S3`!t6&!s/>!tQ+3^!t-1ZO2S3aQ!sv0b!sd'b!t#E!s/u!tL}!swa!x4,F!#Py3AO2S3!}L$d!vd+e!spE3aQ!sW-f!u0F!s{=!seHb!seX!tC'!ux,GQ3c!u-+g!sE4;!v?,3^O3S3h!sS+i!s{'!s/+g!s/4!sJ>e!sA=i!seFi!sej!v05EQ2F!u[+j!s`=!s8+j!si33d!si/k!t9=FQ2E!sN+l!t#4f!s84l!sr3!t]6f!u%=!sSPe!s/=!|rF!t$,f!s\O!t$}!u<~!u<4!t:Y!s/~!s/~!s/~!s/~!s/~!s/N!#bT8!s$~!s$~!s$~!s$~!s$7Q!#fo%Q!#fj3!#f,%6O2S3mf7!#ey+S3n!#fcC7O2S3of4!s\/pf3Q2OO4O4Q!#f\%!#Wf;!#[~P!#aoB]Q2^!s2$c!#^c,!#Oe%qO3S3r!#b5'w!#dKY3rQ!#dF-Q2z!#\J$!#ZFAv!uGV!#YF$!#c,'3s!#_W-!#bpU3q!#Z?/!#e1w!w<+!$$d'3tO2S3u!#d003v!#d0C}!t8B^!s+,3qQ2bO3S3wQ2dO3!t9$!#kZ%`US3x!sP$s!tk'JO2S3yO3!s6'XO2S3zO3!#jS'!#_]E!xTP3vO6S3{!x&`2bQ2jQ3z!x&4!yXE3w!#_x,!xcw3q!#jn/!#jkY!y%FtQ30!#h}=Q!w&/!#h_f=O6S3|!s[<y!t]$S3}!#h&S>O6S3~!s[<!#gJ;?O6S40!zb$!#gGJ!#61B!yk-S41!#h>p@O6S42!zbE]Q3q!}4+!xtD!stE!#62+43!sVBa!tL2S44!#i/&!s$'Q32Q38!#g~$!#gr$!#gi$!#ga$!#gY$!#gQ$!#gI$!#gA&O4__x!#fS$Oi2P4__x7!s4$P!#gU$!#gM$!#gE$!#g=$!#g5$!#g,$i2Q4__p!sX%Qi2R4__p8!s4$R!#[&P!#gU139f2O2S45O2f7!#\\'45!#g8$8!#g8+f1f2O3Q!#fK'46!s>&4Q15f3!#e1,47!#_n&f6!#cA$48!#f$%!#]|$4Q14f6!sX,f4O2!$5i&Mf9!tF&!$62'!sr&7!sr&9!tR-:!$84-9!ty+6Q14f8!ta/;!#fl0Q1;f7f6O2S4!#h<,9!t0&!#iN,=!#iN$4>fA!t]+4=!tP-?!#iI%B!sZ0VO3S4@fA!#iI&C!sD0YO3fD!#iF8;Q1<f:!s[%EQ1Af7f9!$;v'Af8!u[%Af9!#jM$!#i8=!#iPZO!s+$P!#i\F!s+$Q!s+$R!#ih%!$As%C!wQ+D!#im$4A!#im+GfHO3S4BO1S4CQ4B!sP,OO3S4DQ1;fFQ1_O2S4EQ3J!z>'!#cd%IO2S4FO3fEfBfFfGfI!#j0$Cf2f4f7f8f9f:f=f>OG!#j,$!#j#$!#iy$!#ir$O2O1!$56%Nf0O1i2S1si2T1en200112S00021012T11129!s\$SQ3MQ3KfA!$3o$!#is'A!yL&GQ1QQ4G!#j80B!sC&H!sC$HO1S4I!$>?-!#fS$4JQ1lfEfCfBf?f>O5O!$4|$f!{b'C!sm&Kg00a8S4L!|V$`!sj%f?!|M$p,1R!$BY%2qO1S4MO1O1S4N!#yk$4OO!}4%!tK$4J!$F,$<O2i2U1z!v&$US4Pf5!#k\$:Q1;fCQ!$@r14fF!}m-@!}m/?O2fCO!$79,fD!sd5G!sd-A!sd/@O2!{y$3!tn+!uU,AO2Q4O!{l%!v3%4E!s|0J!s|-D!s|/CO2fG!s|%!#mP6KO2S4QO1S4!#mP54QO2S4SO3S4T!#mSK4RQ1{Q!sz%U!#mVI4QQ4!#mV&4QO2O<S4VO<fCO4Q4T!#mY/LO2S4WO!$;f0!s7%!u3%s!s7'S4XQ4W!#mV,4WQ!$;f,4XQ!$;f7MO2S4!yD$ZQ11f=f8!xz+K!x<5N!#6`-[fH!wA/GO2fK!#7l%!#n6I!#a{'!#bB+h!#bB,4\!sN'!#f@4!#f=']O3S4]!s=4aO3S4!#ma'D!t,'_g00aVS4!#J<%b?S4!#I{$MO2Q2;O3O3S4a!#S7&HO2!tP3!tb+!u%0!#e9'!#d/&!sj2!#X`6!#T>=3mf3!#S},!#T163pf7!#SjJ!#M]J2o!#M]$4bQ3z!#M],Q!#MX+dO3S4cQ3y!#ME'!#D`B!#IM-!#JzVz!#Rc/!#Fm`o!#R^~!#R^$o!$8i04d!#L|~2w!#L|x!$4d<y!tB$S4e!#La=}!#LF=3!#L'r2d!w1+f!#Lzfy!#SgU!#W}+4g!#JYf!s+$O!s+$!#JI<!#ImD!#7^,2!#7^-h!#HL00!$1~%!#I8&4!#?`%i!s6&6f3!sB+5Q3C!$2B$6f5O!$]O,8!s[&j!s9$Nf=!#Gb+j!#Gb'!#G_%>!sJ$W!$1W$Q1:f!$_t$Zf@!#GH8C!#GK%;O2S4kQ49!#F|~!#F|2!#Bo'KQ1[O3!#FR+NfOO3S4lO1Q4l!sJ,OO3fLfMfJfNfP!#E}$If5!#Eu$fAfCfDOB!$1&&V2ZC!s2$Vi2W2z1!s2$Wi2X2H!s2%X!$1//D!w&&mQ!#D<%<!s+$!#At30O2S4n!#Aw-!yI$2!#AI24WO1S4o!#A?-4XO3S4p!#A4LoQ1{!so$!#A1JWQ4W!#A1&W!$/a%DO4Q4p!#A-%!#?s$q!#A#0Y!#@V+ZQ4Y!#@t-Y!#@t/Z!#@t'S4r!#@w/N!s;%sQ11f>f9!#@t'L!#@t4O!#E4,I!|9/HO2fL!#Fp&1!#=m&!#=_+NQ11f!|r$t!#='+!#3F?!#<M-!$Cu$OO2S4uQ2\O3S4v!sB&4v!sQ&2dQ2{O3S4wO3S4xO3!#h[0!#3u?Q!yD24JQ15f0!#JK%yO2S4z!yG+112?f0Q4NO1S4{!#Mm,V!zd%!z^/fEf0O6i2Y2J!$8y$Yi2Z2ZJ!tE$Zi2[2_!#W{$[!$]<$n20010!s#$12!s/&i2\1a!sc$\Q1lfFfDfCf@f?O5S4|g00bhS4}!s=,f0O6O6i2]2Q!yz%]!$8i&4KO1S4~Q3K!#MZ$2Q3LQ4KQ4~!s1&m!sL$mO!v'/lfHfFfEfBfA!#NI4E!}-%50Q!#ND+Og00dBS51!#NB$!yM$I!#Rc$!#6g'52!}7$4P!}/4FO1S53!#KH5FO2O3S54!}7L53!}7$F!}7MFQ4F!}7'F!}7&AO4Q54!#K?/JO2S5!v%$!}>-55O2S5!#[M%!u&&!s:%7Q55!}L-55!}L/57!#KB+4SQ11f<f6!wF&!#Zh%I!sS'fGQ14fM!ve,!#Ze'!#^%@!#Hc2d!$4h&@O2S58!#Jq&59!#Jh3!#I+,2;O3S5:!sS+;!sS&!s/,!se5G!t@'c!se&<!se+=!s\'=!sn<!s8?;!#|8B!#J`2NQ11f2O2S5>!#wQ2O!#wG/5?!#J~-!#J`D!#nzbaQ2i!#e;+S5@!suad!#K`,!#rX%5A!#IK~dQ2j!u6,!#IH~2l!#IHxu!#IH>l!$X+?w!#ne>z!#IEO!#JO<!#kjD!#I_'!#HjK!$a?$!#R>-dQ2aO3!yH$!ss'!#Hyf!#l8<!#keA2Q11f!$nw$S5B!#h2+5C!sB&2f3O3S5D!s5'!#HM'3!#HM&49!#HS+9Q1MO3!$SV,4:!$SE49!#hz$5E!$SE79!$SE$5F!$SE?Af5f4O!$UQ-!#;I%5f6!#;I-!$S7?!#HmH!#h_;!#hM0H!#96'I!#Hv1LfMO3S5GO1Q5G!sJ,OO3fJfL!#Hp$HfNf8f;f<f?fCO?!#@|$i2^2U!#Hn$^!#A&4!up,52O3g00eSS5H!v''!#He1OQ!#>g$f0O2O2S5IO!#Hf,U!#IE84n!sK1!#?&155O1S5J!#?&-57O3S5K!#>zLJQ1{!so$!#>zI55Q55!#>z%55!#>z%BO4S5LQ5K!#I6&QO2S5M!#I60Q!yA+4SQ4Q!#I6-Q!#I6/S!#I6+5NQ4XQ11f=f7!#>k0J!x[+HQ4[!y{'S5O!#H`4!#;&$!#H[N4vQ4v!#G~I!wt-J!wt&!$X{%J!yN<!#Da&<O2S5Pg00eoS5QO6!#iP&!#iF$!#Ds+R!#H&$_1H!sg$_Q1lfIfGfFfCfBO5S5Sg00gHS5T!s=,f3f0O7O6i2`2C!x5%`!#GF&50O1!#FG'g00hbS5UfFO1g00i?S5V!zg$GO2S5WO2Q4Pg00jOfG!wI&<Q!s=$!x`%5MQ!wl25O!#5J1!#WH?!#C=34!#LS$!#B/$^Q58O3S5X!sC1!$Va,3\O1S5YO1S5ZO2S5[!sD,5ZO1S5\O2S5]O3Q5]O3S5^O3!sr05XQ2;!s:23_Q!sN$!s4+!#C\$_O!#fN+S5!$@<&!s/+!#hg2!$~8'!%6g'!%4S$K!%2h$O1S5a!s/$2!uj32EO3S5b!$WW'!s|/>Q!#i/&khS5c!s1%lQ!t:$!$6-$g00m2!tP-!y^,dQ17!s<'<O2O4!};$5b!t4$!tR%!#j%%6!%8d&!u/%J!u%'!t|-3_!tn&!v2-e!x;@]!x;&f!wG1]!wx-!x;$gO2S5hO3Q5hO3S5i!wx3f!wx9iO3Q!wj0!w^:>!td1a!$Px%;!u|-!vv$Q5dO2!s}$!uV+j!xb<!sy2!u_%k!zt65YO2S5lQ5[O3!s'$S5m!uW3k!uW9m!uW3S5n!t_'!s/+!tq4!s/,e!#JkR!#nM08!#nM0!s=%o!%&m-S5o!$Ch-Pf3!#K]/8O2S5p!sn/!#nyd\!#k205q!#EWC!$<N84gO6S5r!sdZ!trA!|a%UO2S5s!#gR05tO6S5u!#Ly_3y!#Mp/!srauQ2iQ!#M_~!t1$!#M_,S5v!#MbY5t!s_D!w\FGQ3tO1S5wO2S5x!wd$!%%+&!sfHH!sf$O2S5!wM$4u!#Kh'!#O%<!x_/!#qKj!ty?!uN&!%$\&Q!$~`$!sq;30!s@<|!t6B!uy$!#cJ%[O2S5z!v+,!#P0K!#qzE!x]W!td%!%<6'5{!#rI03~!{UF!tFW!#sY$!y,'Q40!t6\!$A<B!$Gi%!%89&5aO1S5|O2S5}!#S=R!#>I$!#hH%g00mSS5~!s@$dO2Q2a!#8{$!#GD,!#uI0!#uOji2a4__x!$@@$a!s+$!$A$A!s+$Q!#EVP!#s`$1O2S60Q3J!#tY+48!#T=+6!#TY&8!%$p$!s2$7Q15!$?y-S6!$4:$f8!$AL'!sN$:!#U5$63Q1:Q4!%VO&>!$:Y$64!#S`'6!$A`,65!#Tf%?!s[$@!#up$Q1:fA!$>x%!sk'[O3S66O!$>X<6O2S67!#N'%!#S4&<!$6x$!t'$k!%#X$:fGQ1;f;Q5|!t:%!#Qv,5Uf:O1f;!#sV,1!#w#L!#w9`a!#U\@!s+$!$?=%!%%y&!%#w%S68Q1;fOQ18O2Q1AfIfO!#PG'KQ1Y!#U|-MfNO3S69O!xY'J!wg$Q69fJfKfIfMfO!%#8$!#M7%MO2fLf5f6f9f<f=f@fCfDfFp,2MCOI!#Oj@!#O/%5Sg00n6S6:!#Nx4!#Nr+!$?F/1!$?F0!sL$]!sLCi2b2U!tC%b!xF&!$?0%bQ1cQ1g!{o$jQ1kQ1o!%U</B!%U>+!%U<&Q1lfB!s;$<!%Tr$Q!%U2/Q1ofBf<O5O2ei2c2EN!tF$c!tx$V!s+$^i2d2S!}j%di2e2ZR!s2$ei2f2Hj!s2$fi2g2H!s\%gi2h2Hu!s2$hi2i2Hq!s2$ii2j2Hn!s2$ji2k2E!%T`$k!s+$!#Y,$!%5S$!%5K$!%5C$!vx%!$M+$!#3b$9Q10Q1n!#3%<2Q10Q2?!#y&$!%U=@!#ZD+2?fCO1Q!%U&-5Q1w!s;%!#3:&Q1tO3S6;!#ZQB!ss'1!#wW%!#3z+<!u9$;S6=!t'&!#Zk%0!#Zk+2?!st$wQ6=g00oPS6>fC!tY+!%Sp$!sa%2O<Q1rQ1|Q!%Sz'6;g0104S6?fD!#UX'1wfD!u5$!#[8$24O!%T-14!#Zo'25Q24!#[5,24!#[5-25Q!$?;7DO2S6@O2S6A!%,h'!wZ0!#N?13c!s/&58!%'o-!#La+!$i2>!%Pq%4!#Ko%3O2S6B!%Pl@!sY,PO4S6C!#pk/6DO!$i,rg!$Xo:6O6S6E!#l'=l!#FGI!%O'%6F!#Kj/O7!#Jra!#Na%h!#Kff!$%7%hQ2bO3Q2iQ6F!s}4n!#?d]!#?D&!#>o5!{B$3;!$5N$:f5Q5B!#;k'<f3!{6+3C!%@Q&3f4!#;m9!#;C<!#;'%f0Q!%6q&f1Q3TO3f!}X$HO1!#7<$Ff2!t-$9!#9\,!$Qc%i2l4cstr!s4$l!#9d$Q1;fA!%<S'10Y!#3k$fD!$LE'Q15fB!#k|,2S6GO1S6HO3S6!%>R%!~S&!}]&6GO2S6JO3!#4hAfD!s^+y!sk,O2S6KQ6HQ6J!#hHI6GQ6G!sj&6G!#hH$!#6j/!t1$3Q22O1S6L!#6r1D!#6r/23O3S6M!#6rEDO1Q!#6W$D!#6WAQ6>!ua,6KO<Q6LQ1{!t^$!uYJ22Q22!uY&22!#j{%:O4Q6MQ6?fE!#6|-E!#6|,!x0+D!x01N!#7;1!s7%!v4%s!s7'S6OQ6N!#7F,6N!#7F-6O!#7F7Q15fE!t</O!{d%UQ3XQ3YQ11f9!$'g$!#G'&F!#G'%P!s9,EQ1MO3Q4D!#F/+QQ6PO!|}'4B!sR0V!sR&!tx%4C!sC0YO3Q4A!#G+-S6Q!$PU0!#J%A!#9G2h!#aX,!#av$G!#a\%!#_e&6R!s[4!$P=&4^Q5:O!y}$S!sS&T!sS&!s\+!s8Q!sSF!#cp458O3S6UQ3_!u&+V!s\'V!snE!uq,D!#dO&!sk%W!sP4]Q6S!sE+X!t24!s/+!s`'!sJ,!s85!sA5!sn5!sJ4!tY+58!$Tr,_O3S6Y!tg+Z!s\'Z!%,9j!#?=8!#>\%2!s625Q3oO4!#dR23n!%$uuw!#^=I1X!#73$[!$%`+5AQ3uO3S6!#>B+!#XJW6\Q!%$uV!u^Q!$+gE!uN-!$2P%u!$+-$3S6]!uYb]!uY2!tZF!#B8N!$QGb!#Af$d!$57$6^Q2iQ6[!#BhI5v!#^OZ!#f/w!#b<%!%gz'6_!$}`A!#e=[!$}E=!toF!#e='!$WN$!t3<~!t3_{!#b--!#e2&!ue+3sO!$V?~!$V?+B!#_`^SQ1:f7!#=X%!$%2$5!$Vd/6`!#NH$a!#@'-a!$%m$6b!$y]&!sm$!#>G&2Q14Q47Q3CO2S6c!s_/c!#@d,f2!#?s%d!#I:,2O2S6e!#A,%47f9O3Q!$x7$!$x&-;!$x&$6ff@!$5z+!$wv&A!sN0VO3!#`D+B!sA0YO3fC!#@;-!th+6f7O3S6g!#_-u!#_$K!#B2&[O3S6h!#^`+HfIO3S6iO1Q6i!sM,OO3S6j!%g3,8Q15!$pn-S6kO2S6lO2Q6dQ56f2fFfHfJ!#L:$4Q1wfLO1f3f5f6f7f8f1OD!#LG,d!s+$!#^}-!$w>-!#LQ%O4Q6Ip,2LRfC!#J5'fE!#LO/C!#GE0mO1S6n!#JG+w!#H0$!#G@$mO2O3S6o!#LLBE!s^+y!sk,O2Q6nQ1{Q6m!#IsK6mQ6m!#LN&m!#Is%0O4Q6o!#LU/F!#LU$6@O1S6p!#LU1F!#LU/6AO3S6q!#LUEF!#LU'F!#LUEF!t9+!uj'F!#\%%6p!ul$@!ulM@Q6@!ul'@!ul&<O4Q6qQ6?!$39,1wf!${l%!#K%+!#Lm2H!z1/rO2S6s!#Lp2s!#Lp2sO2S6tQ6s!#32-s!#Lp/t!#Lp;I!t?/u!#Ls%f;!$uW'!|D%!#3r%v!s9,G!#Lg$!s3%F!|P&w!#Lt/v!#Lt'!sL%IfJO3S6x!sk0VO3Q6wO2S6y!u3&QQ6x!tK/G!#i[%!t8'[O3O2S6z!#4$-!#7I+!$;B3LQ11Q!$Oq$!#]s+{!#F%Cn!#u9Zf!#]|:4O6S6|O7S6}!#?+B4fQ2n!#tA$!#;AKD!#:E,;f0!#rl$~Q1:Q60f3O2S70!s3$eQ3!#ob4!#7&0Df0!$aJ%8O2!#58$Lf:fCO5!#5%Ri2m4Ef'!$>L$m!z\+1<!&A;&C!{w$1;!s6-!zO$HQ1XO1S71O1S72O2O2f5f2!y,%4H!y3,A!zE%3I!#:h+I!#^$&G!sM0V!sM&!tS%3!sj1YO3Q3F!#:l2:Q4K!sM,B!{X/A!{X%7!%6k+4~!{S0DfEO3S74!sf0VO3Q7!}=&!{P$74!{P/B!{P/AQ!&Hv2!#o\A2?!#_C$!#o`,FfEfDfCfBfA!#o`'4|O!#oT2!s`%fFf@O5O2f0Q50!u?-!um/C!um$!#x<+Qg011DQ34g011`S75!%3[%O2S76Q35!zO'!ss$34Q75!$d&$Q3!%{k'1O2S77!uX+!sF&!sU+!sG$!sU$!sI%S78Q77!sF,3!&$a'!sF%g012=!sk%f0!$e9/0!$e9&n1m!|@$!#q'$9!tr&78!{b$!&F|%f0!#=r%!#<w+LQ13Q6lO1S79!#<`-LO!#70'lO2O3S7:!#<`BL!s^+y!sk,O2Q79Q1{!t2$!#9rJlQ6l!#9r&l!#9r%7O4Q7:!#<`/MO1Q!%1c-5Q1w!s;$!#<X+4SO3S7!#q{FM!#<X'M!#<XEM!t9+!ub'M!#<X%4RQ4UQ!%1j'7;Q6?fNO!#;u,N!th%qQ4rQ4sQ!#;u4!$nb,S7<O2S7=!#;u17=!#;u17=O2S7>Q7=!#;u,7=!#;u-7>!#;u;P!t?/?!#;u&Bf?!}~/!#bN$S7@!s9,N!|T/M!#3C%A!#;u-7@O!#;u0PfQO3S7B!sk0VO3Q7AO2S7C!#3K+B!tK/N!#3K-M!#;u&7D!#510!#;r7!#;]Pn!#:;H!t:&6~!~;%2O2S7E!#9o4f0!#4a$SfAO3!#9]-i2o2z!s8%oi2p2H!s2%pi2q2z2!s2$qi2r2H!s2%!#mK/!#9m%!sX%_O4Q!#3=$35Q76O3Q5H!s4&34!#6Z>34Q2KQ1gO1S7Ff0Q34Q7Fg012]S7Gg013;S7HQ6rfGO2g013XS7IfI!$#1'5fK!yK/JO1S7KO!u~$LQ1kfM!#7Y-Q7JfJQ7K!su$fFO9!&Wu'!tB%45S7MfIQ7K!$IS$1gg015JS7NQ1f!sL$NQ1e!s/'1Q11fHfKO4fLO4Q6kO4Q1kfO!t@015!$n#-S7OfK!u2'7OO1S7PQ1<f1f0O9O3i2s3mx'i2t3mn'!$'6%;!$tq$12s12tn!#6p&20001S7QQ2J!v[$!s?-100!$&f+KfIfHfEfDO5S7RO!wh$11Q7!v`'fKO!$Nk$!#:T0fMQ7JfEO5S7S!x%$5!$-S%!s]-O2!$\g/!$V[%K!$2J$!#lg-S7T!t-9KO5S7UO2!uL00O2i2u1b!{G$uQ5H!w,$!w5$!y\=7Q!ui&!uZ0f0!uQ%!u:2f0O2Q!tb$!tK7!tF$UQ7GQ7HQ15!%DL-S7VfFO2Q7IfH!x4'6kO1S7W!u^%X!tI$yQ34!#<V-Lf0O3!s@$!s6%!t$$6kfI!sq%KQ7PO2O2!sL$!|8A7Ff1Q1kfP!yz3!%A'-7Y!{\+Q7YO1S7Z!{_$fI!{W1Q7MfLQ7ZO2S7[!{U%Q!{P>KfNO4fOO4Q7O!{P%R!|j1?fN!tE+?O1S7\!{A-!{3E!zr,NfLfKfHfGO5!x;/L!zf7PQ7YfHO5!xO1L!zZ9N!$fB$!zZ/!sw9NO5!zT7v2C!#Y2$vf1!x;1u!t$$7IfJ!#4H,L!w[/]O1S7^!y=%_!#C$$34!uS$!#CE'G!#B8$S7`!#CH%!s@&f!#Ba$S7a!s6&1!s6&b!#ty'7cQ1:Q7b!sG&0!sG$!z@,G!#D9&d!s`&e!#;a%7e!t4,3!tD%7a!s|'g015j!#Ct%1!#Ct8w2b!|?%wi2x2b!&DS$x!uP&7!&d<$w!s+$xf0Q7H!zG$O2S7f!x@%!z<%gf1O3S7h!v&-f!uy&!s4%g!uF+!sG+HQ7]fKO2S7i!sQ0I!{c-<O1S7jO2S7k!#G:&!#IZ=!{65OQ7\Q7OfLfK!$::-PfNfM!|^$!z^0N!z^7RQ7?fJ!z^3N!z^9P!$hE$!z^@!sw$P!z^7!#`$$!v:&YfM!#J#'!v7'P!zZ-R!zZ/lO1S7m!sV+!#Jt1H!zU'n!sF&A!yd%!z9'oQ1A!#Jw0H!z,'p!z,&q!z,'qQ1A!#Jt$!yy+6K!yy?!#Jj6o!#Jj0Q15fQ!uE/rfPf2!tw$Q7rfPO2!uI4I!uI's!vA+11!u'$3S7t!uO'u!s>&1f0O3S7v!sd,!uU&w!uU&x!uU'x!sX&3f2O3S7y!u[,k!u[Su!#MG1T!x'-V!y:-1S7z!%A4,TQ7z!#B[$11fUQ!#;|@1kfZ!#9@2X!vh/{fW!v~%U!s</|fTfS!{w/XfVfUfRfQ!{w1V!#kQ$7}!{%2ZQ7{fR!{z3V!{z9XfR!{zD!sw$X!{z7!#=c$g017KS7~fU!t`$g017mS8!#i?&!s;$3Q7I!sE&S81O2Q7}Q34Q!sK+W!sK%!vkA]!vk3[!vU-82fZfYQ!vr$V!v\'S83Q1lf[fYfXfUfTO5O2S8!#8f$1f1!u^2]Q82fUO5S8!vZ2Y!vZ9[fU!vZD!sz$[O5S86O2S87!#3\3!$Kt&!%Z;$S88fC!%_s'!v9'!#N<+V!#N<$89O2S8:!sK,X!sK/W!sK&;!vnB_!vn3]!vn/<f\f[Q15fZ!s</=fYfX!v},>Q1lf]f[fZ!w=$!$Jk3f_Q8<fW!#Z9%!tm%Z!#qy$8?!s6,!t}$@fOf5!up&;f]!%Bs4`!tW/AfZO!%Bv,YO2f]!%bh/^!sg5a!sg/Bf[!sg/ZO2f^!%bk,!vS;d!vS3b!s{/Cfaf`Q15f_!s</Df^f]!vS,EQ1lfbf`f_f\f[!vS6dQ8Cf\!vS';f`!%j7$8F!uD0d!t1/Gf^O2S8H!uG,]O2S8IfaO2O3S8JffQ15fe!sZ/KfdfcQ!u&%f_f^fR!#[w+g!#qp+8KO2S8LO1S8!yz+Q1wfgO!#W=&8LO2S8NO3S8O!#\,Bg!sa+y!sn,O2S8PQ8MQ1{Q8LO!#\0J8LQ8L!so&8L!#\0%RO4S8QQ8O!#\3/hO1!uH+ffO2S8RO1S8SO!#\E0!sM$!v@'!uT'RO2S8TO3S8U!#\PEh!#\P'h!#\PEh!tD+!v,'h!v,%VO<Q8S!v/$R!v/MRQ8R!v/'R!v/&^O4S8WQ8UQ6?fiO!#]9,i!t9%X!%C}/hO2S8YO2S8Z!#\{/8!%N@+!v6&!sK$[Q8!%NK-8!%NK/8[!#\{'S8\!$P//iO2S8!zb$!%7?$!#^Z0j!zf/!{b$`O2S8a!t`1`!t`3!sK$bQ8`!t`/`!t`0b!t`-c!#^`2k!tE/dO2S8eO2S8fQ11fTfA!#7=-h!#6p-g!#4q%gO2S8hf\f!#]l&;fj!#454m!t4,fg!#42-fO2fj!#4s$S8if_f\!t@/l!#8p%j!s9,k!tS/j!tS&kO2S8l!#`'+8jO!#`'0mfnO3S8m!sn0VO3S8nQ!sd%o!v\&QQ8m!tQ/k!#`--j!#`-&8pO!#`-,S8q!#u$<!#tkf!#t1D!$R/E6^!$47&8r!$8rA^Q!&o4-!#u0RS8s!v,,6~Q!#tx$!}9%6!{#$;Q6`Q47O2!#u0BS8t!#8^$p!#u3,pf^fg!#u35Vi2y3S!&fD%yi2z4z13!$P~$zi2{4H!s4'{i2|4z1!uD&|i2}4H!s4'}!#bo4f>Q!#6\$!#3Y/8XQ8ZQ8\Q!~+%8aQ8cQ!|F/!{|+!{>+8q!y:]!$6xV{!%gR08uQ43O!%I@C8u!ydB!&34$!y4/!y2GS8v!ut&1!$lE/!'D='1O2S8w!#4s'!sF'!s=$xQ1Af1!yT$!yI-!yC+S8yf0fpfjfe!#h\0!y-%!y#%!xw%!xo%!xg%!x_;!x]p!xZ3!%^d-!$AyC8r!v{CS8z!vr$;!':+%S8{!|y&39!vI1S8|f0fmfdO2!vAefX!x8'Af`!x2+Q15ff!#9G-}O2O2Q3Kf1fg!&+^-1fgO3S8~Q1QQ8~O1!sB/2fhO3S90Q1QQ90O!#JL%!#DW&3O1!#8c$91!#H,'3fiO3S92!%=x$fj!ti,e!ti,8!$<$%Di2~2H!'Jr$~!vb$!#4M$Afdfj!sS%jQ8_!sS$!#RS$i!sv$!t8$0!tJ&!$ki$US94f@!th'kO1fa!$ok%~f4f0f3O!$ky$T!%?m&92O1f\f4!#EK+lQ13Q8`O1S95!#E@-lO1Q8bO3S96!#E5Bl!sV'!#B-'l!vo$95Q1{!t&$!#B%J`Q8`!#B%&`!#B%%WO4Q96!#E//mO!#E/,kO2S97O1S98!#E/1!sM$!#E/197O2S99O3S9:!#E/Em!#E/'m!#E/Em!tD+!v#'mO!#zY$98Q1{Q97!v%L97Q97!sn&97!v%&cO4Q9:Q6?fnO!#E%,n!uV$!#D~-mO2S9;O!#zx0!s7%!v>%s!s7'S9!s-$!#CA+9;!#CA-9<Q!$n%7n!s8%!#Dr3o!}2-9=O2S9>!tT3>!tT3>O2S9?Q9>!tT/>!tT0?Q!#|N:p!t?/!$Dh%1fY!$<Y$!#B['!#C9-l!#C9$9AO2S9Bfa!$;w$:Q1;fo!#Df4r!t-/CflO!#Di,kO2fo!#Di$fdfa!t@/q!}]&D!s9,p!tS/o!tS&E!#}h-9DO!#Dc0rfsO3S9F!sk0VO3Q9EO!$22+9!ub0p!#D]-o!$223!w|%!s%+!$:\8!$Z03PO4f1Q6B!$YiE!%=D85@O6S9G!$;&Z!&J,G!%<2'O7S9H!$TYC!$Sa+!&JZ&!$O\R!vh046!#7k%1f!wa$Af2!#E7%S9IQ!'0Q%A!$oH$Q1Af4f5O2S9J!#EW3!$Kk=S9Kf0fsfuf?fof;f>fJO7!#<9dO2i302NEpB0130!%%tG!#:V';Q8K!$7$%g018PS9!#<4&d!{i&M!zZ,c!#\t$9!']j&b!{l&O!#k@'9P!{8$MO1S9Q!{r0effO3S9R!st0VO3S9SQ9O!{u/R!{u/c!%_@$9T!tA,!{x+S9U!tE'VQ9MQ9LQ9NQ9Of8f7O!%%4$[Q9QQ3PQ9Uf0f<O1O2i311X!vH$1!sJ+!$OT'c!uj&WO1S9XQ1!%Y3'Q15fc!#3Q-YO2Q!'/k'aQ14Q15fg!sH/!#a9,O3f1!tL%pB!#j{&31Q9WQ9LQ1;Q9Y!#4g3Q8}!#RP,`!#4e-_O2Q9Y!&BL/fh!#\i,}O2S9[O1S9\O3S9]!s}'!#Y&%!#7[$[O2S9^O3S9_!#>]B!#Ye'8VQ9\Q1{Q9[!#;NL[Q9[!#;N&[O2O<S9`O<fSO4S9aQ9_!#>W/iO!#>W,gO2S9bO1S9cO3S9d!u>'5!#Y}%!w3/e!uN'bO2S9!z$$g!#>]Ei!#>]'i!#>]Ei!tG+!#>]&!#[S$9hO<S9iQ9c!v;$b!v;MbQ9b!v;'b!v;%jO<f_O4S9kQ9gQ6?fjO!#>i,j!t?%l!#=N%8]O2S9m!#[$0]!y`+8^Q8]!#Zu-]!#Zu/^!#Zu+9n!#>]/jO2S9oO2S9pQ!#>c'8eO2S9!&,908e!su,fQ8e!t;/e!t;0f!t;-r!#>D2l!x:/sO2S9tO2S9uQ11fUf!$:M/i!#<u-h!#4/%vO2S9wf]!$J,$:Q1;fk!#>J4n!t4/xfh!|c/gO2fk!#\5%9yf`f]O!#?g0!~v$z!s9,l!tV/k!tV&{!#>M/zO!#>M0nfoO3S9|!sk0VO3Q9{O2S9}!#5Y+|O!#]Z0Y!t8/!#\/$9~!#>S-S:!$b`B!$s812E!$uw,:!sE':!sN5DQ!%}1+:!&Gz1!#?]76B!%2b75?!'\40!#?oCt!#>@B!&Faa6^Q2]Q2r!$m1I!&E%-!#YXPl!u7<!%z6]!&D9$~!$i|1!#_{F!%L[$_O2S:!%wu~!%wuQ4!#?A$:4Q4iQ1AQ6`!%uj$;!%v2$S:5Q1:f9!%wB15Ef<!#>y%f=!s7$F!'xc$!#GU-;Q3E!ug$!#C/7!#C;C!s+$!%vTE!}b'[O3S:6!#?:+ofpO3S:7O1S:8Q9AQ:!$lo&oQ1!'uO&!~~%!#3Y-m!#3Y$:9O2S::!#@v%:;fmfofq!#cM$nfBfFfLf_f1!%v|&!#Du^Q!#<~$!#9o/9lQ9mQ9nQ!#8W$9qQ9rQ!#7>-!#6t'!#63':!$ouK!#3q16U!%fB%HO2S:<!#4A2:1!#4'E2P!#4'-S:=!#4-+of3Q3m!&Thp!$y\%:>Q2aO3S:?Q2!&Tk33qO3S:@Q2o!&%u'S:A!#3SCt!#53_!&Tn%!%dd':B!su`!&1A%u!#6&I!#4e:wQ:A!sd]z!#QjQ:B!'cp\}Q!&yU>!${t=|Q3~!$z=5!yiL6^!yi&C!yi&D!yi,:@!%$l&!&[x%:E!&0`5!${D~!${D/!~DJ!#B`-!%NC-:Ff1!#B`-2O!']W$:GO3Q3>Q49!%D@$!%[]$f;!so0!'\1,f5O2S:!$'K,6!&v`$S:I!#Ed%f=Q!%[a01W!%[a0Q1ZfBO!$z95!#NJ%6!$3x,!t^%!t:'8!s3$f9!uN/J!&18G!#9hH!$zjMf0Q:6Q!#9Y':;Q1;fnQ1_O2fmfo!#9%&jfkfqf<fBfFf_f2f1OC!#91d!#SP&OBQ!$2$@g!$2$/!$/t/!$<l,Q8K!s=%_f^!$1a5gQ8Kf_O5S:K!#k%&!s[$}fdQ9Yf`f_O!$go$!tY@i!tY09ZfffeQ15!$2A/:Lfcfb!th'!#ly$!tY0iQ9ZfaO5!$=,&f0!t>$`Q1Of_!&p]%S:MQ4}!tm/f;O6O6!tnBh!vI1}fe!sf%bfa!vI+:M!t`4hQ8}f`!vT$!&tl1`!t^&!v9Ej!$6n2h!v2/Nfgff!x&&!v9>jQ:Nfb!v9,!#WS+i!#WS+9ZO2S:OO1S:P!#n|-iO!#WP&:!v`$QO3S:R!#WPB!#TO'9hQ:PQ1{Q:O!#T;K:OQ:O!#T;%:O!#kx%TO4Q:R!#WJ/jO!si$8YO1S:!$4z2!sC$!vI'Q8[O3S:T!#W/Ej!#W/'j!#W/Ej!t9+!#W/&jO!#nf$:!$4l$Y!ulL8YQ8Y!#qi&Y!ul&`O4Q:TQ6?fkO!#V{,kO!#nf+9oO!#m-1o!#63'9pQ9o!#l{-o!#l{/p!#l{+9!#Pr$!sx%t!sx3t!sZ,uQ9t!sx/t!sx0u!#mu;!$2U,S:U!sH%1fV!#U~'!s5$j!#HF-i!#HF%VO2S:Wf^!%Re$:Q1;fl!#VQ4!#p>-:XfiO!#8j,hO2fl!#VQ%:Yfaf^!tC/n!#VQ$:ZQ9B!#IT&[Q1QQ:ZO!#V5&:7Q!#W%-VO3Q9AO2S:\!v$%:8!sF0YO3Q:6O2S:]O!#mG:1!#mJ@5?!#Tk1!#mJG!%B-D!&_6%u!&ty$:^!s7&!s=,aO3S:_!&Pm,{!#I\&jQ2o!#FE'`!#G<`y!#G<1a!su+:`!#Ap\!w#3!#6[$4n!#6y+!y5$bQ!%=C$YO2S:cO!#@~%Q3=!#74-!#n;$!s^'!{X$5f4!s[$!sX$!+CE4!#?%=f0fp!#7<1tQ15!#uk/:dflO5Q4Nfk!#8X5t!#8X/:dfqfpQ9=fnfm!#8I$f;fG!#o&fQ1lfgfefdfaf`O5Q4}!s5,f<O6O6pB2131!s+'012Zi324C137pB0132!&ck11!&ck+!t0$\i332MN!sR$3i342M!#lt$4!s^CQ1;Q84Q85O2e!tF$!&cz'88O1S:ef\Q!$Rg/f[fTfH!#;5+]!#kb,2O2S:fO1S:g!#;5-]O!#;5'fO2O3S:h!#;2B]!s^+y!sk,O2Q:gQ1{Q:f!#8PK:fQ:f!#;>&f!#8P%HO4S:iQ:h!#;A/^O!#ke,\O2S:jO1S:k!#;K1!sM$!#;K'!uN&j!uN%l!#;SE^!#;S'^!#;SE^!tA+!v#'^!{?%mO<Q:k!v+$j!v+MjQ:j!v+'j!#>D+S:nQ:lQ6?f_O!#;Y,_!t9%o!$'D/^O2S:pO2S:!#jK0:pO!$%q0!sK%rQ:p!#:z,:p!#:z-:r!#jV+:s!#kk/_O2S:tO2S:uQ1!$'P3!$Tg-:vO2S:wO2S:x!t`1w!t`3!sK$yQ:w!t`/w!t`0y!t`-z!#<_2!$UE-:{O2S:|O2S:}Q11fI!&P`$!#j0,`faO3S:~!s8,^!#;,$!s3%]!#<z$;0O!#xm+:~O1S;1!sX0Y!sX/[O3S;!$[_%S;3fS!%?A$!&Q~+!$L0'f^Q8GO3S;4!#<o%;5fUf!#yu/!$L$$S;6!s9,a!#>l-`!tp&7O2S;8!sm%Q1QQ;6O1S;9!uc0cfdO3S;:!sq0VO3S;;Q;7!uY-;:!tQ/a!#{H$;<!tA,!uY$!&[p1S;>Q8sQ!$F,&fQ18O2S;!+&~$fffTf]!$F05^i353S!&{>$3!sE%o!s+$!+6=$q!s+$!%%Y5f4Q!~}%!{}0:oQ:qQ:sQ!zP%:xQ:zQ!xj/!wU+!w0+;>!#V7%!$@4T!%AGS3O6S;@!$EVj!$L<'!$EVIDS;A!#Xs&:Q8{!#XL$:Q!$E1&39O!$E16DS;Bf0Q;?fff]!$E25^!x%S!x#lQ8zQ8|f0fcfZO2!tgef!$},$:Q1Af\!$CX/\!#3[,;C!|8%!#<L&_!#<L,<O2S;DO1S;E!#<L-_O!#55&;DO2O3S;F!#<LB_!s^+y!sk,O2S;GQ;EQ1{Q;D!#9IK;DQ;D!so&!tO$<O<fJO4S;HQ;F!#<O/`O!sl$:pO1S;I!#<E1!sC$!#<E':rO3S;J!#<=E`!#<='`!#<=E`!t9+!up'`!#Pj%;IQ1{!tj$!#<:JpQ:p!#<:&p!uo&VO4S;KQ;JQ6?!$;z$!#<:&a!w$%L!#<:/`O2S;MO2S;N!#:X/;M!#:X1!sK%OQ;M!#:X,;M!#:X-;!%w>+S;P!#<:/aO2S;QO2S;RQ!#<:18CO2S;SO2S;T!tQ1S!tQ3!sK$UQ;S!tQ/S!tQ0U!tQ-V!#<'/9Y!s<%WQ11fK!&5M$!#94,bfcO3S;X!s8,`!#;q-_!%GO%S;Y!#9>+X!#9>-`!#;n-_!$#,&;Z!tD%[fUf:O!#;n/b!#;n'`Q14!$Mm/;\!%GE';]fWf!+m4%9PQ9VO2S;^!%R~B!s+%4t!%rM32Q5>O4!&2f0!$WAv2oQ2]!%lG-!#|$?[Q2]Q:E!#8?'!#98'6|!%S8Y:Q8w!$VQ%<O2O2f3!#O79DS;_!#yU&!#O'&<O!$Q9%;`f<fhf;O4!#6}d!tq$!$=n-!$^'$O2Q!$=i'!'7M$S;a!yl,Y!#AD-X!#AD%bO2S;c!y7'd!zJ$aO1S;e!{90[f\O3S;f!st0VO3Q;b!#AD-f!{+/Y!#AD%g!tA,[O3S;h!#AD-Q;aQ3PQ;cf2!+pp$p!$;w$;efDf2O!#PM$[!$=U4Y!uV&i!{o0Q15fY!{c/jO2Q!#7b$!#4w/;LQ;NQ;PQ!#3J$;TQ;VQ!~,/!|s+!|B+;^Q!#A1A!#?nBiQ:C!{&'!zF@Q1!$VA,4Q6<!uH/k!~,$12?f0fhO1!ycei363_H!$@7$!$W7$[Q;iQ3P!#5l&!$ki4Q;!%h:,f\O!#_0,UO2Q;!$kk%f1!xA/!#n/'83Q1lQ82!#T4$[!%#]$Q86!#m7-;CfZQ;jf\fU!#m7-8>!#i45_Q8<f]!#lG25UQ;jO1!%$2&!#6:%lQ6:!t'/f1!#@,+^!#@,+;CO2S;mO1S;!%j`/^O!#97'mO2S;oO3S;!'CSB!#RU+:mQ;nQ;o!#?tJmQ;!%jR&;!%jR&IO4Q;p!#?q/_O!#UB,]O2S;qO1S;!&H#2!sM$!y_,!#QX&;qO2S;tO3S;u!#@1E_O1Q;s!#@$A!#Br';GO<Q;rQ;t!ujKqQ;!+u5&;q!uj&UO4Q;uQ6!#BT%!#?l&`O!#i[+:!#ha2:!#ha+:uQ:!#ha-:!#ha/:!#ha,;OQ!#?9':|!sx3|!sZ,}Q:|!sx/|!sx0}!sx-UQ11fJ!#R7$!#6O,afbO3S;!%jT,_!#>b-^!#7E%wO2S;x!#6_+vO1S;y!s[0Y!s[/!#>h%zO2O2fT!#@$$!#>e+a!#>e'_Q14!%$|-!#>b&fVfS!#>_%W!t4,b!#90-a!ti&{O2S;|!#7l%9X!uT0dfeO3S;}!si0VO3Q;{!#8}-}O1S;~!sK0Y!t6/[O3S<0O!$Xb3!$jE_!&ncV!&,2$!&-Z+6!#?1%!+dL$36Q37O4S<1!#7x>8{!y5&3!'uj$!&]c'!#?4-f0fdf[!#NafO7!#zUC^!#gX/;Cf[!#5n$XfW!#zU';l!#6n3^Q;!%0M%Q3K!#?O$2Q3LQ;aQ;e!$kc-!%$l$S<2Q1QQ<2O1S<!%2]Ba!#|80Df^f]!th&!%=I-_f]f\fY!%;|$!sv$!%9C']O2S<4!t/&!%9F/_!%9_$!{Y+!%9F6aQ8Df_O5!|N$!$>$&\!u>&5!'3N/8{!#?t+`!sH&6O1S<7!}%/2O2S<8Q!#]N&!#\e&!{H'!s\$!'9W$;f3!$C2$<!{u&Q!%3u$8If3O!'}Q/AQ47!#^Y$!$'GT3!$'G1`Q5UQ3C!#;o+cO2S<;!v96gQ8KfeO5S<<!tID!$%G73E!$%G/1lfffdf5!$+3$!x53dO2S<=!x57f!uq%!x5@hQ8}ffO5O2S<>!vW$131i372CM!s2$7!||$V!s+$^!s+$g!}_$6!#9S&<O2S<?!xO,_!#7x$!#EB0!sK$@!sH&]Q14!$[~/<A!+%V1<!#bx$!t/%!xW$!&hu%Q14Q<A!zx%C!#B%+\O2S<D!t5$!xl115!si$!t8,Ef_!wYDf!#r}0LfcfbQ<E!wD$!x|1<EO1S<F!wP'b!w$8fQ:Lfd!$-:1!wp2e!te%!wp/S<G!sS$!yTU<!yT0f0O2Q!xI%012U!$|sQS!%3r$!#:O,jfkO3S<!%xH,h!#:O$8gO2S<IO!#:R&<HO1!sK0!#:O+g!#<m&<J!ua%Kf;fBO1Q!y:+hQ9xO3S<L!#<[%!$~9&!$<E>!#~AD!#TC/6Q3mO4S<M!#~Q'S<N!#~Te!#~F'!&u@%!$@'$\!$@'$<OO2Q3q!#~C3!#~@C!$CT9aO6S<P!sdD!+K`l!$#T$!#Va'S<QQ2u!$DC<!u-:<QO6!'s8$7S<R!$Fzs!v0-<RO8O7S<S!$ELI!x1':_!wh&_!s=,3q!s=&o!$E83!$E4c!$E-0!$Dk>!$&f,<Ff!$%w$3O2Q!+z>&Q6g!$B`$:Q6g!#Aq'!+7/$S<T!$De$!$V0&!|}&8f9O3S<U!+7c%Q<U!s_,;!#E&-S<V!#4A-f4O2S<W!s3&5O2S<X!#:>&f6Q<X!$DI$O!$Vd>!$CtH!$Cn/f0Q:[Q9~Q9}fofn!#6o1rQ9@fpO!#;g'nO2!#6l0p!%,h$!#6l+!#6X5r!#6X/9@!t6$<Eflfk!$+R'Ef3f1O=!#EXdQ1lfefcQ1<!$Cc$Q5T!s6-f:Q1z!&wo&!$+U$!$+M$!&u[&!s+$gf]f0fTfPfOf;f3O;!s<$!'H9'<5!'H9,Q5Uf]!#@W+^!uz%!#9cBc!#;^0{f`f_Q15f^!#<O-Yf]f\!%Pp'<Z!#W+$!#@>-_O2S<[!#;L6a!%Rg$!#@>?!tG$aO5S<\!yn%!'Ql,8A!u;,<Z!u^&^O1Q<[!sp%!tU$!tJ;0!tJ6!t3-!$s^,bQ13Q:wO1S<]O3S<!,Sz%Q1wfbO1Q:yO3S<!$sHCb!sV'!#nR'b!vR%`Q<]Q1{!t0$!#nSJwQ:w!#nS&wO2O<S<aO<fMO4S<bQ<!$sW0cO!so$;QO1S<cO3S<!$sM0!sF$!xA,eQ;RO3S<f!#XBEc!#qM'c!#qMEc!t<+!uy'c!tA%gO<S<hQ<cQ1{!tv$!#XbJQQ;!+:+&;!+:+$<iO<fYO4S<jQ<fQ6?fdO!#Xh,d!t?%k!#qV/cO2S<lO2S<!$sL0<lO!#p'0!sK%nQ<l!#X1,<l!#X1-<n!#X1'S<o!#qV/dO2S<pO2S<!%?y$!$sW$LO2S<r!tF08L!su+8NQ8L!t;-8L!t;/8N!t;-sQ9^Q11fNf<O1Q9UfXf=O!#X4/!$tV'fcQ14fi!xd/tO3S<u!#7L$S<vfZfW!#CV-g!#NP%w!s9,f!#XJ-e!#XJ$<xO2S<!%j>%Q1QQ<!{;$!#9q,hfiO3S<z!sn0VO3Q!sa%{O!#D~'z!tN/f!#D~-e!#D~'|!#:K0!yK$!#hX[!'f36:>O!'f3/!%D5A<~Q1!$[4'!xf%4f0Q:FO!'by212?S=0f0fk!#hyf!tA3`Q8A!tA1Q!'aX48E!#62%_!#8j+`O2S=1!yg$=!#6@&=1Q!'am$!%ab4bO5S=3!#7@3!t4+!sj/4nO2Q!sS0!#6`'cQ13Q:|O1S=4!#g|-cO1Q:}O3S=5!#6]B!#3b'<gQ=4Q1{!sv$!#6NJ|Q:|!#6N&|!#e2%NO4S=6Q=5!#6K/dO!#gy,bO2S=7O1S=!%BU2dO!$>=4=7O2O3S=9!#6WEd!#6W'd!#6WEd!tA+!#6W&!#5>$=:O<Q=8Q1{Q=7!v+L=7Q=!%BU&=!%BU&ZO4S=;Q=9Q6?fe!#6Q-e!t9%<!#5#%<pO2S==!#6G0!$>3+<qQ<!$>$-<!$>$/<q!#5#+=>!#6</eO2S=?O2S=@Q!#6<'9[O2S=A!t;09[!su+9^Q9[!t;-9[!t;/9!%+&,=BQ:QQ11fO!#63$!#4`,ffgO3S=!&y,,d!#h_-c!#5P$=!&yW'1QQ=!$Sa/d!#4j-c!#f;$=E!#?Y$S=FfYf>O!#7N/f!#7N'dQ14!%br/=GO3S=H!#7N%=If[f!$%W/h!#7N$=J!#7a/!#7N+f!t|&K!#Y,+QQ=J!ui2ifjO3S=L!sk0VO3Q=KO2S=M!u_,LO!#8s0Y!t8/!#7K$=N!#7K/=O!#U'N!#TQwc!#TCX!#T#D!#R:D!#QOS!u/0a!u/1!#Qb0!'mQ$!#Qb~!#QbN5UQ39!#fe$!#Qg+<TQ!#P_'!#PU$5Uf5O1f6O!#I#'f6Q4J!#PV{!zZ%j!|4$Q9w!{j&<JQ<Ifkfj!#;&1nQ9sfl!#Pi+jO2S=Pfi!#MD5n!#PO0s!st%5!#BC/=Qfhfg!#P^%?fA!#P^k5PQ!'q~,aQ8B!#>;-f0!$V7$2_fZfPf5Q1pQ<^Q!#KyM!#Kj$:yQ!#K+&!#K%%<dQ!#JEK<eQ!#IY$;RQ!#Hs&!#Hp,<kQ<mQ<oQ!#GC$<rQ!#FO:!#Es'<}!zK6!#aL9!#a;%!&by,3!%6i+!+3W/!$6iD!'f,D!+3{E!#`1m!'dk$!'\A&S=R!$Ir:5O6!#`IS=RO6S=SQ6EO7O7S=T!#`LZ!%7hF=T!$~o0!#zQD!#6B?b!%k@0=UO8S=V!#5n-!#z7<!#5n3!#5\B9!'Y;,=WQ6d!s5-!#~B03f4O3S=Y!+/n&=Y!#_d+!#5_%:f8Q4i!sh-Z!sh05f6O3S=[!'[5&=[!sQ-\!&{$$!#<_+]!#C2$!%S{$!#?L+!-%;F!#6c6!#6Q8i!#?_%^Q8h!tX'_Q=NQ=Mfjfifhf;f@f3f1f_O;!#5IdO2O6Q1lf`f^f]fZfYO5S=`Q6:!s8,f5!'Wv;1!%U$6!$e0+Q!$ct%7!$ct/i381rn10212u138!sk6u!se$8!#8X%Q15fW!#8L-aO1S=bf0O6i392QQ!sT$!s`%_!s2$7!s2'0!s>$0137!$eoAv!sX,2!&?n'_g018kS=c!&Jj5`Q!s=$1S!s7%f2!s6$S=d!s6&1!s6&e!y3'S=fQ1SQ=e!sG&0!sG$!#Ew$34Q7d!sW&!'#_%Q=g!t',3!t;%=d!ss'g019!&C]Dw!s+$!&JL&=f!z$$!&JL%Q7h!t-+Q7f!uD&!s4%g!ti+!sG+i!sG0k!us,;fLQ7OO2!#zg+NQ7\O3!#;v$!sW'HQ7OfLO!vC%g019mS=hQ1;fMQ7YO2S=i!sf,!&Z~&Q7rO1S=jO3O1S=k!#3#&!wH+n!tS%!&_u&S=lQ6~!sC'p!vl&m!vl'mQ3<!vZ+:G!vZD!$C]$;!tD&=l!vT$1!s+$;f0Q7<fNf1O3Q1;fNQ7<O!$VC,U!$=<+15fS!#dK-S=nO1S=!+Yf,wfUO!#^T&=n!#R6$!$=ECU!s^+y!sk,O2Q=oQ1{Q=n!#QXLnQ=n!#QX&n!#QX%@O4Q=!$=V0VO!#T[,TO2S=qO1S=!$=V2!sM$!#T[2q!uK%s!#@mEV!#T['V!#T[EV!tA+!u|'V!w+$<Q=r!u~$q!u~MqQ=!$=j&=!$=j&LO4Q=sQ6?!#`P$!#TU&WO1!%p/1VO2S=!$=t2=!$=t+!v#&tO2S=uQ=!$>#-=!$>#/=!%#b8fW!s8%!$VI07{O2S=v!tE3v!tE3vO2S=wQ=v!tE/v!tE0w!tE8!$GL$!}J$Kf!$#{%88Q8!%Iv%Q:!$N?0YfZO3S=!'%W,W!$$o%9!#U$-!'%T/W!#RG-V!%mv5!#M<8!%n#H6B!'Hw-!'`~+!s6%P!'a#-!+R_G!,:wD!#Fe9!'~m[!#Bs>!+,a$!#F+,yQ!'a|?!#El9yO6!+Oc%O8S=z!#EkZuQ=z!#EG,31!#S9]!#S,F;f0Q39O2Q5C!zC04f5O3S={!%T^$:Q={!#DA+!#Rg,Q=]Q3D!#C0KB!#C67;d!tF,X!{//W!#ZP'|!sH0!{s$;O2S=}f[fZfYfXf9fCf1O:!v5$!#CO-!$Y\I!#BJ&2_O3pB0131!#zW$!&Y?&NQ7\!#<e+:gS=~Q=iQ!#<=5s!#=j%QQ7tO1!#<B%>!&x'$v!sy,w!#<G$>!sH&Q>1!sH$y!sY'g01;A!#<LQ>0!#<L0fPQ7m!#<L$!#>S&PQ7mO3O1f0!uj;!t:-211000!s'$p!#Cc,!#@>%IQ6kO!#@>,KQ7P!#@>$Q7[Q1eQ1yQ1!&08%2Q1eQ7MfMQ7j!&mW&!&lO&!sC+OQ=j!&mtD!&m/,f1!&l|DOfRO4fSO4Q7r!&l|$V!#Xg/15fT!#G:,>2!&e4'Q>2O1S>3!&m3A!$@r+RfPf!&eZ$!&\L/P!#8q%!#Zg/TQ7lfL!&\I2PO!&Xm7!&m>%!#~Z1!sw6RO!&l}63:2TCpB113:f1!w;3RQ>3O2!vN,1f0O4!{K$;bfS!#Dq'|O1S>4f!$[/$5!}D+Q>!+{$%>!s:,f3!#f^-2!#f^$>6!#f^->5O!#f^/Q7zfTO3S>7!sl0VO3Q>6!#;;,>7!#;;-3!#32-2!#i=$>8!#;>0!t1/!tx&9Q1:Q:4!sk,!tn$:!tn0!$lV1Q=bfUO3S>!+[B,4!tn&:!tn/;!tn/4!tn/3!#='3!{K?!{=DRfUO4fVO4Q>2!{=%Y!{=0=afUQ=bQ1<f4f3O9O3!zf,WfUfTfQ!&kc$!zf&8!&`Q2YQ=afQ!z_3U!z_9WfQ!z_D!sw$WO!&l~;!$jg'Q7{O!$jh$!vi,6!yi/5!$pd%!wv,!se0;j!se&!x21!sE'8=O1S><fXO3S>=Q1:Q3A!t4,!xz$>!xA/=!xA%3B!sK,!z#$?!x:07~!&bV$2Q80Q88Q7I!s6&S>@!&vo$!&T}%!&f&$;!-\v/!s/$hQ1i!x`?Yf\O4f]O4Q82O4O!$8B6`!xq0<Yf\!uk'<Y!v2$f;f:!$52&!xz%^f\f[fX!w_%S>AQ!&fO8`Q<YfXO5S>B!y#1\!y#9^fX!y#D!sz$^!tF%C!&fL5<2fF!&f?&!&ci'Y!wi&DO2S>E!y7,[!y7%8@!vvT[f^O4f_O4Q8<!vv:b!vv0:v!$YE'Q:vO1S>FQ1<!-`L+S>G!ud$=`!ui4bQ:vfZO!&fB-]!%p1$>HQ;0fR!&f5&!&c#'!$P4$<Df`O!&ei-a!$ko$8J!ueT`fcO4fdO4Q8C!ue:!$VL3!$<#&Q8!'0S$!'D8-!y]%efcfb!%Zw&S>IQ:K!&eI&c!%Mv4!&/x->J!$c2$!$Ri&`O2fdO2O3!+fH5!u\Mdf0O4fhO4Q8}!u\:k!#6-0Qf0!u\'=QO1S>KQ1<fFfE!u_1if0fffc!%XQ$!xL2kQ=Qfc!$n\'7!&I^%!tq$!#4S&Q!s~$O3S>LO1S>M!#4P7_O1S>Nf1O3S>OQ!'R1,>OO1Q!'Qj-!t7%f>Q1<f:O6!#5b3:NO1S>P!#5e0>!#|5,F!#:d$6!#QX%:Q>M!sC0YO3Q6!$wm0!uL%!vh%!#?+&0Q>N!#?+-GfFO4!#E+$27fDQ1<f;O6!sV+Q1<Q>K!sW/FfEO4!&x^'!-jt$SQ1;fgQ:NO!#E<,!wl+8dO1S>Q!#EH$!t7&LQ1<f<O6!sb&fQ9Z!sb-!tD$N!#Ey%!&NB03!'/G&=Qfh!#7V$!t7+9sO1S>R!~2%c!uK+N!~S$!uK%!se+:Nfg!se$!t:$Q!sZ+!t=&!&PQ$QQ93O1S>S!#N0/1fmO3S>!-r%,j!wb%:VO2S>U!xs,!-ql/j!#?K-i!#MG&>V!y:4SQ1<f>!y:-!|i$!zI$WO1S>!#m%/Q1<flO3S>Y!t8,i!t]%9vO2S>Z!t],Y!t]/i!t]/h!t]+[!yV4kQ!#na$!&e6&!tt&UQ1<f?O6Q>WQ:W!sX0l!sX&!#5X$m!#3]4!&JT,!$M7$!#3Z&iO2fm!$_A-!t;&]Q1<f@!t;&Y!t;0m!}b$S!#n]-n!t='flQ9C!%l{2!sw$_Q1<fAO6Q>!&>e-fm!s`+kQ14fq!#;_,!$an0!tJ%!+Au$;!%~O%!w/%3!$/f,o!#AC-n!#;W%\!#AF-3!$/f22frO3S>]!sk0VO3Q>\O!#@z,!&55/o!x9/n!#\B6!uq/aQ1<fBO6Q1;fp!u/->WQ!&$w&Q!yz5qO3S>^!tB,n!{Y&9O2S>_!tg,!%_K2!tg,m!yz+`!tj5!vo&o!#4Z&!#3E+frO1!~%+gQ1<fCO!,6J'!'\F'qO1!#:#+O!w]%!#:#P0Q1<O4frO4Q9@!#:$9u!#:$/15fs!#;f-a!t^,Q>aO1S>bQ1<fPfO!#?U&c!#:;&sQ1<fpfmflO5S>dO!#:?2uQ>afmO5S>e!#61%4!uS%g01=7S>fp,1RQ9=O2!ua5f0Q!t7&!t#$!sh+U!%nO2k!%nO:5Q!t/'@O2!ss&f0!sr13!'JS':dO1S>g!#G[%!$sn%Q!s7%3S>h!y,$hO1!sD0!%O?%>i!sD$!%2O&!tP515!};/S>j!w^8v!w^3t!sZ/k!w^/kO1S>lQ1<fQfP!#>p-!v4'm!,dt,!wZ0vQ>kfn!#DA-Q>!&tN%>!$N{$;fqQ:!x;$Q!z_3Q15fu!tc/nO1S>o!#>&$!{V$sQ1_O3f:Q1;frQ>aO!#pn,y!#pn/w!sn/pO2S>qO1S>!#nY,wfyO!#j+&>qO2S>sO3S>t!#ptBy!sa+y!sn,O2Q>rQ1{Q>!#mtL>qQ>!#mt&>!#mt&dO4Q>t!#pt/zO!#pt,xO2S>uO1S>vO!#pt0!sM$!#pt1>uO2O3S>w!#ptEz!#pt'z!#ptEz!tA+!u|'z!y;$<Q>v!u~$u!u~MuQ>u!u~'u!u~&pO4Q>wQ6?f{O!#pt,{O!#pt2zO2S>xO!#oU0!s7%!v;%s!s7'S>yQ>x!#oU,>xQ!#oU,>!%[z+!#pt/!%+#%!%]S3|!yx/!tT${!tT3{!tT3{O2S>|Q>{!tT/{!tT0|!tT8Q15f!&S3,S>!&mJ$!-`/$zO1S>!%,d,z!#<@-y!#V]%Q!sH&;f|!#?R3p+01@!#?U,yO!#?U,xO2f|!%:v%Wf!#[Y%>H!t,&\!#=G$?0O2f@fo!sD&!%0Q,~!t[/}!sT&1O2S?2!#<6:p+01BO3S?3!sm0VO3Q?1!#=w,?!~w$!sH-Y!t7/!#s;6!zG'!s%'!&<d$5=!&<d+!#sC8!#rz&!,jYB!#sU&5!s6'O!&J/0O!%tV`5!%rz1?4!#qOC!%sqE!+69'?5!sud!'%w,!$8uC!&K3[!%EFBjQ!&Il'S?!#tv$!$:0I!%F'$!&JQq!z554iQ:4Q1;f5!''q$:!#h=$;f4!&4y$!-,S+5Q1_O!,@ye!#<|'!~N+!+Oz,f}!~N/|O2S?7p+01AO2O3S?!$6/,!s_2S?9O1S?:p+01@!sB$p,2mc!sb$f>fQf<fq!$ob$!#tu+i3;3TC!#qf$!s?%!%w-Si3<2EMpB013<!$p_&!#3B'!#?1+v!tw/;O1S?!#V5$!&cY't!#?4$0!#Z:0!so&f0!#Gw%UQ1z!#AP'pO1S?=f2O6O!%IV&<!#sm<!t6&r!t6%M!/;m$!#4^&S!#5o-R!#5o%>O!#lR+fT!sH/S!sH&?!#D39>nO!#C|6z!#C|2x!v4/@!vP-?@O1S?AQ1<fUfT!#C|6q!#C|:zQ?@fr!#a?/V!#cH%9f|Q15f{!tD/B!tD/BO1S?CQ1<fXfWfuQ>kf!%ww+f}!#C[+?BO2S?DO1S?!%dh/}O!#<M&?!%dh$?!%dhC}!s^+y!sk,O2Q?EQ1{Q?!%deL?DQ?!%de&?!%de&hO4S?GQ?!%de0~O!#CL,!|r$HO1S?!%do2!sM$!#CL1?H!uN%!%dwF~!#CL'~!#CLE~!tA+!v#'~!wi%KO<Q?I!v+$H!v+MHQ?H!v+'H!v+&tO4S?LQ?JQ6?p+01@O!#CU+!s6&O2S?M!#C[/~O2S?NO2S?O!#B0/?!+]@2!sK%PQ?!+]@-?!+]@/?P!#B0'S?Q!#B3-!tM%2S?RO2S?SQ!#Cj3p+01!/N^-?TO2S?UO2S?V!tf1U!tf3!sK$WQ?U!tf/U!tf0W!tf-X!#Cs1p+01!+eN,S?YO2S?ZO2S?[Q!+,W$zO1S?\Q?2Q?\!t/%!t}&_O2Q?8O2S?]f[f?O1Q;8fDfsO!#Bz2p+01C!#3j,!tC&OO3S?^O!#B}?FO3S?_!sp3VO3Q?^!#C$-_!#5H,!sK&Y!t=2!#C-3S?`!%xt,p+01H!'?~+!s5$fuf~!%xw4!#9EZ!zp'CO2Q!}n%!zn3?MQ?OQ?QQ!y;%?VQ?XQ!wO$Q!wH+!w35?`Q8vQ8yf0!u'$!ue$f|!%uu4!u-\!t{r!$;E3!#F6$!$wDL!,R5F<?!$0z$2JS?a!uz~!uzZ!%x}%!|X$fzO!%QE3!yz]!{n%Afv!%y++>z!|9$3Kf1f}!%PN-1f}O3S?b!|Q$bO!#[\-f2f~O3S?c!sB$cO1Q!'=9-!uv%3S?d!#@b$!~p&!tJ'{!tJ,?!%r$$?eQ1!$9w$!'=<0z!s`$!sS$!sj%?T!tz$!$zD'94!#AM+!{@$O1f?!'=-@?dO1fr!'=-,!~o&3Q?UO1S?f!#=l,!sA$O1Q?WO3S?!&{,B!so&!s\+!#:l&!s6&O2Q?fQ1{!t6$!#:jJUQ?U!~x'U!#:j%mO4S?hQ?g!#=p-p+01D!#=s,!v+%2S?iO1S?j!#=v0!sS+!#=y2iO2S?kO3S?!&94E!sl'6=!sy,!#>&B!sM$!tP/!vB-DO!#ZY$?j!vD$i!vDMiQ?i!vD'i!vD&yO4S?mQ?l!}G&E!#>01E!#:p$n!#<[-!tT%2S?oO2S?p!#<K0o!#<K2!sK$qQ?!&N?-?!&N?/?!$zG,?r!#>32E!s>%!+;C5p+01!-Jt,S?tO2S?uO2S?v!tc1u!tc3!sK$wQ?u!tc/u!tc0!$M#+S?x!#>05!+-2-?y!sN%zQ!,g|$zO1S?{!#<;/D!#=R1!+Dw$S?|O2S?}Q!sT&;!uJ&!#[:5!+Q^,!sf$O!#Om+p!{+%!sb$!#[C$S?~f`fDO1Q<yfIfx!#?57H!ta2G!ta%@0O2S@1!#?8>KO3S@2!ss3VO3Q@!&;a-@2!#?81H!#?81G!#?86@3!{-'!|$%!$OO=6C!&P+5S@!#ZWC!'>7D!'=FD!#<P@h!#[C0@!#ZL+!'=s[9K!#~W+!zA%!-%U-!vn$Mf@!vu$f<f?!&Lu6!#;XZ!#SD%!'<yS?B!#w5&!%~1&!#TK'zO1S@!-`t%@7Q>!$`Q%!yM$7O1S@8!z6/!s]+}O1S@!-_U%@!&@H,Z!#yJ%DO2S@;!z@,!&@H/Z!#bT-Y!#wd&@<!}s$@=!tP&@7Q9LQ8?Q>Df3f2!%}l'@8Q3PQ@=f0f8O!%y#+!%~32Q?!-Yj%@>!%YL$!#Wi'wQ14Q>!#g@,O3f0Q1yg01>Ig01>!&Z['Q1!tb$O!'<O2@>Q9LQ!%_x-14Q>z!#[d,v!~u-!#Ve%<O!'<H/~Q13Q>{O1S@?!#TI-~O1Q>|O3S@@!#TAB!#Q@'?KQ@?Q1{!sv$!#mXJ{Q>{!#mX&{!#9}%iO4S@AQ@@!#=C2@!#=C,f}O2S@BO1S@C!#=@4@!#=@5@BO2O3S@D!#==H@!#==-@!#==H@!tM/!#==,@!#==%@CQ1{Q@B!v>L@BQ@B!sq&!u6$<O<fuO4S@EQ@D!#==%A!#==1AO1O2S@F!#;h%?RO2S@G!#;K0R!#:z+SQ?R!#;@-R!#;@/!,v{,@H!#<}2A!s>%IQ!#<}'?ZO2S@J!t;1Z!su,[Q?Z!t;/Z!t;0!'r{,@K!#<U5!&'J,S@LO2S@MO2S@NQ!+nv$zO1S@O!#9[/@!#_p-~!#p`%S@PQ!sN&;p!#R&$!#<R5!,4|,f~!|X-!z8%Q!s_$!#<O%@Rf\f@O1Q;|fEft!#<O'?}!#<#>GO3S@S!t}0D!#T9%|!#<#-S!#<#1D!#<#1C!#<#7T!#O}f:!%H,BQ<B!#O}'@U!#9SdQ!~W%!{E3@FQ@GQ@HQ!z&%@JQ@KQ!xf$Q@OQ!x=%!wK5@T!|l'!s%1!'1%%!,rn4!-=M&3d!,x0$@VO!,JT2O!,o{A4!#so8S@W!#sr33Q5o!#s`c!'/r$:!-^xJ!#t#a!'2b-:@Q!/-`,!tGD!#tQ`!#r|$!%>P5!t|@D!'4`55AO3Q2\!-7Tp!',p%Q!z,8!#4'$4Q1_O3Q49!#3n+4h!&jb%!#3_%4O2f6O!-Y++8!$Mj$@XQ1;f4!%,j$!#4R+Q3!#4P-6!#>&-15f7!#?@,!#>6&!#t<c!''w%!#EQ2!+v4-@Y!#ET$Ep+01F!#a0'Bp+01C!sS$fBfCfPfVfvO!w,%!#Ejf!''iJ}!#pd/?BQ1<Q!#o''!%~#,Q?B!s>&uQ>k!$M;5}Q?Bfu!s?$!&=Y'>zQ@6Q1<fvQ>n!''lEp+01@!t_0>}Q1<Q@9Q1<fZfY!$;`%@Z!'$R6!#:}$>}fwO5S@[O!&>J/!t@%>n!''l&@\Q4}!to1f7!''nE~!tm1z!tm$!si$!+=L'S@]O2Q@\!vA4~Q>zfvO5S@^!%|b+_!{x+Q4O!#uY&6!z]&!&$^$!#D<$!$;$&!sY$!{1,O2fzf7!$@r'!sj,15f!#Fz,S@_O2S@`!%YV'4!$A,5f0!wZ9B!#vy1!w0%!t&-!$@Z-@aO1Q1<f\f[!#vy6x!#vy9!t6$Q@afyO!',[4p!#a4$!$:t,~!uz/S@bO1S@c!#_]1AO!#Wy&@b!#Fi$d!#_eEA!sd/y!st0O2Q@cQ1{Q@!'[<L@bQ@!'[<&!tU$<O<fkO4Q@d!#IE2B!#IE$?RO1S@e!#I;4B!#I;/?SO3S@f!#I3HB!#I3-B!#I3HB!tE/!v#-B!#I3&eQ1{!t|$!#_JJRQ?!+<&&?!+<&&wO4Q@f!#@i%C!#I01!#cy$!#Gp%iO!$9K0!s7%!vA$?kQ?i!#Gm-i!#Gm/kQ!$9@6!t/%!$:q5?9O2S@g!t=2!s7%!wX%s!s7'S@hQ@g!tH-@g!tH/@hQ!$:b9p!#Gw0S@iO2S@jO2S@kQ!,-U$zO1S@l!#Fh/B!#]'1A!$:q&!sN&;p!#G5$!#I45!#_x,p!#j0&!#^`,@!s=%D!$:}%^!'_m0d!tF%=DO2fGfvO!#^o6F!tj2!,;>%@mO2S@n!#In>IO3S@o!ss3VO3Q@m!#In-oO1!sK3Y!t@2!#In3!zP'!#Fi'!%/@>P!,QF5!-~=$!'0&l:_!'/t25AO3Q4w!&0IT!t;?!,Qe%\!#DNO!'1t2!s5$4w!-$^&!u-23qO3S@p!u17O!'0lq:b!#=Z+6`O2Q4yO!'0`8!sT$cf!}%&`Q<WQ!'14%!'0ZQ!#CX0!+wJ-@qO1S@r!#:]4MQ@q!zF$O!$8m&!#<;6!+ww0@qQ1<Q@rQ1<fgff!#;x$Q4Nf=fE!#c%l!#>R&?B!%Y[-p!%Jh,i3=3MN'pB013=i3>3MX!s3%>!'0xD?2C!tx$3?i3@2Z!#a2$@!#v'&>mO1f!$:<%!~Y->!'^N$S@s!#3m+R!~T%!s3%Q!#52%!~^,s!#4A-R!#c5-Q!~X-!t40?!$d9%@t!s`,S!#VR%!$x\-@tO!$:/0!t&,R!t&+Q!$9f9kO!$9f6y!#DX0pQ1<Q?=Q1<!+b[-O!#AP,p!$9K:yQ>pfq!$9K&!uQ+!0\v%@u!u/,T!uQ&?!uQ+!sQ%A!sQ&!&Vj,U!w2/T!#9>&!uX9?;!uX8{!#DE1fy!|4/w!#DB-wO1Q1<fVfU!up7r!up;{Q@wfsO5O2S@x!%#52@_!s{$O3S@yQ=}Q3P!u5:@wO2Q@]!tB1u!tB,@^O2f7f1O!$n/&[i3A2E!#g~$A!{f?012_!$zi&1QQ@u!y\/T!y\/S!y\-!sR%v!sR/U!sR/T!sR&Q!uj%QQ@yO1Q!%;2$;gQ;h!u^3@`Q@Z!uU1v!uU-[!$?t,[!t7$S@z!s6,[O3S@{p+01BQ?T!$?x-TO1S@|Q1<f]f\fzQ1<fmQ!#~u$!#{]2?nQ?pQ?rQ!#z&$?vQ?xQ?z!s2${Q!#wj$?~fPf!+5L1!#6e0!,Rq-@}!xM+~Q!&&M,@~O1Q!&&-$SA0!#wf%@3!$6#1M!$6#0M!$+6$D!$6&0i3B3TC!#5X$!/+_$!$61Z@|O2!v8g!uG0!$61+Mp+01G!wi$!$645!u1[!t~r!$4t/!tbZSA1QA1!t:$eQ3Kf!#fN$!$2p/!s8%3SA2Q1QQA2O!$2s0!xU%3SA3!sE$3!$2v5EO3SA4!$2v+FQ1!$2v%p+01A!$2y,y!|c%!$2v5p+!$OO%FO!$2y&FQ?t!sV$!$2y;GO1fD!$2y@A4O1fw!$2y1HQ13Q?uO1SA5!#RB1HO1Q?wO3SA6!#R:EH!s\-!#O9-H!}$$A7QA5Q1{!t9$!#O:JuQ?!$c9&?!$c9&rO4SA8QA6!#R@2IO!$2|0GO2SA9O1SA:!#RM4!sS$!#tb1A9O2SA;O3SA<!#RXHI!#RX-I!#RXHI!tP/!vE-I!#RX%A:Q1{QA9!vDLA9QA9!sq&A9!vD&~O4SA=QA<!}3&JO!#R[0J!w[%>!$2|2IO2SA?O2SA@!#QW/A?O!#QW0!sK%AQA?!#QW,A?!#QW-AA!#sh+AB!#R|2!&Wk$ACQ!#S#1@qO2SADO2SAE!tQ1D!tQ3!sK$FQAD!tQ/D!tQ0F!tQ-G!#S,5!,3L-AH!sN%IQ!,Eb$zO1SA!$|1+!x'&!#Q>/H!#u;&AKQ!sQ&;p!#II$!#S,5N!#S,0!/SC-p!zo%!sb$!#u>%ALfUfI!#:p>!,Ja-AMO1SA!&@X$SAOQ!+g',AOO1Q!+fd$SAPfN!$TB$!#Sj3M!uR2L!#Sj$AQ!$Kj@PO3SAR!sp3VO3QAQ!#?y,A!'G3-!sK&Y!t=2!#vW4AS!%\/E!$3<~!$3<,!%Yz8@5O6SA!%x^D!%\&O@5!%[U?AT!/'y'!$4I1!%ZSa!w2546Q9I!&Xt+4!-Rz'61!,ra&:Q9JQ1A!-~y$!#Rf3!#RrH!-<$+>`Q>_!{M1!,6L-AUO1SAV!s=$!$61$Lf<f?fLf2!%Y~4!#>gZ!$63[T!$63:?YO1SA!$W1$SA!'<h,_!}'%;wO2SA!%2l&1QQAXO1SAZ!~Z7@LO1SA!&uS%A\Q;xO2SA]!|v'\O1Q;zO2SA!$V[+AXQ3PQAYf=!'/X-QAZQ=~QA]QA^!#>Q/EQ13Q@MO1SA_!#>Q1EO1Q@NO3SA`!#>QEE!s\-!#;2-!,q[$A_Q1{!t6$!#ieJMQ@M!#G;&M!#;0%oO4SAaQA`!#>N2!,qa%?oO1SAb!#>A4!,qd0?qO3SAc!#>6HF!#>6-F!#>6HF!tE/!v&-!,qs&AbQ1{!t|$!#ATJoQ?o!#AT&o!v+&{O4SAdQAc!#>6%G!#>61G!|T%e!#>62FO2SAfO2SAg!#<c0f!#<c2!sK$hQAf!#<c-f!#<c/!#hg+SAiQA;Q1!$Iw6H!#pt/AjO2SAk!tK1j!tK3!sK$lQAj!tK/j!tK0l!tK-m!#>0/@!$T;$AnQ!-\-$zO1SAoQ@nQA!#gG$!$^D&!#=Q5K!#=Q0E!#=Q1D!#=h'!#=Q$pfR!+an$!}u5AHO!#Q1%AqQ!&rX,AqO1Q!&r9%ArfK!%'}$!#=<3J!#=<1!/4x$SAs!#=<@MO3SAt!sp3VO3QAs!#=<-t!#=<1J!#=<1I!#=<7u!zh'!#=<-!$1e&@V!+<6$Av!$2&&<!$2&3!0Vn-;O3SAwO!-~D/!sb>3aQ!sT3!-D4/;!sB:4]!sB/!$38+O!->]CPf2Q2O!%#v53!$3`+6!%#vm!0<d$!-qE'SAx!$1T`!-:g$!0sW'Ay!suC!&=AD6_!#A7p4g!%#}X!uQ%!-v&+!vuE!-xB-!#BO;5r!#Bi;yQAxO7O7SAz!#pda5s!#qX8Az!$5L+!$5N`Q!}\5>8!~:%!'yD$3Q=XQ@!#3F&4i!~i+f5!$Nd%!#iN'=Z!sC0YO3Q!%b|&Q1;f9!&vL'1Q!%cO-8!#3F'!#DV=!$5<O!#][$Kp+01!-lO$fjfkQANf>f?fIf\f2f|!$4j5!#DIZ!$/_$!'OX4Q@!%8a$SA{!$PK$!#?z$!#<z2AeQAgQ!#;\'AkQAmQAn!s2$!#:%&!#94'!#8U'Aup-0!$DQD!~kWb!$mg0!{#+!&Fz82!'?A'!zA;DSA|p-0Q<@f1!x3-DSA}!#k&'!#9>$4QA!/[+/f<O2!wmk!#F_$!wi&A{!'P<%!$T,1?!'T9,f{!#=h,!#?6%<O2SA~O3O2!#si$!#G^&!$:VBp+01C!#n}/?TQ1<Q!#id'!$:Y/T!s>&zQ1<!$:Y4!sr$Q?Tfz!$:\0?YQAWQ1<f{!s]$!s<$!tbCE!tb0@LQ1<QA[Q!&|-%!tb&!$:Y8EQ@Lf|O!+?C2!%kG0Q?Y!ve%!#C]+O2SB0Q5T!t~1f<!&}2%!u&ED!vf1Y!u&$!so$!,Mj,QB!u'8D!t_%5O2!}Cu!&Z\<!#A30!+VN%Y!+VN,B!/Fs4]!0n'+!sB&B!+Va@!$Kg-!$,&15pO4!#?p+o!/<_o!-mt$5z!$+sJ!#Y%8?4O6SB2!#@S`^!uU$wQ2oO!0,~,4c!$+~$!#@i%B3!t3C!$LXE!#@GO?4!'67>!vzE!#?uGB2!/7l'!va^!/38$!+Y@b30QB3!$1zP4cQ2c!w|&!&xv,5A!x;&!/`'6O!+VKl!/3Q6!~/D!#@L$7Q1[O3Q4!#Mr&:HQ:GO3!#Ai+63Q!/_5$!1]H'65!0$u&;!0Hg$Q1:f@!#9~+4;!s;$!+Ux&!s=%!#9~%!+U7%!0K]-O2!#6j%:J!'9,$!#<-+!#B/I!#B5I!s+$!/18;!#{Q'!/|'%8pQ8nfjQAN!#Bk$!#{a&I!#Bu$+01Lp+01Hf>fIfV!#Bs$f3!0%?&!#>-d!vW3{O2Q@a!vK+@Lf|!vK1!$LP&!#:V$9!%H&$!#rn+!#<<EG!#<<0i!$,h-iO1Q1<!'R$-SB4!&~=5!sn$Q@if~O5SB!#<L+!u@$?7Q?TO2SB6f0!#;qFF!#;q09Q1<Q?:Q1<!'MZ2!#=M+B!/9/%!td5F!v3%!#?Z+!#>#&5Q@Q!%-U%!vEHH!td1t!$+1-t!vE%!'S|-!/c{$!t\3HQ?tp+01@!#?h05Q1`f}!%fw$!$2l&!#[&$B7g01?Pf}Q?Y!#ca/GQ13Q@jO1SB8!#ca1GO1Q@kO3SB9!#caEG!s\-!#`]-!-RE$B8Q@k!#c\JjQ@!+=~&@!+=~&qO4SB:QB9!#c\2HO!so$AfO1SB;!#c\4!sF$!#jM'B<QAhO3SB=!#c_HHO1QB<!#cSD!#~&-A7O<QB;QAh!#zOJfQA!+Cm&A!+Cm&}O4SB>QB=!#B~%I!#c?1I!uF%?!#c?2HO2SB@O2SB!'$N0B@O!#ar0!sK%BQB@!#ar,B@!#ar-BB!#ar+BCQAA!us$!#z:-}O2SBDO2SB!#z:0B!#z:2!sK%FQB!#z:-B!#z:/B!#z:,BGQAFQ!-@D$zO1SBHQ@1QB!'UF$;p!#_o$!#bu5M!#bu0GO!#bu0F!s=%J!#bu%BIfT!&Tz$!#yH:!#z@,!#c+&BJQ!%~F,BJO1Q!%~#$SBKfMf|!#c+7L!#c+1!0:v$SBL!#c+@!sJ$M!sp3VO3QBLO!#c++BM!#c+1L!#c+1K!#c+6BN!#=}'!s%2!zm'!s%:!#c32!#c0'!1@:05gO1SBOO1SBP!zk%QO3SBR!s]'!sT$BPO2SBS!s:1OO2SBT!t,35!}o$U!s=4[O3SBV!s=4lO3SBW!#dC+!s/%58Q4aO3SBX!#Jf$SBY!#cc+!|J$Z!uV3!u$+!tu+!tj+!t\+!tN+3cQ!t%%SB[!t#2!0RF&!t0+!s8,!sA>!s8>!sA4!u%,Q!tf3!v$,^!to&!th-]!sf6BY!sE+^!t6'^!sN7[!sN+_!sN3!s86]!s/4!sS8!#hM8!s$C!$u3@!/eU0:O2f:!#Oq-!$VM+!s+$5p!sE/!&^]0!#i_3:!t@1!t/$9O2!1+$-!%jpS!&^[l!1'N1!+z9,Q30O!+|9?!s}@!/Aa&2q!~=%`!$Wl/O!/%Ts3~!t_HGQ5w!t_%!/%d,2cQ2oO3SBb!tm+!vjXB!#aV1!-zP$!#Ti`_!u3,4MO2SBc!/CX'B!0ZEgBc!sr$`!srJ!#W1g4bQ5s!#W11!$|`p!#W-R42!#V@@!#f`8AO6!{0_!#Vo?y!';v+3z!'ka$B!',-&!/pkX\Q!&i}%SBe!{M%6!u2Dg01@n!s?6!vH5g01ARSBf!tS8Bf!z+'!1#f$!0[>+!sS9!to'7g01B2!sI7O5!16]D!%w5D!/3;D!1''\!wR?!,v`$5!/pN+!yv9B!whF!tN<!sy9CO6!y=Ba!ti$!/j#6X!vb<!sw@!%-_$!1|F'!19a'BgO2!#8^+8!s$?!'5OQ!#]d;i3C4__x!'-h$Ci3D5__x1!$[f$!#]{$!/1rHB!1+FU!s%+!#Ly,14Q39!,z<%!1#}&;Q4!&Nj%SQ!1'\+f:Q!/2<+6b!2@R-Q:Jf!#R;'f:!s2$65!#Ll-!%/Z-!,4j%!#[B%5!%}1$O3Q6f!th'F!/iZ%Q1F!&rq+F!ta+;f=Q15f<!#_N0!#K_%f>!+4{,!s>%!&MQ'15f=!tV->!&M]&f!$ck$!&pc$;f<f;O2Q4k!#R0$!0{K$:!s3$!,}o%@O2f!'O6$fOQ1;f?!/kL'!sM%!sw$!s?%!yy$2!#`{O!s+S!#aSS3!&kp$D!#a_4!s+$!1+0>68!$WH%Kp+01QO2Q:]Q:\Q49!yf,!#U@$!$J+%;Q!$8S-!-Pi-BhO2SB!$|L-f5QBiO3f7f!#Xm&S!-xu'QBh!%SA%p+01N!tQ,!#cC'Jf6f8f:f;fKfXf^f2fUfTf~p+01Dp+!%5L,MCOQ!#cPk!#[<$!#XY2B?QBAQ!#W;'BEQ!#V1&Q!#V&'!#U5'!#TG'BN!}r&!'ed>!#7%O?6Q!+i-0!#9{D!#I8Vb!&3j/SBj!sVA!,Uf%s!#6y/!#6_EDSBk!#54&:Q1;f0!&1P$1O2Q6!-6h'!yw%!-6m-1M!}:6!|D'DSBlf!&1?3Q!#ZH0KO!#ZH0J!s=%NO2O3!s/$!$aD&4!yokO4!#gk'B!+>~&B!+rJ$B5O2Q!$^R$!$[:2A>QA@QABQ!$Y_$AEQAGQAI!s2$JQ!$W\$!$Vg'!$Us'!$S}7!s%%!%$r8!,R<,2Of3Q<M!#zJc!%$`1!$~q'!$~g%q!#KN&o!0j-$BmO3Q2d!#S_&!#uoN!07|[71O2!#PR/SBnO6SBo!#J&pBn!+2L?Bo!+23%!tD,!vvE!vs2!0Xg%O3SBp!sB&@pQBm!vk4O!#wph!/kq=!s%%!%&x-!&XC$`f2Q!1Dd$YO!&Ts%!s-$4O2Q6!#@Q&4!$9n'4:!1A<&!%?+03!0W^&`Q<XQ!0+0$!,5$&7!#=-9!#<>H!$Wj1QAV!#oo4TQAUp+01LO5Q4!#:R$!#q,8T!#q,/AUQ1<!sw$<!,5F+!#pA&AMO2f<fLf2!'Oy4!$6>\!,58-!%'V2pB013=p!%'HC0!'Mk&[!${-F!sD-!&=3,i3E1o!tE$!-#;$@f!'Q9AQ1lfrQ1<foflfk!,7f$!s6,Q1z!%Go$!&_&A!yD$<O4fqO4Q9=O4O2g01B!&yv$qQ9=!%em+t!%D&+:dO2SBqO1SB!&Wi/tO!#mn'qO2SBsO3SB!&WiCt!sa+y!sn,O2QBrQBs!#qbIBqQB!&Wd&B!&Wd&_O4QB!&Wd0uO!%f+,sO2SBuO1SB!&Wd2u!#tL0w!uL'uO2SBxO3SBy!&;DEuO1QBw!#tT@fu!t>+!ut'uO!$Xx$BvQBx!uvKuQB!$sI&Bu!%F`,ByQ6?!%>l$!&W\&vO1!&W\1!uM$zO!%BJ0!s7%!v3%s!s7'SB{QBz!#s2-z!#s2/{!#s2'!$W9-fv!s8%!#tT&>q!t:2!s7%!sH$>sQ>q!t/->q!t//>s!t/8Q?!-:#';!#tH%!'?|,u!%eF-t!%0u&!sH&;fw!#ta3!%Ns-ftO!#Ns,sO2fw!%B~%:!,S:$!&V_0x!t:/w!#sU%}!#sU<f{O3SB~!sg0VO3QB}O!#sO,~!#sO,fx!%-f-w!%BN6BkQ!#Cb2!&ZN-fw!uI/vO2fzO2O3fzf2fq!+uo5!#CJWfm!&18$212i!sr-^!sx3!'`V%v!s2$<!s+$:!s+$Bfff:!$~#%ZpB!,EGF!sL$!'Ae$!,E;G>AQ>B!,E;0<3fE!%;n2f\f]O3SC0Q!%w_,C0O1Q!%w@$g01Cjp,1RfZf]f^Q;Cp,3RN!#6a&!#qS15!$ZT'_!/t]/C!#wh4F!#tl+6Y!sP+!%fv7!-VMD!0UNE!#BW85q!#]MF!#\T$72O2SC2!#]X5!tA93s!#N?B=U!#]zFC!#]e2!#CAF!wf&=!}u$6eQ1;f2!u8$O2Q5!-Dv$!&y^+!%=0$f3!sG&!#Aw@!&ua+`O1f^f2fLfV!%5N&Q1!+jYaBj!uVCQ!+dG%!#O|+!-Up2f0f]fT!$Q@&!{T0]f^O3SC!&cu,[!#4B$8@!#4B,C!&cu%!%:d'Z!%<L,!st-^f_O3SC4!sq,OO3SC5!so,4O1SC6Q@{O!+fl%:QC!/S[,\!tK%C5!tK+!s=$_f`O3SC!'Ek,]!%BW%0!tP+:~Q;!'E>%;1Q!,Ey$SC8f0Q;vQ;Y!s>$;Q;7!sU&;}Q;!%;&%;~Q!+oX$SC9f0Q9SQ=DQ=h!t;,gfhO3SC!s5'd!uM&;O2SC<!uP':O1SC=!sI,[O3SC>O2SC?Q9LQC:QC;f5!'IK$i3F1BpB013F!#Dz70!#Dz2i3G1A!sW$G!sQC!%AU&C6!vu0YO3!w<&!u#'7!#9^-]!#9^-\!%AF&!v]%yQ;Z!vF$<Q;=Q!vB%TQ=EQ=~QC<Q!uV&=QC>!uV'!uQO!uLM!&^$8O9!{a$!#Lz$!'#+BZf]O4f^O4Q;CO!#MK';CQ<!s3$faQ:vf^Q!'?/'f`Q1<fMQ!+Li$!+Io/!+#}?9!+#}&:!+#}0!,Jb-k!,Jb$C@!$`p$kfYfb!,Jb6pB!+C8RyQ11Q>FO2!u-m;AQ;Bf0QC@fkfbO!,GOf!tjl!%A>-!tVUSCAQC!&Kp,a!%?u+:!|>&!#M+&dQ13Q;SO1SCB!#Ly-dO1Q;UO3SCC!#LnB!+B-'=:QCBQ1{!sv$!#IoI;SQ;S!xM&;S!#Io%OO4SCDQCC!#Lj/e!#Lj$<lO1SCE!#L`1e!#L`-Q<nO3SCF!#LREe!&`p'e!&`pEe!t9+!#L[&e!#L[%CEQ1{!tj$!uoJ<lQ<!/^V&<!/^V&[O4SCGQCFQ6?ffO!#Lc,fO1O2SCH!#KH%=?O2SCI!#KK/=!%=R+=@Q=!%=G-=!%=G/=@!$@`+CJQ8TQ!#LH':OO2SCK!s~0:!0Z+'Q:QQ:O!s~-:O!s~/:Q!s~-L!#LN/:!1NT$CMQ11fP!&{>$!t1$C!&>a,e!#;p%!+y,%:QC=!sC0YO3QC!-<[%SCNfZ!,@e$!#@r+!%j|'feQ14!-~f-!$S}&SCOf\f!'?<%=_Q1QQ=^O1Q<K!#KC&SCP!#^&+!%fh>!,Ea-!$7A$>!&Fj/2!$7l2!s4'!#m%Y!#Dt@oQ2]QBc!$%S>2!$1--!,EsfQ;_f0Q;`f<fm!,E$x:v!%6h::{O1SC!z/%SC!-[&,?!#Qw$!0f/,1QQCRO1SC!'G:/!so'8CO1SCT!#Bl$U!sn0V!sn&!#?F+U!#?F-?!zP%!0fT0!-[P/!'NW+!0G~%CV!$s{$!#53$!~H0CHQCIQ!}E+CKQCLQ!|>/!{W+!{%+CPQA|Q!$qg+fmQ14Q:!/E=,O3f;O2!w^i!$q^'CV!&Fb5:!&tB,faO2QA~O3Q!+Uh$!+Rh/=<Q==Q=>Q!+QP$=AQ!+P\,:O1Q=FfY!ug$!+Nn'=OQ!&:e-!#=-U!tVl1!+^p]^Q11Q:C!2?`0!&5Z+2\O!&5Z/!#M8D!wF+;kf0!w9&!#M4'l!+^hf!&1y9>GO2Q1lQ:v!#E,%`Q!$uk6!']%$!-2x$3KQ!}d%2Q3LQCRQCS!'B<-CT!|/&W!|v$WO!uT+lQ9!'hL&Q9YO1SCXQ1<!-df$!0bt$!#[o'C!/H+%CY!'Df+4J!$\f$9!-z_,f!#g0,LO2SCZO1SC[!#A5-fO!#al&CZO2O3SC\!#A=Bf!s^+y!sk,O2QC[Q1{QCZ!#>XKCZQCZ!sl&!tL$<O<fQO4SC]QC\!#AI/gO!sl$=?O1SC^!#AI1!sC$!#AI'=@O3SC_!#AIEg!#AI'g!#AIE!/Cp'8PO<QC^Q1{!t^$!ucJ=?Q=?!uc&=?!uc&]O4SC`QC_Q6!/CZ%!#A=&!/Am$Ca!#@=%9bO2SCb!#@=/9!,\t'Q9fQ9b!#@=,9b!#@=-9!-aW,CcQ8[Q1!$\50=QO2SCdO2SCe!t10CdO!#h%0!sK%fQCd!t<-Cd!t</C!t</gQ8bQ11fBf!#Qh/!&`~-f!&`{%ChO2fSf>O1Q<Kf]!/wm$!#A%+jO2Q!,2#&SC!/1=L!#4X>4x!#{t/!#47J4!'u[$!#40$Q!1gr/!#4,33;i3H2z4!s2$Hi3I2H!s2%!0w8$!#4K-!#Oo1lQ:L!#>C'LO1SCjQ1<!-sB$5SCkQ4}Q:LQ!s<,!1gh$pB!%yF-CY!+~/-!%%V2:Lf!xO$!#pO'ClO2!#3J$!}9%!zZ0CaQCbQ!yW+CeQ!xM+A!,z]2Q>QfiO3SCm!xc0VO3QCh!#?O-m!y,2Y!y,/!#jO'!y-3!xnj!+r:46^!#:T%b!#:=T!|\%4Q6<!#Q<$!#Ha/!#:J$p!#:J@!#{d$3H!y7I!tD'Cl!+q~2!s@$5I!zd&!+q84!{+%n!sF/!,=gPB!,Sf2Q>RfjO3SCn!x<,I!%{{-H!&$/2Cn!xh/I!xh/H!xh/T!~g%!#c/,kflO3SCoQ!'dn,CoO1Q!'dO$SCpf^f@!#3D0k!#MG'iQ:X!#M;+q!-_@'!&WW`4v!#3PG!wA'J!#=f%!x{l!+`y/!,JW$!+`y7QCkQ5T!#3>2!,2x-@!%[kB!z7'lQ:{!#@y$!,Mo$!#@2$!%7x+8C!#@{$!-+W$!-PDEe!$,9/9Yfa!#@w$f@f?!%7t<feQ9Y!'s7,Uf1!#5b%!t=B!/^808Cf`!t~&?f>!$z<+<!+z<%Q3K!#D'$2Q3LQ<6Q<7!s1&9Q1QQ<!,[@%>I!tA$5Q<;Q<GO2Q<!,o%$0Q;6!}:0!,R+-!#;w$SCrO1Q<8Q!+q~&!#O<%!,&;$!,Q['14Q=G!#7]$!#xg&c!&7C$O!2P</!$J1'47ff!'qC$hQ>N!}8$!+RN,gQ3CO!'rx,iQ!'rl&!#epMgfjO4fkO4Q3E!#ep+3EQ=!%,M%!&&`0!svDhfkO4flO4SCsQ6!+'/:!128/Q:U!'z''Q:UO!xs$JfI!&P4%C!%yc$1lfmfkf6fg!,Qd$!ws&!+&e%kO2SCu!#;o5fm!#Yh$!#7x'2SC!$%`%!zI0oQ:UfmO5SCwO2SCxO2i3J3BLKpB113J!s+$<pB112v!s+$!,Ro6!,Rd-e!#B$$1Q<@Q!,0T&!xP&CrQ!%D/1<tfc!y+/b!z}&!y,:<Efe!y,%gQ>K!y,3fQ<E!y,/h!'xB+!y,MffiO4fjO4Q<!y,-<E!w6'i!#81$!#@-;fl!+{:$!w=,O!uc%!ye@Cs!t=&SCyQ!xf%f0O2QCx!#3$&!tm%!s%,!#}d$C!%@0,SCz!$D?A!#^1,SC{!$DGh!#Rw$!$@',SC|!#~IC!t$?:^!su$xQ11Q<O!+xT-!$B9NBpQ@pO!+yR32o!s=%3u!%:}/!&E`r<!$AI$SC}Q1;!$Ax%<E!$A'&!$AB0!#5]$2SC~Q<W!~<'f5!s3$!%r'7!$A?=f0QCwQCuQCvQCtQCyf:f1!&DS&Q1lflfjQ1<fffe!,H9$!s6,f>!#<?-J!s+$!1:u$v!s+$!,H?0cf0fZfVfUfIfHf6O!sP%!,HA$;9!|',5U!+v/$=!{kG!}C5bfeO4ffO4Q:L!#6O9!-f53!#=$&Q9Z!#6O$DfC!&?9+SD0!#<}$!#6B-eO2SD!~'8g!+3i$!~'/!#6?3iQ9ZfgO5SD!#bH%!#F:,;\!um,D!,yi%fdO1QD!$^]%!tU$!tJ;0!tJ6!t3-3!-}8Q!#El$!#E@'!#Dv-<~Q=0f0fq!,<pvfQ;\O!,<pB!y'McffO4fgO4Q8KO4O2SD3!y-6!-i&0:NffQ>PQ1<fEfD!#<N%D!#8,'5Ufe!,>7+fO2SD5!yD%6!wi'5!,>76jQ:NfhO5SD7!xi4!uS+!sj/4nO2Q!sS0!#3G/1Q!#7j,!#7HD!#6hm!%In%!#6hX!,1O-3qO2!sq%!#6{64v!#6{z!#6i-47!#6i/C~!xR&4!+xy$!#6c,4J!#6cWD7QD5feQD4QD3f5f8!#6b'!,-=0gQ>!0:M/!,-=,`fVf8Q1pQ9]Q!/GZS9^Q!/Ft&!/Fq%9dQ!/ExK9eQ!/E4$9fQ!/DN&!#3Hb!$oQ>!#wN86D!,-A-!+g;&6B!+g;R!$>xE!$[/O=R!&1m?=S!&1m%SD!1dvC!,/bE!s=9!&49-!%1ImhQ2i!#C/,D9!,i7VD9!,i7'!1gpDD!29D[z!vsFD8!,02/!,/6+!$xi[!/?[W=W!#[1%5D!,/-&5D!,/-25C!$^_+!#Ke$7f5O3SD:!,hH&D:!,hH7!sZ&=[!$_;&=\!2yQ'f=!s{58O3SD;!s{+;!,iE9Q6!-#i/!$_\:!s+;!#5v<!/@c>:;Q7DQ7C!$tM$!#C/&>jO1fpfofnf;fBfCfGf3f1feO@!#6S$!s+$!#uzZ!,0'%ffdfc!/+9%6:!s5,f8!,0$Ti3K2P!'w<$K!s8%!s+$Ji3L3SH!tY$3LQ!$O$%C!$O$/!,0BFQ!#[I=!+`lCUfXO4fYO4Q=a!+`l$\!#[y0=fXQ><Q1<f7f6!+`l0ZfXfWfTfSO!+`l+>@!#A%1\Q8=fT!+`l2XO!+Zk7ZfTO!#GeB!sw$ZO!+`l5!vV$3!$EM$;!$BN'1!sK$!$Sd8:!w0$t!s+$s!$C$,128!sX%12U12Uf0!#Fe$3:i3M2p!x9%!yG$!#La&n0112u01020101!sV'!+o,%u!wh?34Q7FQ7XQ1kfL!wA06kfIQ7WQ7V!+Us$!0\W2HQ7W!%n9$!xQAGfJO4fKO4Q6u!xQ%N!t607]fJQ7^Q!0\HXJfHfGfDfCO!+nI/H!#v+%!x%0LQ6kfD!xz3H!xz35R!xg8!sd$J!xg9!sI&JO1f@O6Q75!0ud%!#g=/!#dY?Q2?fK!0z,1I!uR$F!#Iy+O2Q5S!tg3!s`&fI!uz%!zD%!1i,$y!zDCi3N3LRn!ya$Ni3O3Ef'!s3$Oi3P2NL!s2$!%3:$!#SW-d!s+$!#3-$!1j]$!#_@$h!s+$i!s+$!1kY$!1juSi3Q2IHpB013!%3e$:f0!$+g%:o").
Qed.

  Theorem split_tree11 :
    3 * zsum (map (ecost11 (fun y => R y + blx y))
                (emits (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0
                   (if lens 0 =? 0 then 138 else 7) (if lens 0 =? 0 then 3 else 4)))
    <= hsplit3 R lens mc.
  Proof.
    unfold hsplit3. pose proof (LR 0 ltac:(lia)) as L0.
    pose proof (emits_split11 (Z.to_nat (mc + 1)) 0 (-1) (lens 0) 0 (if lens 0 =? 0 then 138 else 7)
                  (if lens 0 =? 0 then 3 else 4) (-1) 0 ltac:(f_equal; lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
                  ltac:(lia)
                  ltac:(intros i Hi; lia)
                  ltac:(intros _; destruct (Z.eqb_spec (lens 0) 0) as [E|E]; cbv iota; split; intros X; lia)
                  ltac:(intros _ X; lia)
                  ltac:(intros _; split; lia)) as X.
    assert (P0 : pend11 0 (lens 0) 0 (-1) 0 = 0).
    { destruct (Z.eq_dec (lens 0) 0) as [Z0|Z0].
      - rewrite (pend_q011 _ _ _ _ _ Z0). lia.
      - rewrite (pend_c011 _ _ _ _ _ Z0 eq_refl). replace (0 - -1 - 1) with 0 by lia. rewrite zgap0_11. lia. }
    rewrite P0 in X. lia.
  Qed.
End Split.

(** one tree: its scan adds at most hsplit3 (/ 3) to the weighed bl counts *)
Lemma tree_part11 : forall (R : Z -> Z) s0 t mc (L5 : Z -> Z) b,
  (forall y, 0 <= R y) -> 0 <= mc <= 285 -> mc + 1 < arr_len (tree_dl s0 t) ->
  (forall i, 0 <= i <= mc + 1 -> L5 i = Len (set_Len s0 t (mc + 1) 65535) t i) ->
  (forall i, 0 <= i <= mc -> 0 <= L5 i <= 15) -> L5 mc <> 0 ->
  arr_len b = 39 -> bnn b -> bsum b + (mc + 1) < 65536 ->
  let b' := fold_left em_upd (scan_E s0 t mc) b in
  3 * wsum (fun y => R y + blx y) b' <= 3 * wsum (fun y => R y + blx y) b + hsplit3 R L5 mc
  /\ arr_len b' = 39 /\ bnn b' /\ bsum b' <= bsum b + (mc + 1).
Proof.
  intros R s0 t mc L5 b RNN MC ML LQ L15 LMC LB NN BS. cbv zeta.
  set (lens := Len (set_Len s0 t (mc + 1) 65535) t).
  assert (LL : forall i, 0 <= i <= mc -> 0 <= lens i <= 15)
    by (intros i Hi; unfold lens; rewrite <- LQ by lia; apply L15; lia).
  assert (LM : lens mc <> 0) by (unfold lens; rewrite <- LQ by lia; exact LMC).
  set (mx := if lens 0 =? 0 then 138 else 7). set (mn := if lens 0 =? 0 then 3 else 4).
  assert (Hmn : mn = 3 \/ mn = 4) by (unfold mn; destruct (lens 0 =? 0); lia).
  assert (SE : scan_E s0 t mc = emits (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn) by reflexivity.
  rewrite SE.
  destruct (emits_cover (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn ltac:(lia) ltac:(lia)) as (CV & CT).
  pose proof (emits_shape (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn Hmn LL ltac:(intros; reflexivity) ltac:(lia))
    as SH.
  destruct (emits_bits s0 (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn b LB NN ltac:(lia) ltac:(lia) Hmn LL
              ltac:(intros; reflexivity) ltac:(lia)) as (_ & LB' & NN' & BS' & _).
  rewrite (fold_w11 (fun y => R y + blx y) _ b LB NN SH CT ltac:(lia)).
  pose proof (split_tree11 R lens mc RNN MC LL LM) as SP. fold mx mn in SP.
  rewrite (hsplit3_ext11 R lens L5 mc ltac:(lia)) in SP by (intros i Hi; unfold lens; symmetry; apply LQ; lia).
  split; [lia|]. split; [exact LB'|]. split; [exact NN'|]. lia.
Qed.

Lemma wsum_zero11 : forall w b, (forall y, 0 <= y < 19 -> arr_get b y = 0) -> wsum w b = 0.
Proof.
  intros w b ZB. unfold wsum. transitivity (zsum (map (fun _ : Z => 0) (ziota 0 19))).
  - apply zsum_map_ext. intros y Hy. apply in_ziota in Hy. rewrite (ZB y ltac:(lia)). ring.
  - vm_compute. reflexivity.
Qed.

Lemma bsum_zero11 : forall b, (forall y, 0 <= y < 19 -> arr_get b y = 0) -> bsum b = 0.
Proof.
  intros b ZB. unfold bsum. transitivity (zsum (map (fun _ : Z => 0) (ziota 0 19))).
  - apply zsum_map_ext. intros y Hy. apply in_ziota in Hy. apply ZB. lia.
  - vm_compute. reflexivity.
Qed.

Lemma nth_nn12 : forall (l : list Z) k d, 0 <= d -> forallb (fun x => 0 <=? x) l = true -> 0 <= nth k l d.
Proof.
  intros l k d D H. revert k. induction l as [|x r IH]; intros k; destruct k; cbn [nth]; try lia.
  - cbn [forallb] in H. apply andb_true_iff in H. destruct H as (H & _). apply Z.leb_le in H. exact H.
  - apply IH. cbn [forallb] in H. apply andb_true_iff in H. exact (proj2 H).
Qed.

Lemma pbl_R_nn12 : forall n y, 0 <= pbl_R n y.
Proof. intros n y. unfold pbl_R. destruct (n =? 128); apply nth_nn12; try lia; vm_compute; reflexivity. Qed.

(** P4 (lane C's, absorbed by        ) *)
Theorem P4_ok : P4_obl.
Proof.
  unfold P4_obl. intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP.
  unfold P4_split. intros LS2.
  pose proof (pbl_depth syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2) as (DL & DD).
  destruct NP as (FB & EfY1 & EfY2 & EfY3 & EfY4 & EfY5).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5
              (set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)))
              EfY1 EfY2 EfY3 EfY4 EfY5 eq_refl)
    as (LL & LzL & LD' & LzD & LB & LzB & b4 & FF).
  pose proof (@ff_LENS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LENS.
  pose proof (@ff_LEND _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LEND.
  pose proof (@ff_RL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RL.
  pose proof (@ff_RD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RD.
  pose proof (@ff_EY3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY3.
  pose proof (@ff_EY4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY4.
  pose proof (@ff_LQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ2.
  pose proof (@ff_LQ3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ3.
  pose proof (@ff_BL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as BL2.
  pose proof (@ff_B0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as B0.
  pose proof (@ff_TL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL2.
  pose proof (@ff_TL3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL3.
  pose proof (fs0_flush_pre syms s buf len last FB) as FP.
  pose proof (fs0_fields syms s buf len last FB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLF & _).
  assert (HD : pbl_hd (LS s) <= 11) by (unfold pbl_hd; destruct (LS s =? 128); lia).
  set (R := pbl_R (LS s)).
  assert (RNN : forall y, 0 <= R y) by (intros y; apply pbl_R_nn12).
  (* ---- the bl counts start at zero ---- *)
  assert (ZB2 : forall y, 0 <= y < 19 -> arr_get (ds_bl_tree_fc fY2) y = 0) by (intros y Hy; rewrite BL2; apply B0; exact Hy).
  assert (NN2 : bnn (ds_bl_tree_fc fY2)) by (rewrite BL2, <- BLF; exact (fp_fb _ FP)).
  assert (LB2 : arr_len (ds_bl_tree_fc fY2) = 39) by (unfold tree_lens in TL2; destruct TL2 as (_ & _ & _ & _ & X & _); exact X).
  pose proof (wsum_zero11 (fun y => R y + blx y) _ ZB2) as W2.
  pose proof (bsum_zero11 _ ZB2) as S2.
  destruct (bt_U_facts s TL) as (_ & _ & MCL & _).
  destruct (bt_U_facts s TD) as (_ & _ & MCD & _).
  (* ---- the literal / length tree's scan ---- *)
  assert (AL2 : bt_mc s TL + 1 < arr_len (tree_dl fY2 TL)).
  { unfold tree_lens in TL2. destruct TL2 as (_ & X & _). change (tree_dl fY2 TL) with (ds_dyn_ltree_dl fY2). lia. }
  assert (E3 : ds_bl_tree_fc fY3 = fold_left em_upd (scan_E fY2 TL (bt_mc s TL)) (ds_bl_tree_fc fY2)).
  { rewrite EY3, (scan_fold11 fY2 TL (bt_mc s TL) ltac:(lia) AL2). reflexivity. }
  destruct (tree_part11 R fY2 TL (bt_mc s TL) (Len fY5 TL) (ds_bl_tree_fc fY2) RNN ltac:(lia) AL2 LQ2
              ltac:(intros i Hi; pose proof (DL i Hi); lia)
              ltac:(destruct (LENS _ MCL) as (E & X); lia)
              LB2 NN2 ltac:(lia)) as (PL & L3 & N3 & S3).
  rewrite <- E3 in PL, L3, N3, S3.
  (* ---- the distance tree's scan ---- *)
  assert (AL3 : bt_mc s TD + 1 < arr_len (tree_dl fY3 TD)).
  { unfold tree_lens in TL3. destruct TL3 as (_ & _ & _ & X & _). change (tree_dl fY3 TD) with (ds_dyn_dtree_dl fY3). lia. }
  assert (E4 : ds_bl_tree_fc fY4 = fold_left em_upd (scan_E fY3 TD (bt_mc s TD)) (ds_bl_tree_fc fY3)).
  { rewrite EY4, (scan_fold11 fY3 TD (bt_mc s TD) ltac:(lia) AL3). reflexivity. }
  destruct (tree_part11 R fY3 TD (bt_mc s TD) (Len fY5 TD) (ds_bl_tree_fc fY3) RNN ltac:(lia) AL3 LQ3
              ltac:(intros i Hi; pose proof (DD i Hi); lia)
              ltac:(destruct (LEND _ MCD) as (E & X); lia)
              L3 N3 ltac:(lia)) as (PD & _).
  rewrite <- E4 in PD.
  lia.
Qed.

(** P7 with P4 discharged: dyn_need's conclusion at LS = 128 / 256 from lane A's P3 and        's P2 *)
Theorem P7_ok4 : P2_obl -> P3_obl ->
  forall syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh,
  FBS syms s buf len last ->
  fY1 = build_tree (fs0 s) TL -> fY2 = build_tree fY1 TD -> fY3 = scan_tree fY2 TL (ds_l_max_code fY2) ->
  fY4 = scan_tree fY3 TD (ds_d_max_code fY3) -> fY5 = build_tree fY4 TB ->
  fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)) ->
  fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3 ->
  fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1) ->
  P7_need syms s fY6 fXh.
Proof. intros H2 H3. exact (P7_ok H2 H3 P4_ok). Qed.

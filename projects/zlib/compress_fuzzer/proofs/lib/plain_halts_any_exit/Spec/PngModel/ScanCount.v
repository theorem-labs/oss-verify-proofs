(** * ScanCount — (S): [scan_tree] counts exactly what [send_tree] will emit.

    OWNER: huffman-id.  TL ruled this next (§TL-ACK-COVER); it is the obligation
    HuffCover.v named as (S) and it completes that interface.

    WHAT IT SAYS.  [scan_tree] exists so [build_bl_tree] knows how often each
    code-length symbol will be used.  Its correctness property is therefore not
    about bits at all: it is that its frequency table IS the symbol multiset of
    the stream [send_tree] goes on to emit.  That is what this file proves, as an
    exact equation in both directions rather than a positivity bound, because
    HuffCover's (B) side wants "positive frequency" and a future optimality
    argument would want the counts.

    WHY IT IS THE SAME INDUCTION AS B1.  [Trees.v]'s own header says [scan_go] and
    [send_go] "share their control flow exactly; only the action differs".  So the
    proof walks the two in lockstep, and every arm's frequency increment has to
    match that arm's item symbols:

      count' < mincnt      scan: freq[curlen] += count'
                           send: repeat (CLit curlen) count'   -> count' copies
      curlen <> 0, <> prev scan: freq[curlen] += 1; freq[16] += 1
                           send: [CLit curlen; CRep curlen (count'-1)] -> [curlen;16]
      curlen <> 0,  = prev scan: freq[16] += 1
                           send: [CRep curlen count']          -> [16]
      curlen = 0, k <= 10  scan: freq[17] += 1     send: [CZ3 k]  -> [17]
      curlen = 0, k >  10  scan: freq[18] += 1     send: [CZ11 k] -> [18]

    THE TWO HYPOTHESES THAT ARE NOT DECORATION.
    (1) [t_setfreq] applies [u16] ([Trees.v:227]), so the equation is false if a
        count wraps.  A no-wrap budget is carried: each trip adds at most 3 to any
        single slot (the short-run arm is bounded by [mincnt <= 4], the others add
        1 twice), and there are at most 286 trips, so 858 is the true ceiling —
        far under 65536, but it has to be CARRIED rather than waved at.
    (2) Real code lengths are at most 15, which is what makes [curlen] and the
        repeat symbols 16/17/18 DIFFERENT SLOTS.  Without it the [curlen <> prev]
        arm's two increments could collide and the multiset would be wrong.  This
        is the same kind of index-disjointness the sentinel findings turned on.

    NOTE ON A SHARED SLOT, since it surprised me: [t_freq] and [t_code] are
    ALIASES for [tr_fc] ([Trees.v:219-221]) — zlib's [ct_data] union. So the
    frequencies this file counts and the codes [gen_codes] writes occupy the SAME
    physical array. That is sound in zlib's order (scan, then build, then gen) but
    it means a statement mentioning both at once needs care about which phase it
    is in. Nothing here mentions [t_code]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes ClStream SendItems SendGo SendGoLens SendGoWf HuffCover.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ScanCount () := KReplay.lz_vm "##r<I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees4Tree00!tj,7Numbers7BinNums1Z!sD/!ti$5Logic2eq00C!tbw5t_lenC56Stdlib6ZArith6BinInt1Z3addK!t~?2!sD=8positive03!sKG1!up83and00!tn<2le!tm@1!uP=sub!teG2!tJ>t!u%3Peano2le!u$>6to_nat!x;r9ScanCount6Budget!yCx6t_freq!t&x7scan_go!v7|:hid_zcoun!wCtHuffCover:items_syms!t2r6SendGo:send_!t4$K!#59?1C!|\78eq_ind_rC4!z]&9micromega;ZifyClasses7rew_iff!|L=max!sjB5mkrel!{n=of!{n$!sF24Znat5Nat2Z6inj_le!t5Eapp!sK68ZifyInst@!t8%_!}/%_eqK!#6a:!#34<8max_spec!#7E8or00!wV<4list01I!tq5:ZM!uI,!t?$!y?$!#8S3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!zc?!sF$1!t@A=!t@0C!y}<4find!#7o{>!#7o+_nil!#5^@!#=U<3ltb!#D6;4andb!sa=eqb!#;Kw9t_setfreq!th=neg!tKy7REP_3_6!vP>e!umzREPZ_3_1!#Fbx;!t,$11_138!#IOq8ClStream6CLItem!#Jy=3app!sC,5Lists7ListDef6repeatK!tk~tem!#4A>list02!tO~!tO$!t/~!t/%3!t/~!t/$4!#@?=8inj_succ!sJ>9is_nonneg!#71A!#4g<6ltb_geK!#?6L!#;>D5Psatz06!sOK2!tLN1!#@<?3!sD@1!#@<E8!#=lH3!w7<6option!#>]J5!#>:D4!u,F5!vaN3!svF6!sJF!#@EE5!#Ij=ul!#54;9andb_prop!zv=eqb_eq!sF?_d!#H036Specif7sum!#@Q$!#LG73not!s?86!#L`$!{>K4!v?>3Pol!#6A-!#Vm5!wnG7!#Ja75False!#Gu7!#L\-;!#NW%_rev!#B?{;!#VA$_mono!#PU8!tP%fl!#4R@l!#X4|:step_short!xIK5!sOK7!u+|<b!vw%!u-$!#GF~!#GF'app!t6|E!#X;+_!#@N$_li!uM~!t=-!#UH-4Bool!s'$=negb_true!#Wb?7eqb_n!#]]s!tx,8!z[$tw!#]b}!y_&!t2~tB!w6-lit_rep!vP~tep_one!vP~!vP%!t2~!z`0re!z`7>!z`$fals!za%!tX{=!tX-z!#:3F:!sJ<!#Y~$2!sjF2!vw~!vw,z11".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** Counting vocabulary *)

Definition hid_zcount (s : Z) (l : list Z) : Z := Z.of_nat (count_occ Z.eq_dec l s).

Lemma hid_zcount_app : forall s l1 l2, hid_zcount s (l1 ++ l2) = hid_zcount s l1 + hid_zcount s l2.
Proof.
  intros s l1 l2. unfold hid_zcount. rewrite count_occ_app, Nat2Z.inj_add. reflexivity.
Qed.

Lemma hid_zcount_nil : forall s, hid_zcount s [] = 0.
Proof. reflexivity. Qed.

Lemma hid_zcount_one_same : forall s, hid_zcount s [s] = 1.
Proof.
  intro s. unfold hid_zcount. cbn [count_occ].
  destruct (Z.eq_dec s s) as [_|Hne]; [reflexivity|exfalso; apply Hne; reflexivity].
Qed.

Lemma hid_zcount_one_diff : forall s a, a <> s -> hid_zcount s [a] = 0.
Proof.
  intros s a Hne. unfold hid_zcount. cbn [count_occ].
  destruct (Z.eq_dec a s) as [Heq|_]; [exfalso; apply Hne; exact Heq|reflexivity].
Qed.

Lemma hid_zcount_repeat_same : forall s k, hid_zcount s (repeat s k) = Z.of_nat k.
Proof.
  intros s k. induction k as [|k IH]; [reflexivity|].
  cbn [repeat]. unfold hid_zcount in *. cbn [count_occ].
  destruct (Z.eq_dec s s) as [_|Hne]; [|exfalso; apply Hne; reflexivity].
  rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma hid_zcount_repeat_diff : forall s a k, a <> s -> hid_zcount s (repeat a k) = 0.
Proof.
  intros s a k Hne. induction k as [|k IH]; [reflexivity|].
  cbn [repeat]. unfold hid_zcount in *. cbn [count_occ].
  destruct (Z.eq_dec a s) as [Heq|_]; [exfalso; apply Hne; exact Heq|exact IH].
Qed.

Lemma items_syms_app : forall xs ys,
  items_syms (xs ++ ys) = items_syms xs ++ items_syms ys.
Proof. intros xs ys. unfold items_syms. apply flat_map_app. Qed.

Lemma items_syms_repeat_lit : forall c k,
  items_syms (repeat (CLit c) k) = repeat (Z.of_nat c) k.
Proof.
  intros c k. induction k as [|k IH]; [reflexivity|].
  cbn [repeat items_syms flat_map item_syms app]. f_equal. exact IH.
Qed.

(** The four arm shapes, kept as lemmas rather than reduced with [cbn]: a
    [cbn [app]] flattens the very [++] that [hid_zcount_app] has to match, and the
    failure then reads as if [hid_zcount_app] were wrong. *)
Lemma items_syms_lit_rep : forall c p k,
  items_syms [CLit c; CRep p k] = [Z.of_nat c; REP_3_6].
Proof. reflexivity. Qed.

Lemma items_syms_rep : forall p k, items_syms [CRep p k] = [REP_3_6].
Proof. reflexivity. Qed.

Lemma items_syms_z3 : forall k, items_syms [CZ3 k] = [REPZ_3_10].
Proof. reflexivity. Qed.

Lemma items_syms_z11 : forall k, items_syms [CZ11 k] = [REPZ_11_138].
Proof. reflexivity. Qed.

Lemma hid_zcount_two : forall s a b, hid_zcount s [a; b] = hid_zcount s [a] + hid_zcount s [b].
Proof. intros s a b. change [a; b] with ([a] ++ [b]). apply hid_zcount_app. Qed.

(** ** Reading a frequency back out of a [t_setfreq] *)

Lemma t_freq_setfreq_same : forall t i v, t_freq (t_setfreq t i v) i = u16 v.
Proof. intros t i v. unfold t_freq, t_setfreq. cbn [tr_fc]. apply zset_same. Qed.

Lemma t_freq_setfreq_other : forall t i v j,
  j <> i -> t_freq (t_setfreq t i v) j = t_freq t j.
Proof.
  intros t i v j H. unfold t_freq, t_setfreq. cbn [tr_fc]. apply zset_other. exact H.
Qed.

(** ** The per-trip steps, as standalone lemmas

    Factored out of the induction deliberately.  Written inline they nest five
    deep inside four arms, and every one of tonight's bullet-misalignment
    failures came from exactly that shape.  Each lemma below carries its own
    no-wrap side condition, so the induction only has to supply arithmetic. *)

Lemma step_short : forall bl i cnt s,
  0 <= t_freq bl i -> t_freq bl i + cnt <= 65535 -> 0 <= cnt ->
  t_freq (t_setfreq bl i (t_freq bl i + cnt)) s
  = t_freq bl s + hid_zcount s (repeat i (Z.to_nat cnt)).
Proof.
  intros bl i cnt s H0 H1 H2.
  destruct (Z.eq_dec s i) as [->|Hs].
  - rewrite t_freq_setfreq_same, hid_zcount_repeat_same.
    unfold u16. rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia.
    rewrite (hid_zcount_repeat_diff s i) by lia. lia.
Qed.

Lemma step_one : forall bl i s,
  0 <= t_freq bl i -> t_freq bl i + 1 <= 65535 ->
  t_freq (t_setfreq bl i (t_freq bl i + 1)) s = t_freq bl s + hid_zcount s [i].
Proof.
  intros bl i s H0 H1.
  destruct (Z.eq_dec s i) as [->|Hs].
  - rewrite t_freq_setfreq_same, hid_zcount_one_same.
    unfold u16. rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia.
    rewrite (hid_zcount_one_diff s i) by lia. lia.
Qed.

(** The two-slot arm.  [i <> j] is where "code lengths are at most 15, the repeat
    symbols are 16/17/18" earns its place: without it the two increments could
    land on one slot and the multiset would be wrong. *)
Lemma step_two : forall bl i j s,
  i <> j ->
  0 <= t_freq bl i -> t_freq bl i + 1 <= 65535 ->
  0 <= t_freq bl j -> t_freq bl j + 1 <= 65535 ->
  t_freq (t_setfreq (t_setfreq bl i (t_freq bl i + 1)) j
            (t_freq (t_setfreq bl i (t_freq bl i + 1)) j + 1)) s
  = t_freq bl s + hid_zcount s [i; j].
Proof.
  intros bl i j s Hij H0i H1i H0j H1j.
  (* name the intermediate tree: rewriting inside the VALUE argument of the outer
     t_setfreq does not find its pattern, and the failure reads as if
     t_freq_setfreq_other were wrong. *)
  set (b1 := t_setfreq bl i (t_freq bl i + 1)).
  assert (Hj1 : t_freq b1 j = t_freq bl j)
    by (unfold b1; apply t_freq_setfreq_other; lia).
  rewrite Hj1, hid_zcount_two.
  destruct (Z.eq_dec s j) as [->|Hsj].
  - rewrite t_freq_setfreq_same, hid_zcount_one_same.
    rewrite (hid_zcount_one_diff j i) by lia.
    unfold u16. rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia.
    rewrite (hid_zcount_one_diff s j) by lia.
    unfold b1.
    destruct (Z.eq_dec s i) as [->|Hsi].
    + rewrite t_freq_setfreq_same, hid_zcount_one_same.
      unfold u16. rewrite Z.mod_small by lia. lia.
    + rewrite t_freq_setfreq_other by lia.
      rewrite (hid_zcount_one_diff s i) by lia. lia.
Qed.

(** ** The budget, in monotone form

    [t_freq bl s <= 3 * n] rather than a shrinking allowance: each trip adds at
    most 3 to any one slot and advances [n] by one, so the bound grows exactly as
    fast as the counts can.  With [n <= 286] it gives [<= 858], far under the
    [u16] wrap at 65536 — but it has to be carried, because [t_setfreq] truncates.

    THE CEILING IS REAL, NOT DEFENSIVE: the short-run arm can add 3 at once
    (bounded by [mincnt <= 4]), and the two-slot arm adds 1 twice. *)
Definition Budget (bl : Tree) (n : Z) : Prop :=
  forall s, 0 <= t_freq bl s /\ t_freq bl s <= 3 * n.

(* [3 * (n + 1) <= 65535] is the no-wrap ceiling.  [Budget] alone does NOT bound
   [n], so without it the sum can exceed the u16 and the truncation bites; the
   caller supplies it from [n <= maxc + 1 <= 286]. *)
Lemma Budget_mono : forall bl n m, Budget bl n -> n <= m -> Budget bl m.
Proof. intros bl n m Hb Hnm s. destruct (Hb s) as [Ha Hbb]. lia. Qed.

Lemma budget_short : forall bl i cnt n,
  Budget bl n -> 0 <= n -> 0 <= cnt <= 3 -> 3 * (n + 1) <= 65535 ->
  Budget (t_setfreq bl i (t_freq bl i + cnt)) (n + 1).
Proof.
  intros bl i cnt n Hb Hn Hc Hceil s. destruct (Hb i) as [Hi0 Hi1].
  destruct (Z.eq_dec s i) as [->|Hs].
  - rewrite t_freq_setfreq_same. unfold u16.
    rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia. destruct (Hb s) as [Ha Hbb]. lia.
Qed.

Lemma budget_one : forall bl i n,
  Budget bl n -> 0 <= n -> 3 * (n + 1) <= 65535 ->
  Budget (t_setfreq bl i (t_freq bl i + 1)) (n + 1).
Proof.
  intros bl i n Hb Hn Hceil. apply (budget_short bl i 1 n Hb Hn); lia.
Qed.

(** The two-slot arm's budget concludes at [n + 1], NOT [n + 2], and that is the
    point: [i <> j] means each SLOT gains only one even though two slots move.  A
    proof that chained budget_one twice would conclude [n + 2], which is WEAKER
    (Budget at a larger index bounds less) and would not match the recursion — so
    the looser route is not merely inelegant, it does not compose. *)
Lemma budget_two : forall bl i j n,
  i <> j -> Budget bl n -> 0 <= n -> 3 * (n + 1) <= 65535 ->
  Budget (t_setfreq (t_setfreq bl i (t_freq bl i + 1)) j
            (t_freq (t_setfreq bl i (t_freq bl i + 1)) j + 1)) (n + 1).
Proof.
  intros bl i j n Hij Hb Hn Hceil.
  set (b1 := t_setfreq bl i (t_freq bl i + 1)).
  assert (Hb1j : t_freq b1 j = t_freq bl j)
    by (unfold b1; apply t_freq_setfreq_other; lia).
  intro s.
  destruct (Hb i) as [Hi0 Hi1]. destruct (Hb j) as [Hj0 Hj1].
  destruct (Hb s) as [Hs0 Hs1].
  destruct (Z.eq_dec s j) as [->|Hsj].
  - rewrite t_freq_setfreq_same, Hb1j. unfold u16.
    rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia. unfold b1.
    destruct (Z.eq_dec s i) as [->|Hsi].
    + rewrite t_freq_setfreq_same. unfold u16. rewrite Z.mod_small by lia. lia.
    + rewrite t_freq_setfreq_other by lia. lia.
Qed.

(** ** THE INDUCTION

    [scan_go] and [send_items] walked in lockstep.  With the per-trip steps
    factored out above, each arm is: rewrite the step, apply the IH, discharge the
    budget. *)
Lemma scan_go_counts : forall f t maxc n prevlen nextlen count maxcnt mincnt bl s,
  t_len t (maxc + 1) = 65535 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  0 <= count -> 0 <= n - count -> n <= maxc + 1 -> 0 <= maxc <= 285 ->
  nextlen = t_len t n ->
  (maxc < n -> count = 0) ->
  (Z.to_nat (maxc + 1 - n) <= f)%nat ->
  mincnt <= 4 ->
  Budget bl n ->
  t_freq (scan_go f t maxc n prevlen nextlen count maxcnt mincnt bl) s
  = t_freq bl s
    + hid_zcount s (items_syms (send_items f t maxc n prevlen nextlen count maxcnt mincnt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ScanCount ()) [] "#-|Sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g0000S10g000OQ!s-$10S11g002LS12Q!s%61Q12g002jS13!s1%3DS14f9g004_S15f8g005<S16g005ZS17O1O2S18O2Q!s:$6?S19Q!s%N7O1O1S1:O1S1;O1!s$;S1<O3S1=!td%6dS1>g007?S1?g007[S1@f0O2S1AQ1?f0f:O2O2Q1>Q1?Q1@Q14f<f!tx$BO2!s:$BQ16Q1;O1S1CO2O2pB1000i201ipB1120S1D!sc%f6O2S1E!s3%g0089S1Ff:f7O2O2S1GQ1?f;Q15f<!sy$!v0$O2S1H!tM+f=!tC$f=!sG$9g008VS1I!u|-I!s%'!v,&JO1S1KO1S1L!uz/M!t$%NQ!we$f;Q14f?f=O2O3S1Og009;S1Pf?f>O2!sJ&<Q1@O3!uT%S1Qg009WS1Rg00:1S1SQ1FQ15f@!u1,f?O2O1S1Tf!vI%f;!sB$!t`$UO2S1Vg00:QS1Wf;fAO2S1XQ!yD'<1S1Yg00=MS1ZfEfDfCfBfAf@f?f>f=f<O:f;O2Q15Q1Yf<f;O2S1[g00>jS1\f;g00@NS1]g00B2S1^!si5O9!v}%!uI'!s+_i211s!x[$1i222bl!s2$2i236mincnt!s6$3i246max!s6'4i255cou!s5&5i267nextlen!s7$6i277prev!s7'7i281!s1%8i294maxc!s4$9i2:1!sl%:S1_i2;1fpB012;!}@%!}X;Q1=Q1DQ1EQ1GQ1HQ1NQ1OQ1QQ1RQ1Tg00CSS1`O2Q1VQ1Xg00D2S1a!s_$@!s+$3!s+$Y!wW$2S1b!wV$bf0O2O3i2<1z!tT$<g00DPS1c!s~$!y@'C!y@,S1dfBO2S1eO1S1fQ!tB%?g00E7S1g!t<$eO2Q1@O2S1hg00ETS1iQ10!tN$Rg00F9S1j!sZ%FYS1kQ1f!sB$gQ!~-%i2=1x!t\$=S1lQ1eO1g00G;S1m!sN$0!v6'SQ12f0!sP%Q1jQ1lg00G`S1nQ1eQ1eg00HMS1o!sS$eO2O<Q1`!tp$!s9%@O2O<f2O4Q!tw$HgS1p!sE$!uk$D!|,-CO2S1qO2g00IIS1r!~D$P!sR$q!}+'!u7%!s7$S1sQ1qO3!#4<+q!t<$!sO's!}V$!#4\$g!t@,E!t@-D!sD%2!|r%IcS1tg00JCS1u!v,$JoS1vQ!s3&KOS1wQ12!#5D$xg00KmS1yQ12!sE$LKS1zg00LoS1{!s;'MZS1|g00N9S1}Q1}g00NYS1~g00O9S20!tG%OdS2!z=%7O2S22g00PGS23g00PnS24Q12Q!s<$QQS25!vt'S26O3O4g00R4S27O7g00RTQ!tK&Q1~O2S28g00S6f0f2Q1og00ShS29g00THS2:!vJ%!s6%hf0f2O2Q2:O3dg00UT!t6%f1O3O4S2;i2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!yO$AS2<!|-+f0Q15f0!y0%3!}[$AS2=f0Q1Yf@f?O2S2>O1i2B7__arith!sx$Bi2C3z16!s3$Ci2D3H!s3&Di2E3Hf0!s3$EQ1\f;Q1t!u|$!yc$V3S2?f;O1O6!}X+Q1ZQ1`!#6E?[!sp&]Q1^!sR6!#6-+ei2F4Hbud!ub$Fi2G3Hmn!s3$Gi2H2H!#4&$Hi2I5Hexit!s5$Ii2J3Hnl!s3$Ji2K3Hmc!s3$Ki2L2H!sg%Li2M3Hn!s?%Mi2N2H!s2%Ni2O6Hlen15!s6$Oi2P6Hguar!tU%P!s+$!wE%2!s+$3!s+$4!s+$!sZ%6!s+$7!s+$8!s+$9!s+$:!~]$_!#6&aW[S2@fCO1!#6-,X:S2AfCfBO2Q29Q1oQ29f0O2S2B!zI%Q2AfDfCO2f0O!s6$!s<+FfE!s<&!x2+29Q11f1f@!s0%g00XWS2CQ2AQ!#6?$g00Y5S2DfDQ14fHQ15fF!#6d,2EO2S2FO2S2GO2S2HQ1ZfJfHfGQ2EfEQ2F!sn$fAf@O:!sB0D!sB$!tF%2Q2!s5&O2S2I!t-$I!#?b&!#?K'S2J!sT'G!sI-!#?|$2KO1S2L!s>$:O1S2Mn010!s#$20000!s41S2N!sq'!t<%!sn,O!t2,2OQ1U!smAP!vV%!vN&AO2S2Qg00YRS2Rf@fD!#?4%@fDO2S2SQ1dO2!w\&1g00[1S2TQ!v|%@O2O1S2UQ2R!s{'!sA%fE!s@%VQ!sz,2S!#CV,3f@!tf3Wg00[OS2X!tO%Q2WQ2XO2!s[/!tS+\lS2YQ1d!w=1!v,&ZO1S2[O1S2\O2S2]!tR$g00]IS2^!uT'Q2^!t&3!sL%^hS2_!sL,_!sL1!vy?!s401O:!s61!s41f?!#3v$2>Q1\f?Q1]!uR$vg00`IS2`O1f1Q1tQ2`O1!s@%!s1&HQ1^!zl8O9g00ajS2aQ2`!sY0Qg00bGS2bQ2`g00bfS2cQ1SfD!vM%dQ1!xS$1S2e!w%&!s`'U!s40Vg00dGS2f!t/$dQ!s/$g00dgS2g!sw&!#@g&d!vS-!~i$!uA%O3O3!s^%Q!sY,2e!sG/!vr1!tO0]!tA+fHS2hQ2eO!vC+!s~'g00giS2i!sC2!w~M!v~0!~P+NQ2PO9!sn2!xB2!#8h&i2Q5E!#8@$112Qf1!#4}+E!|c%jQ2:O3Q!#Ds42>!y'%!#Dj$pB012<Q!#D`-2EfEO2S2kO1S2lQ2@fI!v~%?!#@}%2k!#:g%jfIO1!wL-2S2mQ!#D\,Q1j!s\$kQ2lQ1lQ2kO1Q!#D5DQ1nQ2kQ2k!#Cp%2kO2O<!tW&!sZ$5f0!#6l-!#:p$=S2o!tb&!t5&0!t5,2@!t&$jQ2og00iJS2pfI!u8+!#E#$!sa%2O<O<f5O4Q2mg00inS2qfJO1!#QM&jfJ!v,%!#EC,H!t\/rfGO2S2sO2Q!#EA-!s7%!#EA,2sO2S2tQ2s!#EA,2s!#EA-2t!#EA8I!t>/ufHO2S2vO2S2w!s\$<Q!#A+&DfCO2O1!#@v$!#@o$!#@h&R4cstr!s4$R!#@o+>!#@o+Q2?f>!#@j/!#Q\$S2x!yX$x!sV&]!{i+!#@E&!wU$Q!zQ'jg00jSS2yO3!xb'>!zm,1!#=<$zQ!sF%?f1f!y_${!#R^%2|!#Ut$!ua$}!s^,!#GT$2~!s^$S3!#P-%Q30Q1?f2f3O2S31!s;%g00k3!t7%f1n20!|`'1!}Q$000i2S1y!u'$S!zF'!yK%|!|m$S!s+$=f0fGfFf1!tu%FfGO2f>fG!|J,2sO1S32Q2@fK!|@'2t!|8&K!|8233!|8932!|8$s!|8Ms!yK$!|8%s!|8'KO1Q!{u%K!{uBQ2pfK!tp+!{p'K!{p+7O4Q33Q2qfL!{k/L!{k4J!zS-34fIO2S35!{k2!s7%!{k-35O2S36Q35!{k-35!{k/36!{k9K!t>/7fJO2S38O2S39!vO'!ua%fQ1ug00kSS3:g00l?S3;!#M5$lhS3<!v,&2@Q1!{&$S3=O2S3>Q!sL$Q!sG+!sD$2S3?!s9&1`O2S3@O3S3AO3g00mQS3BO2S3C!tB%Q3C!|[$u!#:2%!#OW+n=S3D!t'$!s+$!#Oc$!zp$Ef2g00n[S3F!}<%4f1Q!s2+Q!#O{+o9S3G!#NQ+|Q1}!s%$~Q1z!s=82!xi$22g00o]S3HQ!#P#%I!va+IO4Q27O7S3Jg010DS3KQ1}O1Q!t7:!tNW3Ig010fS3LQ22!t>&Q!t6'!u0A!t}%!xT$MQ23Q26!t~+NO8Q!t{B!t&A6Q3Hg011MS3O!vE%Q3MO3!to3!t&\Q3M!sr2g0120S3P!sw[!v\+S3QQ3JO7O8!s$%Q28Q2;!#SR$!#SF$!#S=$pB012Ai2T4__x!#Nv$Ti2U4__x!#>C$UQ!|A,}Q1P!#6`%3R!#Sc%4!}<$S3S!#6h%!~h&Ff2f4!}R%?Q1@f!~-$T!#dv+4O2S3UQ1?f4!sB%V!#f7&!s+812A!s+$T!s+$Uf0fIfMfLf5f=fAfBO7!#:i4!#:a-O!#gg0IfGO2S3W!tl%3WQ!#g_$!#7Y,vO1S3XQ2@!#5#&?Q2w!#7Y%LO!#7Y1Y!#7Y9XQ1l!sq$!#7YJvQ2v!#7Y&v!#7Y&L!#7Y'L!#7YEL!tp+!#7Y&L!#7Y'8O4Q3YQ2qfMO!#7Y,M!#7Y,38!#7@28!#6o+9Q38!#75-8!#75/9!#758L!#75-ZfK!#^@%p-0!s%%Q!#75/12TQ3@Q3:!#6e&@!#6n23=O1S3[O2S3\Q3>O3S3]O3Q3B!t#%!#6W&!#6U&Q!#6P4!wz$^f2Q!#6K?!~4:g013@S3_!#5Q8!}nZLQ!#3f%4!tz$MQ!#_[%!vW,`O3S3aQ22O3S3b!~B&g013dS3c!t+7f4O6O7!t`X3bQ3H!#6F+Q!t/:5O6S3dO!#5_c2!#5_/S3e!suC!uJ:!tu:6O6S3f!uhBM!uh$!w;%MO2S3g!t]&!#9}Ig014HS3h!uG$!sm$2OO2S3i!xA&22Q!x1%jO3!t9-<O2S3k!t9'!#7NE!#7F&V4__p!#_R$Vi2W4__p!#7b$Wi2X4__p!#7b$X!|t3!#iZ/!}U$!#4y,S3lf0O2S3mO!|3$!~E'm!~E$f!~9%2{Q1>f6Q1?f3!vJ$O!#m?$14kS3nQ2OQ15f3!s{/oO!u`%!#7~EV!s+$W!s+$Xf!#9B%fN!#3j&f1!#9b%p!s6,!u;$N!t>/qfMO2O3fNfMf2f6f@O8!#8k@!u[$!u1$2r!tz&Q!#`c$!#RQ$Q2DfGQ14fKQ2uO2!u}%9Q!#ax+!#a7$5fG!tU,fF!s^%HQ14fLQ34!s^%!#bC1!t3%!#Ng$3rQ2DfJQ14fNQ3Z!#9P$s!#b`9Q1ZfQfOfNQ15fM!ut/tfLQ14fOQ3tO2S3uQ34fIfHfG!#b/$!s[%3tfKQ3uQ!#b/-!s5$O2S3vQ!#ap+D!sN$O2S3wQ2LQ!#a]A3x!s^&3vQ!#aP'3w!#aPE3yQ!#aP'34!v-%zQ2RfGfK!#^O%GfKO2S3{!vj%!#_v%!#a'%K!#aF&3|!#aF2KfL!s@%}!su-3{!#=W,3fG!t\3~Q!#aA'!s2$O!#aA5Q2YQ34Q2\O2S40!t'$Q!#`r'G!#`r7GQ!#`m'G!#`mm!z&$!vC'!s2$\fF!#`e'Q!#``&^!xk,LQ!y/+O9Q!#`E33zQ2b!s:$cQ1S!#P8$S41Q1SQ34O1S42!#`;03|!s40}!#_M%41!#_V/KO!#`1&34!uo-!#`1>KO1Q42O!#`1G40!sa'hQ42O!#`+3Q2i!s>2!#`#P!|H43xQ3y!#`#4O!#_q'Y4Eac!#~^$Y!#_p+!~R%rfG!#3#$IQ14fMQ37!#3#$S43Q2:O3g015HQ3rQ3s!~_%!#Xi&3r!#`O%!s4%s!s4$O!#Y2/!xH$!#vX%!sN'w!s4+!#3N$1ZfRfPfOQ3qfMQ14fPQ3qO2S44Q37fJ!y0$:!tr$!yo%H!s2%\fG!#tN$!sd/!sZ+!#tP+f0!t\-ZfK!t\12DfNQ14fRQ15fP!#4l,45O!#xa&!#:O&!uM+D!#[Y%46!uA-f2f1O3S47!#[\%48!#8h&f0O3S4!#6h'D!#K}%4:!sd$S4;!#Ku%4;!sX&3f2O3S4<!#[b&15k!#[b@Z1mpB012Z!s+$8S4!#[e&48!xb$Z!s+$8S4>f0fPQ14fTQ15fR!uf/?O2S4@!#\&$!tT$PQ4@!xl$6KfSfTO2g016kS4A!sF&SfTO3S4Bg017KS4CQ4B!|P$!sG+TfUO3S4DQ4CQ4DO1Q1PfUfVO2!wY%12!s4$3S4E!#g&$fW!u+$!#Ns&0fT!#=i%f1Q15fY!t|/F!#<w'WQ14f[f!xZ$Q1Pf[f3!sB+XQ!$3m+!$,F/\!sr/Gf4O2O1Q2@f_!~b%WfVf5!tI%6f^O!#Np0`f7O2S4H!sF$Q4H!#Np'!#=Q&!$9n$<!tT+^Q14fbQ15f9!#3s,!t}&:fbO2i2[3Eeq!wl$[i2\5Hcei!$2W$\i2]3H15!s3$]!s+$Q!s+$F!s+$H!s+$I!s+$J!s+$L!s+$M!xx%!vl,WfS!vl'XQ15fX!ux/I!tz+VQ14fZfY!tm'ZfZ!w0/!vl9[!sr/Jf[!vl'^!vl'Uf\!tI%]f]!vl2_f^O2S4K!vl&K!vl55f_!t-/L!v{1]Q14faQ15f`!sL/MO2!zz$7d!yj$!wF&a!sI/NO!~5%!sm$_f0!#n$&f0Q1<fX!#g{&f^Q1<O3Q!$3x1b!sq/OfbO2S4PO1S4QQ2@feO!#nM/4PO!#nM&eO!#Fe-4RO2S4S!#Tc84QQ1lQ4PO!#TcJ4PQ4P!#St%4P!#Tc&e!#Tc'e!#<+$T!#TfAe!tv+!#Tf&!uE$O<S4UO<f6O4Q4SQ2qffO!#Ti,f!uG%V!#eG/!#uW,S4WfdO2S4XO!#Is0!s7%!#6d$g!s7'S4YQ4X!#U8,4X!#U8-4Y!#U88e!t>/ZfeO!#U8'!vX'!#U5%!#U,'g018@S4[!s1&i!s-%9J!sl+!#U0$Q3A!#U0%!#U-A3^f3!#T|0!s=%E!s=/S4]!#U4C!#P5C23Q!#No'!#Q^Zd!#cXF2ZO2S4^!#P;,CO2S4_!#QN4!u@]4^!#eAP2Q!#ev-!#QfL!#a~$!#Qd$!y+0!#=B%!~J&>f4!#Pe%!#4<%!#=-%4!#5l$3f3!#PSGU!s+$V!#PM&Q14fhfgO2S4`O2Q4`fdfgf5f8f=!#alB!s+$[!u-$!s+%\!s+$]!s+$Q!s+$F!s+$H!s+$I!s+$J!s+$L!s+$MfVf0fK!#}k$fFfD!$7\%3O@i2^1!#ug$^f0O1Q4CQ4EO1!#5H2W!|j/afVO2S4bO1S4cQ2@fZ!#5H1bO2S4d!#5K%ZO!#c,04e!#5H9cQ1lQ4b!#5HLbQ4b!#5H&b!#5H&Z!#5H'Z!#c,EZ!tp+!#5E&!uB$O<O<fFO4Q4eQ2qf[!#5B-[O!#s`/4FfXO2S4fO2S4g!#530f!#532!sK$hQ4f!#53-f!#53/h!#53'S4i!#56/Z!wJ/jfYO2S4kO2S4l!{0-!#4N$!#4L2^!#b8-S4m!#b;D9hS4n!#_+W23Q!#qb+4oO6!#4NCJ!~VO!t&+!~TKQ!~B/0!#Hv$pg01:LS4q!#@_%2{!#mh$3O2S4r!~5;f0f\f[f5fDO4!}hAi2_3Hn!|f%_f0O!#I1$12100021112^1!$N:$`2s!$B]$`Q1P!#H8$fWfVfUQ15fT!x_/sfSQ14fVQ4sO2S4tQ15fQ!sG/ufPfOfNfMfLfK!}v3U!sP/vfTO2S4wO1S4xQ2@fX!}v2w!#@@'X!}s3y!}s:x!}s$w!}sMwQ4w!}s'w!}s'X!}s+X!}sFX!tp+!}s'!u?$S4z!}v$DO4S4{Q4yQ2qfY!}y/Y!sM%|!}|&!#4^$}!}r1b!}I,dQ4b!}g/b!}g0d!}g-~!}g,4IfWO2S50O2S5!$D>'!}U21x!#>GB3Q!|'J!#wn$j!}/'52!|+CS5!#4H$A!v6&3l!#:u,!sF$4f0fVfOO2!{SAQ!w'04|Q4}Q4~Q5!$G'-!un2!#40C!ucH!#{R'I!#{R4!sfL3j!#oU&I!#j:$55!st+!#3gP!#Qr+1!#L4&!xy%3lQ15f!#pV-56O2!w41!#3h'VfYfNO3!w9~!w9;!#7-J3jQ3HQ55!vCPS57!tg&2}Q1?Q3lQ56!uy7S58f0fZfYfB!u|CfG!u~D!|~=!#:eE!$+1+!|WB!$1H$!#9W%0!$TJ'5:f0Q14f[Q4FO2S5;!$:H6!xE01PfUQ4sO2!#7f2V!yS/<fUO2S5=O1S5>Q2@!#4~$!#7f+5=!#7f'YO!#7f05?!#7f85>Q1lQ5=O!#7fJ5=Q5=!#6w%5=!#7f&Y!#7f'Y!#7fEY!tp+!#7f&Y!#B['EO4Q5?Q2q!#B|$!#7`&Z!#B[,50O!#P[0!s7%3!ta$1Q50!#7Z,50!#7Z-51!#PP+4hQ!|B,!#Aw:4]f1Q3^!#Nvd3L!#w0&!za%9!xC+@!#4+%A!#O<I!t8@5@Q3L!$1L4!#9[b3j!$4H/!#N8R!w+-Pf2Q3lO2Q4r!xK%f!z\$B!wg&3o!#\],!#M|@f0f[fZfWf5f6fPO6!|pApB0!#e+$:iS5C!|q,4v!#B6$5DO1S5EfX!|^0DO2S5F!#?G'!|Q:EQ5F!|LKDQ5D!|L'DO2O<!#@[+4zO<!#5-3!#K5+aQ5<O2S5G!{c3GO!#K305GO2S5HQ5G!{n/G!{n0H!#Y@54IQ4aO2S5IO2S5JQ12Q4gQ4iQ4l!$/V-!#SG0!~=%!#YS/Q4[!s+$\Q!$?k-3[O1S5KO1S5LO2S5MO3S5N!$0'/5KO2S5O!s:'\Q3@O3S5PO3S5Q!#Z#I!s+%!#L`$f5!$0?%5O2S5RO4f!$0P&4O2S5S!#ZH05!#M?,5T!~PE!$0QP!$+K97O6S5U!#Z-F1IQ2K!#38$VQ23!$1#/!#ZP%!v]$W!#3U%XQ4^O3S5Y!#ZO,!$0ZU5Y!$0Z/S5Z!uA;8O6S5[O7S5\!#4#E!v[g9O6S5]!#QNG!vK$5X!vN&4^!vC&!v@$!#]i&S5`O7S5a!vFY_!$3zG:O6S5b!#^}c5V!#Bh/!sr`4^Q3LQ5W!srkH!sr,S5c!su,JO8S5d!$CUH!#93-i2a4__x!$kM$ai2b4__x!$kU$b!s+$V!s+$W!s+$Xi2c4__p!sT%c!#4c>1rQ1>f5!#CE%4Q1FQ3o!#:+$eO3S5f!#6:+e!$,p$5gf6O2S5h!#7$&f!#x<'!#C4%!$#>,S5iQ3oO2S5jO3S5kO2S5l!sw'j!sw$f9!#qS&6!sQ$Q1Pf5f6!s9&f7O2S5mQ1?!s;%S5n!#;Q$S5o!#;f7!#bj<a!s+$b!s+$!$4Q/!s+$c!#w@'3Q1@O3S5p!$6`+4GQ4JO2S5qO2Q3!s?0f[O2S5rO2S5sf1f\f[Q1jf_O1f3f2f4f6f7fDO!xL%Bi2d3z1!#cv$di2e3H!s3&e!#=H:O4fCg01;TfNfTQ4sfB!#Ik}!#SI-!zYA!t7$?f0Q2nO2!w6%f0fY!#IXBO5OEi2f3Hl!$x=$!$xd$[i2g1H!s1$g!t,$[i2h4Ema!%#O$h!#~?$!#~='10!#\8$!xX$212Y!sL$YQ!$#J$43!$\Z$5C!#>M&jQ1SfJO1O1S5tfJO3S5u!#>i-f!xH$vfJO!$ZS$!vd%3!vF&!#@M,!s9+!#p7$=9Q49O!$=U$!$\H%S5wQ5tQ5v!#Iq&!|u+j!s%$!ss-!s1-0!#Ix+0O1O2!sr'x!u/&!sv'!#B7CfJfJ!sr%!uJ%yO<O<!s;$5yO!$g,03tfLO2S5zO1S5{Q2@fP!#M\1zO!#M\&PO!#M\1|!#D19{Q1lQ5zO!#M\KzQ5z!#D6&z!#M\&P!#M\'P!#M\EP!tp+!vb'P!#M\'<O4Q5|Q2qfQO!#M\,Q!#M\+fL!#Dv0!s6%!y2-!vC$}fL!#Ds+fL!#Dr/}!#Dr1fMO!ui%!#F1'ufPO2S5~!t81Q!s7%!#F0-~O2S60Q5~!#F0-~!t</60!#F06?fQ!#x;+!#EoD!#E2/!#F%1?O3Q3@O3O3!#E@&!sc3M!sZ35O!sZ&S61!s[461!#F-1!$^j-!#F+72Q5SO4S62!#El05RO4S63!#Egr5UQ4o!$MwZI!#@{0!#YIF!#Dp'64O!#zZ\!#`lE!#GU%:O2S6!#AW'5[!tAE!#@;-!#U;VIQ23Q6!#Br34o!#A&T!s+$a!s+$!#@r0!#@X?4p!}`+1!|J-f!|I/>Q3Tf7O2Q3V!#A0&f7!$7d'4f5!%?t?!#?CI!#{A%4fUfSO2S66Q1CO2!#3n%QO2Q66fTfSfQf3f4f;f<fEO;!#<-,d!s+$!#>X=Q5uQ3zQ!$L3/AQ37fI!%/-4Q3tfK!$KM21ZfUfSfRQ4ufOQ14fSQ4uO2S67Q!$Jr-!s5$O2S68!$Jr/OQ67O2S69!$JrE6:!s^&68!$Jr+69!$JrE6;!sT$1f1Q2RfKfO!$@Y%KfOO2S6<Q3q!$Jg3OQ!$Jg%6=!$Jg2OfP!s@%>!su-6!%I_-3fK!tQ3?!$Jg+!s2$O!$Jg:q!$Jg$6@!t'$!$Jg+K!$Jg7K!$Jg+K!$Jg_fJO!$Ch&K!s2%\fJQ1]!$J23f1!$J1/OO1O1S6AQ1SQ3qO1S6B!$J106=!s40>!$HR%6A!$IV/OO!$J1'q!u9-!$J1>OO1Q6BO!$J1G6@!$J1+6BO!$J17!s>1!$J1P!{i-!{_%6:Q6;O9O3!#@~$O3i2i4Emi!%Ii$i!%&m,Q3ZfJO2S6C!$Fl8z!s=%3R!#Kz%6DQ1P!#FM$!sI'~!$FH$6E!sI%Q6E!$04$!#p/'g01=W!$FB>pB!$F=+!tP&6D!ty$!$F:%f0Q3qfL!$Ev$P!s2$O2Q1aQ1v!#7m$2!%+u$]!y30!#B[%SQ15fO!xE/S6FO3S6GO1S6H!$Jf%VfTfSQ4?fPQ4@!#3C/!s5$O2S6I!#3C/PQ4!s<$J!#3CD!#34&I!#3@,J!#3@DO9S6KO1S6L!#?X%2O1!#5Q/WfU!$IB$!%8e,S6MfQQ14fUQ6MO2S6N!#5`0N!uC&O!uC0QQ6NO2S6P!#5`FQ!u:'O!uF-P!#5`FRQ2Rf!tn$!~I$MfQO2S6SQ45O2O3O:fLO2S6T!sE+!s5$UQ1\fLf0!{0'j1!%D%$j!xo0b!v5$j!xf+S6VQ6F!vW4!t'%!sz&!yM%f0!xq&!vm%!v^$!vT%6QQ6RO9O1S6W!#<g$!$DU%!tI%2fP!tC$!t#;!tc%f0Q1!uX$1O3Q!sn2<!%4n&5Q1\fK!sW&P!u/$S6X!#5^$KQ6L!#GD%!t:2!%59-f!#K=$1!$H+'YfLfPO2S6YO2Q1?Q6Y!$Gz$fR!tO$!$HW,6S!sH&S!sH&!$JK%!z$-XfVfUQ4sfRQ4t!|+1t!yg&Z!yg0RQ4tO2S6[!ygG\!y['Z!yg-[!ygG]Q2RfNfR!yH&NfRO2S6^Q4u!yg&M!#9N'Nf!{u$!#:N$\fM!w3&R!wd$uO1S6`!#K|$\fM!y#&!ul46\Q6]O9S6a!#6W%!$Va%!w8'!vY+?Q1YfPfTO2!vq&V!s>%!x\+YQ2RfQfU!tk&QfUO2Q4sO2O3S6b!x#%cQ1\fP!tZ&[fYfXQ4afUQ14fY!#lQ$6d!~;1d!wR&e!wR0UQ6dO2S6f!wRGg!wF'e!wR-f!wRGh!$Ym&!zg+f0!uU&RfQ!wN&\fQ!w?&V!w?$vO1!w<'Q!u`&\fZfYQ4I!$QE%Q4IO2S6i!u`1i!u`&j!u`0VQ6iO2S6k!#7:Lj!u]-k!#7:F!#6c$lO2O2S6m!~#6YfQfP!uI%P!ub&U!ub$s!ub%!~$/15f0Q6lO2Q!sq/c!sD'jQ1SfU!#4}$nfU!#Fx+gQ1@fUO2fUO3S6o!#[<G5wQ6n!s?0lfUO1S6pO1!#[4N!#Zt$UO1Q6p!#ZtIUfU!#Zt%UO2S6qO<O<!s;$6qO<f:O4S6rQ6o!#Z~+4fO1S6sQ2@f\!#Zt&4h!v}$jf\O!#Zl06t!#Zl86sQ1l!sq$!$:2JfQ4f!$:2&f!#Zl&\!#Zl'\!#ZlE\!tp+!#Zl&\!#Zl'HO4S6uQ6tQ2qf]O!#Zo,]!yl%v!#Yk,JfZO2S6wO2S6x!#Yn/6wO!#Yn0!sK%yQ6w!#Yn,6w!#Yn/y!#PK'S6z!#ZN&rO2S6{!so$pQ1@!t@%|!#\=/Z!t:1!sI%}fZ!#\=,Z!t70!#\=+S6!$;U%f[O2S7!#RN1!$F#=E!#Xs,!#V$@4!s+-!$8V$Q5@O3Q23!s<,!$8+'5!#[]$!#gDF!s+$!#Ts%S7!$6T-!}m&!}p$f1!$z?&5f0Q15!%Cb$O!%`''!#Sj-S72f0Q1\fX!#5=%cfaf`Q4L!$][&4LO2S73!#5=/!s5$O2S74!#5=/]Q73O2S75!#7wE76!s^&74!#5@+75!#7wE77!#5C%78!u-%!#4z$]!}V$G!#7^&YfYfXO2S79!$7T/!#UQ;i2k3Hf!$?8$ki2l5Hcur!#i}$lQ6cg01>7fQ!#<e$PQ!~u%!|B06vQ6xQ6zQ!zw%6|Q6~Q!ys,!$B?^3Q!$AjC7:!t4$!$Aj%f1!$Ai17;!%K^$Yf]O2S7<f9!$As/!#X_@k!u|'!ukO!$'SIg01?[S7!%zK$1@!|{$2OO2S7>!%4'$7?!%4O25LO1S7!z=$A!#dj2!#eO'!sx$Q7>!#eO+S7B!#dS$!#eV9!sX+!#eM$!s:%!t/'3>Q!se'!#eM3!$+W=5R!$_^/2!$_j55S!$+H-!#e\r!#cVC!%5p&5^Q3MO3S7C!#dv&7DQ5U!#f?Y7C!$'\07EQ5[O!s0$F!#d3_!#vI%h!w%$i!%D[-S7G!$%%`5Q3L!#f[&KO2S7H!$$@f!%5P$!$b#'S7I!su`7H!$cw,UO2S7J!ttJ!$'A\!%91+7K!$<}II!$<}1!#kTY!$0KB!$+=$!%9B'S7LO7S7M!tsI!#<v'55!%9&$!%8w1!#jtmB!%8y7!s%+!#ti-eO2S7Nf5O2Q5hO2S7O!#k5$!#Nl$3O2S7PO2S7QQ1PQ3of6O2Q5nQ1?f8!y#$Q1Pf8f7!#A,&f7Q1@O3S7!#^f%Q1>f=Q1?f9!%9R+Q15f7!$xn+!#ke=!$+<a!%9g'`O2Q5!%9Z&3Q1FQ4Mf_O2O3fZf`f_f\Q7<f4f8f=fHfNfPfRO?!#:M~12Q53Q54f0f\fU!#;aTO7O6!#W8%!#Rn,!#Rd$6gQ6hQ6bO:fPO2fZ!sF;!$^d$!#?@R!#F+2!#9?$!#E|I6!#ve0!{O:!#J+&@O2f!#AG$BS7S!v;M!#AcU!#>g5!#=q+3>!#=t,!{C$T!#=-5S7U!#=/8^f3Q4]!%KZ0S7V!$[>`!$@o$[O2S7W!#:@/22O3S7X!#4P'Y!#;E`!wx$7!$:^'7Z!#6XCe!#5dI!$\h16!#<G,[O8S7\!$Mi[?f!#\[&0O2S7]O2S7^!~h&3O2S7_Q3!#Q%'F!$My%2!$tyHf0Q7<f`f_f8f9fHO6S7`!za%!z^|57Q58f0!tC$H!#JzH!t</fJ!t>S9Q5:f0Q73!$7j/!uQI1PfXQ4aO2!#Z[2VO1O1S7afV!#Z[1VO2fVO3S7b!#Z[J7a!#Z[1VO1S7cO!#Z[UVO1Q7c!#Z[IVfV!#Z[%VO2S7dO<O<!s;$7dO<f;O4S7eQ7b!#Z[,kO1S7fQ2@!#W~$Q1?Q4l!#Z[%]O!#Z[07g!#Z[87fQ1l!sq$!#Z[JkQ4!%vP&4!%vP']!#Z[']!#Z[E]!tp+!#Z[&]!#Z['IO4S7hQ7gQ2qf^O!#Z[,^!#S+$i!$],&rO2S7j!#?V%5s!#Xg&{Q5r!$5--r!#Y,/{!#Y,+7k!$51+15f]!vN,f\O2S7lO2S7!v2%p!#YT'n!#ZT/[!t#+70f[!#ZJ,[!tC/7!$,$+S7o!zW&!t1$p!t+$!#;;a!#Er-!#;;<!{z%@!tX$!#;>+q!}3M!$Zq$Q!$Zl'5IO1S7r!uz%?Q5JQ!$}K+!z$8r!sJ$!$=FHIQ5I!$=F&IO2O<!$Fl$[!yJ/!t:$O<!#4-9!#`p,Q4jO2S7!%|827!%|827sO2S7tQ7!%|8-7!%|8/7!%|835qO2!y:+Q7l!t33l!sb,mQ7l!t$/l!t$0mQ1!%6+6^!#yj,7u!#X>$vO2S7w!tD+!%=O$!zU-\!s|,pf\!zU-\!t@0p!t@2!t'%x!#X<LQ!$\@'!$>%+>!$=m'S7y!#W@73?Q7y!#VwK!$=D'!s614Q5RO4O4f1Q!$\+t!#VeE!$[/'S7z!#B'F1IQ1:!x3%{Q23!sf,O7S7|!#P@;ZQ5U!$=VG!$?sP[Q5`!#XZ<5]Q!$>tH!#BaF!%,y'7}!#V%`{!$Yz/S7~!su+!$X5V!s+$!#R;Z7NQ!$WV&5gf!%Q;$!$>T$7Q5k!s?$f8Q3p!s?$7_Q1?f7Q5iO2Q!$VJl!#Q4%FQ4OQ4NO2S8!$q1&PQ1@Q80O2Q5pf3fbfaQ!%DM$f5!$U}%8fJO=!#8Q$i2m3z1!%cx$mi2n3H!s3&n!#8hLO4Q6eQ29Q29Q1?!#ir$f0!#i}+2DfWQ5;O2!#j+DQ1UO2f0Q!#@y$!#>F/7iQ7jQ7kQ!#=&$7nQ7oQ!#<0e3iQ3HQ!#\g+!#PE=!u5$!#PE,81!vCMQ6k!vA'!$76$CQ2AQ!%=:$f0O2!&4#&!v]&1!vJ7!#^b$8!$XV$Yf0!sq0!$zM%83Q2:!su+!#GL0XO1O1S84fX!#GL1XO2fXO3S85!#GLJ84!#GL1XO1S86O!#GLUXO1Q86!#GLIXfX!#GL%XO2S87O<O<!s;$87O<f=O4S88Q85!#GL+5rO1S89!%V7,?Q6{!#GL%_O!#GL08:!#@J889Q1l!sq$!#@OJrQ5r!#@O&r!#GL&_!#GL'_!#GLE_!tp+!#A$&_!#GL'KO4S8;Q8:Q2qf`O!#GL,!&2}$8<!#?w&vO2S8=!#?z0v!#>B+wQ7v!#?z-v!#>`/w!#F7+8>!$U_,Lf^!s;%?!th$p!#>{&8@!#?n/]!sp,xf]O3S8A!#?q']!t70x!t7-B!zS&^O2S8CQ12Q!|vO!wP$Y!|$,83Q2y!{v'!y2%!vW08<Q8=Q8>Q!uB%8@Q8BQ!tE%!#3]_7J!#3]K1U!#3]1D!ueSi2o1bn0112o00020101f=!#Sf%o!s>1!s:%g01@m!#xN&WfE!#]kZ!#]+,!#\bD!#[tD!#[GO3QO8S8E!#ZgZ7^Q!#ZI$7_!#<|FQ!#Z$~!#H6<5Q!$|vGEf4!#a5,8Ff1Q62!%/mbjQ3L!$YX5!srW65!{t1!#r<u!%1l$5@!t1364!#qgE!$$',!#G:92!vKEHQ3i!#IL'!#EiZ!xx1PQ2n!%jJ$?f4!#ox'4!s9$5p!zj%Q7_!#7d%1@!#E<$1?Q5iQ2O!#bU;!#EF=f0!#ns&f=fNfPfU!&%F/!#aKH>O8OEO6i2p3Hf!$nw$p!s+$E!$pq<i2q1a!sf$q!$H4%!v&$6XQ6LO3O2g01BSS8GfK!s:+6Q6Vf5O6Q6Hg01D;!$Jt%Q6FO2O6!$W>+6GQ6KO3O1g01EjS8H!s8&2!%45%i!s+$!$rq$i!#91%6C!#9%$!$Zl$!$NM$O1Q!$^B-6=!$^;1!sQ$Q!sQ&!$^@3!$E}8!se$!$\c$!s1%!sm&RfSO2O1S8I!$Gb,6^!$\-/N!$2i18J!$\-+!s2$O!$\-94u!$\-$8K!t'$!$\-+N!$\-7N!$\-+N!$\-O!$IP+6_!$I$'!$[r6!$Y{+8I!$Yc&cQ1SfRO1O!%~V0RO!$[K&4u!$[KIRO1Q6`O!$[KG8K!$[K,`O!$[K8!s>0!#L>?6a!$Z|-r2Ez!|u$r!$Zz+!x\$P!yK&S8L!$Zh$29!~2$!sI&f0O1!%{X,f1!zZ$!~#%S8M!s<&0!#Ik%!s['1!s[&S8N!#30%8N!sQ&2!sg-g01GRf0O1!$[<=oQ29Q8M!u2$of0!$PI$1@O2S8Of1O2S8P!tF&8OQ!&YY646!s=%4CQ47O!&X`%S8Q!s7$9O!v+'4:!&Y?$8!#}w&8R!sH$<!sY'g01H3!$];C!&Y608!%w3$!&Y6+T!$8b$3S8SQ4!$}U%!s;$O3S8TO!}9'UfV!~R4!s@%VfW!~A+!~]2XfY!~\8_f]f\Q4JfYQ14f]!%'m$8UQ!$?--!s5$O2S8V!$?-/YQ8UO2S8W!$?-E8X!s^&8V!#T/+8W!$?-E8Y!#41'!$iy$UfY!~S&UfYO2S8!%c_,O3S8[f!sw2S8\!#4-,\!#4-3O:fTO!$N;&UfTO2S8]Q1\fT!~u;!~g-Y!~g4Y!~g,I!~gJ!sY&4IO1S8^!~o>1^!ww/!wm%8XQ8YO9S8_!~1/s2Ep!yo$s!~12WfX!~0%`Q!&iy'!$d53!uW-X!uW4X!uW,a!$dF/8a!uZ1S8bO1S8c!$F1%^f\f[Q4jfXQ14f\!#iu$8!$W&08!$W&%8!$W&0XQ8dO2S8f!$THK8!$W#,8!$W#EO9S8gO1S8h!$d\9!w>9Q2RQ8[!yu-[!yu:S8iQ15Q!yo&!$bm$S8j!$aH/!wM'f!u'$4!s/&2XQ1!&hC%3S8k!tm4!t#0!$br-8_O1S8l!#Qv&m!$b\1X!uR$!si;!tK%f0Q!t@$!sl'!$bW7S!sR&X!sR$S8nO2!s=%8hO2S8oO2!t85f0O2S8p!$b]'H!yl%!$b],T!#Y@$q!#Df$8q!$$k%ZO2S8rO!$b`/8Z!sK&Z!sK&[O2S8!#pU,!x/$`f^f]Q4GfZQ14f^Q4GO2S8!$bm08!$bm%8u!z=0ZQ8tO2S8v!#5@Fw!z4'u!z@-v!#5@FxQ2RQ2RfVfZ!#4<%V!$SG$!#55-y!z'-y!z'7U!#4z'V!#_`$z!wn&U!wn&Z!wn$!wk%U!}R&!v;-!v1%8wQ8x!$O$%8{O!$c23Wf[O!$c2+Xf\!$c2'^O2S8|O2fMQ2!xC3Y!u#$S8}!ww&}!sZ&_O!$g{11YfZ!sR&~!sR&~!sR&`O!$h,2efcfbQ4Nf_Q14fc!#hF$90!xH0!s5$O2S91!xH0_Q90O2S92!xHF9!#<C$2Q91!xH,9!#gd7S94!s735!xK&[f!#F2&[f!#F11S96!xK,!s2$!xK4Z!xK+[!s2+\fZ!xH&_!xH-Z!xH&!v;-!v1%93Q95!&@2'!xE2!#;d$!xF+]!tR%!w?%cO!$hS4Q2Rf^f!'Af$Yf^fb!uH37!uH-7!uH4S98!#_t$\f]!t~&hfffeQ4WfbQ14ffQ4WO2S99!x;19!x;&:!x;0bQ99O2S9;!x;G<!x/':!x;-;!}]F9=!$hx<_!&=H$!w[$^!w[&c!w[-^!u[&ifgffQ4ZfcQ14fgQ4ZO2S9>!u[1>!u[&?!u[0cQ9>O2S9@!#;QK9?!uX-@Q!$hsI!#8=0!#kw0bO1O1S9Afb!#kw1bO2S9BfbO3S9C!#kzJ9A!#kz1bO1S9DO!#kzUbO1Q9D!#kzIbf!&+,%!u,%EO<O<!s;$9EO<fGO4S9FQ9C!%jj2f!{#,S9GfeO2S9HO1S9IQ2@fiO!%D4/9HO2S9J!y%$jfiO!#lF09K!#lF89IQ1lQ9HO!#lFJ9HQ9H!#kW%9H!#lF&i!#lF'i!#lFEi!tp+!#lF&!uB$!$k3$O4S9LQ9KQ2qfjO!#lF,j!u~%M!&<i/h!vA/NfgO2S9OO2S9P!#l_/9O!#7o+g!s7'S9QQ9O!#lj,9O!#kY-9Q!#kY+9R!$,i/i!tD/SfhO2S9TO2S9!#e4$pQ1@!tY%V!#l|/g!tS1!sI%Wfg!$,v,g!tP0W!tP-X!s[&!t;$Y!%DpJ!$^P+N!%Dj,@O3S9Z!$^8;!$H$+?Q!sM/!$-%C^f5Q!%c,0!$-1/3Q5RO4!$]u~!$]uE!%v&+!$]d[!$\c$!%D}J!%pN&!%d<%9[!$XZ0!#h#b!sv&2!#h#I!&5B964!&4mE!$/r;!to@5WQ3HQ!&B#M!$^Qa!%I6$!%aV4!&84\!&r{+IQ1KO1S9\O1S9]O!&Bx'6!$[gq!$[^Bf0O2!&Tj$>!%Z{$1@O2Q3!%/6,f5!&X3,2!#Zx$9^Q!&8W'1>f9Q1?f6!&D'&5n!s_+8!s_+6Q9]O3!s\+!s+J!%HDP@Q14fnflO2S9_!u5+1fjO3S9`f1Q9_fmflfjf2f7fEfTfUf^!$14&!#kYL!#]~+bQ2XO3O1S9aeS9bQ9a!#?\2c!#?\$cfc!#?\1cO2S9dfcO3S9e!#?\Kc!#?\1cO1S9!$~+&!#?\OcO1Q9f!#?\Icfc!#?\%!u,$gO<O<!s;$9g!$}z%9hQ9e!#?\2g!#:{-iffO2S9jO1S9kQ2@!#<t$!#?\,jO2S9!$MJ&jO!#?\1!'Dt99kQ1lQ9jO!#?\KjQ9j!#?\&j!#?\&j!#?\'j!#?\Ej!tp+!#?\&j!#?\'VO4S9nQ9mQ2qfkO!#?\,k!u~%o!#?\%!#=}$p!#?C0T!#=H+UQ9T!#?8-T!#=f/U!#=f,q!#?8/j!w;/rfiO2S9sO2S9t!tz$p!#>8'u!~e0h!t&,Yfh!#?-,h!tF0!&VF+S9v!{1&!t1$w!%{o1!#3|2!#?42?!$F++!$uU$Q3BO2S9x!sP&9x!$_W,9y!#>f<4!#>f&8FO4S9z!$EU~!$EU8!#8n+f!#>EY!#:w$!#>E+!$E?v7D!%[Q%!sE:EQ5]!#<BGG!#>WY!uxC!%^i/9{!#?+D!#=tD!#?N:bQ7L!u`-!$#tF!$qx&S9|!#=8c!$F^0B012ci2t4__p!%x'$tS9}!|Z?!}n/3O2f4!}c+!%/c$!$G,-Q7N!$qj$>Q5gf8!#Xv%f2Q7P!#;h'!'Gt$S9~!#=k+5n!$r-'7!$r-06!#3f,:0!'//$:1!#=fc!%wC5!s+$tS:2!$r<'n!$r<315fn!t_/3fmO2O3Q!',>+fkO3fkfnfmQ1YfgfkO2f2f4f>fFfVf`!$r\U!u~$!#Y0$cO!#[a,!&k,%!#>?0dO1O1S:4fd!#>?1dO2S:5fdO3S:6!#>?J:!$Cq2dO1S:7O!#>?UdO1Q:7!#>?Idfd!#>?%!u,$8O<O<!s;$:8!$a^$Q:6!#><+9OO1S:9Q2@!#;;$Q1?Q9!%Qx$j!#;Z$!#=p,:!$Cn9:9Q1l!sq$!#=pJOQ9O!#=p&O!#=p&k!#=p'k!#=pEk!tp+!#=p&k!#=p'WO4Q::Q2qflO!#=m,lO!&B=+9sO2S:;!#=j0!#lB+9tQ9!$]f-9!$]f/9!$]f+S:<!#=j/k!vP,fjO2S:=O2S:>!tq$p!#<q&:?!~w0i!t#,wfi!#=g,i!tC0!$E,,:@!zY&!t1$A!sE$}Q!}5-o!}57o!}5/Bfn!}53lO3S:CflfofnQ1YfhQ2X!}9&:fGfWfa!}9_`!#eu1!}:&!%Jx,af`O2S:DQ1\f`!#ce%e!#ce%O!}%,!%?w%\fa!#cu%lfjfiQ9NffQ14fjQ9NO2S:EQ!#cu-!s5$O2S:F!#cu/fQ:EO2S:G!#cuK:F!#cu+:G!#cuJS:HO!u]'bfa!s2&\fa!u]&f!#fD&:H!#dH>!&u=$:Ife!#4Q1eO2S:JfeO3S:K!#4QKI!#4Q1eO1S:L!#4QVeO1Q:L!#4QIefe!#4Q%!u,$M!}j$efeQ:MO<fJO4S:NQ:!&`t,9TO1S:OQ2@!}z'?Q9!%V\$!~4$!#4T0P!#4T9OQ1l!sq$!#4TJTQ9T!#4T&T!#4T&l!#4T'l!#4TEl!tp+!#4T&l!#4T'XO4S:QQ:PQ2qfm!#4W-m!yI%R!#4Z%!#3J$S!#4Z/:=!~w+:>Q:=!#4Z,:=!#3=-:>!#3=,T!#4Z/l!~n/Ufk!sJ%V!tw$p!#3d'W!#4Z/j!t#,Afj!#4Z,j!tC0A!tC-!#cK&kO2S:YQ12Q71Q!%JO&h!}z&sfqfpQ:BfmQ14fqQ:BO2S:Z!}z1!%NJ$S:[!}z0mQ:ZO2S:\!}zM[!}z-\!}zK!t}%!}f%m!#q+'Yfifh!}h%!#5pR!#u8&afe!#5X'eO!#tp0:]!#u8+:]!#u83f`O2g01HT!sk$2Xf`f2f9f1f4f0O9O6i2u3Hgb!t@$ui2v3Hf!s3%v!s+$_!#{%%!#ul,!#ub$9<Q9=Q98O:f]O2fg!sF;f]f\f[Q!#o0$!#l1/9MQ9PQ9R!}_$2Q9VQ9XQ9!xm%!%2VN!t%P!#R+D!&0+-!%2Q,S:!#vN$uQ:^!#R+,:_O3S:`!#R/<!%HY4!$Pc$!s1$5S!$Pn/:aO4O4S:b!#RV~!#RV7!'#i,!#RVZ!'%[%!#RV1S:!&,e`!#jF+Z!#44$dQ3HQ!%5@+:e!t,a6Q3HQ:d!su+f!#Rov4^!#Ro0:gO6S:h!t9+!%5L$!#Q9bS:i!#PnA2!#Pn/2!#Pn,S:j!$Ri$!$&H$!#;n%kQ3T!#D&%5!#Pe$:l!#Pe'S:mQ3V!#:1&FQ15f5!#8}-n!t,$!%CoE!#PVCS:of0Q3pQ9`Q1YfffjO2fjfmflf2f=f>fEfUO;S:!+>O$B!#3Az!%79'mflfU!%79UW!t>S!%79%14fnQ:UO2!%7@XeQ4WO2Q!#fT$!#cU/9oQ9pQ9qQ!#b-$9uQ9vQ9wQ12Q!%-@^1FQ4Z!$/^$:qO1S:r!#bp$!#gD&:qO2S:sQ1jfhO!%-V;:rQ:s!#BgI:qQ:q!#Ax%:qO2O<fh!t,&!#B6+!t:$O<!wK:!#~}'9NQ9iO2S:tO!%,I0!s7%!#Gy+!s7$S:uQ:t!#B:-t!#@u/uQ!%,T49SQ9N!#Kw&:;Q:<Q!#Of$:?Q:@Q:A!&bFA1!#:U6!&bL72@Q7@O1S:vO!'R/$3Q!'k+'S:w!#:o&w!#~%3?!s|9:v!sj%!$#'1O!%,r+:x!#~|3:x!t>&y!#;~-zO3!%]lA!s+%!&c0$7O2S:{f7!#<=,!s2/2!$#F1Ef7!$#K1!&d2&6O2S:|O4!$#K~!$#K;!&Bg,]O7S:}!srX!$fr$!#9D,!#<1H;O2S;0!$#LS!#hgQ!%1'G9\O2S;1!%0~1!#f`;ZQ5bO7S;2!t|s!&b|9;O6S;3!%1A?!s`:<O6!%1Y%S;4!#iiC!%1/`;1Q!&d'k!y-%!$nQK!#A:V65!#A:0;5!#m',5dO8S;!$%eei2w4__x!+Po$wi2x4__x!+Pw$x!#Ab-!s+$!#ku%!#6iD!#Az-4O2!#kJ&!$mR$@O2Q:lO2!#8|11FQ5if3O2S;7O2S;!&dR&7Q;7!#8},;!&H%%;9!&d5&rQ1>f!']d&2Q1FQ:nQ5iO2S;!'aY&f<Q9^!sT$!+&Y$:Q:n!#9i&f:f9!$'/':!#C<$;;!$'h,?f9f:O2Q1?f8!%qV$1!#l\F!#C8H!$'P$w!s+$x!#CJ-!s+$!#lz%S;<!%5|':BQ:!vC$!#W9&!v[$;=!#b|$:Cf3f1!#bN&jfrO1f5!&e+'8f9fGfWO!#@#$!#AL$m!s+$!%5{P9:Q!%5{?dQ14fhQ9G!w9$!%6&K!#BOP!%4bO9@Q!%4b5Wfc!%4b-!%4>915fc!#Hv,;>fbO2S;?!%4M,!#_C$!#\h/:RQ:SQ:TQ!#[D$:WQ:XQ!#ZJ$!%+t^;?!%+t,!tER!%'TS!%'O1J!%'OAJ6f^fbQ2XfdQ9bfR!#Vgc!#U},!#U9D!#S>D!#RYD!#R+D!#Q;,!%'x$!#Q;c;@!up7jQ!#P[$!#PB$3T!#O{e;AQ!#OXU!#oc$dO2efK!$|;&y3Hg!$|;$yi2z3Hg!#J~$z!&n5Aq!sL$!$|nC!sR%!$bF%a!zx$nQ8!$0d$8GfS!s5+6Q84f=O6Q8cg01KZ!$hy+!%<y$a!sJ$!$l@'8bQ8gO3O1Q8H!s3&2O!#;?$s!|o&8`!$s:%!$jA<!$j/-4aO1S;!&TC/S;CO1S;DQ!$g}TfU!#bv'!s1$O2S;!+oj,!$g~';FQ!$gm88k!t?2;FQ!$g'2!#p3%SQ8kO2Q!$f%0;FQ!$ew-!$`[4T!td&GO2Q1?Q;GQ!$eo2;E!sA&EQ!$ee>!$bP,Q2RfV!uo,V!$cg=!$c^,!u4%!$c+6!$]e0X!su%8|O!&G33Y!tC&8}!#gD/;Hf!uZ$IQ78!v;-!$[7'ZfYO2S;!$U7$\fY!tY%!s0$!#k=$dfbfaQ4M!'q@&4MO2S;K!#k=/!s5$O2S;L!#k=/^Q;KO2S;M!#k=K;L!#<g+;M!#v9K;NO2O2S;O!$lM479Q1\!$lH$!#xp4;NO2S;PQ!s_/!#vM0]O1O1S;Qf]O3Q8A!#v6J;Q!s?0lf]O1S;RO!#v6U]O1Q;R!#v6I]f]!#v6%]O2S;SO<O<!s;$;SO<fBO4S;T!u=$!$Bz,4Nf`O2S;UO1S;VQ2@fdO!$Bk/;!$kW&jfdO!#vH0;W!#ZZ8;VQ1lQ;UO!#vHJ;UQ;!&Fb%!t>$!#vH$d!#vH'd!#vHEd!tp+!#[8&!u?$!uz$PO4S;XQ;WQ2q!'qU$!#vH&e!yX%Y!#[G+!#AH&ZO2S;[!#IK/;!&CU1!s7$S;\Q;!&CW,Q;!&CX/;\!#u@+;]!#[L+!#C5$S;^O2S;_!sy$pQ!$ba%;`!#K:/bO2Q9C!t-'f!'Y6/9B!t,-aQ9dQ!#v=0`!}~&kfifhQ9ifeQ14fi!#]z$;b!}~1!t$%S;c!}~0eQ;!tc$d!}~Mc!}~-d!}~Me!u$%8kO2Q:D!#e9M!'lR$lQ;Ig01MFS;ffYQ2XfXQ!{W%!xj0;YQ;[Q;]Q!w=%;`Q!vW,:Q!&?j&a!#8l%g!&?kO!tW+!tEP!$0i0hO2S;h!$0l-9OO3S;i!$0Y-eO3S;jfefhfgQ;gf2f4f8f@fPfZ!$0RM!t}&O5!&,/'!&G~,!&Gt$76Q77Q;HO:fXO2fb!sF;fXfWfV!w6SS!tsMS;k!t+R:iQ!#mQ&;jQ;g!vL%f2f8f9f@fPO;S;l!vJS!tRR!#mK&hfgfP!{8US;mfR!tAS!#mN%;b!#mGM!t>+nQ1P!xP$O!$@N3^!#;T$of^!$2{'8Cf^O3S;p!#;aKo!#;a1^O1S;q!#;aV^O1Q;q!#;aI^f^!#;a%^O2S;rO<O<!s;$;rO<fCO4S;sQ;p!#;a0OfaO2S;tO1S;uQ!+,r4;tO2Q4RO2S;v!#;P9uQ1lQ;t!#;PLtQ;t!#;P&tO!+,^,4TQ4UO<fQO4S;wQ;vQ!++u%!++f'!#9B$!&X<0;^!#:$+_Q;^!#:F-^!#:F/_!#9?,y!#:F,ZfdO2S;zO2S;{Q!#:F'cO2S;!&X;0cO2Q9e!#:F'c!#:F/!'lV,;}Q:5Q!#slJ!zX&!#sl$S;~!#so0M!&UP$<0O1S<1!td$<!wh-<0O2S<3Q1jfcO1O2S<4!wo9<1Q<3!wjJ<0Q<!'<b&<0O2O<fc!t0&!#?c+!t=$O<S<5!}u:!#?W,Q4OO2S<6O2S<7!x,0<6!#?X1!sK%8Q<6!x8-<6!w1/<8!w1,<9!#?X-Q;>!s<%:!x6+Q!xG$<!$E~0;z!y,,{Q;z!yK/z!yK0!&'>,<<Q9J!y6,dO2S<!%cg/fdO2Q:6!y6+d!sp/:5!sp->Q:J!#u[M!#tx=!&T&/@!$1D+<?Q!#t1@!%z~;!#sD$S<@!#su@:{O4S<A!#sn]!#r}<!#rPB!%zi$!#rE~!#rEA!#mf$!#r:-!#qsF!#pA~!#pA$0!#pAl!w&%!#pA4;!$qkjw!s+$!#nt;Q!#jc,9rQ9SO2S<B!#I6$<C!#3D&!{Q$D!#Dy+1fgO3f3f1fgfj!%%h$m!#jr3BfR!#jrY!#D}&4Q74Q!#jr6!%8e2!#jJ&!#<j$!#:t2;xQ;yQ!#9k$;|Q!#9,'!#h@G!#C5'MQ!#jJ5Lf^!#jJE!&1O%<E!%wb<`O1O1S<Ff`!$MG1`O2f`O3S<G!#AQJ<F!#AQ1`O1S<!%/k&!#AQO`O1Q<H!#AQI`f`!#AQ%`O2S<IO<O<!s;$<I!'sP$S<JQ<!,-H,;^O1S<KQ2@fg!#AG&;!%=l$jfgO!#Uz0<L!#<_9KQ1l!sq$!#APJ^Q;!#CJ%Q;^!#AP&g!#Uz'g!#UzEg!tp+!#==&g!#Uz'SO4S<MQ<LQ2q!$2X$!#Uz&h!#>x$N!$Zx&HO2S<O!$Zx0H!#@x+JQ9H!#;x,9H!#A>/J!#;-,PQ9!+93$p!$Si&<Q!#;x/eO2Q:K!#;x'e!#;x/!sp/!%2h%ffO2S<SQ!|3R!w1$!#qM,<E!#qM,!xk%!v80<NQ<OQ!u5+<QQ<RQ!tE&D!tES!#qM1E!#qM>S<Tg01NhS<U!#U7$_fM!#M4Q;@Q;AQ!#O^TfFO6OE!#k$%!,7u$z!#ldOk!#ld0!s5&6Q;Dg01PL!#kO&;B!%jC0;C!#lV,!s3%!#lV'!vA&1!vY&0!vY&s!vK%!s+$!,<q$g!s21012r!x\&8L!%jn%!%c_5!%c<'f!%c7$!#qT$S<V!s<&0!+`\/!%c_%yO3S<W!$#T%<W!sQ&2!sg-g01R4!%c_F<!#rJ$oQ!%cL/:O3Q4=Q4>Q8SQ8TQ2YQ4sQ2\O!+qE1YQ4v!s=$!%aE1YQ4a!s>,!#7Y%!#o2?!%_b,!%kY+UQ2^O2S<X!#k6/<!#oa&_!sM,_O2S<!%`30<[!#^?1!%_i'!%_`GhQ8^O!%iy7!s>1!#<[1!%^`0{4Et!,h_%{!%^b+YQ5<!%nC$<\!%^_ChQ;!'G^/S<]O1S<^!#s5S<Y!#rl%<_Q!%[[>2^!%[R,<`!t12<_!#s#<<`!#s#3<_!#s#1!vZ$!#s#0!xQ$a!#;%$<a!#s#3<!+$w%<X!#s#Q^!#s#+!%r71!#s#7!u4%!#s#8!$2$$!#s#'^!#s#<!tC'Y!tC4S<bfXO2S<c!#s-6!#r},!tW$!#p~%<d!#p~<<!%WL%!#P7'PQ!sU-!#a[Q!#iD%!#gE&!tR$!#gEW<cQ!#g@$^!#g@a!y,$e!#g@~!#g@$!#R]89y!#Qj'!%-br7D!$Z`?7E!%,fI!%+HD9{!sjD!%'Z[[!%'Z0!%',-!%''e!#W98!$=R16f1O2S<f!$Y%-Q<!+Vj$!%&r&!&v0+!%a4$:lQ3VQ1>f:Q!%A:$!%&J':n!&uKH!%&2If0Q!#mw$;i!#mX%<e!#mV,<!{;S!#mVD<b!#mV@<b!#mV&!#lSR!s%/:_!$dw<:a!%8$+<g!&:r~!&:r&:g!sH+!$`0&!&3<`?f3Q7]O2S<hQ3UQ3S!s9$f4O2S<i!#8b&FQ5!$}l$O2S<j!yBSf0Q<e!#p6%!#p4&8S<k!y$SQ!#nv$nQ!#f-$<2Q<4Q!#d9;<7Q<9Q!#bt$<;Q!#b$'<=Q!#aB3!xb3!$Wq=7A!$Vk'5MQ5PO3O3S<l!&]T:<l!%VQD!#a,06!&]D%!#7&Y7|Q!+7L]!+5y<5b!&[/I!#_6D!&Z,,!#`D:5!sH+!&ZO+!#^8e!&ZWI!&ZZ,!#@@$5Q5eO3!',o%Q1rQ5l!%Pe$!&ZV/8!&<@%!sY$!#jN$Q1?f7f8O2S<mQ5m!#6jC!#6pB!$L:-!#6|2<CQ<D!&Zf$!#_o1!#_m&B!'+{1!#_kV<TQ!#S-$^!#S-U!s%/!#6V,!#69~!#697!$E-&!#69_!#6/'<iQ3U!x=SQ!#5VT!#V+b<`!#V+/!s5'6Q<^g01RVQ;B!,jZ$!#P5&<]!#U},!s3%!#U}&{!#OB%<\!$CUCi!#O73nO1S<o!#O7T[!#O7&p!#O7@_!#O7-q!#O72p!#O7=q!#O74p!#O71_O!#O73_O2S<r!#Nt%r!#O74!&&%%<Z!#O7Q_!#O7+!%zt1!#O78q!#O7<_!#O70_!#O7<_!#O7+!%|92<s!#O7$t!#O7Bq!#O7,u!#O7=q!#O74u!#O7jq!#O7[t!#O7%_!#O7S!s%&!'XV8!#wm%!+\cH!&Pt-!sH8g01T=S<v!sB6!#si4g01TaS<w!#sn%5AQ!'G1'!#Z5$x!#sy%g01UA!sy5<wO5S<yO6S<z!tf,Q!#6AJ!v6'A!#[W,6!#_D%yO3Q5B!#60:f0fd!#R}%!|s${f9f=!+wP/!#S#~!#S#/1!%[j=M!%[j-Q!&Yv:63!'Qq-!'R0,S<|!y$E!'OeD!#R~D!x+/!sH9!#SHD!tK;!'LOI5@!$k:0<}!&YiD!'K^,!%X+e!&wjN7OQ7!,~T'YQ3o!zt-7RQ1Pf7f6O2Q9~!zz%!$j#$!'Jq$!#So$!%Vye!&wx8!#Ss0fdQ<{!'In%@fXfZ!+N\&!|3M!#SwEs!#SwAs!#Swf!%:Z5!,<Z4S<~!|l28Ff1Q<|O4S=0!|ZC!{nE!#D[,!{nQ!{c@!+mD%!%z`3<}O8S=1!tAC!%8EE!+|/'5@!'E]+=2!t$+7[!|J[!wm1!{x+l!{x,S=3Q3S!&bS$2O2Q!,vv&S=4!#VG'!#VY$O2S=5Q!#VHV!{T$dfg!{M&\O8S=6!{PS!#VG~!#VG3!$8`+y!s/&<?!&,6DEf2Q<A!'cs07!$86%!#Up\!%$\=]!$78t5b!%$>?;3!#VP~!#VP1!#A_IQ!#AZ'3aQ3HQ!#AO'Q<y!%l_D!#W],!#3;m5W!%FL1!t1'!-+r/J!#;^-!$83y!{LA!#Y&$!%#;'6!%#;,;9!-hV$!%#0%9!sI&1Q!$~}+:!#YB09!#YB'!#3n$:0!#<h,;;Q1Pf:f9!#Mc&f!,}w$!#<r%<!#Y^J!#<gH!$~x;!#Yj5ff!#Yl4?fBfZOA!#4S,!#Yn__!#Yna!#<#,!#;o~!#;o+!#:vD!#:>,!#Js$!#:>c!#:$$=4Q=5!#Z:V!#9IT!#Z:cq!#Z:0q!#Z:'og01Ue!#Z:4n!#Z:-n!#Z:/!$199{!s+$!$19A!sb:r!sb'012i!sJ:!&uq$oi2|4Hcu!sX%|!sX$Y!sX:Y!t`-\!s+$]!s+$Q!t`-Q!sb:!sJ%o!#YD-Q2@fFO1!-bhL!sV9!-bl,!tP$!,SO$G!s+$!,SU4K!s+$!,S[%!s+$N!s+$O!s+$!-aq_i2}2I!t@%}!s+$;f0O!s`%;o").
Qed.

(** ** (S), at the entry point

    [scan_tree] writes the 0xffff guard ITSELF ([Trees.v:733]) and then runs
    [scan_go] on the guarded tree, so the statement is over
    [fst (scan_tree ...)] on both sides — which is the tree whose items are being
    counted, and which satisfies the guard hypothesis by construction rather than
    by assumption. *)

Lemma t_len_setlen_other : forall t i v j, j <> i -> t_len (t_setlen t i v) j = t_len t j.
Proof.
  intros t i v j H. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_other. exact H.
Qed.

Lemma t_len_setlen_same : forall t i v, t_len (t_setlen t i v) i = u16 v.
Proof. intros t i v. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_same. Qed.

Theorem scan_tree_counts : forall t maxc bl s,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  Budget bl 0 ->
  t_freq (snd (scan_tree t maxc bl)) s
  = t_freq bl s
    + hid_zcount s (items_syms (send_tree_items (fst (scan_tree t maxc bl)) maxc)).
Proof.
  intros t maxc bl s Hmc Hlen15 Hbud.
  unfold scan_tree. cbn [fst snd].
  set (tg := t_setlen t (maxc + 1) 65535).
  assert (Hg : t_len tg (maxc + 1) = 65535)
    by (unfold tg; rewrite t_len_setlen_same; reflexivity).
  assert (H15 : forall i, 0 <= i <= maxc -> 0 <= t_len tg i <= 15).
  { intros i Hi. unfold tg. rewrite t_len_setlen_other by lia. apply Hlen15. lia. }
  assert (H0 : t_len tg 0 = t_len t 0)
    by (unfold tg; apply t_len_setlen_other; lia).
  assert (Hfuel : (Z.to_nat L_CODES + 3 = 289)%nat) by reflexivity.
  unfold send_tree_items. rewrite H0.
  (* after the destruct the mincnt [if] reduces, so [try lia] closes every side
     goal including the nextlen equation (lia reads H0 in either direction) --
     hence NO bullet list: predicting the count is what fails here. *)
  destruct (Z.eqb (t_len t 0) 0) eqn:E0;
    (apply scan_go_counts; try assumption; try lia).
Qed.

(** ** THE BRIDGE TO HuffCover'S (S)

    What HuffCover needs is not the counts but their POSITIVITY: every symbol the
    stream uses has a nonzero frequency, so [build_bl_tree] is obliged to give it
    a code.  With the counts proved, this is immediate — and with a fresh
    frequency table (which is what [init_block] leaves) the equation reads
    directly as "frequency = number of uses". *)
Theorem scan_tree_positive : forall t maxc bl s,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  (forall s', t_freq bl s' = 0) ->
  In s (items_syms (send_tree_items (fst (scan_tree t maxc bl)) maxc)) ->
  0 < t_freq (snd (scan_tree t maxc bl)) s.
Proof.
  intros t maxc bl s Hmc Hlen15 Hzero Hin.
  assert (Hbud : Budget bl 0) by (intro s'; rewrite Hzero; lia).
  rewrite (scan_tree_counts t maxc bl s Hmc Hlen15 Hbud), Hzero.
  unfold hid_zcount.
  assert (Hpos : (0 < count_occ Z.eq_dec
                   (items_syms (send_tree_items (fst (scan_tree t maxc bl)) maxc)) s)%nat)
    by (apply (count_occ_In Z.eq_dec); exact Hin).
  lia.
Qed.

Print Assumptions scan_go_counts.
Print Assumptions scan_tree_counts.
Print Assumptions scan_tree_positive.

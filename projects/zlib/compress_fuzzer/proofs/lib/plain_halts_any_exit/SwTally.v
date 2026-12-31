(** * SwTally — the slow-path walk, part W3a: geometry pack, the rolling
      hash, token/frequency bookkeeping of the tally macros, and the two
      per-state predicates the lazy loop carries ([SyncOK], [MatchCand]).

    OWNER: q5-emitter (zlib z-repro campaign, 2026-08-19).  G4/W3 of the Q5
    plan; design in a working note, not in this delivery.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    WHAT LIVES HERE.
      * [GeomOk2]: SwWin's [GeomOk] extended with exactly the section
        hypotheses CresChain's discharged lemmas take (powers of two, masks,
        the hash-shift cover).  All four z-repro configs satisfy it at
        (wbits, hbits) = (15, 15), by computation through [defl_init2].
      * [h3_roll]: the rolling-hash identity, an instance of CresChain's
        [update_hash_forget].  This is what re-establishes [SyncOK] after
        each insert.
      * [count_L]/[count_D] + [FreqInv]: the tally macros bump exactly the
        frequency of the token they append.  [FreqInv] quantifies ONLY over
        the C-cleared ranges [0, L_CODES) / [0, D_CODES): the slots above
        hold [build_tree]'s internal-node leftovers between blocks
        (Trees.v §5's comment), and nothing reads them before writing.
        This is the freq half of the G1 interface
        (a working note, not in this delivery, "SETTING").
      * [tr_tally_lit_step]/[tr_tally_dist_step]: the full effect of one
        tally — the [BufToks] snoc, the frequency bump, the flush flag, and
        the frame of everything untouched.
      * [SyncOK]/[MatchCand]: the [ins_h] synchronisation and the deferred
        lazy-match candidate, in INPUT coordinates (slide-stable). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Huff DeflateSpec ZBitsOut Trees Deflate CbEmit CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import SwWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_SwTally () := KReplay.lz_vm "#$2<I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees3TSt00!tG,4Init9Datatypes4list!tI|ok00C56Stdlib6ZArith6BinInt1Z2leK!v-?1C!tcw:ts_symnext!th<6of_natC!vS;6length!u4@2!sD=8positive01!sKG!spH3!x0r6CbFold7BufToks00!wSx9!wS%bufC8!t,b7SwTally7FreqInv!{X25Logic3and!zP@t!u]x7L_CODES!tb82eq!v|z6t_freq!t&x8ts_trees!t+x4TK_L!wm<3add!yFmcount_L!#5x<bool!yK>3eqb!|'yEND_BLOCK!zSyD!zS%!x/|D!wjsD!tyr4Base3u16!#87;3snd!v>x=tr_tally_dis!#9_<3appK!#=Q@2K!#=Q{2!w6w2u8!uHB1!v,=fst!ykl:!s+$Frame!~:<=mod_pos_bound!sM34Znat5Nat2Z9is_nonnegI4!sK&9micromega:ZM!s1';!s`%!u-$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#5t<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#=y:1K!#9W@1!t:A=!t:0C!y1<4fi!#4as!}n$4zse!#GX=shiftr!tGyarrC!vu78eq_ind_r!te=modulo!#=R<pow!sC<7mod_mod!tJ83not!}9F7!ziI1!#DH75False!#?a=4la!#4D4!sD,ones!sD<9land_ones!tqI3!vc=div!t5=mod_smallK!#H_;1!wI=div_pos!{V69SatDivModCZ_mod!#6}%!s,&!sxAmo!vT=3mul!#8^@neg!#8^15!t`$8PreOmega1Z;div_0_r_!#Pt-!sL5mod!sL'!#8Y?2!z$F8!#66D2!#41;6option02!up<Bdiv_lt_upper!uu%!t?E5!su<?!#36$_!xN%w!tF=!#3_$l!xo+!sF&4ZdivAZ_!x<&_eq_full!y>Cdiv!y>1K!#6s?!#=D/2!|6D5Psatz06!sOK4!v`>3Pol!#Uu>1Z03!t6K!xf=3nat!sEC1!vBN1!{,@3!yHE3!yHBl_mul!yH%!#9au:zset_other!#G||1!#9F76eq_sym!#>cA!|6=7eqb_neq!t'<!#>Uy9!vQ$same!t+r!#\o%6tok_a!#Z5x8set_tree!#Tmxt_set!#Yw{6d_cod!#L%<3su!#W=x;!#d'$!tL%!w]xLITERAL!#W@x;!zn$!#g#%!t/w:!t/&buf!{yy<buftoks_snoc!t1y>!t1+table!#?eE5!vjx5tr_fc!#9,D4!#>~<eq_dec!#H-16Specif7sum!#`l%!#VTj>!#b,%!#E^&!s~tle_len!#7qv6u16_i!#G@<8eqb_reflC5!#?|'!#?t%6IntDef!#eq%!#9y69False_in!#f8l;!v1'app!#=Ew4Tree!#t5y5tr_dlI!u,}!{9tD!{9zD!{9'!yl>sub!yMsD_app!xIyTK_BL!#9Rxts_max!#<i{:ts_bl!v?$!t-x7ts_heap!u3|heap!#5ut!t-1max!#A-xts_depth!t+x9ts_opt!v;~_sta!t-~s_matches!#63q8ZBitsOut2BW!#|wy5ts_bw!#OB<prod01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac tsimp :=
  cbn [ts_trees ts_maxcode ts_blcount ts_heap ts_heaplen ts_heapmax ts_depth
       ts_symbuf ts_symnext ts_optlen ts_statlen ts_matches ts_bw
       set_trees set_maxcode set_blcount set_heap set_heaplen set_heapmax
       set_depth set_symbuf set_symnext set_optlen set_statlen set_matches
       set_bw set_tree set_max
       t_freq t_setfreq tr_fc tr_dl fst snd].

(** ** 1. The geometry pack *)

Record GeomOk2 (g : DeflGeom) (wbits hbits : Z) : Prop := mkGeomOk2 {
  g2_geom  : GeomOk g;
  g2_wb0   : 0 <= wbits;
  g2_hb0   : 0 <= hbits;
  g2_hb8   : 8 <= hbits;
  g2_ws    : dg_w_size g = 2 ^ wbits;
  g2_wm    : dg_w_mask g = dg_w_size g - 1;
  g2_hs    : dg_hash_size g = 2 ^ hbits;
  g2_hm    : dg_hash_mask g = dg_hash_size g - 1;
  g2_sh0   : 0 <= dg_hash_shift g;
  g2_cover : hbits <= 3 * dg_hash_shift g;
  g2_u16   : 2 * dg_w_size g <= 65536;
  (* the sym_buf capacity: a 3-multiple (the flush flag tests EQUALITY, so
     a non-multiple would let symnext step past it), small enough that the
     u16-truncated frequencies are exact *)
  g2_se_lo  : 3 <= dg_sym_end g;
  g2_se_hi  : dg_sym_end g <= 196599;
  g2_se_mod : (dg_sym_end g) mod 3 = 0
}.

(** All four z-repro configs, through [defl_init2], at (15, 15). *)
Example swtally_geom2_zr :
  match defl_init2 (-1) 8 15 8 0, defl_init2 1 8 (-15) 8 0,
        defl_init2 9 8 31 8 0, defl_init2 0 8 15 8 0 with
  | Some g1, Some g2, Some g3, Some g4 =>
      GeomOk2 g1 15 15 /\ GeomOk2 g2 15 15
      /\ GeomOk2 g3 15 15 /\ GeomOk2 g4 15 15
  | _, _, _, _ => False
  end.
Proof.
  vm_compute.
  repeat split; vm_compute;
    first [reflexivity | intros H; discriminate H].
Qed.

(** ** 2. The rolling hash *)

Lemma h3_roll : forall g wbits hbits w p,
  GeomOk2 g wbits hbits ->
  update_hash g (h3 g w p) (w (p + 3)) = h3 g w (p + 1).
Proof.
  intros g wbits hbits w p Hg.
  unfold h3.
  replace (p + 1 + 1) with (p + 2) by lia.
  replace (p + 1 + 2) with (p + 3) by lia.
  apply (update_hash_forget g hbits (g2_hb0 _ _ _ Hg) (g2_sh0 _ _ _ Hg)).
  - rewrite (g2_hm _ _ _ Hg), (g2_hs _ _ _ Hg). reflexivity.
  - exact (g2_cover _ _ _ Hg).
Qed.

(** ** 3. Token counting and the frequency invariant *)

Fixpoint count_L (i : Z) (toks : list Tok) : Z :=
  match toks with
  | [] => 0
  | TLit b :: r =>
      (if Z.eqb b i then 1 else 0) + count_L i r
  | TMatch len dist :: r =>
      (if Z.eqb (length_code (len - 3) + LITERALS + 1) i then 1 else 0)
      + count_L i r
  end.

Fixpoint count_D (i : Z) (toks : list Tok) : Z :=
  match toks with
  | [] => 0
  | TLit _ :: r => count_D i r
  | TMatch len dist :: r =>
      (if Z.eqb (d_code (dist - 1)) i then 1 else 0) + count_D i r
  end.

Lemma count_L_app : forall i t1 t2,
  count_L i (t1 ++ t2) = count_L i t1 + count_L i t2.
Proof.
  intros i t1 t2. induction t1 as [|[b|len dist] r IH]; cbn [count_L app];
    lia.
Qed.

Lemma count_D_app : forall i t1 t2,
  count_D i (t1 ++ t2) = count_D i t1 + count_D i t2.
Proof.
  intros i t1 t2. induction t1 as [|[b|len dist] r IH]; cbn [count_D app];
    lia.
Qed.

Lemma count_L_nonneg : forall i toks, 0 <= count_L i toks.
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH]; cbn [count_L];
    try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_D_nonneg : forall i toks, 0 <= count_D i toks.
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH]; cbn [count_D];
    try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_L_le_len : forall i toks,
  count_L i toks <= Z.of_nat (length toks).
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH];
    cbn [count_L length]; try destruct (Z.eqb _ i); lia.
Qed.

Lemma count_D_le_len : forall i toks,
  count_D i toks <= Z.of_nat (length toks).
Proof.
  intros i toks. induction toks as [|[b|len dist] r IH];
    cbn [count_D length]; try destruct (Z.eqb _ i); lia.
Qed.

(** The tally macros bump only in-range indices; [FreqInv] therefore
    characterises exactly the C-cleared ranges.  Frequencies pass through
    [u16] at every write ([t_setfreq], zlib's [ush] slot), so the invariant
    is honest only while the token count stays far below 65535 — the walk
    carries [symnext <= sym_end = 49149], comfortably inside. *)
Definition FreqInv (toks : list Tok) (ts : TSt) : Prop :=
  (forall i, 0 <= i < L_CODES ->
     t_freq (ts_trees ts TK_L) i
     = count_L i toks + (if Z.eqb i END_BLOCK then 1 else 0))
  /\ (forall i, 0 <= i < D_CODES ->
     t_freq (ts_trees ts TK_D) i = count_D i toks).

Lemma tree_zero_freq_spec : forall n i0 t j,
  t_freq (tree_zero_freq n i0 t) j
  = if (Z.leb i0 j) && (Z.ltb j (i0 + Z.of_nat n))
    then 0 else t_freq t j.
Proof.
  induction n as [|n IH]; intros i0 t j; cbn [tree_zero_freq].
  - destruct (Z.leb_spec i0 j) as [H1|H1];
      destruct (Z.ltb_spec j (i0 + Z.of_nat 0)) as [H2|H2];
      cbn [andb]; try reflexivity; lia.
  - rewrite IH.
    destruct (Z.eq_dec j i0) as [->|Hne].
    + destruct (Z.leb_spec (i0 + 1) i0) as [H1|H1]; [lia|].
      destruct (Z.ltb_spec i0 (i0 + 1 + Z.of_nat n)) as [H2|H2]; [|lia].
      cbn [andb].
      destruct (Z.leb_spec i0 i0) as [H3|H3]; [|lia].
      destruct (Z.ltb_spec i0 (i0 + Z.of_nat (S n))) as [H4|H4]; [|lia].
      cbn [andb].
      unfold t_setfreq, t_freq. cbn [tr_fc].
      now rewrite zset_same.
    + assert (Hz : t_freq (t_setfreq t i0 0) j = t_freq t j).
      { unfold t_setfreq, t_freq. cbn [tr_fc].
        now rewrite zset_other by lia. }
      rewrite Hz.
      destruct (Z.leb_spec (i0 + 1) j) as [H1|H1];
        destruct (Z.ltb_spec j (i0 + 1 + Z.of_nat n)) as [H2|H2];
        destruct (Z.leb_spec i0 j) as [H3|H3];
        destruct (Z.ltb_spec j (i0 + Z.of_nat (S n))) as [H4|H4];
        cbn [andb]; try reflexivity; lia.
Qed.

(** [init_block] establishes the invariant for the empty token list. *)
Lemma freqinv_init_block : forall ts, FreqInv [] (init_block ts).
Proof.
  intros ts. unfold init_block. cbv zeta.
  split; intros i Hi; tsimp.
  - (* TK_L: two set_tree layers above it (TK_D, TK_BL), then the write *)
    unfold TK_BL, TK_D, TK_L in *. cbn [Z.eqb Pos.eqb].
    unfold t_setfreq, t_freq. cbn [tr_fc].
    destruct (Z.eq_dec i END_BLOCK) as [->|Hne].
    + rewrite zset_same.
      unfold END_BLOCK. cbn [Z.eqb Pos.eqb count_L]. reflexivity.
    + rewrite zset_other by congruence.
      change (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees ts 0)) i)
        with (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees ts 0)) i).
      rewrite tree_zero_freq_spec.
      replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat L_CODES)))
        with true
        by (symmetry; apply andb_true_iff; split;
            [apply Z.leb_le; lia
            | apply Z.ltb_lt; unfold L_CODES in *; lia]).
      cbn [count_L].
      replace (Z.eqb i END_BLOCK) with false
        by (symmetry; apply Z.eqb_neq; exact Hne).
      reflexivity.
  - unfold TK_BL, TK_D, TK_L in *. cbn [Z.eqb Pos.eqb].
    rewrite tree_zero_freq_spec.
    replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat D_CODES)))
      with true
      by (symmetry; apply andb_true_iff; split;
          [apply Z.leb_le; lia
          | apply Z.ltb_lt; unfold D_CODES in *; lia]).
    reflexivity.
Qed.

(** ** 4. What everything else in [TSt] does across a tally: nothing *)

Definition TallyFrame (ts ts' : TSt) : Prop :=
  ts_trees ts' TK_BL = ts_trees ts TK_BL
  /\ ts_maxcode ts' = ts_maxcode ts
  /\ ts_blcount ts' = ts_blcount ts
  /\ ts_heap ts' = ts_heap ts
  /\ ts_heaplen ts' = ts_heaplen ts
  /\ ts_heapmax ts' = ts_heapmax ts
  /\ ts_depth ts' = ts_depth ts
  /\ ts_optlen ts' = ts_optlen ts
  /\ ts_statlen ts' = ts_statlen ts
  /\ ts_matches ts' = ts_matches ts
  /\ ts_bw ts' = ts_bw ts.

(** ** 5. The two tally steps *)

Lemma tr_tally_lit_step : forall c sym_end ts toks,
  0 <= ts_symnext ts ->
  Z.of_nat (length toks) <= 65533 ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  FreqInv toks ts ->
  BufToks (ts_symbuf (snd (tr_tally_lit c sym_end ts))) 0
          (ts_symnext (snd (tr_tally_lit c sym_end ts)))
          (toks ++ [TLit (u8 c)])
  /\ ts_symnext (snd (tr_tally_lit c sym_end ts)) = ts_symnext ts + 3
  /\ FreqInv (toks ++ [TLit (u8 c)]) (snd (tr_tally_lit c sym_end ts))
  /\ fst (tr_tally_lit c sym_end ts) = Z.eqb (ts_symnext ts + 3) sym_end
  /\ TallyFrame ts (snd (tr_tally_lit c sym_end ts)).
Proof.
  intros c sym_end ts toks Hsn Hlen Hbuf [HfL HfD].
  unfold t_freq, TK_L, TK_D in HfL, HfD.
  assert (Hu8 : 0 <= u8 c < 256)
    by (unfold u8; apply Z.mod_pos_bound; lia).
  unfold tr_tally_lit. cbv zeta. tsimp.
  set (sn := ts_symnext ts) in *.
  set (sb' := zset (zset (zset (ts_symbuf ts) sn 0) (sn + 1) 0)
                (sn + 2) (u8 c)).
  assert (Hagree : forall i, 0 <= i < sn -> sb' i = ts_symbuf ts i).
  { intros i Hi. unfold sb'. rewrite !zset_other by lia. reflexivity. }
  assert (Htok : tok_at sb' sn = TLit (u8 c)).
  { unfold tok_at, cb_dist, cb_lc, sb'.
    rewrite (zset_other _ (sn + 2) _ (sn + 1)) by lia.
    rewrite (zset_same _ (sn + 1)).
    rewrite (zset_other _ (sn + 2) _ sn) by lia.
    rewrite (zset_other _ (sn + 1) _ sn) by lia.
    rewrite (zset_same _ sn).
    cbn [Z.land].
    rewrite zset_same.
    reflexivity. }
  repeat split.
  - (* BufToks *)
    rewrite <- Htok.
    apply buftoks_snoc.
    apply (buftoks_stable (ts_symbuf ts)); [exact Hbuf|].
    intros i Hi. apply Hagree. lia.
  - (* FreqInv, L side *)
    intros i Hi. tsimp.
    unfold TK_L. cbn [Z.eqb Pos.eqb].
    unfold t_setfreq, t_freq. cbn [tr_fc].
    rewrite count_L_app. cbn [count_L].
    destruct (Z.eq_dec (u8 c) i) as [E|Hne].
    + rewrite E, zset_same, (HfL i Hi), Z.eqb_refl.
      pose proof (count_L_nonneg i toks).
      pose proof (count_L_le_len i toks).
      destruct (Z.eqb i END_BLOCK); rewrite u16_id by lia; lia.
    + rewrite zset_other by congruence.
      rewrite (HfL i Hi).
      replace (Z.eqb (u8 c) i) with false
        by (symmetry; apply Z.eqb_neq; exact Hne).
      lia.
  - (* FreqInv, D side: TK_D untouched *)
    intros i Hi. tsimp.
    unfold TK_D, TK_L. cbn [Z.eqb Pos.eqb].
    rewrite count_D_app. cbn [count_D].
    unfold t_freq.
    rewrite (HfD i Hi). lia.
Qed.

Lemma tr_tally_dist_step : forall distance length0 sym_end ts toks,
  0 <= ts_symnext ts ->
  Z.of_nat (length toks) <= 65533 ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  FreqInv toks ts ->
  1 <= u16 distance ->
  BufToks (ts_symbuf (snd (tr_tally_dist distance length0 sym_end ts))) 0
          (ts_symnext (snd (tr_tally_dist distance length0 sym_end ts)))
          (toks ++ [TMatch (u8 length0 + 3) (u16 distance)])
  /\ ts_symnext (snd (tr_tally_dist distance length0 sym_end ts))
       = ts_symnext ts + 3
  /\ FreqInv (toks ++ [TMatch (u8 length0 + 3) (u16 distance)])
             (snd (tr_tally_dist distance length0 sym_end ts))
  /\ fst (tr_tally_dist distance length0 sym_end ts)
       = Z.eqb (ts_symnext ts + 3) sym_end
  /\ TallyFrame ts (snd (tr_tally_dist distance length0 sym_end ts)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SwTally ()) [] "#'::p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10Q!s%$g000NS11g001iS12g002IS13O1g003dS14g004@S15g004^S16f1O1O2Q!s?$6>S17g006^S18Q13f1O2!s`$7>S19g007\S1:g008AS1;Q1:!s%Gg008fS1<O1!s$/S1=!s71!s;%>O2g009KS1?g00:kS1@f3O1Q15Q16f3O1f2O4g00<JS1Af3f4!sV$=[S1B!uw$BQ14Q15f0O2S1Cg00>6S1Df0g00>RS1EO2O2S1Fg00?oS1G!vP%@IS1Hg00AeS1If7g00CCS1JO2f1!t,$D]S1Kg00E:S1Lf1f6!s<$FKS1M!sg%FkS1Nf1g00GHS1OO2Q19Q1<!u-$n010!s#$2!wo%PO2O3pB1000i201ipB1120!u3'CQ!t|&HgS1Q!t|%RQ!tw$Q1HQ!tm&JDS1S!tm+K^S1T!te%!t$'!s{'4!tW'g00LoS1Uf9!x\%BQ1?Q1@g00NGS1VQ1MQ!yK$NdS1Wf:f9f8f7O4S1XO3S1Y!wH'Q1YO1S1Zg00PGS1[Q13f6g00PdS1\Q13g00QDS1]Q!vN$R_S1^f9O1!tT$:!tW$O1S1_O2Q1Uf:O!u6%T6S1`Q13O1O3O3S1aO4!to$!uk%ZQ1KQ16f7O1Q1_O2S1bO3!sF$AQ1aQ1Y!uE&GQ1Mg00TVS1c!uE%Q1XO3Q1NQ1bf8O2O3g00U3S1df7!s]$!s$'!vQ%f!wJ%F!w309Q!xu'!tT$Lf1f8O2Q!x3/!x--!wo1:Q!wj'Q!we$9!we>Q1Uf<!v,&VGS1ef<!sA$;!s%:!|[&S1f!|K/gO1S1hg00VnS1iQ!}y%9O2S1jO1!|#%Q17Q1j!xr%`g00WSS1kO1Q12Q1k!y=$X?S1lQ10!s3%]S1m!s3'Y;S1ng00Y_S1o!s;'ZJS1pg00ZiS1qQ1qg00[IS1rg00[iS1s!|/%\TS1t!v9$5O2S1ug00]7S1vQ!s<&hO2S1w!~8$]^S1xO7g00^>Q!t6&Q1rO2S1yg00^`f0f2g00_RS1z!xb%_lS1{O2!xr+`Lf0f2O2Q1{O3dg00a8!tJ%f1O3O4S1|i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1D!vZ$!tu$}f0i247__arith!sG$4S1~i254cstr!s7$5!za&!w9%^!xJ%!sl$!s2$!sp$O2S20eQ20Q1ef>!x]@g!#6%521Q!xR+:O2S22!xR/22!~F+!tR'>!tR->!tR&!uO&21O2S23f!sg+^f@!sT-A!sT+`Q!yD/Q!y?&Q!y:&Q1n!wx,pQ!x~$Q1rQ!xt$Q1uQ!x_+!t?%4O4Q1xO7Q1yQ1|!wR%!wF%!w=&23f0!w#%i262H0pB0126i271H!s1$7f1f0O2n20!#6c&12!s/&!wM6U!uy-!s2$!tU$O2S25eQ25Q16!wb%0Q1Uf@!s0$g00aWS26Q!s%%1@f>O1f1Q1^f0O1O3Q1Kf1!}{'O2Q1^g00c0S27f0!s=$fO1S28O2!sS1!}x'S29!s[$!w4$3g00cPS2:g00diS2;!tN%eGS2<Q2<f!wJ%S2=g00egQ29Q28O2S2>O2!u&$GQ10f0Q2<f2!yv%3i281z!vG$8S2?Q!sx$Q2=Q2?Q1z!s2%O2Q2<Q2=!sX$g00fDS2@!t9$!sI&1UfB!uQ%!t-$1!s7'3S2AeS2BQ2A!sP'6!yK'!sP$3!s7'3S2CeS2DQ2C!zp,@O2S2EO1S2F!zs-EO!y-$G!#=^+4O2S2HQ1Df4!yK&Ig00feS2J!#6k&hQ15O3S2KO1S2Lf6!s`&6O2S2MQ1Df7!s`&N!{u0H!t:%O!{J&H!{J&S2PQ2Lf;!sO,J!sO%Q!sO&K!sO+R!{vCg00g>S2S!{{9!|:@wg00gbS2TQ1u!|4&O6S2U!|9=Kg00hIS2V!#9Y$S2W!|J'S2Xi292H2!xy$9i2:2H1!s2$:!|N?0126!|tIi2;6heq_sn!s6$;i2<!s6$dd!s6$<O3O6g00hfS2YQ!z~$iDQ28O1S2Z!z4$ibS2[!zX$8Q!yi%!yE%2FQ!x{%2HQ2I!wY&!{\%\f6Q2MQ!xC%2OQ2PQ2\f;Q2QQ!w_E!#4WBg00jES2]!#4\&8O2!#4YC\!w5,^!w/%!w%o!vw%!vm,!{c&2YQ1^f1O!#3]$=O1S2_O2Q2=O3S2`eQ2`!~T'<!s%$7f2!v^&a!{'&bQ!#3G1g00jlS2cf3!sH&dO3!#3J&e!st'bQ!s2,cf2!sj1Q2<f!#=j$Q!sc,g00kI!sS%!s}%fQ1hg00klS2g!xH'f!#7D$!sB$!y/$lG!sV$!#4:+C!#3h,2!s7'3S2heS2iQ2!sP+6fA!sP-4!s7'3S2jeS2kQ2j!#4:+AO2S2lO1S2m!#4:,l!~U%ng00lhS2of!#>>%2p!#3g%5O2!sU'!s>$q!u<'<f7!s9&r!#E3&!}J'sg00mYS2tf6!sI&uQ2L!tt&7!#G\$n:S2vQ1hQ2c!so&O2Q2r!#Dl+S2wQ1e!t3+xQ1}!#50+2<f8!s?&yO2S2z!vo$y!sn&!sg'{g00nWS2|!sS+}Q1D!#6J%2S2~!sw$!s7$2<f9!sJ%30!uh%3!#CM$!st+31g00o>S32!sP+3Q2K!x{'cf:!s<&4Q15!u;+35g00odS36!sF+7!s\-<f;!s<&8f;!s[,9Q2c!s@+:!sP&<!s6&!zN$!#91'=O2S3<Q1Df=!#8O$3=!s@&>O2S3>f?!s5&?O2S3?Q1Df@!sO&@!#8x/Q!xx$3A!#8O%Q!#8O&3!t8'BO2S3CfD!sY,S!sY%D!sY&T!sY+Ef?f5O1Q!yD'f9O2S3F!uU'!#:p$!#4k0g010JS3HQ10f!s|$I!#9V+10hS3J!#9VU!#HE$!#@F&S3KQ2]g011LS3L!sA$<O2S3M!#5L%S3Ng011oS3OQ1q!#6>DQ2]Q!sc-PO8!#66:i2=4__x!#:,$=!sd$!#M''f0O2S3Q!vG&!tu$R!#MV,=f0fGfKO!sp%4i2>7__sat17!s7$>i2?2H7!t#$?i2@2H!#6i$@!#6i<i2A2H5!sL$Ai2B2H4!s2$B!sX?C1!#Ih$Ci2D1q!s1$Di2E2H3!s2$E!s+$9!s+$:!s+$6!s+$!tr&!#8'4Q!#4u$!#4Q$2mQ2nQ2pQ2sQ2uQ2wQ2xQ2{Q2}Q31Q33Q35Q37Q39Q!{r%!{h+3<Q3=Q1}f?Q3?Q!{6%3AQ3BQ1}fDQ3DQ!zH+3GQ1~!t\'012?!vDC!v>%!v8C!v3%!v-%!v$YS3SO4g012Q!#8R%hQ3S!v=pDf>Q!#6i$!}S%TO2!vO6DfBQ!sA$!vV5!}b4Q!}S,Q!}NW3MQ1vQ!#M/+!|~H!s[$g013=S3U!tc$wQ1wO3!#Df&!}3<!}'-Df!#NS$Q1Df1!ue$!|x46!|x'!yC~!yC\O5O4O3Q2ag013`f2Q28!yAo2\!y/52\!y$52^!v;~!v;\S3VO3O6Q2<Q2b!{R$Q2@Q2aQ1h!vCpL!vC6L!vC6X!vC~!vC\!v@%YQ2bQ2ZO2Q2[!s1$8Q!v[&!#H?,Q2aO1Q!#H8$fO3S3WeQ3W!#H8'!#G`&3X!v=$!#3-$Kf0g014IS3Y!sk'7f4!#Jy$!sr'8O2O2f4!#GY&!sw'd!sm/Q2<f4!t-&ZQ3Yf0!s^<vQ2d!#Hh11KQ3Zf0!sT/g014i!u%&!#Ti+K!#5o%2dO2Q3XO2O3!#HS+E!#H%0!s7%3S3[eQ3[!#HP+!#Hz-6!s7'3S3\eQ3\!#HM+CO2S3]O!#]S,3]!s`$2o!#Fb%!#>@%7O2S3^!#Aq'Q30!#H,0g015PS3_!#FR%!s\&8O2S3`!s\-4!s\1Q2t!#F5%!#HX+:!uw,34O2Q2<!#Ez'a!#HV+Q1e!s=&!#HP/3!t@$bQ1DQ3!tX%!t?'Q2|!#F:%Q!#H0-3;!#G~%;!#G~/Q32!#FX%!#Gs/!#ZI$S3c!#Gs,Q36!s>&!#Gh/>!sQ&df>!sP+2c!s=+e!sM&?!s6&f!~+&!vV%@O2S3g!~'$!{$'1Q2v!#\K&2fAO3fBQ3CQ1DfC!#93%!#G\,T!x2$3E!se,5Q2v!#Lf%O2fEO3fG!sU,V!#E^$h!#GX%W!#GX%!#GU2:O2S3i!#GU&jfAf6O1Q3j!t1$!s%%\Q1kg016AS3!s-$mS3lQ10g017VS3m!s1%8?!s-&`!#G%'ng019>S3o!s@%9gS3pg01:FS3q!sH%rO3Q!sE$Q3qO2S3sO3g01:eS3tO!#dK'O3!#I/,;QS3u!sW$HQ10f2O2S3vf1!s5&3!#VU$!#>n@!s=:2U!#>[I!#IE$:!u]+wQ2Tg01;oS3x!sG$!#>q&!sP&;!sP+yO3Q3M!#?-'S3zO8!tC+!t|;z!teJ!tJ%M!tM&3y!#@@$3Q2TQ3w!#@H'!#@JBi2F4__x!#]p$Fi2G4__x!sB%G!y%,2W!#5/3f2!#qQ$O3S3{!|S'{!zj,2Q2v!#5k%!#6'&!#39+!#AK$!s+$F!s+$Gf0fKf<f;fAfGO!#9M$4i2H!#KW%8!s7$H!#9p$i2I2H8!tq$I!#;H$!#;BA@!#;H$!#;BMB!s+$!#;H:>!t\-!#;H/!s+$7Q3YQ2dQ28O2g01<R!s3%!#8K+DO!#fb/!s7%3S3|eQ3|!#8K+!#g[-5!s7'3S3}eQ3}!#8K+BO2S3~!#8K/~!#8K&!#31$Q2MQ2qQ2z!#7[/3_!#8j&!#8`-2c!#W$&40!#844!#8e%!#84'9!#84+40O2Q30!#8&0!#8d%!#8&/aO2S41Q1DQ3!#_$$!#8&-!#8[%!#8&/8!#8&%8!#8&3;!#7W2c!#Wo&42!#8&1!#8U3<!#8U&43f=!sP,c!|Z$!#>n$BQ!#Wz$?!#7A$2\fA!#6B%AO2S44!#LG$21O2S45!sU$!#WT&S!#6z%Q2\f!#kd'^fU!~t$46!sL&V!sL&S47!#Ca&!#75,!#G/%!{Z&!#Cp~!#CpG!{T6!#Cv&!#Bh$3!#Bh-S48f0!sD'f3!s<+9f1!#D7'1KQ49Q3YQ48!#B_&3O3!w@&!$'M%f6O2O2S4:!#Bp&!#sK&DO1f7Q1^f6!{{$4;Q1Kf7!#Z-,4<!tf&6!tf&S4=f1O4S4>!t1$!z~$0Q1@fEf2!zt%0128S4!#rD'!t64!se%@Q!sI+1@fDf!t;$AQ4!#rp&4AO2Q4@g01=;S4B!sk5!~g,G!#Ce0!s7%3S4CeS4DQ4C!~j,!#D^-8!s7'3S4EeS4FQ4E!~m,EO2S4GO1S4H!~p,4!t8$S4IQ2o!~>+JQ3FQ2qQ3b!~E/S4KQ3_!#C3&4LQ3i!~|,42!#ee14MQ2t!#b+&4N!~x,<!~x-2O2Q3;!#eT,4OQ!$&~$!s\$P!~~043O2S4QQ1DQ43!~~0S4RQ2|!}m+S!#3+0d!#3+%d!#e004TQ32!#C6&4U!#32/!#C<%4V!#e'-4WQ36!sA+X!#38/@!s<&Yf@!sV,ZQ2c!s@+[!sP&A!s6&\!#3O&!#dt$fCO2S4]Q!#vy&f>fDO3O1f<!#3q%@fFO2S4^!#Ds+!s6$_Q1DfF!#3q%`!se,BfH!se$!xY&fHO2S4aQ1DfI!sS&b!#E$/Z!xu%c!#4/%Z!#4/'d!sz,FfL!sz$M!s],\!s]%e!s]&]!s]+ffC!#E3&3>!v/'gfEf6O1Q4gQ1!#D~+Q3kQ3lQ10Q3rQ3m!s/$nQ3sO3O3Q!#D+0S4h!#[T+!#D&$vf!#t0'O4S4i!#[ie3y!#Bt&4j!#BP'!#y`V3MQ2T!su,O6!#BQB!#BI$!v;'Df!#hc$4k!wG&1f2O3Q!#y|&!s++!#Af'f0fRfLf;O3S4l!s~$4!#7H,>i2J2H!#v8$J!#AZ$!#8~A!#9L~!#9LV5O6Q4>Q4BQ4;Q4<Q4=f1Q!#5f$!#5B$4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4RQ4SQ4TQ4UQ4WQ4XQ4ZQ!}L%!}B/!}90Q1KfD!#90+!}F,!}=%4_Q!}%0Q1KfH!sU2HQ4aQ!|z%4cQ!|\0Q1KfL!sU2MQ4eQ!|K+!|?5!{f-!{QE!z|i!#Jk$yQ3K!#c|+!{/Q!z~,!#It$!ui-!{3>Q!{%7!z{~!z{~!z{+!#@3$!z{'O3S4m!#@+$29O2S4nQ1^fF!#?5$!{L$mQ!s:-!{P~!{P&29!{KK!sP+!{FD!sP+!{A~!{Ac!$,`%!wJ$o!{Lk!uo%!{G~!{G~!{G\!ux%5f1O1Q4AO3S4pei2K2Hi!tU$K!s+$!vM%:Q4p!v3-0!#I>2CO1f6Q1^f5!#>8$qQ1Kf6!#I>-r!#I>%5!#I>'sQ4rO4S4!#|p$GQ13Q1M!s+$NQ1KQ2Y!}5$!|d/7O4!#gG$3YQ2Yf0!#KT%u!#K>%S4vQ15O2g01>ZS4w!sf3Q4nO4S4xO1S4yQ1]Q1KQ4x!$Lz$4zQ4vO2!$Pr/1!sJ&!sd&!sN%{f6O2S4|!#K0+}!v'&4sQ!s2+26Q4qQ4rQ4sf6O4S4~!u[94u!uB%Q4=!#iq+S50O2S51!uC$Q!ty%4zQ51!tn4!tU-52!#L_/!wW/!tP$53Q!sI+!s=%!s60EO1!wM<!#L`$!tn%!ti%4!ti&wf!}i$]Q1Kf0!v?%55Q54!tw>!tA%f5!t<5f0!s|'!w8&!t%%4{!{s$!sv/0!sv-g01@5S56!sm$Nf5!$1-$57g01@QS5!$Kv$!#QB$G!sJ&!|l$Q58O3!#5W+2f1O3O1S59!{M%!s@,1f0O3O1!se,!$Q@$58!#JZ'5:Q59!sF,3f2!sF0g01A1!tC%f0!~30!s-%0i2L1y!uD$Li2M1x!s1$MS5!wb%0Q5:!}'$L!s+$MS5<f0f6Q15!#9ZoCQ45!uk,CQ15O3O1!$1A&fDO2S5=Q1DfE!#iX'3hQ47!sZ,G!sZ'I!#K9+X!#RO$DQ1^fYO!#i@/!#i&2!#~~S3N!#9Me!$DC,!#~]F3Q!#9-+5!#9#9f0fMfQ!#~b/!#[D~!#[Dc!sL%O4!{$&58Q57O3g01ARS5>!s9&1M!}d/f0!}\&G!}\'!#5}$G!#5}%f7O2S5?!}k25?O3i2N1b!uR$NQ1zQ13Q4|O2Q1N!{8$O2f0O!u,&!#4'+5!#4'&!#6%%s!#xt/1!#C1+!#6p%O3S5@!#9w$29O2S5A!#58&5AO4g01AnS5BQ5@Q!s@+O3O6Q53Q5B!#:l4O6Q4~Q4B!#7x,!#[B+F!#f\0!s7%3S5CeS5DQ5!#[B,!#gU-7!s7'3S5EeS5FQ5!#[B,!|z$GO1S5!#[B,5!#[B$5IQ2o!$?R&5JQ!#ww$41!zE/S5KQ3_!#[g&5L!#[g%!#f7%:!#[B15MQ2t!#[o&5!#[B,;!#xJ,:O2Q38!#[B,5OQ1e!#[x&5!#[B0!#wm$DQ3;!#[?05QQ2|!#[v&5R!#[?/43!#[?$43!#[?05SQ32!#[s&5T!#Zf+3e!#[5-5UQ36!#[f&5V!sM-ff?!sL,WQ4VQ10Q4Y!#5M%!#f|$A!#Y\$5X!#5W/KfC!#@O,5YO3O1fC!#5f%CO2S5ZQ1DfD!sc&[!sv$!#g;&U!#5C%S5\!#5x/KfG!s{/]!#[>-Q!#x=$O2S5^!sm&X!sm+_!#65S!#H:cMQ3KO3S5`!#5y'!$5VE!u_$!$'m$!u_/a!#6'0!#5}%O!sl%!#5{~!#5{h!#Ov%!#39-f6!#O^$!s:1Q!~T%!~0%5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ!z[8!zQ6!#5%$b!zL&5ZQ!z8+!z%6!sS%c!y|&5^Q!y^~!y^>4oO3S5d!y^[!u<%e!yY~!yY~!yY/4tQ5!#9>+!#q/$!yl1Q4r!ym5Q4r!yn}Q5YQ!yeCQ5]Q!y\~!y\;5`Q2TQ!yNUQ5aQ!yE~!yE~!yE11GQ13g01CLS5ff4f6O2!#BJ+E!#BJ&5O2O3S5geQ5gQ2gQ1?f5Q15!#]B$!#NR$hQ!$yX$CQ1\!#BR$Q!$xw-5iO!$xw,5hQ5hO3S5j!s:$AQ5ig01DiS5kQ1Sg01FGS5lQ1IfDQ1SO2S5mg01GfS5ng01IBS5o!#UQ-O1S5p!u&$HQ5mQ5pO!#b305kQ1JQ!sw+JO2S5q!sV$Kg01I_S5rQ!#Ov&g01K@S5s!si/S5t!t+'qQ5t!t+1g01L^S5uQ5hg01N?S5vf5fDO2O2!up%wO2S5x!#P,-Q5hfEO2S5yQ5yO3S5zQ1dfDQ!sQ%{O2S5|O2S5}O2Q5>Q13Q5ff5f7O2Q13Q1?!#NY$1Kf8!wC$!w@&D!w@%f0!w?/O4i2O1t!yj$Og01O_!x$$f7fCg01Q!#yk'!s;'f@!}x&!#|E&!#|]%!#z'-IO!#yY/!s7%3S5~eS60Q5~!#Eg+!#zU-:!s7'3S61eS62Q6!$ul,GO2S63O1S64!#Eg+63!wD$65Q2o!#D7&6!$mJ&;O2Q2qQ4Q!#EA/67Q3_!#D/&68!sR&<!sR%!#Dj%e!#Eu169Q2t!#D/&6:!#Eu+>!#Eu,eO2Q3d!#Eu,6;!$xZ%!s\$<!#Eu0!$dK%3f!#Eu06=Q2|!#y%&6>!#Eu0Y!#Eu%Y!#Eu06?Q32!#y,&6@!#z6/!#y3$!#E|-6AQ36!#yK&6B!#z3/B!s<&CfB!sV,DQ2c!s@+E!sP&C!s6&!#cR$!#z3+EO!#TD$>Q1Df>fF!y2$!#z0+H!sE%!#yN$H!#F3$6G!sX$!yd$BfJ!sX$J!w]&JO2S6HQ1DfK!sS&I!sf$!#y5&\!#Eq&6J!s>$!#z{$fN!sk$O!#FP+^!y=%K!s]&_!s]+L!#h+;!#9=2!#h1O!#V+:P!sH'g01RgS6M!sM;4j!$;wF!s+$!#gu,3R!yx+!%%h$Df2f3O!$&H1!#xO1TfLf;f<O!#:,$!#h&~!#h&~!#h&2!$?'$!#ge%O7O5Q4|!$2e$gQ5jQ5}!#42%5hO2!s:$xQ5|Q2!xl%!%2U/Q5kQ1S!#8k%F!#9d$6NQ5nQ5of8!#9Z/6O!#8T%6NQ6O!#8T0S6P!#9]/F!#9]$6Q!#9]$Q!#9X$HO1O1Q!#9S16R!s}'QQ6R!s}3SQ5uQ1Kf9!#89$5vf7!}-%O3O3S6T!%4c3!#8\%E!#<v%!#=c'H!#=c%S6U!%5-$!#8s&S6VO3S6WO2S6XQ1PO2S6YO3S6Z!yg-!%5K5Q6T!%5L0Q!sj%[O3S6\!sb4F!#g0&!%6Z%EO2!t~%6VO2O2S6]Q!#B;'26g01SKS6^Q1I!#a+$2S6!~6$!vl-I!vl8`Q1UQ1KQ6^Q6_Q6`!vo01f2O4!#PH%M!t>$Nf2Q!%=\?O!$7X'Q!#:|$!#:X$64Q65Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q6AQ6BQ6DQ!#6Z$!#6P2Q1!u}$!vs%!#U%$5o!ww&U!ww&!s'$O3!#6f+!s[&BQ4aQ6G!sd,Y!sd/Y!sd2JQ6HQ!#6^'6J!s],]!s]/]!s]2OQ6KQ!#6F;!#HZ<!#NyDg01Tf!s4$!#O%&!$oO%!zb$aO3Q6a!#vz'!#O4L5oQ55!u4&!#Hb&Q1^fcO1!#Hg;!#5Z~!#5Z{!x/,H!x/%6U!um&Q5!$?_$!|0$!|c/Q!|^%H!|^&b!|^2J!|^8c!|^-bQ6c!|^2!wh$K!~4&3fG!#47%!|k&!t-+f0!t%4f3!}+>!#A:%!}\,3!}\Kg01UIS6dQ6`f2O2g01UiS6e!u{&!s;$3S6fQ2JQ6fO1O2Q!sC,cf3O3S6g!sC$gO1!vX3I!vX&h!vX2K!vX8i!vX-hQ6i!vX24!vX/4!#As$!vX-6if4!v?O4!v?Ef!xy'!t&$3S6j!#v%2!ub-K!ub&kO1f0!u@-kf0!u?26!u?/6!#C\$l!uB/!$H+$!uAM6!uAAS6m!#7;,!#9L%!tn'1IfJ!u0&nf!s,$o!t{/S6pQ!#34,!u,%!t|26!t|H6mO2S6q!tV3!u{$5fIO2S6r!sz,5!wdCS6s!wK,1UQ5aO1S6tQ!t02MQ1{!#p8&!ul'!u8%6m!w]1!uR5!#d]+!vq6u!vS&v!uQ&!tD&Ng01VI!uG%!#H?%6r!|d$Wa!xZ%Q14!t3$7!#O0%JO!%Ee%Nf7!uk$S6w!tN$!u'41Lf9fMO2S6xQ6u!u49x!s/$!u++O2S6yO2S6z!sX$!{9$!w?,!sy$8fLO2S6{!st,!}J/|!xl26z!tD-!w/'!#RH'PO!#Qv+?!s7'3S6}eS6~Q6}!#RH+N!sP-A!s7'3S70eS71Q70!#RH+NO2S72O1S73!#RH+7!vR$S74Q2o!#NL&75Q3C!$X~,<fD!s?&6O2S77!#Qz/78Q3_!#Nv&79Q5Z!$Y`/E!s?&!#qP27;Q2t!s~+<!#RY+EQ!#RY'7:O2Q2<!sj+=!#Rc,7>Q1e!s@+?!%4L2F!s?&@O2Q1DQ7!#Q|$!#R9'7AQ2|!sK+BQ!%491G!s?&C!y{%7C!#Rw07DQ32!sK+E!#Rw/H!s<$!#Rw-7FQ36!s>&S7G!#Rw/I!s<$fI!sS,HQ2c!s=&S7I!sM&J!s6&J!xb$BQ!$$;$DQ1EO2S7!sv'!zG+EfYO2S7L!zG87M!sO&7LQ!{8$7N!zG/fC!#RL%G!t+&O!#Oa+OO2S7PQ1DfO!#S<$7Q!tI3If]O2S7R!tI9S!tI'R!tI&T!tI0!%1;&QO2S7UQ1DfR!t6&VQ!$OI-c!st%W!#S|%cO!#S|%7X!t]3MfaO2S7Y!t]9Z!t]'Y!t]&[!t]0V!t@,e!sW%\!t@&f!t@+]!#EvqxQ!#gA$3KO3S7^!#n#,!#te'!s/%KQ1uO3O3S7_!$FO-!#gkJ1KQ5a!v4/K!#Kb$!u~%`!#4I0!#FJ&LfSfgO2S7aO1S7b!t$$!$NV1P3H1!%6e$Pi2Q3H1!#Er$Q!#F:A!#G-k!#F`1A!s+$!$i`:!#F`=UQ6|O1g01Y9S7cQ6|Q!#6u$!#6Q$73Q74Q75Q78Q79Q7;Q7<Q7>Q7?Q7AQ7BQ7DQ7EQ7FQ7GQ7HQ!~#%!}u/7K!{8,7M!#4S%M!{T$O2!}:%!}0%7PQ7Q!sR-S!sR&S!sR'QQ7UQ!|/%7WQ7X!sR-Z!sR&Z!sR'VQ7\Q!zr<!$Wl4o!s+$p!s%'q!%[]%2!$X4,!$X'77d!$X'1!$W~%f1Q3vO4S7e!$X'b2]!$r_+S7f!#^_L!t?YwQ!%Ne'1>!%Ne'S7g!s}+!#_Y9!s}@!%@Q$7^!}r+!sS?7^!%7[/!#`U$!$Y}P4!$Y}%7hQ3RQ14f3!uD$S7i!#6],!~g$3!#5}-j!s3/k!yj&k!yj&!#a71!#a=3!#B}+gO2O1Q7afLfMfeO5S7!$JT:P!#3:71!#3:G1!#3:G1!#3:tO2O6!#D@/6{Q15!#9g0mQ1!#D235!#D,,!#3jt!#;U,7L!t^4n!s>$N!tS&!#3}5!se/R!se4o!s>$T!se'!#484!se/Y!se4p!s>$[!se'!#4K@!#<?_!#[/+uO3!#<J%q!#<J+7_!#<;$!#<1S!#`]$!uM0!uJ$`!xE+112=Q!#;q6!{O>!#;c~!#;ci7mO1Q7cQ7m!#;^~n!#3r%n!#;^Eo!sR&o!#;^Ep!sR&p!#;^J!#:n,!#:YD!#:+f!#9Ohq!#9OHq!#9Ob!#9F$!#9<7!~Q2r!w@&r!#94GQ!#8p~!#8p~!#8p<n0112N0002010!vv%N!s+$!$IO'Nf5f5O2S7sg01ZTS7tf5O1O6Q6ofBf!%nj$7u!$5s$6^Q6nO1S7vf5Q6pf5O4Q5BQ!s5&!%E#$KQ!#ac'L!#ac67wf0O6i2R1E!v#$Rf0O1Q2JQ6jO1!#:o%6oQ1!#]Q@!t60MO1O1S7x!t94yf6O2S7!#XH'!#]y?!#;\&S7{!tU'sQ7{Q!$Wu&Q7w!vG%|Q58Q5;Q5<f0Q7yf6f1O!$Nw57|!#ho%!$Nr-!#^v&7fKO2S7}!uG&6w!tq<S7~!#84$1KQ7}Q6vO2Q7~!#]M+!#Zb+!#Z8-=!s7'3S80eS81Q80!#Zb+LO!#[4/!s7%3S82eS83Q82!#Zb+LO2S84O1S85!|y'7Q84!v}$86Q2o!$'6&87Q3g!#Z$+6C!#Yv188Q3_!$'5&89Q44!#ZU/!#Zn%8!#ZU28;Q2t!#[n&8!#ZU,CQ!#ZU'8:O2Q6F!#ZK,8=Q1e!sz+>!#ZK%77!~j$6!#Z908?Q2|!#[_&8@!#Z9/7=O!#Z/$=!#Z/08AQ32!#[S&8!$,R-c!#['&8C!#Z2-8DQ36!sA+!#Z`,7CfG!sL,FQ2c!#[-&8!sw%<!#Zh&8H!x'$!$,8'!#vO/!yj$CfWO2S8I!#eb+C!#h,A8J!yq+8I!s/$!$`A%8KO2Q8JO2O3fA!#[E%E!#w4'!#Y+$MO2S8LQ1Df!#PV$S8!{I1Gf[O2S8N!t],G!t]CO!t],NQ!tR%O!tR$OQ!#[N$P!t8&P!#8I,^fa!zM%!%zj&aO!#X|%8R!t_0Kf_O2S8S!t_,K!t_CT!t_,S!t_&T!t_$TQ!#[U'd!t=+U!$0SV!#D}FMQ3y!%Dt%!#Z;61u!#Z;&8V!sP$!#E0G!#<A/!vF'!#Np$Q!#EB&8KO2S8Wf!#Z7,!#N#+!vd'Q!vdAQ1LfQfe!|M%!#z4~!#z4~!#z457z!$^^,6oQ!#;k&7vQ7w!#sM,nQ7w!#:5-O1S8Xf5!$Jx$!sS%8Xf5!#5-%5Q7wO3S8YQ56Q10f6g01[6S8ZQ8ZQ!#;%48[f0!#9k%0Q8[f6O3g01[UQ2Vf2f0!sJ%\i2S3He!%l6$S!v?$7Q2JQ8YO1eO5O6i2T3Hne!s@$Tf0O1i2U1si2V1ei2W1n!vf$12U01021112V1112W!su$U!$&0+IO!$&0,!$ar-!#4x$!#vm&F!#3i%]O1S8^Q6R!vJ,8]!$2621S8_f1!#vu$6]!&?I%eQ6Xg01\4f1fEQ6!%]`-6^g01]IS8`Q26Q!t,%8_!v3$^eS8aQ8]O1!$1@%6YO3!#{W&1HQ5l!tN%!uD$H!tZ63S8b!s_71Mg01`@S8cQ1NQ15!#N[,!$59'!ww,dQ!$5t'!s2$!t13eQ1MQ!sq,5O2Q8bQ8]!|c1!s41!td9!sl'JQ1SO2Q6P!s:1JO2Q6SQ6Q!t$J6Z!y7%!$z%,1R!#W$,T!$4Y&T!$4Y+8f!#3c+!xo+!$_[-8gO1!$99%9!xe1h!y,-gQ8h!y,1f2O4f0!#Wo+dQ6O!tz%!$$q'Of1O3S8i!{P$iO!sC08hf!w3$j!sC$jO!$%63!%3T,S8k!tr+:!tr1l!tr-kQ8l!tr2!$+`&T!$+]58l!$+DF!$$X,!sW$3S8m!$$X%4!vx6J!u+/n!$$]08n!$$]35!tn+!#}]$8o!tq/f0f5!tpG!wI&!$$+4I!t\/pf4O2S8q!v_1r!u;+!#I^$!tP/7s!tJCS8s!tM3T!$,6$S8!%$W'0Q6tQ!sO2!$#B68!$%t/!s8&6vO!#~^-a\!$-=&4Q15Q8tO2g01c4!#~t+8o!#b_+I!#~^%!|1/!$+c$8u!v9/v!u{21T!#J=$Q6y!v~-!#I9$!#Hm$85Q86Q87Q88Q89Q8;Q8<Q8=Q8>Q8?Q8@Q8AQ8BQ8DQ8EQ8FQ!#Dz$!#Dp4QO2S8w!u}'!tH$!#Ds%x!to/y!v+$x!t^&!#D?-!sg$zQ1BQ8LQ!#D-/T!#D-&!$$,,S8|!sp${!sp'OQ7PQ!#CS$8QQ!#C5/T!#C5&}!sf/~!sf$}!sf'TQ7WQ!#BU;!#`QY!$^#$7_!#`,Q5aQ7`!#tl-T!#A+$S90!$<=;!#_v~!#_v~Q8v!#_v$8v!zVr8w!#IP+8yO2Q1DQ8y!#^v&!z8$!z-0!sR+|!sR&|!sR'!yr5!sR+~!sR&~!sR'!y^A!#_v~!#_v~!$s2'!{VD!#_vs7j!w%%7j!#qmSeO2O1Q90fKfLfc!%hE&!zK-!|I~!|I~!|I$O2!#G;%!#_d,4f4O2Q7tf4O1O6Q8qf@f4f3O2S91!#_\'8pO1S92f4Q8rf4!#_\$!s5&!%%d$nQ5of;!#<K/93!#HR$!#_J-8m!#_J'8qQ!#<j<1!$U-&<!sy14f5O2S95!#>TJS9!#tR&8tQ96!#_2+93f4O2S97!#_2-94f5!#_2897!#_278u!u/$u!#=>/!#^O+MO!#]}+<!s7'3S98eQ9!$:Z'6fK!sM->!s7'3S99eQ99!#^I+KO2S9:O!%lC,9:!#=v$o!$c/%Q3?!%_~,\!{\1Q3_!#^j%!#^g0E!sM22t!$c3&!#^&'BQ!#^&'6EO2Q6CO!#^&'Q1e!#^]%!$9I/6F!}7%6F!#^+/Q2|!#^U%!#]~06!#@L$76!#]~/Q32!#^W%!#]G,:Q!%l40E!sG3@fF!sF+8C!s9$!s+$!%'h,1Q!w7'Q1TfBfVO2S9;Q1KQ9;Q8KO2O3f@Q!%'Y&!sT%!#\e&L!uO$fLQ21!sk/FfZO2S9<!sk$<!sk'N!s[&NO2!#qu/1^f`!xd%D!s2&!va&!su'Jf^O2S9=!su$=!su'S!se,b!se$7X!$UFuQ8VO!$T{R8W!#?a0PfdO2!$Tu~!$Tu~!$Tu995!#VS,8qQ!#5v&92Q93!#LW,pQ9!#Mq,!#4g$>f4!#Yg$!sS%9>f!#Y'%f4Q93O3S9?!#Yg%5Q5ng01dL!#5R2@!#Y`,9@f5O3Q8\!t\$!#YI,9?!#YI%!s9$Tf0O1!#Y3?!su%!#83%dO1S9AQ6O!uC-!#Uy31S9Bf1O4Q8fO3eQ6[g01dk!#XX6Q!#XS$!sx%9BO3Q8a!t3$!#XN&[!#V//8e!s<7!#V1+!#8@&!tX'Q!#WQ/!#8^'!#WV%d!#VTD!t7;S!#WV5S!#WV+N!t$J6\!#WV/O4Q2gQ5zQ5{Q1zQ1MQ5y!$ii$1G!t4$IQ5wg01f@S9CO2!${H$9CO2S9D!&jO%!ty%!#7O%g01g[S9EQ5wO1Q9E!%>A%9F!sQ&2:g01i;S9G!sH&G!sH'H!sH/j[S9I!sH&I!sH'J!t=+g01l8S9K!sH&K!sH'L!sH/mXS9M!sH&M!sH'N!t4/o8S9O!sH&O!sH'P!sj-20VS9Q!sH&Q!sH'R!sH/25S9S!sH&S!sH'T!sH/3US9U!sH&!&%x&9VQ1Gg0255S9Wg026RS9X!sJ&X!sJ'YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2Q1zQ8cQ9D!x&%9FQ9a!#=a&!#<1&!wS&!sG%HQ9`Q1zQ2:!wI'!s>%JQ9_!s>'I!s>-LQ9^!sw&!w5&!s>%NQ9]!s>'M!s>-PQ9\!sn'O!s>-RQ9!&>4&!vo&!s>%TQ9Z!s>'S!s>-VQ9Y!s>'!&,f'zQ9W!vF'2O4!s$=i2X4HtokpB212Xi2Y6Hagree!s6$Yi2Z3Hr!s3%Zi2[5Hhig!&wK$[i2\4Hlow!s4$\i2]3sb'!s3$]i2^2!&h|%^i2_2!&i@%_!xb$?Q1@Q!'%Z+27m!s1%!#}3&!&s=%!x'$bf=O2S9c!$sI/<!$sI$9d!#EA$Q1Uf?!#3f-O1S9e!sq$HQ9dQ9e!#5]/!%-&0<!$sK$9f!sV$!#~V&>!$#f69g!sz'fQ9g!sz3uQ9bQ5vQ!&u3-!u>$!uE&^!tu&O!&th$!s>+!#5k'1^Q27!uB'!&u:,!sP'!&u2&>O1O3f<!#GS$O3O4S9hO3S9iO1Q15Q16Q9iO1S9j!$tT%;!$tT2>!v|&!t_'2!%2d/9kO!%2d,9jQ9!'+N+9kQ9iO!'+N+Q!'+I'9hO3Q9cO3Q1df<!sL$!s$'S9leQ9le!xj5Q1Wf?f>f=f<O4S9mO3S9n!u<,nO1S9oQ!t_2o!t_3n!t_9m!t_1n!t_,ei2`4Hu1!#>O$`i2a3Hu!&9J$ai2b3Hd!$O>$bi2c3HfD!s3$ci2d3HfL!s3$d!$0wA7i2e4Hbuf!s4$ei2f4Hlen!s4$fi2g3Hs!s3%gi2h4toks!s4$hi2i2t!s2%ii2j7sym_end!s7$ji2k7length!t3%ki2l8distanc!#:N$lo").
Qed.

(** ** 6. The two lazy-loop predicates (design doc C3 and M) *)

(** [ins_h] is synchronised with [strstart] whenever the loop is entitled to
    use it: the pending-insert counter is drained and three bytes of
    lookahead exist.  Everywhere else the loop never reads it. *)
Definition SyncOK (g : DeflGeom) (l : LSt) : Prop :=
  ls_insert l = 0 -> MIN_MATCH <= ls_lookahead l ->
  update_hash g (ls_insh l) (ls_window l (ls_strstart l + 2))
  = h3 g (ls_window l) (ls_strstart l).

(** The deferred lazy candidate, in INPUT coordinates so that a window slide
    (which moves [matchstart] and [strstart] together, SwWin's [StepPres])
    preserves it verbatim.  [done] is [zs_done] — the consumed input. *)
Definition MatchCand (g : DeflGeom) (slid : Z) (l : LSt) (done : list Z)
  : Prop :=
  MIN_MATCH <= ls_matchlen l ->
  ls_matchavail l = 1
  /\ 0 <= slid + ls_matchstart l
  /\ 1 <= ls_strstart l - 1 - ls_matchstart l <= dg_max_dist g
  /\ ls_matchlen l <= MAX_MATCH
  /\ ls_matchlen l <= ls_lookahead l + 1
  /\ (forall k, 0 <= k < ls_matchlen l ->
        nth (Z.to_nat (slid + ls_matchstart l + k)) done 0
        = nth (Z.to_nat (slid + (ls_strstart l - 1) + k)) done 0).

Print Assumptions tr_tally_lit_step.
Print Assumptions tr_tally_dist_step.
Print Assumptions h3_roll.

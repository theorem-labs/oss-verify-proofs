(** * ZReproG6G — G6 bound-fit, part G: the dispatch-site counters.

    OWNER: g6-bound (zlib z-repro campaign, 2026-08-20).

    [dispatch_counters]: at [tr_flush_block]'s huffman dispatch state
    [snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts)))], with the
    walk-supplied snapshot facts (zeroed counters, fresh BL freqs,
    [FreqInv], blcount support), the counters are PLAIN-Z values OL/SL
    (no u64 wrap), and OL + 6 dominates everything the dynamic arm emits
    (per-symbol data bits + EOB + the 5+5+4+3*(mbi+1) header + both
    RLE-coded length streams in part D's [hid_zcount] vocabulary), while
    SL dominates the static arm's data bits EXACTLY.

    Assembly: three [build_tree_counters] applications (parts E/F), the
    [scan_tree_counts_gen] two-scan count law (ScanBase), and frame
    lemmas along [build_bl_tree]'s pipeline.  Per ScanBase's fuel-
    conversion warning, [send_tree_items] spellings are kept syntactically
    identical throughout — equalities are rewritten INTO positions, never
    resolved by conversion.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin BtCensus1 BtCensus2
  BtCensus3 BtCensus4 BtCensus5 BtAccount BtAccount2 BtItem6b BtExports
  BtSized BtTerm BtBlSide BuildTree CbEmit ClStream SendItems SendGo
  SendGoWf ScanCount ScanBase HuffCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZReproL0 SwTally
  G3DynB ZReproG6A ZReproG6C ZReproG6D ZReproG6E ZReproG6F ZReproG6M.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6G () := KReplay.lz_vm "#%$AI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees3TSt00I47Corelib4Init9Datatypes4list00!tIzok!tI45Logic2eq!s@/7Numbers7BinNums1Z00C!taw9ts_optlenK!tK?1!tKx:ts_statlen!v39or00C56Stdlib6ZArith6BinInt1Z2lt!u&@2!sD=8positive01!sKG3!ut|blcountC8!t-b7SwTally7FreqInv!u#x4cEnc!wU>e!sB<6of_natC!}';6length!xs83and00!wmG2!ulx6t_freq!t&x8ts_trees!t+x5TK_BL!t%yt_len!y|yTK_L!t$|D!t$x7L_CODES!{g<3add!~Cmcount_L!#:b<bool!#68=3eqb!#9DxEND_BLOCK!w,yD!w,&!vhrD!#=%9x00!#4a;3snd!u[x=build_bl!~x$!#9px!t1%!t-$!y:<pow!us=fst!#;Z{maxcode!xSd9ZReproG6D5LenB!|=-5Lists7ListDef6Forall00!t@mG=tok_widths_ok!t#mC9toks_cost!x$=mul!wcsBtWin4wsum!t$r9ScanCount:hid_z!#AE$!t2rHuffCover:items_sym!#<`r6SendGo?sen!|g%_!t9$!|3x<extra_blbitsK!}Z<nat!#G&-!sE7!#IMx<static_l!#4o{!t0'd!t0|8sd_elemsC!#8i68eq_ind_r!#:$k>!#=j%_nonneg!s~ule_len!#3;24Znat5Nat2Z9is!tK&!yJ<!#Rz$2I4!sk&9micromega:ZM!s1';!t$%!u'$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@2!sD@1I!sD?!v`75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#E&<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!yLF3Op203K!uOA!xm=6option!t78!tZ2!utG5!smE3!wj<8B!sm&!sH6!{?-CZ!sT$Checker_soundK!#Fa8q!{_?bool01!t:A=!t:0C!{1<4find!wrI5!#5TrD!#6TyD!#6T&!#I~wsd_max_!#Xi$!yLE!yoF4!#Db<sub!#cyw4Tree!#eE=!|l'0!#=\{stree!~<D1!#=~77f_equalK!v9}!#Bar4Base5zli!#N`yA!#Cc-_cod!#B^x@!t50len!wf86!#Bf$!#NwmF!tF3_rang!#QCmG=xbits_L!t#&!#LYqBtAccount5!t5$!#4H{!#KI%as!#HM}xtra!w?mFC!#XD+_!vA$er!v>y3u64!#nX?3!#jG<to_nat!z,n@!ul-shape!|W83no!#VO<>pow_po!#J=&!#^k74True!#bQ=:pow!#J}'!#A[C7!#>gH1!tY85False!#9Hs8BtBlSideE!vp-!s'$other!#6k~!#RF$!#6k~!#6k$d!#6k'!#6Otd!#6O~its_D!t#&!#8v:sym!#3Sm;g6_u64_ide!#^Qr!#_S$8wsum_ex!#=\x9scan!z|$!#OW<prod!#Bv{et!#iU|8bbl_sca!#>r23Nat3ad!#k}x8B!#rb%K!voA!$&$yset!$'N%!#5MzH!#5M,!#ki%!#5Pw!t?+>!y;'!t5&!#38mg6_mc_set!zBv9BuildTree=!u7+sam!#5Hn?g6_tr_set!xa&!t%q!v9%!t%sM7RBudget!#>>E3!tEnB!#5A'!#C|$s_r!t+yb!uT$_r!#_s';setoid_ring<Ring_polynom!#T=%!#_r+!sP/:!#Ap$Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL3!sPL4K!#DT<!u?9!sl0>mk_monpol_li!#uB>opp!sC<7quotrem!wWE3Mon00!sNFPol!w}:!sN2eq!sLE:norm!wx%!#53qb!#53'!wM83and01!tBn:hid!#_J&!wT;8le_trans!ubohid!#_j%!$8M4!#uB1!$Bqr8ClStream6CLItem!#~~oE!#y>1!#4i$!#L]2Peano2le!#lD7;ZifyClasses7rew_iff!sMB5mkrel!#s&=6inj_l!#:inA!#}$+!x4&!t'n>!#J8$BL!#J9=9False!#\4q=g6_ol!#?G'!t#qsl!#@Hy!#BX'=!#Gg&_spec!#Hryl_ord!#:DM7!#3`;9mod_small!#V5C!#xg%5!sOK7!#PAm<!#PA%shif!#O<r:!#a-'29ol_!#DEw!z6%!$OS&!v^I4!#nS=3Pol!#9|oBg6!zt%len_brid!#VenC6cost_L!#4Mng6_costL_vocab!tztD!tzvD!tz&!$93<ax!#9\A9and_morph!sOB6eq!#:S$!#7]58iff_refl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#<-Dapp!so?@!$R#$_!#fe$_eq!#Ae<max!#6}$!}|qcostB!z0u9wsum_plus!$#O9x!$'SF7!#jU=N!$TNs!#;6'?!#O'+guard!t6{C!t6,len!#W}%!#ly;eq_dec!#Cz16Specif7sum!$Nc%!#WdrtExports!#i]-len!#IU&!#Jn7!#E1-!$GC$4List2I!#_i,7!~]'Morphisms5flip2!sH-Program6Basics4impl!sf?Iiff_flip_impl_subrelation!t[7=!$Hu$_f!s,$!#@cw7tok_enc!u'?Diff!t~4!$#Fw3Tok!#<Ne6G3DynB!$>G'in_lit!u$}!$_lsChunk9MIN_MATCH!t,zAX!t,y!v7$;!#M1$!#r`|8LITERALS!t+x6d!u0w6CbEmit;lcode!$&+w!t0&4znth!t%r;DeflateSpec!xL'!$&+u!t5/<!t5&!$&6$!vHx>DcodeRange_!#6ct!uC/9dist!vP~!vP$:!t3$!$,^h!#6E%@!#6E,match!t#rD!t#,!#Hq;leb!$C:A!$opx;!$2S$lbit!#a;nAg6!#^]$L_to!$pz$!t'vD!t'uCA!$_s'_regroup".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Setter and pipeline frames (all conversion-level).
   ========================================================================== *)

Lemma g6_ol_settree : forall k t s, ts_optlen (set_tree k t s) = ts_optlen s.
Proof. reflexivity. Qed.
Lemma g6_sl_settree : forall k t s, ts_statlen (set_tree k t s) = ts_statlen s.
Proof. reflexivity. Qed.
Lemma g6_bc_settree : forall k t s j,
  ts_blcount (set_tree k t s) j = ts_blcount s j.
Proof. reflexivity. Qed.
Lemma g6_mc_settree : forall k t s j,
  ts_maxcode (set_tree k t s) j = ts_maxcode s j.
Proof. reflexivity. Qed.
Lemma g6_sl_setoptlen : forall v s, ts_statlen (set_optlen v s) = ts_statlen s.
Proof. reflexivity. Qed.
Lemma g6_tr_setoptlen : forall v s j, ts_trees (set_optlen v s) j = ts_trees s j.
Proof. reflexivity. Qed.
Lemma g6_mc_setoptlen : forall v s j,
  ts_maxcode (set_optlen v s) j = ts_maxcode s j.
Proof. reflexivity. Qed.

(* ==========================================================================
   2.  Item-stream size bounds.
   ========================================================================== *)

Lemma send_items_count : forall f t maxc n prevlen nextlen count maxcnt mincnt,
  mincnt <= 4 ->
  (length (send_items f t maxc n prevlen nextlen count maxcnt mincnt)
   <= 3 * f)%nat.
Proof.
  induction f as [|f IH];
    intros t maxc n prevlen nextlen count maxcnt mincnt Hmn;
    cbn [send_items].
  - cbn [length]. lia.
  - destruct (Z.ltb maxc n); [cbn [length]; lia|].
    destruct ((Z.ltb (count + 1) maxcnt)
              && (Z.eqb nextlen (t_len t (n + 1)))).
    + pose proof (IH t maxc (n + 1) prevlen (t_len t (n + 1))
                    (count + 1) maxcnt mincnt Hmn). lia.
    + rewrite length_app.
      match goal with
      | |- (length ?ITEMS + _ <= _)%nat =>
          assert (Hit : (length ITEMS <= 3)%nat)
      end.
      { destruct (Z.ltb_spec (count + 1) mincnt) as [Hlt|Hge].
        - rewrite repeat_length. lia.
        - destruct (negb (Z.eqb nextlen 0)).
          + destruct (negb (Z.eqb nextlen prevlen)); cbn [length]; lia.
          + destruct (Z.leb (count + 1) 10); cbn [length]; lia. }
      match goal with
      | |- (_ + length (send_items f t maxc (n + 1) ?PL ?NL ?C ?MC ?MN) <= _)%nat =>
          assert (Hrec : (length (send_items f t maxc (n + 1) PL NL C MC MN)
                          <= 3 * f)%nat)
            by (apply IH;
                destruct (Z.eqb (t_len t (n + 1)) 0);
                [lia|destruct (Z.eqb nextlen (t_len t (n + 1))); lia])
      end.
      lia.
Qed.

Lemma send_tree_items_count : forall t maxc,
  (length (send_tree_items t maxc) <= 867)%nat.
Proof.
  intros t maxc. unfold send_tree_items. cbv zeta.
  assert (Hmn : (if Z.eqb (t_len t 0) 0 then 3 else 4) <= 4)
    by (destruct (Z.eqb (t_len t 0) 0); lia).
  pose proof (send_items_count (Z.to_nat L_CODES + 3) t maxc 0 (-1)
                (t_len t 0) 0
                (if Z.eqb (t_len t 0) 0 then 138 else 7)
                (if Z.eqb (t_len t 0) 0 then 3 else 4) Hmn) as H.
  change (Z.to_nat L_CODES + 3)%nat with 289%nat in H |- *. lia.
Qed.

Lemma items_syms_length : forall items,
  length (items_syms items) = length items.
Proof.
  induction items as [|it tl IH]; [reflexivity|].
  cbn [items_syms flat_map length].
  destruct it; cbn [item_syms length]; rewrite <- IH; reflexivity.
Qed.

Lemma hid_le_length : forall s l, hid_zcount s l <= Z.of_nat (length l).
Proof.
  intros s l. unfold hid_zcount.
  pose proof (count_occ_bound Z.eq_dec s l). lia.
Qed.

Lemma hid_nonneg : forall s l, 0 <= hid_zcount s l.
Proof. intros s l. unfold hid_zcount. lia. Qed.

(* ==========================================================================
   3.  xbits and static-table ranges, per tree kind.
   ========================================================================== *)

Lemma xbits_L_range : forall v, 0 <= v < 286 ->
  0 <= xbits (sd_extra_base TK_L) (sd_extra TK_L) v <= 16.
Proof.
  intros v Hv.
  change (sd_extra_base TK_L) with (LITERALS + 1).
  change (sd_extra TK_L) with extra_lbits.
  unfold xbits.
  destruct (Z.leb_spec (LITERALS + 1) v) as [H|H]; [|lia].
  apply extra_lbits_range. unfold LITERALS in *. lia.
Qed.

Lemma xbits_D_range : forall v, 0 <= v < 30 ->
  0 <= xbits (sd_extra_base TK_D) (sd_extra TK_D) v <= 16.
Proof.
  intros v Hv.
  change (sd_extra_base TK_D) with 0.
  change (sd_extra TK_D) with extra_dbits.
  unfold xbits.
  destruct (Z.leb_spec 0 v) as [H|H]; [|lia].
  replace (v - 0) with v by ring.
  apply extra_dbits_range. lia.
Qed.

Lemma xbits_BL_range : forall v, 0 <= v < 19 ->
  0 <= xbits (sd_extra_base TK_BL) (sd_extra TK_BL) v <= 16.
Proof.
  intros v Hv.
  change (sd_extra_base TK_BL) with 0.
  change (sd_extra TK_BL) with extra_blbits.
  unfold xbits.
  destruct (Z.leb_spec 0 v) as [H|H]; [|lia].
  replace (v - 0) with v by ring.
  apply extra_blbits_range. lia.
Qed.

Definition g6_stl_at (v : Z) : bool :=
  (0 <=? t_len static_ltree v) && (t_len static_ltree v <=? 16).

Lemma g6_stl_all : forallb g6_stl_at (zseq 286 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma static_ltree_len_range : forall v, 0 <= v < 286 ->
  0 <= t_len static_ltree v <= 16.
Proof.
  intros v Hv.
  pose proof (forallb_zseq' g6_stl_at 286 286 v
                ltac:(vm_compute; reflexivity) g6_stl_all Hv) as H.
  unfold g6_stl_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition g6_std_at (v : Z) : bool :=
  (0 <=? t_len static_dtree v) && (t_len static_dtree v <=? 16).

Lemma g6_std_all : forallb g6_std_at (zseq 30 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma static_dtree_len_range : forall v, 0 <= v < 30 ->
  0 <= t_len static_dtree v <= 16.
Proof.
  intros v Hv.
  pose proof (forallb_zseq' g6_std_at 30 30 v
                ltac:(vm_compute; reflexivity) g6_std_all Hv) as H.
  unfold g6_std_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(* ==========================================================================
   4.  The shape wrapper: maxcode range, output lens, blcount support.
   ========================================================================== *)

Lemma build_tree_shape : forall k s,
  3 <= sd_elems k <= 286 ->
  1 <= sd_max_length k <= 15 ->
  4 * (sd_elems k - 1) < 2 ^ sd_max_length k ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  0 <= ts_maxcode (build_tree k s) k < sd_elems k
  /\ (forall x, 0 <= x < sd_elems k ->
      0 <= t_len (ts_trees (build_tree k s) k) x <= sd_max_length k)
  /\ (forall b, b < 0 \/ 15 < b -> ts_blcount (build_tree k s) b = 0)
  /\ (forall v, 0 <= v < sd_elems k -> t_freq (ts_trees s k) v <> 0 ->
      v <= ts_maxcode (build_tree k s) k).
Proof.
  intros k s Hel HM HK4 Hbl0.
  assert (HLC : L_CODES = 286) by reflexivity.
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems k) (ts_trees s k)
              (ts_heap s) (ts_depth s) 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  destruct (bt_init_census_call (Z.to_nat L_CODES + 2) (sd_elems k)
              (ts_trees s k) (ts_heap s) (ts_depth s) t0 hp0 dep0 hlen0 maxc0
              E0
              ltac:(change (Z.of_nat (Z.to_nat L_CODES + 2)) with 288; lia)
              ltac:(lia)) as [Hout0 Hfr0].
  destruct (bt_force2 3%nat (sd_stree k) t0 hp0 dep0 hlen0 maxc0
              (ts_optlen s) (ts_statlen s))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  assert (Hsz : 2 <= hlen1 <= L_CODES)
    by (eapply bt_sized; try eassumption; lia).
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems k |}) as [stf|] eqn:Eloop.
  2:{ exfalso.
      eapply (bt_loop_terminates (Z.to_nat HEAP_SIZE)); [| | exact Eloop].
      - cbn [b_hlen]. lia.
      - cbn [b_hlen].
        rewrite Z2Nat.id by (unfold HEAP_SIZE, L_CODES; lia).
        unfold HEAP_SIZE, L_CODES in *. lia. }
  destruct (build_tree_parked k s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1
              (bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1 (hlen1 / 2))
              stf ltac:(lia) E0 E2 eq_refl Eloop)
    as [Hpk [Hout1 [Hsz' [Hcen Hfrt0]]]].
  assert (Hh1e : hlen1 <= sd_elems k).
  { rewrite (io_total _ _ _ _ _ Hout1). apply live_total_le. lia. }
  assert (HK : 4 * (hlen1 - 1) < 2 ^ sd_max_length k) by lia.
  destruct (BtItem6b.build_tree_out k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1
              hlen1 maxc1 ol1 sl1 stf ltac:(lia) HM HK Hbl0 E0 E2 Eloop)
    as (Hmc' & _ & _ & _ & _ & _ & Hlen7).
  destruct (bt_force2_full (sd_stree k) (sd_elems k) t0 hp0 dep0 hlen0 maxc0
              (ts_optlen s) (ts_statlen s) t1 hp1 dep1 hlen1 maxc1 ol1 sl1
              E2 ltac:(lia) Hout0) as [Hmcmono Hcases].
  assert (Hmc1nn : 0 <= maxc1).
  { destruct Hcases as
      [(Hh2 & _ & Emc & _)
      |[(v1 & _ & _ & _ & Hv1m & _ & _ & _)
       |(_ & _ & _ & _ & Emc1 & _ & _)]]; try lia.
    (* hlen0 >= 2: two live entry symbols force maxc0 >= 0 *)
    destruct (Z_le_gt_dec 0 maxc0) as [H|H]; [lia|].
    exfalso.
    assert (Hm1 : maxc0 = -1)
      by (pose proof (io_maxc _ _ _ _ _ Hout0); lia).
    pose proof (io_total _ _ _ _ _ Hout0) as Htot.
    rewrite Hm1 in Htot.
    unfold live_total in Htot.
    rewrite (wsum_ext (fun x => ind (live_b t0 (-1) x)) (fun _ => 0)
               0 (Z.to_nat (sd_elems k))) in Htot
      by (intros i _; rewrite live_b_m1; reflexivity).
    rewrite (g6_wsum_const 0 0 (Z.to_nat (sd_elems k))) in Htot.
    lia. }
  pose proof (bp_maxc _ _ _ _ _ _ _ Hpk) as Hbmc.
  split; [rewrite Hmc'; lia|].
  split; [exact Hlen7|].
  split.
  { intros b Hb.
    apply (build_tree_blc0 k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1
             maxc1 ol1 sl1 stf ltac:(lia) HM HK Hbl0 E0 E2 Eloop).
    lia. }
  intros v Hv Hnz.
  rewrite Hmc'.
  destruct (Z_le_gt_dec v maxc0) as [H|H]; [lia|].
  exfalso. apply Hnz. rewrite <- (Hfr0 v).
  apply (io_gapz _ _ _ _ _ Hout0). lia.
Qed.

(* ==========================================================================
   5.  Count-to-frequency and vocabulary bridges.
   ========================================================================== *)

Lemma g6_countL_to_freq : forall ts toks (C : Z -> Z),
  (forall i, 0 <= i < L_CODES ->
   t_freq (ts_trees ts TK_L) i
   = count_L i toks + (if Z.eqb i END_BLOCK then 1 else 0)) ->
  wsum (fun i => t_freq (ts_trees ts TK_L) i * C i) 0 (Z.to_nat L_CODES)
  = wsum (fun i => count_L i toks * C i) 0 (Z.to_nat L_CODES) + C 256.
Proof.
  intros ts toks C HFL.
  rewrite (wsum_ext (fun i => t_freq (ts_trees ts TK_L) i * C i)
             (fun i => count_L i toks * C i
                       + (if Z.eqb 256 i then 1 else 0) * C i)
             0 (Z.to_nat L_CODES)).
  2:{ intros i Hi.
      change (Z.of_nat (Z.to_nat L_CODES)) with 286 in Hi.
      rewrite (HFL i) by (unfold L_CODES; lia).
      destruct (Z.eqb_spec i 256) as [->|Ne].
      - replace (Z.eqb 256 END_BLOCK) with true by reflexivity.
        replace (Z.eqb 256 256) with true by reflexivity.
        ring.
      - replace (Z.eqb i END_BLOCK) with false
          by (symmetry; apply Z.eqb_neq; unfold END_BLOCK; lia).
        replace (Z.eqb 256 i) with false
          by (symmetry; apply Z.eqb_neq; lia).
        ring. }
  rewrite wsum_plus.
  rewrite (wsum_delta C 256 0 (Z.to_nat L_CODES))
    by (change (Z.of_nat (Z.to_nat L_CODES)) with 286; lia).
  reflexivity.
Qed.

Lemma g6_countD_to_freq : forall ts toks (C : Z -> Z),
  (forall i, 0 <= i < D_CODES ->
   t_freq (ts_trees ts TK_D) i = count_D i toks) ->
  wsum (fun i => t_freq (ts_trees ts TK_D) i * C i) 0 (Z.to_nat D_CODES)
  = wsum (fun i => count_D i toks * C i) 0 (Z.to_nat D_CODES).
Proof.
  intros ts toks C HFD.
  apply wsum_ext. intros i Hi.
  change (Z.of_nat (Z.to_nat D_CODES)) with 30 in Hi.
  rewrite HFD by (unfold D_CODES; lia). reflexivity.
Qed.

(** Bridging the scanned (guarded) tree's lengths back to the built tree:
    the sentinel at [mc + 1] sits under a zero frequency. *)
Lemma g6_scan_len_bridge : forall (frq : Z -> Z) t mc bl (xb : Z -> Z) n,
  (forall i, 0 <= i < Z.of_nat n -> frq i <> 0 -> i <> mc + 1) ->
  wsum (fun i => frq i * (t_len (fst (scan_tree t mc bl)) i + xb i)) 0 n
  = wsum (fun i => frq i * (t_len t i + xb i)) 0 n.
Proof.
  intros frq t mc bl xb n H.
  apply wsum_ext. intros i Hi.
  destruct (Z.eq_dec (frq i) 0) as [->|Ne]; [ring|].
  rewrite scan_tree_len_other by (apply H; [lia | exact Ne]).
  reflexivity.
Qed.

Lemma g6_costL_vocab : forall lt i,
  cost_L lt i = t_len lt i + xbits (sd_extra_base TK_L) (sd_extra TK_L) i.
Proof.
  intros lt i. unfold cost_L.
  change (sd_extra_base TK_L) with (LITERALS + 1).
  change (sd_extra TK_L) with extra_lbits.
  unfold xbits. reflexivity.
Qed.

Lemma g6_costD_vocab : forall dt i, 0 <= i ->
  cost_D dt i = t_len dt i + xbits (sd_extra_base TK_D) (sd_extra TK_D) i.
Proof.
  intros dt i Hi. unfold cost_D.
  change (sd_extra_base TK_D) with 0.
  change (sd_extra TK_D) with extra_dbits.
  unfold xbits.
  replace (Z.leb 0 i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i - 0) with i by ring.
  reflexivity.
Qed.

Lemma g6_costBL_vocab : forall bl i, 0 <= i ->
  t_len bl i + extra_blbits i
  = t_len bl i + xbits (sd_extra_base TK_BL) (sd_extra TK_BL) i.
Proof.
  intros bl i Hi.
  change (sd_extra_base TK_BL) with 0.
  change (sd_extra TK_BL) with extra_blbits.
  unfold xbits.
  replace (Z.leb 0 i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i - 0) with i by ring.
  reflexivity.
Qed.

(** Per-token code-length windows at a pair of trees — the width premise
    the dynamic arm's length walk consumes (the guarded tree breaks a
    blanket [LenB], but every TALLIED code index sits at or below the
    maxcode, where the guard is invisible). *)
Definition tok_widths_ok (lt dt : Tree) (t : Tok) : Prop :=
  match t with
  | TLit b => 0 <= t_len lt b <= 15
  | TMatch len dist =>
      0 <= t_len lt (length_code (len - 3) + LITERALS + 1) <= 15
      /\ 0 <= t_len dt (d_code (dist - 1)) <= 15
  end.

(* ==========================================================================
   6.  The dispatch-site counters.
   ========================================================================== *)

Theorem dispatch_counters : forall ts toks,
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  exists OL SL,
    ts_optlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
      = OL
    /\ ts_statlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
       = SL
    /\ 11 <= OL <= 2 ^ 40
    /\ 0 <= SL <= 2 ^ 40
    /\ 2 <= fst (build_bl_tree (build_tree TK_D (build_tree TK_L ts))) <= 18
    /\ 0 <= ts_maxcode
              (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
              TK_L <= 285
    /\ 0 <= ts_maxcode
              (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
              TK_D <= 285
    /\ t_len (ts_trees
                (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                TK_L)
             (ts_maxcode
                (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                TK_L + 1) = 65535
    /\ t_len (ts_trees
                (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                TK_D)
             (ts_maxcode
                (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                TK_D + 1) = 65535
    /\ (forall i, 0 <= i <= ts_maxcode
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_L ->
        0 <= t_len (ts_trees
                      (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                      TK_L) i <= 15)
    /\ (forall i, 0 <= i <= ts_maxcode
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_D ->
        0 <= t_len (ts_trees
                      (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                      TK_D) i <= 15)
    /\ (forall i, 0 <= t_len (ts_trees
                      (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                      TK_L) i)
    /\ (forall i, 0 <= t_len (ts_trees
                      (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                      TK_D) i)
    /\ LenBL (ts_trees
                (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                TK_BL)
    /\ Forall (tok_widths_ok
                 (ts_trees
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_L)
                 (ts_trees
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_D)) toks
    /\ 0 <= t_len (ts_trees
                     (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                     TK_L) END_BLOCK <= 15
    /\ toks_cost (ts_trees
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_L)
                 (ts_trees
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_D) toks
         + t_len (ts_trees
                    (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                    TK_L) END_BLOCK
         + (14 + 3 * (fst (build_bl_tree (build_tree TK_D (build_tree TK_L ts)))
                      + 1))
         + wsum (fun sy =>
             hid_zcount sy
               (items_syms
                  (send_tree_items
                     (ts_trees
                        (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                        TK_L)
                     (ts_maxcode
                        (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                        TK_L)))
             * (t_len (ts_trees
                         (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                         TK_BL) sy + extra_blbits sy)) 0 19
         + wsum (fun sy =>
             hid_zcount sy
               (items_syms
                  (send_tree_items
                     (ts_trees
                        (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                        TK_D)
                     (ts_maxcode
                        (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                        TK_D)))
             * (t_len (ts_trees
                         (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
                         TK_BL) sy + extra_blbits sy)) 0 19
       <= OL + 6
    /\ toks_cost static_ltree static_dtree toks
         + t_len static_ltree END_BLOCK
       <= SL
    /\ SL <= toks_cost static_ltree static_dtree toks
            + t_len static_ltree END_BLOCK + 64.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproG6G ()) [] "#Ad|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp'2p'3p'4p'5g0000S10g001KS11g001kS12O1g003FS13g003`S14g004>S15f1!sB$5]S16O3Q13Q!sB$6;S17f2O1Q!s=%4g007[S18g0085S19f0Q16O2Q19g008QS1:g008oS1;Q!s%$g009TS1<O1O1S1=O1S1>O1S1?f0O2O2S1@!t:+:9S1Af5f1O2!t<$pB1000i201bpB1120g00;Yf3f4O2g00<jf4!u&$>DS1Bg00>`S1Cg00?@S1DQ12f5O!u/$:Q!t['!s%:!t_$EO1!s$3S1FO1S1GO2!to%?`S1HQ1BQ16f0O2S1IQ!uw%:!ub+@;S1JQ1JQ!uh'KO1S1LO1S1MO1S1NO2S1OO2S1P!un+@`S1Qg00B<S1Rf9g00CZS1SO2!v$411v!v$$1Q14!tV%g00E5S1TQ!s`&FPS1UO2S1V!v~%i221i!sZ$2!sZ+Q!sU%:g00GjS1WO2S1X!sU%!sP'H!sS$HQ!uX&g00IDS1Y!wx%Z!u0%Q1QQ1Rf<Q1U!ty%g00JaS1[g00K>S1\f1f;!s<$LOS1]!ub%LoS1^f1g00MLS1_O2!v[$<!yv$n010!s#$2!z|%`O2!uq'!u8-!tc/NkS1a!tc%b!tc3W!tc+PHS1c!t[%!sv1g00QYS1d!s^$4Q!s/,H!ss'5g00R3S1e!s4$0g00RPS1fg00T3S1gQ1WQ1gQ1Uf=O2O2O1S1hO3S1iO1f1O3!so-7Q!s;$0!s;&!y\%!zW+!yE,jO1S1kO1S1l!xl%B!vK$USS1m!sW$!sQ,n!s6'!s%%!s`$oO1S1pO1S1qO1S1rO2S1s!v?%t!tG'IQ1Bf0Q!s>'u!t_-ng00V0S1v!ue%Q!uD%w!tV$Q1w!t?'!{5$xO1S1yO2O2!sg-6g00VMS1zQ1i!y-$S1{!sd&{!uf'J!}0-JQ!|/%|O1S1}!uN%~!}3&20!t'3Q!s~&WO2S2!v<%Q21Q!sO-!w3%TQ1R!tO+22Q1[!tM'<O1!sR%!wA+F!t<'3!wv0!si+!t:$4Q1[Q21!si0!sW+4!vt0zQ!yC'Q1fQ!y9/>!y9%O3S25!ti&6!u/+!}N,!sf<?!sf,7!}&+S28!u~&8Q1?!}y&!|?-!tn625!uL&9!tL727!|I+S2:!t&&:!t&>!sb/!uN';!#3T6!sO2!tQ$<!sO2g00WmS2=!wD'S!#7h$Hg00Y>S2>Q12g00Y_S2?Q22Q24O2f<!|b0!t1$22Q1_O2S2@!u7&@!u7&!sL'[!s%+g00[8S2A!su%!ss$!s\%[!{T'=O1S2BO1S2Cg00\MS2D!yV'!}@%2E!sT$w!y5/O2O2g00\jS2FQ14Q2Dg00^DS2Gf0g00_hS2Hg00aLS2IQ2;Q!xy$1!tF&!vB+SO2f0!so$c2S2Jf0O!w]$KO2i232sypB0123!},%dTS2LQ!s%Xg00e3S2M!uD%NO1S2O!#;N/2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2X!sU%YO3O2Q!up'Q2Gf0Q2HQ2IQ2<Q!z6$1O2Q2KO2!u8+Q!s[&1[f1!w@'!w$,ZO1S2[O2S2\!x3/2Ag00eRS2]g00g4S2^!x|%TQ2]!xp&!s'$`f0!xw$f0!s\$`!#680|O1S2aO1S2bO1S2cO1S2d!x3'!s$Ci242SL!u=$4O2i252O!s4%5O2f5!{_$!#;v0>!|2&ef!x]'\f1f=O2Q!#;79!#:x0?!}U+Q1cf1f>!#;kChVS2fQ1U!zW%S2gg00j4S2h!sP$!tN&?O2S2i!tQ$!#38123!u]%61z!uN$6S2jg00jRS2k!s_%!}-&2i!zh$kjf2f!}-&1\!s2'CQ!#Bq$@O2S2lO1S2mO2Q1^f3!wn$Q1]!s%$!}z+!te$5fC!sA&4!#BD%!#>g72nO2S2o!tA%2o!u$&!ur$mBS2p!tI&BO2S2qO1S2r!t4'CQ2q!|a%s!tJ+f5O2S2tQ19f5!zG-~O1S2uO1S2vO1S2wO2S2x!u#36fDO2S2y!~h,S2z!tf&z!tf'!#5a%f7O2S2{Q19f8Q!sv%|!wA$4g00mgS2}g00nGS2~g00o3S30g00o_S31!sI$10HS3!wr$2OO2S33Q!s?$Q!s:&LQ!~,$2!s6'MO2S34O3O3g0111S35O2g011]S36Q2~O1O3S37Q11!s3$g012=S38!sw$8!t>%2[S39Q14f2O2S3:f2g0139S3;Q14O1O4f1Q!s2+S3<g013WS3=!s8$g0145S3>g014YS3?!s;'5DS3@g015cS3AQ3Ag016CS3Bg016cS3CQ!sQ&Q3@Q!sG$Q!sB$7GS3D!td%82S3E!vU$<O2S3Fg018US3GQ!s<&KO2S3HO4g019<S3IO7S3Jg019\S3KQ3AO1Q3>!t57Q!tL9Q!tG':>S3L!t1$6O2S3MQ3GQ3FO4Q!t2%NQ!t,^Q3H!su$!t-%GO2!s}+O!s}'g01:aS3P!t&VMQ3Gg01;ES3Q!s7$F!t8'!zs+3RO3S3S!tE&!svBS!tz,23O2S3T!s^&O7O8O8O8g01;h!sh,BO2S3Ug01<JS3Vf0!y`$=<S3WQ1]g01=VS3XO2S3YQ13!s9%>6f0f2O2Q3XO3dg01>b!wA%f!zv$ZO4S3[i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#:-$;!t'$4Q1Bf0f!v-$\!}j&!s3$]Q1Bf3!w_$S3^!~b/f3!vc/_!~X%3_!~X&!#7L'!s+/12:!s+$;f0!#5|+HO2O1S3`Q1\f:fHO2f7f8fBO5S3ai2<7__arith!u?$<i2=2H!u/%=i2>2H!uI%>f1f0O2n20!#6+&12!s/&i2?4cstr!sf$?Q2rQ!#5V$2tQ!#5&12y!{F&b!uB&b!#4t+2{Q!#4`&Q!#3A+Q3<Q!~T&!{a<J!|'D!|ME!{p+Q!{k\Q!{f,MO3S3c!{VIc!sa$!{K3Q3UQ3[!z:%!z-%!y}%!yu%!ym03\Q3]Q!yP5!w/$d!w/&d!yKHQ3a!xs%!xm%!xgC!x_%n011!sC$20101!s:$0i2@2H!sF%@i2A1H!s1$A!#?[%@!#K6+3ef3f1Q!#<D'?O2S3fO1!#<A+3f!#FG$!#<>&2O2S3gQ19f2!#;-$3h!sC,3O2S3iQ19f3!sC$O2f!sq&f4O2S3j!zP$4Q!#:D%!y|,9Q14!t_%k!z-D!x=@Fg01?AS3l!#4r&!tq$m!#6q'n!zkOP!sH<nO7S3o!y@E!y:$9f0!tV&pQ3]Q1HQ3gQ3h!x|412:f0f7f1f2O3S3q!xz-@!s+$A!xzC!t&$]Q19f1Q!#Z~$eO2O6i2B2Hi!si$B!s+$!#?+$g!zq,3e!zg&e!zg3!#EZ3Q2fQ1W!#EU%3rQ!#EP%cf1f@O2S3sQ2jg01?h!s7%!t/'sO2g01A@f2fA!s<&c!s2'!#6#&AO2S3tO1S3uO2!#4w+3jQ19f4!#CE&>O1S3vO1S3w!zW-Q1cf5fDO2S3x!uB&x!#54&3!zB&!}I$yQ19f7Q3!wW$z!#5H~!#5HaN!{QC!#4hn3i!#;M$!#:zI3`Q1cf9fHO2f6f7fBO5!#4hT!#4N$!#4I/A!#WU+3{!#4I&2lO1S3|!xV&2mO2S3}!|U&19f2!x:&~!u>'9f3!s9$O2f1!yS&5!s7$!#4%7!#3wbQ!#3r'!tU$40!#3r&41!#3rg41O7S42!#3rM!tV%3!#3r,~!#3r6Q!#3hca!#3h'!#3b23r!#3b,!#aj%3{!#3b7gQ1U!#3/$0Q3|Q3}!wi5!#KO$!wn,!#>aV!#8\$EO2S44!|G$m!#>^Hm!sS0O7!wJ;!uf&2EQ2!#e8%2w!#;J&0!w-'!v`'!sO&!#Tv&!s6$!s3%!sY&Q2pQ3t!#<v'3uO2!v5yR!#Ka,?O2S45!v5H45Q3GQ!sS+!v5D!#UD'!#V_&?!#`Q%S46!v='S47!v@0!sZ&g01BXS48!vJ-!s3&!u$&9!#8z'!v@D!#Ok@D;S4:!yC,1:!#iE$4;O2S4<g01D^S4=!y+'RO3O3!~[,!#\r/!s%42cO1S4>O1S4?O!#tD04@O1S4AO2S4B!wB+!vk;9Q2DQ4;g01EAS4CQ2!#c,/Q4A!z+5!sY&Q4C!yz+!sY/1mQ1n!vp'O2S4DO2g01E^S4EQ13g01G:S4FQ4E!wQ$G\S4G!sR$g01I:S4HQ4Ef0O2S4IO3S4J!|u$gg01I\S4KQ!s`&Q4E!s1,F!s4$Ef0f0g01J9S4Lg01KUS4Mg01LoO1Q!s0$NVO1O2i2C1oi2D1tn10112C00021012D00i2E1epB012EQ!tX$Q2]O2!s1%f3O2S4Nf2O6Q13!sB%f3!#{S$!s3%4O3g01P<S4O!s8%Q4E!#?6,Tf0f4O2S4PO2S4Q!z7$PQ1:Q2aO1S4RO2O2i2F2st!tP$FS4Sg01PXf3f2O2f5f0!#5n%Af0O!#Hg$Ai2G2Hv!s<$G!s+$1i2H3E!si&H!so%!v=$!vg&!t^03f!wh$T!{l&TQ!tS%S4U!#6Q,1!s2-F!wT+R:!#8$$!tI/!t02g01SSS4Vg01U2S4W!xT'VUS4X!s3$f1O3S4Y!tM&Y!tM&!tJ/g01X3S4ZQ1UfFf4f3f2fBf7f0f1!#DW&6!s+$3Q14!xm$YRS4[f0O1O3!td$6S4\Q3WQ14Q4[Q16!zS%]Q15fFO1fDO6!so,4\Q4]Q17!s@$CO6O;Q!#xM?!#9c%HO2S4^O1!t/$[Q15fH!uR$2O!#x42!sL%!wW$14Q!{_&!s]'7fI!s]'Q17fHO1i2I1x!zd%I!zd-!#o8,g01ZkS4_!~u$!#j+$4`!#xi'!#3KA!s%G4@!#3e0!s$?S4!{/$bO2S4cO2S4d!tv'!#gS%4b!yu%e!#:R&!#lq&!#C3$I!#PV$0O!#oN,!w$%IO2S4f!sE,4VQ!yf&Q!ya'0O3S4g!yV%!zK%6g01[IS4h!#;_'1S4iO3!#m[%nO2S4j!#Ih$!|/&!t`4K!t`2f!s2$S4kQ4gO2S4l!t<-Q4iO3S4mf!{%1!}4+Bf!sk$4m!~Q$bO1S4n!{U2FO!#mQ/J3BTS!t-$JO2i2K3BTC!s5$KO2!zWB4f!zM/I!zM;f!zM@J!zM/IO1!zH;!xV%!xD;J!xD<JO2!xA-!x&1!vl$Q!wfCL!sf+S4oQ!wU7p!wUCpQ!wMA!wF'!w?%!~nC!#}32f9O2O1S4qO3S4r!$'~5!s;$!~0'!$&c$!$&Q/Q!$&L'!sj%s!#6'%sQ!$&<4Q1zQ4r!v1$S4t!sO&tQ!$%`84r!#|S$4u!sO&u!$%`9!sx+v!vN$t!#>+/!$%N6!t$+w!sW$u!sW9!$%NCf:!$$^%4x!tO&!ug,!#:_%!$%F7f;!s^'zQ!#]-'4!#JR%4{!$%>J4x!u<&|!tD74z!#Pg+4}!t&&}!$%>H!uF+~f!$%>@!tQ'50!sO3!$%9$4r!$%9+Q2>Q12Q2?Q4vQ4wO2fI!$%/44v!#{=$5!#Fv%51!$%/;Q2A!sp%!sn$!sW%[Q2CQ2DQ!$$`$4s!xG/!xK%!#}i54~Q!x#$!$$L/4x!$$L'Q!$$G'5!||'!#~/-!sy750Q!w\$1O2Q!s[9!#~E1Q2]Q2^!u@$2!uv$3f!#~0-53Q!#}hL!t;$4!s-&5O2f0Q1!#>\?KO2S54!#75-K!#759!sL%!#75;L!#75-K!#75T4o!#7#2LO2S55!#7&aN!sf-!#7#456!#7#A56!#7#I!w&955!vx/LO1f2!vx75!vx@M!vx/L!vx=!vo%4`f!|A$Bf2Q4bO2S57O2S58Q!#;K=M!#;K;MO!#;KB1[f2!#@=$59!wQAO!#;U+5:!wT8;!wTC;!wTH!#;MS=O2O1S5<O3S5=!#;M5!s;$!#;MG!sj%>!#4o%>!#;M95=!#6b$5!#Uv%5?!#;M95=!#6b%!#h%%5@!#;M9!sx+A!vF$?!#;MC!t$+B!sW$@!#;MZ>!#:m%5C!tO&DO!#;MG?!s^'E!#;M+5F!u\&F!#;MJ5C!u<&G!tD75E!#;M+5H!t&&H!#;MH!uF+I!#;MA!tQ+J!#;M85=!#;M65AQ5BO2fM!#;M45A!#;M%K!u$&K!#;M?!sp$!sn$!sW%!#;M05>!#;MG5IQ!x#$!#;M/5C!#;M6LO!#;MIJQ!w\$1O2Q!s[9!#;M8M!#;M'M!#;M0M!#;Md!#;D3NO2S5N!#7J-NO1f4!#7J6N!#7J?O!#7J-N!#7JE4!uQ%4!#7J%OO2S5PQ!#7J75:!#7<2!sT$Q!#7?D4!#7?%RO!#7??Q!#;j@S!#7<BS!#7<A!w?05Q!w5/OO1!$WP$!w53Q!w5@P!#<8&!wB&!w5D5!w5%5!w5&TO2S5U!sH&3]Q4cO2S5V!w@3!v=%P!#;d;PO!#;dE5!wK&W!wKAR!wKAXf3!wK;3!wK$X!wK@!#;YSA!#;Y$YO3S5Z!#;Y6Z!#;YK!sj$[!#4{%[!#;Y:Z!#6n%\!sO&\!#;Y:Z!#6n%]!sO&]!#;Y:!sx'^!v>$\!#;YD!t$'_!sW$]!#;YZB!#:y&`!tO&aO!#;YGC!s^'b!#;Y,c!u\&c!#;YK`!u<&d!tD75b!#;Y,!$%<%5e!#;YI!uF'f!#;YB!tQ'g!#;Y9Z!#;Y7^Q5_O2fQ!#;Y5^!#;Y%h!u$&h!#;Y@^Q5_!sn$!sW%!#;Y1[!#;YHfQ!x#$!#;Y0`!#;Y6i!#;YJgQ!w\$1O2Q!s[9!#;Y8Q!#;Y'j!#;Y0j!#;Ya!#;S0Q!wY$!#7A'QO1f7!#7A5!sS%R!sS%!#7H;S!#8#&Q17fR!#7HE!$Zi$f8!#7H%kO2S5l!sH&3jQ!#;h$m!sV&!#6:1S!#7H;SO2S5n!#7KD8!#7K%oO!#7K?U!#7K@pf6!#7K:6!ww$!#`]@!w,05n!v~@TO1f6!v~'S!v~F9!v~%9!v~&qO2S5!$$E$HQ2tQ!#;Y$s!v~9T!v~<TO!#;HE9!v{&t!v{AV!v{Auf7!v{;7!v{$u!v{>!#;FSE!#;F$vO3S5w!#;F6w!#;FK!sj$!$6d%5x!#;F:w!#6[%y!sO&y!#;F:w!#6[%!$Sb%5z!#;F:!sx'{!v<$y!#;FD!t$'|!sW$z!#;FZF!#:f&}!tO&~O!#;FG!#JL$3S60!#;F+6!#aB%61!#;FK}!u<%62!tD760!#;F+63!t&&3!#;FI!uF&64!#;FB!tQ'5!#;F9w!#;F7{Q5|O2fU!#;F5{!#;F$66!u$&6!#;F@{Q5|!sn$!sW%!#;F1x!#;FG64Q!x#$!#;F0}!#;F567!#;FI65Q!w\$1O2Q!s[9!#;F8U!#;F&68!#;F/68!#;Fg!#:q&U!#:qAVO1f8!#6q&U!#6qE<!tz%<!#6q$69O2S6:!xJ/f8O2S6;Q5kO2S6<!s>&!#5m1W!#6{;WO!#6{E<!#6{$6=O!#6{?Y!#6{?6>f:!#6{::!wQ$>!#6{?!v3-!tV$Bf=!v3&?O2S6@!v30!vF$AQ5qO2S6B!v39X!v3<X!v3G=!v3&C!v3AZ!v3ADf;!v3;;!v3$D!v3<!#:-SIO2O1S6EO3S6F!#:-5!s;$!#:-G!sj%G!#3P%G!#:-96F!#5C%!#^v%6H!#:-96F!#5C%I!sO&I!#:-9!sx+J!v:$H!#:-C!t$+K!sW$I!#:-ZJ!#9N&!#|~$S6MO!#:-GK!s^'N!#:-,O!u\&O!#:-J6L!u<&P!tD76N!#:-,Q!t&&Q!#:-H!uF+R!#:-A!tQ+S!#:-86F!#:-66JQ6KO2fY!#:-46J!#:-%!$6Z%6T!#:-?!sp$!sn$!sW%!#:-06G!#:-HRQ!x#$!#:-/6L!#:-6U!#:-JSQ!w\$1O2Q!s[9!#:-8Y!#:-'V!#:-0V!#:-a!#5z&!#m,$f?!#5z%!x&$X!wK/f<O2Q!#9G$Y!s;&!#4i1[!#5w;[O!#5wE@!#5w%ZO!#5w?]!#5w@[f>!#5w:>!vO$[!#5w=!ud-=O2S6\Q!#8{$]!ug9\!ug<\!ugGA!ug&^!ugA^!ugA_f?!ug;?!ug$_!ug:!#8^S!{q$S6`O3S6a!#8^6a!#8^K!sj$!$iZ%6b!#8^:a!#3s%!#]#%6c!#8^:a!#3s%!$fK%6d!#8^:!sx'e!v8$c!#8^D!t$'f!sW$d!#8^ZN!#7~&g!tO&hO!#8^GO!s^'i!#8^,j!u\&j!#8^Kg!u<&k!tD76i!#8^,l!t&&l!#8^I!uF'm!#8^B!tQ'n!#8^9a!#8^7eQ6fO2f]!#8^5e!#8^%!%#n%6o!#8^@eQ6f!sn$!sW%!#8^1b!#8^HmQ!x#$!#8^0g!#8^6p!#8^JnQ!w\$1O2Q!s[9!#8^8]!#8^'q!#8^0q!#8^f16f?O2S6rQ!#8W$!#ZB9_!#5V;_O!#5VED!#5V%!#ZBAa!#5V@ufB!#5V:!vQ$6!#ZB:!uJ9`!uJ<`!uJGE!uJ&v!uJAb!sp+S6w!uM8xfC!uM;C!uM$x!uM8!#7{SQ!#7{$yO3S6z!#7{6z!#7{K!sj$!$>U%6{!#7{:!$?&$S6|!sO&|!#7{:!$>O$S6!$>K%6}!#7{:!sx'~!v6$|!#7{D!t$&7!|@%}!#7{ZR!#7C%71!tO%72O!#7{GS!s^'3!#7{+7!#}3$Q74!#7{J71!u<&5!tD773!#7{+7!#Za%76!#7{H!uF+7!#7{A!tQ+8!#7{9z!#7{7~Q70O2fa!#7{5~!#7{$7!#g`$Q79!#7{@~Q70!sn$!sW%!#7{1{!#7{G77Q!x#$!#7{/71!#7{57:!#7{I78Q!w\$1O2Q!s[9!#7{8a!#7{&7;!#7{/7;!#7{a!#4-,6w!#5-2bO!#5-EG!#5-$7<O!#5-?e!#7R?7=fF!#5':F!u_$=!#5'9!t@=f!t@A>fG!t@;G!t@$!#\36!#6CSUO2O1S7?O3S7@!#6C5!s;$!#6CG!sj%!$|n%7A!#6C97!%+O$S7B!sO&B!#6C97@!}X&C!sO&C!#6C9!sx+D!v4$B!#6CC!t$+!|z$7C!#6CZV!#5c&!#ZI%7!$;]7!s^5W!s^'H!#6C,!#[V%7I!#6CK!#[6%7J!tD77H!#6C,!$:y%7K!#6CI!uF'L!#6CB!tQ'M!#6C87@!#6C67DQ7EO2fe!#6C47D!#6C%N!u$&N!#6C?!sp$!sn$!sW%!#6C07A!#6CHLQ7G!#6C3F!#6C6O!#6CJMQ!w\$1O2Q!s[9!#6C8e!#6C'P!#6C0P!#6C`!#4/:h!#CQ+7Q!#425fI!#4/:J!u-$!st1i!st-R!st6!#4\5f1Q2]Q3W!$qu+!#m\$O2O2S7S!u%07Q!we&2]!#8='S7T!u&7Q!sa$!ts27RQ!sT5!tb&g01[iS7UQ1UfifWfVfUfeO6!z]1z!#9k%iO!#9k$S7VO2Q19Q7V!$|\+!xF&!$pl2!#:Q+kO2S7W!~W-X!{Q&X!$u~+!vC0I!}/'!%n|%Q1AQ7Wf!zm$6!%T>/0!tF%g01]ES7Y!sU'!wc$k!t@+!s\$O1Q!$?6$!uK'lO2S7!$7i%7[!tO-!t''!|S&!v19j!v1+\!v1&\!v1H!t@&!v#%!$9X%7]!v#OZ!v#>Q!uz2l!uzBm!u<&!ut;!#<JS\!#<J$^O3S7_!#<J6_!#<JK!sj$`!v@&`!#<J:!#R4$S7a!sO&a!#<J:_!#7_%!#]^%7b!#<J:!sx'cQ1[Q7a!#<JD!t$'d!sW$b!#<JZ]!#;j&!#Bu$S7fO!#<JG^!s^'g!yp-!$:f%7h!#<JKe!u<&i!tD77g!#<J,!#]h%7j!#<JI!uF'k!#<JB!tQ'l!#<J9_!#<J7cQ7dO2fl!#<J5c!#<J%m!u$&m!#<J@cQ7d!sn$!sW%!#<J1`!#<JHkQ!x#$!#<J0e!#<J6nO!#<JIlQ!w\$1O2Q!s[9!#<J8l!#<J'o!#<J0o!#\dhQ7[O!#5Q$[!#8\MoO2S7p!zi-q!wc&q!#5[Np!#5[Mo!#5[ApO2S7r!#5^A!#7u:r!u@-!$tK%7s!u@Or!u@N!vU%S7t!uC=!vl$!u@<!#7vS`!#7v$uO3S7v!#7v6v!#7vK!sj$!%<z%7w!#7v:v!uY&!$:m%7x!#7v:v!#33%!$:m%7y!#7v:!sx'z!{b$x!#7vD!t$'{!sW$y!#7vZa!#7>&|!tO&}O!#7vGb!s^'~!yq,8!}v%Q80!#7vK|!u<%81!tD77~!#7v+82!t&&2!#7vI!uF&83!#7vB!tQ'4!#7v9v!#7v7zQ7{O2fp!#7v5z!#7v$8!$Yc$Q85!#7v@zQ7{!sn$!sW%!#7v1w!#7vG83Q!x#$!#7v0|!#7v586!#7vI84Q!w\$1O2Q!s[9!#7v8p!#7v&87!#7v/87!$c?c!#7S:rO2!zC-!&%C%88!#56M!sn%s!#6~,!#5=Ds!#7WAtO2S89!#5=?!tV489!tONt!tOBuO!#6c<!#6aSdO2O1S8:O3S8;!#6a5!s;$!#6aG!sj%!$>S$Q8<!#6a98;!}v&!$;o$Q8=!#6a98;!}v&!$st%8>!#6a9!sx+?!zM$=!#6aC!t$+@!sW$>!#6aZeO2S8AO1O3S8B!tR&CO!#6dG!#C&$3S8D!{G-E!u_&E!#6dJ8B!u?&F!tD78D!#6d,!$;V%8G!#6dH!uF+H!#6dA!tQ+I!#6d88;!#6d68?Q8@O2ft!#6d48?!#6d%J!u$&J!#6d?!sp$!sn$!sW%!#6d08<!#6dHHQ!x#$!#6d/8B!#6d6K!#6dJIQ!w\$1O2Q!s[9!#6d8t!#6d'L!#6d0L!$r}d!#5n3v!#5nOw!#4EAxO!#4E=8AQ10!%mp+vO2S8MO!%mp,8MO1O2g01]^S8N!%Q<08OQ19!sN$nO2S8P!s\&!%U\,!sD$4D!tI'S8Q!s/'R!t1'!sa$Sg01^FS8Tg01^bS8U!t7-f!%K;$000i2L2Ha!v\$LS8VQ8SQ8T!tC'D!|K0LS8W!z~-z!#_{%S8X!te%8X!%Zw,!vo,!zS%!vf$S8YO1f=!sh,!#\$$S8ZO2S8[!uR$z!#YA%S8!#[,,S8]f5fjO1Q8Q!%X;Bg01_FS8^!%[ZVg01_jS8_Q3M!%[#&6!%W:;8Yg01`QS8`!vC%!%V~&i2M6__sat2!s6$M!v{$!%bDCi2N!s\%!%S7$N!sb'212?!vl-WQ1U!zO$!yv+wO2S8a!yv0a!}B%OQ8RQ8VQ!w}2j!v~&b!w}&b!w}86!#3U'3S8cO1f>!sh&8\O2S8d!ws&m!ss&e!ws/ff5fk!wsHQ!wnXMQ8_Q3R!wiFcQ!wd3!wZO!wP@UQ1W!wP1xO2S8g!wP0g!wP7!{P%8Z!w>;nO3S8hO1f?!w9'eO2S8i!w9&!$iz$S8j!w9/kf5fl!w9~!w9%!%a#$nO2S8l!wDFh!wD~Q1S!wD1yO2S8m!wD0m!wD8dQ8]!#4N5!w<$nO1f@!w<'jO2S8o!w<&!#X&$S8p!w<,f5fm!w9~RQ8_Q!w-Hn!w-}W!w-4zO2S8q!w-0q!w-8iQ8f!sp-n!#8Q%rO1fA!w%'p!#:p%z!#Yh&8s!{</tf5fn!w%}8lQ!#8:Jr!w%}S!#7y3{O2S8u!w%0u!w%8oQ8k!w%1!#7Z+vO1fB!w-'sO2S8w!w1&q!w1&x!w1/yf5fo!w1~!w1%!#7ZFv!w1~!#7Z%g01`nS8zQ1Uf}Q1Wf5O4Q!%j=$!#r&$WO2Q1Rf!$ll%8{O3S8|eQ8|!wk,}O2S8}!wk0}!wk8wQ8!#P[$BQ2E!%|}%BQ3!%u{&S8~fD!#=4+!%Wk%90O2S91!wx&!#TV$S92!#4'/q!wuI!%uuV!%xy$!%}i'!sSB0!%xyJ8~!xAj!vm+2!&0b&!s6$!s3%!%yA,!wq%~O2S93!wq/93!#AY<8xO2Q8yQ46fE!s9&92!#4V'!#WX$S94!wQ0r!wQ%!%wo%!uNc!#:2&48!uS-!s3&Q1?O2S95!uV-p+01@O2S96!uY06!uY7!yi%90!#?b,!%v#-3!%vU4S97fF!u~'4!u~+u!u~$!u{0s!zNJ!yb@:!s+$<Q!%yf$40!%yf,!%xuD97!yvk!%y31!w?$!v7-!%y3+!wf$S98O2Q4EQ13!$,E/WO1Q4IO3S99Q!&+K$!%xhDQ4L!%xT$b\O!%x^%dCO1O2!%xT4!uO$!%xO'^O2Q!%xE0^!%xE-^f4O3Q!%x@%^Q4Sg01ei!%wZ>!s6$!%v1%!s+$!%wM,!uG,!%w%?3rg01gK!%w%8!&/R-!%p7%!vO$X!s-$f1O3S9!&eQ%9:!%vr5!sj&2h!#7^$p+01!$8C%9;Q!%zp/Q!&MN$S9!#`A%9<Q!&0`&012Dfu!to%!#bp%!sh$=f7!&1T@1QQ9=f!xk$!#`E%9>Q!&1^54ZQ1Wfsf5f4f3f?f0f1f2!%wq%!%6`&p+01EO1fjO2S9?O1S9@Q4\g01hdS9A!sP&9@O1Q9@g01i@S9BQ9?O1O4Q1!}/$fb!%xn'!${+&!s{'fO2S9CO1S9DQ4\Q!sv,DO1Q9DQ9BQ9C!sq%7!sq$^!%yGIWfuO2S9E!%8y-u!%ai99E!$}#2W!$}#-v!%MK-u!%qxZ!#sV$!x8%!$H[-WfvO2S9F!sE,!z,60O3S9G!y'+!$7,$h!#9W'1S9H!%bC099!tQ6x!tQ04kQ9GO2S9I!s|/9HO3S9J!%Mb6!sz$!%Mb$9J!%bNI!s-$!%vhD9F!wn/v!wn;F!wn@w!wn/v!wn[w!wn<wO2!sB,!wT3!wGHy!sf+S9KQ!w?7L!w?CL!w?P!#nELf!#j_$9M!#n:5!s;$!#n:G!sn,!$E_%9N!#n>99!%fK$S9!${0%9O!#n>99M!#5K%P!sO&P!#n>9!sx+Q!vG$O!#n>C!t$+R!sW$P!#n>SfB!ub%!%C^$S9TO!#n3@fC!sV%!%B}%1O2S9V!uL&V!#n'J9S!u+&W!t<79UQ!#n''9!$AX%9X!#n'H!u>+Yf!#n'@!tQ+Zf!#n'79M!#n'69QQ9RO2p+01H!#n-49Q!#n-$9!%T0%9[!#n-?!ss$!sq'!sZ%!#n109N!#n1G9YQ!w}$1!~M/9S!#n159\O!#n1H9ZQ!wb$1O2Q!s[9!#n17!uC'2!u|$!$Hy$!#n4&9]!%vZ|WfxO2S9!&68/x!#7#:^!#7#?y!#7#-x!#7#T9K!#6q2yO2S9_!#6ta{!sf-!#6q5`!#6qB`!#6qI!#:y9_!vx/y!%vZ9!sL%!vx<z!vx/y!vx=!%v>@z!#:y;zO!#:yB!%v4,!w'8|!#:y,a!w-8b!w-Cb!w-H!#:qME!#6m$c!#:q6c!#:qM!sn&!%#P%9d!#:q:c!#6>%!%]G%9e!#:q:c!#6>%f!sO&f!#:q:!sx'g!v?$e!#:qD!t$'h!sW$f!#:qTF!ub%!#v=%9jO!#:qAG!sV%!$S,+S9!%#6%9l!#:qK!'7&%9m!t<79k!#:q,n!t&&n!#:qI!u>'o!#:qB!tQ'p!#:q9c!#:q7gQ9h!#:q$L!#:q5g!#:q%!$Er%9q!#:q@gQ9h!sq'!sZ%!#:q1d!#:qHoQ!w}$!#:q0i!#:q6rO!#:qIpQ!wb$1O2Q!s[9!#:q;L!#:q's!#:q0s!%u~sWf{O2S9t!#6n-{!%u~9!sL%!#6n;|!#6n-{!#6n=!%ub99a!#6`2|O2S9u!#6cB!%uX+!#6c7~!#:h@v!#6`Bv!#6`A!vq09u!vg/|!%uX9!sL%!vg<}!%uX-|!vg>U!s+$!%u168{!#:P6}O!#:PCW!vk@p+01@!vnAw!%t{6!vn%3!vn$w!vn@!#:HMI!#6D$x!#:H6x!#:HM!sn&!$L<%9y!#:H:!&A3%9!%`'%9z!#:H:!&A3%9!%'i%9{!#:H:!sx'|!v7$z!#:HD!t$'}!sW${!#:HTJ!ub%!$LN$S:!te,!#:H9K!sV$:1!#:H+:!sX$BQ:2!#:HK!}8%S:3!t<7:1!#:H+:!%'c%:4!#:HI!u>'5!#:HB!tQ'6!#:H9x!#:H7|Q9}!#:H$P!#:H5|!#:H$:7!u'&7!#:H@|Q9}!sq'!sZ%!#:H1y!#:HG:5Q!w}$!#:H0~!#:H5:8!#:HI:6Q!wb$1O2Q!s[9!#:H;P!#:H&:9!#:H/:9!%tmmWf~!wb$!#6V'~!%tm=W!#pK%!#6`>p+01A!%ts,!sY%!#6f<l!s+$!%tO8!sr$!yt&:!#6s5!t:%2S:;!#6yB!%tN+!#6y:C!#6y?:<!%tQ6!#6y$6!w[$<!#6yA!vi-:;!v_CB!%tT,!vo&!v_<r!s+$s!v_<!$Go%:=!v_:BO!#:WCt!v\DD!v\A>!%t26!v\%7!v\$!%d5@!#:UKM!#6Q$?!#:U5!s;$!#:UJ!sn&!&D+%:@!#:U9:?!#5z%!%/R%:A!#:U9:!'MX$S:!%/R%:B!#:U9!sx+C!v5$A!#:UC!t$+D!sW$B!#:UTN!ub%!&D>$S:!$OY7!sV/O!sV%G!#:U,!%cr%:H!#:UJ:!&DP$S:I!t<7:G!#:U,!$Nm%:J!#:UH!u>+K!#:UA!tQ+L!#:U8:?!#:U6:CQ:D!#:U$T!#:U4:C!#:U%M!u'&M!#:U?!ss$!sq'!sZ%!#:U0:@!#:UHKQ:F!#:U2:E!#:U6N!#:UJLQ!wb$1O2Q!s[9!#:U;T!#:U'O!#:U0O!%s|mWp+01C!#:$DD!%t&,!sY%!#6G;!%si$!%sT9p+01E!#5:+!#6D4EO!#6DB!%sP,!#6D:G!#6D@P!%sS6!#6D$:!w$$P!#6D?HQ!%s7$!%rz79;!uO:F!uOEC!uODH!uOAQ!%ro6!uO%;!uO$Q!uO<!#8kMQ!#4g$R!#8k6R!#8kM!sn&S!~B&S!#8k:!&E0$S:!%l[%:T!#8k:R!#48%U!sO&U!#8k:!sx'V!v3$T!#8kD!t$'W!sW$U!#8kTR!ub%!%y,$S:YO!#8kAS!sV%!%2+,:!#pN%:[!#8kKX!u+&\!t<7:Z!#8k,!%30%:]!#8kI!u>'^!#8kB!tQ'_!#8k9R!#8k7VQ:W!#8k$X!#8k5V!#8k%!%1s%:`!#8k@VQ:W!sq'!sZ%!#8k1S!#8kH^Q!w}$!#8k0X!#8k6a!#8kJ_Q!wb$1O2Q!s[9!#8k;X!#8k'b!#8k0b!#8k`!%rE$!%r39p+01I!#7c>IO!#5:C!%r/+!#5::K!#5:@c!%r26!#5:$>!ux$c!#5:=HQ!%qu9p+01J!uQ?J!uQE^!uQDL!uQAd!%qt6!uQ%?!uQ$d!uQ:!#7cMU!#3_$e!#7c6e!#7cM!sn&!#oO%:f!#7c:!%7D%:g!sO&g!#7c:!%7D%:!%9Q%:h!#7c:!sx'i!v1$g!#7cD!t$'j!sW$h!#7cTV!ub%!$fv%:lO!#7cAW!sV%m!#7c,!#oE%:n!#7cK!#p'$S:o!t<7:m!#7c,p!t&&p!#7cI!u>'q!#7cB!tQ'r!#7c9e!#7c7iQ:j!#7c$\!#7c5i!#7c%!%4{%:s!#7c@iQ:j!sq'!sZ%!#7c1f!#7cHqQ!w}$!#7c0k!#7c6t!#7cJrQ!wb$1O2Q!s[9!#7c;\!#7c'u!#7c0u!#7ca!#Wc<M!#52>MO!#52C!#W`DO!#52@v!%qP6!#52$!v>$:!#o%:!uI<N!uI?N!uIEv!uIDP!si+S:w!uL8!%qO7!uL%!#Vw$!%qObfY!#3R$y!#7V6y!#7VM!sn&!#m-%:z!#7V:y!~{&!#m-%:{!#7V:!$@A$S:!%qq%:|!#7V:!sx'}!v/${!#7VD!t$'~!sW$|!#7VTZ!ub$;!&NE$S;1O!#7VA[!sV%!%4:,;3!uL%;3!#7VJ;!&NW$S;4!t<7;2!#7V+;!%9U%;5!#7VH!u>+6!#7VA!tQ+7!#7V9y!#7V7}Q:~!#7V$`!#7V5}!#7V$;!%7C%;8!#7V@}Q:~!sq'!sZ%!#7V1z!#7VG;6Q!w}$!#7V/;0!#7V5;9!#7VI;7Q!wb$1O2Q!s[9!#7V;`!#7V&;:!#7V/;:!%qAl:w!#4t5PO!#4tB!%q:,!#4t:S!#7??;;!%q=6!#4q$F!u[$!'-28!tCBT!tCA<!%q@6!tC%G!tC$!#lt6!#64M]!~0%!'/26;=!#64M!sn&!$Xy%;!'/6:;!'-<%;!'/6%;!'/6:;!'-4%;!#j0%;!'/6:!sx+A!v,$!'/6D!t$+!z|$;!'/6Tf^!ub%!'+f%;!'/-Bf_!sV%!'-~,;!'-~%;!'-~K;!',S%;G!t<7;!'-~,;!#j:%;!'-~I!u>+!'-~B!tQ+J!#648;!'-~7;AQ;B!#64$d!#644;!'/%%;!%s-%;!'/%@!ss$!sq';!'/+5;!'/+H;IQ;!'/+3;!'/+6;!'/+J;JQ!wb$1O2Q;L!#64Od!#64'!'//0;M!%q2c!#3|:V!#C7+;N!#4#5!%q56!#3|$!%q55p+01W!sw-O!sw6!#4T5f1Q2^!%q82!'|/&;P!u/0;N!wn&2^!#81'S;Q!u,7Q!sa$!tv2;OQ!sT5!tb&Q7U!#9<%WfXfWfVfb!%q68!sJ%O!#9`$S;RO2Q19Q;R!$tT+!xP&!$gp1!#:I0YO2S;S!}f-!#f+%;T!$n/+!vG0!%O46;Sf!zz$!%@=53r!%@=1!tC$!t>+!%@@6!tf$ZO2S;!$XJ$S;V!tP-!t+'!|a&!v8<X!v8+W!v8&W!v8H;!$Yg,;!$Yg%;X!v'OU!v'QZ!v'E[!uB&!u};!#<PMd!#8L$Y!#<P6Y!#<PM!sn&Z!v?&Z!#<P:!&f^$S;!#i|%;[!#<P:!y&%S;\!sO&\!#<P:!sx']Q1[Q;[!#<PD!t$'^!sW$\!#<PTe!ub%!%r`%;`O!#<PAf!sV%a!#<P,!%se%;b!#<PK!%sE%;c!t<7;a!zc-!$Q}%;d!#<PI!u>'e!#<PB!tQ'f!#<P9Y!#<P7]Q;^!#<P$k!#<P5!+U9%;!#b6%;g!#<P@]Q;^!sq'!sZ%!#<P1Z!#<PHeQ!w}$!#<P0_!#<P6hO!#<PIfQ!wb$1O2Q!s[9!#<P;k!#<P'i!#<P0i!%q8i;!&&n%;V!#8[P]O2S;j!yq-k!wl&k!#5VNj!#5VP]!#5VD^O2S;l!#5YA!#7v:l!uF-!%x@%;m!uFOl!uFQ^!uFE_O!#7v>!#7tMh!#3p$n!#7t6n!#7tM!sn&!&Y=%;o!#7t:!%ID%;!#i1%;p!#7t:n!#3A%!$Xx%;q!#7t:!sx'r!{g$p!#7tD!t$'s!sW$q!#7tTi!ub%!%5q%;uO!#7tAj!sV%v!#7t,!%;\%;w!#7tK!%'o%;x!t<7;v!za-!$OQ%;y!#7tI!u>'z!#7tB!tQ'{!#7t9n!#7t7rQ;s!#7t$o!#7t5r!#7t%!#b'%;|!#7t@rQ;s!sq'!sZ%!#7t1o!#7tHzQ!w}$!#7t0t!#7t6}!#7tJ{Q!wb$1O2Q!s[9!#7t;o!#7t'~!#7t0~!$^Oc!#7Q=`O!#by,<!tF%Q<0!#5-M!sq+a!#4\,!#58Ga!#58DbO2S<1!#5;?!t_4<1!tUQb!tUEcO!#6g<!#6eMl!~a$<2!#6e5!s;$!#6eJ!sn&!#hs%<3!#6e9<!&>B%<!$Vq%<4!#6e9<!#LQ%<!#hi%<5!#6e9!sx+6Q1[Q<4!#6eC!t$+7!sW$5!#6eTm!ub%8!tG&!+zV7!sV/n!sV%:!#6e+<;!uL&;!#6eJ<8!u+&<!t<7<:!|@-!%u<%<=!#6eH!u>+>!#6eA!tQ+?!#6e8<2!#6e6<6Q<7O2p+0!vz+!u2-<6!#6e$<!#b\%<@!#6e?!ss$!sq'!sZ%!#6e0<3!#6eG<>Q<9!#6e2<8!#6e5<A!#6eI<?Q!wb$1O2Q!s[9!#6e:!uC$2!u|$B!#6e/<B!%q7sWp+01d!#5lR!$-,%<C!#4@?fO!#4@=!%AI$!#]e-<C!uc%!wE&f!#A4$!#\c+<D!uC&1S<EQ!#\8&!zR$!v=$f]Q1n!up+6fD!#^k426!sz,!su/F!su'S<Gg01jWS<HQ<FQ!t6'!}5-9!wQ%1!%O1$H!yn'S<I!%Fn-!,,|%S<J!s9$3!tV3!|H'K!'xW$!ui'p!tm%2!%A?82O3S<LO2S<MO2Q2DQ9<Q<M!+|N$012D!+?K%!vl&Jf!{3/fo!#98+9:!u&%!x;&f!tZ&NfhO6i2O2_!%Jm$O!s+$2O5O6!}@$GQ1[f\!w&&!x-7N!vv$!#`|+S<O!wm3fZ!we+?!sc1J!sc4P!w[,QQ<HQ<PQ!sw'Q14Q!w7+<K!w&99!uN&R!w&-2^!s3$!vd%S!vd,SO2S<T!vg9K!vg-2^!v`+S<U!vc-g!t;&Vfi!%Kd%!v]3QfY!vU9V!up4W!vU2[Q1[f0Q4nO2S<X!v`;K!sn4Y!v`,Z!v`$YQ!t&'!v`1R!v`9:!zM,!vK$!v@;R!v3$!v-0h!sa%j!v'8fZQ1[Q<Z!#g,'tQ4EQ8x!ue$Rf!+3[$S<[Q4Eg01l5S<\f2f!%J$$<]g01mTS<^Q4EQ4EO2S<_g01n4S<`Q1SQ1e!s?%!sT%aQ<`Q1UQ1v!s</bftO3O3Q10Q1Rf!$#z$!uy$zf!#CO$!tX&!#:_$!vA$]Q<_!sr$SQ!s{&WQ<bf4!sn+gQ1S!#4o$0g01oRS<cg0210Q4hg021GS<dO1!,%/+S<e!tJ&!t0$CQ<!%%X,S<f!xk%3WQ<^!t[$0O2S<gg022eS<!+JM$0f0g023ES<i!$Wo&!s%+5f1O1Q!#;M&f0!t&/!%/>%:!,B2$<kO2Q!s'$4;O!#C}$2O4S<lO2Q13Q<gQ!t='Q<cQ!u+$!uc%Q!w61Q<\Q1R!s;8f!&@~$Q1z!s0+!s:$SO2O3S<mO3!wl2Q<mO3f|O3O3S<!#8V$Q1zQ!s1+R!s1$!se&o!se&W!se-!s:$nO3O3O2S<p!w'%<fO3S<qQ!vM7Q<p!vN-Q<!#Ss/!v?'!vD-Q<pO2O4Q<lO3e!vF&1ff|O1!s9$S<reQ<rQ8z!#;R$24Q1Uf{!%iC&f<!|p&4!v,$O3S<seQ<sg024eS<t!s[&5Q1Uf|O!+Pk&<Q1z!s='!s[%ueQ<u!wc$P!#9t/!#@G$S<v!~6,9<!#=u%012DS<w!sV0I!v?&wp+0!%_w&!xV'U!sG$O!{q&8z!s8'Q1Sf|O4!%]k$!#>[$<v!#>N'e!#O$-!,CJ$!se'W!tp'f{!se0f>!sd+S<x!+XS$!%]',1PQ<x!#?%2!u8$!~A3<O3S<yp+01AO3S<!'%4%<{!v'&4Ef0Q:=!v&,|!sp&::Q<|Q3W!s2%O2Q<{g026VS<}Q1UQ!sy&!#@k%@!#4z$!{W3!tK%~Q<zO!'#x$Q<}!|:$~Q!tW$f|!s^%!tU$:Q::O3S=0eQ=0!+U[&z!uE3=O3S=1p+01BO3S=!#Kt%=!vT%3!,92%zp!$tF'!uO&6S=4!sz+p!$r;+=5Q=4!#7f%=5O2Q=3g028=S=6Q1UQ!t8&Q1W!wc%z!uW3!t]$7Q=2!uW'=6Q1SQ!s9$!s\+!te$:Q=5O3S=8eQ=8g029VS=9!sr0>O3S=:!ug3!s<$;!uG$!#6\$!vK&=!vK$<eQ=<Q2h!#4H-f7!~38f8!#5Z-7!#5Z,==!~48S=>f8O2S=?O4S=@!~3$!%t'%!#O#'f0O3S=A!#4v%!u&'@O3S=BO3i2P1p!wF$!}H,f!#Mg%=C!z@/=B!z@+=D!sR'VQ!s2,R!#5+1f!uu$!v=&!&vl%=G!sW,2e!sc4!vs-?O3S=Hp+01DO3S=!+X8$Q=DQ=9!xe$!sA'!{96!sa$JQ=IO!'17$!{9&!s9$!~l%1A!{<,!tV$HO3eQ=G!sP$WQ=Ef>!sO&B!|E:!uR$KQ=F!t22KQ!ua$!t231V!t2&!#:'&!'pJ$U!#3i%Sf9!s[+4!s[+=C!s[,=!$v;$g02;=S=LQ=>!wl%3!t1,!#Tb,=@!te'!sg&f!vL%1f6!sV8!sF+!s]/!zr38!zr99!zr/8!#9}AS=Mf9O2S=NO4S=O!zo0=!%%E$Q<y!z#&!zP-!#GB%=P!zP/!sO+DS=Q!sR'XQ!s2,!zP4;O3S=R!y7%!$&7$Q=Q!yh$WQ!s>%!xY6!s[$TQ=S!#5x0!s9$!#6[%!xY0XQ=R!xY0:O!#5Z$!xY&:!s[+!xY-P!s[,=!$M\$Q=LQ=M!up%!xT:O!#5%'R!xT,EO1f7!xT>E!xT%!s]'!xT39!xT9:!xT/9!xTDUf:O2O4S=V!xQ4S!#B,$!&Kj%!xX'=LQ=Uf:Q1S!#6?&!ua1VO3!sa+!sL$2S=W!uk,FO1f8!uk>F!uk%SO2Q=W!uk5:!uk9;!uk/:!#75-X!un:Yf;O2S=ZO4S=[!uq&!#;k$!#7$%fE!{C/!sA$f!&SR%=\!#;h,!sN+6S=]!sQ,!,f[$S=^Q!s<-!{L&=1fAO3S=!$#&%=`!sJ/f!#8O%=]!#<9$fDO2Q=`Q=6!sa'Q1U!#<00=7Q=_!~o+!#;{'_!sO+!uQ$=^fD!wN$!#Y?$S!'n`$UO2Q<t!s5$!#5/%D!sZ/\!sZ+=Z!#5-&<XS=aQ=Y!v,%3!sS+!#cB-=[!t^&!sf&!xJ$GO1f9!sU8!sF+!s\-!xi3;!xi9<!xi/;!xi/b!xi:cf<O2S=dO4S=e!xi4WO2fA!xi5!,j6$S=f!xi/A!xi,g!sQ,!$D{%=hQ!s<-!xi';fBO3S=!%Rw%=j!sJ/f!#B#$Q=g!xi&@O2Q=j!xi';f!#As4=:Q=iO!#Af0:Q!t,%!x5-hf@!xi0=!#5?&!xi%=!#5?%!xi0f!sZ+=d!t-&aQ=c!v$%!xd:e!tY&!sa&!xD$HO1f:!xd>H!#5='f@O!sJ%!w>+!+uW$!#hm+!xW&6O2S=kO!#_x'!#EK%!#PT&f?!#NU,=!#P}%14f>Q=lO3S=meQ=m!sZ&1zf!&#$%=n!sO+DQ=nO3S=oeQ=o!sO+p!$aA$!}i$p!sR+JQ=pO3S=qeQ=q!&0o-2TO2S=rO!&0o,=rO1O2Q!&Tp+!&+y$=sQ!&Te/!&1w%9Q16Q98!#ck&S=t!s/'u!&S{%!&TP+!&%t%!&TP$!v3$LS=v!&TJ/!sp,pB1!sF$w!&2I26AQ19f9Q!$a8$!#j['!w5$x!s4&!w>%S=yf8!s8%!#6G$zQ19f<!s`3!vR$!$D6$S={O2S=|Q19Q={!&7+,=yfb!sV0!$8y%=}O2S=~!&3C$p!$=:'S>!,AM,S>1!t<22!+KV$S>2O2S>3Q19Q>!&3z,Q=yp!#h5$!sY-!%qX%>4O2S>5!t?+2!+4h$S>6!&A+,>7f=p+01UO1Q8Qf@p+01VO1Q=t!,3;x!,N,$!&EF&S>8!sVG!&5i%4Q3MO3!&<RD=y!&W/+Q!&VQ$!sG%Qi2R!s6%!,?Y$Ri2S2H4!yv$Si2T2H!#5V$T!&6$>!,@3H!&X?HU!t\%4!t\$U!tb'V!s<%6!s6$V!u0%!&7<$i2W7heq_mcL!s7$Wi2X!s7&D!s7$Xi2Y!s7%bi!s7$YQ1QfGf1O2f!,+5%!#bG%!#V/%g02>3S>9f!#45%>:eQ>:Q!#Rm,2!'I7$!#4h20O2S>;O2S><i2Z3!t`$012Z!#4j2>!#4j,>=!#3m'=Q>=O3S>>eQ>>!#4j+!%>>%>?!sO+CQ>?O3S>@eQ>@!#4j/!'y$%>A!sR+IQ>AO3S>BeQ>B!#4j/SO2S>C!#4j->C!|N%sQ=uQ=vQ!#3D4!}z/!%1j%>D!#4w$>D!&BU-!}g1!#P?$S>!&lO%>E!#|m%f]!sx0!$^S$S>F!#5q%!s;$!$Kb%>G!~q/H!t03!uo'I!t[&I!,>v%!sL1!#8%%>!%C2%>J!tV&p+01`!sP0!'~Q$!tV-2!+hl$S>K!t$$f9p+01P!#3$$<p+01Q!#3$$1!,G:W!,SNi!#3=?F!,bi,!zh$L!#3x'MO7S>N!,G:H!,S|-1Bf2!va'!#wL2:f0Q>4f3f4O3!#4$$!}l-R!#3:n!#30-!~~5!~s%!~h%!~]%fG!#@;$!y2&fGO2S>OQ1BfG!$+E'!~7/fIO2O2S>!#dU0!$^~$!s6$!$#i+!&?8%>!+'p%>!+'p&S>Ri2[2t!~o%[!~o3A!~o/S!}r+@Q>SO3S>TeS>UQ>T!~r,!%@6$S>V!sR+FQ>VO3S>WeS>XQ>W!~u0!zz'Y!sU+LQ>YO3S>ZeS>[Q>Z!~x0VO2S>\O1S>]!~{-\!}1%^!~~E>!vp$_Q!}]-f:O2S>`Q19f:!&RA&>af`Q!#>l$!tu%!%:k%>b!~I/c!s~-KO2S>d!~?$K!#=G-e!t6,>O2S>fQ19f>!,[l$>g!~>%cQ!#>i$!~+%!%@0%>h!sm/i!~4%S!~4-T!~4$p-0!s%%!vq$!s%42}Q2~Q30!,sl0QO2S>j!s:1PO2S>kQ!,ss$Q35O2S>l!sf&!s/\!,tS'!s$1S>m!#41+!,t\+!#@B&f7!s<1!s+%9Q14f7O2S>nf!sQ+O4f7!s2-2!s2,!,u0$!sm:3O2S>o!sa07!sG06O2S>p!sG/O4S>q!th3!sR$!vI$r!sR/S>s!sa3tO4!#6iC!#6<_EQ14Q1JQ1}!yH%u!#BX,!#7gA!tF8g02?FS>v!sB7f9O6S>w!tfA>uQ3GQ!#7q'!tV[!&hCC!us,;Q1oO1S>xO2S>y!#99'zQ!u<::O6S>{O7S>|!tjC!&j/W!td%MO2S>}Q8_!s7'}O2S>~!&b7'S?0!tLw!tA0xO2S?1!tA-2!tAx~Q8_Q>}!t6-3!t6w?1!t644!t6~!wq/5!vV}!wf06!|;~!|;$2ZO2S?7!|3'?8!|3;;O6S?9O7S?:!tb,o!,hQ$!s$1!,h_Fi2\4__x!#Nw$\i2]4__x!#O9$]i2^4__x5!s4$^i2_4__x!#Lm$_i2`4__x7!s4$`i2a4__p!&['$ai2b4__p!#Z+$bi2c4__p!t0%c!#;eA!#B$,6O2O2S?;Q1Hf8Q1Bf7!$Go-!%g;'f7O2S?<f:O2S?=!#@A%7f5O3!&lt'S?>!s>&8f7!s>0?!sV+9!s>0!$?c%f9f:!s>0A!s>&:!sV2B!s>+;!s>0C!tz2!ts$DfBO2S?EQ>a!#G01!s+S!,m-'!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!-To$cf0Q49Q95!#A?%]O2S?Ff]!&gI+S!'$,$!'1e'DfCfEp+0!#aO$Zp+01[p+01\p+01]p+01^p+01_!#^#$!#SS$<i2d8!'-F$89!s8$di2e!s8'!zP%e!#ISni2f!t+'!#US$!--A$ei2g!s>'!{h%g!t\%!#Ik:Q!,k0,!#Cy'!%j?%!,R6$!#I>-!#IZ%!'?C%!zr$!'>?%?G!'65+O2!#I?2C!#I?,?H!#H<'BQ?HO3S?IeQ?I!#I<+!%Ro$S?J!sO+HQ?JO3S?KeQ?K!#I9/!#^2%?L!sR+NQ?LO3S?MeQ?M!#I6/XO2S?N!#U0-?NO!#bt+1?O2S?O!#bo+1?!#RG%6!&i9%!sH%P!#bu'?!'8\&?R!#bu/1?!#bp3?S!#bp/!sk,!#bp%?T!#J^/1HQ!#b6$;!#`O,!wO5!+Sh%<O2S?!%b\%?U!#Mr%f9Q6\!#Ig%!si6!v\$[!w0&VO2S?WQ19Q?!$ky,S?X!tB6!,&O%@O2S?!,`3%?Y!tB'f!t,0!$jy$S?ZO2S?[!#L?+!$hq$S?\!t:/]!tk22!&W<$S?^O2S?_!tk$^!#K],?`!tk6!+or%DO2S?!'jZ%?a!$Si&+01i!t00!'qt$S?bO2S?c!#Lt+!%bE%?d!t=/e!#d+$YO1Q=t!#d+$ZO1Q?Q!#7{/!#X33!#I{4!s+$>o!#Jf/!s2-S?f!sA0!#Jg<4O2S?g!sn=hf!#LJ24Q3:O4O4!#J-~!,qh0S?i!#@D|!#E7%>O2S?j!#@O'!t>~!t>$2aO2S?k!#Ag,l!#D/wj!#D/1!t3xk!#E<3m!t6}!wk~!vP,!w`-!t3+?i!#D\T!#DT$!#DL$S?nQ!#CA8!#]_&?o!#9u%4f2!#AM/p!s>&5f4!s>0q!sV+6!s>0r!s>&6!#CE1s!#CE'!sV1t!s>+8!s>0uQ1HQ2{!#D{$!$bB1!s+>S?v!#BQ@S?wf0!#Ak+!#6x'!+\6%JO2fGp+01`p+01ap+01bp+01cp+01dp+01eO;!#Ai$!#@#,ei2h2H!#HK$h!s+$S!#AWAT!#B'$!sLB>!#B'$!#dRA!#Aq%!#AeF!s+$Ai2i3Hi'!s3$ifKf>!&{C4>P!#:<-fKf1O2S?!'lm%?x!$ft74g02?jS?yfKfJfIf0!sc$:Q1;Q2uO1O1S?zf2f1f3Q!#c~$!#cX$!#c/$>]Q!#bb@!#bW$=x!#b;$!#av$>dQ>eQ=xp!#a?&!#`z<!#x2C>!|d<Q=x!',@/!xb&!x0%!wn%!#ibg!x6NS?{!vb]1!$ii$6Q1[f!%wk/S?|Q?zO2!w%5!sY/W!sY1}!sY$!wHF!#PW2!#?Q?!#>/'?f!#?&::!#>x:f4Q?hO4O4S?~!#>fY!#T~96O6Q>MO7S@!#\eC!#]/D!#\6D!#[HD!#ZZD!#YlD!#X~-!#AR?!-O`$MQ3SO3S@1!#s~+?zO2S@!-Yh&!#:I`!s+$a!#Vs3Hf4Q>;O2S@3Q?pQ?qQ?rQ?sQ?tQ?u!z],==O2S@!t`%!#8}F!#8z@!#T;$f0Q?F!#9$'f]!#Sc$!#S^<O<S@5!#35~!#35T!#32_!$6x$?z!$zX$2S@6!~~5@6!#7%f!z=@!$/@'@2O3!-Hc/!#7^;@6!#7^~!#7^VO!-D5$!$\k$3!s+$Q!$L4+HO3S@!'y<%[Q1QfI!s2$!$xO,!$M<'HO3!,$o%2!-o3%!$]T+@7Q4EQ>!-Ro&i2j3bl!#`~$jg02AH!#=6$Q16Q2w!#=#%!#9Fa?|!$%u$!#9/6?}!sB$!#8pe!#7uD!#7>~!#7>~!#7>^!#70%m!#6}}!#6s:@!-[A$!#6hjQ!#66~!#66~!#66=2w!#66'8!#6658!#66~!#6603m!#66K8!#66~!#66W;fDf9O6Q>9fD!vr&!$hU,!$Z+$S@9Q14Q><i2k3mcD!tS$k!#fJ2B!#fJ,@:!#eM'AQ@:O3S@;eQ@;!#fJ+!&<f$S@<!sO+GQ@<O3S@=eQ@=!#fJ/!,fo$S@>!sR+MQ@>O3S@?eQ@?!#fJ/!s{$@!#fJ-@@O!$<TM!%f1$S@A!#fa$@A!'[r%HQ=|Q1BQ=!&#g&fa!s^&>!'qy%=}Q3!$;J5!u3'B!sw&B!#eL0?WQ1BQ?V!$;`,d!t#'h!sY%>!'X4,S@C!{4%T!{4-U!$;Q'!#80]!-[6P!#8R~!#8R~!#8R5!$<w$!#8&^!w@0!-]P%!#Zz%3!#Yr-@D!#Zb'!#wA/@E!sV+!#Zz/@FQ?uQ!#wG'8!#vo0@GQ1HQ6;Q1Bf8!$>T8!#9,[!#Zh/!{~$!,2J%@Hf7f8p!#uQ=1`O<!#5:~!#5:TfFf;!$?f-FO2S@IQ1BfF!$?f8HO2O2S@J!$?f-1Q!uw$Q4EQ>Ri2l2t!#5]$lQ4OQ14fI!sj&!$C+%f!s~$S@K!#6&$!$xD'!sl%S@Lf>!ta%!-}W$1Q@L!#uv6F!#6R-M!#5U'EQ@MO3S@NeS@OQ@N!#6U+!'I`%@P!sR+KQ@PO3S@QeS@RQ@Q!#6X/!$T=%@!$A:+QQ@SO3S@TeS@UQ@T!#6[/[O2S@VO1S@W!#6^,V!#4G$X!$@7E0O2S@YQ19Q>0!#6W+!#u#%!-ik%!$VG/1\!uG&ZO2S@[Q19Q?Z!#6f1>6O2S@\Q>7!{w$rQ19f?!-gm$@]O2S@!zZ$h!#7</!#rn$S@_O2S@`!s}$!+&`,S@a!#6d$X!#6d,Y!$@%,!~P0!s%+!$>?O?g!$<K/@b!$=~9!$=6,!$<o$!sz2>n!#qo$O!$<y~!$<y'EO2S@!/$&&!$;DE!#H-?cQ3l!'oE-!srB!#\@9zQ>w!sdE!#Ke~!#Ke|!v$P?8Q>{!v$-!-q+$!#:{b!s+$^!s+$_!s+$`!s+$!+9d$b!{u??;Q3zQ1HQ?<f9O2Q?>Q??Q?@Q?AQ?BQ!$27$?D!-|3$HQ!$Kt&!~e%!#:hU!#:tC!s+$!$24;!$2-+zp!%Le+@d!$2/<EfCf7!#;M'!#;C$p!#oD82YOC!#;\~!#;\T!s+$BQ!$1]1!%_I%fY!$1Z:!$\u%f2O2S@!'Iv%@e!%`,-!#:b2G!#:b-f!#9_'FQ@!s8$geS@hQ@g!#:b+!#K;&i!sR+LQ@iO3S@jeS@kQ@j!#:b/!$+=%@!$nS+RQ@lO3S@meS@nQ@m!#:b/\O2S@oO1S@p!#:b,o!#8E$qQ?OQ?RQ?SQ?T!#:b2!$0G-!$_]2!v<'!#:M$f<O2S@r!v<&r!$0G8!$`H61!%z9%@s!#Iq$@s!$/0,@t!t?6!-'a$f@O2S@!-YR%@u!t?'j!sT&@HO!$`p,!%b>$S@v!tU<2!&#r%@w!tU&w!#;b-x!tU6!$t}$fDO2S@!%lX%@y!$0-,m!t,0!,X[$S@z!te-!#xw%S@{!t:,!$0$$]!$m-,^!$0$D!#LYD!$,QD!#8|~!#8|{!$$[0S@|!$$^U@}Q!#}^81!%|,%!#}^'!#}J$p+0!$yi$gp+01hp+01i!#}^6!t,$!#}X~!#}Xi!s+$ifJf?!#}Q4@J!{_/fJf!{t$~!{T&~!#}Q8Q?yfJfIfHf0!-{5&JQ2vO1O1SA0!#gK%!#601E!#60,A1!#5,'DQA1O3SA2eSA3QA2!#60+!,gv%A4!sR+JQA4O3SA5eSA6QA5!#60/!$wC%A7!sU+PQA7O3SA8eSA9QA8!#60/ZO2SA:O1SA;!#60+A:!~k$A<!#Il>!$ya$=}!#4s,A!+PG&2wO2SA>fdQ!$>_$@Z!sL/?Q1HQ>5Q@CQA>!yv$Q!$=A$@_!#49,A@!#Hu$W!#Hu,X!#`ie!$xq%m!#`^BA>!#`^~!#`^VQ!y0%!xb%!x9%A;Q!wlD!w\&[!za$[fR!$#p-QA0O2!wm%!w]/!sV/V!sV4!wy+!wi=!#nS~!#nS~!#nS~!#nSD!#~k%mQ3S!#hD%LQ14!w:$SAA!#ni~!#ni9!xs%==!xg'!#Hthaf0!#3-$!,mD$!#~b&\!#~b$!#\[,p!#H>0!#\j~!#\jV!}F`!#oO$A0!#oO&AB!}=5AB!|yF!#oOiAA!#oOJAB!#~_~!#~_tGO!-qZ%[Q1QfHf!#~\:G!&Qs$O!#~\01!%_z-!sy'IO3SA!%U[&!%_z%[Q2Gf2!s{3OO3!,bH$O2SAD!sI8JO3fL!sI'EO2SAF!%N}&!#qf&!u0$!%rf$2Gf1!sh3!t]$G!-%z%2SAHO2!v%+f0Q!sv+6!u>3NO3SAI!u>,1[Q9<QAEO2!s[,j!tS0Of!t0$J!tV8!su$KfPO2SALO1SAMO2SAN!t\-!%i9$!t/16!%?d0!tW'!sP%DO2!sU436Q<^g02BfSAO!{?%!s-&O2SAPO1SAQQ11Q!s1%RQ2}Q14QAD!s/'EQ36!sU%3O3Q11!s2$g02CPSASg02D?SATf0f1g02DnSAU!s\$U!$BJ$EXSAV!t}%O2SAWg02FBSAX!s9$<O2SAYO3SAZQ!s9&!/5c%2SA[O3SA\!so%QAYQ!s7%]g02FlSA^Q!/gm+2GH!v/'!#<i$!yt$DQ4Cg02H9SA_Q1^g02HVSA`f1O:SAaQ11Q<^!%m{$g02I7O2g02I_!v6&O1SAbg02JGSAc!t'$^g02JmSAd!t9:Q!t4$QA`QATf0QA\O<SAeQ!sVL]O<SAfO4i2m3lm!/iQ$m!/j6$O7i2n7fv_lis!/i[$ni2o8hyp!s8,o!xx/Q16Q!y^$!{A%[QAN!s1$SAgO3eQAJfB!#3T$O6Q1QQAIf1O2f6f1O1O6!#Ig$!s>$C!s>$2!s>%!%Wx+AC!%JM%AGfMO3SAh!%Rr'9!sF&Ah!%HR-QQ1RfH!%St$Ai!}N$AgO3SAj!%id6Aj!#;[,1Q!#lD$!#kv$!#kM$@WQ!#k$@@YQ!%BX'2E!%C|%BQ1N!%+,&AkfeQ!#ja'!#UQ/!#j[$Akp+01hQ@`Q!#iv<Q!+WO|!+hg%NO2SA!+d_&!s^AAlQ!+WZIAk!#Hx~!#HxW!wq+2fQ1S!wQ%B!s3'!+XL&!#^Y$!#^3$!#]b$@pQ@q!xw??WQ!$e6+!}7':!01q$A!&OO%A!,Hi&SAnffQ?[Q!$dU$?_Q?`QAnp+01iQ?cQ?e!xw%Y!xw-Z!%H&}!/T?,AmO2SAo!xwIoQ!/T?IAn!xw~!xw_!wq'48!x|-!s3&!$m7$Ap!#e31Ai!#Uz%q!#Tw'GQAqO3SAreQAr!#Uw+!'4;$SAs!sO+MQAsO3SAteQAt!#Ut/!#uq%Au!sR+SQAuO3SAveQAv!#Uq/]O2SAw!$0<-AwO!$0<A@[QA!+Z:01!+?i/Q1:Q4>O1SAxO2SAyfg!t+&?\O2Q!#d3$@`QA@QAyp!#]/$!sE%dO2Q@x!zn%Z!zn-[!#G&l!+]h&Al!/XP3Ax!0$i'!z;=y!z;~!z;Z!+^b1SO!+^b:!zS$SAz!#C1%@!#Bq&A!%m?2MO3SA{fQO3SA|!#D:$}!sP$!#EB%16O3SA~!#C0$SB!%{S'AfQ!sT$B1Q!s;-!%u22RO3SB2!#LV$3SB!/Uk$B4!sY/!sC$f1O2QB0fZ!vK%QB4g02KZSB5Q1UQ!sh&f1!%_E$A!%nv2!t4$6QB3O!t/$QB5Q1SQ!s8$!sZ'3Q14QB1!&%8%A}!sJ$WQA{!u=$!s}9MO3SB7QA|!s}17Q!vG$!&%W,AfL!&%W+B8ei2p2Hb!vQ$!%yh$!&C#&B8!#>w,0!#C_$M3SB9!{|&!#L4,B2fTO2SB:O1SB;O2SB<O2SB=Q1BQB!,9/$!0KO'!s%%!s5$2ZO1SB>O1SB?O1SB!/Si,SBAO2SBBg02MNSBCf0QB;O2g02NdSBD!s|$!/u4$4!s?$SBEO1QBAg02OFSBF!sV&Q2hg02P_SBGQ1Dg02Q>SBHQB:O2SBIQBG!uB$Cf0!sc$O2i2q1n!u|$qSBJg02R_SBK!uV&g02T@SBLQBI!0C~O!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%OYO1SBMO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$YSBNO2SBO!$=L2L!$=L,B!$_f-BPO3SBQeQB!$_c+f!,#@%BR!sO+QQBRO3SBSeQBS!#fP/!-Al%BT!sR+WQBTO3SBUeQBUg02TZSBVQBLQ1DQB!#}G0VO3SBWfXO2O2SBXQB!#s_&CQBXO1SBYQ!#[L$Zg02UASB[QBGQ14!st$CQ1Bg02UfSB\QBXQBY!tg&BYO2QBNQBA!s7'!sj$]O<f3O4QB!%{#0bO2SB^!#h5-B^O1O!,F{&!u$2XO3fZ!t}%_!sZ0_!#hi4N!#cd0B`!&=M0!#kO%9Q16QA!%4%'SB!%ak%SBb!&=M3S!&=M5Bc!%Y[/Az!%Y[1Bd!$sY>!$M2$SBe!tY%Be!#wc-B!#_H%!uz2`O3fbO2O2!#^q%SBffo!s|0!si$!&/X-!&tE&Bg!$O><!-{u$SB!$s`%B!%|},!tY<dO3ff!tY-p+022!s|0!/VF%Bi!t\-2!-yD%B!,cg,f9fG!#lF%fHO1QBaf?fI!$tkf!$cGFL!ze,!%O0&SBl!$?$~!$?$~!$?$?Bl!$>@`SBm!wW01Bf0!vY$!$>A7f7!y-%!$>8cSBn!$Q1/!zL7kO3fm!zL%fDp+01jp+01kp+01lp+01mp+01np+01o!$Q>&i2r!%i1%9!,M&$r!#qt3!$Q&~12di2s!tP'!sJ%s!tV%i2t5cstr!s;%!$/;$!#rC$!0[^$!$QW5QBEg02VHSBoQB:O1O6O5O!%sr$!$,b$HQB=QB!+,s$!s:&!#mc0AMO2SBpO2SBqQ1BQBp!{|&rQBC!sF&QBDQBp!#lk+!sZ%s!~`$QBF!sL'2hQBG!wk&ALO2SBtQBJQBKQ!$81$QBLQBt!#9i$!#;t1M!#;t-!#zI+LQBuO3SBveQBv!#;t+!&?P%Bw!sO+RQBwO3SBxeQBx!#;t/!$\K%By!sR+XQByO3SBzeQBzQBVQBO!#;H&IO1SB{!uw&|Q!#;C3QB\QBIQB{!#;,&{!#;>'!#;3+|!#;3/cO2SB!,b1/B}!#;3<TO3fV!#;3$~!sZ0~!#;33B`QBbQBcQ!#9e:@d!#7#$@d!#9XE\O3f^!#7},f!$d=&Bg!#9K-!''b$!#9H<!&^o%C0!s[%C!,]&-Bfp+02!0hM%QBj!#8m-!-}{$!#8j/H!#8j&I!#8j&J!#8j$BmQ!~xFgO3fi!~x/!~s8p+020!$]8/!~l~!~l9!s+$s!tJ-!~WJsQBoQAL!~R9qQBr!~R/1!'9x+!$3f'O2SC!0Q?'[!$B}7UO3!-mT%2SC!$Dx8PO3!-}t%2O2Q2jf3f1O!&UJ,C2!z4%C2!yn$O2f3!1S:$H!#44+!$F_3QO3SC3!-~<%2SC!'IX%C!#=H$!#3E4P!#3E,C5!~H+OQC5O3SC6eQC6!#3E+!&X=%C!$^/+UQC7O3SC8eQC8!#3E/!#AY%C9!sR+[QC9O3SC:eQC:!~I0eO2SC;!}m/C;!}mO!$l}$=!$;:$C<!|j-!wd$>!vD3bO3!-@N$!$I[$!sF4]O3f_!wa'SC!'IB%C=Q!0rh%<!%%T%@!t@&>!#F%2!$fc$SC!%z?%C?!~W8!tk$B!tK3fO3fh!tk,!sF4aO3fc!tk,!'I&%C@!tk'u!tX0l!#F]3m!#48Ad!x#&!%<h%CA!#FZ-!u21F!tj3jO3fl!u2,!sF4eO3fg!u2,!+p|%CB!u2&p!'-c$!t[-f!t[&C!#5J-!-ah$SCD!#5M,=fM!$oE%fN!#5M$CfO!%,@,!&1\<!&FF:TO2SCE!s:1RO2SCF!&FF/CG!sf:SO2SCH!s:&>j!s[$SCI!s^+J!s^&!sg+!s8~!s87!&Ge9!s$3Q!%{pB!%/i&8!s6'9Q14f8O2SCKf8!%0i,CLO4!sL+>p!sB1M!&H/$!%1O0!sH0N!sb,n!s@/O4SCO!%dr-!t^3!sZ%r!st1Pf3!si/!%1l\!$ivE!&Gd'!$QT$CQ!#MM&CR!sfACQQ3GQ!#M}'!&Fd\NQBl!&GJ~!&GJ%q!1?<+CS!%/k0!tA{JQ1kO1SC!}d$U!tL+VQ?9O7SCW!tOC!&HJ]pO2SCX!&B<2CY!tAw!t6%!&El-CZ!t6w!&El$CX!t6-[!t6w!&J_$!t60\!#Uwe4!z-~!z-%=O2SC]!y~+^!%pX:<O6SC_O7SC`!tb,!#3I\!1?;&CQO3SCa!tN+b!yMBa!$h6/!$o82!$o@_!%:&/i2u4__x8!s4$u!s+$!%:8&B!&GQF!%I&$!%HR%!#F%$SCcQC!&^D'!&EK%9O2SCdf:O2SCeQ1HQCdf<O2SCf!#E;%9!%Ny0CgQ!&FO'9!&FO0Ch!s>&;f<!s>0i!s>&<!sV2j!s>+=!s>0k!tr2!t^$lfDO2SCm!#Ai-!t8$2SCnO2SCoQ1BQCnQ!15A=!s+S!%<[Nu!s+$!&Go8Ap!$S7'!%<b:Q2GfM!#Cd2lO3fn!#D++!sF4qO3fs!sF%fJfKfR!#Pb&20p+021p+022p+023p+024p+025p+02jOF!zN$!#Pv5i2v2H!%,8$!0{V$h!#PV11!#P|1!0ph$T!sLB!$PT81!#QJU!%/H:!19g0OQ1S!'mP%Cpf8!$e7&!tT$!%/`,C!#P,-!+%Z%CpQ!1Ab8C1g02We!sr%!sj$!$dY,!sp/!'c|%S!'c|%!#l#%SC!+&:%Cq!-,D64!-1U3!sf$IO3SCrQ4O!sA+3K!-1L,!s-'p-0f0Q8`Q8T!-1?/!wH,EQA^!1&`%1O2f0O6Q8`g02Y?!u531Tf!1I'$C!+lj%Cs!u#6!u{%!-1?'!-13,Cr!sx&!-13=!#UB%5!$TQ%C3fUO3SCtO1SC!'Ub$3!$TB%5p+01\O!1#n+Cv!sd+fUO1Q!s6-!$TA%BWp+01[O3SCwO1SCx!sJ/!sA%!s]$!#Sd%!s9'O2QCxg02Y^SCy!sn0O6!t''!$S9,VO3SCzQCwO3O1QCyQ1SQ!s6'!$S5'!tq%!t1,3eQCu!sS$!uk'!t&8QO3SC{QCt!t&/!s6&!t&-P!t&1SC|eQC|!ua'7!v{&B2!tz%}O1SC~!v{07p!%?m$!v{+D!$WS'7fVO1Q!s6-!$X>2WO3SD1!wd%3SD2O1SD3!sW/!x#&QD0!w0'!s9'O2QD3g02[7SD4Q1UQ!sn+O6!t8'!v+-!t8$5QD2!v+$D4Q1SQ!s6'!v++!t~%!t1,3eQC~!sS$!ux'!t&/B6QC}!su-!s6'!su-Q!su1SD6eQD6Q4ZQ1SfRf:f9f8f7!1/s$!yt0]O1Q4\!s9&!,P5&p+02SO!u]$LO2SD7O1SD8!-5H/D8O1QD8Q9BQD7O!-6;$!sv&p+01D!y@$f!,74$6!w+0!t@77!t@-HO2SD9O1SD:!t@1:O1QD:!t@$9!t@%7!t@-@!vP$!t@$0!-6sISfTO2SD;!,?<+5fT!,ea&O!+&h0D!,O<3S!,?s,fU!,f@-T!-2'ZU!#8W$!%%z&T!'N?+UO2SD<!sE,!#7\50O3SD=!#5P$!#87$!-6s'SO1O1SD>!,z\0Cr!tQ6W!tQ04kQD=O2SD?!s|/D>O3SD@!,f}6!sz$!,f}$D@!,f}A!sw$!-6sLD<!wn/U!wn;<!wn@V!wn/U!wn[V!wn<VO2!sB,!wT3!wGH!,7b+SDAQ!w?7B!w?CB!w?P!+3pLp+01a!#3e$C!+3s5!s;$!+3sI!sq-D!#=N$DD!+3v9D!+eJ%D!'5^%DE!+3v9D!+eJ%D!+gW%DF!+3v9!sx+G!vM$E!$kq/!+3v6!t$+H!sW$F!sW9!&PG0!'IE3b!ue%!'7|%D!/Zm7!sY2c!sY%!19H%1O2SDL!uR&L!%LW7!tT6D!%}z%D!07F7D!,:v%!t&$!$4B%DN!t&>!sb/!uA'Of!+3S1!sO6!tQ$P!sO3!+3|$D!&gg$O!+3|0DGQDH!#g<$gO!+3|3DG!+3|$D!'3;%D!'3;&!sL'!'Rk,2A!ss%!sq'!sZ%!+3|0DD!xC/!xG%!+3%5DOQD!/[9&!~Y+DI!~R,!+3|'DR!|o&!+3|BDPQD!07%&!s[9!+3|;g!+3|&D!'{N%!+3|%DS!-7#|Sf!x9$T!#73-W!#73:T!#73?X!#73-W!#73TDA!#6}2XO2SDU!#7$aZ!sf-!#6}5V!#6}BV!#6}I!#;,9!0M4,5!vA$2!vx7U!vx@Y!vx/X!-7#ZY!#;,;YO!#;,B!-7#,!w'8[!#;,,W!w-8X!w-CX!w-H!#:}P!+d{$D!+hO6DY!#:}P!sq&!+hR%D!+hR:D!%fd%D!+hR%D!+hR:D!'UU%D!+hR%D!+hR:!sx+]!vE$!+hRD!t$+^!sW$\!#:}W!+g}$D!$-H%D!+hUBp+01g!sY%!+hX,D!+hX%D!+hXKD!%kr%D!+hX7D!+hX,D!+hX%D!+hXI!uA+!+hXB!tQ+!+hX9D!+hX7D]QD!+hX$2!+hX5D!+hX%D!+hX%D!+hX@!ss$!sq'D!+hX5D!+hXHDeQD!+hX3D!+hX6D!+hXJDfQD!+hX&D!+hXO2!+hX'D!+hX0Di!-73sSfZO2SDj!#6z-Z!-739!sL%!#6z;[!#6z-Z!-73TDW!#6l2[O2SDk!#6oB!-73+!#6o7]!#:t@l!#6lBl!#6lA!vq0Dk!vg/[!-739!sL%!vg<\!-73-[!-73W!0L0$!#:c9!%]j$!vr@W!vrA^!vrAm!-776!vr%3!vr$m!vr@!#:XP!+g_$D!+k36Dn!#:XP!sq&!+k6%D!+k6:D!+j<%D!#hZ%D!+k6:D!+j4%D!#gz%D!+k6:!sx+r!v=$!+k6D!t$+s!sW$q!#:XW!+ja$D!+hy%D!+k9Bp+01k!sY%!+k<,D!+k<%D!+k<KD!+ii%D!+k<7D!+k<,D!%}b%D!+k<I!uA+!+k<B!tQ+!+k<9D!+k<7DrQD!+k<$2!+k<5D!+k<%D!+k<%D!+k<@!ss$!sq'D!+k<5D!+k<HDzQD!+k<3D!+k<6D!+k<JD{QD!+k<&D!+k<O2!+k<'D!+k<0D~!-7CmS!/v<$!#6f+]!-7C=S!/v1$!#6m=_!1,2-^!-7:Yf_!#6m;_O2SE0!#6pB!-71+!#6p7a!#6p?E1!-7-6!#6p$6Q1[QE1!#6pA!vT-E0!vM@`!1+Y-_!-7$Yf`!vM<`O!#:<Ct!vJAb!vJA2!-6t6!vJ%7!vJ$2!vJ>!#::P!+k4$E3!#::5!s;$!#::M!sq&!$K`%E4!#::9E!+/U$SE!+n:%E5!#::9E!+&@$SE!0J`%E6!#::9!sx+!v;%5!#::C!t$+8!sW$6!#::W!+n6$E!/fv$SE:O!#::Do!sY%;!#::+E!/'1%E<!#::JE!+?T%E=!t?7E;!#::+E!,Q<%E>!#::H!uA+?!#::A!tQ+@!#::8E3!#::6E7QE8O2p+033!#::4E7!#::$E!-=$%EA!#::?!ss$!sq'!sZ%!#::0E4!#::GE?Q!x$$!#::/E9!#::5EB!#::IE@Q!wb$1O2Q!s[9!#:::!uC$2!u|$C!#::/EC!-7$mS!/xX$!#6>=b!1'~-a!-6wYfc!#6>;cO!#6>B!-6q,!#6>7e!#6>@D!-6n6!#6>$:!vn$D!#6>?!-6n?1Rfd!uP<d!uPEC!uPAf!uPAE!-6o6!uP%;!uP$E!uP<!#8fO21!#4Y$!1&X6EF!#8fO!sq'!'Vn%E!1&_:E!+T4%E!,ZW%E!1&_:E!+:[%E!0N/%E!1&_:!sx+J!v9$!1&_D!t$+K!sW$I!#8fV22!ue%!+'G%E!1&ZBp+023!sY%!1&U,E!/-K%E!1&UKE!&@2%E!1&U7E!1&U,E!#qN%E!1&UI!uA+!1&UB!tQ+!1&U9E!1&U7EJQEK!#8f$7!#8f5!1&X%E!,Uu%E!1&X@!ss$!sq'E!1&[5E!1&[HERQE!1&[3E!1&[6E!1&[JESQE!1&[&EU!#8fO7!#8f'!1&^0EV!-6{}fg!#5=;gO!#5=C!-6u+!#5=7i!#5=@W!-6r6!#5=$>!uo$W!#5==!-6r;fh!uH<h!uHE^!uHAj!uHAX!-6i6!uH%?!uH$!#pA:!#7]P5!#3P$!#p36E!#p3P!sq'!#p3%E!#p3:E!#o9%E!#p3%E!#p3:E!#o1%E!#p3%E!#p3:!sx+]!v7$!#p3D!t$+^!sW$!#p3W26!ue%!#mp%E!#p3E27!sY%!#p3,E!#p3%E!#p3KE!#n`%E!#p37E!#p3,E!#p3%E!#p3I!uA+!#p3B!tQ+!#p39E!#p37E]QE!#p3$3;!#7]5!#p3%E!#p3%E!#p3@!ss$!sq'E!#p35E!#p3HEeQE!#p33E!#p36E!#p3JEfQE!#p3&E!#p3O!uC$!#7]$!#p30Ei!-6uwfk!#55;kO!#55C!#WXAm!#55@j!-6l6!#55$!v5$Ej!#55;!u@7l!u@<l!u@Ev!u@An!sf+SEk!uC8l!-6c6!uC%C!uC$!#q#8!#7PP9!#3C$m!#7P6m!#7PP!sq&!-Cy%En!#7P:!0#l%E!#mT%Eo!#7P:!$y@$SE!#mT%Ep!#7P:!sx'q!v5$o!#7PD!t$'r!sW$p!#7PW:!ue%!/l\%EtO!#7PD;!sY%u!#7P,v!uR&v!#7PKs!u2&w!t?7Eu!#7P,!'ad%Ex!#7PI!uA'y!#7PB!tQ'z!#7P9m!#7P7qQEr!#7P$?!#7P5q!#7P%!-<o%E{!#7P@qQEr!sq'!sZ%!#7P1n!#7PHyQ!x$$!#7P0s!#7P6|!#7PJzQ!wb$1O2Q!s[9!#7P;?!#7P'}!#7P0}!-6olEk!#4z2!}g$!#4z?!-6l,!#4z7q!#7<@~!-6i6!#4w$F!uU$~!#4w9!t@:<[!t9;F0!-6_6!t9%GQ1[QF0!t96!#60P=!}{$F1!#605!s;$!#60M!sq&!{L$BQF2!#609F!13R%F3!sO&3!#609F!13R%F!#is%F4!#609!sx+5!v3$3!#60C!t$+6!sW$4!#60W>!ue%!3Tw$SF8O!#60D?!sY%9!#60+F!/m{%F:!#60JF!,N6%F;!t?7F9!#60+F!#i}%F<!#60H!uA+=!#60A!tQ+>!#608F1!#606F5QF6!#60$C!#604F5!#60$F!-<k%F?!#60?!ss$!sq'!sZ%!#600F2!#60GF=Q!x$$!#60/F7!#605F@!#60IF>Q!wb$1O2Q!s[9!#60;C!#60&FA!#60/FA!-6kc!#5@7t!#5@>!-6e6!#4&$!1$t6u!sq$SFB!st:!#4W67UQ1Sfsf[fZfYfXO!-5/7SfsO!#7x$SF!%:6%FC!%DL-!z_&!$oK0!#8^+uO2SFD!u_%!x6$!$Xe%FE!%_R+!tf0!,j|6FDf!y8$!,\+5C1!,\+/FB!sP+O!,[w0SfvO2SF!#`=$SF!#8$-!sw'!zj&!u}9t!u}+!'/>%FH!u}H!t@&!us%!#f\%FI!usOF!usK!/u^$!t;&!uz9w!u<&!ut;!#:\P!/kh$FJ!#:\6J!#:\P!sq&!-Cr%FK!#:\:!2k1$SF!$\G%FL!#:\:!+BV%F!/-|%FM!#:\:!sx'N!~I$L!#:\D!t$'O!sW$M!#:\W!/nj$F!'ZF%FQO!#:\DD!sY%R!#:\,S!uR&S!#:\K!-_t$SF!/p[7FR!#:\,!+B`%FU!#:\I!uA'V!#:\B!tQ'W!#:\9J!#:\7NQFO!#:\$H!#:\5N!#:\%!->a%FX!#:\@NQFO!sq'!sZ%!#:\1K!#:\HVQFQ!#:\3P!#:\6Y!#:\JWQF!/p@&!s[9!#:\;H!#:\'Z!#:\0Z!-4wiFGO!#5O$G!#8NMyO2SF[!#5Y,!#dX%F\!#5YN[!#5YMy!#5YAzO2SF]!#5\A!#7s:]!u@-^!u@&^!u@O]!u@Nz!u@B{O!#7s>!#7qP!/hh$F!17v6F_!#7qP!sq&!/,0%F!17}:F!#fJ%F!+LI%F!17}:F!#fJ%F!#hW%F!17}:!sx+c!{^$!17}D!t$+d!sW$b!#7qW!/kj$F!-|@%F!17xBp+02H!sY%!17s,F!-}H%F!17sKF!'P:%F!17s7Fg!#7q,!17s%F!17sI!uA+!17sB!tQ+!17s9F!17s7FcQFd!#7q$!/lE5F!17v%F!&n3%F!17v@!ss$!sq'F!17y5F!17yHFkQF!17y3F!17y6F!17yJFlQF!17y&Fn!#7qO!/lE'F!17|0F!17|b!#7N<|O2!#51,!#dS%Fp!#51M!sn%}!#4_,!#58D}!#58A~O2SFq!#5;?!#6a4q!tON~!tOAp!/[i$!tO<!#6bP!/e&$F!3/J6Fr!#6bP!sq&!%>C%F!3/Q:F!0Uj%F!3/Q%F!3/Q:F!3-O%F!'T}%F!3/Q:!sx+v!zO$!3/QD!t$+w!sW$u!#6bW!/h+$F!/i}%F!ub,!#6b<L!sY%!3/G,F!#g4%F!3/GKF!/je%F!3/G7F!3/G,F!1oz%F!3/GI!uA+!3/GB!tQ'G!3/G9F!3/G7FvQF!+6d$3!/h_5F!3/J%G!{]$BQG!3/J@!ss$!sq'!sZ%!#6b1!3/MHF~Q!x$$!#6b0!3/M6G2!#6bIG0QF!3/M&!s[9!#6b;!/h_'G!3/P0G3!-4qsSp!/fY$!#4FLp!,p0$SO2SG4!#4L?CO!#4L<g02\PQBM!sw&!1c=$SG5Q1y!%uq/G5!%uj$G6O!%tm&~QG6O3SG7eSG8QG7!%uD/!/U0$SG!%uD'p+01EQG9O3SG:eSG;QG:!sX&>J!sK/KQ>JO3SG<eSG=QG<!%uo-3TO2SG>O1SG!0tl&1CQG>!y$%@!&$dP!tw%!#PY$SGAO2SGBQ19QGA!#L&+SGCQ19Q1!/p]$pO1SGDO2SGEfC!sl0!$;$$O2SGF!%s_+!&,a%!ss-G!tL22!$18%GHO2SGI!tL$H!%t8+SGJQGEp!,Q;3!+o+$O2SGKQ!'c,-!%tu/SGL!t<23!'YV%GMO2SGN!t<$M!%s9+SGO!t<%2g!s\0!'i>$O2SGP!t<+3!''S$!sc/Qf=f|!%sy&}!%sy&~!'XDf!'6~$yO2SGR!'%O+GD!'%ODGE!'%O/!&&q4!%XM8!&&q2!'%{~!'%{&!%XsAQ!|r%!|F%!|#%G?Q!{ZMGBQG!zr%!$%^$SGSfCQGFQ!zS%GIQGJQGS!z'%GKQ!yT%GNQGO!s=%2gQGPQ!xU~8lQ3GQGR!xBDS!xB~!xB~!xB5O5!#<e,nQ<cQBMQG5Q1yO3SG!$I0%GT!#C?-!#?e$9!sR&!#7[$!,Il$SGU!s_&!$Fk-!xX$W!#6^&Q1TQG4g02^6SGXf1O!#9d0i2w1jpB112wQ1BQ2EQ!tS$!#9n+TQGUQGXQGV!s`+O!%[_%O!#D`0nQG!0Rw%GV!u6=G4!u%&Y!u%$!tw1!uS%!%A?$SGZQ!u#6!tz1V!tz34!tz$Y!tz6!tu-!+}i%GY!tu&!#]e+!wX+Z!tt&!$C1%G[!wXC!'jG$SG\!s_&]!uU<!+5_%!uRC!t'/!#p8$!t$$!ug3\!ug$]!ug6f!+T}$Oi2x2Hr!s2$x!{;'11!{2$!%fL,i2y1!4-r$y!v'+f!'mg$f~!us&SG^eQG^!#D8/!s%$p+039p+02;O2SG_f[O2!#D6'!#?J%!#D8-!,q+1!uA$!sj$6p!-6s&4Q!,r>0p+01B!,rA7!yH$!,rD,!sP%!t>-SG`!,rG6Ga!s`%2SGbO4SGc!,rJ,5Q=A!-L#$!vU$!,n/&Ga!sD$3Q14f0!sD+6SGd!%\%41DO1!$u1$SGe!s]+!u52f0!u,0!2&{/SGf!u,6!tD,QAQQ!'V+'!tG/EO1f^O2SGgO1SGh!sH%!t,%!'VG5QASQ!'V=$!'UA,!'VA+!'VG'_TSGi!s7$V!wd$EO2SGj!sK'[!s=&!u6+SGkO3O3SGl!s@&<kO2SGmO3Q!s'$!s;%4!yF$n!sP%o!tF5!ta,Gl!s`'!s'%nO3SGpQ!'W-,QAaQAbQ!'V,&!'UPKGoO<!sSMpO<O!,h-$!'Us'!s4$n!s+$!'U\,Ge!xW,G`!x632!{'0GeQ!zb73SGqeQGq!+Bu$!sO$h!s[-f!sV2SGrO2SGsQ!z'-f0O1f3!zg,t!zg0GgQGr!#P4$!{=,!sT+!%dP-2O!sK-!{'+f0!2Iw$!ta'!{2/!%PX/!tx4u!{2$!tg-v!|P53EO1p+02>!|S%wQGv!{Z;3F!sQ%?O2SGxO1SGy!sK%f_!{e,D!{e/!{gH[!zJ6!{k%!{`,!'^u$;!{]+zQ!{`%!zk4{!{L%|!s_']QG{O3SG}!{'h|!{'O}!{'LwQ1[f^!y<%!xW'Gwf^O2!s:%3SG~eQG~!za-yQ1[f_QGuO2SH0O2SH!yP0!zP$4!yz2!zM&xQH0!zM3!sQ9!xd%W!xd$3=!sZ0!z\-p+0!4aj%f`!zd9!%^4/SH!}942SH3!zi$!tU316!t?5!s/%!tE$3!zs$!tN'!sj4!{,66!s\&SH4O1SH5!zv+2@!{1&`!{1,!'g9/!{3RGz!{<LKO2SH6!{7&SH7!{:2O3SH8O3SH9O3SH:!{?,!s<%;!{?gH:!{?NH;!{?K!w;/!yU$SH<!y%%2?!zC%!{T'H<!#3_%!s=%3SH=eQH=!{W,H5!s_&@!xV$SH!x3$?Q!{Z35!{/8H4Q!sW%@!{]15!yB7p+03?!y/,A!y/&a!y/,F!y/M!s+;]QGzO3QH7!#4r4HA!sK'ZQ!xc%B!xRhA!xROB!xRK!s%1!|m$!}G&SHCf`O2QH!#:95HDQH!-3e$!wP$4!s4$SHEeQHE!+Xn%5!xJ4!-WG&6g02`>SHF!4c%+!s%s4a!&xcB!s$=SHG!#`@&!v-$;p+02=O2SH!,P~+4QHHO3SHIeQH!,P~'!vk7@p+02BO2SHJfb!#If1G!#If?SHK!t=+6QHKO3SHLeQHL!&YP1p!0$b$!&YS'H!+[|'p+01HQHMO3SHNeQHN!#bg/!$2i%HO!sU/NQHOO3SHPeQHP!sU&@_!sH/TQ@_O3SHQeQHQ!#ba/]O2SHRO!&YR,HRO1!&dAR!tk%!0zE$SH!s'$TQ19QHS!#af+!sT-!w:7Lp+02NO2SHUfn!w:2!,6d,SHV!w=8WO2!t?$WQHGO2O2fL!ti0!%gY$O!&X6,V!#cU1!uC22!+HM%HXO2SHY!t&$X!&ZE9!uC5Pp+02RO2fr!u@2!,8K,SHZ!u@8!23E%H[!u@&p+01n!ti0!&{0$!uC-2e!#d\1!uC23!+I'%H\O2SH]!t,$\!&ZV9!uC5Tp!,{C$fv!uC2[!{qB^!u@&^!u@,30!tf0!&a<$!u@-3!$-O%H!+>~-H`!+K$$F!+K$,G!#`:%!|=$!&ZgI!s%%!&Z,0g02`aSHa!s1%a!4:o$EO2SHb!&ZH&XO2O!4oQ1VO2!s7&!&Za'33!&[>%SHcO3!&Ze&Hd!t>2Q!t9$Q!t+,W!t+5!uw$e!t/'F!sC1NO2!t7+f!t7-g!t7&!t@+!s8~!s87!&[vISHh!&[yK:!&[y/:O2SHif:!&Z6-!,X0'>n!s?2!+e|,!,A51>r!t#+CK!s\23!sP1p!sE/!t]29O2SHj!sf1O4O4SHk!&[rv!#gu$3H!#gu'!#my?H!#hJ/O7SHl!&RYwLQ14Q4`O2SHm!&Rd,!#PA'Hn!t~HHn!'+i+4bO2SHo!u1-p!u1ZCSQC_O7SHq!urw!ug%!&`;'!&SoAQQ3GQ!uL+SHrO7SHs!&W5~!wO'k!wO%t!tI+u!&W::=O6SHvO7SHw!&Zrwy!&]:2Hx!t6}!&\&-Hy!&]:|!-'r'O6SHz!&`j}!t6/{!t6C!&a4D!&_6D!{{]!5#z'!zhBF!{{2|O7SH}!{{~!{{%L!&hU+H~!{s;>O6SI0O7SI1!&`/l!s+:CaQHnO3SI2!,9d,!sF%H!+%7%SI3O3!#5x%<kO2SI4O3Q!s'$4<O3SI!4^PHI5!$#W+HGO2SI6!#6g'!&a28O!+t:lui2z4__x!s^%zi2{5__x1!#z8${!s+$!&aKR!s%%!#r1&!$qV$f!/K^&SI7!sB&4`!sB,!4P=%I8!s^'!#FA$f;O2SI9f<O2SI:!%wb%Clf?O2SI;!#O8%<!-%Z0I<!s>&=!&aY0I!-&z&<f>!s>0!-&z&>f?!s>0!,2Y&?!sV2!-&z&?f@!s>0A!uN,!/K'$f;!uN+B!uN2@O2SICfHO2SID!#I`=f=f>O!4|J$IE!#I]'f!#u5@SI!-Pc%IF!#IZ&!$6R0!s+e!&c<Tz!s+${!s+$!&cH[p+01bf}p+02]p+03[fRfmp+01Kp+02Mp+02ep+02hp+02ip+02jp+02kp+02lp+02mp+03Kp+03bOJ!|>$!$'gP!&bRU!$'g;!&bxii2|6heq_O!-[Y$|i2}!s6$S!s6%}Q1HQ!5?l&!x|%eO3!#\<+5!#a`$!#sC'6p+03!$u`$p+02AQ1[fa!zQ,!#Px-F!#q$=!s$%!1jr$212AQ4[QH?O1g02b3SIG!#bf&O!{['H5p!#i3,!s_-!#k@/UO6!#q7/35O6!t%$1O1QIG!#l@'!s|'Gyf_O2QGu!sy52O!#jN$6!sy'1EO1fc!sv%Gs!sv&!#t_%!}Q1GhQ!#{r5!t/31CO1f!u#%QGb!uq$cKQ!#~D'!&_K,!$Ij+GcO!%ku%!-n,%2N!{\%A!sU8!sI+!s\'!$$S5C!$$S;DO1!u>7O1SI!/-c%2SIIO4SIJ!$$9,7!$$98!0r9'Q!$$''!1kG'!s922O!s9/!ti&7p!#w#+:O2!sH;V!xe%8!#q85!#q5$!$$C2!#pL:!#pI,9!#pI&!sb9!vZ,6!tI&SIK!tu&SIL!tx%!#jS19!s1+2;!$%;B]QA\!#iL?fQAe!#hPG!tm$!th&QIL!#g{+1!s4$SIMeQIM!#g{%2QGtQHFf2Q!#e{'G!#b}'f2QG_O3SINeQI!#cs&HDO!#f3,DO3SIOeQIO!#dt5!,-6-I!'`^'!#3;$IPO3SIQeQI!'`a&@!$HP/LQ@9O3SIReQIR!$HM&6!sH/RQ>6O3SISeQIS!#dg/[O2SIT!#dg-IT!#dgZQ!#dg$IU!#<;%U!#dd8p+03Fp+02HO2SI!/{k%IV!#cx&JQ!#eK$!sz%T!#cfA!42K%I!#dg%IW!#cc8p+03Jp+02LO2SI!2J\%IX!#bz,lQ!#dM$!s}%c!#bhA!'dS%IY!sp&Y!#be8p+03Np+02PO2SIZ!sS&Z!tE,2nQ!#cO$!s}%]!$HO1!#ag$D!#ag,E!#ag,F!'=PRHc!#_L$I[!s:-f!s:&\!s:&!sC+!s8~!s87!#_`JI]Q!,F6>!';e&CP!':z'CL!':t/I^!,F1/CO!sO,M!';62SI_!';9w!'7C1MO1!#O4+I`Q>{O7SIa!#[xZRQHrO7SIb!sgZ>z!'8g$Ic!sgC!,F#~!,F#~!,F#M3NQH|O7SId!#W3C!'4sC!'48FlQ!#R+C!#R$j!s+$!'40T?<f8O2SIeQ!,VA$57O2SIf!#Np1!sI$g!#QG$!'3K&8!-7]0I!'3K&9!-7]0I!'3K&8!#Q`1kQ?C!sA&;!sA2lQCiQ6BQ!'3S$CoQ19QCn!#O5n!'3?~!'3?1p+02Wp+03Up+01Ip+02Gp+02cp+02fp+02gp!#Nt83Ep+03`!'2j<!xV$!#Nj~!#Njo!s+$|!s+$!5Dt/!#NV5!#E`%!#NV09!#<T$;!#Mp2!#FN$IK!#Ge-IGQ!#E}'O6!#Ge0S!s7+!#H@$30!s7'!#M+&!sY+1E!25q%!#IW'fR!s4$QIIO1g02doQ!#JM'!#Kk+7!#Kk+IJ!#LB2!t2%1B!sU8!sI+!#LB'1!$o6&3pO2SIm!$h343!%mm%In!$h3,SI!-CE&!#R'%1Q!#}~,IpO3SIqp+02U!,>D'!#@q$=p!$Bx%Ir!#Fo'6QIrO3SIseQIs!$,|>Bp+02DO2SItfd!#}11I!#ZUA!'l9+8QIuO3SIveQIv!#H-5K!#Er%w!#H1%x!#GE-JQIxO3SIyeQI!$j@&>D!sH/PQ>DO3SIzeQIz!sH&?d!sH/VQ?dO3SI{eQI{!#H1/_O2SI|!#H1/|!#H1N!,aZ&2wO2SI}!#E6'!#^R$~!'_I$!+qx$!2d`&fAO2SJ0Q19fB!/-j61!%o+$SJ1O2SJ2Q19QJ1!#H3+SJ3!t4,DO2SJ4Q1!,vq&SJ5O2SJ6fR!sx0!%7Q$SJ7O2SJ8!#I7+!&W>$SJ9!t,/:!#I=2!'lg$SJ;O2SJ<!t^$!,Qq,SJ=!t^,HO2SJ>Q19fH!+yc&J?p!/i$$!sx-!'b;%J@O2SJA!#IP+!1&5%JB!t,/C!#IV2!'mG$SJ!us$E!t^$!'_-,SJF!t^,LO2SJGQ19fL!t^+Hp+036!sx0!'ag%JIO2SJJ!#Ii+!%0B%J!/$A-JLfAp+01L!#Io$Dp+01M!#Io$Gp+01N!+$Tg!/2uO!#D,~!#D,~!#D,6!-pI1SJM!+$CUJN!wF1pQ3]Q@DQ@EQ!,u`'!,uK'2|!#?jNSJO!#?[@SJPf!'tO+fSf@!yF$2np+02op+030p+031p+032p+033!,?P/!#>N4!'J48!$jU2!$kI~!$kIo!s+$!#>t%!#;W$Bf3!|~&J!$6j&!#]~%!s;$!',P$!s6$Bf5f!'J%&6SJQf0p+0!$|a$FO6Q1Bf4!s7$!'s+'!#:d$?p+02AO2SJRO2SJS!#:5'JRO3SJTeSJUQJT!#;O>Dp+02FO2SJVff!#;O1!%Jv/SJW!#;R4JXO2SJ!#=~%f:QJXO3SJZeSJ[QJZ!#;X5!$zg$SJ\!#;X$J]O2SJ^!#:o+LQJ]O3SJ_eSJ`QJ_!#;^&!tp$a!sN,RQ>FO3SJbeSJcQJb!$C/-2!#Xv%JdO2SJe!s[,XQJdO3SJfeSJgQJf!#;w/aO2SJhO1SJ!-hw'CQJh!#5q$j!#;}J!#;E$A!#:R%kQ8`!2pu&fCO2SJlQJ5!sN$8Q19QJ7!#:>-mQ8`fT!#:~/!%I7$SJnO2SJo!#:~+!&j:$SJp!sf/q!t#$A!t#$@!#9_-rQ8`p!07T$!#:J,!'t,$SJsO2SJt!#:J+!%xo%Ju!si/v!t&$J!t&$I!#9'-w!t&%3!'rz/3!'rz%JxO2SJy!#9n+!'r}%Jz!si/{!#9n$N!#9n,O!#9n,P!#\_0!'s4M>jg02fJSJ|!$?H$g!#I+$_!#E3&J}Q>!$_;$35O2SJ~!sg&!s/\!#\<9SK0!$<fD:!#[u-f8QCPO4SK!'p:+!'ps,!$;h%nf8QCK!'qo$!#\V'K2O4!'r&,!s+5>p!#\]-!tC01!s>9O4!+?B`EQ14QB@O2SK3!$5v/2a!wM$K4!$&^'!#>YA!t5?K3Q8_!$+%%K4!$+%$!s}I!#^1[!#_TE!$5a'Q?9!tXE!'m,\!-k@6!#@E[!-m|]1!tUM!sHE!+EPDm!x$}!zd&jO2SK!$2?'C_!x3-Hv!#^c4SK6!#^j~2ci2~4__p!+51$~!#5lG1Bf7f!+2_+8Q1[f!&d_-3Q1HQIgf:O2SK7Q!#_R$<!-#t=DO2fF!#]bU!s+5!#]ta!s+$~SK8!'c8$!#^$&fU!#^&&!#N`$!#^/:fP!'i^$Sp!$,J&!#F@2p+034p+035p+03jOG!x5$!#FO~!#FO~!#FO]i303Hl!si$3!s{$30i313HeqpB0131Q7YQIqO1SK9ei323Hnz!s?$!#FQ$!'jF,ImQIoQK9!xw4!#G/$HQ1IQ43O2SK:!#\/5!/jk%K;!#\/-K<!#\/1!%oK,SK=O3SK>p+01X!#\/'HC!{t+7QHCO3SK?eSK@QK?!#GR>Cp+02EO2SKAfe!#GR1J!#[{@KB!t@+9QKBO3SKCeSKDQKC!#GL5!%CJ$SKE!#GL$KF!#[:-KQKFO3SKGeSKHQKG!#Fy-1!+^r%KI!sX/QQKIO3SKJeSKKQKJ!#}f&w!sK/WQ@wO3SKLeSKMQKL!#GC/`O2SKNO1SKO!#GC+KN!w$%P!#\BM@]Q1HQ!#\-&!-?u%>!#G]%B!-OD61!'Ih$SKQO2SKRQ19QKQ!#Fu,KSQ1HQ!#[r&3wO2SKTO2fS!sk&J9O2SKUQ19QJn!s^/V!t722!/z|%K!s'$X!t7$!#}o,SKY!t7$!#[K%!-6A%!0Dm$!t7%BO2SKZ!t7$!-,j-K[!t723!2T8%K\O2SK]!t7$!3I:-K^!t7$!#Z|%!t7+37!t7'KO2SK_!t7$!34I-K`!#Go$M!#Go,N!#Go,O!#Z_f!-Qz~!-Qz~!-Qzc!->%4!#Z\SKa!wC0!-Q}$!#Z\:19f8!-=?\!#Z`8Kb!#Z`7o!#;A;!#Z`~!#Z`~!#Z`dQ!-QO,3!-M8%KcQ4E!#:4-!5~>$!%@n'012Df1!sZ&!'`J$p+02NO6!#[T/2!/r^$!#[T02!-^T$Q!#[B&Op!'q_&!#[B%O!#[B'H!/H'+9QHJO3SKdeSKeQKd!#:\>Ep+02GO2SKffg!#:\1!&+v/SKg!#:_5h!tC+;QKhO3SKieSKjQKi!#:_5N!#7Z%k!#:_%l!#9`-MQKlO3SKmeSKnQK!0-R&>G!sK/SQ>GO3SKoeSKpQK!0-N&!-:n$!sK'YQ@zO3SKqeSKrQK!0-G/3bO2SKsO1SKt!#:R,s!#6%$u!#ZoR!#9O$v!#Zo$JlQKTQ1HQKUQJ:Q8`fU!#7B&pO2SKw!#ZH+!%s[$SKx!#9q-y!sb$ZQJC!#Z8%!#8%'uO2SKz!#Z'+!'Ay%K!0,Q,SK|!se$_QJL!#Ys%!+cC&JzO2SK}!#Yf+!4>[$SK~!#8u,L0!#8u$O!#8u,P!#8u,Q!#YfL!#W~9K1!#V~7>p!/-h/!#X=0!#W^=>o!#WL~!#WL%!#WA$!/it'!#;'C!#W1J>u!#W17!#P5~012c!s+$~Q!#M0@0!#M0CTp!#lO%!#M'<6p+03k!#M0~!#M0~!#M0dp!#M%,p!#Lz'K>O1SL!691$!#Ls4K:QK<QL1!#Ls5!#8a$!&Fn0p!$CB+L!&c}$L3Q1!%nR$!+/j%!~/%3SL4f0O!4Y=/2SL5Q!+#T$1!1r0$L!$M<$!%mX$p+03@!0x7/SL7!tT3!t='p+01R!t/68!t/29Q!sj=!uF&!629,!sr1:!sr0QL7p+02gQL9Q<HQL8Q!sG0!u?$!%u[$!0y?/!sf'1SL!$WL%SL<!#=i/!&A>%L=Q4!0qa5!%';%f!s_$>Q1[Q>Q!63j62O3SL!%t;$2DQ!sP%!uY+K!sj+Q!sJ%!$Q$%!0%b&!t>/!5$J%1O2SL@!sl&L=f1O2Q4Y!u8%p!#rp,!sn$!0rc-!w,6!y0&Q<\!w}$p+01Q!#8:$3!-1A%!w?/!w<0g02gTSLAQ1QQIn!$1}$!sb%!y~$!v$6O2!wY:!wF%!#Ak+L@!#Ae%f4f2Q!#Sy$!#Re$!#R'$!#QW$!#Q8$KOQ!#PkL>fQ>g!#Pt%I}O2f=QI~QJkQ1HQKRQ!#P5%lQ19fC!$%i&LBfSQKUQ!#Or$KXQ!#OJ$>OQ19fG!sL+C!#OM$KZQ!#O2$K]QK!6ed+fKO2SLDQ19fK!sY+Ep+037QK_Q!#NTIJNQ!#|N0R!#Hl~!#Hl~!#Hl~!#Hl&f0!|Z%!#6Y0O7O6Q1BQL!$Q|&?!3kJ$LFO2e!|1/g02i2SLGQL!47o'!#4'$H!#4w1IQ<HQLHQ!#6A/!{,$<!#I3&!#7,3PO3SLJ!}q+SLK!sN$!#3i&L>!}2$!#35/!sd-QO3SLL!#4#$M!#3>06!#3>+L@QLK!|g$LGQ!t;%g02jDSLN!s5&!1%l8LIQLFO!#9\<!%wu$!#9Y$O!tl6KO3SL!4]n$!1yR,2SLQ!v>'!+2V$LRQ!#9Y/2C!#9Y1S!#8m3O!#9Y+N!t/6T!t/2UQ!sj=!uC%2!1yG-!sr0V!sr0QLSp+01UQLU!x\$TQ!sG0Q!#9Y=a!#9Y$WO2SL!,><$LY!#9\-!#OP%SLZ!#9\8!/k'%L[!x^%\!#9_%<!-zG$2DQ!s9%!uH+!1nk%2O!10A$!y0+l!#9H/Kc!#9>$]!#9>&!4YV$!13m&p!#Pl,!y:4!vj6!#9>0Np+01Mp!3&l$!#9>%!v|/!vy2A!t_$;!#99$!s]%!y^$!16N5!#99%!w95L!#S3$!#99+]!#99-!$-`$!$,F$!$+a$!$+?$!$'h$JiQ!$'CL!0;k&3wO2Q@^!#98$K!$%1$8QJm!#98-!#cA%TQJoQ!$&X'Jr!#95-!#aY+6QJtQ!$%z'JwQ1HQ!#9$&!#`n+8QJyQ!$%DHQKaQ!#Zk0!#8}&!#o%=!#8}~!#8}~!#8}~Q1BQLR!#4S%B!#8}%^!#8}0Og02k^SL_QLP!#8}0`!#4C1aQ<HQL`Q!#5e/!zq$Y!#8};LO3SLb!}X+SL!$m#$!#8}'\!#8}'\!sd6MO3SLd!~p5!#8z-]QL!'9Q$L_Q!t8%g02m0SLe!s5$!#BcABVQ1HQ!6u'$6QLXO2SLf!#kl$!s;'1[Q16g02nJSLgQ16Q1aO2SLh!#3v$SLig02ngSLjQ3yQLf!s^1Q14f!x}%I!vH$gQ!7X<$!s9%SLk!vc$SLlO1SLmO2SLn!u7$oPSLoQ3y!s%$Wp-0Q3yO2SLpQ13!s4%Q3yO3eO3SLqQB[Q!#W\%9!t?09!s=%g0306Q19!zI%O1i331y!yH$3!tV'rf6f!vt&f6O2SLsQLXQLng030TSL!#jv0!s%&[!uS1!s18!tg'!t$$g031:!ta+1]Q1[!ta&4O2i341m!tc$!#~<$qSLu!v_$!,1='!tf$vQLWQLmg032ASLw!,<\%!s%&C!s%$!tX8B!#sP'C!&@#$!up'x!{0+LlQLwQ14!sz,4h!st0CQLkg032fQ1aQ1a!sw'aO2O<O<OBO<O6f5O4SLyQLi!#7D$g033S!yL,zQ1!%2=$9!s:'!#8E&!tS$3!#s#+a!ug$!sD-6O3!z/%{!s5$4!#8FJ!#t=&!zN$!077%L|QJ0f!#_?%fBO2SL}!#8H$!sL%9!sL%~Q1HQJoQKV!sP&EO2SM0f!s5&QKxO2SM1!#aF+!'mj$SM!&<;-M3!sl$tQK[!sl&IO2SM4p!,/Z,K{O2SM!0e},!1J_$SM6!#aP,M7!so$yQK!0ZY%fMO2SM8p+03:!so'~O2SM9!#aZ+!3Em%M:!#aZ,M;!#9|$P!#9|,Q!#9|,R!$O2g!$Nh~!$Nh~!$NhAN!#s,aM<!vw01I!,Oy52{!#rmeM=!#?$-T!#>~$!#`r;7!,OS'35!,N%&2pB2135!#<~,g!u;$!#?2~!#?2^!#?+?35i364z!0<D%36i374H!s4'!x%%?i383Hi!#`}$!x6%!#?[;O3!+rD0!#NB'aQL^O2!%q`%!#?M$!%61%!&OQ+LLp!$Nn$O1O2!#Iz-1!&I\$f0O2SM>!&PS+M?O2SM@!sm3b!#Dz$!sm%!sJ%AO2SM!#bk'!&PJ$!tR$!#Nl$fd!#Ni0MC!#P<5Iwf0!tf%M>!':V-3SMD!sz+MCfK!s\&!t>&3SME!sE+<HQMEQ!sV'!tP$!#M}52YO1SMFO2SM!2C7$!#A~'!,G_5!#4I$3SMHp+01!&s`%SMI!sR/Ld!#Gy$!sB&JO2SM!#TP,!wP+2!t&6SO3SM!w`$U!sf'M!wc&KEf2O2SMNQ2Jf!sB&O!#vd%!ss9NO3SMP!#6d$!sW&QQMOO!sm$RQ2D!u}%MN!+g662!#;1$!#Ct'!%xE'1TQIwf!st$SQ2J!&<z$SMT!uX,!t&$!t$$MQMQ!ya%!%~@7MM!s/'N!s/&!uQ%!s<'Q!%w{K!&6`%!%~2,GzO3SMUO3!sB&H6QMUO3O3SMV!sU'!%~g&H6O3!sD$SMW!%w~fMV!%w~MMW!%w~J2DQMIQMT!xc%MJ!s1$!s3&K!s3%!$rF$MSQCqO2g0345!ws$!#QzA!#HP0MGO2SMXO2SMY!#HS3!,K;$MZO2SM[O2SM\Q!#HD$MX!#HD=NO1SM]O2SM^O2Q!#GT?!#G,%LsQMGQM^Q!#Fv^!#F<'LvQMFQM]Q!#F+MLxQ2YQ1!%v`'NO2O<SM_!#E:+QM\QKtQ!#~%L!#UU&!v]%`Q6rf7!#DJ%A!s;$Q!#~0'JlfUQKwQ!#}`->O!#}`$KzQ!#}8-LDp+039QK}Q!#|hHQM<Q!#=00R!#=0$!#w%<!,YcA!#U0~!#U0~B!#<`$94Hsy!#<a$!0Sf$!#<a?Q1QQK!,,0$tf1QJS!|i$Y!|i$^!|i$a!|i$e!|i&MYQ!|42M[Q!#Ph'LpO3!{uLZ!{uo1NQ!{4cM`Q!$w0,!|1$2f7Q!#ow/!$-]%!sC&SQ!$@b1!,uG%MaO2SMbQ19QMa!#K7-cQ!#^R,!#4'$!&{4$2!$w3+QH_O2QH!t[$M!t>$!-pJ$!#^4$3!-b+$G!-b+,!,tg&p+01!,tj~!,tj+l!01X+Al!$[?K!#L/~!#L/~!#L/B!%8a;!vfF!-s]'SMe!%7p2SMf!#L}%Vf0f2Q3YQ3Z!#<K%!#M1G!|e19f0!#7=$!$A<B!z'&!#MGKSMg!#MP@!#7C-Jf:f;p!%\7=2n!#eO<!#5q6!s:_!s|$!#d_K!#6MC2O6i3:3H!7~8$3!wX%3!#L7$!'Mk&M!#8:$3SMh!#IQ'!s@&A!s@'i!s@'O2SMjg035PQMhQ!s>+4!#M0$MjQ1[fc!1zq<!#pD'UO2SMk!#Ls$l!5O9+2SMmQ!$+m/1!#LF$p!%]D$!sK$6p+02d!s~,MlQLG!5P_%SMn!sq,o!sq0SMpQ<HQMoQ!t20Q!#x[42]!#xK+Mq!s>$!#rX3!&/Q%Mr!#JT$!3t>$2DQMs!sk,!$+g&SMt!#fV6!sr+!,jm%Mu!tE$MqO!#xf%!tV%SMvQLN!s3+w!#xg8Mpp!&Hv$!w<<^!#xi+Mx!1zu+2SMyQ!#rR/!w9,2B!w9-1W!w9-xQL_!2b`%SMz!sq,{!sq0SM|!w9${Q!t20Q!#jo-<U!w#9!%S%%M}!w#%~!w#+~Q<S!vm@!41Y%1O!1|1'!tz%1O2SN0QLe!s3$!$GP'p+03Ap+02CO2SN1!$Fd':QN1O3SN2eSN3QN!$|g+!s%0IVfh!$Gr'K!+H_$!$G`1N!/PA+<QN4O3SN5eSN6QN!/PA&!$G`-!,JM$SN7!$G`$N8!$Fn-NQN8O3SN9eSN:QN9!$G;&A!sK/TQ@AO3SN;eSN<QN!0+?&@{!sK/ZQ@{O3SN=eSN>QN=Q!#fO$!$Gf-dO2SN?O1SN!4lW&1CQN?O!vf$AQLzQ!#e~U!#em&L}Q!#eR$!t$%M2O2SNBQM3QM0fY!#@Q-1!+S0$O!&>=,!+E-$SN!'Z8,SN!%pn,M6O2SNEQM7Q!#e[$;!sw/3!2DJ&!#dq+!1rb%NF!#AQ,N!&{h,M:O2SNHQM;Q!#ec$=!sw0!3:|$!sw/!4}1%N!${q-NJ!#J\$S!#J\,T!#J\,U!#J\9!#`f%!#`W,p!%a7%39p+03:!#J\-!#`Z~!#`Z~!#`Z4!s+$!#`J/p!#`C]M|p!%/Q$g036eSN!#[x$!':gH!#95$NL!':g5!s;$!':gM!sq&!'ZD%NM!':g9N!+BN%N!,7[%NN!':g9N!+BN%N!+D[%NO!':g9!sx+PQ1[QN!/+|0!':g6!t$+Q!sW$!4L09!':gA!35l$N!1?@%NS!th+!u6%!':g6!,PM$NT!$AF+N!'Z:%NU!':gJN!1NF%NV!t?7NT!#8o'SNW!t&&W!':gH!uA+!8Qv7!sO2!tQ$!4L-3!':g$N!$lQ%NZO!':j0NPQNQ!#Mp$_O!':j3NP!':j$N!&xN%N!4K`@!ss$!sq'N!4K`5N!'`^/!xJ%!#={&!#hU,NXQN!#iB2!uY$!':j3N!4K`JNYQ!we$1O2QN!4K`O!uC$2!u|$!4K`0N!4K`\f:Q!~q,!~h=X!z[%^O1f;!~h3^!~h-!u+%l!&+O+!8R[$!s?$!~~@!t/&!82$%N_!~~;!#Da%N!'Vt%N`!~~;!0}E%N!'Vt%Na!~~;!sx'b!vh$!'PU,SNc!#3%:!t''d!sZ$!'W#,SNe!#3+;NNO!}K3NX!}C%!3U0%Nf!~GHNO!so5Y!so%!+?Y%Ng!~4FNP!~%?NQ!}v:!%<0%Nh!}v3bQN!'UF%^!}v6b!}v&i!tp&i!}vAbQNd!sq'!sZ%!}v2_!}v1SNj!|~;P!w@%!}y,NZ!}q2k!}qKQ!wB%!}q$!s[4SNl!t1$f;Q2[O2SNmO!}~:^!}~+n!}~1n!}~Tf9QB9!}m<W!|d%oO1f:!}m3oO1f9O3SNp!wr-l!2%J$Bf:!8]M&Nq!sE&6AQ1Bf9!s>+r!s]-!~,4!tG&!'Qn%N!'Qn&SNt!y/1zQN!55M%N!'QH%N!'QH&SNv!sR7!}-$!,$d%Nw!sR+x!uS-!}Z%!s~'y!vx$!'QF4SNz!sZ7!t-${!sZ$w!sZ6|!sZ$!}E1`!tQ%!%[1+!|l&!yr$!/wi%N!/wi6SO0!su6!8e>$O!'Z_0N!/@M$!tX$1BQO!4;s6S!#3|+!},,!}|/SO4!sG4d!sG15Q!~H,o!~H%O6O1SO7Q!~K0yQN{!~K%]O3SO8!wq1TQNy!~N%O!6>O%O!6>O&SO!%\<'!~Q2yQN{!sw&QO!6>U5N!'Q5HNb!wX%!~N-h!~N1O;!~NKd!wT%1O2Q!s[81[f:!~K%O<O2SO!%^6'!~N1!vA$>!~Q%O?f9O2SO@!|\&[QO?!~T&SOAO2SOBO2SOCO2SODO2SOEO2SOFO2SOGO2SOHO2SOIO2SOJO2SOKO2SOLO2SOMO2SONO2SOOO2SOPO2SOQO2f8QB9QNpQOQf7!s1$qQOPQ!$v3$!$tt$!$t:$!$ss$!$sT$!#kv$!1>`%rO2SOR!1>`,rO2!$:C&s!z@'SOS!s/'T!1>U0rf!-cx2OU!-cx/!sk,!zC$LSOV!#S^J!#l|'1BQ1lQ!#WI1!#X1$Sp+02UO2SOWfuO!$xL0!+S`/SOX!#Wj4O!'?A%OY!#5O%!$^v7!tM>W!#Ll$2SOZfy!tM2^!tM1[!tM6!'vE%O\!tM&p!$_w=!tP:[p!/SS$f}!tM2!'on/SO]!tM6!'uR%O^!tM,!$`k'=p!$`k+@p!$`k+Cp!$`k'fFp!#xx%OS!&M/J!&eA,!&bsD!&aXD!&_oD!&_PD!&^2D!&\kD!&[}D!&[7D!&ZID!&Y[~!&Y[+!&X=D!&V~b!'V+$lO2Q3GQ!&U}MGg037?Q14Q8lg037bQ1qO1O3SO_!&V1~!&V11!s+$!8fC$!&Ux]I7QI8Q!&U,$I;QI<QI=QI>QI?QI@QIAQIBQ!&R{+lQ!&R4$BQIF!}c'!#s8E!s+P!&R4~!&R4Ajp+01Fp!&Qw%3cfZfup!%KH&Up!%KMHSp+03j!&R7&i3;!$CT&3pB213;!#_l+!$,\/!&&]~!&&][!#a^%!u&%!%79BNqeQB9QNrQOO!#>9GORQOTQOUQ!#<zY!$nF&Op+02QO2SO!#T_%O`!#<6B6QO!#]2%OW!#;;E6QO!+q]%OZ!#:C~!#:C&!&?v,!&>kD!%^_D!&=KD!&=+~!&=+~!&=+X!&<e~!&<e-GQ!#8`C!&<e~!&<eBIeQIfQIhQIiQIjQ!&;P$!&;;5BQCn!#8<n!&;;~!&;;5ap+03_!#7n'Q!#7nIO!#7n$!&;;,!#7bQ!$=r~!$=rE!#7bPr!#7b$tQONQ!&]U4K!&]U;LO1Q!%yq5!#<>$LO2O4SOaQ<!62M'!#Zc+f0O3SO!+<5%O!7'l&!ut$Pf;!sV5QOaO3SO!7't%Oc!sW&e!#[S+p+01JO6!u?$vQOM!$%:$p!':B$4Q>!0;G$6SOdf|QNup!-:X%B9QNxQOL!sU,PQOdfxQNwf~!sF&zQOK!$yq%ML!$yd+1Tf0Q!#f@'!t,$D!tD2!#[A+!$QS,TO3SOeQ<j!s`/6g038@SOfp+01V!sg$!sR&!sk,ML!#Mm%!4K84e!uI-Nyp+01C!u3&|QO!0wp&MP!u33e!u3:P!u30L4!t{3Q!tv%!%3~,!tv0P!tv&!5Aa,SOg!ty,!vy%N{p!&?i%B9QO0QOIQ14QN}!$Sw%NNQ14Q!0y9%6SOh!%N;$W!s['!-W`+!s=$!v%%!$~^$!w3-VO3SOi!s<$!#\&+f0f3O2SO!+?u%O!+?u+012DSOk!$3z&Tp+01Yf2O2Q14Q?o!tZ'lf~!0gH&!$}\3Yp+01X!tb%3O3f2O2g039hSOm!sE2f!$-w&K!2G#+<QKAO3SOneSOoQOn!$/A8!#A1$Hp+02JO2fj!#S}1!#yH/!#Sz5!2V&+>QOpO3SOqeSOrQOq!$/\5!&_k$!$/Y$O!0&`'!xM%OsO3SOteSOuQO!0&f&!120$!sK'VQ>bO3SOveSOwQO!&B%&Bh!sK/\QBhO3SOxeSOyQOx!$/S/eO2SOzO1SO{!x0'CQOz!yl%|!%P;K8QJ!&F6+f?!vI&!56&-3O1!%#[4!sX+C!sX&i!sX1p!%#j6!s[+G!s[&m!{p/}!s^&!%#|'=p!%#|+@p!%#|+Cp!&&BaQJ|Q14QJ}!-v:/O!&%M&!s/\!&&':P!&&'?!&_7%8Q!-s}%!-sF?CPf3Q!&_@$O4SP1!&^tY>{!$H$D!'9e,SP2O!2:3~!2:3'!&`//P3!&#iG!#Ec:V!%{B0!#FT:!-p0C!#ZWE!-nTC!-mf~!-mfCC^QHv!v$-!-slWF!%Uw+CQ!%Uw-O6SP4!#I=~!#I=5B012~SP5!~]H1Hf8Q3\O2Q!%~i$Igf<O2!#IW51HQI9f!&sR+:Q=b!&^:-P6!#I[~!#I[D!s+$~SP7!#Id-1BQ16fNO2SP8!#IqG4fNf!$rI$!#IkIj!&]{W!$`T~!$`TG!s+$!$<d<5O6!#A2-QOif2O2SP9O2SP:Q1BQP!#v8&eQNXp!%Q|&2!$=?&!$t~&B9QO3QOHQ14QO1!#C+&OQ!#Bx&Rp!'%\&!#Bx/R!#Bx,LLQ!#B;1Tf2O2QOlfz!#B/;T!x2'1R!#B/&Q!#B&$!s@-f2Q!#Af$!#@U$!#?v$!#?W$!#?8$O{Q!#>kc`!#>kS!3F#-P;!#>nL!4],,SP<!#>nUQP5Q!|N1!|DI1o!|D~!|D~!|D~6QLMO2SP=Q1BQLM!|:,Yp+01E!|:<4QOGQ14!{a&OeQ4E!#KH-1!#K8,P>g03;TSP?!%NT&1!0s[,SP@O2g03<4SP!2D,&0QP@O3SPBQ7YQPBO1O2Q!sC+1QHZO3SPC!sC$CO1QP:f!,n#%!&0X'X!t//DO3SPE!$Ya'p!&``$!sF,!%&$$!#3I&!#Mw-XO3SPGf!%BZ,!$X5&!#Ou$I!s;$6SPH!#Ip%J!2a<+=QJVO3SPIeSPJQP!'mR?Ip+02KO2fk!#L['Og!#LL6P!'m@+?QPKO3SPLeSPMQP!'mC6R!#LL,PN!#KZ-QQPNO3SPOeSPPQP!'02&=}!sK/WQ=}O3SPQeSPRQP!'/u&!/Ov$!sK']QC0O3SPSeSPTQP!'/V0fO2SPUO1SPV!#LL+P!$QM$PW!#j9KUQJ!%9<&23O2SPX!$vD4PXp!$vD6!s=$!$vD'=p!$vD+@p!$vD+Cp!$vD+!+M~`!'Nx$!0pSCPXf!~,%!#3_~!#3_~!#3_7SPY!#;%5Zp!#Up'!#M^$ZQPFO2!#Y]%!sD16!}>9WO3SP[!s]$O2ef3!6/3'Ef0O1!~g$EO1!#<j/Zf3O2QPHQ!%kC-!2I0%P\!t%$Q!si$[g03<TSP]!36O$3bp+03Yf3O!~r-P\f3!tI$!u$+MO!s?%!t5%!#=H$!uA-!tq$5!uE/P[!si&i3<2N!%qV$<f0O1i3=1s!w\$13=00021112E1112qpB213=QNbp!%Y+,!#6~$5QOF!#6~+L4QP>QP?f0QIp!#6'-!s6$3SP^!vB$^!#6H2!#5c$!1+A-3SP_!sR$_O1QP=!#6W,HVO3SP`!#6E/!5+},SPa!#6E/ML!#658PHQ!y<8!#aH$p!%5C$O3SPbQPa!y<+!sD1!vu-MH!sM$!y+;`!y+2U!y+6!+[R%SPc!y+-lQP]!36e$3Q!yY0!'x1%Pd!s9$!ug,!|l%SPe!$=c&!#;D$p+03X!z<,!&0h%TO6!yw2c!yw-!uc$J!yw&b!yw-!u|-!yw5MH!si'!yq+!ylAdp!#dx$!yl-7QO!uK%!0{9&KkQ4EQ>!2xr$!3fl&It!#9{';QItO3SPfeSPgQPf!#;'>Gp!3\/$fi!#``1N!#``@P!&1x+=QPhO3SPieSPjQP!&1x6!/\+-Pk!#:H-OQPkO3SPleSPmQP!%cB&=!$hn/UQ={O3SPneSPoQP!#c%'zp+02!$sG%Pp!sX/[QP!|q$qeSPrQPqQN@QNA!&E1K\Q!/[c$!%2c&!%&/%<Q6rQ!/Zc$Kw!#HU%!%Oo$B!sI'WQNB!$hj+!-@R$!$hg+!s`$z!#HW%@IQ19fF!%&G$P!-H5%9QNE!$g`+!3is%2!'Bb-K}QJ{!#DX'!9%\$9fJ!%&c,;QNH!sj,!6bW$!$hI+!$hF$Q!$hF,R!$hF,S!%'$fMe!#X_'!$~c'!#WTM!tL01OQ!$}WNQ!%d$&!%K{7p+038!&?m~!&?m~!&?me!1V;1!zR$O2fD!1V;5N7!#Tc$!+|+%Pt!#O2&!~l$!#Gc$!#Fa$!#F&$!#Ec$!#ED$PVQ!#Dw1!$G]$AmO2!$GZ+!0ur$!2_<,AmO2SPu!$Ge'P!2KH%!$Gb/Am!$Gb2!$G_/!se,!y2$L!',`;!'Md5!%Mk&!,:G%@O2SP!$S\%P!-UB&f=!&Pm'!si0JlQMd!sr6!-L4%DO2SP!,g,%P!,g,&fBQM0QP!9xL+!#3<%!-8^$SPyO2SPzQ19QPy!$u3,P{!t66!,0}%HO2SP!-T=%P!-T=&!38T1f!t,&}O2SP!3DJ,g!s>%Q!/o#,SQ1!tk23!-Fi%Q2O2SQ3Q19QQ!+qS-Q4!tk6!-'d%LO2SQ!-Ht%Q!4ys'+02?!t00!:0m%Q6O2SQ7!#4w+!4+M$SQ8!t=/9!tn3!,nA%Q:O2SQ;!tn$!%]b-Q<!tn6!,jE$SQ=fPO2SQ!-Ff%Q!-Ff'+03A!t30!$Y>%Q?O2SQ@!tq+4!4{p%Q!/j%,SQB!2m[%!#6p$Hp!1'm%PvfKp!1'm+!#6p`!%7L]GQ!0~2'!#i?,!1W3V!#7^0!$Z\+A!6%t$!2VOBf!2VL64!yQ%WO2fTp!${''p!+C^%3<p!'<j%3>!%Fu<i3>2H!u+$3>i3?2H8!s2$?!#6o<i3@2H7!sL$!#7C$v!#7iA!1Xx~!1XxP!&?SQ2Ai3A4Hsy'pB213AQNZp!#EX+!%83&QO7eQB9QO8QO!3o+&!$,o$!$^<&f0!$i`-!s\$!sO+P!sO/QOef0!sO2g03>CSQC!sK,MLQM!}B$Dp!$^<%12g03>\SQEQ12!%7j$^O3SQFQ2?!#QM/UO3SQ!&/-%!+n1-IO2g03?3p-0QQC!#o?$g03?U!#^X$p!%r>,g03@3!u$/QL4!$l4,2Q!tS-_O3!sJ$iQLL!t@3f0O7i3B5lemma!t/$Bg03@iSQH!sl$!uS-QQFQ!uw'g03AKSQI!t,'!t?1`O3QQIf1O!/Q0-ISQJ!uV$Bh!u-&!se%`!se4aO3SQK!sh6!%{]'BQ!tm&!tO'p+03ZO2QQJf0f2f1O2i3C4Henc!yJ$C!ss&!sZ$!t$'!w\3YO3QOef2O3i3D2HtpB113Di3E3Hin!s3$Ef2Q14!ty%g03CYSQLf0!#hU$b!uj$QQLf1O!0%2%!'Lu&1:Q4?O1SQM!#=b2!tL-[O3f3O2SQ!%%y%Q!/:V&f0!9k8'Q!05w%!#M@%\f6p+03hO2SQO!:7m$Q1^f!4F@$!#M2&!:7u3O!u:$7YQA~!&Zb%6SQPg03E4!st$!22h%1!13E+QOO2Q1^f!-WV$!:9A%!&[\+!tX$9p+03kO2Q2nO!&[g&f!/Q4'[p+03Mp+02OO2SQQO!#NW&FQQQO3SQReSQSQQR!#On>R!#R`$2SQTft!#Oq'!#Zz$!#Ob2QU!t1+HQQ!|~$VeSQWQQV!#Ob5!'G<$!#Ob$QXO!#Nc,ZQQXO3SQYeSQZQQ!0Kq&@v!sK/`Q@vO3SQ[eSQ\QQ[!#Ob/!&W8%Q]!sX/fQQ]O3SQ^eSQ_QQ^!#d'/oO2SQ`O1SQ!2=e&1CQQ`!#=@$b!#P/J!#B,-!#BX$SQcO2SQdQ19QQc!#Ax-e!x<3Ep+047O2SQ!5Ir,!xD'^!t&&Q0O2SQg!#B|+!-EB$SQh!t&/i!#A424!#AZ%jO2SQk!t[$j!#Ae-l!t[3Ip+0!xC%m!t[4p!3Z#$!t^%8O2SQn!#Bl+!,vG%Qo!t,/p!t^3!-x4%QqO2SQr!t^$q!#AR-s!t^3Mp+04?O2SQt!t^73!6|J&QAO2SQu!#BY+!,|7%Qv!t,/w!#h'$X!#h',Y!#h',Z!%VM~!%VM$R!+;M/SQ!$cxC!$Qo~!$Qo{!$-uWSQ!7+50!$-_-SQy!%{rUQz!x:0!#6d+f!|\${!0L|6!z:$==!yy$!$,f'!s+GSQ|!#FN@SQ}!#FQ/\fTp+04FO2!{L$!#FD8p+03?O;SQ~!ub$!#WK:!#EF~!#EF{Q!#9|$!#8w$!#8@$!#7y$!#7M$QaQ!#7$LQdQ!#6X1Qf!&1x%!#6G&QgQ!#5w$QkQ!#5O1Qm!sR/!#5>$QnQ!#4n$QrQ!#4F1Qt!sU23BQQuQ!#3e~!#3e'!#38~!#38~!#38vc!#38=!#35UR!$:70!~~>!4?G$!xq'!#3,O!#3&AR1Q!~I~!~I~!~IA!:C+%0!:C+$i3F2b!%qj$!$10$A!%YW+!82B%6O2SR2p+03\!&AO&!#Ep%!+BE$O2SR3!#EM'DQR3O3SR4eQR!4Fm&!+jM$!#Fw%H[O3SR5eQR!%Xe6Y!#Ei,R!+2D/XQR6O3SR7eQR!,Tg0!%\1%R!%Y9/^QR8O3SR9eQR!%Y6&CC!sH/dQCCO3SR:eQR!0KR/3mO2SR!0KR/R!0KRO!s]%NCO2SR<QNDQLBf\Q!#EX$P}!#DT,R!'g`+QNFO2SR>QNGQ!&bg$>Q!#DU%!&>8-R?!sX-IO2SR@QNJQ!&bf$@Q!#CO%?!#BH,RA!#5a$V!#5a,W!#5a,X!%qo~!%qo-L!~$$!yE$B!%qo2!'ckWRC!u+019f0!#P9$!'c$CRD!%}M0L!#>5$!%Yb,!#>?1!#nWA!#n1~!#n1~!&,B+!:Hq+!#<M+R!#<E&!#T&&zp!'wB'!s6$Bf8f!&O$&Zp+02df!}P'H!#Q?+EQHUO3SREeQRE!#RG>Qp!3}1$fs!#RD+D!#RD6R!'@v'fGQRFO3SRGeQRG!#3V5Z!#3V-H!~]/YQRHO3SRIeQR!$8{&@!sH0_Q@!sH$JeQR!'AB&C!'vw/eQCDO3SRKeQRK!#3I/nO2SRL!#3I/L!#3INPzQP{QJ6f]QP~Q!#lZ$Q3QQ4Q!'sU$?QQ7Q!#k%$Q;QQ<Q!'r4$AQQ@QQB!~P%W!~P-X!~P-!#iM%RCQ!{n1SfMfNp!#fH@!{n~!{n~!{n@f0O3p!2-y&TO6Q1B!2PY$a!#\d+Tp+01cf8O2QOl!$2c&!3{H59O2SR!%a+%RM!$g0-[p+02jf8!#H8t!&'4,!'|V%!#H/31HQM4Q19f!4+J$!#r9$!#G~31HQM8Q19fM!sL,!#GuO!yh4TfNfOp!#Mg@!yh~!yh~!yh@O!#cu0L2f8O2SR!#ch%RN!$M9&O2!'=B'!+Ge$!#5%%IZO3SROeQR!$DW&O!4$M+IQOYO3SRPeQRP!#5H5!+$a%RQ!#5K%R!#4_-[QRRO3SRSeQR!1/?0!6wk%RT!sU/aQRTO3SRUeQRU!#`m/!&VK%RV!sU/gQRVO3SRWeQRW!#5e-40O2SRX!#5e/XO1O2!2U:/!{\;1HQP~Q!#Ab-!#t2&!':V%fFO2SR!%F9%R!3]?'_!#]#&!1'%%!u_%!#{8$!#~a0Q7Q!#B7-!t,+!%r=%RZfJO2SR!%ec%R[!#{g,!#yt&Qo!t3-38!$2<5Q@QRA!t35!#z8%fNO2SR!%F~%R\!#z~,!,qm&Qv!t0-4!4QS%!#Cn'!3]P+Ba!3]P+=t!}W%[!2TZ$?n!2Pa94!;1p%UO2fL!}b<p+03@!&?jA!#vm~!#vm~12Ap!2a\&VO!#ne/!$Ah%!sA$b!{}$O3O3!#8[$m!s@2!#8/v!$Zo'!$=W&o!$\%1!#YG;fI!sX%23!sX1!#YM?fM!s[&7!s[4!#8\N!$h1D!$r?,!$qIDP!#XwC!$&G9P3!0bdG!0a]D!$oZ~!$oZ~!$oZ6!%9L,!$nE~!$nE6SR]!y1E3\Q!$n2$9O2!%8f8!$n5$CO2Q!$mw~!$mwFSR^!%8WR>fT!$dF$]p!$@J&:!#6t>44OE!wF$!$md~!$md~!$mdH!#~V-`O3SR_!#Ao$!%Gs%R!6ST&ei3G4Hb!'m}%Gi3H4Hfnz!s4$Hi3I3Hb1pB013Ii3J3Hb!uN$3J!uH=!$%I2ZO3QQGQQLf2O1O3!$OI$D!s+$E!v<$0f0O!'-=$!$%M+FKSRa!t2%p+03d!$%O$Ra!$&v$!$%Q$!ud$g03GfSRb!,$~'g03IESR!/7~/!#p+%!s8$Bf!7g`$!sD&!vP:]O!'CY$[g03JdSRdQ4Cf!,Fg$O1g03LESReO!-n@/SR!%w1%R!%w1&!t+0PGg03McSRgQ4C!;,Z-!#\G$!-N[%R!-N[&!,z#,Rb!9~U+!uN0Rbf!/`2$f6!s?$!ue2!sB+!ueEa!ue'Q!u`%8!,II$RiO1Q!u^5!%6\%Rj!u^7!s}/\O3SRkQ!ui%7!ui3!7>e%R!7>e&!$Eh&f0!uS&!9py%9!uS+Cd!s6%!uG,?DQ1Bf:!s8$!uW?eO3SRm!uZ0<!x<&!uW6!/21%Rn!uW7R_!uG&;!uG3!/2?%Ro!x2/ClQ!9\5$!&5^$O?Q4Cf?!v~&p!#g%/Up!3C/%R!2;?+NQRqO3SRreQRr!#[7>Zp!2xS%Rsf|!$WK1!-WM/!#[I5!$Xb+PQRtO3SRueQRu!#M#5c!#[I-!$-?/bQRvO3SRweQRw!#[#&?!sH/hQC?O3SRxeQR!1@i/3!$D>%Ry!sU/nQRyO3SRzeQRz!#Lo/7O2SR{!#Lo/{O1!+t8X!$FR%R|O2Q19QR|!#L;0!sQ%4CfL!wx&}!sN&}QQM!xP$!4'H0!%uN$O!#Jz+20!#M95!sX-3!4rL%R~!t#&~!#LW0!tO+P!tO%S0!sN%S!#eu$!#MN$!sx1>Q1!&BI1?!#MX5!sX-46!wF%S1!t&&!44I,!tR0T!tR&!t'&S2!tR,3J!sx0!52L$!tR-49!#Mz7`!#Fu,a!#Fu,b!#jg~!#jg'!2NZ'!;Ix&2c!,dK%S3!->[,!#GQA!t4?!2Oh%F!srJ!&^9~!&^9~!&^97!$srD!:vu%FQ44O3SS4!%krGS4Q3lQ!#o]'!%Yy4!$NN`Bf0QS!#?3$Q2Ef1O2!&^f8!{T%R!1[b%Ri!{q'!#GYi!#a0-[fQfRp!+d/%3Cp!+Oh%!+l/$Fp+03G!#a0~!#a0~!#a0E!w1+dQRpO1SS5!#4+%!,pe$;Q2BO1SS6O1SS7O!#@w-g03PaSS8g03R<SS9QS5O2SS:Q1[QRp!#4z%;!st&;Q1[QS:!$_J%!s[$ScSS<!s[&=O!&+g&1BQS=!0uh%!tq54Cf@!t$&>O1SS!1EH%S?Q!tk2QS8QS9QS?O2SS@!tK$>!s_&!1Cp%SA!s<$@!ta+QS<!sV&B!t\0B!t\&!tZ0!#A71jO3SSC!#A7/A!#A7;S!0ax%SD!#A77m!#A7%@!#A71S!/0G%SE!#FC4!v<+B!tD&SS!,G0%SF!v9:!sV%C!v3&GO1SSHO2SSI!v5$G!s>&!$lG$QSJ!s<$I!vK1!sV$K!vK0K!vK&g03UK!t/%!u<+SS!%,`&R!2VP+SQRsO3SSMeQSM!#B`>_p+02aO2SSNp!7=~%!#Bc-f!#Bc@S!,tP'fUQSOO3SSPeQS!#hd6h!#Bc,S!$L6'p+01gQSQO3SSReQSR!#ha/!&9U%SS!sU/mQSSO3SSTeQST!#Bp/!;lS%SU!sU-23QSUO3SSVeQSV!#Bp/<O2SSW!#Bp-SW!#BpTRdQS0O1SS!,64%SX!y0$!sG,4Cf!%\h-S!,5j%SY!#J0%!8Yt'!yQ%R!z%&!sL%!s:%S!{['!t$1!#C2$6!#D;$S!,6=%SZ!#D;9!$~y-S!,t,%S[!tS'!1o6/!5W,%O!#A@+29!#D@A!4|W%S\!t#&\!#D@9!%86-S]!sS&]!tT&p!5,v$!s}-G!#DE3H!#DEA!7AR%S!,tE%S^!#DE9!/fx,SS_!sS&_!tW,3S!s}0A!#DJ3B!#DJ2Ap!0G[$!$vz'j!$vz,k!#DJ~!#DJ,4B!#C<I!$?b~!$?b~!$?bA!#C^e3RO3SS`!#C^H`!8A=/!#C^v4!;Pr&!#Xp%!#CcA4C!5Q2-SSa!{A&a!{A'!#CrucfUfVp!,XX&Lp!$]J%3Np!%tk&P!$}/~!$}/~!$}/dO!#BM1gQSLO1SS!3sp%Sb!'fW%!#?0-g03W0SScQSbO2SSdQ1[QS!+<%,SS!2$N%Se!sA$d!#D0-XUSSf!s`&g!#?,/g!#D09gQ4Cf!-Kv,SShO1SS!#JE%Si!tp6QScQSiO2SSj!tP$!%P1-Sk!s_&k!sA$j!#@m,f!s[&l!tf0l!#D:EoO3SS!#^K0F!#D:<!#^K%S!#^K7SC!ui&E!#D:2!#^K%So!#D:8!s[$!,]<-1SS!8^n%Sp!vC:!s[%!-8^,SSqO1SSrO2SSs!v?$!0WV,SSt!sv&t!sA$s!vZ1!s[$u!vZ0u!vZ'B9!vZ;22O3SSv!vZ0I!vZ9SSwO2SS!%$\%Sx!#d[BmO3SSy!u[&H!v81zO2SS!/#B%S!/gP'!$kL,QSw!#Bf'|!$kM'QSw!$kNCQPg03Z;!sd$fIfHfGO!$[Y-QS|O2Q1^!uh0J!uh;}!$kd<!sg,R}!s`6~p!$cW$!$l&=ap!1y|%T!%NC'fZQT0O3ST1eST2QT1!#Hn>fp+02!7}D%I!#Hk'O!9;V$!#H\1T!$M[+\QT3O3ST4eST5QT4!#H_5o!#H_,T!$M?/nQT6O3ST7eST8QT!$MB/!60W%ST!,YY-24QT9O3ST:eST;QT:!#He/!5ZI%T<!sX/:QT<O3ST=eST>QT=!#Hh/CO2ST?O1ST!'#7,T!'#7$TA!#HnQ!zY$!3LC-1STBO2STCQ19QT!+[Q$STD!xi<4CfX!#Of&TE!xs3TFp+04KO2ST!~C-!x{'?!tT,S]O1STHO2STIQ19!tg&Y!tg1J!t\&K!u7-!tP$[!tP+LO2STM!u2$LQS7O2STN!u2?\!s`+O!u24Pp+04OO2STQ!u25!tO1]!sm+RO2STSQ!#Kd'^!s@+T!t^&U!#36,!yK$!-qd%TVO2STW!u2$V!#Jj+STX!u7?`!t-+Y!u74Zp+04!t%$[!u75z!tR0!-pc%T\O2ST!,\C+2!-mq$ST^!t_/_!u823!-Gy%T`O2STa!u8$`!#KK+STb!u8?d!u8+c!u84dp+04!t%$e!u84p!/$q$!tU-!&x{%TfO2ST!$sH+3!+ed%Th!tb/!$sH24!+?q%TjO2STk!u;$!8zQ-Tl!u;?h!u;+m!u;4np+04[O2STo!u;73^!tU0!'#H%TpO2STq!u;+4!5J@%Tr!tb/sfEp+024!%5x+25!#Mn$Kp!06I$Q=tQQzQ!$kX2!u30o!u3+t!u32p+04bO2fUp+03Vp!&\p%3Xp+03Yp!#tR%3[O;STu!#FA>3>p!%3?Ap!%39~!%39~!%39IQ!#:k$!#9f$!#9/$!#8[$!#8/$T@Q!#7bLTCQ!#781TG!$lq/?QTIQ!#5}$TMQ!#5X1TQ!sR0HQTSQ!#4C$TWQ!#3s1T[!sR0zQT]Q!~]%TaQ!~52TeQ!$mq1\QTgQ!|w%TkQ!|O2To!sU23^QTqQ!{9JR0QR1Q!z3~!z3~!z3~!z32!$h[0!s:$!t&%!$hU+4!73u%TvQSwO2STwp+040QS!#~0&S!%k0'fXQSNO3STxeSTyQTx!#By>dp+02f!#By$G!#df1k!#=m,!#C06!+b;'fZQTzO3ST{eST|QT{!#C0/Q=!#B~%!%lU/lQT}O3ST~eSU0QT~!#B~/!%+T%U1!sX-22QU1O3SU2eSU3QU2!#B~/!6W4$SU4!sX/8QU4O3SU5eSU6QU5!#B~/AO2SU7O1SU!,<;'CQU7O1O2SU9!#B~SS[O1SU:O2SU;Q19QU!4+f$SU!26C0!#7s'V!#I@&!%7~$!#9}'U=O2!sf$=!$Wn&=Q!#Cl$!#BJ$!4jr-1SU!+<m$SU?!#BJ2Y!#8{&U@O2SUA!sz$@!#@j$UB!tb9Z!sZ+C!te4!5`3%UD!te'FQ!#CG%O!s{&E!#Ag2!5pp$SUFO2SUG!sd$F!#@-,UH!tT3TT!tE4!5_u%U!$ZQ&fxQ!#BZ$!t1%!/G-%UJ!s~/K!#A-2!4'F%ULO2SU!u'$UL!#?J,UN!v,9b!wi;O!tc&O!$\6,ZQ!#B0$!t@%!4AL%UP!t5/Q!#@Y2!:/3$SURO2SUS!sy$R!#>u,UT!tf9f!tf;!,}'%UU!$]P,\Q!#A[$!t@%!+Y[$SU!9}U,SUW!#7q$2!#7q,3!#7q,4!$p%~!$p%3S7!$+-LN!#f|~!#f|~!#f|y!-H>/FQRBO3!#g/$UX!#g/GUX!wN$m!#g/kSUY!yN019f0!#r^$!'cK:!{T-f8!{G4!#r}%UZ!{G'!#g-iSU[!#HF-!|u%m!|u&!%eG&Tp!$>$%!#H03!#g>@3?!#@N$!#?-1!&m;2!1}L~!1}L50!&nUm!$vbF!xG%S!46~%Sw!$vk8TwQ!$vk/Q!+Ce$B!#5V/K!#^C9U\f!$w--38QS}!#]^/`p!2li%U!%Gv'fYQU]O3SU^eSU_QU^!#Ac>ep+02!5g4%H!#Ac1l!tW/`!#Af6U!+B{'f[QUaO3SUbeSUcQUb!#]p5n!#]p,U!,nD/mQUdO3SUeeSUfQUe!#Ap/!%b:%UgO!#~}/UgO3SUheSUiQUh!#Ap/!69f%Uj!sX/9QUjO3SUkeSUlQUk!#Ap/BO2SUmO1SUn!#Ap,m!uq%o!#]pVU!#@c0pO2SUq!~H$!#h`$SUr!#;Q8W!#;Q:!4?U%Us!#>v&!9U~&U>O2SUtQ19QT!,9N$SUu!t',UCO2SUv!sb$C!#@g%w!#@63L!t>4x!t>&x!t>'!3P1$6QTOO2SUy!t>$R!sw&z!#A`2!/_d%U{O2SU|!so${!#@`-}!ut9_!#C6'~!t_3V!$ED%V0!t_'y!uX'JO2SV1!t_$\!t3-V!$%E3!3`2%V3O2SV4!st$3!#@^,V5!td9c!wZ:V6!ta&6!#Am,!+I9%QUPO2SV7!td$f!t3/8!#Ak2!1k0%V9O2SV:!sw$9!#@\,V;!td9g!td;<!td&<!#Ak,!%mf&UVO2SV=!td$!9Sh,SV>!#Ai$3!#Ai,4!#Ai,5!#Ai$UYQ!#9O6n!#9O1!#ZT<!#9O~!#9O~!#9O~!#9O9!$OE%S!5#%$O2e!%$_%25p+01h!&-2$S}!wd%!%$`/27QU\!%$a-!$uL$!%U0%V?!%$n3QS~O2SV!2[v%V!6}z&!uk$[p+03>QU\!#\7t!#432E!{14!$?e%VA!~R'!#\O3!sj3O!sj4!4r4%VB!sj'!#\g3!sj3Y!sj4!0IB%V!+y0&!#]#4!sj3c!sj4!#P~%VD!#33,!#]?3!sm3m!sm4E!sm&E!~<-!#]WN!}y4Tt!}m'!#e>=!}m~!}m~!}m~!}m;U!$;q%U\!}m'O!#}>0V?!sJ$SV!':F%VF!%+e5!#B|$bp+02dO2SV!,@i'f[QVGO3SVHeSVIQVH!#Cd>gp+02i!#Cd$J!#Cd1!0ez1!#Ca2V!,DR+]QVJO3SVKeSVLQVK!#Ca4!$\G&<fO3SVMO!#Ca,oQVMO3SVNeSVOQV!/:o/!7&s&V!-UP-25QVPO3SVQeSVRQV!4os/3!#aj%V!$Di-2;QVSO3SVTeSVUQV!4ov/4DO2SVVO1SV!4ov,V!4ov$VX!%,~JUtQU!%+w54!#|3$!w;&U@!$-q4V!%-<%V!%-<'!#|&&TJO2SVZQ!#^F'!'ND-1SV[!#CQ$V\!tN$yQ!#\|/!tN'!:c|%V]!#36&R!tQ6!'L+%V^!tQ'I!tQ'TO2SV_!zm$~!#CP$V`Q1HQV1Q!#\b/!t='D!ue/!#>9$a!#L%8O2SV!'hB%V!5e[&f!&vY&T^O2SVbQ!#^3'!4ST%!#CA,c!tU$7Q!#\Q/!tU'H!tU5e!tU=!1%k%V!1%k'!&?$$!tX%hO2SVe!tX+3!'rz$!#C5-f!tX$=QUW!tX6L!tX5i!tX=!'he%V!'he'!+-+$!tX%rO2SVh!tX+4!1=a$!#C%-i!#8-$!#7z%H!#7z+!#8-$7!%2&BS!t{5p!t{;!&'A$!#8Z7p+03\!%2L@!#og9!#7E1!#og9!#7k2!#og8!sL3!#og8!sL3!#og8!#8_u!s+$A!w]$p+01j!%3@6!sA$!+:,$5O3O3!#C;%m!sA2!#BYw!#WF+F!%24%!/kk-!#wq@T!'0I%2G!sY2!#wx<TZ!sY&K!sY2!#x#<Td!sY&O!sY1p!#x-?Tn!s\&S!s\4!#A\N!&u^E!%4V/!'#o5!'#W/!s6'Hjf9!,Q%-f9!,R:+!s?1!/@R<!sz'!sa+n!sa2!/@W1r!sE/!s\+CK!s\1!-',d!//5&3RO3SVjQ3GQ!/>A,!#ioA!&|Z9S!'$B^Hu!'$BG!']%~!']%~!']%6!'+dc|!#nj+!'$tcVj!'$t+Hn!'$t0!#kN2O!'\fx!'\`U!#ep%!&8q$!#3K+f2O2QCeQCfQ!2mO$ChQCiQCjQCkQCm!#4,%!sa%:!++#$!sa'Q!;aI$!#4=+!%nLX!s+5!%:?T!'\w$!'Ks_ZQReQTtfTp+029p!'\>&V!#>n>4P!&wf@!#PO90!#POG!$VM~!$VM~!$VM0!%;:=24!#>Z%SVk!#Dp%k!#Dp%!%;0%!s+$H!#[I&cQSzp!$N@%Vl!$Ml$[Tp!$Ml:VlO2Q!#m@$!#l%$!#kJ$!#jv$!#jJ$UnQ!#i}LUqQU!7Vc-cQTBp+04JO!$75'>QUtQ!#hs$UvQUw!sT0V!yH$N!sT,GQUyQ!#h1$U|QU}!sT0!#MR$^!#MR0mp+04R!sh,yQV1Q!#g5$V4QV5!sh6b!sh1np+04VO!$8c-[QV7Q!#f<$V:QV;!sk6f!sk1op+04Z!sk/3]QV=Q!#eCI!#4E-!&#l~!&#l~!&#l~!&#lLF!&#lo!w_0!&#i<!&#f$!&#an!#O</!z2'm!z21pp+04a!#O#&!#kO=!#O#V!$?h~!$?h~!$?hU!s+$!$?T0WO2QSzO2SVqp+03oQSzQ!$?5$!$=y$!$=L$!$<x$!$<L$U8Q!$<#LU;Q!$;a$UqQUr!$;,&!#\e$UAQ!$:A$VZQTK!$9b&!#[Y$UGQU!$fu3]!y+1!+-&%Vr!,Q-&xQTW!#[&%UMQ!$8>-!sf%a!sf1!#ys%Vs!,QK,ZQTa!#Z>%USQ!$7A-!si%e!si1!$d0%Vt!,Qh,\QTkQ!$6lI!,Qh2!t4&!$$4,O1fD!sq$!$-Wr!#?n~!#?n~!#?nU!x3,S!5=P%SzQ!=;M,!#;;+Vq!$-W1oQ!#Ge$!w^%J!xl1uf!$-G&kp+02:!sL&I!sL1v!#?nt!#X@&O2!#?\4!ub+V[O2QV\O2!#?R4!sJ,!&nz%Vm!|R'!#?<3!sR,n!sR&n!|>-!#>~3!sU,!%m:%Vo!|&-!#>hN!|&4Vp!{q'!#|yq!{q~!{q~!{qY!#|&,4!%KO$Q!-6}2QVu!#Ce+B01!,<c$Rp!&nT$!',<$30O6!#}O$0p+01e!#}O$Vv!s8$!#}O12!sw%!#}O1!%s<$SVw!#}O4!|U%!#_<-1O2SV!$rH%Vx!#}`-lp+02@QVu!#}`wUtQU?!#}8?!tz%[!~Q1y!{a&y!|d'!#}4<!sf%_!sf1!#4T%Vz!sf'!#}0<!sf%c!sf1{!sf&{!}`-!#}+<!si%g!si1!%Sv%V|!}t-!#}$N!#:x9n!t41}!~0'!#}<q!~0~!~0~!~0XO!#|x1w!||$SV!+Pk%V~!#XG&O2O2Q!#|M$!#{9$!#zZ$!#z-$!#yZ$VWQ!#y51!#:%>!#y583!22K$QTHO2SW!+Wi$QW0!#xx+VZQ!#xN?3!1GC$QRgQS_!~X$W1!sl&1!#x;+V_Q!#w}?!$Ud%!z5&`!#3R1W!%#y%W2!#wm+VbQ!#wH?!$o7%!sx&d!sx3!%QI%W3!#w8/VeQ!#vk?3V!s{/h!s{3!1^v%W4!#v[/VhQ!#v6-!}<'6!}<-!#v6%!5Ru6L[!t<&o!t<1!#utw!{}2!#Ms~!#Ms~!#MsLp!3NR%1g!#ut7!y,$1!#;l$3O3!#;`%m!sA2!#:mw!#=z'U>!#sU%!8o4-!#ut@Vy!sY&B!sY2!#ut<Vz!sY&F!sY2!#ut<V{!sY&J!sY1p!#ut?V|!s\&N!s\4!$o'P]Q!%z{TUQV}!#g\R!%z|?!#g\~!#g\~!#g\}Sm!#:q$W!'62%W5!#gO6!4$#%Oi3K3Hdc!vd$K!t|+!0oi43L1!ti$3L!s^'M2H!s]%M!s]=!tq$yi3N3Hd!%|e$Ni3O3Hd!#55$O!v=2!$'12Ai3P3H!6Gb$3Pi3Q3Hl!s`%Q!s`C!sF=Q2?QRkQP[QRa!:_8$!%}\1i3R4di!=WT$3Ri3S3len!s3$!#6a&0112D!'NH&02113S13R!sC%!vC$!%~N-DO2!+2a,!+4c/O:QOC!'0#/!#IP01_O2SW!%{?$QW6!#I?-!5J/-\QQMp!0NJ$!%;r+QM!se&!%zG'!%;u8Q3WQ1]QW!4&S&]Q3XQW7!:b]$!s4%!%;C4!t>%_!%:~0!tf$0Q2k!sE&!$9&%16!sX,^O2O2Q!'Pm$!'O\$!'N}$!'N^$!'N2U!+MA$!tl8lO!#v~/!#lt$!+MA3!sa740!sa6p+!+MP5!sd84!sd9!+M_NQ!#lf`!$lr,!&vPV!tL01IQ!&uIB!%0l1!u|%;!&Cu%!-Dj>!&Cu~!&Cu~!&CuCQW7!/}:-QQMuQQMO2SW8p+03QQQM!+V;G!%~@U!3OE$SW9O2Q19QW!/PM,!sQ,!tZ%:Q19QQ!&T@&SW;fQQKR!-9[%MbQMcQW;p+023QKX!-9O%!t9-3!4Ob%W!$[s%W<!$?P+!s_%35QK]QJ!&CZ%K!{Y-L!{Y-M!{Y%!'ksC!$r`[!&g:,!sS?RB!$rG1!'la;W;!'la&SW=!y2-!z|/!$Q:~!$Q:~Q!y,+!$nJ7W8!#fq0!%#2'!&f7'QQMf0O2SW!}&%Zp+02YQQMQ!,L1$!,K;$!,JY$!,J:$!,Is$!&ch-cO2SW?!%kF-W?!yl$!{vJJ2QJ3QW;fRQJ8Q!/Y'$J<QJ=!{6&4QJAQ!/Wb$JEQJF!zl&6QJJQJL!zl%L!zl-M!zl-!/VA%!xf~!xf~!xf;!&c-&Vp+01I!#b|$QM!s8$!#b|01X!$\;$!#b|1!7]`%W@!#@R4!#3q$!%c0%WA!$aM22_QQM!#>PtW;!#>%4!xj%!#=Z3!xj%!#=3N!xj~!xj~!xj;O!#^P0W@!wy&!4A4%WB!$\J/!+4'F!$X_I!-L>'!tJ+Mk!tJ&!<<Y%WC!#\^&!-LR6!#[a1!#:+&D!sj&!%}T%WE!#\P,!-Ls6!sm2!/b5$!sj&!$_F%WF!#\?,!+4K3!&^S&!+iz%!+4K'!$SO9RZ!t'$!&^J$!-M@=!#ASV1!#ASG1!#ASG1!#ASzp!+Uo&K!&^J7!sA$W!#4&$3O3!#3v%m!sA2!#3<w!#;+'QMQ!+:d$!#JO=QMQ!+:P'!#J8=QMQU`!#IyU!$E@A!$PG:!$O?%!6Og&!6P>$!$O1-n!7fx2!$N~-f1Q!7f+G!#A}B!&=zM!#C]9I`!6NnG!7cDD!+r1~!+r1~!+r16!7\u,!$:bVRBQ8_Q!>]z'!$MX~!$MLOW>QIeQ?=!/Nk5?E!|U,=X!$Le~!$Le<!$LY_3!&_s$Rp!,wu&o!#8E?i!7Zo&!#6S,!#?HD!#c%~!#c%vQG!#<N%!3&l%W!;qu&e!sM3!#]Y$!3&j%WH!$Ky7!#_90=QOB!#_90!,F^2f0!,R0,W6O2Q!,Qh:f1!,Qg+!,QQ7NlO2QNm!#_z-!+n>+!,G~3Oe!'hP'Q1TQO!<q5%WI!tQ>QQG!tR+SWJQ!,S$Jf1!,S#>!u+7KE!u+;QL4!vM+IO2SWK!t}$SWL!tH,WJQ1[QPe!,IR+WM!txIQLJ!ty+SWNQ!s^8!t|1!$xf$!+t$$!t~'!t[/!v]0!&dP$O!,KI&Kkf!,KI/W!<SS?WNQ!sG8!t^+6!t^,P!t^Ip!+q|%1O2!t&6SWP!vE<!u@+!taF<gQ!+z1%!x?-WKQ!,O01O!<w\4!tO>p!+X5%!u1;Q!tU/!0Ye'!2RY-\!{h'2SWRQLG!'r6%SWS!s\&2Q!-%g/WT!sc-c!sc-UQL_!-|%1Q!,~6-!#W4'!{4-f0!z~$!uz&Kg!ue,!u01!0Z%'[QWTQLGQM!%@%$SWV!s}&3!uO;!~-$WQLGQQG!tj7!-,$$!|T%X!'pJ&!-#%%]g03\mQ1[QR!$Fv,SW!%2i$SWZO2SW[!#kk$g03]JSW\QWZO3SW]!#ks%W\Q1!6yL%QWH!u7$G!#m%$f0g03]jQ4CQQMQWYO2!#m#5SW^O!-$e&0!-NF/WG!-N#+Q!-My5!-Mm'YQAWO3SW_!-M<fAY!-M<MW_!-M<4SW`!s7$!-M?1TQOe!vs&a!vC$!-fE$SWb!0\w'QWIQ!s5%WZ!#fI-!sg'ML!#7c%cQWVO3SWdeQWd!+ac%WI!y<A`O2SWe!{e$i!y<<SWfQ!#;@$[QW!3%K$!-S$6Wf!s/'HQ!0`MD]!0`MBf!va5g!va6WXQWXO3!u:%!vj%!vD-!ug,QQMr!~?%hQ!~B<ig03_KSWj!~<$p+03]!}+%!#MK$Q!5v0-!}I$WcO2QWi!#tR%!-300M}!t>%kQL_QLJ!s3%l!#3&7!sw$!/+N+H!98:04!#4$4!x_$mQ!su:SWng03`hSWop!&R^%3^!#4U$!u?0BQWn!${D+!-9^$!#R%s!#=^1!zD7mO2SWpQLG!&6v/cO3SWq!#4j<!v34!sm$rQL_!sm0^O3SWs!#7E?!&8>0bO3SWt!|c$!#7I'O!8g&$!#:'6Wqp+01e!#=q/RQ!#=q1u!#;m5!ss8sp!9Oz$!#:x$!s]71[fIQ2[O2!,GV7!w3D4!t^$v!w33gO3SWw!w3M!sm%xQL_QWt!v{NfO3SWy!v{2[!v{=wp+01i!v{01Rp!-sA'!w,2z!w,Ktp!9DH$!w,%z!w,9M!w,&!#YM7!w0F5O2SW{!w03kO3SW|!w0N!sm$}!w0$y!w0BSC!vx2]!vx=|p+01m!vx6d!vx7~!vxKyp+01!5&u&!s]81[fQ!vx,!#\xm!s%A!,0y1!,0v'He!1K<'!5$T'!1L:'CFQCIO3O3SX!$=N$35O2SX1!st&!s/\!,1E9!%0QKA!1HJ%;O2SX2!1Iu,!sM9@O2!/Z~2!#_t1HjfA!#_t,6!sQ0!t^>!t,$>O2!sd0!tE'<O2SX3O4f5!tf5!se-?!se1!%1m5!s^4!s6&=!sh&AO!/^/$!#bK&Hi!sw3!#b%aC]!%+++!s+A?1QK4O3!0lH,JQB>O!-n8$X4O3QI3!1:O&!1:T'!#c$J!%3yD3F!1<0$X5Q!7~V+;QS!>eo$X6!t8mK5Q?7!6_F%!s7$X4Q8l!uBi!1JD$!t6&!s}mX6!s},?1!s}P!,97dCTO1!%3V+!1BK9CO6!t[~!t[&B?!tVDD!tVG!5+A];Q1J!6=?$X!&0a$X8Q8_Q!1N['!8%Nx!t3%!}P+!tI'9!tC~4QHtQ8_QX8!uP~4QX9!t3~!t31!wj~!vM-!wZM!{tcX7!{tDE!{t1!#7+E!s+-I2!s5'LQ14Q2CO2QI!#>+$K5O3!#6C1C]!sN'[O2!%>a+8!s$=!%>gu{i3T5__x1!$Kv$Ti3U!s5$2!s5$Ui3V!s5$!+ME$Vi3W!s5$4!s5$Wi3X!s5$5!s5$Xi3Y!s5$!+SV$Yi3Z!s5$!+V[$Z!t=$!1LZX!s%83Q14!-}l%!s%0f8f=!1IJ$Q!#bP$3!#GM$!%`w0!,Xa+[f1f3O2SX:fA!+Kv%[f6f7O2!3c?%Bf4!3ek%BfD!3v^'1!&o%+C!'eH$!s<2B!+c&$!tw&B!1L</!s;&CfB!s;5BfD!s;5DfE!s;5E!sP7EfF!s;0!tb0DO2!>J#$!#L@2f>f?!+g-%X;Q!#f-0f!=>I3!uR$C!#IV$D!#IV&!#ur`!s+;!%CqZ{pB113T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zp!#vn?!#[,-Tvf0O2SX<QLGQS!s3&=!#OB7p+01!39r'p+02!7H:4p+03b!#w]&fX!#Mz7Syp+01o!#Ny5!:ow6X>!#NB2!s{9vp+02!:_G&!s[5p!'m+$!%Bj01O!?g$%!#Qk3<O2SX?QL_QS!#Qk<!#S94!s]$@Q!v^:fJfMfPfL!/|=$!#zhL!8w\$!#zhP!$;2~!$;2ei3[3HD1pB213[i3\2EL!s2$\Q2A!+at$p!->c%XAg03bESXB!s>-p+03X!#a;&!~T/XA!#cZ$!#qT2c!#qT3!y[7Oep!$BH$!zX-J\!zN2C!#VIIL4p+01!35;&!s]8O<!,mh7!,h}&!,k#'O6p!,LX%!$]V:@QOA!#s,5WRQ!-u[+!zJ0SX!9w%,WUQ!-qo+!#Z61SX!,0a'[f0!-C7$XFf!=[P&!#rA,XD!-tW$!#m#$X!@4$$!#l'5WW!tc;!t+&H!#r-,W[Q!#qK72_!wf&!t>+IQ!#q';XI!#q'5!#o87XI!u@$I!#o,$XJ!#o,+2_Q!s5%!#o,52_QXGO3SXKeQXK!#jj&_!uu:e!wZ=L!ux$!tQ$!,7Q$!#ng6XL!s/&2_!#ng7!#m~7XHQXHO3eQXG!#mv6Wh!tc=MQ!#mg22]!#kN,SXN!u\,XD!u8%XMO3SXO!#mm2Wk!z#;!sf$!-y`%!9~;&6f1!sa-m!sa;SXPQ!#m@22^!#m@1XPp!-w}$!#m8}!tz,p!{H=!sJ+r!}&=!vb$fH!#j@?!so,v!t;Fx!t;CL!#gNB!sr,{!t>F}!t>CP!#dl~!#dl$!#d`:CEO3QX0!#d<'Q!#c^&!s/[!#d<Z>pf=QHi!2-|0=!#cl=!#an,!s6$X3!sU2!s?'Hj!s?1!2/b6!sR'CK!s1+!#bv2=!#bv$!#cV-!tP2!s6,X2!#c0g3H!#c0+?kQ@c!#^yi!#b-03v!#=b$R!#`|l!7pt'!tvaRQ3G!0q7+!#`f~!v%$JQ>x!#`fE?O6SXS!t^~!#Y$+SXT!tT;@O6SXU!#`gxCUQ!2,C1XV!t6}!2+3-X!5hJw!2,C$!5i`'O6SXX!t6w!20s%!t6/!+/iC!%w%E{!z$Z!2+6<A!#^CLI2!|0$H!#]TC!#]RvpB013T!s+$U!s+$V!s>$!#\Sa3Q14f3Q1[f5f:!#[p,X:f=O!0\>$!>X}&?!'z~$!#YZ/?O!?uR%!s<0>!#Y$&!t+$>!2%r/Q!2%&'>!#[l6@fA!,xN-X!@?M%fA!sS7A!#\A1HQICf!3cu%IEf@O!-U,~!-U,U!#ZA4!#Z%EX<!#B5;!#Yh,`!#Yh7^!#Yh'WQ2_!sz-?!#H=;!sJ,@!tF;fKfMfLfO!#WSP!<l;$!$S=~!$S=~!$S=7i3]4HS!#WT%]i3^3EL!se$3^QO>QXB!-o=,!#W@%SX[!5Ws'!#SG&!4[s$XF!-oA%!u4$6QXNQXO!sP&!w[+!/F8-!0R8%SX\!/LJ-X]!y:1!t0$p+03BQ!:Dt+p+02f!xY-\!xY-SX^!#ON1_Q<HQX^Q!t%0Q!/LA-!/L/:!>=X%2O2SX!@Ku$2DQX`Q!/Kr;W!3tD$!/Ke%MvQ!/KQ9p!,HI$[QX!>Nw&!vH<!4FY%!vH$a!/KY-Xb!#Pw5p+02E!vH11Y!vH-a!|G-SXc!#P~1d!vH$cQ!t%0Q!/KPF!+SH%Xe!vK%f!vK+f!/KP<Pd!vK$!/KF%!/K<,!,T4@!/HS4gO2SXgO1SX!8;c'CQXg!#G1$i!/HSj!+o4$M0!+o4$!+T@$!+nq$!/Gf$>QQk!+SP%!+nV$!/G+$@QQrQRA!'e9$!+nF%Dp!+nF+Gp!+nF+!/FU:!+kb=!/FU~!/FU~!/FU~!/FU0p!'GO$[QX!;e}&!$IK5Pd!zp$!#Zc?p+02F!|j-f0!si-!$F&%a!sk=SXj!#Zm%a!#5X$!#Zm,S!#Zm%!}u%1[QXj!tz=Xe!tzE!#\_$G!ty+!$K25b!ty?k!ty&b!#41$!ty-T!#\h'k!v/$!&Zm'K!85j+>QKfO3SXleQXl!&Z[8IXfl!#xD'Ip!#xD5SXm!sw+@QXmO3SXneQXn!&vu5S!&Z:,XoO!&Z:,RQXoO3SXpeQX!+=T&>0!sH/XQ>0O3SXqeQX!-N5&Bi!sH/^QBiO3SXreQXrQXhQXi!%2GK!0;<&QT!ur,!wQ,!#pm%!x=$!#\jB!#qy&!xj>!#\s%!#<w%fVQM1Q!0;~2[p!%R1%2!3{+%!tb:4!tbO4!tbKp+028QM5Q!0<t1Rs!tY>8!tYO8!tYN3:QM9QM;!#`5$P!#`5,Q!#`5,R!#`5U!#`21!$EO-!#`D1>jO!2jw&!#`H's!#_j&!s/[!$E^b<!#`M3<!#`M7>pf<!#`%+<!#`%?!t03!s6%X2!t%25!#`M+<!sZ4X3!#`F+!sZ,!$D1`!$?z,3H!2ez&nO2SXt!$CHiF!$B',RQ!s}l!sw$Hn!$3u$8_Q!#a+L!$A+d1p!#_D-I0!tC\XTQ!#_gF!#]KD!#\]D!#[oD!#[%~!#[%C!wEMo!w@,!#am0!{N@aQ3!2`66HnQ3H!$:S&!$:B%d!$:BE!#[j~!#[j&!#[d_Bf1Q1[f!;S~'!s7'!;cI&!#x''f4f6O2!#[v$!#[N/=O2SXu!>{|$HQXuf!-gD+=!6@j/!#[X'=!s;5=!2^I/QI!-5#&@!s>1XZ!#[F%!4CV%1[f<!:B&$[QX!>[a&!#[O~!#[OZ!$6LHV!/\t$!#[PA!%-g;!#[D/!#>$&?!#G'=!#?&3?!tL=p!26=%3afMfOfPp!-4l%!#[Y$!%A,2p!-&T/lOK!{]$!$43~!$43~!$437Q!4~~&!#Bn83c!#BnM!sS%!#BnF!%0B$]i3_5HSD1u!s5$_!s+%i3`5HSL!s;&`p!#]:+[O6!#wF&!s$C!t-'a4HSL!#^3$ai3b3HB!s3%b!s+$[i3c3H!sF&ci3d6HcapD!,sN$di3e!s6$L!s6%ei3f3E!2aU$3fi3g3E!2ar$3!wA%!$uA$5i3h4H!:>E%3hi3i3_H!xB$3!@`]$!%m}Ej5HlenB!s[$j!sU+1!sU;k5HmcBr!sU$k!sU?212y!tX8!t%<l5Hdom!tX%l!sUEm5HbS!tX&m!sU'1!sU<n4Hb!sT&n!sTEo4Esl!tY%o!tYEp4Eo!sT&p!sTEq4BTS!sT%q!sT7!5C1$!sT'r4BTC!sT%r!sT?212Ei3s5EslS!%qA$si3t5Eo!s5'ti3u5HstbB!s5$ui3v4Hx!s4&vi3w4Hfr!s4%wi3x5HhidD!s5$xi3y!s5$!z@%yi3z5Hb!s~'zi3{3HK!s`%{i3|3HM!s3%|i3}4Hel!s4%}i3~4Cnt!s4%~i404Cn!=y4$40i416Hlent!t@$41i427HmcD285!s7$2i435Hbud!|M$43i444Cn!=y<$44i45!sd%!to$45i467HmcL!sd'6i47!sd$!vF$47i485EmcDf!s5$8i495EmcL!s5%9i4:4Et!v%%4:i4;4Etr!tf%;i4<4Etr!t6%<i4=4Ebl!tT%=i4>!s|$!t3%>i4?3E!uF&?i4@4Ebl!sA%@i4A!t?$!s5%Ai4B3E!u2&Bi4C2EP!s2$Ci4D3!~<&4Di4E2s3!s2$Ei4F3s2'!s3$Fi4G2p!vf%!1CN$j!s+$k!s+$li4H3s1!sQ%Hi4I2p!t}%Ii4J3!t`'!/Ed$Z!s+$[i4K5HupS!u1%Ki4L6Hdom!s6&Li4M!}_$!s5%Mi4N5HcapDpB014Ni4O4Hbl!s4%!#4,D4P5Hlen!sU%P!|JD4Q5HmcD!}}$4Q!#4,Bi4R6!u?$!u[%Ri4S7!u@%!s7%Si4T!sG%g!sw$Ti4U!sG&!s7%U!t_EV!v:$D!s6$4V!sVEW5HbS!u7&W!#46C4X4Hb!sT&X!sTEY4Es!wA&Y!tYEZ4Eo!sT&Z!sTE[4BTS!sT%[!#4dC4\4BTC!sT%\!#4dC4]4Hf!|p&]i4^4Hxb!s4%^i4_5Hst!s5&_i4`3HK!s3%`i4a3HM!s3%ai4b4Hel!s4%bi4c4E!sy'ci4d8NEQ_BL_!s8%di4e!s8'!},%ei4f!s8$D_B!s8%fi4g!s8$L!s8'gi4h7!s8%!sm%hi4i!s7$D!sl&ii4j3B!#=i$4ji4k!|$$L!u}$ki4l4Hbl!s4%l!|$Em!|$$!sU%m!wfEn5HmcL!yA%n!|$Eo!~A$!u,%oi4p!~A%!s6%pi4q!{~$L!{m%qi4r!{~%!s7&r!t]Es5Hdom!u4%s!sUEt5HbS!u4&t!{OEu4Hb!sT&u!sTEv4Es!w>&v!tYEw4Eo!sT&w!sTEx4BT!ACX$4x!{}Ey4BTC!sT%y!{}Ez4Hxb!wY%zi4{!{o$!s5%{i4|3HK!s3%|i4}3HM!s3%}i4~4Hel!s4%~i503B!#E&$50i515Hfr!#5T$51i524Hf!#:j$52i533HF!}i$53i543HF!tw$54!zi=i554Hn!#7d$55i564Hn!zp%56i574HblZ!s4$7i584H!&2k%5!->M$Ci593HFI!s9$9i5:4Hb!&4R$5:i5;4Hs!s4&;i5<4Ho!s4&<i5=4toks!s4$=i5>2t!s2%>o").
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions build_tree_shape.
Print Assumptions dispatch_counters.
Unset Printing All.


Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions build_tree_shape.
Print Assumptions send_tree_items_count.
Print Assumptions static_ltree_len_range.
Unset Printing All.

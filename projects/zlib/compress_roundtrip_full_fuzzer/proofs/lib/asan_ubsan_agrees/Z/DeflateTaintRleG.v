(** * Z.DeflateTaintRleG — Z/DeflateTaintRle over INVG / RELG / cvG / chainG (the junk layer at every
      deflateInit2 geometry;               ,           , r0; draft by                   , then hand-fixed).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)
(** * Z.DeflateTaintRle — the taint relation through deflate_rle (gzio overlay, E0's DEFL_JUNK part J3;
    learnings-courier,           )

    As Z.DeflateTaintHuff for deflate_huff, on the kit's rle stages ([RefDeflSafeL4]: [rl_fill], [rl_run],
    [rl_tally], [st_bflush0], the trip invariant [RTI]).  What is new is the run scan:
    - [rle_cmpk_agreeG], [rle_cmp_loop_agreeG]: two windows that agree on (scan, P] give scan results that agree
      below P + 1 (and are equal when the first one stops at or below P);
    - [rl_run_ml_agreeG]: rl_run's match length is a function of the window on [strstart - 1, strstart + lookahead),
      because the length is capped at the lookahead.  So bytes past the data never matter, even where the scan
      reads up to 7 bytes past strstart + MAX_MATCH;
    - [rl_dist0G]: rl_tally's match step taken from the state with match_length 0 (the relation does not hold at a
      state whose match_length is 3 or more and whose match_start nobody set); [rl_dist0_relG]. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import GeoZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintLzG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTallyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlkG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ------------------------------------------------------------------------- *)
(* The run scan                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma rle_cmpk_fstG k w prev scan : scan <= fst (rle_cmpk k w prev scan) <= scan + Z.of_nat k.
Proof.
  revert scan. induction k as [|k IH]; intros scan; cbn [rle_cmpk]; [cbn; lia|].
  destruct (prev =? arr_get w (scan + 1)); [pose proof (IH (scan + 1)); lia|cbn [fst]; lia].
Qed.

Lemma rle_cmpk_fst1G k w prev scan : (1 <= k)%nat -> scan + 1 <= fst (rle_cmpk k w prev scan).
Proof.
  intros Hk. destruct k as [|k]; [lia|]. cbn [rle_cmpk].
  destruct (prev =? arr_get w (scan + 1)); [pose proof (rle_cmpk_fstG k w prev (scan + 1)); lia|cbn [fst]; lia].
Qed.

Lemma rle_cmpk_agreeG k w1 w2 prev scan P :
  (forall j, scan < j <= P -> arr_get w1 j = arr_get w2 j) ->
  (fst (rle_cmpk k w1 prev scan) <= P -> rle_cmpk k w1 prev scan = rle_cmpk k w2 prev scan)
  /\ Z.min (fst (rle_cmpk k w1 prev scan)) (P + 1) = Z.min (fst (rle_cmpk k w2 prev scan)) (P + 1).
Proof.
  revert scan. induction k as [|k IH]; intros scan H.
  - cbn. split; reflexivity.
  - destruct (Z_le_gt_dec (scan + 1) P) as [Hle|Hgt].
    + cbn [rle_cmpk]. rewrite (H (scan + 1)) by lia. destruct (prev =? arr_get w2 (scan + 1)).
      * apply IH. intros j Hj. apply H. lia.
      * split; reflexivity.
    + pose proof (rle_cmpk_fst1G (S k) w1 prev scan ltac:(lia)). pose proof (rle_cmpk_fst1G (S k) w2 prev scan ltac:(lia)).
      split; [intros; lia|lia].
Qed.

Lemma rle_cmp_loop_geG f w prev scan strend : scan <= rle_cmp_loop f w prev scan strend.
Proof.
  revert scan. induction f as [|f IH]; intros scan; cbn [rle_cmp_loop]; [lia|].
  pose proof (rle_cmpk_fstG 8 w prev scan) as F. destruct (rle_cmpk 8 w prev scan) as [s0 ok]. cbn [fst] in F.
  destruct (ok && (s0 <? strend)); [pose proof (IH s0); lia|lia].
Qed.

Lemma rle_cmp_loop_agreeG f w1 w2 prev scan strend P :
  (forall j, scan < j <= P -> arr_get w1 j = arr_get w2 j) ->
  Z.min (rle_cmp_loop f w1 prev scan strend) (P + 1) = Z.min (rle_cmp_loop f w2 prev scan strend) (P + 1).
Proof.
  revert scan. induction f as [|f IH]; intros scan H; cbn [rle_cmp_loop]; [reflexivity|].
  destruct (rle_cmpk_agreeG 8 w1 w2 prev scan P H) as [Heq Hmin].
  pose proof (rle_cmpk_fstG 8 w1 prev scan) as F1.
  destruct (Z_le_gt_dec (fst (rle_cmpk 8 w1 prev scan)) P) as [Hle|Hgt].
  - rewrite <- (Heq Hle). destruct (rle_cmpk 8 w1 prev scan) as [s0 ok]. cbn [fst] in Hle, F1.
    destruct (ok && (s0 <? strend)); [|reflexivity].
    apply IH. intros j Hj. apply H. lia.
  - assert (H2 : P < fst (rle_cmpk 8 w2 prev scan)) by lia.
    destruct (rle_cmpk 8 w1 prev scan) as [a1 o1]. destruct (rle_cmpk 8 w2 prev scan) as [a2 o2]. cbn [fst] in *.
    destruct (o1 && (a1 <? strend)); [pose proof (rle_cmp_loop_geG f w1 prev a1 strend)|];
    destruct (o2 && (a2 <? strend)); [pose proof (rle_cmp_loop_geG f w2 prev a2 strend)| |
                                      pose proof (rle_cmp_loop_geG f w2 prev a2 strend)|]; lia.
Qed.

(** rl_run's match length reads the window only on [strstart - 1, strstart + lookahead). *)
Lemma rl_run_ml_agreeG s1 s2 :
  ds_lookahead s2 = ds_lookahead s1 -> ds_strstart s2 = ds_strstart s1 ->
  (forall j, 0 <= j -> ds_strstart s1 - 1 <= j < ds_strstart s1 + ds_lookahead s1 ->
             arr_get (ds_window s1) j = arr_get (ds_window s2) j) ->
  ds_match_length (rl_run s1) = ds_match_length (rl_run s2).
Proof.
  intros El Es Hw. unfold rl_run. dsrG. rewrite El, Es.
  destruct ((MIN_MATCH <=? ds_lookahead s1) && (0 <? ds_strstart s1)) eqn:Cnd; [|dsrG; reflexivity].
  apply andb_prop in Cnd as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. unfold MIN_MATCH in C1.
  set (P := ds_strstart s1 + ds_lookahead s1 - 1).
  assert (HW' : forall j, ds_strstart s1 - 1 < j <= P -> arr_get (ds_window s1) j = arr_get (ds_window s2) j)
    by (intros j Hj; apply Hw; unfold P in Hj; lia).
  rewrite <- (Hw (ds_strstart s1 - 1)) by lia.
  set (prev := arr_get (ds_window s1) (ds_strstart s1 - 1)).
  destruct (rle_cmpk_agreeG 3 (ds_window s1) (ds_window s2) prev (ds_strstart s1 - 1) P HW') as [Heq _].
  pose proof (rle_cmpk_fstG 3 (ds_window s1) prev (ds_strstart s1 - 1)) as F. cbn [Z.of_nat Pos.of_succ_nat] in F.
  rewrite <- (Heq ltac:(unfold P; lia)).
  destruct (rle_cmpk 3 (ds_window s1) prev (ds_strstart s1 - 1)) as [scan0 ok] eqn:E. cbn [fst] in F.
  destruct ok; [|dsrG; reflexivity].
  pose proof (rle_cmp_loop_agreeG 33 (ds_window s1) (ds_window s2) prev scan0 (ds_strstart s1 + MAX_MATCH) P
                ltac:(intros j Hj; apply HW'; lia)) as Hm.
  pose proof (rle_cmp_loop_geG 33 (ds_window s1) prev scan0 (ds_strstart s1 + MAX_MATCH)) as G1.
  pose proof (rle_cmp_loop_geG 33 (ds_window s2) prev scan0 (ds_strstart s1 + MAX_MATCH)) as G2.
  set (r1 := rle_cmp_loop 33 (ds_window s1) prev scan0 (ds_strstart s1 + MAX_MATCH)) in *.
  set (r2 := rle_cmp_loop 33 (ds_window s2) prev scan0 (ds_strstart s1 + MAX_MATCH)) in *.
  dsrG. unfold P in Hm.
  destruct (Z.ltb_spec (ds_lookahead s1) (MAX_MATCH - (ds_strstart s1 + MAX_MATCH - r1)));
  destruct (Z.ltb_spec (ds_lookahead s1) (MAX_MATCH - (ds_strstart s1 + MAX_MATCH - r2))); dsrG; lia.
Qed.

Lemma dmode2_levelG s : dmode s = 2 -> ds_level s <> 0.
Proof. unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros X; discriminate X|intros _; assumption]. Qed.

Lemma smlen_smlenG s a b : set_match_length (set_match_length s a) b = set_match_length s b.
Proof. destruct s; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* rl_tally's two steps                                                      *)
(* ------------------------------------------------------------------------- *)

(** The literal step, when the run is shorter than MIN_MATCH. *)
Lemma rl_tally_lit_eqG s : ds_match_length s < MIN_MATCH -> rl_tally s = st_lit s.
Proof. intros H. unfold rl_tally. destruct (Z.leb_spec MIN_MATCH (ds_match_length s)); [lia|reflexivity]. Qed.

(** The match step (distance 1), taken from the state with match_length 0. *)
Definition rl_dist0G (b : deflate_state) (v : Z) : deflate_state * bool :=
  let '(s0, bf) := tr_tally_dist b 1 (v - MIN_MATCH) in
  (set_match_length (set_strstart (set_lookahead s0 (ds_lookahead s0 - v)) (ds_strstart s0 + v)) 0, bf).

Lemma rl_tally_dist_eqG b v : MIN_MATCH <= v -> rl_tally (set_match_length b v) = rl_dist0G b v.
Proof.
  intros Hv. unfold rl_tally. dsrG. destruct (Z.leb_spec MIN_MATCH v); [|lia].
  pose proof (tr_tally_dist_shapeG (set_match_length b v) 1 (v - MIN_MATCH)) as [S1 B1].
  pose proof (tr_tally_dist_shapeG b 1 (v - MIN_MATCH)) as [S2 B2].
  unfold rl_dist0G.
  destruct (tr_tally_dist (set_match_length b v) 1 (v - MIN_MATCH)) as [x bx].
  destruct (tr_tally_dist b 1 (v - MIN_MATCH)) as [y bb]. cbn [fst snd] in *. subst x y bx bb.
  destruct b; reflexivity.
Qed.

Lemma rl_dist0_relG W C B bnd ms pm b1 b2 v :
  RELG W C B bnd ms pm b1 b2 -> INVG b1 -> INVG b2 ->
  (forall i, i < WHI b1 -> W i) -> bnd <= ds_strstart b1 -> PBCG B b1 -> SYMBG B b1 -> HWIG b1 ->
  0 <= ds_sym_next b1 -> MIN_MATCH <= v <= ds_lookahead b1 ->
  snd (rl_dist0G b1 v) = snd (rl_dist0G b2 v)
  /\ FRELG (fst (rl_dist0G b1 v)) (fst (rl_dist0G b2 v)) /\ INVG (fst (rl_dist0G b1 v)) /\ INVG (fst (rl_dist0G b2 v)).
Proof.
  intros R I1 I2 HW Hb HP HS HH Hsn Hv.
  pose proof (ig_ss b1 I1). pose proof (ig_sl b1 I1). pose proof (ig_ins b1 I1). pose proof (ig_look b1 I1).
  pose proof (ig_ss b2 I2). pose proof (ig_sl b2 I2). pose proof (ig_ins b2 I2). pose proof (ig_look b2 I2).
  pose proof (relg_strstart _ _ _ _ _ _ _ _ R). pose proof (relg_lookahead _ _ _ _ _ _ _ _ R).
  pose proof (relg_insert _ _ _ _ _ _ _ _ R).
  unfold MIN_MATCH in Hv.
  unfold rl_dist0G.
  pose proof (tr_tally_dist_relG _ _ _ _ _ _ _ _ 1 (v - MIN_MATCH) R I1 I2) as [Eb R1].
  pose proof (INVG_tr_tally_dist b1 1 (v - MIN_MATCH) I1) as J1. pose proof (INVG_tr_tally_dist b2 1 (v - MIN_MATCH) I2) as J2.
  pose proof (tr_tally_dist_shapeG b1 1 (v - MIN_MATCH)) as [Sh1 Sb1].
  pose proof (tr_tally_dist_shapeG b2 1 (v - MIN_MATCH)) as [Sh2 Sb2].
  destruct (tr_tally_dist b1 1 (v - MIN_MATCH)) as [t1 x1]. destruct (tr_tally_dist b2 1 (v - MIN_MATCH)) as [t2 x2].
  cbn [fst snd] in *. clear Sb1 Sb2.
  split; [exact Eb|].
  set (B' := BxG B _ _) in R1.
  assert (Et1 : ds_lookahead t1 = ds_lookahead b1 /\ ds_strstart t1 = ds_strstart b1 /\ ds_insert t1 = ds_insert b1
                /\ ds_high_water t1 = ds_high_water b1 /\ ds_level t1 = ds_level b1 /\ ds_pending t1 = ds_pending b1
                /\ ds_pending_out t1 = ds_pending_out b1 /\ ds_lit_bufsize t1 = ds_lit_bufsize b1
                /\ ds_sym_next t1 = ds_sym_next b1 + 1 + 1 + 1 /\ ds_strm t1 = ds_strm b1 /\ ds_window_size t1 = ds_window_size b1)
    by (subst t1; dsrG; repeat split; reflexivity).
  assert (Et2 : ds_lookahead t2 = ds_lookahead b2 /\ ds_strstart t2 = ds_strstart b2 /\ ds_insert t2 = ds_insert b2 /\ ds_window_size t2 = ds_window_size b2)
    by (subst t2; dsrG; repeat split; reflexivity).
  destruct Et1 as (Lk1 & Ss1 & Ni1 & Hw1 & Lv1 & Pd1 & Po1 & Lb1 & Sy1 & St1 & Wz1). destruct Et2 as (Lk2 & Ss2 & Ni2 & Wz2).
  clear Sh1 Sh2.
  pose proof (relg_set_match_length _ _ _ _ _ _ _ _ 0
                (relg_set_strstart _ _ _ _ _ _ _ _ (ds_strstart t1 + v)
                   (relg_set_lookahead _ _ _ _ _ _ _ _ (ds_lookahead t1 - v) R1)) ltac:(unfold MIN_MATCH; intros; lia)) as R2.
  rewrite (relg_lookahead _ _ _ _ _ _ _ _ R1), (relg_strstart _ _ _ _ _ _ _ _ R1).
  split; [|split].
  - exists W, C, B', bnd, ms, pm. split; [exact R2|].
    unfold WHI, PBCG, SYMBG, HWIG, B', BxG in *. dsrG. rewrite Lk1, Ss1, Hw1, Lv1, Pd1, Po1, Lb1, Sy1, St1, ?Wz1.
    split; [intros i Hi; apply HW; lia|]. split; [lia|].
    split; [destruct HP as [[Q1 Q2]|[Q1 Q2]]; [left|right]; split; auto|].
    split; [intros i Hi; destruct (Z_lt_le_dec i (ds_lit_bufsize b1 + ds_sym_next b1)); [left; apply HS; lia|right; lia]|].
    eapply HWI4G_shift; [exact HH|lia|lia|lia].
  - apply INVG_set_match_length; [lia|]. apply INVG_set_strstart; dsrG; try lia. apply INVG_set_lookahead; dsrG; try lia. exact J1.
  - apply INVG_set_match_length; [lia|]. apply INVG_set_strstart; dsrG; try lia. apply INVG_set_lookahead; dsrG; try lia. exact J2.
Qed.

Lemma ml_smlG s v : ds_match_length (set_match_length s v) = v.
Proof. destruct s; reflexivity. Qed.

Lemma look_smlG s v : ds_lookahead (set_match_length s v) = ds_lookahead s.
Proof. destruct s; reflexivity. Qed.

Lemma FREL_set_match_length_ltG s1 s2 v :
  v < MIN_MATCH -> FRELG s1 s2 -> FRELG (set_match_length s1 v) (set_match_length s2 v).
Proof.
  intros Hv (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply relg_set_match_length; [exact R|intros; lia]|].
  unfold WHI, PBCG, SYMBG, HWIG in *. dsrG. repeat (split; [assumption|]). exact HH.
Qed.

(* ------------------------------------------------------------------------- *)
(* The loop                                                                  *)
(* ------------------------------------------------------------------------- *)

Section RleRel.
  Variable c0 : cstrm.
  Variable s01 : deflate_state.
  Variable s02 : deflate_state.
  Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HFBR : FLUSH_BLOCK_RELG.

  Lemma rl_fill_relG s1 s2 :
    FRELG s1 s2 -> INVG s1 -> INVG s2 -> ds_level s1 <> 0 ->
    snd (rl_fill s1 flush) = snd (rl_fill s2 flush)
    /\ FRELG (fst (rl_fill s1 flush)) (fst (rl_fill s2 flush))
    /\ INVG (fst (rl_fill s1 flush)) /\ INVG (fst (rl_fill s2 flush)).
  Proof.
    intros FR I1 I2 Hlv. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    unfold rl_fill. relg_fields R.
    destruct (Z.leb_spec (ds_lookahead s1) MAX_MATCH) as [L|L].
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FR|]. split; assumption. }
    pose proof (fill_window_relG _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R').
    pose proof (fill_window_factsG s1 I1) as (I1' & Elv & Ebs & Hhw & Hmin & Gw).
    pose proof (fill_window_factsG s2 I2) as (I2' & _).
    pose proof (fwk_fill_windowG s1) as EK.
    pose proof (PBC_SYMB_transferG B _ _ EK HP HS) as [HP' HS'].
    cbv zeta.
    set (t1 := fill_window s1) in *. clearbody t1. set (t2 := fill_window s2) in *. clearbody t2.
    assert (FR' : FRELG t1 t2).
    { exists W', C', B, bnd', ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact Hb'|]. split; [exact HP'|].
      split; [exact HS'|]. unfold HWIG. apply HWI4G_hw. rewrite (gw_wz _ _ Gw). exact Hmin. }
    relg_fields R'.
    destruct ((ds_lookahead t1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)); [|destruct (ds_lookahead t1 =? 0)]; cbn [fst snd];
      (split; [reflexivity|]); (split; [exact FR'|]); split; assumption.
  Qed.

  Lemma bflush0_relG e1 e2 bf :
    FRELG e1 e2 -> INVG e1 -> INVG e2 -> fb_entry e1 0 -> fb_entry e2 0 ->
    snd (st_bflush0 e1 bf) = snd (st_bflush0 e2 bf)
    /\ FRELG (fst (st_bflush0 e1 bf)) (fst (st_bflush0 e2 bf))
    /\ INVG (fst (st_bflush0 e1 bf)) /\ INVG (fst (st_bflush0 e2 bf)).
  Proof.
    intros FRe Ie1 Ie2 FE1 FE2.
    unfold st_bflush0. destruct bf.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FRe|]. split; assumption. }
    pose proof (fe_diff _ _ FE1) as Hdiff.
    pose proof (flush_block_relG HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (Er & Ef1 & Ef2 & _).
    pose proof (flush_block_only_relG HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(lia)) as (FRf & If1 & If2 & _).
    destruct (flush_block e1 0) as [f1 r1]. destruct (flush_block e2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
    destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.

  Lemma rle_step_relG s1 s2 :
    RTI c0 s01 s1 -> RTI c0 s02 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 ->
    snd (rl_body s1 flush) = snd (rl_body s2 flush)
    /\ FRELG (fst (rl_body s1 flush)) (fst (rl_body s2 flush))
    /\ INVG (fst (rl_body s1 flush)) /\ INVG (fst (rl_body s2 flush)).
  Proof.
    intros F1 F2 FR I1 I2.
    pose proof F1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & Ho1).
    pose proof (dmode2_levelG _ Hm1) as Hlv.
    pose proof (rl_fill_relG s1 s2 FR I1 I2 Hlv) as (Ee & FRa & Ia1 & Ia2).
    pose proof (rfill_stage c0 s01 flush HC0 s1 F1) as FS1. cbv zeta in FS1.
    destruct FS1 as (Fa1 & _ & _ & _ & Hnone1 & _).
    pose proof (rfill_stage c0 s02 flush HC0 s2 F2) as FS2. cbv zeta in FS2.
    destruct FS2 as (Fa2 & _ & _ & _ & Hnone2 & _).
    unfold rl_body.
    destruct (rl_fill s1 flush) as [a1 e1]. destruct (rl_fill s2 flush) as [a2 e2]. cbn [fst snd] in *. subst e2.
    destruct e1 as [o|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRa|]. split; assumption. }
    pose proof (Hnone1 eq_refl) as Hlk1. pose proof (Hnone2 eq_refl) as Hlk2.
    pose proof (rtally_stage c0 s01 a1 Fa1 Hlk1) as TS1. cbv zeta in TS1. destruct TS1 as ((adv1 & TR1 & Ha1 & Hb1) & _).
    pose proof (rtally_stage c0 s02 a2 Fa2 Hlk2) as TS2. cbv zeta in TS2. destruct TS2 as ((adv2 & TR2 & Ha2 & Hb2) & _).
    pose proof (rtrip_end c0 s01 HC0 a1 _ adv1 Fa1 Hlk1 TR1 Ha1 Hb1) as TE1.
    pose proof (rtrip_end c0 s02 HC0 a2 _ adv2 Fa2 Hlk2 TR2 Ha2 Hb2) as TE2.
    destruct TE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE1 & _).
    destruct TE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE2 & _).
    clear TR1 TR2.
    pose proof (RTI_facts c0 s01 a1 Fa1) as (_ & _ & _ & _ & _ & _ & _ & Hn1 & Hsn1 & _).
    (* both runs have the same length *)
    pose proof FRa as (W0 & C0 & B0 & bnd0 & ms0 & pm0 & R0 & HW0 & _).
    destruct (rl_run_facts a1 (ig_look a1 Ia1)) as (v & Er1 & Hv & Hv'). unfold MAX_MATCH in Hv'.
    destruct (rl_run_facts a2 (ig_look a2 Ia2)) as (v2 & Er2 & _ & _).
    assert (Ev : v2 = v).
    { pose proof (rl_run_ml_agreeG a1 a2 (relg_lookahead _ _ _ _ _ _ _ _ R0) (relg_strstart _ _ _ _ _ _ _ _ R0)) as A.
      rewrite Er1, Er2, !ml_smlG in A. symmetry. apply A. intros j Hj0 Hj.
      pose proof (ig_sl a1 Ia1). pose proof (ig_wl a1 Ia1).
      apply (aeq_get _ _ _ _ (rg_win _ _ _ _ _ _ _ _ R0)); [lia|apply HW0; unfold WHI; lia]. }
    subst v2. clear R0 HW0.
    assert (Eb1 : rl_run a1 = set_match_length (set_match_length a1 0) v) by (rewrite Er1, smlen_smlenG; reflexivity).
    assert (Eb2 : rl_run a2 = set_match_length (set_match_length a2 0) v) by (rewrite Er2, smlen_smlenG; reflexivity).
    rewrite Eb1 in FE1. rewrite Eb2 in FE2. rewrite Eb1, Eb2. clear Er1 Er2 Eb1 Eb2.
    pose proof (FREL_set_match_length_ltG a1 a2 0 ltac:(unfold MIN_MATCH; lia) FRa) as FRb.
    pose proof (INVG_set_match_length a1 0 ltac:(lia) Ia1) as Ib1.
    pose proof (INVG_set_match_length a2 0 ltac:(lia) Ia2) as Ib2.
    destruct (Z_lt_le_dec v MIN_MATCH) as [Hsm|Hbg].
    - rewrite (rl_tally_lit_eqG (set_match_length (set_match_length a1 0) v)) in FE1 |- * by (rewrite ml_smlG; exact Hsm).
      rewrite (rl_tally_lit_eqG (set_match_length (set_match_length a2 0) v)) in FE2 |- * by (rewrite ml_smlG; exact Hsm).
      pose proof (FREL_set_match_length_ltG _ _ v Hsm FRb) as FRc.
      pose proof (INVG_set_match_length _ v ltac:(lia) Ib1) as Ic1.
      pose proof (INVG_set_match_length _ v ltac:(lia) Ib2) as Ic2.
      pose proof FRc as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (st_lit_relG _ _ _ _ _ _ _ _ R Ic1 Ic2 HW Hb HP HS HH ltac:(rewrite !look_smlG; exact Hlk1) ltac:(dsrG; lia))
        as (Et & FRe & Ie1 & Ie2 & _).
      destruct (st_lit (set_match_length (set_match_length a1 0) v)) as [e1 bf].
      destruct (st_lit (set_match_length (set_match_length a2 0) v)) as [e2 bf2].
      cbn [fst snd] in *. subst bf2.
      exact (bflush0_relG e1 e2 bf FRe Ie1 Ie2 FE1 FE2).
    - rewrite (rl_tally_dist_eqG (set_match_length a1 0) v Hbg) in FE1 |- *.
      rewrite (rl_tally_dist_eqG (set_match_length a2 0) v Hbg) in FE2 |- *.
      pose proof FRb as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (rl_dist0_relG _ _ _ _ _ _ _ _ v R Ib1 Ib2 HW Hb HP HS HH ltac:(dsrG; lia) ltac:(rewrite look_smlG; lia))
        as (Et & FRe & Ie1 & Ie2).
      destruct (rl_dist0G (set_match_length a1 0) v) as [e1 bf].
      destruct (rl_dist0G (set_match_length a2 0) v) as [e2 bf2].
      cbn [fst snd] in *. subst bf2.
      exact (bflush0_relG e1 e2 bf FRe Ie1 Ie2 FE1 FE2).
  Qed.

  Lemma rle_loop_relG fuel : forall s1 s2,
    RTI c0 s01 s1 -> RTI c0 s02 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 -> lz_meas s1 < Z.of_nat fuel ->
    let r1 := deflate_rle_loop fuel s1 flush in let r2 := deflate_rle_loop fuel s2 flush in
    snd r1 = snd r2 /\ FRELG (fst r1) (fst r2) /\ INVG (fst r1) /\ INVG (fst r2)
    /\ (snd r1 = None -> RTI c0 s01 (fst r1) /\ RTI c0 s02 (fst r2) /\ ds_lookahead (fst r1) = 0).
  Proof.
    induction fuel as [|f IH]; intros s1 s2 F1 F2 FR I1 I2 Hmz.
    { exfalso. pose proof (RTI_facts c0 s01 s1 F1) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D).
      unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    cbv zeta. rewrite (rloop_step f s1 flush), (rloop_step f s2 flush).
    pose proof (rle_step_relG s1 s2 F1 F2 FR I1 I2) as (Eo & FR' & I1' & I2').
    pose proof (rle_step c0 s01 flush HC0 HFB s1 F1) as [_ M1]. pose proof (rle_step c0 s02 flush HC0 HFB s2 F2) as [_ M2].
    destruct (rl_body s1 flush) as [t1 o1]. destruct (rl_body s2 flush) as [t2 o2]. cbn [fst snd] in *. subst o2.
    destruct o1 as [| |bs].
    - destruct M1 as [F1' Hm']. destruct M2 as [F2' _]. exact (IH t1 t2 F1' F2' FR' I1' I2' ltac:(lia)).
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros _. split; [exact (proj1 M1)|]. split; [exact (proj1 M2)|exact (proj2 M1)].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros X; discriminate X.
  Qed.

  Lemma deflate_rle_relG :
    let s1 := s01 in let s2 := s02 in
    RTI c0 s1 s1 -> RTI c0 s2 s2 -> FRELG s1 s2 -> INVG s1 -> INVG s2 -> 0 <= flush <= 5 ->
    let r1 := deflate_rle s1 flush in let r2 := deflate_rle s2 flush in
    snd r1 = snd r2 /\ FRELG (fst r1) (fst r2) /\ INVG (fst r1) /\ INVG (fst r2).
  Proof using c0 s01 s02 flush HC0 HFB HFBR.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros F1 F2 FR I1 I2 Hfl. unfold deflate_rle.
    pose proof (FREL_cleanG _ _ FR) as ECG.
    assert (Efuel : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. rewrite <- (clean_eq_fieldT ds_strm _ _ ECG ltac:(reflexivity)),
        <- (clean_eq_fieldT ds_lookahead _ _ ECG ltac:(reflexivity)). reflexivity. }
    rewrite Efuel.
    pose proof (RTI_facts c0 s01 s1 F1) as (D1 & X1 & V1 & _).
    assert (Hmz : lz_meas s1 < Z.of_nat (lz_fuel s1)).
    { apply lz_fuel_meas. unfold lz_meas. pose proof (df_look _ D1). pose proof (sv_ain _ _ V1). lia. }
    pose proof (rle_loop_relG (lz_fuel s1) s1 s2 F1 F2 FR I1 I2 Hmz) as (Er & FRr & J1 & J2 & Hn).
    destruct (deflate_rle_loop _ s1 flush) as [t1 r1]. destruct (deflate_rle_loop _ s2 flush) as [t2 r2].
    cbn [fst snd] in *. subst r2.
    destruct r1 as [bs|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRr|]. split; assumption. }
    destruct (Hn eq_refl) as (G1 & G2 & Hl0).
    pose proof (RTI_facts c0 s01 t1 G1) as (Dt1 & Xt1 & Vt1 & _).
    pose proof (RTI_facts c0 s02 t2 G2) as (Dt2 & Xt2 & Vt2 & _).
    pose proof G1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & _). pose proof G2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & _).
    pose proof (FREL_cleanG _ _ FRr) as ECt.
    pose proof (FREL_set_insertG t1 t2 0 FRr) as FRu.
    pose proof (INVG_set_insert t1 0 ltac:(pose proof (ig_ss t1 J1); lia) J1) as K1.
    pose proof (INVG_set_insert t2 0 ltac:(pose proof (ig_ss t2 J2); lia) J2) as K2.
    destruct (DD_set_insert t1 0 Dt1 Xt1 ltac:(pose proof (ig_ss t1 J1); lia) ltac:(pose proof (INVG_geo t1 J1); lia)) as [Du1 Xu1].
    destruct (DD_set_insert t2 0 Dt2 Xt2 ltac:(pose proof (ig_ss t2 J2); lia) ltac:(pose proof (INVG_geo t2 J2); lia)) as [Du2 Xu2].
    assert (DCu1 : DC c0 (set_insert t1 0)) by (split; [split; assumption|apply (SV_strm c0 t1); [reflexivity|exact Vt1]]).
    assert (DCu2 : DC c0 (set_insert t2 0)) by (split; [split; assumption|apply (SV_strm c0 t2); [reflexivity|exact Vt2]]).
    assert (FE : forall last, 0 <= last <= 1 -> fb_entry (set_insert t1 0) last /\ fb_entry (set_insert t2 0) last).
    { intros last Hl. split; (eapply DC_fb_entry; [exact (c0'_ok _ HC0)|eassumption|dsrG; assumption
                                                  |dsrG; unfold dmode in *; dsrG; congruence|exact Hl]). }
    set (u1 := set_insert t1 0) in *. set (u2 := set_insert t2 0) in *. clearbody u1 u2.
    unfold deflate_tail. pose proof (FREL_cleanG _ _ FRu) as ECu.
    destruct (Z.eqb_spec flush Z_FINISH).
    - destruct (FE 1 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
      pose proof (flush_block_relG HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
      pose proof (flush_block_only_relG HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
      destruct (flush_block u1 1) as [f1 r1]. destruct (flush_block u2 1) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
      destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
    - rewrite <- (clean_eq_fieldT ds_sym_next _ _ ECu ltac:(reflexivity)).
      destruct (Z.eqb_spec (ds_sym_next u1) 0); cbn [negb].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact FRu|]. split; assumption.
      + destruct (FE 0 ltac:(lia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
        pose proof (flush_block_relG HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (Eb & Ef1 & Ef2 & _).
        pose proof (flush_block_only_relG HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(lia)) as (FRf & L1 & L2 & _).
        destruct (flush_block u1 0) as [f1 r1]. destruct (flush_block u2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
        destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.
End RleRel.

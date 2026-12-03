(** * RtGzK — RT's one-call deflate from a FULLY junk entry and at ANY room (J2-G2, g-residue,           ).

    gzio's deflateInit2 takes the deflate state, the window and the prev array from malloc, and deflateReset /
    lm_init / tr_init initialise only part of them.  S5's [dFg] keeps the rest as malloc left it:
    - the window and the prev array ([RtGzJ] already covers these two);
    - [match_start] and [prev_match];
    - the tree-state fields that init_block does not clear: every [dl] array, the [fc] slots above
      L_CODES / D_CODES / BL_CODES, bl_count, heap, depth, the three max codes, heap_len and heap_max.
    A [Junk] bundles all of them.  [zr_deflate_k level wb ao k x] is RT's one call from [deflate_reset] with
    that junk installed ([setD_junkk]).

    RT's invariants do not care about any of this junk at the entry:
    - [MatchCand] reads match_start only when [MIN_MATCH <= matchlen] (2 at the entry);
    - [ChainCl] with no inserted position reads no prev slot;
    - [FreqInv] reads [fc] only on [[0, L_CODES)] / [[0, D_CODES)], which init_block clears;
    - [ZRTreeInv] needs bl_count outside [[0, 15]] to be 0 and every [dl] to be nonnegative.  The [Junk] record
      carries that fact ([jk_ok]; [treeinv_keep] builds it).
    So [dsinv_init_k] / [chaincl_reset_k] are RtGzJ's [dsinv_init_j] / [chaincl_reset_j] at the full junk entry,
    with the same proofs.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain CbFold
  BuildTree BuildChain BtBlSide BtItem6b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeFacts OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzJ.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       fst snd].

(* ------------------------------------------------------------------------- *)
(* 1.  The junk bundle and the entry                                         *)
(* ------------------------------------------------------------------------- *)

(** The tree-state fields deflateInit2 leaves as malloc left them come from [T]; the rest is [ts_new]'s. *)
Definition ts_keep (T : TSt) : TSt :=
  mkTSt (ts_trees T) (ts_maxcode T) (ts_blcount T) (ts_heap T) (ts_heaplen T) (ts_heapmax T) (ts_depth T)
        (ts_symbuf ts_new) (ts_symnext ts_new) (ts_optlen ts_new) (ts_statlen ts_new) (ts_matches ts_new)
        (ts_bw ts_new).

Local Ltac tprj :=
  cbn [ts_trees ts_blcount ts_maxcode ts_heap ts_heapmax ts_optlen
       ts_statlen ts_symbuf ts_symnext ts_heaplen ts_depth ts_keep
       set_statlen set_optlen set_blcount set_heapmax set_heaplen
       set_depth set_heap set_max set_maxcode set_trees
       set_matches set_symnext set_symbuf set_bw ts_bw
       fst snd].

Record Junk : Type := mkJunk {
  jk_win : zarr;
  jk_prev : zarr;
  jk_pm : Z;
  jk_ms : Z;
  jk_ts : TSt;
  jk_ok : ZRTreeInv (tr_init (ts_keep jk_ts))
}.

(** deflateReset's state [s] with the junk installed. *)
Definition setD_junkk (k : Junk) (s : DSt) : DSt :=
  setD_ts (tr_init (ts_keep (jk_ts k)))
    (setD_ls (setL_matchstart (jk_ms k) (setL_prevmatch (jk_pm k)
                (setL_prev (jk_prev k) (setL_window (jk_win k) (d_ls s))))) s).

Definition ls_junkk (g : DeflGeom) (wrap : Z) (k : Junk) : LSt :=
  setL_matchstart (jk_ms k) (setL_prevmatch (jk_pm k) (ls_junk g wrap (jk_win k) (jk_prev k))).

Definition nilb (l : list Z) : bool := match l with [] => true | _ :: _ => false end.

(** RT's one deflate(Z_FINISH) call from the full junk entry, room [ao].  Unlike [zr_deflate_j], it also asks
    that the call used all its input ([zs_in] empty at the end), which G12 needs ([cs_avail_in] 0). *)
Definition zr_deflate_k (level windowBits ao : Z) (k : Junk) (x : list Z) : option (list Z) :=
  match defl_new level 8 windowBits 8 ZR_STRATEGY with
  | None => None
  | Some s0 =>
      let s0j := setD_junkk k s0 in
      let s1 := setD_strm (setZ_availout ao (setZ_in x (d_strm s0j))) s0j in
      match deflate Z_FINISH s1 with
      | DfUnmodelled => None
      | DfRet code s2 =>
          if Z.eqb code Z_STREAM_END && nilb (zs_in (d_strm s2)) then Some (zs_out (d_strm s2)) else None
      end
  end.

(** The gzip trailer (ZREmitGz.deflate_trailer_gzip's end state) keeps the unread input. *)
Lemma nilb_trailer : forall w ts s, zs_in (d_strm s) = [] ->
  nilb (zs_in (d_strm (setD_wrap w (flush_pending (setD_ts ts s))))) = true.
Proof.
  intros w ts s H. unfold flush_pending. cbv zeta.
  destruct (Z.eqb _ 0);
    cbn [d_strm d_ts setD_ts setD_strm setD_wrap zs_in setZ_out setZ_availout setZ_totalout];
    rewrite H; reflexivity.
Qed.

(** What [zr_deflate_k = Some enc] says about the call. *)
Lemma zr_deflate_k_some : forall level windowBits ao k x enc,
  zr_deflate_k level windowBits ao k x = Some enc ->
  exists s0 s2, defl_new level 8 windowBits 8 ZR_STRATEGY = Some s0
    /\ deflate Z_FINISH (setD_strm (setZ_availout ao (setZ_in x (d_strm (setD_junkk k s0)))) (setD_junkk k s0))
       = DfRet Z_STREAM_END s2
    /\ zs_out (d_strm s2) = enc /\ zs_in (d_strm s2) = [].
Proof.
  intros level windowBits ao k x enc E. revert E. unfold zr_deflate_k.
  destruct (defl_new level 8 windowBits 8 ZR_STRATEGY) as [s0|]; [|intros E; discriminate E].
  cbv zeta.
  match goal with |- context [deflate Z_FINISH ?s1] =>
    destruct (deflate Z_FINISH s1) as [code s2|] eqn:Ed; [|intros E; discriminate E] end.
  destruct (Z.eqb_spec code Z_STREAM_END) as [->|]; [|intros E; discriminate E].
  cbn [andb].
  destruct (zs_in (d_strm s2)) as [|b r] eqn:Ei; cbn [nilb]; [|intros E; discriminate E].
  intros E. injection E as <-.
  exists s0, s2. split; [reflexivity|]. split; [exact Ed|]. split; [reflexivity | exact Ei].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The tree invariant at the junk entry                                  *)
(* ------------------------------------------------------------------------- *)

(** [jk_ok] from the junk's own facts: bl_count is 0 outside [[0, 15]] and every [dl] is nonnegative. *)
Lemma treeinv_keep : forall T,
  (forall b, b < 0 \/ 15 < b -> ts_blcount T b = 0) ->
  DlNn (ts_trees T TK_L) -> DlNn (ts_trees T TK_D) -> DlNn (ts_trees T TK_BL) ->
  ZRTreeInv (tr_init (ts_keep T)).
Proof.
  intros T A4 C4 D4 E4.
  unfold tr_init, init_block. cbv zeta.
  split; [|split; [|split; [|split]]].
  - intros b Hb. tprj.
    rewrite !bc_settree. tprj. apply A4. exact Hb.
  - intros i Hi. tprj.
    rewrite set_tree_same.
    apply tree_zero_freq_zero.
    change (Z.of_nat (Z.to_nat BL_CODES)) with BL_CODES.
    lia.
  - intro i. tprj.
    rewrite set_tree_other by (unfold TK_L, TK_BL; lia).
    rewrite set_tree_other by (unfold TK_L, TK_D; lia).
    rewrite set_tree_same.
    unfold t_len at 1. rewrite dl_setfreq. rewrite tree_zero_freq_len.
    exact (C4 i).
  - intro i. tprj.
    rewrite set_tree_other by (unfold TK_D, TK_BL; lia).
    rewrite set_tree_same.
    rewrite tree_zero_freq_len.
    exact (D4 i).
  - intro i. tprj.
    rewrite set_tree_same.
    rewrite tree_zero_freq_len.
    exact (E4 i).
Qed.

Lemma treeinv_init_k : forall k, ZRTreeInv (tr_init (ts_keep (jk_ts k))).
Proof. intros k. exact (jk_ok k). Qed.

Lemma statzero_init_k : forall k,
  ts_optlen (tr_init (ts_keep (jk_ts k))) = 0 /\ ts_statlen (tr_init (ts_keep (jk_ts k))) = 0.
Proof. intros k. split; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The lz invariant at the junk entry                                    *)
(* ------------------------------------------------------------------------- *)

Lemma chaincl_reset_k : forall g wbits hbits wrap k,
  GeomOk2 g wbits hbits ->
  ChainCl g (fun _ => False) (ls_junkk g wrap k).
Proof.
  intros g wbits hbits wrap k Hg.
  unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
  unfold lm_init, clear_hash. lsimp.
  constructor.
  - constructor; try (intros p Hp; exact (False_ind _ Hp)).
    + intros h Hh. lsimp. left.
      destruct ((0 <=? h) && (h <? dg_hash_size g)); reflexivity.
    + intros h Hh Hgt. exfalso.
      revert Hgt. lsimp.
      destruct ((0 <=? h) && (h <? dg_hash_size g));
        unfold NIL, flr, zzero, zconst;
        (intros Hx; pose proof (Z.le_max_l 0 (0 - dg_w_size g)); lia).
  - intros p Hp. destruct Hp.
  - lsimp. reflexivity.
  - unfold SyncOK. lsimp. intros _ Hla.
    unfold MIN_MATCH in Hla. lia.
Qed.

Theorem dsinv_init_k : forall g wbits hbits wrap k x s,
  GeomOk2 g wbits hbits ->
  d_cfg s = g ->
  d_wrap s = wrap ->
  d_ls s = ls_junkk g wrap k ->
  ts_symbuf (d_ts s) = ts_symbuf (tr_init ts_new) ->
  ts_symnext (d_ts s) = ts_symnext (tr_init ts_new) ->
  ts_trees (d_ts s) TK_L = ts_trees (tr_init (ts_keep (jk_ts k))) TK_L ->
  ts_trees (d_ts s) TK_D = ts_trees (tr_init (ts_keep (jk_ts k))) TK_D ->
  zs_in (d_strm s) = x ->
  zs_done (d_strm s) = [] ->
  zs_totalin (d_strm s) = 0 ->
  CkInv wrap (d_strm s) ->
  Forall (fun b => 0 <= b < 256) x ->
  DsInv g wrap 0 (fun _ => False) [] s.
Proof.
  intros g wbits hbits wrap k x s Hg Ecfg Ewrap Els Esb Esn EtL EtD
         Ein Edn Eti HK Hx.
  assert (Ess : ls_strstart (d_ls s) = ls_strstart (d_ls (deflate_reset g wrap)))
    by (rewrite Els; reflexivity).
  assert (Ela : ls_lookahead (d_ls s) = ls_lookahead (d_ls (deflate_reset g wrap)))
    by (rewrite Els; reflexivity).
  assert (Ews : ls_windowsize (d_ls s) = ls_windowsize (d_ls (deflate_reset g wrap)))
    by (rewrite Els; reflexivity).
  constructor.
  - exact Ecfg.
  - exact Ewrap.
  - constructor.
    + rewrite Ess.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      lia.
    + rewrite Ela.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      lia.
    + rewrite Ess, Ela, Ews.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)). lia.
    + rewrite Ews.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      reflexivity.
    + lia.
    + rewrite Edn, Ess, Ela.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      change (zlen []) with 0. lia.
    + rewrite Eti, Edn. reflexivity.
    + rewrite Edn. apply Forall_nil.
    + rewrite Ein. exact Hx.
    + rewrite Ess, Ela.
      unfold deflate_reset; cbn [d_ls]; unfold lm_init, clear_hash; lsimp.
      intros i Hi. lia.
  - exact HK.
  - rewrite Els.
    exact (chaincl_reset_k g wbits hbits wrap k Hg).
  - rewrite Esb, Esn.
    cbn [tr_init ts_symnext init_block].
    apply bt_nil; try reflexivity.
  - split.
    + intros i Hi. rewrite EtL.
      cbn [count_L].
      change (ts_trees (tr_init (ts_keep (jk_ts k))) TK_L)
        with (t_setfreq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees (jk_ts k) TK_L))
                END_BLOCK 1).
      unfold t_setfreq, t_freq. cbn [tr_fc].
      destruct (Z.eqb_spec i END_BLOCK) as [->|Hne].
      * rewrite zset_same. reflexivity.
      * rewrite zset_other by exact Hne.
        change (tr_fc (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees (jk_ts k) TK_L)) i)
          with (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 (ts_trees (jk_ts k) TK_L)) i).
        rewrite tree_zero_freq_spec.
        replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat L_CODES))) with true
          by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt;
              change (Z.of_nat (Z.to_nat L_CODES)) with L_CODES; lia).
        reflexivity.
    + intros i Hi. rewrite EtD.
      cbn [count_D].
      change (ts_trees (tr_init (ts_keep (jk_ts k))) TK_D)
        with (tree_zero_freq (Z.to_nat D_CODES) 0 (ts_trees (jk_ts k) TK_D)).
      rewrite tree_zero_freq_spec.
      replace ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat D_CODES))) with true
        by (symmetry; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt;
            change (Z.of_nat (Z.to_nat D_CODES)) with D_CODES; lia).
      reflexivity.
  - apply Forall_nil.
  - rewrite Els, Edn.
    unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    cbn [resolve]. reflexivity.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. lia.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. lia.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. left. reflexivity.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. intro H. lia.
  - unfold MatchCand.
    rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    intro H. unfold MIN_MATCH in H. exfalso. lia.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    unfold MIN_MATCH, MAX_MATCH. lia.
  - rewrite Els. unfold ls_junkk, ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    unfold MIN_MATCH, MAX_MATCH. lia.
  - rewrite Esn.
    cbn [tr_init init_block ts_symnext set_matches set_symnext
         set_statlen set_optlen set_tree set_bw].
    pose proof (g2_se_lo _ _ _ Hg). lia.
Qed.

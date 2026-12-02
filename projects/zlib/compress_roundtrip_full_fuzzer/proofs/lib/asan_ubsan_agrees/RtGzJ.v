(** * RtGzJ — RT's one-call deflate from a JUNK entry and at ANY room (J2-G2, g-residue,           ).

    gzio's deflateInit2 takes its window and prev arrays from malloc, so they hold whatever the allocator gave
    (S5's [dFg] keeps that junk); RT's [deflate_reset] has zero arrays.  And gzio calls deflate with
    [avail_out = want = 8192], not deflateBound.  [zr_deflate_j level wb ao J P x] is RT's [zr_deflate] with the
    window [J], the prev array [P] and the room [ao] as parameters ([zr_deflate] is its instance at zero arrays and
    deflateBound, by computation, [zr_deflate_j_std]).

    RT's lz invariant is junk-blind at the entry: [WinInv] constrains the window only below
    [strstart + lookahead] (empty there), and [ChainCl] with no inserted position constrains prev nowhere and needs
    only [head] cleared, which [lm_init] does.  So [dsinv_init_j] / [chaincl_reset_j] are SwInit's [dsinv_init] and
    SwChain's [chaincl_reset] at a junk entry, with the same proofs.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit.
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

(** The entry LSt with junk window and prev. *)
Definition ls_junk (g : DeflGeom) (wrap : Z) (J P : zarr) : LSt :=
  setL_prev P (setL_window J (d_ls (deflate_reset g wrap))).

Definition rt_reset_j (g : DeflGeom) (wrap : Z) (J P : zarr) : DSt :=
  setD_ls (ls_junk g wrap J P) (deflate_reset g wrap).

(** RT's one deflate(Z_FINISH) call from the junk entry, room [ao]. *)
Definition zr_deflate_j (level windowBits ao : Z) (J P : zarr) (x : list Z) : option (list Z) :=
  match defl_new level 8 windowBits 8 ZR_STRATEGY with
  | None => None
  | Some s0 =>
      let s0j := setD_ls (setL_prev P (setL_window J (d_ls s0))) s0 in
      let s1 := setD_strm (setZ_availout ao (setZ_in x (d_strm s0j))) s0j in
      match deflate Z_FINISH s1 with
      | DfUnmodelled => None
      | DfRet code s2 =>
          if Z.eqb code Z_STREAM_END then Some (zs_out (d_strm s2)) else None
      end
  end.

(** At zero arrays and deflateBound it is RT's [zr_deflate]. *)
Lemma zr_deflate_j_std : forall level windowBits x,
  zr_deflate_j level windowBits (zr_deflate_bound windowBits (zlen x)) zzero zzero x = zr_deflate level windowBits x.
Proof.
  intros level windowBits x. unfold zr_deflate_j, zr_deflate.
  destruct (defl_new level 8 windowBits 8 ZR_STRATEGY) as [s0|] eqn:E; [|reflexivity].
  cbv zeta.
  assert (Es : setD_ls (setL_prev zzero (setL_window zzero (d_ls s0))) s0 = s0).
  { unfold defl_new in E. destruct (defl_init2 level 8 windowBits 8 ZR_STRATEGY) as [g|]; [|discriminate E].
    injection E as <-. reflexivity. }
  rewrite Es. reflexivity.
Qed.

(** ** The lz invariant at the junk entry *)

Lemma chaincl_reset_j : forall g wbits hbits wrap J P,
  GeomOk2 g wbits hbits ->
  ChainCl g (fun _ => False) (ls_junk g wrap J P).
Proof.
  intros g wbits hbits wrap J P Hg.
  unfold ls_junk, deflate_reset. cbn [d_ls].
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

Theorem dsinv_init_j : forall g wbits hbits wrap J P x s,
  GeomOk2 g wbits hbits ->
  d_cfg s = g ->
  d_wrap s = wrap ->
  d_ls s = ls_junk g wrap J P ->
  ts_symbuf (d_ts s) = ts_symbuf (tr_init ts_new) ->
  ts_symnext (d_ts s) = ts_symnext (tr_init ts_new) ->
  ts_trees (d_ts s) TK_L = ts_trees (tr_init ts_new) TK_L ->
  ts_trees (d_ts s) TK_D = ts_trees (tr_init ts_new) TK_D ->
  zs_in (d_strm s) = x ->
  zs_done (d_strm s) = [] ->
  zs_totalin (d_strm s) = 0 ->
  CkInv wrap (d_strm s) ->
  Forall (fun b => 0 <= b < 256) x ->
  DsInv g wrap 0 (fun _ => False) [] s.
Proof.
  intros g wbits hbits wrap J P x s Hg Ecfg Ewrap Els Esb Esn EtL EtD
         Ein Edn Eti HK Hx.
  (* the scalar fields of the junk entry are the reset state's *)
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
    exact (chaincl_reset_j g wbits hbits wrap J P Hg).
  - rewrite Esb, Esn.
    cbn [tr_init ts_symnext init_block].
    apply bt_nil; try reflexivity.
  - split.
    + intros i Hi. rewrite EtL.
      cbn [count_L].
      change (ts_trees (tr_init ts_new) TK_L)
        with (t_setfreq (tree_zero_freq (Z.to_nat L_CODES) 0 tzero)
                END_BLOCK 1).
      unfold t_setfreq, t_freq. cbn [tr_fc].
      destruct (Z.eqb_spec i END_BLOCK) as [->|Hne].
      * rewrite zset_same. reflexivity.
      * rewrite zset_other by exact Hne.
        change (tr_fc (tree_zero_freq (Z.to_nat L_CODES) 0 tzero) i)
          with (t_freq (tree_zero_freq (Z.to_nat L_CODES) 0 tzero) i).
        rewrite tree_zero_freq_spec.
        destruct ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat L_CODES)));
          reflexivity.
    + intros i Hi. rewrite EtD.
      cbn [count_D].
      change (ts_trees (tr_init ts_new) TK_D)
        with (tree_zero_freq (Z.to_nat D_CODES) 0 tzero).
      rewrite tree_zero_freq_spec.
      destruct ((0 <=? i) && (i <? 0 + Z.of_nat (Z.to_nat D_CODES)));
        reflexivity.
  - apply Forall_nil.
  - rewrite Els, Edn.
    unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    cbn [resolve]. reflexivity.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. lia.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. lia.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. left. reflexivity.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp. intro H. lia.
  - unfold MatchCand.
    rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    intro H. unfold MIN_MATCH in H. exfalso. lia.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    unfold MIN_MATCH, MAX_MATCH. lia.
  - rewrite Els. unfold ls_junk, deflate_reset. cbn [d_ls].
    unfold lm_init, clear_hash. lsimp.
    unfold MIN_MATCH, MAX_MATCH. lia.
  - rewrite Esn.
    cbn [tr_init init_block ts_symnext set_matches set_symnext
         set_statlen set_optlen set_tree set_bw].
    pose proof (g2_se_lo _ _ _ Hg). lia.
Qed.

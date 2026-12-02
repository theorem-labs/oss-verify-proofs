(*         (lane B by-product, for        's P2 / K bound): the literal / length and distance trees' depth bound at the
   PBL levels. At OverlayNeed's flush prefix with LS = 128 / 256, every code up to the tree's max code has length
   0 .. 9 / 0 .. 11 at fY5: a leaf of weight f >= 1 (zlib's pads weigh 1) at depth l has fib(l + 1) f + fib(l) <= the
   tree's total <= LS < fib(Hd + 3) (HuffFib's caps through PblTree.post_facts). *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffFib
     HuffSpec HuffFlush HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayCmp PblShare PblTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

(** the depth bound of the level: 9 at LS = 128, 11 at LS = 256 *)
Definition pbl_hd (n : Z) : Z := if n =? 128 then 9 else 11.

Definition PBL_DEPTH : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> (LS s = 128 \/ LS s = 256) ->
  (forall j, 0 <= j <= bt_mc s TL -> 0 <= Len fY5 TL j <= pbl_hd (LS s))
  /\ (forall j, 0 <= j <= bt_mc s TD -> 0 <= Len fY5 TD j <= pbl_hd (LS s)).

(** one tree: every used code sits at depth 1 .. Hd once the total is at most n < fib(Hd + 3) *)
Lemma tree_depth11 : forall s0 t s' L Lz n Hd, bt_pre s0 t -> bt_post s0 t s' L Lz ->
  bt_Ftot s0 t <= n -> n < fibZ (Hd + 3) -> 0 <= Hd -> n < fibZ (sd_max_length t + 3) ->
  forall j, In j (bt_U s0 t) -> Lz j = L j /\ 1 <= L j <= Hd.
Proof.
  intros s0 t s' L Lz n Hd PR B FT HD H0 FM j Hj.
  destruct (post_facts s0 t s' L Lz PR B ltac:(lia)) as (PF & _).
  destruct (PF j Hj) as (EZ & _ & LR & FIB).
  destruct (bt_U_facts s0 t) as (_ & RG & _ & _ & NZ & Z1 & _).
  assert (F1 : 1 <= bt_F s0 t j).
  { destruct (RG j Hj) as (RJ & _). pose proof (bp_freq s0 t PR j RJ) as FN.
    destruct (Z.eq_dec (Freq s0 t j) 0) as [E|E]; [rewrite (Z1 j Hj E); lia|].
    rewrite (proj2 (NZ j RJ E)). lia. }
  split; [exact EZ|]. split; [lia|].
  destruct (Z_le_gt_dec (L j) Hd) as [X|X]; [exact X| exfalso].
  assert (M : fibZ (Hd + 3) <= fibZ (L j + 2)) by (apply fibZ_mono; lia).
  rewrite fibZ_rec in M by lia.
  pose proof (fibZ_nonneg (L j)). pose proof (fibZ_nonneg (L j + 1)). nia.
Qed.

Theorem pbl_depth : PBL_DEPTH.
Proof.
  intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2.
  destruct NP as (FB & EfY1 & EfY2 & EfY3 & EfY4 & EfY5).
  assert (HD : LS s < fibZ (pbl_hd (LS s) + 3) /\ 0 <= pbl_hd (LS s)).
  { destruct LS2 as [E|E]; rewrite E; (split; [vm_compute; reflexivity| unfold pbl_hd; destruct (Z.eqb _ _); lia]). }
  destruct HD as (HD1 & HD2).
  assert (FM : forall t, sd_max_length t = 15 -> LS s < fibZ (sd_max_length t + 3)).
  { intros t E. rewrite E. change (fibZ (15 + 3)) with 2584. lia. }
  pose proof (L_range syms s buf len last FB) as (LR1 & LR2).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5
              (set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)))
              EfY1 EfY2 EfY3 EfY4 EfY5 eq_refl)
    as (LL & LzL & LD' & LzD & LB & LzB & b4 & FF).
  pose proof (@ff_B1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as B1.
  pose proof (@ff_B2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as B2.
  pose proof (@ff_P1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as PR1.
  pose proof (@ff_P2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as PR2.
  pose proof (@ff_FC1D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as FC1D.
  pose proof (@ff_LENS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LENS.
  pose proof (@ff_LEND _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LEND.
  pose proof (@ff_ZL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as ZL.
  pose proof (@ff_ZD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as ZD.
  pose proof (fs0_tree_fc syms s buf len last FB) as FS0.
  (* ---- the literal / length tree: total nS + 1 (no pad once a symbol exists), or at most 3 ---- *)
  assert (EUL : bt_U (fs0 s) TL = bt_U s TL) by (unfold bt_U; rewrite FS0; reflexivity).
  assert (ETL : bt_Ftot (fs0 s) TL = bt_Ftot s TL) by (unfold bt_Ftot; rewrite FS0; reflexivity).
  destruct (bt_Ftot_TL syms s buf len last FB) as (FTL & NPL).
  assert (FTL' : bt_Ftot s TL <= LS s).
  { destruct (Z_le_gt_dec 1 (nS syms)) as [NS1|NS0]; [| lia].
    assert (EX0 : exists x0, In x0 syms)
      by (destruct syms as [|x0 r0]; [unfold nS in NS1; cbn [length] in NS1; lia| exists x0; left; reflexivity]).
    destruct EX0 as (x0 & X0IN).
    destruct (lcode_range syms s buf len last FB x0 X0IN) as (LC0 & LM0 & LL0).
    assert (LC256 : sym_lcode x0 <> 256).
    { destruct (ism x0) eqn:EI; [specialize (LM0 eq_refl); lia| specialize (LL0 eq_refl); lia]. }
    assert (F256 : Freq s TL 256 <> 0).
    { rewrite (fbs_freq_l syms s buf len last FB 256 ltac:(unfold L_CODES; lia)).
      change (256 =? END_BLOCK) with true. cbv beta iota. unfold zcount. lia. }
    assert (FX0 : Freq s TL (sym_lcode x0) <> 0).
    { rewrite (fbs_freq_l syms s buf len last FB (sym_lcode x0) ltac:(unfold L_CODES; lia)).
      assert (ZP : 1 <= zcount (fun dl => sym_lcode dl =? sym_lcode x0) syms).
      { unfold zcount. clear -X0IN. induction syms as [|y r IH]; [destruct X0IN|]. cbn [filter].
        destruct X0IN as [<-|X]; [rewrite Z.eqb_refl; cbn [length]; lia|].
        destruct (sym_lcode y =? sym_lcode x0); cbn [length]; [lia| exact (IH X)]. }
      destruct (sym_lcode x0 =? END_BLOCK); lia. }
    assert (NPL0 : bt_npad s TL = 0).
    { apply (npad_zero s TL 256 (sym_lcode x0)); unfold sd_elems, L_CODES; lia. }
    lia. }
  assert (TLU : forall j, In j (bt_U s TL) -> Len fY5 TL j = LL j /\ 1 <= LL j <= pbl_hd (LS s)).
  { intros j Hj. destruct (LENS j Hj) as (EL5 & _).
    rewrite <- EUL in Hj.
    destruct (tree_depth11 (fs0 s) TL fY1 LL LzL (LS s) (pbl_hd (LS s)) PR1 B1 ltac:(lia) HD1 HD2
                (FM TL eq_refl) j Hj) as (EZ & D).
    rewrite EL5, EZ. split; [reflexivity| exact D]. }
  (* ---- the distance tree: total at most LS (OverlayFlush.FtotD, pads only below two used codes) ---- *)
  assert (EUD : bt_U fY1 TD = bt_U s TD) by (unfold bt_U; rewrite FC1D; reflexivity).
  assert (ETD : bt_Ftot fY1 TD = bt_Ftot s TD) by (unfold bt_Ftot; rewrite FC1D; reflexivity).
  pose proof (FtotD syms s buf len last FB) as (FD1 & FD2).
  assert (FTD : bt_Ftot s TD <= LS s).
  { rewrite bt_Ftot_eq.
    assert (SU1 : zsum (map (Freq s TD) (Ulist (tree_fc s TD) TD)) = zsum (map (Freq s TD) (ziota 0 30))).
    { unfold Ulist. pose proof (sum_Ul (tree_fc s TD) (fun _ => 1) (sd_elems TD) ltac:(unfold sd_elems, D_CODES; lia)) as X.
      rewrite (zsum_map_ext (fun j => arr_get (tree_fc s TD) j * 1) (Freq s TD)) in X by (intros; unfold Freq; ring).
      rewrite (zsum_map_ext (fun j => arr_get (tree_fc s TD) j * 1) (Freq s TD)) in X by (intros; unfold Freq; ring).
      exact X. }
    revert SU1. unfold bt_npad, pads. destruct (Ulist (tree_fc s TD) TD) as [|a [|b r]]; cbn [map zsum zlen length];
      unfold zlen; cbn [length Z.of_nat]; intros SU1; lia. }
  assert (TDU : forall j, In j (bt_U s TD) -> Len fY5 TD j = LD' j /\ 1 <= LD' j <= pbl_hd (LS s)).
  { intros j Hj. destruct (LEND j Hj) as (EL5 & _).
    rewrite <- EUD in Hj.
    destruct (tree_depth11 fY1 TD fY2 LD' LzD (LS s) (pbl_hd (LS s)) PR2 B2 ltac:(lia) HD1 HD2
                (FM TD eq_refl) j Hj) as (EZ & D).
    rewrite EL5, EZ. split; [reflexivity| exact D]. }
  split.
  - intros j Hj. destruct (in_dec Z.eq_dec j (bt_U s TL)) as [I|I].
    + destruct (TLU j I) as (E & D). rewrite E. lia.
    + rewrite (ZL j Hj I). lia.
  - intros j Hj. destruct (in_dec Z.eq_dec j (bt_U s TD)) as [I|I].
    + destruct (TDU j I) as (E & D). rewrite E. lia.
    + rewrite (ZD j Hj I). lia.
Qed.

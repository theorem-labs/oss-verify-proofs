(*         (lane B of PBL_SMALL, P7): dyn_need's conclusion at LS = 128 / 256, from lane B's P1 (PblSav), P5 (PblX),
   P6 (PblCodes and the two walks PblWalkL / PblWalkD) and the tree facts (PblTree), with lanes A and C's obligations
   P2_obl / P3_obl / P4_obl as Section hypotheses until they land. The chain, scaled by PBL_K:
     K (THDR + X) <= (20 - mun) 1024 KR (3 CH + hsplit3 TL + hsplit3 TD) + mun 3072 KR S + 60 KR Xp
                  <= the header constant + walk_L + walk_D <= pbl_total <= (8n - 12) K,
   and vsize fXh = vsize fX7 + THDR, vsize fX7 = vsize fY6 + 3 <= 19. *)
From Stdlib Require Import ZArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffFib
     HuffSpec HuffFlush HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayCmp PblShare PblCheck PblX
     PblSav PblTree PblWalk PblWalkL PblWalkD PblPrices PblCodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zcount_zero11 : forall (p : Z * Z -> bool) l, (forall x, In x l -> p x = false) -> zcount p l = 0.
Proof.
  intros p l H. unfold zcount. induction l as [|x r IH]; cbn [filter length]; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma zcount_pos11 : forall (p : Z * Z -> bool) l x, In x l -> p x = true -> 1 <= zcount p l.
Proof.
  intros p l x Hx Hp. unfold zcount. induction l as [|y r IH]; [destruct Hx|]. cbn [filter].
  destruct Hx as [<-|Hx]; [rewrite Hp; cbn [length]; lia|]. destruct (p y); cbn [length]; [lia| exact (IH Hx)].
Qed.

Lemma wsum_add11 : forall f g b, wsum (fun y => f y + g y) b = wsum f b + wsum g b.
Proof. intros f g b. unfold wsum. rewrite <- zsum_map_add. apply zsum_map_ext. intros y _. ring. Qed.

Lemma ziota286 : ziota 0 286 = ziota 0 256 ++ [256] ++ ziota 257 29.
Proof. vm_compute. reflexivity. Qed.

Lemma zsum_zero11 : forall l, zsum (map (fun _ : Z => 0) l) = 0.
Proof. intros l. induction l; cbn; lia. Qed.

Lemma zl_eval : forall (F : Z -> Z) pE pN pM (q : Z -> Z),
  zsum (map (fun c => if c =? 256 then pE else pN * F c + (if 257 <=? c then pM * F c + zpos (q c) else 0)) (ziota 0 286))
  = pE + pN * (zsum (map F (ziota 0 256)) + zsum (map F (ziota 257 29))) + pM * zsum (map F (ziota 257 29))
    + zsum (map (fun k => zpos (q k)) (ziota 257 29)).
Proof.
  intros. rewrite ziota286, !map_app, !zsum_app. cbn [map zsum]. rewrite Z.eqb_refl.
  rewrite (zsum_ext_ziota _ (fun c => pN * F c) 0 256)
    by (intros c Hc; destruct (Z.eqb_spec c 256); [lia|]; destruct (Z.leb_spec 257 c); lia).
  rewrite (zsum_ext_ziota _ (fun c => (pN + pM) * F c + zpos (q c)) 257 29)
    by (intros c Hc; destruct (Z.eqb_spec c 256); [lia|]; destruct (Z.leb_spec 257 c); [ring| lia]).
  rewrite zsum_map_add, !zsum_map_mul. ring.
Qed.

Lemma ztot_split : forall (F : Z -> Z),
  zsum (map F (ziota 0 286)) = zsum (map F (ziota 0 256)) + F 256 + zsum (map F (ziota 257 29)).
Proof. intros F. rewrite ziota286, !map_app, !zsum_app. cbn [map zsum]. lia. Qed.

Lemma zhi_split : forall (F : Z -> Z),
  zsum (map (fun c => F c * (if 257 <=? c then 1 else 0)) (ziota 0 286)) = zsum (map F (ziota 257 29)).
Proof.
  intros F. rewrite ziota286, !map_app, !zsum_app. cbn [map zsum].
  rewrite (zsum_ext_ziota _ (fun _ => 0) 0 256) by (intros c Hc; destruct (Z.leb_spec 257 c); lia).
  rewrite (zsum_ext_ziota _ F 257 29) by (intros c Hc; destruct (Z.leb_spec 257 c); lia).
  rewrite zsum_zero11. change (257 <=? 256) with false. cbv beta iota. lia.
Qed.

(** the Kraft sum over a walk's range, from Kraft over the used list *)
Lemma kraft_range : forall (L Lt : Z -> Z) (U : list Z) mx, NoDup U ->
  (forall c, 0 <= c <= mx -> ~ In c U -> L c = 0) -> (forall j, In j U -> L j = Lt j) ->
  zsum (map (fun j => 2 ^ (15 - Lt j)) U) = 2 ^ 15 ->
  zsum (map (fun c => if L c =? 0 then 0 else 2 ^ (15 - L c)) (ziota 0 (Z.to_nat (mx + 1)))) <= 2 ^ 15.
Proof.
  intros L Lt U mx ND ZU EU KU. rewrite zsum_indic_filter. rewrite <- KU.
  transitivity (zsum (map (fun j => 2 ^ (15 - L j)) U)).
  - apply zsum_sub.
    + apply NoDup_filter. apply NoDup_ziota.
    + intros j Hj. apply filter_In in Hj. destruct Hj as (Hj & NE). apply in_ziota in Hj.
      apply negb_true_iff, Z.eqb_neq in NE.
      destruct (in_dec Z.eq_dec j U) as [I|I]; [exact I|]. exfalso. apply NE. apply ZU; [lia| exact I].
    + intros j Hj. apply Z.pow_nonneg. lia.
  - apply Z.eq_le_incl. apply zsum_map_ext. intros j Hj. rewrite (EU j Hj). reflexivity.
Qed.

Section ASM.
  Variable syms : list (Z * Z).
  Variable s : deflate_state.
  Variable buf : option Z.
  Variables len last : Z.
  Hypothesis FB : FBS syms s buf len last.
  Variables fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh : deflate_state.
  Hypothesis EfY1 : fY1 = build_tree (fs0 s) TL.
  Hypothesis EfY2 : fY2 = build_tree fY1 TD.
  Hypothesis EfY3 : fY3 = scan_tree fY2 TL (ds_l_max_code fY2).
  Hypothesis EfY4 : fY4 = scan_tree fY3 TD (ds_d_max_code fY3).
  Hypothesis EfY5 : fY5 = build_tree fY4 TB.
  Hypothesis EfY6 : fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)).
  Hypothesis EfX7 : fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3.
  Hypothesis EfXh : fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1).
  (** lanes A and C *)
  Hypothesis H2 : P2_obl.
  Hypothesis H3 : P3_obl.
  Hypothesis H4 : P4_obl.
  (** the level's certificate *)
  Variables (Hd : Z) (P : pbl_prices).
  Hypothesis LS2 : LS s = 128 \/ LS s = 256.
  Hypothesis P6 : P6_codes (LS s) (pbl_cap (LS s)) Hd P.
  Hypothesis HDB : 0 <= Hd <= 15 /\ LS s < fibZ (Hd + 3).
  Hypothesis PPOS : 0 <= pP1 P /\ 0 <= pP2 P /\ 0 <= pP3 P /\ 0 <= pK1 P /\ 0 <= pK2 P /\ 0 <= pN P.
  Hypothesis PRN : forall d, 0 <= pr P d.

  Local Set Warnings "-notation-for-abbreviation".
  Local Notation n := (LS s).
  Local Notation FT := (Freq s TL).
  Local Notation FD := (Freq s TD).
  Local Notation LT := (Len fY5 TL).
  Local Notation LD := (Len fY5 TD).

  (** a leaf under the Fibonacci cap at total weight <= n is at depth <= Hd, and its weight is <= pbl_cap n *)
  Lemma cap_of_fib : forall l f Ft, 1 <= l -> 1 <= f -> Ft <= n -> fibZ (l + 1) * f + fibZ l <= Ft ->
    l <= Hd /\ f <= pbl_cap n l.
  Proof.
    intros l f Ft Hl Hf HFt HF. destruct HDB as (HD1 & HD2).
    pose proof (fibZ_nonneg l) as N0. pose proof (fibZ_nonneg (l + 1)) as N1.
    assert (FP : 1 <= fibZ (l + 1)) by (pose proof (fibZ_mono 1 (l + 1) ltac:(lia)) as X; rewrite fibZ_1 in X; exact X).
    split.
    - destruct (Z_le_gt_dec l Hd) as [X|X]; [exact X| exfalso].
      assert (M : fibZ (Hd + 3) <= fibZ (l + 2)) by (apply fibZ_mono; lia).
      rewrite fibZ_rec in M by lia. nia.
    - unfold pbl_cap. apply Z.div_le_lower_bound; [lia|]. nia.
  Qed.

  Theorem asm_need : ds_opt_len fY6 < ds_static_len fY6 -> vsize fXh + excess (dyncost fXh) syms <= 8 * n + 7.
  Proof.
    intros OPT.
    destruct PPOS as (PP1 & PP2 & PP3 & PK1 & PK2 & PN).
    pose proof (L_range syms s buf len last FB) as (LR1 & LR2).
    (* ---- the header and the flush ---- *)
    destruct (header_sbs syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 fX7 fXh EfX7 EfXh)
      as (EL & ED & HS).
    cbv zeta in HS. destruct HS as (FXH & _ & _ & T14 & _ & L256 & _ & _ & TEQ). unfold THDR in T14, TEQ.
    pose proof (P1_ok syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 EfX7 EfXh OPT)
      as HP1. unfold THDRb, Ssav in HP1.
    change (zsum (map (fun c => arr_get (tree_fc s TL) c * (stat_lenL c - Len fY5 TL c)) (ziota 0 286)))
      with (zsum (map (fun c => FT c * (stat_lenL c - LT c)) (ziota 0 286))) in HP1.
    change (zsum (map (fun d => arr_get (tree_fc s TD) d * (5 - Len fY5 TD d)) (ziota 0 30)))
      with (zsum (map (fun d => FD d * (5 - LD d)) (ziota 0 30))) in HP1.
    destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6)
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
    pose proof (@ff_RL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RL.
    pose proof (@ff_RD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RD.
    pose proof (@ff_SU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as SU.
    pose proof (@ff_S256 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as S256.
    pose proof (@ff_PD6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as PD6.
    pose proof (@ff_BV6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as BV6.
    pose proof (@fbs_bi_valid _ _ _ _ _ FB) as BIV.
    pose proof (fs0_tree_fc syms s buf len last FB) as FS0.
    (* ---- vsize ---- *)
    assert (VS7 : vsize fX7 = vsize fY6 + 3) by (rewrite EfX7; apply send_bits_size).
    assert (VS6 : vsize fY6 <= 16) by (unfold vsize; rewrite PD6, BV6; lia).
    (* ---- at least one symbol (else S <= 6 < 14 <= THDR) ---- *)
    assert (NS1 : 1 <= nS syms).
    { destruct (Z_le_gt_dec 1 (nS syms)) as [X|X]; [exact X| exfalso].
      assert (E0 : syms = []) by (unfold nS in X; destruct syms as [|x r]; [reflexivity| cbn [length] in X; lia]).
      pose proof (sumL_syms syms s buf len last FB (fun c => stat_lenL c - LT c)) as SL0.
      pose proof (sumD_syms syms s buf len last FB (fun d => 5 - LD d)) as SD0.
      rewrite E0 in SL0, SD0. cbn [csum] in SL0, SD0. cbv beta in SL0, SD0.
      change (stat_lenL 256) with 7 in SL0. lia. }
    assert (EX0 : exists x0, In x0 syms)
      by (destruct syms as [|x0 r0]; [unfold nS in NS1; cbn [length] in NS1; lia| exists x0; left; reflexivity]).
    destruct EX0 as (x0 & X0IN).
    assert (FNNL : forall j, 0 <= j < 286 -> 0 <= FT j).
    { intros j Hj. pose proof (bp_freq (fs0 s) TL PR1 j ltac:(unfold sd_elems, L_CODES; lia)) as X.
      unfold Freq in X |- *. rewrite FS0 in X. exact X. }
    assert (FNND : forall j, 0 <= j < 30 -> 0 <= FD j).
    { intros j Hj. pose proof (bp_freq fY1 TD PR2 j ltac:(unfold sd_elems, D_CODES; lia)) as X.
      unfold Freq in X |- *. rewrite FC1D in X. exact X. }
    (* ======== the literal / length tree ======== *)
    assert (EUL : bt_U (fs0 s) TL = bt_U s TL) by (unfold bt_U; rewrite FS0; reflexivity).
    assert (EFL : forall j, bt_F (fs0 s) TL j = bt_F s TL j) by (intros j; unfold bt_F; rewrite FS0; reflexivity).
    assert (ETL : bt_Ftot (fs0 s) TL = bt_Ftot s TL) by (unfold bt_Ftot; rewrite FS0; reflexivity).
    destruct (bt_Ftot_TL syms s buf len last FB) as (FTL & NPL).
    destruct (lcode_range syms s buf len last FB x0 X0IN) as (LC0 & LM0 & LL0).
    assert (LC256 : sym_lcode x0 <> 256).
    { destruct (ism x0) eqn:EI; [specialize (LM0 eq_refl); lia| specialize (LL0 eq_refl); lia]. }
    assert (F256 : FT 256 = 1).
    { rewrite (fbs_freq_l syms s buf len last FB 256 ltac:(unfold L_CODES; lia)).
      rewrite zcount_zero11; [reflexivity|]. intros x Hx. apply Z.eqb_neq.
      destruct (lcode_range syms s buf len last FB x Hx) as (_ & LM & LLt).
      destruct (ism x) eqn:EI; [specialize (LM eq_refl); lia| specialize (LLt eq_refl); lia]. }
    assert (FX0 : FT (sym_lcode x0) <> 0).
    { rewrite (fbs_freq_l syms s buf len last FB (sym_lcode x0) ltac:(unfold L_CODES; lia)).
      pose proof (zcount_pos11 (fun dl => sym_lcode dl =? sym_lcode x0) syms x0 X0IN (Z.eqb_refl _)).
      destruct (sym_lcode x0 =? END_BLOCK); lia. }
    assert (NPL0 : bt_npad s TL = 0).
    { apply (npad_zero s TL 256 (sym_lcode x0)); unfold sd_elems, L_CODES; lia. }
    rewrite NPL0, Z.add_0_r in FTL.
    assert (FTOTL : bt_Ftot (fs0 s) TL < fibZ (sd_max_length TL + 3))
      by (rewrite ETL, FTL; change (fibZ (sd_max_length TL + 3)) with 2584; lia).
    destruct (post_facts (fs0 s) TL fY1 LL LzL PR1 B1 FTOTL) as (PFL & KRL).
    rewrite EUL in PFL, KRL. change (sd_max_length TL) with 15 in PFL, KRL.
    destruct (bt_U_facts s TL) as (NDL & RGL & _ & _ & NZL & _ & _ & _).
    assert (UL_F : forall j, In j (bt_U s TL) -> FT j <> 0).
    { intros j Hj. unfold bt_U, UP in Hj. unfold bt_npad in NPL0.
      destruct (pads (tree_fc s TL) TL) eqn:EP; [| unfold zlen in NPL0; cbn [length] in NPL0; lia].
      rewrite app_nil_r in Hj. unfold Ulist in Hj. apply Ul_in in Hj; [| unfold sd_elems, L_CODES; lia]. exact (proj2 Hj). }
    assert (TLU : forall j, In j (bt_U s TL) -> LT j = LL j /\ 1 <= LL j <= Hd /\ 1 <= FT j <= pbl_cap n (LL j)).
    { intros j Hj. destruct (PFL j Hj) as (EZ & _ & LRj & FIB). destruct (LENS j Hj) as (EL5 & _).
      rewrite EFL, ETL, FTL in FIB. destruct (RGL j Hj) as (RJ & _). unfold sd_elems, L_CODES in RJ.
      assert (FJ : 1 <= FT j) by (pose proof (FNNL j ltac:(lia)); pose proof (UL_F j Hj); lia).
      rewrite (proj2 (NZL j ltac:(unfold sd_elems, L_CODES; lia) (UL_F j Hj))) in FIB.
      destruct (cap_of_fib (LL j) (FT j) (nS syms + 1) ltac:(lia) FJ ltac:(lia) FIB) as (D1 & D2).
      split; [rewrite EL5, EZ; reflexivity|]. split; [lia| lia]. }
    assert (MXL : 256 <= bt_mc s TL <= 285) by (pose proof (RGL 256 S256); lia).
    pose proof (walk_L n Hd P P6 (conj PP1 (conj PP2 (conj PK1 PN))) LT FT (bt_mc s TL) MXL ltac:(lia) F256
                  ltac:(intros c Hc Hl;
                        destruct (in_dec Z.eq_dec c (bt_U s TL)) as [I|I]; [| exfalso; apply Hl; apply ZL; [lia| exact I]];
                        destruct (TLU c I) as (E1 & E2 & E3); rewrite E1; lia)
                  ltac:(intros c Hc Hl;
                        destruct (Z.eq_dec (FT c) 0) as [E|E]; [exact E| exfalso];
                        destruct (NZL c ltac:(unfold sd_elems, L_CODES; lia) E) as (I & _);
                        destruct (TLU c I) as (E1 & E2 & _); lia)
                  ltac:(intros c Hc;
                        destruct (Z.eq_dec (FT c) 0) as [E|E]; [exact E| exfalso];
                        destruct (NZL c ltac:(unfold sd_elems, L_CODES; lia) E) as (I & _);
                        pose proof (RGL c I); lia)
                  FNNL
                  (kraft_range LT LL (bt_U s TL) (bt_mc s TL) NDL ZL (fun j Hj => proj1 (TLU j Hj))
                     ltac:(rewrite <- KRL; apply zsum_map_ext; intros j Hj; reflexivity))) as WL.
    (* ======== the distance tree ======== *)
    assert (EUD : bt_U fY1 TD = bt_U s TD) by (unfold bt_U; rewrite FC1D; reflexivity).
    assert (EFD : forall j, bt_F fY1 TD j = bt_F s TD j) by (intros j; unfold bt_F; rewrite FC1D; reflexivity).
    assert (ETD : bt_Ftot fY1 TD = bt_Ftot s TD) by (unfold bt_Ftot; rewrite FC1D; reflexivity).
    pose proof (FtotD syms s buf len last FB) as (FD1 & FD2).
    assert (FTD : bt_Ftot s TD <= n).
    { rewrite bt_Ftot_eq.
      assert (SU1 : zsum (map (Freq s TD) (Ulist (tree_fc s TD) TD)) = zsum (map (Freq s TD) (ziota 0 30))).
      { unfold Ulist. pose proof (sum_Ul (tree_fc s TD) (fun _ => 1) (sd_elems TD) ltac:(unfold sd_elems, D_CODES; lia)) as X.
        rewrite (zsum_map_ext (fun j => arr_get (tree_fc s TD) j * 1) (Freq s TD)) in X by (intros; unfold Freq; ring).
        rewrite (zsum_map_ext (fun j => arr_get (tree_fc s TD) j * 1) (Freq s TD)) in X by (intros; unfold Freq; ring).
        exact X. }
      revert SU1. unfold bt_npad, pads. destruct (Ulist (tree_fc s TD) TD) as [|a [|b r]]; cbn [map zsum zlen length];
        unfold zlen; cbn [length Z.of_nat]; intros SU1; lia. }
    assert (FTOTD : bt_Ftot fY1 TD < fibZ (sd_max_length TD + 3))
      by (rewrite ETD; change (fibZ (sd_max_length TD + 3)) with 2584; lia).
    destruct (post_facts fY1 TD fY2 LD' LzD PR2 B2 FTOTD) as (PFD & KRD).
    rewrite EUD in PFD, KRD. change (sd_max_length TD) with 15 in PFD, KRD.
    destruct (bt_U_facts s TD) as (NDD & RGD & _ & _ & NZD & _ & _ & ZLD).
    assert (TDU : forall j, In j (bt_U s TD) -> LD j = LD' j /\ 1 <= LD' j <= 15
                  /\ ((1 <= FD j /\ LD' j <= Hd /\ FD j <= pbl_cap n (LD' j)) \/ (FD j = 0 /\ LD' j = 1 /\ j <= 2))).
    { intros j Hj. destruct (PFD j Hj) as (EZ & _ & LRj & FIB). destruct (LEND j Hj) as (EL5 & _).
      rewrite EFD, ETD in FIB. destruct (RGD j Hj) as (RJ & _). unfold sd_elems, D_CODES in RJ.
      split; [rewrite EL5, EZ; reflexivity|]. split; [exact LRj|].
      destruct (Z.eq_dec (FD j) 0) as [F0|F1].
      - right. split; [exact F0|].
        assert (IP : In j (pads (tree_fc s TD) TD)).
        { unfold bt_U, UP in Hj. apply in_app_or in Hj. destruct Hj as [Hj|Hj]; [| exact Hj]. exfalso.
          unfold Ulist in Hj. apply Ul_in in Hj; [| unfold sd_elems, D_CODES; lia]. exact (proj2 Hj F0). }
        destruct (pads_small TD (tree_fc s TD)) as (_ & PS). destruct (PS j IP) as (J2 & _).
        assert (NP : bt_npad s TD <> 0) by (unfold bt_npad; destruct (pads (tree_fc s TD) TD); [destruct IP| unfold zlen; cbn; lia]).
        pose proof (pads_two s TD NP) as Z2.
        split; [| lia].
        exact (two_leaves_depth1 (bt_U s TD) LD' Z2 (fun j' Hj' => proj1 (proj2 (proj2 (PFD j' Hj')))) KRD j Hj).
      - left. assert (FJ : 1 <= FD j) by (pose proof (FNND j ltac:(lia)); lia).
        rewrite (proj2 (NZD j ltac:(unfold sd_elems, D_CODES; lia) F1)) in FIB.
        destruct (cap_of_fib (LD' j) (FD j) (bt_Ftot s TD) ltac:(lia) FJ FTD FIB) as (D1 & D2). lia. }
    pose proof (walk_D n Hd P P6 (conj PP3 PK2) PRN LD FD (bt_mc s TD) RD
                  ltac:(intros c Hc Hl;
                        destruct (in_dec Z.eq_dec c (bt_U s TD)) as [I|I]; [| exfalso; apply Hl; apply ZD; [lia| exact I]];
                        destruct (TDU c I) as (E1 & E2 & [E3|E3]); rewrite E1; split; [lia| left; lia| lia| right; lia])
                  ltac:(intros c Hc Hl;
                        destruct (Z.eq_dec (FD c) 0) as [E|E]; [exact E| exfalso];
                        destruct (NZD c ltac:(unfold sd_elems, D_CODES; lia) E) as (I & _);
                        destruct (TDU c I) as (E1 & E2 & _); lia)
                  ltac:(intros c Hc;
                        destruct (Z.eq_dec (FD c) 0) as [E|E]; [exact E| exfalso];
                        destruct (NZD c ltac:(unfold sd_elems, D_CODES; lia) E) as (I & _);
                        pose proof (RGD c I); lia)
                  (kraft_range LD LD' (bt_U s TD) (bt_mc s TD) NDD ZD (fun j Hj => proj1 (TDU j Hj))
                     ltac:(rewrite <- KRD; apply zsum_map_ext; intros j Hj; reflexivity))) as WD.
    (* ======== X <= the (u, v) split (P5), regrouped by code ======== *)
    assert (LXH : forall t c, Len fXh t c = Len fY5 t c).
    { intros t c. rewrite FXH.
      exact (proj1 (sbs_tabs syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 fX7 EfX7 _) t c). }
    destruct P6 as (_ & _ & _ & _ & _ & PUV & PTOT).
    assert (X5 : 1024 * excess (dyncost fXh) syms <= csum (msplit fXh (pu P) (pv P)) syms).
    { apply (P5_ok syms fXh 1024 Hd (pu P) (pv P)); [lia| lia| | | exact PUV].
      - intros x Hx H0. rewrite LXH.
        destruct (dyncost_dcost syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 fX7 fXh EfX7
                    EfXh LL LzL LD' LzD LB LzB b4 FF x Hx) as (_ & _ & DL & _).
        specialize (DL H0). rewrite dl_projL, Len_proj, LXH in DL. lia.
      - intros [d lc] Hx H0. cbn [fst snd] in H0 |- *. rewrite !LXH.
        destruct (SU (d, lc) Hx) as (UL1 & UD1).
        assert (IM : ism (d, lc) = true) by (unfold ism; cbn [fst]; destruct (Z.eqb_spec d 0); [contradiction| reflexivity]).
        specialize (UD1 IM). unfold sym_lcode in UL1. unfold sdc in UD1. cbn [fst] in UD1.
        destruct (Z.eqb_spec d 0) as [|_]; [contradiction|].
        replace (arr_get length_code_a lc + LITERALS + 1) with (arr_get length_code_a lc + 257) in UL1 by (unfold LITERALS; lia).
        destruct (TLU _ UL1) as (E1 & E2 & _). destruct (TDU _ UD1) as (E3 & E4 & [E5|E5]).
        + rewrite E1, E3. lia.
        + exfalso. rewrite (fbs_freq_d syms s buf len last FB (d_code (d - 1)) ltac:(pose proof (RGD _ UD1); unfold sd_elems, D_CODES in *; lia)) in E5.
          destruct E5 as (E5 & _).
          pose proof (zcount_pos11 (fun dl => match sym_dcode dl with Some j' => j' =? d_code (d - 1) | None => false end)
                        syms (d, lc) Hx ltac:(unfold sym_dcode; destruct (Z.eqb_spec d 0); [contradiction| apply Z.eqb_refl])).
          lia. }
    assert (XP : csum (msplit fXh (pu P) (pv P)) syms
                 = zsum (map (fun c => FT c * (if 257 <=? c then pu P (LT c + lextra c) else 0)) (ziota 0 286))
                   + zsum (map (fun c => FD c * pv P (LD c + dextra c)) (ziota 0 30))).
    { pose proof (sumL_syms syms s buf len last FB (fun c => if 257 <=? c then pu P (LT c + lextra c) else 0)) as SA.
      pose proof (sumD_syms syms s buf len last FB (fun d => pv P (LD d + dextra d))) as SB.
      cbv beta in SA, SB. change (257 <=? 256) with false in SA. cbv iota in SA. rewrite SA, SB, Z.add_0_r. rewrite <- csum_add11.
      apply csum_ext_in11. intros [d lc] Hx. unfold msplit. rewrite !LXH.
      destruct (lcode_range syms s buf len last FB (d, lc) Hx) as (_ & LM & LLt).
      unfold ism, sym_lcode, sdc in *. cbn [fst snd] in *.
      destruct (Z.eqb_spec d 0) as [->|NZ]; cbn [negb] in *.
      - specialize (LLt eq_refl). destruct (Z.leb_spec 257 lc); [lia| lia].
      - specialize (LM eq_refl). destruct (Z.leb_spec 257 (arr_get length_code_a lc + LITERALS + 1)); [| lia].
        unfold lextra, dextra. replace (arr_get length_code_a lc + LITERALS + 1) with (arr_get length_code_a lc + 257)
          by (unfold LITERALS; lia).
        replace (arr_get length_code_a lc + 257 - 257) with (arr_get length_code_a lc) by lia. reflexivity. }
    (* ======== the header: 3 THDR <= 3 CH + the two splits (P2, P3, P4) ======== *)
    assert (NP : NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5) by exact (conj FB (conj EfY1 (conj EfY2 (conj EfY3 (conj EfY4 EfY5))))).
    pose proof (H2 _ _ _ _ _ _ _ _ _ _ NP LS2) as HC.
    pose proof (H3 _ _ _ _ _ _ _ _ _ _ NP LS2) as HB.
    pose proof (H4 _ _ _ _ _ _ _ _ _ _ NP LS2) as HSP.
    pose proof (wsum_add11 (fun y => Len fY5 TB y) blx (ds_bl_tree_fc fY4)) as W1.
    pose proof (wsum_add11 (pbl_R n) blx (ds_bl_tree_fc fY4)) as W2. cbv beta in W1, W2.
    assert (TH3 : 3 * (vsize fXh - vsize fX7)
                  <= 3 * PBL_CH + hsplit3 (pbl_R n) LT (bt_mc s TL) + hsplit3 (pbl_R n) LD (bt_mc s TD)).
    { unfold PBL_CH. rewrite TEQ. lia. }
    (* ======== the resources: symbols, matches, EOB, q, r ======== *)
    pose proof (zl_eval FT (pE P) (pN P) (pM P) (pq P)) as ZE.
    pose proof (ztot_split FT) as ZS. pose proof (FtotL syms s buf len last FB) as FTL1.
    assert (NLL : zsum (map FT (ziota 0 256)) + zsum (map FT (ziota 257 29)) = nS syms) by lia.
    rewrite NLL in ZE.
    assert (MATCH : zsum (map FT (ziota 257 29)) = zsum (map FD (ziota 0 30))).
    { rewrite <- zhi_split. rewrite FD1.
      rewrite (sumL_syms syms s buf len last FB (fun c => if 257 <=? c then 1 else 0)). change (257 <=? 256) with false. cbv iota. rewrite Z.add_0_r.
      apply csum_ext_in11. intros x Hx. destruct (lcode_range syms s buf len last FB x Hx) as (_ & LM & LLt).
      destruct (ism x) eqn:EI; [specialize (LM eq_refl)| specialize (LLt eq_refl)];
        destruct (Z.leb_spec 257 (sym_lcode x)); lia. }
    rewrite MATCH in ZE.
    assert (ZDE : zsum (map (fun c => - pM P * FD c + zpos (pr P c)) (ziota 0 30))
                  = - pM P * zsum (map FD (ziota 0 30)) + zsum (map (fun c => zpos (pr P c)) (ziota 0 30)))
      by (rewrite zsum_map_add, zsum_map_mul; reflexivity).
    assert (NN1 : pN P * nS syms <= pN P * (n - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    (* ======== the chain ======== *)
    unfold pbl_total in PTOT.
    assert (ZP2 : zpos (29 * pP2 P) = 29 * pP2 P) by (unfold zpos; lia).
    assert (ZPN : zpos (pN P) = pN P) by (unfold zpos; lia).
    rewrite ZP2, ZPN in PTOT.
    assert (MAIN : vsize fXh - vsize fX7 + excess (dyncost fXh) syms <= 8 * n - 12).
    { unfold PBL_K, PBL_KR in *. destruct LS2 as [E|E]; rewrite E in *; cbn [pbl_mun Z.eqb] in *;
        change (pbl_mun 128) with 9 in *; change (pbl_mun 256) with 8 in *; lia. }
    lia.
  Qed.
End ASM.

Lemma nth_nonneg11 : forall (l : list Z) k, forallb (fun x => 0 <=? x) l = true -> 0 <= nth k l 0.
Proof.
  intros l k H. revert k. induction l as [|x r IH]; intros k; destruct k; cbn [nth]; try lia.
  - cbn [forallb] in H. apply andb_true_iff in H. destruct H as (H & _). apply Z.leb_le in H. exact H.
  - apply IH. cbn [forallb] in H. apply andb_true_iff in H. exact (proj2 H).
Qed.

(** P7 at both levels: the n = 128 certificate (depth 9) and the n = 256 one (depth 11), lanes A and C's obligations
    still hypotheses *)
Theorem P7_ok : P2_obl -> P3_obl -> P4_obl ->
  forall syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh,
  FBS syms s buf len last ->
  fY1 = build_tree (fs0 s) TL -> fY2 = build_tree fY1 TD -> fY3 = scan_tree fY2 TL (ds_l_max_code fY2) ->
  fY4 = scan_tree fY3 TD (ds_d_max_code fY3) -> fY5 = build_tree fY4 TB ->
  fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)) ->
  fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3 ->
  fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1) ->
  P7_need syms s fY6 fXh.
Proof.
  intros H2 H3 H4 syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh FB E1 E2 E3 E4 E5 E6 E7 Eh LS2 OPT.
  destruct LS2 as [E|E].
  - refine (asm_need syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh E1 E2 E3 E4 E5 E6 E7 Eh H2 H3 H4
              9 pbl_P128 (or_introl E) _ _ _ _ OPT).
    + rewrite E. exact P6_codes_128.
    + rewrite E. split; [lia|]. vm_compute. reflexivity.
    + cbn [pP1 pP2 pP3 pK1 pK2 pN pbl_P128]. lia.
    + intros d. cbn [pr pbl_P128]. apply nth_nonneg11. vm_compute. reflexivity.
  - refine (asm_need syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh E1 E2 E3 E4 E5 E6 E7 Eh H2 H3 H4
              11 pbl_P256 (or_intror E) _ _ _ _ OPT).
    + rewrite E. exact P6_codes_256.
    + rewrite E. split; [lia|]. vm_compute. reflexivity.
    + cbn [pP1 pP2 pP3 pK1 pK2 pN pbl_P256]. lia.
    + intros d. cbn [pr pbl_P256]. apply nth_nonneg11. vm_compute. reflexivity.
Qed.

(*         (lane B of PBL_SMALL, P1): the dynamic block is chosen only if its header costs less than it saves.
   OverlayDyn.header_sbs: payload + EOB + THDR <= opt_len; flush_rec's ff_SL: static_len = Sstat syms; per symbol,
   static cost - dynamic cost = (static length - dynamic length) of its literal / length code, plus 5 - the distance
   code's length for a match (the extra bits cancel); OverlayFlush.sumL_syms / sumD_syms regroup the symbols by code at
   the block's frequencies (the EOB's frequency 1 included). *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffSpec
     HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayCmp PblShare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma csum_add11 : forall (f g : Z * Z -> Z) l, csum (fun x => f x + g x) l = csum f l + csum g l.
Proof. intros f g l. induction l as [|x r IH]; cbn [csum]; lia. Qed.

Lemma csum_ext_in11 : forall (f g : Z * Z -> Z) l, (forall x, In x l -> f x = g x) -> csum f l = csum g l.
Proof.
  intros f g l H. induction l as [|x r IH]; cbn [csum]; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma csum_sub_eq11 : forall (f g : Z * Z -> Z) l, csum f l - csum (fun x => f x - g x) l = csum g l.
Proof. intros f g l. induction l as [|x r IH]; cbn [csum]; lia. Qed.

Lemma stat_lenL_static : forall j, 0 <= j < 288 -> arr_get static_ltree_dl j = stat_lenL j.
Proof.
  intros j Hj. rewrite static_ltree_len by exact Hj. unfold stat_lenL.
  destruct (Z.ltb_spec j 144); destruct (Z.leb_spec j 143); try lia;
  destruct (Z.ltb_spec j 256); destruct (Z.leb_spec j 255); try lia;
  destruct (Z.ltb_spec j 280); destruct (Z.leb_spec j 279); lia.
Qed.

Section P1.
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

  Theorem P1_ok : P1_sav s fY5 fY6 fX7 fXh.
  Proof.
    unfold P1_sav, THDRb, Ssav. intros OPT.
    destruct (header_sbs syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 fX7 fXh EfX7 EfXh)
      as (EL & ED & HS).
    cbv zeta in HS. destruct HS as (_ & _ & _ & _ & OL & _).
    unfold THDR in OL.
    destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6)
      as (LL & LzL & LD & LzD & LB & LzB & b4 & FF).
    pose proof (@ff_SL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as SL.
    pose proof (@ff_LENS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LENS.
    pose proof (@ff_LEND _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LEND.
    pose proof (@ff_SU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as SU.
    pose proof (@ff_S256 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as S256.
    (* S by symbol: the regrouped sums *)
    change (zsum (map (fun c => arr_get (tree_fc s TL) c * (stat_lenL c - Len fY5 TL c)) (ziota 0 286)))
      with (zsum (map (fun c => Freq s TL c * (stat_lenL c - Len fY5 TL c)) (ziota 0 286))).
    change (zsum (map (fun d => arr_get (tree_fc s TD) d * (5 - Len fY5 TD d)) (ziota 0 30)))
      with (zsum (map (fun d => Freq s TD d * (5 - Len fY5 TD d)) (ziota 0 30))).
    assert (SL1 : zsum (map (fun c => Freq s TL c * (stat_lenL c - Len fY5 TL c)) (ziota 0 286))
                  = csum (fun x => stat_lenL (sym_lcode x) - Len fY5 TL (sym_lcode x)) syms + (stat_lenL 256 - Len fY5 TL 256))
      by exact (sumL_syms syms s buf len last FB (fun c => stat_lenL c - Len fY5 TL c)).
    assert (SD1 : zsum (map (fun d => Freq s TD d * (5 - Len fY5 TD d)) (ziota 0 30))
                  = csum (fun x => if ism x then 5 - Len fY5 TD (sdc x) else 0) syms)
      by exact (sumD_syms syms s buf len last FB (fun d => 5 - Len fY5 TD d)).
    rewrite SL1, SD1.
    (* static cost - dynamic cost, symbol by symbol *)
    assert (PS : csum OverlayFlush.scost syms - csum (dyncost fXh) syms
                 = csum (fun x => stat_lenL (sym_lcode x) - Len fY5 TL (sym_lcode x)) syms
                   + csum (fun x => if ism x then 5 - Len fY5 TD (sdc x) else 0) syms).
    { rewrite <- csum_add11.
      assert (E : csum (dyncost fXh) syms
                  = csum (fun x => OverlayFlush.scost x
                                   - ((stat_lenL (sym_lcode x) - Len fY5 TL (sym_lcode x))
                                      + (if ism x then 5 - Len fY5 TD (sdc x) else 0))) syms).
      { apply csum_ext_in11. intros [d lc] Hx.
        destruct (dyncost_dcost syms s buf len last FB fY1 fY2 fY3 fY4 fY5 fY6 EfY1 EfY2 EfY3 EfY4 EfY5 EfY6 fX7 fXh EfX7
                    EfXh LL LzL LD LzD LB LzB b4 FF (d, lc) Hx) as (DC & _).
        rewrite DC. destruct (lcode_range syms s buf len last FB (d, lc) Hx) as (LR & LRM & LRL).
        destruct (SU (d, lc) Hx) as (UL & UD).
        destruct (LENS _ UL) as (EL1 & _).
        unfold dcost, OverlayFlush.scost, ism, sdc, sym_lcode in *. cbn [fst snd] in *.
        destruct (Z.eqb_spec d 0) as [->|NZ].
        - cbn [negb] in *. rewrite xbits_TL. destruct (Z.leb_spec 257 lc); [lia|].
          rewrite (stat_lenL_static lc) by lia. rewrite <- EL1. lia.
        - cbn [negb] in *. specialize (LRM eq_refl). specialize (UD eq_refl).
          destruct (LEND _ UD) as (ED1 & _).
          rewrite xbits_TL, xbits_TD by lia.
          destruct (Z.leb_spec 257 (arr_get length_code_a lc + LITERALS + 1)); [| lia].
          replace (arr_get length_code_a lc + LITERALS + 1 - 257) with (arr_get length_code_a lc) by (unfold LITERALS; lia).
          rewrite (stat_lenL_static (arr_get length_code_a lc + LITERALS + 1)) by lia.
          rewrite <- EL1, <- ED1. lia. }
      rewrite E. apply csum_sub_eq11. }
    destruct (LENS 256 S256) as (E256 & _).
    unfold Sstat in SL. change (stat_lenL 256) with 7. lia.
  Qed.
End P1.

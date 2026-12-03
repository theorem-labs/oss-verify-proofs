(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFast DeflInvSlow2 DeflInvStored DeflInvMain
  RefDeflStored7 RefDeflStored9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflAiKit.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).
#[local] Abbreviation AI s := (cs_avail_in (ds_strm s)).

 
Lemma ai_tally_lit : forall s c, AI (fst (tr_tally_lit s c)) = AI s.
Proof.
  intros s c. unfold tr_tally_lit. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

 
Lemma slow_body_break : forall s flush s1, deflate_slow_body s flush = (s1, LBreak) ->
  ds_lookahead s < MIN_LOOKAHEAD /\ s1 = fill_window s /\ ds_lookahead (fill_window s) = 0.
Proof.
  intros s flush s1 E. unfold deflate_slow_body in E.
  destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD) eqn:L.
  - apply Z.ltb_lt in L.
    destruct (Z.ltb (ds_lookahead (fill_window s)) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH) eqn:C1.
    + cbv beta iota zeta in E. injection E as _ E2. discriminate E2.
    + destruct (Z.eqb (ds_lookahead (fill_window s)) 0) eqn:C2.
      * cbv beta iota zeta in E. injection E as E1. apply Z.eqb_eq in C2. split; [exact L|]. split; [symmetry; exact E1| exact C2].
      * exfalso. cbv beta iota zeta in E.
        repeat match type of E with
               | context [if ?b then _ else _] => destruct b
               | context [match ?p with (_, _) => _ end] => destruct p
               | context [match ?r with Some _ => _ | None => _ end] => destruct r
               end; discriminate E.
  - exfalso. cbv beta iota zeta in E.
    repeat match type of E with
           | context [if ?b then _ else _] => destruct b
           | context [match ?p with (_, _) => _ end] => destruct p
           | context [match ?r with Some _ => _ | None => _ end] => destruct r
           end; discriminate E.
Qed.

Section BlkSS.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  #[local] Abbreviation DSR0 := (DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

   
  Lemma sloop_ai : forall flush n s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 4 <= ds_level s -> lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n ->
    forall s', deflate_slow_loop n s flush = (s', None) -> AI s' = 0.
  Proof using HPBL.
    intros flush n. induction n as [|n IH]; intros s D Hlv Hst HM s' E.
    - exfalso. unfold DeflInvFast.lzm in HM.
      pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
      pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia.
    - cbn [deflate_slow_loop] in E.
      pose proof (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    flush s D Hlv Hst) as [_ LP].
      destruct (deflate_slow_body s flush) as [s1 o] eqn:EB.
      unfold DeflInvFast.LZPOST in LP. destruct LP as [[EL ES] LP].
      destruct o as [| |bs].
      + destruct LP as (D1 & M1).
        apply (IH s1 D1); [rewrite EL; exact Hlv| unfold lz_strat; rewrite ES; exact Hst| rewrite Nat2Z.inj_succ in HM; lia|
                            exact E].
      + injection E as <-. destruct (slow_body_break s flush s1 EB) as (L & -> & L0).
        exact (GzDeflAiKit.fw_break_ai ws hs PBL ILEN OCAP tot0 s D L L0).
      + discriminate E.
  Qed.

  Lemma lz_fuel_ok : forall s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> DeflInvFast.lzm s < Z.of_nat (lz_fuel s).
  Proof.
    intros s D. pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
    rewrite Z2Nat.id by lia. lia.
  Qed.

   
  Lemma rb_fields : forall x n r1 rx, 0 < n <= AI x -> read_buf x (RB_window (ds_strstart x)) n = (r1, rx) ->
    ds_strstart r1 = ds_strstart x /\ ds_block_start r1 = ds_block_start x /\ AI r1 = AI x - n.
  Proof.
    intros x n r1 rx Hn E. unfold read_buf in E. cbv zeta in E.
    assert (EL : (if n <? AI x then n else AI x) = n) by (destruct (Z.ltb_spec n (AI x)); lia).
    rewrite EL in E. replace (n =? 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
    injection E as E1 _. subst r1.
    split; [reflexivity|]. split; [reflexivity|].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  Qed.

  Lemma rbw_fields : forall x n, 0 < n <= AI x ->
    ds_strstart (RefDeflStored9.rbw x n) = ds_strstart x + n /\ ds_block_start (RefDeflStored9.rbw x n) = ds_block_start x
    /\ AI (RefDeflStored9.rbw x n) = AI x - n.
  Proof.
    intros x n Hn. rewrite <- (RefDeflStored9.rbw_eq x n ltac:(lia) ltac:(lia)).
    destruct (read_buf x (RB_window (ds_strstart x)) n) as [r1 rx] eqn:ER.
    destruct (rb_fields x n r1 rx Hn ER) as (A & B & C). cbv zeta. cbn [ds_strstart ds_block_start ds_strm set_insert set_strstart].
    split; [lia|]. split; [exact B | exact C].
  Qed.

  Lemma slide2_fields : forall x,
    ds_strstart (RefDeflStored7.slide2 x) = ds_strstart x - ds_w_size x
    /\ ds_block_start (RefDeflStored7.slide2 x) = ds_block_start x - ds_w_size x
    /\ ds_strm (RefDeflStored7.slide2 x) = ds_strm x.
  Proof.
    intros x. unfold RefDeflStored7.slide2. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
  Qed.

   
  Lemma mid_full : forall s, DSR0 s -> 0 < AI (RefDeflStored9.mid_post s) ->
    ws <= ds_strstart (RefDeflStored9.mid_post s) - ds_block_start (RefDeflStored9.mid_post s).
  Proof.
    intros s D HAI.
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & _ & _ & AIP & _ & AI3 & MNR & MN0).
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ s D) as (_ & (BS0 & BS1) & _ & _).
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS.
    pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ DS) as C. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ DS) as I.
    pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS) as EW.
    pose proof (cf_wsz _ C) as WSZ. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_look _ _ _ _ I) as LK.
    destruct (Z.eq_dec (RefDeflStored9.mid_n s) 0) as [N0|N0].
    { destruct (MN0 N0) as [A0|LT]; [exfalso; rewrite AI3, N0, A0 in HAI; lia | lia]. }
    rewrite AI3 in HAI.
    unfold RefDeflStored9.mid_post.
    replace (negb (RefDeflStored9.mid_n s =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N0).
    unfold RefDeflStored9.mid_n, RefDeflStored9.mid_hv2, RefDeflStored9.mid_s2 in *.
    unfold RefDeflStored9.mid_hv in *.
    destruct (RefDeflStored9.mid_c s) eqn:MC.
    - destruct (slide2_fields s) as (S1 & S2 & S3).
      rewrite S3 in *.
      destruct (Z.ltb_spec (AI s) (ds_window_size s - ds_strstart s + ds_w_size s)) as [L|L]; [lia|].
      destruct (rbw_fields (RefDeflStored7.slide2 s) (ds_window_size s - ds_strstart s + ds_w_size s) ltac:(rewrite S3; lia)) as (R1 & R2 & _).
      rewrite R1, R2, S1, S2. lia.
    - destruct (Z.ltb_spec (AI s) (ds_window_size s - ds_strstart s)) as [L|L]; [lia|].
      unfold RefDeflStored9.mid_c, RefDeflStored9.mid_hv in MC.
      replace (ds_window_size s - ds_strstart s <? AI s) with true in MC by (symmetry; apply Z.ltb_lt; lia).
      cbn [andb] in MC. apply Z.leb_gt in MC.
      destruct (rbw_fields s (ds_window_size s - ds_strstart s) ltac:(lia)) as (R1 & R2 & _).
      rewrite R1, R2. lia.
  Qed.

   
  Lemma stored_blk : forall s, DSR0 s ->
    let '(s', bs) := deflate_stored s Z_BLOCK in
    (bs = need_more \/ bs = block_done) /\ 0 <= AO s' /\ AO s' <= AO s /\ (0 < AO s -> AO s' < AO s \/ AI s' = 0).
  Proof.
    intros s D.
    pose proof (DeflInvStored.dsr0_wf ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & _ & AO0).
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D)) as CL0.
    pose proof (dc_in _ _ _ _ CL0) as IN0. pose proof (dc_ni _ _ _ _ CL0) as NI0. pose proof (dc_ai _ _ _ _ CL0) as AI0.
    pose proof (dc_ilen32 _ _ _ _ CL0) as IL0.
    unfold deflate_stored. cbv zeta.
    destruct (DeflInvStored.sloopA_run ws hs PBL ILEN OCAP tot0 Z_BLOCK (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))
                (Z.to_nat (AO s + 1)) s D ltac:(discriminate) ltac:(rewrite Z2Nat.id by lia; lia)) as [_ LP].
    destruct (deflate_stored_loop (Z.to_nat (AO s + 1)) s Z_BLOCK (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))
      as [s1 last].
    destruct LP as (D1 & EL & AI1 & AO1 & SAME). subst last.
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D1)) as CL1.
    pose proof (dc_in _ _ _ _ CL1) as IN1. pose proof (dc_ni _ _ _ _ CL1) as NI1.
    rewrite Z.eqb_refl. cbn [negb].
    change (negb (Z.eqb Z_BLOCK Z_NO_FLUSH)) with true. change (negb (Z.eqb Z_BLOCK Z_FINISH)) with true. cbn [andb].
    rewrite RefDeflStored9.ds_used_eq.
    destruct (DeflInvStored.sused_run ws hs PBL ILEN OCAP tot0 (AI s) s1 D1 ltac:(lia) AI1 ltac:(lia)) as (_ & D2 & E2).
    set (s2 := RefDeflStored9.used_post (AI s) s1) in *.
    pose proof (DeflInvStored.dsr0_wf ws hs PBL ILEN OCAP tot0 s2 D2) as (_ & _ & _ & AO2).
    destruct (Z.eqb (AI s2) 0 && Z.eqb (ds_strstart s2) (ds_block_start s2)) eqn:EB.
    { apply andb_prop in EB as [EB _]. apply Z.eqb_eq in EB.
      assert (Ea : AO s2 = AO s1) by (rewrite E2; reflexivity).
      split; [right; reflexivity|]. split; [exact AO2|]. split; [lia|]. intros _. right. exact EB. }
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s2 D2) as (_ & D3 & HV & HV2 & AIP & AO3 & _ & _ & _).
    rewrite (RefDeflStored9.mid_eq Z_BLOCK s2 HV HV2 AIP).
    destruct (DeflInvStored.sfin_run ws hs PBL ILEN OCAP tot0 Z_BLOCK (RefDeflStored9.mid_post s2) D3 ltac:(unfold Z_BLOCK; lia))
      as (_ & SP & FP).
    pose proof (mid_full s2 D2) as MF.
    set (m := RefDeflStored9.mid_post s2) in *.
    revert SP FP. destruct (deflate_stored_fin m Z_BLOCK) as [s' bs]. intros SP FP.
    unfold DeflInvStored.SPOST in SP. destruct SP as (DS' & _ & SR).
    unfold DeflInvStored.FINPROG in FP. destruct FP as (EAI & AOm & FPD).
    pose proof (dc_ao _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ DS')) as AO'.
    assert (Em : AO m = AO s1) by (rewrite AO3, E2; reflexivity).
    split.
    { destruct bs; [left; reflexivity | right; reflexivity | |]; exfalso.
      - cbv [Z_BLOCK Z_FINISH] in SR. discriminate SR.
      - destruct SR as (_ & F). cbv [Z_BLOCK Z_FINISH] in F. discriminate F. }
    split; [exact AO'|]. split; [lia|].
    intros HP. destruct SAME as [ES|LT]; [| left; lia].
    assert (Es1 : AO s1 = AO s) by (rewrite ES; reflexivity).
    destruct (Z.eq_dec (AI m) 0) as [Z0|NZ]; [right; rewrite EAI; exact Z0|].
    left. pose proof (MF ltac:(pose proof (dc_ai _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D3))); lia)) as W.
    destruct FPD as [X | (_ & LTW & _)]; [| exfalso; lia].
    pose proof (X ltac:(lia)). lia.
  Qed.

   
  Lemma slow_blk : forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 3 < ds_level s -> lz_strat s ->
    deflate_slow s Z_BLOCK = (s', block_done) -> AI s' = 0.
  Proof using HPBL.
    intros s s' D Hlv Hst E. unfold deflate_slow in E.
    pose proof (lz_fuel_ok s D) as HF.
    destruct (deflate_slow_loop (lz_fuel s) s Z_BLOCK) as [s1 r] eqn:EL.
    destruct r as [bs|].
    - destruct (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  Z_BLOCK (lz_fuel s) s D ltac:(lia) Hst HF) as [_ LP].
      rewrite EL in LP. destruct LP as (_ & _ & -> & _). injection E as _ X. discriminate X.
    - pose proof (sloop_ai Z_BLOCK (lz_fuel s) s D ltac:(lia) Hst HF s1 EL) as A1.
      cbv zeta in E. apply (f_equal fst) in E. cbn [fst] in E. rewrite <- E.
      rewrite GzDeflAiKit.ai_tail, GzDeflAiKit.ai_set_insert.
      destruct (negb (Z.eqb (ds_match_available s1) 0)); [| exact A1].
      pose proof (ai_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as T.
      destruct (tr_tally_lit s1 (arr_get (ds_window s1) (ds_strstart s1 - 1))) as [t b].
      cbn [fst] in T. transitivity (AI t); [reflexivity| lia].
  Qed.
End BlkSS.

Theorem slow_blk_drain : forall (ws hs PBL ILEN OCAP tot0 : Z), 512 <= PBL ->
  forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 3 < ds_level s -> lz_strat s ->
  deflate_slow s Z_BLOCK = (s', block_done) -> cs_avail_in (ds_strm s') = 0.
Proof. intros ws hs PBL ILEN OCAP tot0 HPBL. exact (slow_blk ws hs PBL ILEN OCAP tot0 HPBL). Qed.

Theorem stored_blk_drain : forall (ws hs PBL ILEN OCAP tot0 : Z), 512 <= PBL ->
  forall s, DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s ->
  let '(s', bs) := deflate_stored s Z_BLOCK in
  (bs = need_more \/ bs = block_done) /\ 0 <= AO s' /\ AO s' <= AO s /\ (0 < AO s -> AO s' < AO s \/ AI s' = 0).
Proof. intros ws hs PBL ILEN OCAP tot0 _. exact (stored_blk ws hs PBL ILEN OCAP tot0). Qed.

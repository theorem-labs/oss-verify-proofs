(*         (PBL P4,            lane C absorbed, P4 to        ): P4_obl, the header split. The bl symbols scan_tree
   counts, weighed by the reference code R plus the repeat codes' extra bits, cost at most hsplit3 per tree: R'(len) per
   used code and Z(gap) per zero run before a used code. OverlayHdr's emits / cover lemmas are the template.
   - a block of k equal nonzero lengths: k literals (k < min_count), or the length once plus REP_3_6 (k >= 4, a new
     length), or REP_3_6 alone (k >= 3, the run goes on); each costs at most k R'(len), R' = max (R len, (R 16 + 2) / 3);
   - a zero run of g codes: chunks of 138 (REPZ_11_138), then the rest as 1 / 2 literal zeros, REPZ_3_10 or
     REPZ_11_138: exactly zgap g. Its cost is owed until the next used code pays Z(g) (pend11's debt), and a run of
     equal nonzero lengths carries its codes' R' as credit until its block is sent. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffFib
     HuffSpec HuffFlush HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayHdr PblShare PblDepth
     PblAsm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

(** the weight of one emitted block: ScanModel.st_upd's counts, weighed by w *)
Definition ecost11 (w : Z -> Z) (e : Z * Z * Z * Z) : Z :=
  let '(mn, cu, pr, ct) := e in
  if ct <? mn then ct * w cu
  else if negb (cu =? 0) then (if negb (cu =? pr) then w cu else 0) + w REP_3_6
  else if ct <=? 10 then w REPZ_3_10 else w REPZ_11_138.

Lemma emit_w11 : forall w mn cu pr ct b,
  arr_len b = 39 -> bnn b -> 0 <= cu <= 15 -> (mn = 3 \/ mn = 4) -> 1 <= ct -> bsum b + ct < 65536 ->
  wsum w (st_upd mn b cu pr ct) = wsum w b + ecost11 w (mn, cu, pr, ct).
Proof.
  intros w mn cu pr ct b L NN Hcu Hmn Hct Hs.
  pose proof (bsum_ge b) as BG.
  unfold st_upd, ecost11, REP_3_6, REPZ_3_10, REPZ_11_138.
  destruct (Z.ltb_spec ct mn).
  - rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN cu); pose proof (BG cu NN ltac:(lia)); lia). ring.
  - destruct (Z.eqb_spec cu 0); cbn [negb].
    + destruct (Z.leb_spec ct 10).
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 17); pose proof (BG 17 NN ltac:(lia)); lia). ring.
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 18); pose proof (BG 18 NN ltac:(lia)); lia). ring.
    + destruct (Z.eqb_spec cu pr); cbn [negb].
      * rewrite wsum_set by lia. rewrite wrap16_id by (pose proof (NN 16); pose proof (BG 16 NN ltac:(lia)); lia). ring.
      * pose proof (NN cu) as N1. pose proof (BG cu NN ltac:(lia)) as G1. pose proof (NN 16) as N2.
        pose proof (BG 16 NN ltac:(lia)) as G2.
        rewrite (wrap16_id (arr_get b cu + 1)) by lia.
        rewrite wsum_set; [| rewrite arr_len_set; exact L| lia].
        rewrite arr_get_set_other by lia. rewrite (wrap16_id (arr_get b 16 + 1)) by lia.
        rewrite wsum_set by lia. ring.
Qed.

Lemma cover_nn11 : forall E, Forall (fun e => 1 <= snd e) E -> 0 <= cover E.
Proof.
  induction E as [|[[[a b] c] d] E IH]; intros H; cbn [cover]; [lia|].
  apply Forall_cons_iff in H. destruct H as (H1 & H2). cbn [snd] in H1. specialize (IH H2). lia.
Qed.

Lemma fold_w11 : forall w E b, arr_len b = 39 -> bnn b ->
  Forall (fun e => let '(mn0, cu, pr, ct) := e in (mn0 = 3 \/ mn0 = 4) /\ 0 <= cu <= 15) E ->
  Forall (fun e => 1 <= snd e) E ->
  bsum b + cover E < 65536 ->
  wsum w (fold_left em_upd E b) = wsum w b + zsum (map (ecost11 w) E).
Proof.
  intros w E. induction E as [|[[[mn0 cu] pr] ct] E IH]; intros b L NN SH CT BS; cbn [fold_left map zsum]; [lia|].
  apply Forall_cons_iff in SH. destruct SH as ((M & C) & SH).
  apply Forall_cons_iff in CT. destruct CT as (C1 & CT). cbn [snd] in C1.
  cbn [cover] in BS. pose proof (cover_nn11 E CT) as CN.
  change (em_upd b (mn0, cu, pr, ct)) with (st_upd mn0 b cu pr ct).
  pose proof (st_upd_ok mn0 b cu pr ct L NN C M C1 ltac:(lia)) as (L1 & NN1 & S1 & _).
  rewrite (IH _ L1 NN1 SH CT ltac:(lia)).
  rewrite (emit_w11 w mn0 cu pr ct b L NN C M C1 ltac:(lia)). ring.
Qed.

(** scan_tree's bl counts are the emitted blocks' st_upd, folded *)
Lemma scan_fold11 : forall s t mc, 0 <= mc -> mc + 1 < arr_len (tree_dl s t) ->
  scan_tree s t mc = set_bl_tree_fc (set_Len s t (mc + 1) 65535) (fold_left em_upd (scan_E s t mc) (ds_bl_tree_fc s)).
Proof.
  intros s t mc Hmc Hmc1.
  set (s1 := set_Len s t (mc + 1) 65535).
  assert (B1 : ds_bl_tree_fc s1 = ds_bl_tree_fc s) by (subst s1; unfold set_Len, set_Dad; destruct t; reflexivity).
  assert (L0 : Len s t 0 = Len s1 t 0).
  { subst s1. rewrite Len_set_Len by lia. destruct (Z.eqb_spec (mc + 1) 0); [lia| reflexivity]. }
  assert (SE : forall f mc0 n p q c mx0 mn0, scan_tree_loop f s1 t mc0 n p q c mx0 mn0
              = set_bl_tree_fc s1 (fold_left em_upd (emits f (Len s1 t) mc0 n p q c mx0 mn0) (ds_bl_tree_fc s))).
  { intros. rewrite <- B1, <- scan_emits, sbf_self. reflexivity. }
  unfold scan_tree, scan_E. cbv zeta. rewrite L0. fold s1. destruct (Len s1 t 0 =? 0); apply SE.
Qed.

Lemma tc_shape11 : forall a b mx mn, tree_counts a b = (mx, mn) ->
  (b = 0 -> mx = 138 /\ mn = 3) /\ (b <> 0 -> (b = a /\ mx = 6 /\ mn = 3) \/ (b <> a /\ mx = 7 /\ mn = 4)).
Proof.
  intros a b mx mn H. unfold tree_counts in H.
  destruct (Z.eqb_spec b 0) as [B|B]; [| destruct (Z.eqb_spec a b) as [E|E]]; injection H as <- <-.
  - split; intros; lia.
  - split; [intros; lia| intros; left; lia].
  - split; [intros; lia| intros; right; lia].
Qed.

Lemma blx_small11 : forall y, 0 <= y <= 15 -> blx y = 0.
Proof.
  intros y Hy. unfold blx, REP_3_6, REPZ_3_10, REPZ_11_138.
  destruct (Z.eqb_spec y 16); [lia|]. destruct (Z.eqb_spec y 17); [lia|]. destruct (Z.eqb_spec y 18); [lia| reflexivity].
Qed.

(** a block of k >= 1 equal nonzero lengths q costs at most k R'(q) (x 3) *)
Lemma ecost_nz11 : forall (R : Z -> Z) mn q p k, (forall y, 0 <= R y) -> 1 <= q <= 15 -> 1 <= k ->
  (q = p /\ mn = 3) \/ (q <> p /\ mn = 4) ->
  3 * ecost11 (fun y => R y + blx y) (mn, q, p, k) <= k * Rp3 R q.
Proof.
  intros R mn q p k RNN Hq Hk SH. unfold ecost11, Rp3, REP_3_6. cbv beta iota.
  rewrite (blx_small11 q) by lia. change (blx 16) with 2.
  pose proof (RNN q). pose proof (RNN 16).
  assert (M1 : 3 * R q <= Z.max (3 * R q) (R 16 + 2)) by lia.
  assert (M2 : R 16 + 2 <= Z.max (3 * R q) (R 16 + 2)) by lia.
  set (M := Z.max (3 * R q) (R 16 + 2)) in *.
  destruct SH as [(QP & M3)|(QP & M4)]; subst mn.
  - destruct (Z.ltb_spec k 3); [nia|]. destruct (Z.eqb_spec q 0); [lia|]. destruct (Z.eqb_spec q p); [|contradiction].
    cbn [negb]. nia.
  - destruct (Z.ltb_spec k 4); [nia|]. destruct (Z.eqb_spec q 0); [lia|]. destruct (Z.eqb_spec q p); [contradiction|].
    cbn [negb]. nia.
Qed.

(** a block of 1 .. 138 zeros costs exactly zgap1 *)
Lemma ecost_z11 : forall (R : Z -> Z) p k, 1 <= k <= 138 ->
  ecost11 (fun y => R y + blx y) (3, 0, p, k) = zgap1 R k.
Proof.
  intros R p k Hk. unfold ecost11, zgap1, REPZ_3_10, REPZ_11_138. cbv beta iota.
  rewrite (blx_small11 0) by lia. change (blx 17) with 3. change (blx 18) with 7.
  destruct (Z.ltb_spec k 3).
  - destruct (Z.leb_spec k 0); [lia|]. destruct (Z.leb_spec k 2); [ring| lia].
  - change (negb (0 =? 0)) with false. cbv iota.
    destruct (Z.leb_spec k 0); [lia|]. destruct (Z.leb_spec k 2); [lia|]. destruct (Z.leb_spec k 10); ring.
Qed.

Lemma hsplit3_go_ext11 : forall R L L' f n u, (forall i, n <= i < n + Z.of_nat f -> L i = L' i) ->
  hsplit3_go R L f n u = hsplit3_go R L' f n u.
Proof.
  intros R L L'. induction f as [|f IH]; intros n u H; cbn [hsplit3_go]; [reflexivity|].
  rewrite (H n) by lia. destruct (L' n =? 0).
  - apply IH. intros i Hi. apply H. lia.
  - rewrite (IH (n + 1) n) by (intros i Hi; apply H; lia). reflexivity.
Qed.

Lemma hsplit3_ext11 : forall R L L' mx, 0 <= mx -> (forall i, 0 <= i <= mx -> L i = L' i) ->
  hsplit3 R L mx = hsplit3 R L' mx.
Proof. intros R L L' mx Hmx H. unfold hsplit3. apply hsplit3_go_ext11. intros i Hi. apply H. lia. Qed.

Section Split.
  Variables (R lens : Z -> Z) (mc : Z).
  Hypothesis RNN : forall y, 0 <= R y.
  Hypothesis MC : 0 <= mc <= 285.
  Hypothesis LR : forall i, 0 <= i <= mc -> 0 <= lens i <= 15.
  Hypothesis LMC : lens mc <> 0.

  (** what the state at position n owes (> 0) or holds (< 0): a zero run's sent chunks; a fresh nonzero run's zero
      gap before it; a nonzero run's c pending codes' R' *)
  Definition pend11 (n q c u j : Z) : Z :=
    if q =? 0 then 3 * j * (R 18 + 7) else if c =? 0 then 3 * zgap R (n - u - 1) else - c * Rp3 R q.

  Lemma pend_q011 : forall n q c u j, q = 0 -> pend11 n q c u j = 3 * j * (R 18 + 7).
  Proof. intros n q c u j Q. unfold pend11. destruct (Z.eqb_spec q 0); [reflexivity| contradiction]. Qed.
  Lemma pend_c011 : forall n q c u j, q <> 0 -> c = 0 -> pend11 n q c u j = 3 * zgap R (n - u - 1).
  Proof.
    intros n q c u j Q C. unfold pend11. destruct (Z.eqb_spec q 0); [contradiction|].
    destruct (Z.eqb_spec c 0); [reflexivity| contradiction].
  Qed.
  Lemma pend_c111 : forall n q c u j, q <> 0 -> c <> 0 -> pend11 n q c u j = - c * Rp3 R q.
  Proof.
    intros n q c u j Q C. unfold pend11. destruct (Z.eqb_spec q 0); [contradiction|].
    destruct (Z.eqb_spec c 0); [contradiction| reflexivity].
  Qed.

  Lemma zgap0_11 : zgap R 0 = 0.
  Proof. reflexivity. Qed.

  Lemma Rp3_nn11 : forall q, 0 <= Rp3 R q.
  Proof. intros q. unfold Rp3. pose proof (RNN 16). lia. Qed.

  Lemma zgap_chunks11 : forall j k, 0 <= j <= 2 -> 1 <= k <= 138 -> zgap R (138 * j + k) = j * (R 18 + 7) + zgap1 R k.
  Proof.
    intros j k Hj Hk. unfold zgap.
    assert (J : j = 0 \/ j = 1 \/ j = 2) by lia.
    destruct J as [ -> | [ -> | -> ] ]; cbn [zgapn].
    - replace (138 * 0 + k) with k by lia. destruct (Z.leb_spec k 138); lia.
    - replace (138 * 1 + k - 138) with k by lia. destruct (Z.leb_spec (138 * 1 + k) 138); [lia|].
      destruct (Z.leb_spec k 138); lia.
    - replace (138 * 2 + k - 138 - 138) with k by lia. destruct (Z.leb_spec (138 * 2 + k) 138); [lia|].
      destruct (Z.leb_spec (138 * 2 + k - 138) 138); lia.
  Qed.

  Lemma emits_split11 : forall f n p q c mx mn u j,
    f = Z.to_nat (mc + 1 - n) -> 0 <= n <= mc + 1 -> q = lens n -> -1 <= u < n -> 0 <= c -> 0 <= j ->
    (forall i, u < i < n -> lens i = 0) ->
    (n <= mc -> (q = 0 -> mx = 138 /\ mn = 3) /\ (q <> 0 -> (q = p /\ mx = 6 /\ mn = 3) \/ (q <> p /\ mx = 7 /\ mn = 4))) ->
    (q <> 0 -> 1 <= c -> u = n - 1) ->
    (q = 0 -> c <= 137 /\ n - 1 - u = 138 * j + c) ->
    3 * zsum (map (ecost11 (fun y => R y + blx y)) (emits f lens mc n p q c mx mn)) + pend11 n q c u j
    <= hsplit3_go R lens f n u.
  Proof.
    induction f as [|f IH]; intros n p q c mx mn u j Ef Hn Hq Hu Hc Hj ZR SH UC ZC.
    - (* past the max code: nothing owed, since the max code is used *)
      assert (EN : n = mc + 1) by lia. cbn [emits hsplit3_go map zsum].
      assert (UM : u = mc).
      { destruct (Z.eq_dec u mc) as [E|E]; [exact E|]. exfalso. apply LMC. apply ZR. lia. }
      destruct (Z.eq_dec q 0) as [Q0|Q0].
      + rewrite (pend_q011 n q c u j Q0). destruct (ZC Q0) as (_ & ZJ). assert (J0 : j = 0) by lia. rewrite J0. lia.
      + destruct (Z.eq_dec c 0) as [C0|C0].
        * rewrite (pend_c011 n q c u j Q0 C0). replace (n - u - 1) with 0 by lia. rewrite zgap0_11. lia.
        * rewrite (pend_c111 n q c u j Q0 C0). pose proof (Rp3_nn11 q). nia.
    - assert (NL : n <= mc) by lia.
      assert (Ef' : f = Z.to_nat (mc + 1 - (n + 1))) by lia.
      pose proof (LR n ltac:(lia)) as LRn.
      destruct (SH NL) as (SH0 & SH1).
      cbn [emits hsplit3_go].
      replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia).
      rewrite <- Hq. cbv beta iota zeta.
      destruct ((c + 1 <? mx) && (q =? lens (n + 1))) eqn:CB.
      + (* the run goes on *)
        apply andb_true_iff in CB. destruct CB as (CM & QQ). apply Z.ltb_lt in CM. apply Z.eqb_eq in QQ.
        rewrite <- QQ.
        destruct (Z.eqb_spec q 0) as [Q0|Q0]; cbv iota.
        * destruct (SH0 Q0) as (MX & MN). destruct (ZC Q0) as (C137 & ZJ).
          pose proof (IH (n + 1) p q (c + 1) mx mn u j Ef' ltac:(lia) QQ ltac:(lia) ltac:(lia) Hj
                        ltac:(intros i Hi; destruct (Z.eq_dec i n) as [ -> | NE ]; [rewrite <- Hq; exact Q0| apply ZR; lia])
                        ltac:(intros _; split; [intros _; exact (conj MX MN)| intros X; contradiction])
                        ltac:(intros X; contradiction)
                        ltac:(intros _; split; lia)) as X.
          rewrite (pend_q011 _ _ _ _ _ Q0) in X. rewrite (pend_q011 _ _ _ _ _ Q0). lia.
        * pose proof (IH (n + 1) p q (c + 1) mx mn n j Ef' ltac:(lia) QQ ltac:(lia) ltac:(lia) Hj
                        ltac:(intros i Hi; lia)
                        ltac:(intros _; split; [intros X; contradiction| intros _; exact (SH1 Q0)])
                        ltac:(intros _ _; lia)
                        ltac:(intros X; contradiction)) as X.
          rewrite (pend_c111 (n + 1) q (c + 1) n j Q0 ltac:(lia)) in X.
          destruct (Z.eq_dec c 0) as [C0|C0].
          -- subst c. rewrite (pend_c011 _ _ _ _ _ Q0 eq_refl). lia.
          -- rewrite (pend_c111 _ _ _ _ _ Q0 C0). rewrite (UC Q0 ltac:(lia)). replace (n - (n - 1) - 1) with 0 by lia.
             rewrite zgap0_11. lia.
      + (* a block is sent *)
        assert (EM : mx <= c + 1 \/ q <> lens (n + 1)).
        { apply andb_false_iff in CB. destruct CB as [X|X]; [left; apply Z.ltb_ge in X; lia| right; apply Z.eqb_neq in X; exact X]. }
        destruct (tree_counts q (lens (n + 1))) as [mx' mn'] eqn:TC.
        destruct (tc_shape11 _ _ _ _ TC) as (TC0 & TC1).
        cbn [map zsum].
        destruct (Z.eqb_spec q 0) as [Q0|Q0]; cbv iota.
        * (* zeros *)
          destruct (SH0 Q0) as (MX & MN). destruct (ZC Q0) as (C137 & ZJ). rewrite Q0 in *. rewrite MN.
          rewrite (ecost_z11 R p (c + 1) ltac:(lia)). rewrite (pend_q011 n 0 c u j eq_refl).
          destruct (Z.eq_dec (lens (n + 1)) 0) as [Z2|Z2].
          -- (* a full chunk of 138, the run goes on *)
             assert (C7 : c = 137) by (destruct EM as [EM|EM]; [lia| exfalso; apply EM; rewrite Z2; reflexivity]).
             destruct (TC0 Z2) as (MX' & MN').
             pose proof (IH (n + 1) 0 (lens (n + 1)) 0 mx' mn' u (j + 1) Ef' ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
                           ltac:(lia)
                           ltac:(intros i Hi; destruct (Z.eq_dec i n) as [ -> | NE ]; [rewrite <- Hq; reflexivity| apply ZR; lia])
                           ltac:(intros _; split; [intros _; exact (conj MX' MN')| intros X; contradiction])
                           ltac:(intros X; contradiction)
                           ltac:(intros _; split; lia)) as X.
             rewrite (pend_q011 _ _ _ _ _ Z2) in X.
             replace (zgap1 R (c + 1)) with (R 18 + 7) by (rewrite C7; reflexivity).
             nia.
          -- (* the run ends: the next used code pays Z(gap) *)
             destruct (TC1 Z2) as [(E0 & _)|(_ & MX' & MN')]; [exfalso; apply Z2; exact E0|].
             pose proof (IH (n + 1) 0 (lens (n + 1)) 0 mx' mn' u 0 Ef' ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
                           ltac:(lia)
                           ltac:(intros i Hi; destruct (Z.eq_dec i n) as [ -> | NE ]; [rewrite <- Hq; reflexivity| apply ZR; lia])
                           ltac:(intros _; split; [intros X; contradiction| intros _; right; lia])
                           ltac:(intros _ X; lia)
                           ltac:(intros X; contradiction)) as X.
             rewrite (pend_c011 _ _ _ _ _ Z2 eq_refl) in X.
             replace (n + 1 - u - 1) with (138 * j + (c + 1)) in X by lia.
             rewrite (zgap_chunks11 j (c + 1) ltac:(lia) ltac:(lia)) in X.
             nia.
        * (* a nonzero block *)
          pose proof (SH1 Q0) as SHq.
          assert (BLK : 3 * ecost11 (fun y => R y + blx y) (mn, q, p, c + 1) <= (c + 1) * Rp3 R q).
          (*                      (BASE speed,    ): the lias of this branch over the facts they use (clear -); over the
             whole context they took 16.5 / 9.5 / 11.3 s cold *)
          { apply ecost_nz11; [exact RNN| clear - Hq LRn Q0; lia| clear - Hc; lia|].
            destruct SHq as [(A & _ & B)|(A & _ & B)]; [left| right]; split; assumption. }
          pose proof (IH (n + 1) q (lens (n + 1)) 0 mx' mn' n 0 Ef' ltac:(lia) eq_refl ltac:(lia) ltac:(lia) ltac:(lia)
                        ltac:(intros i Hi; lia)
                        ltac:(intros _; split; [exact TC0| exact TC1])
                        ltac:(intros _ X; lia)
                        ltac:(intros _; split; lia)) as X.
          assert (P0 : pend11 (n + 1) (lens (n + 1)) 0 n 0 = 0).
          { destruct (Z.eq_dec (lens (n + 1)) 0) as [Z2|Z2].
            - rewrite (pend_q011 _ _ _ _ _ Z2). lia.
            - rewrite (pend_c011 _ _ _ _ _ Z2 eq_refl). replace (n + 1 - n - 1) with 0 by lia. rewrite zgap0_11. lia. }
          rewrite P0 in X.
          destruct (Z.eq_dec c 0) as [C0|C0].
          -- subst c. rewrite (pend_c011 _ _ _ _ _ Q0 eq_refl). clear - X BLK. lia.
          -- rewrite (pend_c111 _ _ _ _ _ Q0 C0). rewrite (UC Q0 ltac:(lia)). replace (n - (n - 1) - 1) with 0 by lia.
             rewrite zgap0_11. clear - X BLK. lia.
  Qed.

  Theorem split_tree11 :
    3 * zsum (map (ecost11 (fun y => R y + blx y))
                (emits (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0
                   (if lens 0 =? 0 then 138 else 7) (if lens 0 =? 0 then 3 else 4)))
    <= hsplit3 R lens mc.
  Proof.
    unfold hsplit3. pose proof (LR 0 ltac:(lia)) as L0.
    pose proof (emits_split11 (Z.to_nat (mc + 1)) 0 (-1) (lens 0) 0 (if lens 0 =? 0 then 138 else 7)
                  (if lens 0 =? 0 then 3 else 4) (-1) 0 ltac:(f_equal; lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
                  ltac:(lia)
                  ltac:(intros i Hi; lia)
                  ltac:(intros _; destruct (Z.eqb_spec (lens 0) 0) as [E|E]; cbv iota; split; intros X; lia)
                  ltac:(intros _ X; lia)
                  ltac:(intros _; split; lia)) as X.
    assert (P0 : pend11 0 (lens 0) 0 (-1) 0 = 0).
    { destruct (Z.eq_dec (lens 0) 0) as [Z0|Z0].
      - rewrite (pend_q011 _ _ _ _ _ Z0). lia.
      - rewrite (pend_c011 _ _ _ _ _ Z0 eq_refl). replace (0 - -1 - 1) with 0 by lia. rewrite zgap0_11. lia. }
    rewrite P0 in X. lia.
  Qed.
End Split.

(** one tree: its scan adds at most hsplit3 (/ 3) to the weighed bl counts *)
Lemma tree_part11 : forall (R : Z -> Z) s0 t mc (L5 : Z -> Z) b,
  (forall y, 0 <= R y) -> 0 <= mc <= 285 -> mc + 1 < arr_len (tree_dl s0 t) ->
  (forall i, 0 <= i <= mc + 1 -> L5 i = Len (set_Len s0 t (mc + 1) 65535) t i) ->
  (forall i, 0 <= i <= mc -> 0 <= L5 i <= 15) -> L5 mc <> 0 ->
  arr_len b = 39 -> bnn b -> bsum b + (mc + 1) < 65536 ->
  let b' := fold_left em_upd (scan_E s0 t mc) b in
  3 * wsum (fun y => R y + blx y) b' <= 3 * wsum (fun y => R y + blx y) b + hsplit3 R L5 mc
  /\ arr_len b' = 39 /\ bnn b' /\ bsum b' <= bsum b + (mc + 1).
Proof.
  intros R s0 t mc L5 b RNN MC ML LQ L15 LMC LB NN BS. cbv zeta.
  set (lens := Len (set_Len s0 t (mc + 1) 65535) t).
  assert (LL : forall i, 0 <= i <= mc -> 0 <= lens i <= 15)
    by (intros i Hi; unfold lens; rewrite <- LQ by lia; apply L15; lia).
  assert (LM : lens mc <> 0) by (unfold lens; rewrite <- LQ by lia; exact LMC).
  set (mx := if lens 0 =? 0 then 138 else 7). set (mn := if lens 0 =? 0 then 3 else 4).
  assert (Hmn : mn = 3 \/ mn = 4) by (unfold mn; destruct (lens 0 =? 0); lia).
  assert (SE : scan_E s0 t mc = emits (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn) by reflexivity.
  rewrite SE.
  destruct (emits_cover (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn ltac:(lia) ltac:(lia)) as (CV & CT).
  pose proof (emits_shape (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn Hmn LL ltac:(intros; reflexivity) ltac:(lia))
    as SH.
  destruct (emits_bits s0 (Z.to_nat (mc + 1)) lens mc 0 (-1) (lens 0) 0 mx mn b LB NN ltac:(lia) ltac:(lia) Hmn LL
              ltac:(intros; reflexivity) ltac:(lia)) as (_ & LB' & NN' & BS' & _).
  rewrite (fold_w11 (fun y => R y + blx y) _ b LB NN SH CT ltac:(lia)).
  pose proof (split_tree11 R lens mc RNN MC LL LM) as SP. fold mx mn in SP.
  rewrite (hsplit3_ext11 R lens L5 mc ltac:(lia)) in SP by (intros i Hi; unfold lens; symmetry; apply LQ; lia).
  split; [lia|]. split; [exact LB'|]. split; [exact NN'|]. lia.
Qed.

Lemma wsum_zero11 : forall w b, (forall y, 0 <= y < 19 -> arr_get b y = 0) -> wsum w b = 0.
Proof.
  intros w b ZB. unfold wsum. transitivity (zsum (map (fun _ : Z => 0) (ziota 0 19))).
  - apply zsum_map_ext. intros y Hy. apply in_ziota in Hy. rewrite (ZB y ltac:(lia)). ring.
  - vm_compute. reflexivity.
Qed.

Lemma bsum_zero11 : forall b, (forall y, 0 <= y < 19 -> arr_get b y = 0) -> bsum b = 0.
Proof.
  intros b ZB. unfold bsum. transitivity (zsum (map (fun _ : Z => 0) (ziota 0 19))).
  - apply zsum_map_ext. intros y Hy. apply in_ziota in Hy. apply ZB. lia.
  - vm_compute. reflexivity.
Qed.

Lemma nth_nn12 : forall (l : list Z) k d, 0 <= d -> forallb (fun x => 0 <=? x) l = true -> 0 <= nth k l d.
Proof.
  intros l k d D H. revert k. induction l as [|x r IH]; intros k; destruct k; cbn [nth]; try lia.
  - cbn [forallb] in H. apply andb_true_iff in H. destruct H as (H & _). apply Z.leb_le in H. exact H.
  - apply IH. cbn [forallb] in H. apply andb_true_iff in H. exact (proj2 H).
Qed.

Lemma pbl_R_nn12 : forall n y, 0 <= pbl_R n y.
Proof. intros n y. unfold pbl_R. destruct (n =? 128); apply nth_nn12; try lia; vm_compute; reflexivity. Qed.

(** P4 (lane C's, absorbed by        ) *)
Theorem P4_ok : P4_obl.
Proof.
  unfold P4_obl. intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP.
  unfold P4_split. intros LS2.
  pose proof (pbl_depth syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2) as (DL & DD).
  destruct NP as (FB & EfY1 & EfY2 & EfY3 & EfY4 & EfY5).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5
              (set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)))
              EfY1 EfY2 EfY3 EfY4 EfY5 eq_refl)
    as (LL & LzL & LD' & LzD & LB & LzB & b4 & FF).
  pose proof (@ff_LENS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LENS.
  pose proof (@ff_LEND _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LEND.
  pose proof (@ff_RL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RL.
  pose proof (@ff_RD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RD.
  pose proof (@ff_EY3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY3.
  pose proof (@ff_EY4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY4.
  pose proof (@ff_LQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ2.
  pose proof (@ff_LQ3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ3.
  pose proof (@ff_BL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as BL2.
  pose proof (@ff_B0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as B0.
  pose proof (@ff_TL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL2.
  pose proof (@ff_TL3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL3.
  pose proof (fs0_flush_pre syms s buf len last FB) as FP.
  pose proof (fs0_fields syms s buf len last FB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLF & _).
  assert (HD : pbl_hd (LS s) <= 11) by (unfold pbl_hd; destruct (LS s =? 128); lia).
  set (R := pbl_R (LS s)).
  assert (RNN : forall y, 0 <= R y) by (intros y; apply pbl_R_nn12).
  (* ---- the bl counts start at zero ---- *)
  assert (ZB2 : forall y, 0 <= y < 19 -> arr_get (ds_bl_tree_fc fY2) y = 0) by (intros y Hy; rewrite BL2; apply B0; exact Hy).
  assert (NN2 : bnn (ds_bl_tree_fc fY2)) by (rewrite BL2, <- BLF; exact (fp_fb _ FP)).
  assert (LB2 : arr_len (ds_bl_tree_fc fY2) = 39) by (unfold tree_lens in TL2; destruct TL2 as (_ & _ & _ & _ & X & _); exact X).
  pose proof (wsum_zero11 (fun y => R y + blx y) _ ZB2) as W2.
  pose proof (bsum_zero11 _ ZB2) as S2.
  destruct (bt_U_facts s TL) as (_ & _ & MCL & _).
  destruct (bt_U_facts s TD) as (_ & _ & MCD & _).
  (* ---- the literal / length tree's scan ---- *)
  assert (AL2 : bt_mc s TL + 1 < arr_len (tree_dl fY2 TL)).
  { unfold tree_lens in TL2. destruct TL2 as (_ & X & _). change (tree_dl fY2 TL) with (ds_dyn_ltree_dl fY2). lia. }
  assert (E3 : ds_bl_tree_fc fY3 = fold_left em_upd (scan_E fY2 TL (bt_mc s TL)) (ds_bl_tree_fc fY2)).
  { rewrite EY3, (scan_fold11 fY2 TL (bt_mc s TL) ltac:(lia) AL2). reflexivity. }
  destruct (tree_part11 R fY2 TL (bt_mc s TL) (Len fY5 TL) (ds_bl_tree_fc fY2) RNN ltac:(lia) AL2 LQ2
              ltac:(intros i Hi; pose proof (DL i Hi); lia)
              ltac:(destruct (LENS _ MCL) as (E & X); lia)
              LB2 NN2 ltac:(lia)) as (PL & L3 & N3 & S3).
  rewrite <- E3 in PL, L3, N3, S3.
  (* ---- the distance tree's scan ---- *)
  assert (AL3 : bt_mc s TD + 1 < arr_len (tree_dl fY3 TD)).
  { unfold tree_lens in TL3. destruct TL3 as (_ & _ & _ & X & _). change (tree_dl fY3 TD) with (ds_dyn_dtree_dl fY3). lia. }
  assert (E4 : ds_bl_tree_fc fY4 = fold_left em_upd (scan_E fY3 TD (bt_mc s TD)) (ds_bl_tree_fc fY3)).
  { rewrite EY4, (scan_fold11 fY3 TD (bt_mc s TD) ltac:(lia) AL3). reflexivity. }
  destruct (tree_part11 R fY3 TD (bt_mc s TD) (Len fY5 TD) (ds_bl_tree_fc fY3) RNN ltac:(lia) AL3 LQ3
              ltac:(intros i Hi; pose proof (DD i Hi); lia)
              ltac:(destruct (LEND _ MCD) as (E & X); lia)
              L3 N3 ltac:(lia)) as (PD & _).
  rewrite <- E4 in PD.
  lia.
Qed.

(** P7 with P4 discharged: dyn_need's conclusion at LS = 128 / 256 from lane A's P3 and        's P2 *)
Theorem P7_ok4 : P2_obl -> P3_obl ->
  forall syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh,
  FBS syms s buf len last ->
  fY1 = build_tree (fs0 s) TL -> fY2 = build_tree fY1 TD -> fY3 = scan_tree fY2 TL (ds_l_max_code fY2) ->
  fY4 = scan_tree fY3 TD (ds_d_max_code fY3) -> fY5 = build_tree fY4 TB ->
  fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)) ->
  fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3 ->
  fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1) ->
  P7_need syms s fY6 fXh.
Proof. intros H2 H3. exact (P7_ok H2 H3 P4_ok). Qed.

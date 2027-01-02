(*         (lane A, P3;           ): P3, the bl tree's cost against the reference code R.
   P3_blcost0_of: at OverlayNeed's flush prefix (NEED_PRE) and under P3_KB (at most 13 / 15 bl symbols in use),
     wsum (Len fY5 TB) (ds_bl_tree_fc fY4) <= wsum (pbl_R LS) (ds_bl_tree_fc fY4),
   i.e. allowance 0; PblShare's P3_blcost (+ 18) follows. The cases, on HuffSpec.build_tree_lengths at (fY4, TB):
   - one or no used symbol (pads): two leaves, both of length 1 by Kraft, and R >= 2;
   - no overflow: the lengths are optimal (build_tree_lengths' ccost clause) against R's code on the used symbols
     (R's Kraft sum over all 19 symbols is <= 2^15);
   - overflow: bt_pen's last clause gives the rank order RL, the sorted optimal profile h = L' along RL and the
     repaired lengths REP 7 h; PblAChk.p3_core with the tables of PblACert128 / PblACert256 bounds them by the
     K smallest of R's lengths, and HuffPen.dot_sorted_le over RL ++ (the unused symbols) bounds those by R's cost.
   P3_KB is the one premise not proved here: it is stated as P3_KB_obl, and P3_obl follows from it. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffPen
  HuffSpec HuffSend HuffFlush OverlayFlush PblShare PblAProf PblAChk PblACert128 PblACert256.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the premise: at most 13 (LS = 128) / 15 (LS = 256) bl symbols in use *)
Definition P3_KB (s fY4 : deflate_state) : Prop :=
  (LS s = 128 -> forall y, 10 <= y <= 15 -> arr_get (ds_bl_tree_fc fY4) y = 0)
  /\ (LS s = 256 -> forall y, 12 <= y <= 15 -> arr_get (ds_bl_tree_fc fY4) y = 0).

Definition P3_KB_obl : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> P3_KB s fY4.

(* ---- dot as an indexed sum, and p3_core in dot form ---- *)

Lemma ziota_shift : forall (G : Z -> Z) n a,
  zsum (map G (ziota (a + 1) n)) = zsum (map (fun j => G (j + 1)) (ziota a n)).
Proof.
  intros G n. induction n as [|n IH]; intros a; cbn [ziota map zsum]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma dot_jsum : forall f g, dot f g = jsum (zlen f) (fun j => zat f j * zat g j).
Proof.
  induction f as [|x f IH]; intros g; [reflexivity|].
  unfold jsum, zlen. cbn [length]. rewrite Nat2Z.id. cbn [ziota map zsum].
  change (ziota (0 + 1) (length f)) with (ziota 1 (length f)).
  replace (ziota 1 (length f)) with (ziota (0 + 1) (length f)) by reflexivity.
  rewrite ziota_shift.
  assert (SH : forall (l : list Z) y j, 0 <= j -> zat (y :: l) (j + 1) = zat l j).
  { intros l y j Hj. unfold zat. replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia. reflexivity. }
  destruct g as [|y g].
  - cbn [dot]. unfold zat at 2. cbn [Z.to_nat nth]. rewrite Z.mul_0_r, Z.add_0_l.
    symmetry. apply zsum_map_zero. intros j Hj. apply ziota_In in Hj.
    unfold zat at 2. destruct (Z.to_nat (j + 1)); cbn; lia.
  - cbn [dot]. rewrite IH. unfold jsum, zlen. rewrite Nat2Z.id.
    unfold zat at 1 2. cbn [Z.to_nat nth]. f_equal.
    apply zsum_map_ext. intros j Hj. apply ziota_In in Hj. rewrite !SH by lia. reflexivity.
Qed.

Theorem p3_core_dot : forall A ML Kmax SR tabs, chk_all A ML Kmax SR tabs = true ->
  forall K h f, 9 <= K <= Kmax -> zlen h = K -> nondec h -> (forall x, In x h -> 1 <= x <= K - 1) ->
  zsum (map (fun x => 2 ^ (K - x)) h) = 2 ^ K -> (exists x, In x h /\ 8 <= x) ->
  zlen f = K -> noninc f -> (forall x, In x f -> 1 <= x) ->
  (forall p, pvalid K p = true -> dot f h <= dot f p) ->
  dot f (REP ML h) <= dot f (firstn (Z.to_nat K) SR) + A.
Proof.
  intros A ML Kmax SR tabs CA K h f KR LH ND RG KF X8 LF NI F1 OPT.
  assert (C := p3_core A ML Kmax SR tabs CA K h f KR LH ND RG KF X8 LF NI F1
                 ltac:(intros p Hp; specialize (OPT p Hp); rewrite !dot_jsum, LF in OPT; exact OPT)).
  rewrite !dot_jsum, LF.
  assert (E : jsum K (fun j => zat f j * (zat (REP ML h) j - zat (firstn (Z.to_nat K) SR) j))
              = jsum K (fun j => zat f j * zat (REP ML h) j) + (-1) * jsum K (fun j => zat f j * zat (firstn (Z.to_nat K) SR) j)).
  { rewrite <- jsum_mul, <- jsum_add. apply jsum_ext. intros. lia. }
  lia.
Qed.

(* ---- the alphabet 0..18 split by a filter ---- *)

Lemma perm_filter_split : forall (p : Z -> bool) l, Permutation (filter p l ++ filter (fun x => negb (p x)) l) l.
Proof.
  intros p l. induction l as [|a l IH]; cbn; [constructor|].
  destruct (p a); cbn.
  - apply perm_skip, IH.
  - eapply perm_trans; [apply Permutation_sym, Permutation_middle| apply perm_skip, IH].
Qed.

Definition Z0 (fc : arr) : list Z := filter (fun y => negb (nzb fc y)) (ziota 0 19).

Lemma Ul19 : forall fc, Ul fc 19 = filter (nzb fc) (ziota 0 19).
Proof. reflexivity. Qed.

Lemma W_split : forall fc, Permutation (Ul fc 19 ++ Z0 fc) (ziota 0 19).
Proof. intros fc. rewrite Ul19. apply perm_filter_split. Qed.

Local Strategy expand [Z0].
Lemma Z0_zero : forall fc y, In y (Z0 fc) -> arr_get fc y = 0.
Proof.
  intros fc y H. unfold Z0 in H. apply filter_In in H as [_ H]. unfold nzb in H.
  destruct (arr_get fc y =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| discriminate].
Qed.

Lemma W_range : forall fc y, In y (Ul fc 19) -> 0 <= y < 19 /\ arr_get fc y <> 0.
Proof. intros fc y H. apply (Ul_in fc 19 y ltac:(lia)) in H. exact H. Qed.

(** a sum over 0..18 whose terms vanish off the used symbols *)
Lemma wsum_W : forall (w : Z -> Z) fc, wsum w fc = zsum (map (fun y => arr_get fc y * w y) (Ul fc 19)).
Proof.
  intros w fc. unfold wsum. rewrite <- (zsum_map_perm _ _ _ (W_split fc)), map_app, zsum_app.
  rewrite (zsum_map_zero _ (Z0 fc)); [lia|]. intros y Hy. rewrite (Z0_zero fc y Hy). lia.
Qed.

(* ---- the reference code R ---- *)

Lemma R_range : forall n, n = 128 \/ n = 256 -> forall y, 0 <= y < 19 -> 2 <= pbl_R n y <= 15.
Proof.
  intros n Hn y Hy.
  assert (CK : forall n, n = 128 \/ n = 256 ->
            forallb (fun y => (2 <=? pbl_R n y) && (pbl_R n y <=? 15)) (ziota 0 19) = true).
  { intros m [->| ->]; vm_compute; reflexivity. }
  specialize (CK n Hn). rewrite forallb_forall in CK. specialize (CK y ltac:(apply ziota_In; lia)).
  apply andb_true_iff in CK as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2. lia.
Qed.

Lemma R_kraft : forall n, n = 128 \/ n = 256 -> zsum (map (fun y => 2 ^ (15 - pbl_R n y)) (ziota 0 19)) <= 2 ^ 15.
Proof. intros n [->| ->]; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma SR128_is : zisort (map (pbl_R 128) (ziota 0 19)) = SR128.
Proof. vm_compute. reflexivity. Qed.

Lemma SR256_is : zisort (map (pbl_R 256) (ziota 0 19)) = SR256.
Proof. vm_compute. reflexivity. Qed.

(* ---- noninc over an append ---- *)

Lemma noninc_app : forall a b, noninc a -> noninc b -> (forall x y, In x a -> In y b -> y <= x) -> noninc (a ++ b).
Proof.
  induction a as [|x a IH]; intros b NA NB H; cbn [app]; [exact NB|].
  apply noninc_cons_inv in NA as [NA Hx].
  apply noninc_cons.
  - apply IH; [exact NA| exact NB|]. intros u v Hu Hv. apply H; [now right| exact Hv].
  - intros y Hy. apply in_app_or in Hy as [Hy|Hy]; [exact (Hx y Hy)| apply H; [now left| exact Hy]].
Qed.

Lemma noninc_repeat0 : forall n, noninc (repeat 0 n).
Proof. induction n as [|n IH]; cbn; [exact I|]. split; [destruct n; cbn; lia| exact IH]. Qed.

Lemma dot_zeros : forall n b, dot (repeat 0 n) b = 0.
Proof. induction n as [|n IH]; intros b; [reflexivity|]. destruct b; cbn; [reflexivity|]. rewrite IH. lia. Qed.

Lemma dot_map_combine : forall (g : Z -> Z) (l p : list Z), length l = length p ->
  dot (map g l) p = zsum (map (fun jd => g (fst jd) * snd jd) (combine l p)).
Proof.
  induction l as [|a l IH]; intros p LP; [reflexivity|].
  destruct p as [|d p]; [discriminate|]. cbn in LP |- *. rewrite IH by lia. reflexivity.
Qed.

(* ---- P3 at the flush prefix, allowance 0 ---- *)

Theorem P3_blcost0_of : forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> P3_KB s fY4 -> (LS s = 128 \/ LS s = 256) ->
  wsum (fun y => Len fY5 TB y) (ds_bl_tree_fc fY4) <= wsum (pbl_R (LS s)) (ds_bl_tree_fc fY4).
Proof.
  intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP KB HLS.
  destruct NP as (FB & E1 & E2 & E3 & E4 & E5).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5 _ E1 E2 E3 E4 E5 eq_refl)
    as (LL & LzL & LD & LzD & LB & LzB & b4 & FR).
  pose proof (ff_P5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR) as PRE.
  pose proof (ff_BL4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR) as BL4.
  pose proof (ff_NN4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR) as NN4.
  set (fc := ds_bl_tree_fc fY4) in *.
  set (n := LS s) in *.
  assert (FC0 : forall y, 0 <= y < 19 -> 0 <= arr_get fc y) by (intros y Hy; rewrite BL4; apply NN4; lia).
  assert (TFC : tree_fc fY4 TB = fc) by reflexivity.
  destruct (build_tree_lengths fY4 TB PRE) as (L & Lz & _ & L1 & _ & OPT & _ & NOV & REST).
  cbv zeta in REST. destruct REST as (LEN & _ & KRz & _ & _ & _ & _ & _ & PEN & _).
  rewrite <- E5 in LEN.
  change (sd_max_length TB) with 7 in *.
  unfold bt_U, bt_F, UP in *. rewrite TFC in *.
  set (W := Ulist fc TB) in *.
  assert (EW : W = Ul fc 19) by reflexivity.
  assert (WR : forall y, In y W -> 0 <= y < 19 /\ arr_get fc y <> 0) by (intros y Hy; rewrite EW in Hy; exact (W_range fc y Hy)).
  assert (WND : NoDup W) by (rewrite EW; apply Ul_NoDup).
  rewrite !wsum_W, <- EW.
  assert (RR := R_range n HLS).
  (* the left side: Len = Lz on W *)
  assert (LHS : zsum (map (fun y => arr_get fc y * Len fY5 TB y) W) = zsum (map (fun y => arr_get fc y * Lz y) W)).
  { apply zsum_map_ext. intros y Hy. rewrite (proj1 (LEN y ltac:(apply in_or_app; now left))). reflexivity. }
  rewrite LHS.
  destruct W as [|w0 [|w1 W']] eqn:EWs.
  - (* no used symbol *) cbn. lia.
  - (* one used symbol: two leaves (w0 and its pad), both of length 1 *)
    unfold pads in KRz, LEN. fold W in KRz, LEN. rewrite EWs in KRz, LEN.
    set (pd := if w0 <? 2 then w0 + 1 else 0) in *.
    cbn [app map zsum] in KRz |- *.
    destruct (LEN w0 ltac:(now left)) as [_ R0]. destruct (LEN pd ltac:(right; now left)) as [_ R1].
    assert (P0 : 2 ^ (7 - Lz w0) <= 64) by (replace 64 with (2 ^ 6) by reflexivity; apply Z.pow_le_mono_r; lia).
    assert (P1 : 2 ^ (7 - Lz pd) <= 64) by (replace 64 with (2 ^ 6) by reflexivity; apply Z.pow_le_mono_r; lia).
    assert (Q0 : 2 ^ (7 - Lz w0) = 64) by (change (2 ^ 7) with 128 in KRz; lia).
    assert (Lz w0 = 1).
    { destruct (Z.eq_dec (Lz w0) 1) as [|NE]; [assumption|]. exfalso.
      assert (2 ^ (7 - Lz w0) <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia). change (2 ^ 5) with 32 in *. lia. }
    destruct (WR w0 ltac:(now left)) as [Rw0 _]. specialize (RR w0 Rw0). specialize (FC0 w0 Rw0). nia.
  - (* two or more used symbols: no pads, F = fc on W *)
    rewrite <- EWs in *.
    assert (NP0 : pads fc TB = []) by (unfold pads; fold W; rewrite EWs; reflexivity).
    rewrite NP0, app_nil_r in *.
    assert (FW : forall j, In j W -> FP fc TB j = arr_get fc j).
    { intros j _. unfold FP. rewrite NP0. reflexivity. }
    assert (F1 : forall j, In j W -> 1 <= FP fc TB j).
    { intros j Hj. rewrite (FW j Hj). destruct (WR j Hj) as [Rj NZ]. specialize (FC0 j Rj). lia. }
    assert (SUMF : forall g, zsum (map (fun y => arr_get fc y * g y) W) = zsum (map (fun j => FP fc TB j * g j) W)).
    { intros g. apply zsum_map_ext. intros j Hj. rewrite (FW j Hj). reflexivity. }
    rewrite !SUMF.
    set (F := FP fc TB) in *.
    destruct (existsb (fun j => 7 <? L j) W) eqn:OV.
    + (* overflow: bt_pen's rank order and the certificate tables *)
      apply existsb_exists in OV as (jo & Hjo & Ljo). apply Z.ltb_lt in Ljo.
      destruct PEN as (L' & bstar & PL & _ & OPT' & _ & RNG & _ & _ & _ & _ & _ & _ & KEQ & OVF2).
      destruct (OVF2 (ex_intro _ jo (conj Hjo Ljo))) as (RL & PRL & NIF & NDL & _ & REPL).
      set (K := zlen W) in *.
      set (h := map L' RL). set (f := map F RL).
      assert (RLW : forall j, In j RL -> In j W) by (intros j Hj; exact (Permutation_in _ PRL Hj)).
      assert (LRL : length RL = length W) by exact (Permutation_length PRL).
      assert (LH : zlen h = K) by (unfold h, K, zlen; rewrite map_length, LRL; reflexivity).
      assert (LF : zlen f = K) by (unfold f, K, zlen; rewrite map_length, LRL; reflexivity).
      assert (RG : forall x, In x h -> 1 <= x <= K - 1).
      { intros x Hx. unfold h in Hx. apply in_map_iff in Hx as (j & <- & Hj). exact (RNG j (RLW j Hj)). }
      assert (KF : zsum (map (fun x => 2 ^ (K - x)) h) = 2 ^ K).
      { unfold h. rewrite map_map. rewrite (zsum_map_perm _ _ _ PRL). exact KEQ. }
      assert (X8 : exists x, In x h /\ 8 <= x).
      { assert (IL : In (L jo) (map L' W)).
        { apply (Permutation_in _ (Permutation_sym PL)). apply in_map. exact Hjo. }
        apply in_map_iff in IL as (j' & Ej' & Hj'). exists (L' j'). split; [| lia].
        unfold h. apply in_map. exact (Permutation_in _ (Permutation_sym PRL) Hj'). }
      assert (F1f : forall x, In x f -> 1 <= x).
      { intros x Hx. unfold f in Hx. apply in_map_iff in Hx as (j & <- & Hj). exact (F1 j (RLW j Hj)). }
      assert (K9 : 9 <= K) by (destruct X8 as (x & Hx & X); specialize (RG x Hx); lia).
      (* h is optimal against every valid code p, placed along RL *)
      assert (OPTd : forall p, pvalid K p = true -> dot f h <= dot f p).
      { intros p PV. unfold pvalid in PV. repeat rewrite andb_true_iff in PV.
        destruct PV as [[LP PR] PK]. apply Z.eqb_eq in LP. apply Z.leb_le in PK. rewrite forallb_forall in PR.
        assert (LRp : length RL = length p).
        { assert (Z.of_nat (length p) = Z.of_nat (length W)) by exact LP. lia. }
        assert (MS : map snd (combine RL p) = p).
        { clear - LRp. revert p LRp. induction RL as [|a RL IH]; intros [|d p] LP; try discriminate; [reflexivity|].
          cbn. rewrite IH by (cbn in LP; lia). reflexivity. }
        assert (MF : map fst (combine RL p) = RL).
        { clear - LRp. revert p LRp. induction RL as [|a RL IH]; intros [|d p] LP; try discriminate; [reflexivity|].
          cbn. rewrite IH by (cbn in LP; lia). reflexivity. }
        set (c := map (fun jd => E (F (fst jd)) (fst jd) (snd jd)) (combine RL p)).
        assert (CC : ccost c = dot f p).
        { unfold ccost, c, f. rewrite map_map. cbn [ew ed]. rewrite dot_map_combine by exact LRp. reflexivity. }
        assert (HO : zsum (map (fun j => F j * L' j) W) <= ccost c).
        { apply (OPT' 15 c).
          - intros e He. unfold c in He. apply in_map_iff in He as ([j d] & <- & Hjd). cbn [ed fst snd].
            apply in_combine_r in Hjd. specialize (PR d Hjd). apply andb_true_iff in PR as [P1 P2].
            apply Z.leb_le in P1. apply Z.leb_le in P2. lia.
          - unfold kraft, c. rewrite map_map. cbn [ed snd].
            replace (map (fun x : Z * Z => 2 ^ (15 - snd x)) (combine RL p)) with (map (fun d => 2 ^ (15 - d)) p).
            + exact PK.
            + rewrite <- MS at 1. rewrite map_map. reflexivity.
          - intros e He. unfold c in He. apply in_map_iff in He as ([j d] & <- & Hjd). cbn [ew fst].
            apply in_combine_l in Hjd. specialize (F1 j (RLW j Hjd)). lia.
          - unfold c. rewrite map_map. cbn [ew].
            replace (map (fun x : Z * Z => F (fst x)) (combine RL p)) with (map F RL).
            + apply Permutation_map. exact PRL.
            + rewrite <- MF at 1. rewrite map_map. reflexivity. }
        rewrite CC in HO. unfold f, h. rewrite dot_map. rewrite (zsum_map_perm _ _ _ PRL). exact HO. }
      (* the left side is dot f (REP 7 h) *)
      assert (LHSd : zsum (map (fun j => F j * Lz j) W) = dot f (REP 7 h)).
      { unfold f, h. unfold REP. rewrite <- REPL. rewrite dot_map. symmetry. apply zsum_map_perm. exact PRL. }
      (* the tables for this LS *)
      assert (TAB : exists Kmax SR tabs, chk_all 0 7 Kmax SR tabs = true
                      /\ zisort (map (pbl_R n) (ziota 0 19)) = SR /\ K <= Kmax /\ Kmax <= 19).
      { destruct KB as [KB1 KB2].
        assert (KBW : forall lo, (forall y, lo <= y <= 15 -> arr_get fc y = 0) ->
                  Nat.le (length W) (length (filter (fun y : Z => negb (Z.leb lo y && Z.leb y 15)) (ziota 0 19)))).
        { intros lo Hlo. apply NoDup_incl_length; [exact WND|]. intros y Hy. apply filter_In.
          destruct (WR y Hy) as [Ry NZ]. split; [apply ziota_In; lia|].
          destruct ((lo <=? y) && (y <=? 15)) eqn:EB; [|reflexivity].
          apply andb_true_iff in EB as [B1 B2]. apply Z.leb_le in B1. apply Z.leb_le in B2.
          exfalso. apply NZ. apply Hlo. lia. }
        destruct HLS as [H1|H2].
        - specialize (KBW 10 (KB1 H1)). exists 13, SR128, tabs128. rewrite H1, SR128_is.
          split; [exact tabs128_ok|]. split; [reflexivity|].
          assert (C13 : length (filter (fun y : Z => negb (Z.leb 10 y && Z.leb y 15)) (ziota 0 19)) = 13%nat)
            by reflexivity.
          rewrite C13 in KBW. change K with (Z.of_nat (length W)). lia.
        - specialize (KBW 12 (KB2 H2)). exists 15, SR256, tabs256. rewrite H2, SR256_is.
          split; [exact tabs256_ok|]. split; [reflexivity|].
          assert (C15 : length (filter (fun y : Z => negb (Z.leb 12 y && Z.leb y 15)) (ziota 0 19)) = 15%nat)
            by reflexivity.
          rewrite C15 in KBW. change K with (Z.of_nat (length W)). lia. }
      destruct TAB as (Kmax & SR & tabs & CA & ESR & KM & KM19).
      pose proof (p3_core_dot 0 7 Kmax SR tabs CA K h f ltac:(lia) LH NDL RG KF X8 LF NIF F1f OPTd) as CORE.
      rewrite Z.add_0_r in CORE.
      (* the right side: R's cost over the whole alphabet, sorted *)
      set (RLf := RL ++ Z0 fc).
      assert (PRf : Permutation RLf (ziota 0 19)).
      { unfold RLf. eapply perm_trans; [apply Permutation_app_tail, PRL|]. rewrite EW. apply W_split. }
      assert (RHSd : zsum (map (fun j => F j * pbl_R n j) W) = dot (map (arr_get fc) RLf) (map (pbl_R n) RLf)).
      { rewrite dot_map. unfold RLf. rewrite map_app, zsum_app.
        rewrite (zsum_map_zero _ (Z0 fc)) by (intros y Hy; rewrite (Z0_zero fc y Hy); lia).
        rewrite Z.add_0_r, (zsum_map_perm _ _ _ PRL). apply zsum_map_ext. intros j Hj.
        rewrite (FW j Hj). reflexivity. }
      assert (WEQ : map (arr_get fc) RLf = f ++ repeat 0 (length (Z0 fc))).
      { unfold RLf, f. rewrite map_app. f_equal.
        - apply map_ext_in. intros j Hj. rewrite (FW j (RLW j Hj)). reflexivity.
        - generalize (Z0_zero fc). generalize (Z0 fc). intros l Hl. induction l as [|y l IH]; [reflexivity|].
          cbn. rewrite (Hl y (or_introl eq_refl)). f_equal. apply IH. intros z Hz. apply Hl. now right. }
      assert (SORT : dot (map (arr_get fc) RLf) SR <= dot (map (arr_get fc) RLf) (map (pbl_R n) RLf)).
      { apply dot_sorted_le.
        - rewrite WEQ. apply noninc_app; [exact NIF| apply noninc_repeat0|].
          intros x y Hx Hy. apply repeat_spec in Hy. specialize (F1f x Hx). lia.
        - rewrite <- ESR. apply zisort_nondec.
        - rewrite <- ESR. eapply perm_trans; [apply zisort_perm|]. apply Permutation_map, Permutation_sym, PRf.
        - rewrite !map_length. lia. }
      assert (SPLIT : dot (map (arr_get fc) RLf) SR = dot f (firstn (Z.to_nat K) SR)).
      { rewrite WEQ. rewrite dot_app_l.
        - rewrite dot_zeros. replace (Z.to_nat K) with (length f) by (unfold zlen in LF; lia). lia.
        - assert (LSR : length SR = 19%nat)
            by (rewrite <- ESR, (Permutation_length (zisort_perm _)), map_length; reflexivity).
          unfold zlen in LF. lia. }
      lia.
    + (* no overflow: the lengths are optimal, and R's code on W is a code *)
      assert (NOVH : forall j, In j W -> L j <= 7).
      { intros j Hj. destruct (Z.le_gt_cases (L j) 7) as [|GT]; [assumption|].
        exfalso. assert (existsb (fun j => 7 <? L j) W = true) by (apply existsb_exists; exists j; split; [exact Hj| apply Z.ltb_lt; lia]).
        congruence. }
      rewrite (zsum_map_ext _ (fun j => F j * L j) W) by (intros j Hj; rewrite (NOV NOVH j Hj); reflexivity).
      set (c := map (fun j => E (F j) j (pbl_R n j)) W).
      assert (CC : ccost c = zsum (map (fun j => F j * pbl_R n j) W)) by (unfold ccost, c; rewrite map_map; reflexivity).
      rewrite <- CC. apply (OPT 15 c).
      * intros e He. unfold c in He. apply in_map_iff in He as (j & <- & Hj). cbn [ed].
        specialize (RR j (proj1 (WR j Hj))). lia.
      * unfold kraft, c. rewrite map_map. cbn [ed].
        eapply Z.le_trans; [| exact (R_kraft n HLS)].
        rewrite <- (zsum_map_perm _ _ _ (W_split fc)), map_app, zsum_app, <- EW.
        assert (0 <= zsum (map (fun y => 2 ^ (15 - pbl_R n y)) (Z0 fc))).
        { apply zsum_nonneg. intros x Hx. apply in_map_iff in Hx as (y & <- & _). apply Z.pow_nonneg. lia. }
        lia.
      * intros e He. unfold c in He. apply in_map_iff in He as (j & <- & Hj). cbn [ew]. specialize (F1 j Hj). lia.
      * unfold c. rewrite map_map. cbn [ew]. apply Permutation_refl.
Qed.

Theorem P3_obl_of_KB : P3_KB_obl -> P3_obl.
Proof.
  intros KBO syms s buf len last fY1 fY2 fY3 fY4 fY5 NP HLS.
  pose proof (P3_blcost0_of syms s buf len last fY1 fY2 fY3 fY4 fY5 NP (KBO _ _ _ _ _ _ _ _ _ _ NP) HLS). lia.
Qed.

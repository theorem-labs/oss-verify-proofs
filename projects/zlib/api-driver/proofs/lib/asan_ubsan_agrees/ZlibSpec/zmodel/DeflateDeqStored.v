(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import TreeModel FillWinModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5
  RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflStoredOk DeflInvStored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits DeflateDeqSend DeflateDeqLz DeflateDeqLz2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac blia := repeat match goal with x := _ : deflate_state |- _ => clearbody x end; lia.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma flush_pending_relF : forall hb s1 s2, DRELh hb s1 s2 ->
  ds_pending_out s1 = 0 -> 0 <= ds_pending s1 -> ds_pending (tr_flush_bits s1) <= arr_len (ds_pending_buf s1) ->
  0 <= cs_avail_out (ds_strm s1) ->
  DRELh hb (flush_pending s1) (flush_pending s2).
Proof.
  intros hb s1 s2 DR Hpo Hp Hroom Hao.
  pose proof (PLE_bi_flush s1) as PL. change (tr_flush_bits s1) with (bi_flush s1) in Hroom.
  assert (DR1 : DRELh hb (bi_flush s1) (bi_flush s2)) by (apply bi_flush_pm; [exact DR | split; [exact Hpo | exact Hp] | exact Hroom]).
  destruct PL as (PL1 & PL2 & PL3).
  assert (Hao' : 0 <= cs_avail_out (ds_strm (bi_flush s1))) by (rewrite (kp_strm _ _ (kp_bi_flush s1)); exact Hao). clear Hao. rename Hao' into Hao.
  revert Hroom Hao PL1 PL2 PL3. unfold flush_pending. change (tr_flush_bits ?x) with (bi_flush x).
  generalize (bi_flush s1) (bi_flush s2) DR1. clear DR1. intros a1 a2 DR1.
  ddst1 s1. ddst2 s2. ddst1x a1. ddst2x a2. dproj_all.
  intros Hroom Hao PL1 PL2 PL3. clear DR. drel_openS DR1. rewrite Hpo in PL2. subst x_pending_out.
  destruct x_strm as [c_input c_next_in c_avail_in c_out_rev c_avail_out c_total_in c_total_out c_msg c_data_type c_adler].
  cbn [cs_avail_out] in *. unfold cs_emit. dwred.
  pose proof (wrap32_le x_pending ltac:(lia)) as WL. pose proof (wrap32_range x_pending) as WG.
  assert (AG : agree 0 (0 + x_pending) x_pending_buf y_pending_buf) by exact PB.
  destruct (Z.ltb_spec c_avail_out (wrap32 x_pending)); dif; try sync_slice AG; drel_close.
  all: try (apply agree_nil; lia).
  all: try (eapply agree_mono; [exact AG | lia | lia]).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hdr4_rel : forall hb s1 s2 len, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 4 <= ds_pending s1 <= arr_len (ds_pending_buf s1) ->
  DRELh hb (hdr4 s1 len) (hdr4 s2 len).
Proof.
  intros hb s1 s2 len DR Hpo Hp. revert Hpo Hp. unfold hdr4. ddst1 s1. ddst2 s2. drel_openS DR. cbn [ds_pending_out ds_pending ds_pending_buf]. intros Hpo Hp. subst.
  dwred. drel_close.
  all: repeat (apply agree_set; [| rewrite ?arr_len_set; exact Lb]); assumption.
Qed.

Lemma awpost_rel : forall hb s1 s2 L, DRELh hb s1 s2 -> 0 <= ds_block_start s1 -> ds_block_start s1 + L <= ds_high_water s1 ->
  DRELh hb (awpost s1 L) (awpost s2 L).
Proof.
  intros hb s1 s2 L DR Hbs Hhw. revert Hbs Hhw. unfold awpost, cs_emit. ddst1 s1. ddst2 s2. drel_openS DR. cbn [ds_block_start ds_high_water]. intros Hbs Hhw.
  destruct f_strm. dwred.
  destruct (Z_lt_le_dec L 0).
  - assert (E : arr_slice g_window f_block_start L = arr_slice f_window f_block_start L).
    { apply arr_slice_ext. intros i Hi. lia. }
    rewrite E. drel_close.
  - rewrite (agree_slice _ _ f_window g_window f_block_start L WIN) by lia. drel_close.
Qed.

Lemma read_buf_out_rel : forall hb s1 s2 n, DRELh hb s1 s2 ->
  snd (read_buf s2 RB_next_out n) = snd (read_buf s1 RB_next_out n) /\ DRELh hb (fst (read_buf s1 RB_next_out n)) (fst (read_buf s2 RB_next_out n)).
Proof.
  intros hb s1 s2 n DR. unfold read_buf. ddst1 s1. ddst2 s2. drel_openS DR.
  destruct f_strm. cbn -[Z.add Z.sub Z.mul arr_len arr_get arr_slice wrap32 wrap64 cs_emit adler32_upd crc32_upd].
  destruct (_ =? 0); cbn [fst snd]; [split; [reflexivity | drel_close]|].
  destruct (f_wrap =? 1); [| destruct (f_wrap =? 2)]; unfold cs_emit; dwred; (split; [reflexivity | drel_close]).
Qed.

Lemma rbpost_rel : forall hb s1 s2 n, DRELh hb s1 s2 -> DRELh hb (rbpost s1 n) (rbpost s2 n).
Proof.
  intros hb s1 s2 n DR. unfold rbpost. destruct (read_buf_out_rel hb s1 s2 n DR) as [E D].
  destruct (read_buf s1 RB_next_out n) as [a1 k1]. destruct (read_buf s2 RB_next_out n) as [a2 k2]. cbn [fst snd] in *.
  revert D. clear. intros D. ddst1x a1. ddst2x a2. drel_openS D. destruct x_strm. dwred. drel_close.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition SF (s : deflate_state) := (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_window_size s, ds_block_start s, ds_window s).
Definition SF' (s : deflate_state) := (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_window_size s).

Lemma SF_tsb : forall s buf len last, SF (tr_stored_block s buf len last) = SF s.
Proof.
  intros. pose proof (kp_tr_stored_block s buf len last) as K. unfold SF.
  rewrite (kp_strstart _ _ K), (kp_lookahead _ _ K), (kp_high_water _ _ K), (kp_level _ _ K), (kp_window_size _ _ K), (kp_block_start _ _ K), (kp_window _ _ K). reflexivity.
Qed.
Lemma SF_hdr4 : forall s len, SF (hdr4 s len) = SF s. Proof. intros. destruct s; reflexivity. Qed.
Lemma SF_bi_flush : forall s, SF (bi_flush s) = SF s.
Proof. intros s. unfold SF, bi_flush, put_short, put_byte. destruct (_ =? 16); [| destruct (8 <=? _)]; dsred; reflexivity. Qed.
Lemma SF_flush_pending : forall s, SF (flush_pending s) = SF s.
Proof.
  intros s. unfold flush_pending, tr_flush_bits. rewrite <- (SF_bi_flush s). generalize (bi_flush s); intros a. cbv zeta.
  destruct (_ =? 0); [reflexivity|]. unfold SF. dsred. destruct (_ =? 0); dsred; reflexivity.
Qed.
Lemma SF'_awpost : forall s L, SF' (awpost s L) = SF' s /\ ds_window (awpost s L) = ds_window s /\ ds_block_start (awpost s L) = ds_block_start s + L.
Proof. intros. destruct s; repeat split; reflexivity. Qed.
Lemma SF_rbpost : forall s n, SF (rbpost s n) = SF s.
Proof.
  intros s n. unfold rbpost, read_buf. cbv zeta. destruct (_ =? 0); cbn [fst]; [unfold SF; dsred; reflexivity|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; unfold SF; dsred; reflexivity.
Qed.

Section STORED.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Let DSR0 := dsr0 ws hs PBL ILEN OCAP tot0.

  Lemma dsr0_facts : forall s, DSR0 s ->
    ds_pending s = 0 /\ ds_pending_out s = 0 /\ arr_len (ds_pending_buf s) = PBL /\ 0 <= cs_avail_out (ds_strm s)
    /\ 0 <= ds_block_start s <= ds_strstart s /\ ds_level s = 0 /\ ds_lookahead s = 0 /\ 0 <= ds_high_water s <= 2 * ws
    /\ arr_len (ds_window s) = 2 * ws /\ ds_window_size s = 2 * ws /\ ds_w_size s = ws.
  Proof.
    intros s DR. pose proof DR as [D P0 PO0]. pose proof D as [C I CL Ews Ehs Epbl Sst Swr L0].
    pose proof (dsr0_wf _ _ _ _ _ _ s DR) as (_ & Hbs & _ & Hao).
    split; [exact P0|]. split; [exact PO0|]. split; [rewrite (cf_bl _ C); exact Epbl|]. split; [exact Hao|]. split; [exact Hbs|].
    split; [exact L0|]. split; [exact (di_look0 _ _ _ _ I L0)|].
    pose proof (di_hw _ _ _ _ I) as Hhw. rewrite Ews in Hhw. split; [exact Hhw|].
    rewrite (cf_wl _ C), (cf_wsz _ C), Ews. repeat split; reflexivity.
  Qed.

  Lemma stripG_rel : forall hb s1 s2 last,
    DRELh hb s1 s2 -> ds_strstart s1 <= ds_high_water s1 ->
    DSR0 s1 -> hdrb s1 <= cs_avail_out (ds_strm s1) -> 0 <= last <= 1 ->
    DRELh hb (stripG s1 last) (stripG s2 last) /\ SF' (stripG s1 last) = SF' s1 /\ ds_strstart s1 <= ds_high_water s1.
  Proof.
    intros hb s1 s2 last DR Hhw SR Hh Hl.
    pose proof (dsr0_facts s1 SR) as (P0 & PO0 & Lpb & Hao & Hbs & L0 & LK0 & Hhw2 & Lw & Wsz & Ews).
    destruct (strip_run ws hs PBL ILEN OCAP tot0 s1 last SR Hh Hl) as (OK & SR' & _ & _).
    unfold stripG_ok in OK. cbv zeta in OK. destruct OK as (WF & BI & P1 & FP & _ & _).
    assert (EQ : slen s2 = slen s1 /\ sleft s2 = sleft s1 /\ sL s2 = sL s1).
    { unfold sL, slen, sL1, sleft, hdrb. dreq DR. pose proof DR as [X _]. unfold dcoreq in X.
      replace (ds_bi_valid s2) with (ds_bi_valid s1) by congruence. repeat split; reflexivity. }
    destruct EQ as (E1 & E2 & E3).
    assert (HsL : sL s1 <= sleft s1) by (unfold sL; destruct (Z.ltb_spec (slen s1) (sleft s1)); lia).
    unfold stripG. rewrite E1, E2, E3.
    (* [comment removed for export] *)
    assert (DRa : DRELh hb (tr_stored_block s1 None 0 last) (tr_stored_block s2 None 0 last)).
    { apply tr_stored_block_pm; [exact DR | split; [exact PO0 | lia] | lia | rewrite Lpb; lia | reflexivity]. }
    pose proof (SF_tsb s1 None 0 last) as Fa. unfold SF in Fa.
    set (a1 := tr_stored_block s1 None 0 last) in *. set (a2 := tr_stored_block s2 None 0 last) in *.
    pose proof (kp_tr_stored_block s1 None 0 last) as Ka. fold a1 in Ka.
    (* [comment removed for export] *)
    assert (DRb : DRELh hb (hdr4 a1 (slen s1)) (hdr4 a2 (slen s1))).
    { apply hdr4_rel; [exact DRa | rewrite (kp_pending_out _ _ Ka); exact PO0 | rewrite (kp_len_pending_buf _ _ Ka), Lpb; exact P1]. }
    pose proof (SF_hdr4 a1 (slen s1)) as Fb. unfold SF in Fb.
    set (b1 := hdr4 a1 (slen s1)) in *. set (b2 := hdr4 a2 (slen s1)) in *.
    assert (Kb : ds_pending_out b1 = ds_pending_out a1 /\ ds_pending b1 = ds_pending a1 /\ arr_len (ds_pending_buf b1) = arr_len (ds_pending_buf a1) /\ ds_strm b1 = ds_strm a1).
    { subst b1. unfold hdr4. destruct a1; cbn; rewrite !arr_len_set; repeat split; reflexivity. }
    destruct Kb as (Kb1 & Kb2 & Kb3 & Kb4).
    (* [comment removed for export] *)
    assert (DRc : DRELh hb (flush_pending b1) (flush_pending b2)).
    { apply flush_pending_relF; [exact DRb | rewrite Kb1, (kp_pending_out _ _ Ka); exact PO0 | rewrite Kb2; lia | | rewrite Kb4, (kp_strm _ _ Ka); exact Hao].
      rewrite Kb3, (kp_len_pending_buf _ _ Ka), Lpb. unfold fp_ok in FP. destruct FP as (_ & FP2 & _). exact (proj2 FP2). }
    pose proof (SF_flush_pending b1) as Fc. unfold SF in Fc.
    set (c1 := flush_pending b1) in *. set (c2 := flush_pending b2) in *.
    assert (Fabc : ds_strstart c1 = ds_strstart s1 /\ ds_lookahead c1 = ds_lookahead s1 /\ ds_high_water c1 = ds_high_water s1
                   /\ ds_level c1 = ds_level s1 /\ ds_window_size c1 = ds_window_size s1 /\ ds_block_start c1 = ds_block_start s1) by (repeat split; congruence).
    destruct Fabc as (G1 & G2 & G3 & G4 & G5 & G6).
    (* [comment removed for export] *)
    assert (DRd : DRELh hb (if negb (sleft s1 =? 0) then awpost c1 (sL s1) else c1) (if negb (sleft s1 =? 0) then awpost c2 (sL s1) else c2)
                  /\ SF' (if negb (sleft s1 =? 0) then awpost c1 (sL s1) else c1) = SF' s1).
    { destruct (negb (sleft s1 =? 0)).
      - split; [apply awpost_rel; [exact DRc | rewrite G6; lia | rewrite G6, G3; unfold sleft in HsL; lia]|].
        rewrite (proj1 (SF'_awpost c1 (sL s1))). unfold SF'. rewrite G1, G2, G3, G4, G5. reflexivity.
      - split; [exact DRc|]. unfold SF'. rewrite G1, G2, G3, G4, G5. reflexivity. }
    destruct DRd as [DRd Fd].
    match goal with |- context [if negb (sleft s1 =? 0) then (awpost c1 (sL s1), ?x) else (c1, ?y)] =>
      replace (if negb (sleft s1 =? 0) then (awpost c1 (sL s1), x) else (c1, y))
        with ((if negb (sleft s1 =? 0) then awpost c1 (sL s1) else c1), (if negb (sleft s1 =? 0) then x else y)) by (destruct (negb (sleft s1 =? 0)); reflexivity);
      replace (if negb (sleft s1 =? 0) then (awpost c2 (sL s1), x) else (c2, y))
        with ((if negb (sleft s1 =? 0) then awpost c2 (sL s1) else c2), (if negb (sleft s1 =? 0) then x else y)) by (destruct (negb (sleft s1 =? 0)); reflexivity)
    end.
    set (d1 := if negb (sleft s1 =? 0) then awpost c1 (sL s1) else c1) in *. set (d2 := if negb (sleft s1 =? 0) then awpost c2 (sL s1) else c2) in *.
    set (len' := if negb (sleft s1 =? 0) then slen s1 - sL s1 else slen s1).
    destruct (negb (len' =? 0)).
    - split; [apply rbpost_rel; exact DRd|]. pose proof (SF_rbpost d1 len') as Fe. unfold SF, SF' in *.
      split; [congruence | exact Hhw].
    - split; [exact DRd|]. split; [exact Fd | exact Hhw].
  Qed.

  Lemma trip_scalars : forall hb s1 s2 flush mb, DRELh hb s1 s2 ->
    hdrb s2 = hdrb s1 /\ sbrk flush mb s2 = sbrk flush mb s1 /\ sbrkB mb s2 = sbrkB mb s1 /\ slast s2 = slast s1
    /\ cs_avail_out (ds_strm s2) = cs_avail_out (ds_strm s1) /\ ds_block_start s2 = ds_block_start s1 /\ ds_strstart s2 = ds_strstart s1.
  Proof.
    intros hb s1 s2 flush mb DR. unfold sbrk, sbrkB, slast, sall, slen, sL1, sleft, hdrb. dreq DR.
    pose proof DR as [X _]. unfold dcoreq in X. replace (ds_bi_valid s2) with (ds_bi_valid s1) by congruence.
    repeat split; reflexivity.
  Qed.

  Lemma sloop_rel : forall fuel hb flush mb s1 s2,
    DRELh hb s1 s2 -> ds_strstart s1 <= ds_high_water s1 -> DSR0 s1 -> 0 <= flush <= 5 ->
    snd (deflate_stored_loop fuel s2 flush mb) = snd (deflate_stored_loop fuel s1 flush mb)
    /\ DRELh hb (fst (deflate_stored_loop fuel s1 flush mb)) (fst (deflate_stored_loop fuel s2 flush mb))
    /\ SF' (fst (deflate_stored_loop fuel s1 flush mb)) = SF' s1.
  Proof.
    induction fuel as [|fuel IH]; intros hb flush mb s1 s2 DR Hhw SR Hfl.
    { cbn. split; [reflexivity|]. split; [exact DR | reflexivity]. }
    pose proof (dsr0_facts s1 SR) as (P0 & PO0 & Lpb & Hao & Hbs & L0 & LK0 & Hhw2 & Lw & Wsz & Ews).
    pose proof (dsr0_wf _ _ _ _ _ _ s1 SR) as (_ & _ & Hss & _).
    destruct (trip_scalars hb s1 s2 flush mb DR) as (Eh & Eb & EbB & El & Eao & Ebs & Estr).
    destruct (Z.eq_dec flush Z_FINISH) as [HF|HF].
    - subst flush. rewrite !loopB_model by (rewrite ?Ebs, ?Estr; lia). rewrite Eh, Eao, EbB, El.
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (hdrb s1)); [cbn [fst snd]; split; [reflexivity|]; split; [exact DR | reflexivity]|].
      destruct (sbrkB mb s1); [cbn [fst snd]; split; [reflexivity|]; split; [exact DR | reflexivity]|].
      rewrite !tripB_eqG, El.
      pose proof (st_inv _ _ _ _ _ _ _ (sr_dst _ _ _ _ _ _ _ SR)) as I.
      assert (Hl : 0 <= slast s1 <= 1) by (unfold slast; destruct (sall s1); lia).
      destruct (stripG_rel hb s1 s2 (slast s1) DR Hhw SR ltac:(lia) Hl) as (DR1 & F1 & _).
      destruct (strip_run ws hs PBL ILEN OCAP tot0 s1 (slast s1) SR ltac:(lia) Hl) as (_ & SR1 & _ & _).
      destruct (slast s1 =? 0).
      + destruct (IH hb Z_FINISH mb _ _ DR1 ltac:(unfold SF' in F1; injection F1; intros; lia) SR1 Hfl) as (A & B & C).
        split; [exact A|]. split; [exact B | rewrite C; exact F1].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact F1].
    - rewrite !(loopA_model flush mb) by (rewrite ?Ebs, ?Estr; lia || exact HF). rewrite Eh, Eao, Eb.
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (hdrb s1)); [cbn [fst snd]; split; [reflexivity|]; split; [exact DR | reflexivity]|].
      destruct (sbrk flush mb s1); [cbn [fst snd]; split; [reflexivity|]; split; [exact DR | reflexivity]|].
      rewrite !tripA_eqG.
      destruct (stripG_rel hb s1 s2 0 DR Hhw SR ltac:(lia) ltac:(lia)) as (DR1 & F1 & _).
      destruct (strip_run ws hs PBL ILEN OCAP tot0 s1 0 SR ltac:(lia) ltac:(lia)) as (_ & SR1 & _ & _).
      destruct (IH hb flush mb _ _ DR1 ltac:(unfold SF' in F1; injection F1; intros; lia) SR1 Hfl) as (A & B & C).
      split; [exact A|]. split; [exact B | rewrite C; exact F1].
  Qed.
End STORED.

#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition WHI (s1 s2 : deflate_state) : Prop :=
  agree 0 (Z.max (ds_high_water s1) (ds_strstart s1)) (ds_window s1) (ds_window s2).

Lemma WHI_intro : forall hb s1 s2, DRELh hb s1 s2 -> ds_strstart s1 <= ds_high_water s1 -> WHI s1 s2.
Proof. intros hb s1 s2 DR H. pose proof DR as (_ & _ & _ & _ & _ & WIN & _). unfold WHI. rewrite Z.max_l by lia. exact WIN. Qed.

Lemma hwpost_rel : forall hb s1 s2, DRELh hb s1 s2 -> WHI s1 s2 ->
  DRELh hb (hwpost s1) (hwpost s2) /\ ds_strstart (hwpost s1) <= ds_high_water (hwpost s1)
  /\ ds_strstart (hwpost s1) = ds_strstart s1 /\ ds_block_start (hwpost s1) = ds_block_start s1 /\ ds_strm (hwpost s1) = ds_strm s1
  /\ Z.max (ds_high_water s1) (ds_strstart s1) = ds_high_water (hwpost s1).
Proof.
  intros hb s1 s2 DR W. revert W. unfold WHI, hwpost. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all. intros W.
  destruct (Z.ltb_spec f_high_water f_strstart); dwred.
  - rewrite Z.max_r in W by lia. split; [drel_close | dproj_cbn; repeat split; lia].
  - rewrite Z.max_l in W by lia. split; [drel_close | dproj_cbn; repeat split; lia].
Qed.

Lemma slpost_rel : forall hb s1 s2, DRELh hb s1 s2 -> DRELh hb (slpost s1) (slpost s2).
Proof.
  intros hb s1 s2 DR. unfold slpost. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all.
  destruct (Z.ltb_spec f_matches 2); dwred; destruct (Z.ltb_spec f_strstart f_insert); dwred; drel_close.
Qed.

Lemma slpost_frame : forall s, SF (slpost s) = SF s /\ ds_strm (slpost s) = ds_strm s /\ ds_w_size (slpost s) = ds_w_size s
  /\ ds_window_size (slpost s) = ds_window_size s.
Proof. intros s. unfold slpost, SF. destruct (_ <? 2); destruct (_ <? _); destruct s; repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma upd_big_rel : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 = 0 -> 0 <= ds_high_water s1 -> 0 <= ds_w_size s1 -> ds_w_size s1 <= arr_len (ds_window s1) ->
  let a1 := set_block_start (upd_big s1) (ds_strstart (upd_big s1)) in
  let a2 := set_block_start (upd_big s2) (ds_strstart (upd_big s2)) in
  DRELh hb a1 a2 /\ WHI a1 a2 /\ ds_strstart a1 = ds_w_size s1 /\ ds_block_start a1 = ds_w_size s1 /\ ds_strm a1 = ds_strm s1
  /\ ds_high_water a1 = ds_high_water s1 /\ ds_level a1 = ds_level s1 /\ ds_lookahead a1 = ds_lookahead s1.
Proof.
  intros hb s1 s2 DR Hlv Hhw Hws Hl. cbv zeta. revert Hlv Hhw Hws Hl. unfold WHI, upd_big. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all. intros Hlv Hhw Hws Hl.
  dwred. split; [| split; [| repeat split; reflexivity]].
  - drel_close. 1: rewrite !arr_len_upd; exact Lw.
    1: eapply agree_mono; [apply (agree_upd_max f_high_water); [exact WIN | exact Lw | lia | rewrite arr_slice_length; lia] | lia | lia].
    all: try (intros X; exfalso; exact (X Hlv)).
  - dproj_cbn. replace (Z.max f_high_water f_w_size) with (Z.max f_high_water (0 + zlength (arr_slice (cs_input f_strm) (cs_next_in f_strm - f_w_size) f_w_size)))
      by (rewrite arr_slice_length; lia).
    apply agree_upd_max; [exact WIN | exact Lw | lia | rewrite arr_slice_length; lia].
Qed.

(* [comment removed for export] *)
Lemma slide_core_rel : forall hb s1 s2 x1 x2 ws', DRELh hb s1 s2 -> ds_level s1 = 0 -> WHI s1 s2 -> 0 <= ws' ->
  DRELh hb x1 x2 -> ds_strstart x1 = ds_strstart s1 - ws' -> ds_high_water x1 = ds_high_water s1 -> ds_window x1 = ds_window s1 ->
  ds_level x1 = ds_level s1 -> ds_window x2 = ds_window s2 ->
  let a1 := set_window x1 (arr_blit (ds_window x1) 0 (ds_window x1) ws' (ds_strstart s1 - ws')) in
  let a2 := set_window x2 (arr_blit (ds_window x2) 0 (ds_window x2) ws' (ds_strstart s2 - ws')) in
  DRELh hb a1 a2 /\ WHI a1 a2 /\ SF' a1 = SF' x1 /\ ds_strm a1 = ds_strm x1 /\ arr_len (ds_window a1) = arr_len (ds_window x1)
  /\ ds_w_size a1 = ds_w_size x1 /\ ds_block_start a1 = ds_block_start x1 /\ ds_window_size a1 = ds_window_size x1.
Proof.
  intros hb s1 s2 x1 x2 ws' DR Hlv W Hws DX F1 F2 F3 F4 WX. cbv zeta.
  replace (ds_strstart s2) with (ds_strstart s1) by (dreq DR; reflexivity).
  revert Hlv W Hws DX F1 F2 F3 F4 WX. unfold WHI, SF'. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all.
  ddst1x x1. ddst2x x2. dproj_all. intros Hlv W Hws DX -> -> -> -> ->.
  clear MS PM HD WIN PB SB FL FD FB PRV Lw Lp Lh Lb Llf Lld Ldf Ldd Lbf Lbd Lbc Lhp Ldp. drel_openS DX. dwred.
  split; [| split; [| dproj_cbn; rewrite ?arr_len_blit; repeat split; reflexivity]].
  - drel_close. apply agree_blit; [exact WIN | exact Lw | intros i Hi; apply W; lia].
    all: try (intros X; exfalso; exact (X Hlv)).
  - dproj_cbn. apply agree_blit; [eapply agree_mono; [exact W | lia | lia] | exact Lw | intros i Hi; apply W; lia].
Qed.

(* [comment removed for export] *)
Lemma upd_slide_rel : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 = 0 -> ds_strstart s1 <= ds_high_water s1 -> 0 <= ds_w_size s1 ->
  DRELh hb (upd_slide s1) (upd_slide s2) /\ ds_strstart (upd_slide s1) = ds_strstart s1 - ds_w_size s1 /\ ds_strm (upd_slide s1) = ds_strm s1
  /\ ds_high_water (upd_slide s1) = ds_high_water s1 /\ ds_level (upd_slide s1) = ds_level s1 /\ ds_lookahead (upd_slide s1) = ds_lookahead s1
  /\ arr_len (ds_window (upd_slide s1)) = arr_len (ds_window s1) /\ ds_w_size (upd_slide s1) = ds_w_size s1
  /\ ds_window_size (upd_slide s1) = ds_window_size s1.
Proof.
  intros hb s1 s2 DR Hlv Hstr Hws.
  rewrite !(upd_slide_eq _ (ds_w_size s1)) by (symmetry + idtac; try reflexivity; dreq DR; reflexivity).
  assert (DX : DRELh hb (set_strstart s1 (ds_strstart s1 - ds_w_size s1)) (set_strstart s2 (ds_strstart s2 - ds_w_size s1))).
  { replace (ds_strstart s2) with (ds_strstart s1) by (dreq DR; reflexivity).
    revert Hlv. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all. intros Hlv. dwred. drel_close. all: try (intros X; exfalso; exact (X Hlv)). }
  destruct (slide_core_rel hb s1 s2 _ _ (ds_w_size s1) DR Hlv (WHI_intro hb s1 s2 DR Hstr) Hws DX
              ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s2; reflexivity))
    as (DA & WA & FA & SA & LA & WSA & _ & _).
  match goal with |- DRELh hb (slpost ?x) (slpost ?y) /\ _ => set (a1 := x) in *; set (a2 := y) in * end.
  pose proof (slpost_rel hb a1 a2 DA) as DB. pose proof (slpost_frame a1) as (FB & SB & WB & WZB).
  split; [exact DB|]. revert FA SA LA WSA FB SB WB WZB. generalize (slpost a1). intros c. unfold SF, SF'. subst a1 a2.
  destruct s1, c; cbn. intros FA SA LA WSA FB SB WB WZB. injection FB. intros. subst. rewrite ?arr_len_blit. repeat split; congruence.
Qed.

(* [comment removed for export] *)
Lemma rbw_rel : forall hb s1 s2 n, DRELh hb s1 s2 -> ds_level s1 = 0 -> WHI s1 s2 -> 0 <= ds_strstart s1 -> 0 <= n -> ds_strstart s1 + n <= arr_len (ds_window s1) ->
  DRELh hb (rbw s1 n) (rbw s2 n) /\ WHI (rbw s1 n) (rbw s2 n)
  /\ ds_strstart (rbw s1 n) = ds_strstart s1 + n /\ ds_block_start (rbw s1 n) = ds_block_start s1 /\ ds_high_water (rbw s1 n) = ds_high_water s1
  /\ ds_level (rbw s1 n) = ds_level s1 /\ ds_lookahead (rbw s1 n) = ds_lookahead s1.
Proof.
  intros hb s1 s2 n DR Hlv W Hstr Hn Hr. revert Hlv W Hstr Hn Hr. cbv delta [WHI rbw rbc3post ckpost ckv]. ddst1 s1. ddst2 s2. drel_openS DR.
  destruct f_strm as [c_input c_next_in c_avail_in c_out_rev c_avail_out c_total_in c_total_out c_msg c_data_type c_adler].
  intros Hlv W Hstr Hn Hr. dwred. dproj_all. split; [| split; [| repeat split; reflexivity]].
  - drel_close. 1: rewrite !arr_len_upd; exact Lw.
    1: eapply agree_mono; [apply (agree_upd_max (Z.max f_high_water f_strstart)); [exact W | exact Lw | lia | rewrite arr_slice_length; lia] | lia | lia].
    all: try (intros X; exfalso; exact (X Hlv)).
  - dproj_cbn. replace (Z.max f_high_water (f_strstart + n)) with (Z.max (Z.max f_high_water f_strstart) (f_strstart + zlength (arr_slice c_input c_next_in n)))
      by (rewrite arr_slice_length; lia).
    apply agree_upd_max; [exact W | exact Lw | lia | rewrite arr_slice_length; lia].
Qed.

(* [comment removed for export] *)
Lemma slide2_rel : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 = 0 -> WHI s1 s2 -> 0 <= ds_w_size s1 ->
  DRELh hb (slide2 s1) (slide2 s2) /\ WHI (slide2 s1) (slide2 s2)
  /\ ds_strstart (slide2 s1) = ds_strstart s1 - ds_w_size s1 /\ ds_block_start (slide2 s1) = ds_block_start s1 - ds_w_size s1
  /\ ds_strm (slide2 s1) = ds_strm s1 /\ ds_high_water (slide2 s1) = ds_high_water s1 /\ ds_level (slide2 s1) = ds_level s1
  /\ ds_lookahead (slide2 s1) = ds_lookahead s1 /\ arr_len (ds_window (slide2 s1)) = arr_len (ds_window s1)
  /\ ds_w_size (slide2 s1) = ds_w_size s1 /\ ds_window_size (slide2 s1) = ds_window_size s1.
Proof.
  intros hb s1 s2 DR Hlv W Hws.
  rewrite !(slide2_eq _ (ds_w_size s1)) by (symmetry + idtac; try reflexivity; dreq DR; reflexivity). cbv zeta.
  assert (DX : DRELh hb (set_strstart (set_block_start s1 (ds_block_start s1 - ds_w_size s1)) (ds_strstart s1 - ds_w_size s1))
                        (set_strstart (set_block_start s2 (ds_block_start s2 - ds_w_size s2)) (ds_strstart s2 - ds_w_size s2))).
  { replace (ds_strstart s2) with (ds_strstart s1) by (dreq DR; reflexivity). replace (ds_block_start s2) with (ds_block_start s1) by (dreq DR; reflexivity).
    replace (ds_w_size s2) with (ds_w_size s1) by (dreq DR; reflexivity).
    revert Hlv. ddst1 s1. ddst2 s2. drel_openS DR. dproj_all. intros Hlv. dwred. drel_close. all: try (intros X; exfalso; exact (X Hlv)). }
  destruct (slide_core_rel hb s1 s2 _ _ (ds_w_size s1) DR Hlv W Hws DX
              ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s1; reflexivity) ltac:(destruct s2; reflexivity))
    as (DA & WA & FA & SA & LA & WSA & BSA & WZA).
  match goal with |- DRELh hb (slpost ?x) (slpost ?y) /\ _ => set (a1 := x) in *; set (a2 := y) in * end.
  pose proof (slpost_rel hb a1 a2 DA) as DB. pose proof (slpost_frame a1) as (FB & SB & WB & WZB).
  split; [exact DB|].
  assert (WDB : ds_window (slpost a2) = ds_window a2) by (clear; unfold slpost; destruct (_ <? 2); destruct (_ <? _); destruct a2; reflexivity).
  revert WA FA SA LA WSA BSA WZA FB SB WB WZB WDB. unfold WHI. generalize (slpost a1) (slpost a2). intros c d. unfold SF, SF'. subst a1 a2.
  destruct s1, c; cbn. intros WA FA SA LA WSA BSA WZA FB SB WB WZB WDB. rewrite WDB. injection FB. intros. subst.
  split; [exact WA|]. rewrite ?arr_len_blit. repeat split; congruence.
Qed.

Lemma strm_mid_s2 : forall s, ds_strm (mid_s2 s) = ds_strm s.
Proof. intros s. unfold mid_s2. destruct (mid_c s); [apply strm_slide2 | reflexivity]. Qed.

Lemma mid_scalars : forall hb s1 s2, DRELh hb s1 s2 ->
  mid_hv s2 = mid_hv s1 /\ mid_c s2 = mid_c s1 /\ mid_hv2 s2 = mid_hv2 s1 /\ mid_n s2 = mid_n s1.
Proof.
  intros hb s1 s2 DR. unfold mid_n. rewrite !strm_mid_s2. unfold mid_hv2, mid_c, mid_hv. dreq DR. repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma mid_post_rel : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 = 0 -> WHI s1 s2 ->
  0 <= ds_block_start s1 <= ds_strstart s1 -> 0 <= ds_w_size s1 -> 0 <= cs_avail_in (ds_strm s1) -> 0 <= mid_hv s1 ->
  arr_len (ds_window s1) = ds_window_size s1 ->
  DRELh hb (mid_post s1) (mid_post s2) /\ WHI (mid_post s1) (mid_post s2)
  /\ ds_level (mid_post s1) = ds_level s1 /\ ds_lookahead (mid_post s1) = ds_lookahead s1.
Proof.
  intros hb s1 s2 DR Hlv W Hbs Hws Hai Hhv Lw.
  destruct (mid_scalars hb s1 s2 DR) as (Ehv & Ec & Ehv2 & En).
  assert (M2 : DRELh hb (mid_s2 s1) (mid_s2 s2) /\ WHI (mid_s2 s1) (mid_s2 s2)
               /\ 0 <= ds_strstart (mid_s2 s1) /\ ds_strstart (mid_s2 s1) + mid_hv2 s1 <= arr_len (ds_window (mid_s2 s1))
               /\ ds_level (mid_s2 s1) = ds_level s1 /\ ds_lookahead (mid_s2 s1) = ds_lookahead s1).
  { unfold mid_s2, mid_hv2. rewrite Ec. destruct (mid_c s1) eqn:EC.
    - unfold mid_c in EC. apply andb_true_iff in EC as [_ EC]. apply Z.leb_le in EC.
      destruct (slide2_rel hb s1 s2 DR Hlv W Hws) as (D1 & W1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
      split; [exact D1|]. split; [exact W1|]. rewrite E1, E7. unfold mid_hv. split; [lia|]. split; [lia|]. split; assumption.
    - split; [exact DR|]. split; [exact W|]. unfold mid_hv. split; [lia|]. split; [lia|]. split; reflexivity. }
  destruct M2 as (D2 & W2 & Hs2 & Hr2 & L2 & K2).
  pose proof (mid_n_range s1) as NR.
  assert (Hhv2 : 0 <= mid_hv2 s1).
  { unfold mid_hv in Hhv. unfold mid_hv2, mid_hv. destruct (mid_c s1) eqn:EC; [| lia]. unfold mid_c in EC. apply andb_true_iff in EC as [_ EC]. apply Z.leb_le in EC. lia. }
  rewrite strm_mid_s2 in NR. specialize (NR Hhv2 Hai).
  unfold mid_post. rewrite En. destruct (negb (mid_n s1 =? 0)).
  - destruct (rbw_rel hb (mid_s2 s1) (mid_s2 s2) (mid_n s1) D2 ltac:(congruence) W2 Hs2 ltac:(lia) ltac:(lia)) as (D3 & W3 & _ & _ & _ & E5 & E6).
    split; [exact D3|]. split; [exact W3|]. split; congruence.
  - split; [exact D2|]. split; [exact W2|]. split; assumption.
Qed.

(* [comment removed for export] *)
Lemma used_post_rel : forall hb s1 s2 ain0, DRELh hb s1 s2 -> ds_level s1 = 0 ->
  0 <= ds_strstart s1 <= ds_high_water s1 -> ds_high_water s1 <= 2 * ds_w_size s1 ->
  arr_len (ds_window s1) = 2 * ds_w_size s1 -> ds_window_size s1 = 2 * ds_w_size s1 ->
  DRELh hb (used_post ain0 s1) (used_post ain0 s2)
  /\ ds_strstart (used_post ain0 s1) <= ds_high_water (used_post ain0 s1)
  /\ ds_level (used_post ain0 s1) = ds_level s1 /\ ds_lookahead (used_post ain0 s1) = ds_lookahead s1
  /\ ds_strm (used_post ain0 s1) = ds_strm s1.
Proof.
  intros hb s1 s2 ain0 DR Hlv Hstr Hhw Lw Wsz.
  assert (Eu : sused ain0 s2 = sused ain0 s1) by (unfold sused; dreq DR; reflexivity).
  pose proof (wrap32_range (ain0 - cs_avail_in (ds_strm s1))) as UR. change (wrap32 _) with (sused ain0 s1) in UR.
  unfold used_post. rewrite Eu. set (u := sused ain0 s1) in *. clearbody u.
  (* [comment removed for export] *)
  assert (A : let a1 := (if negb (u =? 0) then set_block_start (upd_used s1 u) (ds_strstart (upd_used s1 u)) else s1) in
              let a2 := (if negb (u =? 0) then set_block_start (upd_used s2 u) (ds_strstart (upd_used s2 u)) else s2) in
              DRELh hb a1 a2 /\ WHI a1 a2 /\ ds_level a1 = ds_level s1 /\ ds_lookahead a1 = ds_lookahead s1 /\ ds_strm a1 = ds_strm s1).
  { cbv zeta. destruct (negb (u =? 0)).
    2:{ split; [exact DR|]. split; [exact (WHI_intro hb s1 s2 DR ltac:(lia))|]. repeat split; reflexivity. }
    unfold upd_used. replace (ds_w_size s2) with (ds_w_size s1) by (dreq DR; reflexivity).
    replace (ds_window_size s2) with (ds_window_size s1) by (dreq DR; reflexivity).
    replace (ds_strstart s2) with (ds_strstart s1) by (dreq DR; reflexivity).
    destruct (Z.leb_spec (ds_w_size s1) u) as [Hb|Hb].
    - destruct (upd_big_rel hb s1 s2 DR Hlv ltac:(lia) ltac:(lia) ltac:(lia)) as (D1 & W1 & _ & _ & E3 & _ & E5 & E6).
      split; [exact D1|]. split; [exact W1|]. repeat split; assumption.
    - set (b1 := if ds_window_size s1 - ds_strstart s1 <=? u then upd_slide s1 else s1).
      set (b2 := if ds_window_size s1 - ds_strstart s1 <=? u then upd_slide s2 else s2).
      assert (B : DRELh hb b1 b2 /\ 0 <= ds_strstart b1 <= ds_high_water b1 /\ ds_strstart b1 + u <= arr_len (ds_window b1)
                  /\ ds_strm b1 = ds_strm s1 /\ ds_level b1 = ds_level s1 /\ ds_lookahead b1 = ds_lookahead s1).
      { subst b1 b2. destruct (Z.leb_spec (ds_window_size s1 - ds_strstart s1) u) as [Hc|Hc].
        - destruct (upd_slide_rel hb s1 s2 DR Hlv ltac:(lia) ltac:(lia)) as (D1 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
          split; [exact D1|]. rewrite E1, E3, E6, E2, E4, E5. repeat split; try reflexivity; lia.
        - split; [exact DR|]. repeat split; try reflexivity; lia. }
      clearbody b1 b2. destruct B as (D1 & Hs1 & Hr1 & E1 & E2 & E3).
      (* [comment removed for export] *)
      assert (C : let c1 := set_block_start (upd_cp b1 u) (ds_strstart (upd_cp b1 u)) in
                  let c2 := set_block_start (upd_cp b2 u) (ds_strstart (upd_cp b2 u)) in
                  DRELh hb c1 c2 /\ WHI c1 c2 /\ ds_level c1 = ds_level b1 /\ ds_lookahead c1 = ds_lookahead b1 /\ ds_strm c1 = ds_strm b1).
      { cbv zeta. assert (Hlv1 : ds_level b1 = 0) by congruence. clear DR Eu E1 E2 E3. revert Hs1 Hr1 UR Hb Hlv1. revert D1. clear. intros D1. unfold WHI, upd_cp. ddst1 b1. ddst2 b2. drel_openS D1. dproj_all. intros.
        dwred. split; [| split; [| repeat split; reflexivity]].
        - drel_close. 1: rewrite !arr_len_upd; exact Lw.
          1: eapply agree_mono; [apply (agree_upd_max f_high_water); [exact WIN | exact Lw | lia | rewrite arr_slice_length; lia] | lia | lia].
          all: try (intros X; exfalso; exact (X Hlv1)).
        - dproj_cbn. replace (Z.max f_high_water (f_strstart + u)) with (Z.max f_high_water (f_strstart + zlength (arr_slice (cs_input f_strm) (cs_next_in f_strm - u) u)))
            by (rewrite arr_slice_length; lia).
          apply agree_upd_max; [exact WIN | exact Lw | lia | rewrite arr_slice_length; lia]. }
      cbv zeta in C. destruct C as (D4 & W4 & E4 & E5 & E6). split; [exact D4|]. split; [exact W4|]. repeat split; congruence. }
  cbv zeta in A. destruct A as (D5 & W5 & E5 & E6 & E7).
  match goal with |- DRELh hb (hwpost ?a) (hwpost ?b) /\ _ =>
    destruct (hwpost_rel hb a b D5 W5) as (D6 & H6 & F1 & F2 & F3 & _) end.
  split; [exact D6|]. split; [exact H6|].
  match goal with |- ds_level (hwpost ?a) = _ /\ _ => revert E5 E6 E7 F3; generalize a; clear; intros a0 E5 E6 E7 F3 end.
  unfold hwpost in *. destruct (_ <? _); [destruct a0; cbn in *|]; repeat split; congruence.
Qed.

Section STORED2.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Let DSR0 := dsr0 ws hs PBL ILEN OCAP tot0.

  (* [comment removed for export] *)
  Lemma fin_rel : forall hb flush s1 s2, DRELh hb s1 s2 -> WHI s1 s2 -> DSR0 s1 -> 0 <= flush <= 5 ->
    snd (deflate_stored_fin s2 flush) = snd (deflate_stored_fin s1 flush)
    /\ DRELh hb (fst (deflate_stored_fin s1 flush)) (fst (deflate_stored_fin s2 flush))
    /\ ds_strstart (fst (deflate_stored_fin s1 flush)) <= ds_high_water (fst (deflate_stored_fin s1 flush)).
  Proof.
    intros hb flush s1 s2 DR W SR Hfl.
    pose proof (dsr0_facts ws hs PBL ILEN OCAP tot0 s1 SR) as (P0 & PO0 & Lpb & Hao & Hbs & L0 & LK0 & Hhw2 & Lw & Wsz & Ews).
    pose proof (dsr0_wf _ _ _ _ _ _ s1 SR) as (_ & _ & Hss & _).
    destruct (sfin_run ws hs PBL ILEN OCAP tot0 flush s1 SR Hfl) as [FOK _].
    destruct (hwpost_rel hb s1 s2 DR W) as (D1 & H1 & Es & Eb & Esm & _).
    rewrite (ds_fin_eq flush s1) by (rewrite ?Es, ?Eb; lia).
    rewrite (ds_fin_eq flush s2) by (dreq D1; rewrite ?Es, ?Eb; lia).
    unfold fin_ok in FOK. cbv zeta in FOK. destruct FOK as (_ & _ & Hbv & Hpbs & Hbs1 & Hss1 & Hai1 & EMIT).
    revert D1 H1 Es Eb Esm Hbv Hpbs Hbs1 Hss1 Hai1 EMIT.
    assert (Epo : ds_pending_out (hwpost s1) = 0 /\ ds_pending (hwpost s1) = 0 /\ arr_len (ds_pending_buf (hwpost s1)) = PBL)
      by (unfold hwpost; destruct (_ <? _); [destruct s1; cbn in *|]; repeat split; assumption).
    revert Epo.
    generalize (hwpost s1) (hwpost s2). clear DR W. intros c1 c2 (Epo & Ep & Lpb1). intros.
    (* [comment removed for export] *)
    assert (ET : tcond1 c2 = tcond1 c1 /\ tcond2 flush c2 = tcond2 flush c1 /\ tlen c2 = tlen c1 /\ tlast flush c2 = tlast flush c1
                 /\ ds_block_start c2 = ds_block_start c1).
    { unfold tcond1, tcond2, tlast, tlen, tleft, tmb, thave, hdrb.
      pose proof (DREL_core _ _ _ D1) as X. unfold dcoreq in X.
      replace (ds_bi_valid c2) with (ds_bi_valid c1) by congruence. replace (ds_pending_buf_size c2) with (ds_pending_buf_size c1) by congruence.
      replace (ds_w_size c2) with (ds_w_size c1) by congruence. replace (ds_strstart c2) with (ds_strstart c1) by congruence.
      replace (ds_block_start c2) with (ds_block_start c1) by congruence. replace (ds_strm c2) with (ds_strm c1) by congruence.
      repeat split; reflexivity. }
    destruct ET as (ET1 & ET2 & ET3 & ET4 & ET5). unfold fin_emit. rewrite ?ET1, ?ET2, ?ET3, ?ET4, ?ET5.
    destruct (tcond1 c1 || tcond2 flush c1) eqn:TC; cbn [fst snd].
    2:{ split; [reflexivity|]. split; [exact D1 | exact H1]. }
    specialize (EMIT eq_refl). destruct EMIT as (BI & Hp2 & Hbl & TW & Hbs2 & FP).
    pose proof (hdrb_range c1 ltac:(lia)) as HR.
    assert (TL : 0 <= tlen c1 <= tleft c1) by (unfold tlen, thave, tleft, MIN, MAX_STORED in *; destruct (Z.ltb_spec 65535 (ds_pending_buf_size c1 - hdrb c1));
         [destruct (Z.ltb_spec 65535 (ds_strstart c1 - ds_block_start c1)) | destruct (Z.ltb_spec (ds_pending_buf_size c1 - hdrb c1) (ds_strstart c1 - ds_block_start c1))]; lia).
    unfold tleft in TL.
    split; [reflexivity|].
    (* [comment removed for export] *)
    assert (DRa : DRELh hb (tr_stored_block c1 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1))
                           (tr_stored_block c2 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1))).
    { apply tr_stored_block_pm; [exact D1 | split; [exact Epo | lia] | lia | rewrite Lpb1; exact Hp2 | cbv iota beta; lia]. }
    pose proof (SF_tsb c1 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1)) as Fa. unfold SF in Fa.
    pose proof (kp_tr_stored_block c1 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1)) as Ka.
    pose proof (PLE_tr_stored_block c1 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1) ltac:(lia)) as PLa.
    revert DRa Fa Ka PLa FP.
    generalize (tr_stored_block c1 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1)) (tr_stored_block c2 (Some (ds_block_start c1)) (tlen c1) (tlast flush c1)).
    intros a1 a2 DRa Fa Ka PLa FP.
    destruct PLa as (PLa1 & PLa2 & PLa3).
    (* [comment removed for export] *)
    assert (DRb : DRELh hb (set_block_start a1 (ds_block_start a1 + tlen c1)) (set_block_start a2 (ds_block_start a2 + tlen c1))).
    { replace (ds_block_start a2) with (ds_block_start a1) by (dreq DRa; reflexivity).
      revert DRa. clear. intros DRa. ddst1 a1. ddst2 a2. drel_openS DRa. dwred. drel_close. }
    assert (Fsb : forall s v, ds_pending_out (set_block_start s v) = ds_pending_out s /\ ds_pending (set_block_start s v) = ds_pending s
                  /\ ds_pending_buf (set_block_start s v) = ds_pending_buf s /\ ds_strm (set_block_start s v) = ds_strm s
                  /\ SF' (set_block_start s v) = SF' s) by (intros s0 v; destruct s0; repeat split; reflexivity).
    pose proof (Fsb a1 (ds_block_start a1 + tlen c1)) as (X1 & X2 & X3 & X4 & X5).
    pose proof (kp_strm _ _ Ka) as Sa. pose proof (kp_pending_out _ _ Ka) as POa.
    (* [comment removed for export] *)
    split.
    - apply flush_pending_relF; [exact DRb | | | | ].
      + rewrite X1, POa. exact Epo.
      + rewrite X2. lia.
      + unfold fp_ok in FP. destruct FP as (_ & FP2 & _).
        replace (arr_len (ds_pending_buf (set_block_start a1 (ds_block_start a1 + tlen c1)))) with PBL; [exact (proj2 FP2)|].
        rewrite X3, PLa3. symmetry; exact Lpb1.
      + rewrite X4, Sa, Esm. exact Hao.
    - pose proof (SF_flush_pending (set_block_start a1 (ds_block_start a1 + tlen c1))) as Fc.
      revert Fc Fa H1. generalize (flush_pending (set_block_start a1 (ds_block_start a1 + tlen c1))). intros d.
      unfold SF, SF'. destruct d, a1, c1; cbn. intros Fc Fa H1. injection Fc. injection Fa. intros. subst. lia.
  Qed.

  (* [comment removed for export] *)
  Theorem deflate_stored_rel : forall hb flush s1 s2,
    DRELh hb s1 s2 -> ds_strstart s1 <= ds_high_water s1 -> DSR0 s1 -> 0 <= flush <= 5 ->
    snd (deflate_stored s2 flush) = snd (deflate_stored s1 flush)
    /\ DRELh hb (fst (deflate_stored s1 flush)) (fst (deflate_stored s2 flush))
    /\ ds_strstart (fst (deflate_stored s1 flush)) <= ds_high_water (fst (deflate_stored s1 flush)).
  Proof.
    intros hb flush s1 s2 DR Hhw SR Hfl.
    pose proof (dsr0_facts ws hs PBL ILEN OCAP tot0 s1 SR) as (P0 & PO0 & Lpb & Hao & Hbs & L0 & LK0 & Hhw2 & Lw & Wsz & Ews).
    pose proof (st_call _ _ _ _ _ _ _ (sr_dst _ _ _ _ _ _ _ SR)) as CL0.
    pose proof (dc_ai _ _ _ _ CL0) as AI0. pose proof (dc_in _ _ _ _ CL0) as IN0. pose proof (dc_ni _ _ _ _ CL0) as NI0. pose proof (dc_ilen32 _ _ _ _ CL0) as IL0.
    unfold deflate_stored.
    pose proof (DREL_core _ _ _ DR) as X. unfold dcoreq in X.
    replace (ds_pending_buf_size s2) with (ds_pending_buf_size s1) by congruence.
    replace (ds_w_size s2) with (ds_w_size s1) by congruence.
    replace (ds_strm s2) with (ds_strm s1) by congruence. clear X.
    set (mb := wrap32 (MIN (ds_pending_buf_size s1 - 5) (ds_w_size s1))). clearbody mb.
    set (ain0 := cs_avail_in (ds_strm s1)).
    set (fuel := Z.to_nat (cs_avail_out (ds_strm s1) + 1)).
    assert (HF : cs_avail_out (ds_strm s1) < Z.of_nat fuel) by (subst fuel; rewrite Z2Nat.id; lia). clearbody fuel.
    destruct (sloop_rel ws hs PBL ILEN OCAP tot0 fuel hb flush mb s1 s2 DR Hhw SR Hfl) as (EL & DRL & FL).
    (* [comment removed for export] *)
    assert (LP : let '(a1, last) := deflate_stored_loop fuel s1 flush mb in
                 DSR0 a1 /\ (last = 0 \/ (last = 1 /\ flush = Z_FINISH)) /\ cs_avail_in (ds_strm a1) <= cs_avail_in (ds_strm s1)).
    { destruct (Z.eq_dec flush Z_FINISH) as [HF4|HF4].
      - rewrite HF4. destruct (sloopB_run ws hs PBL ILEN OCAP tot0 mb fuel s1 SR HF) as [_ LPB].
        destruct (deflate_stored_loop fuel s1 Z_FINISH mb) as [a1 last]. destruct LPB as (X1 & X2 & X3).
        split; [exact X1|]. split; [destruct X2; [left; assumption | right; split; [assumption | reflexivity]] | exact (proj1 X3)].
      - destruct (sloopA_run ws hs PBL ILEN OCAP tot0 flush mb fuel s1 SR HF4 HF) as [_ LPA].
        destruct (deflate_stored_loop fuel s1 flush mb) as [a1 last]. destruct LPA as (X1 & X2 & X3).
        split; [exact X1|]. split; [left; exact X2 | exact (proj1 X3)]. }
    destruct (deflate_stored_loop fuel s1 flush mb) as [a1 last]. destruct (deflate_stored_loop fuel s2 flush mb) as [a2 last2].
    cbn [fst snd] in EL, DRL, FL, LP. subst last2. destruct LP as (SR1 & HL & AI1).
    cbv zeta.
    (* [comment removed for export] *)
    rewrite !ds_used_eq.
    pose proof (dsr0_facts ws hs PBL ILEN OCAP tot0 a1 SR1) as (P1 & PO1 & Lpb1 & Hao1 & Hbs1 & L1 & LK1 & Hhw1 & Lw1 & Wsz1 & Ews1).
    assert (Hhwa : ds_strstart a1 <= ds_high_water a1) by (unfold SF' in FL; injection FL; intros; lia).
    destruct (used_post_rel hb a1 a2 ain0 DRL L1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DRU & HhwU & LU & LKU & SMU).
    pose proof (st_call _ _ _ _ _ _ _ (sr_dst _ _ _ _ _ _ _ SR1)) as CL1.
    pose proof (dc_in _ _ _ _ CL1) as IN1. pose proof (dc_ni _ _ _ _ CL1) as NI1.
    destruct (sused_run ws hs PBL ILEN OCAP tot0 ain0 a1 SR1 ltac:(subst ain0; lia) AI1 ltac:(subst ain0; lia)) as (_ & SRU & _).
    revert DRU HhwU LU LKU SMU SRU. generalize (used_post ain0 a1) (used_post ain0 a2). intros b1 b2. intros.
    pose proof (DREL_core _ _ _ DRU) as X. unfold dcoreq in X.
    replace (ds_strm b2) with (ds_strm b1) by congruence. replace (ds_strstart b2) with (ds_strstart b1) by congruence.
    replace (ds_block_start b2) with (ds_block_start b1) by congruence. clear X.
    destruct (negb (last =? 0)); [cbn [fst snd]; split; [reflexivity|]; split; [exact DRU | exact HhwU]|].
    match goal with |- context [if ?c then (b1, block_done) else _] => destruct c end;
      [cbn [fst snd]; split; [reflexivity|]; split; [exact DRU | exact HhwU]|].
    (* [comment removed for export] *)
    destruct (smid_run ws hs PBL ILEN OCAP tot0 b1 SRU) as (_ & SRM & HV1 & HV2 & AI3'). pose proof (proj1 AI3') as AI3.
    pose proof (dsr0_facts ws hs PBL ILEN OCAP tot0 b1 SRU) as (P2 & PO2 & Lpb2 & Hao2 & Hbs2 & L2 & LK2 & Hhw3 & Lw2 & Wsz2 & Ews2).
    rewrite (mid_eq flush b1 HV1 HV2 AI3).
    rewrite (mid_eq flush b2) by (destruct (mid_scalars hb b1 b2 DRU) as (Ehv & _); rewrite ?Ehv; pose proof (DREL_core _ _ _ DRU) as X; unfold dcoreq in X;
                                  replace (ds_w_size b2) with (ds_w_size b1) by congruence; replace (ds_strm b2) with (ds_strm b1) by congruence; assumption).
    destruct (mid_post_rel hb b1 b2 DRU L2 (WHI_intro hb b1 b2 DRU HhwU) Hbs2 ltac:(lia) AI3 ltac:(lia) ltac:(lia)) as (DRM & WM & LM & LKM).
    exact (fin_rel hb flush (mid_post b1) (mid_post b2) DRM WM SRM Hfl).
  Qed.
End STORED2.

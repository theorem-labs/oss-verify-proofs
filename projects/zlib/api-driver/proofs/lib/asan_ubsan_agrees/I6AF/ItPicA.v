(*                  , zlib 1.4. NEW (image-free). At 1.4 inflate_table's CODES arm stores 0 for base / extra, so
   the ASan walk of the main loop may not read them: it needs work[sym] < match = 20 on every trip of a CODES call.
   The fact is the model's (spec/zmodel/ItCov*: the loop invariant IS says work[sym] is the j-th sorted symbol, below
   codes <= 19). This text restates I6P/P_It3's PIc_mod over an arbitrary lens array, for I6AF/It6a_22's two
   body_tail calls: an invariant PIcA of the model's loop with its start, its step and the bound. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees ModelRel InftreesCoverage ItableModel ItCovIface ItCovMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition PIcA (ty : codetype) (lens : arr) (lo codes nx bits : Z) (st : ItSt) : Prop :=
  ty = CODES -> exists j, 0 <= j < N lens lo codes /\
    IS ty lens lo codes (itm_root bits (itm_max (itm_count lens lo codes))
                                  (itm_min (itm_count lens lo codes) (itm_max (itm_count lens lo codes)))) nx j st.

Section PI.
Variables (ty : codetype) (lens : arr) (lo codes nx bits : Z) (tbl0 wk0 : arr).
Hypothesis Hc : 0 <= codes <= 288.
Hypothesis Hl : forall s, 0 <= s < codes -> 0 <= arr_get lens (lo + s) <= 15.
Hypothesis HtyC' : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7.
Hypothesis Hb : 1 <= bits <= 15.
Hypothesis Hwl : arr_len wk0 = 288.
Local Notation CNT := (itm_count lens lo codes).
Local Notation MX := (itm_max CNT).
Local Notation MN := (itm_min CNT MX).
Local Notation ROOT := (itm_root bits MX MN).
Hypothesis Hmx : 1 <= MX.
Hypothesis Hrj : itm_reject ty MX (it_left_check CNT) = false.

Lemma Hmx' : max lens lo codes <> 0.
Proof using All. intro H. change (MX = 0) in H. lia. Qed.

Lemma pica_complete : ty = CODES -> kraft lens lo codes 15 = 2 ^ 15.
Proof using All.
  intros Ety. pose proof (left_eq lens lo codes Hc Hl) as LE.
  change (it_left_check CNT) with (it_left_check (count lens lo codes)) in Hrj.
  rewrite LE in Hrj.
  revert Hrj. generalize MX as mm. generalize (kraft lens lo codes 15) as kk.
  intros kk mm Hrj. unfold itm_reject in Hrj.
  destruct (Z.ltb_spec (2 ^ 15) kk); [discriminate|].
  rewrite Ety in Hrj. cbn [codetype_eqb orb andb] in Hrj.
  destruct (Z.ltb_spec 0 (2 ^ 15 - kk)); [discriminate | lia].
Qed.

Lemma pica_init : it_not_enough ty (itm_used ROOT) = false ->
  PIcA ty lens lo codes nx bits (itm_st0 MN nx ROOT CNT tbl0 (itm_work lens lo codes (itm_offs CNT) wk0)).
Proof using All.
  intros Hne Ety. pose proof (N_range lens lo codes Hc Hl) as NR.
  pose proof (HtyC19 ty lens lo codes bits HtyC' Ety) as C19.
  pose proof (CN lens lo codes Hc Hl Hmx) as N1.
  exists 0. split; [lia|].
  assert (HU : itm_used ROOT = 2 ^ ROOT).
  { exact (used_eq lens lo codes bits Hc Hl Hb Hmx'). }
  rewrite HU in Hne.
  exact (IS0' ty lens lo codes tbl0 nx bits wk0 Hc Hl Hb ltac:(rewrite Hwl; lia) Hmx' Hne).
Qed.

Lemma pica_step : forall st st', PIcA ty lens lo codes nx bits st ->
  it_step (itm_ctx ty lens lo nx ROOT MX) st = ItCont st' ->
  PIcA ty lens lo codes nx bits st'.
Proof using All.
  intros st st' HP Hs Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty lens lo codes bits HtyC' Ety) as C19.
  change (it_step (itm_ctx ty lens lo nx (itm_root bits (max lens lo codes) (min lens lo codes)) (max lens lo codes)) st
          = ItCont st') in Hs.
  rewrite (ctx_eq ty lens lo codes nx bits Hc Hl Hb Hmx') in Hs.
  pose proof (trip ty lens lo codes Hc Hl Hmx (pica_complete Ety) ROOT (Hroot lens lo codes bits Hc Hl Hb Hmx') nx
                (fun _ => C19) j st Hj HIS) as TP.
  unfold trip_post in TP.
  match type of TP with context [it_step ?c st] => assert (Hs2 : it_step c st = ItCont st') by exact Hs; rewrite Hs2 in TP end.
  destruct TP as (HjN & _ & HIS' & _).
  exists (j + 1). split; [lia | exact HIS'].
Qed.

Lemma pica_w : forall st, PIcA ty lens lo codes nx bits st -> ty = CODES ->
  arr_get (t_work st) (t_sym st) < it_match ty.
Proof using All.
  intros st HP Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty lens lo codes bits HtyC' Ety) as C19.
  assert (E20 : it_match ty = 20) by (rewrite Ety; reflexivity).
  destruct HIS as (Hsym & _ & _ & _ & _ & Hw & _).
  rewrite Hsym, (Hw j Hj), E20. pose proof (LWr lens lo codes Hc j Hj). lia.
Qed.

(** the forms It6a_22 calls: max / min / root as the walk has them (find_max_rec .., a literal 1), up to equality *)
Lemma pica_init_eq : forall mx mn, mx = MX -> mn = MN ->
  it_not_enough ty (itm_used (itm_root bits mx mn)) = false ->
  PIcA ty lens lo codes nx bits
    (itm_st0 mn nx (itm_root bits mx mn) CNT tbl0 (itm_work lens lo codes (itm_offs CNT) wk0)).
Proof using All. intros mx mn -> ->. exact pica_init. Qed.

Lemma pica_step_eq : forall mx mn, mx = MX -> mn = MN -> forall st st', PIcA ty lens lo codes nx bits st ->
  it_step (itm_ctx ty lens lo nx (itm_root bits mx mn) mx) st = ItCont st' ->
  PIcA ty lens lo codes nx bits st'.
Proof using All. intros mx mn -> ->. exact pica_step. Qed.
End PI.

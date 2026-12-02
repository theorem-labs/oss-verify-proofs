(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 5 of 5: the row (ledger
   DEQ_deflateSetDictionary). deq_setdict_core over DEQs plus ds1's shape (SDS); deq_setdict_ok in ZdLiftU's form for
   the state-writing rows (the twin's shape from srep_def0, moved to ds1 through DREL), plus one premise: the
   dictionary's elements are bytes (the call reads them from memory).
   r14b (          ,             's                ): [0 <= ds_insert ds <= ds_strstart ds] (DeflateInv's di_ins;
   fill_window inserts from strstart - insert, and below 0 the twins' windows may differ) is now srep_def's dsk_inv's
   23rd conjunct, so it is read from the twin's dsk_inv (by position) and moved to ds1 through DREL; it is no longer a
   premise of the row.
   The tail is split into lemmas over opaque states: next to the twins' terms in one proof, the kernel's check of the
   final conversions does not end. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3 ZdDeqDictU4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzDictU2.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sdg_eqs : forall s t, sdg t = sdg s ->
  ds_level t = ds_level s /\ ds_matches t = ds_matches s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s
  /\ ds_pending t = ds_pending s /\ ds_pending_out t = ds_pending_out s.
Proof. intros s t E. unfold sdg in E. injection E; intros. repeat split; assumption. Qed.

(** ** r16 (GZE, DEQs' 8th conjunct): setdict keeps status and gzindex, on each state alone *)
Definition sgz (s : deflate_state) := (ds_status s, ds_gzindex s).

Lemma read_buf_sgz : forall s d n, sgz (fst (read_buf s d n)) = sgz s.
Proof.
  intros s d n. unfold read_buf. cbv zeta. destruct (Z.eqb _ 0); [reflexivity|]. destruct d; reflexivity.
Qed.
Lemma fwi_sgz : forall f s str, sgz (fill_window_insert f s str) = sgz s.
Proof.
  induction f as [|f IH]; intros s str; cbn [fill_window_insert]; [reflexivity|].
  destruct (negb _); [| reflexivity]. cbv zeta. destruct (Z.ltb _ _); [reflexivity|]. rewrite IH. reflexivity.
Qed.
Lemma fwb_sgz : forall s ws, sgz (fst (fill_window_body s ws)) = sgz s.
Proof.
  intros s ws. unfold fill_window_body. cbv zeta.
  match goal with |- context [if Z.leb ?a ?b then _ else _] => destruct (Z.leb a b) end; cbn beta iota;
  match goal with |- context [if Z.eqb (cs_avail_in (ds_strm ?t)) 0 then _ else _] =>
    assert (Et : sgz t = sgz s)
      by (unfold slide_hash; cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity);
    destruct (Z.eqb (cs_avail_in (ds_strm t)) 0) end;
    cbn [fst]; [exact Et | | exact Et |];
  match goal with |- context [read_buf ?a ?b ?c] =>
    pose proof (read_buf_sgz a b c) as Er; destruct (read_buf a b c) as [s1 n1] end; cbn [fst] in Er |- *;
  (destruct (Z.leb _ _); [rewrite fwi_sgz|]); unfold sgz in *; cbn [ds_status ds_gzindex set_ins_h set_lookahead] in *; congruence.
Qed.
Lemma fwl_sgz : forall f s ws, sgz (fill_window_loop f s ws) = sgz s.
Proof.
  induction f as [|f IH]; intros s ws; cbn [fill_window_loop]; [reflexivity|].
  pose proof (fwb_sgz s ws) as E. destruct (fill_window_body s ws) as [s1 b]. cbn [fst] in E.
  destruct b; [exact E|]. destruct (_ && _); [rewrite IH|]; exact E.
Qed.
Lemma fill_window_sgz : forall s, sgz (fill_window s) = sgz s.
Proof.
  intros s. unfold fill_window, fill_window_high. cbv zeta. rewrite <- (fwl_sgz 263 s (ds_w_size s)).
  set (t := fill_window_loop 263 s (ds_w_size s)).
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma sdi_sgz : forall f s str n, sgz (fst (setdict_inner f s str n)) = sgz s.
Proof.
  induction f as [|f IH]; intros s str n; cbn [setdict_inner]; [reflexivity|]. cbv zeta.
  destruct (negb _); [rewrite IH|]; reflexivity.
Qed.
Lemma sdo_sgz : forall f s, sgz (setdict_outer f s) = sgz s.
Proof.
  induction f as [|f IH]; intros s; cbn [setdict_outer]; [reflexivity|].
  destruct (Z.leb _ _); [| reflexivity]. cbv zeta.
  match goal with |- context [setdict_inner ?f' ?a ?b ?c] =>
    pose proof (sdi_sgz f' a b c) as E; destruct (setdict_inner f' a b c) as [s1 str1] end; cbn [fst] in E |- *.
  rewrite IH, fill_window_sgz. unfold sgz in *.
  cbn [ds_status ds_gzindex set_strstart set_lookahead set_head set_prev set_ins_h] in *. exact E.
Qed.
(** the whole call *)
Lemma setdict_sgz : forall ds zc dict, sgz (fst (deflateSetDictionary_m ds zc dict)) = sgz ds.
Proof.
  intros ds zc dict. rewrite sdm_eq. cbv zeta.
  destruct (deflateStateCheck _); [reflexivity|]. destruct (_ || _); [reflexivity|].
  rewrite sd_mainp_eq. cbn [fst].
  set (c := sd_cut (sd_pre (set_strm ds (cstrm_of_call zc)) (ds_wrap (set_strm ds (cstrm_of_call zc))) dict)
                   (ds_wrap (set_strm ds (cstrm_of_call zc))) dict).
  assert (Ec : sgz (fst c) = sgz ds).
  { subst c. unfold sd_cut, sd_pre. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst]; unfold clear_hash; reflexivity. }
  unfold sd_fin2, sd_fin1. cbv zeta.
  transitivity (sgz (setdict_outer (Z.to_nat (zlength (snd c) + 2)) (fill_window (sd_load (fst c) (snd c))))); [reflexivity|].
  rewrite sdo_sgz, fill_window_sgz. exact Ec.
Qed.

(** ** DEQs of [set_wrap (set_strm u st) wrap] pairs, conjunct by conjunct. Kept as separate lemmas over generic states:
    stated inside one proof next to the twins' terms, the kernel's check of these conversions does not end. *)
Lemma fin_ret : forall u1 u2 st wrap,
  zret_of_cs (ds_strm (set_wrap (set_strm u1 st) wrap)) Z_OK = zret_of_cs (ds_strm (set_wrap (set_strm u2 st) wrap)) Z_OK.
Proof.
  intros u1 u2 st wrap.
  change (ds_strm (set_wrap (set_strm u1 st) wrap)) with st.
  change (ds_strm (set_wrap (set_strm u2 st) wrap)) with st.
  reflexivity.
Qed.

Lemma fin_drel : forall u1 u2 st wrap, DRELx u1 u2 -> (ds_level u1 <> 0 -> HCB 0 u1 u2) ->
  DREL (set_wrap (set_strm u1 st) wrap) (set_wrap (set_strm u2 st) wrap).
Proof.
  intros u1 u2 st wrap DX HC. apply DRELh_of_x; [apply DRELx_set_wrap, DRELx_set_strm; exact DX |].
  intros N. exact (HC N).
Qed.

Lemma fin_hz : forall u1 u2 st wrap,
  (ds_level u1 = 0 -> 0 <= ds_matches u1 < 2 -> HCB (ds_matches u1 * ds_w_size u1) u1 u2) ->
  HZ (set_wrap (set_strm u1 st) wrap) (set_wrap (set_strm u2 st) wrap).
Proof. intros u1 u2 st wrap HC L0 M. exact (HC L0 M). Qed.

Lemma fin_rest : forall u1 st wrap,
  (ds_pending u1 = 0 -> ds_pending_out u1 = 0) -> ds_block_start u1 <= ds_strstart u1 -> 0 <= ds_lookahead u1 ->
  dcells u1 -> ds_strstart u1 <= ds_high_water u1 ->
  let t := set_wrap (set_strm u1 st) wrap in
  (ds_pending t = 0 -> ds_pending_out t = 0) /\ ds_block_start t <= ds_strstart t /\ 0 <= ds_lookahead t
  /\ dcells t /\ ds_strstart t <= ds_high_water t.
Proof. intros u1 st wrap A1 A2 A3 A4 A5 t. exact (conj A1 (conj A2 (conj A3 (conj A4 A5)))). Qed.

(** r16: DEQs without its GZE conjunct, which the row takes from setdict_sgz on each state alone *)
Definition DEQs7 (s1 s2 : deflate_state) : Prop :=
  DREL s1 s2 /\ HZ s1 s2 /\ (ds_pending s1 = 0 -> ds_pending_out s1 = 0)
  /\ ds_block_start s1 <= ds_strstart s1 /\ 0 <= ds_lookahead s1 /\ dcells s1 /\ ds_strstart s1 <= ds_high_water s1.
(** zlib 1.4 (                 , the HZ restatement): DEQs' second conjunct is the pair ZdHzNewU.HZ14, which the row
    takes from ZdHzDictU2.setdict_hz14. DEQs7 above keeps the OLD HZ (sd_final / sd_after_cut carry it; they stay as
    they are); DEQs6 = DEQs without its second and last conjuncts, and sd_final6 / sd_after_cut6 are the same walks
    with no level-0 hash clause to carry. (DEQs_of7 / DEQs7_of related DEQs7 to the old DEQs and have no form
    now.) *)
Definition DEQs6 (s1 s2 : deflate_state) : Prop :=
  DREL s1 s2 /\ (ds_pending s1 = 0 -> ds_pending_out s1 = 0)
  /\ ds_block_start s1 <= ds_strstart s1 /\ 0 <= ds_lookahead s1 /\ dcells s1 /\ ds_strstart s1 <= ds_high_water s1.
Lemma DEQs_of6 : forall s1 s2, DEQs6 s1 s2 -> HZ14 s1 s2 -> deq_gze s1 s2 -> DEQs s1 s2.
Proof.
  intros s1 s2 (A & C & D & E & F & G) B H. exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G H))))))).
Qed.
Lemma DEQs6_of : forall s1 s2, DEQs s1 s2 -> DEQs6 s1 s2.
Proof. intros s1 s2 (A & _ & C & D & E & F & G & _). exact (conj A (conj C (conj D (conj E (conj F G))))). Qed.
Lemma DEQs6_of7 : forall s1 s2, DEQs7 s1 s2 -> DEQs6 s1 s2.
Proof. intros s1 s2 (A & _ & C & D & E & F & G). exact (conj A (conj C (conj D (conj E (conj F G))))). Qed.

(** ** the last setters and DEQs of the result, over opaque loop results o1 o2 *)
Lemma sd_final : forall (Q : Prop) B ws hs ds1 o1 o2 sv wrap,
  DRELx o1 o2 -> (Q -> HCB B o1 o2) -> SDI ws hs o1 -> ds_strstart o1 + ds_lookahead o1 <= ds_high_water o1 -> 0 <= B ->
  sdg o1 = sdg ds1 -> ds_w_size ds1 = ws -> (ds_pending ds1 = 0 -> ds_pending_out ds1 = 0) ->
  (ds_level ds1 <> 0 -> Q /\ B = 0) ->
  (ds_level ds1 = 0 -> 0 <= ds_matches ds1 < 2 -> Q /\ B = ds_matches ds1 * ws) ->
  zret_of_cs (ds_strm (sd_fin2 (sd_fin1 o1) sv wrap)) Z_OK = zret_of_cs (ds_strm (sd_fin2 (sd_fin1 o2) sv wrap)) Z_OK
  /\ DEQs7 (sd_fin2 (sd_fin1 o1) sv wrap) (sd_fin2 (sd_fin1 o2) sv wrap).
Proof.
  intros Q B ws hs ds1 o1 o2 sv wrap DXo HCo SDo SHo B0 SGo Hws PZ LQ HQ.
  destruct (sd_fin1_rel Q B ws hs o1 o2 DXo HCo SDo SHo B0) as (DX1 & HC1 & SH1 & BS1 & L1 & DC1 & SG1).
  cbv zeta in DX1, HC1, SH1, BS1, L1, DC1, SG1.
  assert (SGall : sdg (sd_fin1 o1) = sdg ds1) by (rewrite SG1; exact SGo).
  destruct (sdg_eqs _ _ SGall) as (G1 & G2 & G3 & G4 & G5 & G6).
  set (u1 := sd_fin1 o1) in *. set (u2 := sd_fin1 o2) in *. clearbody u1 u2.
  destruct (DRELx_eqs _ _ DX1) as (_ & _ & _ & _ & Es & _).
  unfold sd_fin2. cbv zeta. rewrite Es.
  set (st := cset_input (cset_next_in (cset_avail_in (ds_strm u1) (cs_avail_in sv)) (cs_next_in sv)) (cs_input sv)).
  clearbody st.
  split; [apply fin_ret|].
  assert (PZu : ds_pending u1 = 0 -> ds_pending_out u1 = 0) by (intros P0; rewrite G6; apply PZ; rewrite <- G5; exact P0).
  destruct (fin_rest u1 st wrap PZu BS1 ltac:(lia) DC1 SH1) as (R1 & R2 & R3 & R4 & R5).
  unfold DEQs7. refine (conj _ (conj _ (conj R1 (conj R2 (conj R3 (conj R4 R5)))))).
  - apply fin_drel; [exact DX1|].
    intros N. rewrite G1 in N. destruct (LQ N) as [q EB].
    pose proof (HC1 q) as X. rewrite EB in X. exact X.
  - apply fin_hz.
    intros L0 M. rewrite G1 in L0. rewrite G2 in M.
    destruct (HQ L0 M) as [q EB].
    rewrite G2, G3, Hws, <- EB. exact (HC1 q).
Qed.

(** ** from the dictionary's cut to the result *)
Lemma sd_after_cut : forall (Q : Prop) B ws hs ds1 k1 k2 d wrap,
  DRELx k1 k2 -> (Q -> HCB B k1 k2) -> SDS ws hs k1 -> ds_lookahead k1 = 0 -> ds_strstart k1 <= ds_high_water k1 ->
  0 <= B <= ws -> sdg k1 = sdg ds1 -> ds_w_size ds1 = ws -> (ds_pending ds1 = 0 -> ds_pending_out ds1 = 0) ->
  (ds_level ds1 <> 0 -> Q /\ B = 0) ->
  (ds_level ds1 = 0 -> 0 <= ds_matches ds1 < 2 -> Q /\ B = ds_matches ds1 * ws) ->
  (forall x, In x d -> 0 <= x < 256) ->
  let r1 := sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))) (ds_strm k1) wrap in
  let r2 := sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))) (ds_strm k2) wrap in
  zret_of_cs (ds_strm r1) Z_OK = zret_of_cs (ds_strm r2) Z_OK /\ DEQs7 r1 r2.
Proof.
  intros Q B ws hs ds1 k1 k2 d wrap DX HC SD L0 SH B0 SG Hws PZ LQ HQ DB r1 r2. subst r1 r2.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & _ & Es & _). rewrite Es.
  destruct (sd_load_rel Q B ws hs k1 k2 d DX HC SD L0 SH DB) as (DXl & HCl & WGl & SDl & SGl).
  assert (SGl' : sdg (sd_load k1 d) = sdg ds1) by (rewrite SGl; exact SG).
  assert (LQl : ds_level (sd_load k1 d) <> 0 -> Q /\ B = 0)
    by (rewrite (proj1 (sdg_eqs _ _ SGl')); exact LQ).
  destruct (fw_rel Q B ws hs _ _ DXl HCl WGl SDl B0 LQl) as (DXf & HCf & WGf & SDf & SFf & SHf).
  assert (LQf : ds_level (fill_window (sd_load k1 d)) <> 0 -> Q /\ B = 0) by (rewrite (sdf_level _ _ SFf); exact LQl).
  destruct (sdo_rel (Z.to_nat (zlength d + 2)) Q B ws hs _ _ DXf HCf WGf SDf B0 LQf SHf)
    as (DXo & HCo & WGo & SDo & SFo & SHo).
  assert (SGo : sdg (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = sdg ds1)
    by (rewrite (sdg_of_sdf _ _ SFo), (sdg_of_sdf _ _ SFf); exact SGl').
  set (o1 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) in *.
  set (o2 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d))) in *.
  clearbody o1 o2.
  exact (sd_final Q B ws hs ds1 o1 o2 (ds_strm k1) wrap DXo HCo SDo SHo (proj1 B0) SGo Hws PZ LQ HQ).
Qed.

(** zlib 1.4 (the HZ restatement): sd_final and sd_after_cut without the level-0 hash clause: DEQs6 of the results *)
Lemma sd_final6 : forall (Q : Prop) B ws hs ds1 o1 o2 sv wrap,
  DRELx o1 o2 -> (Q -> HCB B o1 o2) -> SDI ws hs o1 -> ds_strstart o1 + ds_lookahead o1 <= ds_high_water o1 -> 0 <= B ->
  sdg o1 = sdg ds1 -> ds_w_size ds1 = ws -> (ds_pending ds1 = 0 -> ds_pending_out ds1 = 0) ->
  (ds_level ds1 <> 0 -> Q /\ B = 0) ->
  zret_of_cs (ds_strm (sd_fin2 (sd_fin1 o1) sv wrap)) Z_OK = zret_of_cs (ds_strm (sd_fin2 (sd_fin1 o2) sv wrap)) Z_OK
  /\ DEQs6 (sd_fin2 (sd_fin1 o1) sv wrap) (sd_fin2 (sd_fin1 o2) sv wrap).
Proof.
  intros Q B ws hs ds1 o1 o2 sv wrap DXo HCo SDo SHo B0 SGo Hws PZ LQ.
  destruct (sd_fin1_rel Q B ws hs o1 o2 DXo HCo SDo SHo B0) as (DX1 & HC1 & SH1 & BS1 & L1 & DC1 & SG1).
  cbv zeta in DX1, HC1, SH1, BS1, L1, DC1, SG1.
  assert (SGall : sdg (sd_fin1 o1) = sdg ds1) by (rewrite SG1; exact SGo).
  destruct (sdg_eqs _ _ SGall) as (G1 & G2 & G3 & G4 & G5 & G6).
  set (u1 := sd_fin1 o1) in *. set (u2 := sd_fin1 o2) in *. clearbody u1 u2.
  destruct (DRELx_eqs _ _ DX1) as (_ & _ & _ & _ & Es & _).
  unfold sd_fin2. cbv zeta. rewrite Es.
  set (st := cset_input (cset_next_in (cset_avail_in (ds_strm u1) (cs_avail_in sv)) (cs_next_in sv)) (cs_input sv)).
  clearbody st.
  split; [apply fin_ret|].
  assert (PZu : ds_pending u1 = 0 -> ds_pending_out u1 = 0) by (intros P0; rewrite G6; apply PZ; rewrite <- G5; exact P0).
  destruct (fin_rest u1 st wrap PZu BS1 ltac:(lia) DC1 SH1) as (R1 & R2 & R3 & R4 & R5).
  unfold DEQs6. refine (conj _ (conj R1 (conj R2 (conj R3 (conj R4 R5))))).
  apply fin_drel; [exact DX1|].
  intros N. rewrite G1 in N. destruct (LQ N) as [q EB].
  pose proof (HC1 q) as X. rewrite EB in X. exact X.
Qed.

Lemma sd_after_cut6 : forall (Q : Prop) B ws hs ds1 k1 k2 d wrap,
  DRELx k1 k2 -> (Q -> HCB B k1 k2) -> SDS ws hs k1 -> ds_lookahead k1 = 0 -> ds_strstart k1 <= ds_high_water k1 ->
  0 <= B <= ws -> sdg k1 = sdg ds1 -> ds_w_size ds1 = ws -> (ds_pending ds1 = 0 -> ds_pending_out ds1 = 0) ->
  (ds_level ds1 <> 0 -> Q /\ B = 0) ->
  (forall x, In x d -> 0 <= x < 256) ->
  let r1 := sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d)))) (ds_strm k1) wrap in
  let r2 := sd_fin2 (sd_fin1 (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d)))) (ds_strm k2) wrap in
  zret_of_cs (ds_strm r1) Z_OK = zret_of_cs (ds_strm r2) Z_OK /\ DEQs6 r1 r2.
Proof.
  intros Q B ws hs ds1 k1 k2 d wrap DX HC SD L0 SH B0 SG Hws PZ LQ DB r1 r2. subst r1 r2.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & _ & Es & _). rewrite Es.
  destruct (sd_load_rel Q B ws hs k1 k2 d DX HC SD L0 SH DB) as (DXl & HCl & WGl & SDl & SGl).
  assert (SGl' : sdg (sd_load k1 d) = sdg ds1) by (rewrite SGl; exact SG).
  assert (LQl : ds_level (sd_load k1 d) <> 0 -> Q /\ B = 0)
    by (rewrite (proj1 (sdg_eqs _ _ SGl')); exact LQ).
  destruct (fw_rel Q B ws hs _ _ DXl HCl WGl SDl B0 LQl) as (DXf & HCf & WGf & SDf & SFf & SHf).
  assert (LQf : ds_level (fill_window (sd_load k1 d)) <> 0 -> Q /\ B = 0) by (rewrite (sdf_level _ _ SFf); exact LQl).
  destruct (sdo_rel (Z.to_nat (zlength d + 2)) Q B ws hs _ _ DXf HCf WGf SDf B0 LQf SHf)
    as (DXo & HCo & WGo & SDo & SFo & SHo).
  assert (SGo : sdg (setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) = sdg ds1)
    by (rewrite (sdg_of_sdf _ _ SFo), (sdg_of_sdf _ _ SFf); exact SGl').
  set (o1 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k1 d))) in *.
  set (o2 := setdict_outer (Z.to_nat (zlength d + 2)) (fill_window (sd_load k2 d))) in *.
  clearbody o1 o2.
  exact (sd_final6 Q B ws hs ds1 o1 o2 (ds_strm k1) wrap DXo HCo SDo SHo (proj1 B0) SGo Hws PZ LQ).
Qed.

Theorem deq_setdict_core : forall ds1 ds2 zc dict ws hs, DEQs ds1 ds2 -> (ds_lookahead ds1 = 0 -> SDS ws hs ds1) ->
  (forall x, In x dict -> 0 <= x < 256) ->
  snd (deflateSetDictionary_m ds1 zc dict) = snd (deflateSetDictionary_m ds2 zc dict)
  /\ DEQs (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict ws hs DQ SD0 DB.
  (* r16: GZE of the results, from setdict_sgz on each state alone *)
  assert (GZr : deq_gze (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict))).
  { pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0).
    pose proof (setdict_sgz ds1 zc dict) as E1. pose proof (setdict_sgz ds2 zc dict) as E2. unfold sgz in E1, E2.
    injection E1 as S1 G1. injection E2 as _ G2. exact (deq_gze_keep _ _ _ _ GZ0 S1 G1 G2). }
  pose proof DQ as (DR & HZ0 & PZ & BSS & LAP & DC & SH & _).
  (* zlib 1.4 (the HZ restatement): the pair of the results, ZdHzDictU2's row; the rest as DEQs6 *)
  pose proof (ZdHzDictU2.setdict_hz14 ds1 ds2 zc dict ws hs DR HZ0 SH SD0 DB) as HZr.
  enough (G : snd (deflateSetDictionary_m ds1 zc dict) = snd (deflateSetDictionary_m ds2 zc dict)
              /\ DEQs6 (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)))
    by (destruct G as [G1 G2]; split; [exact G1 | exact (DEQs_of6 _ _ G2 HZr GZr)]).
  clear GZr HZr.
  rewrite !sdm_eq. cbv zeta.
  set (cs := cstrm_of_call zc).
  assert (DX : DREL (set_strm ds1 cs) (set_strm ds2 cs)) by (apply set_strm_relh; exact DR).
  rewrite (deflateStateCheck_rel _ _ _ DX).
  destruct (deflateStateCheck (set_strm ds1 cs)) eqn:Ck.
  { cbn [fst snd]. split; [reflexivity|]. apply DEQs6_of. apply (DEQs_by ds1 ds2 _ _ DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity. }
  pose proof (DRELx_of _ _ _ DX) as DXx.
  destruct (DRELx_eqs _ _ DXx) as (_ & El & _).
  destruct (DRELx_eqs2 _ _ DXx) as (Ew & Es & _).
  rewrite El, Ew, Es. clear El Ew Es.
  destruct (_ || _) eqn:RF.
  { cbn [fst snd]. split; [reflexivity|]. apply DEQs6_of. apply (DEQs_by ds1 ds2 _ _ DQ DX); try reflexivity.
    pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); reflexivity. }
  apply orb_false_iff in RF. destruct RF as [_ RF]. apply negb_false_iff, Z.eqb_eq in RF.
  (* r15: the shape, on this success path (lookahead = 0 by setdict's own check) *)
  pose proof (SD0 RF) as SD.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9]. pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  set (x1 := set_strm ds1 cs) in *. set (x2 := set_strm ds2 cs) in *.
  set (wrap := ds_wrap x1).
  (* the hash clause the old rows carry here: DRELh's own, at a level <> 0 (offset 0) *)
  set (Q := (ds_level ds1 <> 0) : Prop).
  assert (B0 : 0 <= 0 <= ws) by lia.
  assert (LQ : ds_level ds1 <> 0 -> Q /\ 0 = 0) by (intros N; split; [exact N | reflexivity]).
  assert (HC0 : Q -> HCB 0 x1 x2) by (intros N; exact (HCB_of_DRELh 0 x1 x2 DX N)).
  assert (SDx : SDS ws hs x1) by (apply (SDS_by ws hs ds1); [exact SD | reflexivity]).
  (* the pieces *)
  destruct (sd_pre_rel Q 0 ws hs x1 x2 wrap dict DXx HC0 SDx) as (DXp & HCp & SDp & SGp & Lp & Sp & Hp).
  cbv zeta in DXp, HCp, SDp, SGp, Lp, Sp, Hp.
  set (p1 := sd_pre x1 wrap dict) in *. set (p2 := sd_pre x2 wrap dict) in *.
  destruct (sd_cut_rel Q 0 ws hs p1 p2 wrap dict DXp HCp SDp ltac:(rewrite Lp; exact RF) ltac:(rewrite Sp, Hp; exact SH))
    as (Ec & DXc & HCc & SDc & SGc & Lc & SHc & INc).
  cbv zeta in Ec, DXc, HCc, SDc, SGc, Lc, SHc, INc.
  assert (SGk : sdg (fst (sd_cut p1 wrap dict)) = sdg ds1) by (rewrite SGc, SGp; reflexivity).
  rewrite !sd_mainp_eq. fold p1 p2. rewrite Ec. cbn [fst snd].
  exact (sd_after_cut6 Q 0 ws hs ds1 _ _ _ wrap DXc HCc SDc Lc SHc B0 SGk Hws PZ LQ (fun x H => DB x (INc x H))).
Qed.

(** ** the row in ZdLiftU's form *)

(** ds1's shape from the twin's (srep_def0's dsizesU / dsk_inv), moved through DREL; the cell ranges from DEQs *)
Lemma sds_twin : forall ds1 ds2, DEQs ds1 ds2 -> ZdRepU.dsizesU ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) ->
  ds_lookahead ds1 = 0 -> SDS (ds_w_size ds1) (ds_hash_size ds1) ds1.
Proof.
  intros ds1 ds2 DQ SZ (S & p & IV) L0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _).
  destruct SZ as (Wb & Hb & Ws & Wm & Hs & Hm & _ & _ & Wsz & Wl & Pl & Hl & _ & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & Ins2).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & _) & _).
  assert (E1 : ds_w_size ds1 = 2 ^ ds_w_bits ds2) by congruence.
  assert (E2 : ds_hash_size ds1 = 2 ^ ds_hash_bits ds2) by congruence.
  constructor.
  - constructor; try reflexivity; try congruence.
    + exists (ds_w_bits ds2). split; [lia | exact E1].
    + lia.
  - lia.
  - congruence.
  - congruence.
  - lia.
  - lia.
  - assert (ds_strstart ds2 <= ds_window_size ds2) by exact Sl. lia.   (* r15: lookahead = 0 here *)
  - assert (0 <= ds_insert ds2 <= ds_strstart ds2) by exact Ins2. lia.
  - assert (0 <= ds_high_water ds2 <= ds_window_size ds2) by exact Hw. lia.
  - exact DC.
Qed.

Theorem deq_setdict_ok : forall ds1 ds2 zc dict,
  (forall x, In x dict -> 0 <= x < 256) ->
  ZdRepU.dsizesU ds2 -> tree_lens ds2 -> (exists S p, ZdRepU.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateSetDictionary_m ds1 zc dict) = snd (deflateSetDictionary_m ds2 zc dict)
  /\ DEQs (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict DB SZ TL IV DQ.
  exact (deq_setdict_core ds1 ds2 zc dict _ _ DQ (sds_twin ds1 ds2 DQ SZ IV) DB).
Qed.

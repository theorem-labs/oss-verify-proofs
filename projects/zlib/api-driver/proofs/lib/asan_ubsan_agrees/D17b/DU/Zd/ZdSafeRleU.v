(*              (Part D, the deflate top, step 2 F0b,           ): deflate_rle's machine-safety predicate
   DeflRle6u_M.rle_safe6u FB6 (DeflInst6x's RLS6x, beside DWF) from efl's run invariant DRUN 3 0 true: the Z_RLE twin
   of ZdSafeHuffU.huff_safe6u_of_drun. The proof follows efl's DeflInvRle (rtrip_run / rbody_run / rloop_run), with
   D6U's per-iteration predicates (rstep_ok / rrest_ok) in place of efl's reference ones. The distance tally's DRUN
   (rtally_drun) is efl's rtally_run's own construction, exposed for the buffer-full flush; the tail is huff's
   (ZdSafeHuffU.htail6_of). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom LmatchModel FillWinModel SendModel DeflFastModel DeflRleModel TreesTab
  DeflateInv DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw DeflInvFast DeflInvMain FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvRle.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_Bridge_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflRle6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeHuffU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section RB.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Variable flush : Z.
Hypothesis Hflush : 0 <= flush <= 5.
Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

Lemma rscan_r : forall s1, rscan (set_match_length s1 0) = r_scan_st s1.
Proof. intros s1. unfold rscan. exact (r_scan_eq s1). Qed.

(** the distance tally's run invariant: efl's DeflInvRle.rtally_run, up to its D6 *)
Lemma rtally_drun : forall s2, DRUN 3 0 true s2 -> MIN_MATCH <= ds_match_length s2 -> ds_match_length s2 <= ds_lookahead s2 ->
  ~ lz_strat s2 -> DRUN (if ds_sym_next s2 + 3 =? ds_sym_end s2 then 0 else 3) 0 true (rdist_st s2).
Proof.
  intros s2 D Hml Hmll NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  pose proof (dcfg_sizes s2 C) as (Sw & Sh & Sl & Shl).
  pose proof (di_str _ _ _ _ I) as Istr. pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_ml _ _ _ _ I) as Iml. pose proof (di_ma _ _ _ _ I) as Ima.
  pose proof (dc_ai _ _ _ _ CL) as AI0.
  assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MIN_MATCH = 3) by reflexivity. assert (KXM : MAX_MATCH = 258) by reflexivity.
  pose proof (dinv_tally_dist 0 true s2 C I Slz P0 Sst 1 (ds_match_length s2 - MIN_MATCH) ltac:(lia) ltac:(lia)) as TD.
  pose proof (dcfg_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH) C) as C3.
  destruct (tr_tally_dist s2 1 (ds_match_length s2 - MIN_MATCH)) as [s3 bflush] eqn:ET. cbn [fst snd] in *.
  destruct TD as (I3 & (syms & D0 & D3) & Hb & P1 & P2 & P3 & K3).
  pose proof (kp_sn_fields _ _ _ K3) as SF. destruct SF.
  pose proof (di_syms _ _ _ _ I) as (sy0 & Dy0 & COV0). rewrite (dsyms_unique _ _ _ Dy0 D0) in COV0. specialize (COV0 Slz).
  assert (ZC : zcovS (syms ++ [(1, ds_match_length s2 - MIN_MATCH)]) = zcovS syms + ds_match_length s2) by (rewrite zcovS_app1; cbn [Z.eqb]; lia).
  assert (Hrm : 0 <= (if bflush then 0 else 3)) by (destruct bflush; lia).
  assert (I6 : dinvR (if bflush then 0 else 3) 0 true
                 (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
  { apply (dinv_set_match_length _ 0 true true); dsr; [| lia | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | intros _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B))].
    apply (dinv_set_strstart _ 0 true 0); dsr; rewrite ?sn_strstart, ?sn_w_size, ?sn_block_start, ?sn_match_available, ?sn_level, ?sn_strategy; try lia.
    - apply dinv_set_lookahead; [exact I3 | lia | rewrite sn_strstart, sn_w_size; lia | rewrite sn_level; intros _ _ B; exfalso; exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)) | rewrite sn_wrap; intros W; exfalso; lia | rewrite sn_level; intros L0; exfalso; exact (Slz L0) | rewrite sn_lookahead; lia].
    - intros _. eexists. split; [eapply dsyms_keep; [exact D3 | dsr; reflexivity ..]|]. rewrite ZC. lia.
    - intros _ _ B. exfalso. exact (NLZ ltac:(unfold lz_strat; rewrite <- sn_strategy; exact B)). }
  assert (C6 : dcfg (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
  { apply dcfg_set_match_length, dcfg_set_strstart, dcfg_set_lookahead. exact C3. }
  assert (D6 : DRUN (if bflush then 0 else 3) 0 true (set_match_length (set_strstart (set_lookahead s3 (ds_lookahead s2 - ds_match_length s2)) (ds_strstart s2 + ds_match_length s2)) 0)).
  { eapply drun_relift; [exact D | exact I6 | exact C6 | dsr; assumption ..]. }
  rewrite rdist0_eq in ET. injection ET as E3 Eb. subst s3 bflush.
  (* the projection lemmas, not conversion: a conversion check walks rdist0's table lookups (DeflRle6u_M's note) *)
  rewrite set3_comm in D6. unfold rdist_st. exact D6.
Qed.

(** after the fill: rrest_ok at a state with lookahead > 0 and the scan's window in range *)
Lemma rrest6_of : forall s1, DRUN 3 0 true s1 -> 1 <= ds_lookahead s1 -> ds_strstart s1 + MAX_MATCH < 2 * ws ->
  ~ lz_strat s1 -> rrest_ok FB6 ws s1.
Proof.
  intros s1 D Hlook Hstr NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  pose proof (di_look _ _ _ _ I) as Ilook.
  destruct (DeflInvRle.rscan_shape s1 ltac:(lia)) as (v & E & Hv & Hvl & Hvs). rewrite rscan_r in E.
  assert (I2 : dinvR 3 0 true (set_match_length s1 v)).
  { apply (dinv_set_match_length 3 0 true true s1 v I); [exact Hv | intros _ _ B; exfalso; exact (NLZ B) | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
  assert (C2 : dcfg (set_match_length s1 v)) by (apply dcfg_set_match_length; exact C).
  assert (D2 : DRUN 3 0 true (set_match_length s1 v))
    by exact (drun_lzf ws hs PBL ILEN OCAP tot0 _ _ _ _ _ _ _ _ D I2 C2 ltac:(constructor; dsr; reflexivity)).
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (cf_wl _ C) as WL. pose proof (cf_symend _ C) as SE.
  pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB. pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  assert (LB15 : 1 <= ds_lit_bufsize s1 <= 2^15).
  { rewrite LB. pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits s1 - 1) ltac:(lia) ltac:(lia)).
    split; [lia| apply Z.pow_le_mono_r; lia]. }
  pose proof (di_str _ _ _ _ I) as STR. pose proof (di_sl _ _ _ _ I) as SL.
  unfold rrest_ok. split; [exact STR|]. split; [exact Hlook|]. split; [lia|]. split; [intros _ _; exact Hstr|].
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros j Hj; apply (ct_win _ CT); lia|].
  split; [intros i Hi; apply (ct_lfc _ CT); destruct (cf_tl _ C) as (L1 & _); rewrite L1; exact Hi|].
  split; [intros i Hi; apply (ct_dfc _ CT); destruct (cf_tl _ C) as (_ & _ & L3 & _); rewrite L3; exact Hi|].
  cbv zeta. rewrite E. intros Efull.
  change (ds_sym_next (set_match_length s1 v)) with (ds_sym_next s1) in Efull.
  change (ds_sym_end (set_match_length s1 v)) with (ds_sym_end s1) in Efull.
  destruct (Z.leb_spec MIN_MATCH (ds_match_length (set_match_length s1 v))) as [M|M].
  - pose proof (rtally_drun (set_match_length s1 v) D2 M ltac:(dsr; dsr in M; lia) ltac:(unfold lz_strat; dsr; exact NLZ)) as DT.
    change (ds_sym_next (set_match_length s1 v)) with (ds_sym_next s1) in DT.
    change (ds_sym_end (set_match_length s1 v)) with (ds_sym_end s1) in DT.
    rewrite (proj2 (Z.eqb_eq _ _) Efull) in DT.
    exact (DeflSlow6_Bridge_free.flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 0 0 true _ 0 ltac:(lia) DT (or_introl eq_refl)).
  - destruct (lit_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 0 true (set_match_length s1 v) ltac:(lia) D2
                ltac:(dsr; exact Hlook) ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
    assert (EL : lit_core (set_match_length s1 v)
                 = (rlit_st (set_match_length s1 v),
                    ds_sym_next (set_match_length s1 v) + 3 =? ds_sym_end (set_match_length s1 v))).
    { rewrite <- rlit_body_eq. unfold lit_core.
      destruct (tr_tally_lit _ _) as [s b]. reflexivity. }
    rewrite EL in LP. destruct LP as (D' & _ & _ & _ & _).
    change (ds_sym_next (set_match_length s1 v)) with (ds_sym_next s1) in D'.
    change (ds_sym_end (set_match_length s1 v)) with (ds_sym_end s1) in D'.
    rewrite (proj2 (Z.eqb_eq _ _) Efull) in D'.
    exact (DeflSlow6_Bridge_free.flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 0 0 true _ 0 ltac:(lia) D' (or_introl eq_refl)).
Qed.

(** one iteration's safety: the fill (when lookahead <= MAX_MATCH) and the scan + tally *)
Lemma rstep6_of : forall s, DRUN 3 0 true s -> ~ lz_strat s -> rstep_ok FB6 ws hs s flush.
Proof.
  intros s D NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL0. pose proof (di_str _ _ _ _ I) as STR0.
  pose proof (cf_wrap _ C) as WR.
  assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KXM : MAX_MATCH = 258) by reflexivity.
  unfold rstep_ok. split; [lia|].
  split.
  { intros _. split; [exact (dwin_fw_wf 3 true ws hs ILEN s (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D))|].
    split; [unfold rb_wrap; lia| exact (ZdSafeHuffU.bsi_of ws hs PBL ILEN OCAP tot0 3 0 true s ltac:(lia) D)]. }
  unfold r_fill.
  destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH) as [Hl|Hl].
  - pose proof (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) as W.
    destruct (fw_run 3 true ws hs ILEN s W ltac:(lia)) as (W1 & Z1 & L1 & CONS & EX & ST1 & BS1 & MS1 & NI1 & NB1).
    pose proof (dwin_drun ws hs PBL ILEN OCAP tot0 3 true s (fill_window s) D W1 Z1) as D1.
    pose proof D1 as [[C1 I1 _ Ews1 _ _ _ _ _ _] _ _].
    pose proof (di_look _ _ _ _ I1) as L1'. pose proof (di_sl _ _ _ _ I1) as SL1. pose proof (di_str _ _ _ _ I1) as STR1.
    assert (NLZ1 : ~ lz_strat (fill_window s)) by (unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact NLZ).
    destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? 0)) eqn:B1; cbn [fst snd].
    { split; [lia|]. split; [lia|]. intros X; discriminate X. }
    destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [fst snd].
    { split; [lia|]. split; [lia|]. intros X; discriminate X. }
    split; [lia|]. split; [lia|]. intros _.
    apply rrest6_of; [exact D1 | lia | | exact NLZ1].
    (* the scan's window: efl's rtrip_run discharges this premise of rbody_run from the fill's facts *)
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. lia.
  - cbn [fst snd]. split; [lia|]. split; [lia|]. intros _.
    apply rrest6_of; [exact D | lia | lia | exact NLZ].
Qed.

(** the loop, by fuel, as efl's rloop_run *)
Lemma rloop6_of : forall n s, DRUN 3 0 true s -> ~ lz_strat s -> DeflInvFast.lzm s < Z.of_nat n ->
  rloop_ok FB6 ws hs n s flush
  /\ let '(s', r) := deflate_rle_loop n s flush in
     match r with None => DRUN 3 0 true s' /\ ds_lookahead s' = 0 | Some _ => True end.
Proof.
  induction n as [|n IH]; intros s D NLZ HM.
  { exfalso. unfold DeflInvFast.lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
  rewrite rloop_ok_S, rloop_step.
  pose proof (rstep6_of s D NLZ) as SOK.
  destruct (DeflInvRle.rtrip_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D NLZ) as [_ TP].
  rewrite r_body_eq in TP.
  destruct (r_body s flush) as [s1 o]. cbn [fst snd]. destruct TP as [[EL ES] TP].
  destruct o as [| |bs].
  - destruct TP as [D1 M1].
    destruct (IH s1 D1 ltac:(unfold lz_strat; rewrite ES; exact NLZ) ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as [LOK LP].
    split; [split; [exact SOK | exact LOK]| exact LP].
  - split; [split; [exact SOK | exact Logic.I]|]. destruct TP as (D1 & L1 & _). split; [exact D1 | exact L1].
  - split; [split; [exact SOK | exact Logic.I]| exact Logic.I].
Qed.

(** RLS6x's second half *)
Theorem rle_safe6u_of_drun : forall s, DRUN 3 0 true s -> ds_strategy s = Z_RLE -> ds_w_size s = ws ->
  ds_hash_size s = hs -> rle_safe6u FB6 s flush.
Proof.
  intros s D Hsg Ews Ehs. unfold rle_safe6u. rewrite Ews, Ehs.
  assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hsg; intros [_ A]; exact (A eq_refl)).
  pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
  destruct (rloop6_of (lz_fuel s) s D NLZ) as [LOK LP].
  { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
  split; [exact LOK|].
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 r].
  destruct r as [bs|]; [exact Logic.I|]. destruct LP as (D1 & L1).
  exact (ZdSafeHuffU.htail6_of ws hs PBL ILEN OCAP tot0 HPBL flush s1 D1 L1).
Qed.
End RB.

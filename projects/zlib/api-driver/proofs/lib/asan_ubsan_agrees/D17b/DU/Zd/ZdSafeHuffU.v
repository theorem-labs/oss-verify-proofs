(*              (Part D, the deflate top, step 2 F0b,           ): deflate_huff's machine-safety predicate
   DeflHuff6u_M.huff_safe6u FB6 (DeflInst6x's HUS6x, beside DWF) from efl's run invariant DRUN 3 0 true: the
   HUFFMAN_ONLY twin of DeflInst6u.slow_safe6u_of_drun. The proof follows efl's DeflInvHuff.hloop_run / htrip_run /
   hlit_run, with D6U's per-iteration predicates (hstep_ok / hlit_ok / htail_ok) in place of efl's reference ones; the
   loop's continuation states and the tail's state carry DRUN by efl's own lemmas. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep FillWinModel DeflFastModel DeflateInv DeflInvStep DeflInvFbo DeflInvFw DeflInvFast
  DeflInvMain FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvHuff.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_Bridge_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Section HB.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Variable flush : Z.
Hypothesis Hflush : 0 <= flush <= 5.
Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

(** the literal step's safety at a state with lookahead > 0 *)
Lemma hlit6_of : forall s, DRUN 3 0 true s -> 1 <= ds_lookahead s -> ~ lz_strat s -> hlit_ok FB6 ws s.
Proof.
  intros s D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  assert (I0 : dinvR 3 0 true (set_match_length s 0)).
  { apply (dinv_set_match_length 3 0 true true s 0 I); [unfold MAX_MATCH; lia | intros _ _ _; unfold MIN_MATCH; lia | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
  assert (C0 : dcfg (set_match_length s 0)) by (apply dcfg_set_match_length; exact C).
  assert (D0 : DRUN 3 0 true (set_match_length s 0))
    by exact (drun_lzf ws hs PBL ILEN OCAP tot0 _ _ _ _ _ _ _ _ D I0 C0 ltac:(constructor; dsr; reflexivity)).
  destruct (lit_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 0 true (set_match_length s 0) ltac:(lia) D0
              ltac:(dsr; exact Hlook) ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
  assert (EL : lit_core (set_match_length s 0) = (hlit_st s, ds_sym_next s + 3 =? ds_sym_end s)).
  { unfold lit_core. change (ds_window (set_match_length s 0)) with (ds_window s).
    change (ds_strstart (set_match_length s 0)) with (ds_strstart s). rewrite hlit0_eq. reflexivity. }
  rewrite EL in LP. destruct LP as (D' & _ & _ & _ & _).
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (cf_wl _ C) as WL. pose proof (cf_symend _ C) as SE.
  pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB. pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  assert (LB15 : 1 <= ds_lit_bufsize s <= 2^15).
  { rewrite LB. pose proof (Z.pow_pos_nonneg 2 (ds_hash_bits s - 1) ltac:(lia) ltac:(lia)).
    split; [lia| apply Z.pow_le_mono_r; lia]. }
  pose proof (di_str _ _ _ _ I) as STR. pose proof (di_sl _ _ _ _ I) as SL.
  unfold hlit_ok. split; [exact STR|]. split; [exact Hlook|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [lia|].
  split; [intros j Hj; apply (ct_win _ CT); lia|].
  split; [intros i Hi; apply (ct_lfc _ CT); destruct (cf_tl _ C) as (L1 & _); rewrite L1; exact Hi|].
  intros Efull. rewrite (proj2 (Z.eqb_eq _ _) Efull) in D'.
  exact (DeflSlow6_Bridge_free.flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 0 0 true (hlit_st s) 0 ltac:(lia) D'
           (or_introl eq_refl)).
Qed.

(** block_start's room, from the run invariant (DeflInst6u's BSI_of_drun) *)
Lemma bsi_of : forall rm hb fz s, 0 <= rm -> DRUN rm hb fz s -> BSI s.
Proof. intros rm hb fz s Hrm D. exact (DeflInst6u.BSI_of_drun ws hs PBL ILEN OCAP tot0 rm hb fz s Hrm D). Qed.

(** one iteration's safety: the fill (when lookahead is 0) and the literal step *)
Lemma hstep6_of : forall s, DRUN 3 0 true s -> ~ lz_strat s -> hstep_ok FB6 ws hs s flush.
Proof.
  intros s D NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL0. pose proof (di_str _ _ _ _ I) as STR0.
  pose proof (cf_wrap _ C) as WR.
  unfold hstep_ok. split; [lia|].
  split.
  { intros _. split; [exact (dwin_fw_wf 3 true ws hs ILEN s (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D))|].
    split; [unfold rb_wrap; lia| exact (bsi_of 3 0 true s ltac:(lia) D)]. }
  destruct (Z.eqb_spec (ds_lookahead s) 0) as [Hl|Hl].
  - rewrite (h_fill_z s flush Hl). cbn [fst snd].
    pose proof (drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) as W.
    destruct (fw_run 3 true ws hs ILEN s W ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia))
      as (W1 & Z1 & _).
    pose proof (dwin_drun ws hs PBL ILEN OCAP tot0 3 true s (fill_window s) D W1 Z1) as D1.
    pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
    pose proof (di_look _ _ _ _ I1) as L1. pose proof (di_sl _ _ _ _ I1) as SL1. pose proof (di_str _ _ _ _ I1) as STR1.
    assert (WS1 : ds_w_size (fill_window s) = ws) by (pose proof D1 as [[_ _ _ E _ _ _ _ _ _] _ _]; exact E).
    split; [lia|].
    destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; [intros X; discriminate X|].
    intros _. apply hlit6_of; [exact D1 | lia |].
    unfold lz_strat. rewrite (fw_strategy _ _ Z1). exact NLZ.
  - rewrite (h_fill_nz s flush Hl). cbn [fst snd]. split; [lia|]. intros _. apply hlit6_of; [exact D | lia | exact NLZ].
Qed.

(** the loop, by fuel, as efl's hloop_run *)
Lemma hloop6_of : forall n s, DRUN 3 0 true s -> ~ lz_strat s -> DeflInvFast.lzm s < Z.of_nat n ->
  hloop_ok FB6 ws hs n s flush
  /\ let '(s', r) := deflate_huff_loop n s flush in
     ds_level s' = ds_level s /\ ds_strategy s' = ds_strategy s
     /\ match r with None => DRUN 3 0 true s' /\ ds_lookahead s' = 0 /\ flush <> Z_NO_FLUSH | Some _ => True end.
Proof.
  induction n as [|n IH]; intros s D NLZ HM.
  { exfalso. unfold DeflInvFast.lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
  rewrite hloop_ok_S, hloop_step.
  pose proof (hstep6_of s D NLZ) as SOK.
  destruct (DeflInvHuff.htrip_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D NLZ) as [_ TP].
  rewrite h_body_eq in TP.
  destruct (h_body s flush) as [s1 o]. cbn [fst snd]. destruct TP as [[EL ES] TP].
  destruct o as [| |bs].
  - destruct TP as [D1 M1].
    destruct (IH s1 D1 ltac:(unfold lz_strat; rewrite ES; exact NLZ) ltac:(rewrite Nat2Z.inj_succ in HM; lia)) as [LOK LP].
    split; [split; [exact SOK | exact LOK]|].
    destruct (deflate_huff_loop n s1 flush) as [s' r]. destruct LP as (EL' & ES' & LP).
    split; [congruence|]. split; [congruence| exact LP].
  - split; [split; [exact SOK | exact Logic.I]|]. split; [exact EL|]. split; [exact ES| exact TP].
  - split; [split; [exact SOK | exact Logic.I]|]. split; [exact EL|]. split; [exact ES| exact Logic.I].
Qed.

(** the tail after the loop's break: insert := 0, then the last block's flush *)
Lemma htail6_of : forall s, DRUN 3 0 true s -> ds_lookahead s = 0 -> htail_ok FB6 s flush.
Proof.
  intros s D Hl. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
  pose proof (di_str _ _ _ _ I) as STR. pose proof (di_sl _ _ _ _ I) as SL.
  assert (I2 : dinvR 3 0 true (set_insert s 0)) by (apply dinv_set_insert; [exact I | lia]).
  assert (C2 : dcfg (set_insert s 0)) by (apply dcfg_set_insert; exact C).
  assert (D2 : DRUN 3 0 true (set_insert s 0))
    by exact (drun_lzf ws hs PBL ILEN OCAP tot0 _ _ _ _ _ _ _ _ D I2 C2 ltac:(constructor; dsr; reflexivity)).
  pose proof (bsi_of 3 0 true s ltac:(lia) D) as B. unfold BSI in B.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  pose proof (di_room _ _ _ _ I) as RM. pose proof (cf_symend _ C) as SE. pose proof (cf_lbs _ C) as LB.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_wsize _ C) as WSZ. pose proof (cf_wbits _ C) as WB.
  assert (LB15 : ds_lit_bufsize s <= 2^15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  assert (WS15 : ds_w_size s <= 2^15) by (rewrite WSZ; apply Z.pow_le_mono_r; lia).
  unfold htail_ok. cbv zeta. dsr.
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros _; exact (DeflSlow6_Bridge_free.flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 3 0 true (set_insert s 0) 1
                             ltac:(lia) D2 (or_intror eq_refl))|].
  intros _ _. exact (DeflSlow6_Bridge_free.flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 3 0 true (set_insert s 0) 0
                       ltac:(lia) D2 (or_introl eq_refl)).
Qed.

(** HUS6x's second half *)
Theorem huff_safe6u_of_drun : forall s, DRUN 3 0 true s -> ds_strategy s = Z_HUFFMAN_ONLY -> ds_w_size s = ws ->
  ds_hash_size s = hs -> huff_safe6u FB6 s flush.
Proof.
  intros s D Hsg Ews Ehs. unfold huff_safe6u. rewrite Ews, Ehs.
  assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hsg; intros [A _]; exact (A eq_refl)).
  pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
  destruct (hloop6_of (lz_fuel s) s D NLZ) as [LOK LP].
  { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
  split; [exact LOK|].
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 r]. destruct LP as (_ & _ & LP).
  destruct r as [bs|]; [exact Logic.I|]. destruct LP as (D1 & L1 & _). exact (htail6_of s1 D1 L1).
Qed.
End HB.

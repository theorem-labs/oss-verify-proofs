(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the SAFE bridge:
   [fast_safe6u FB6] from DeflInvFast's run invariant (drunR 3 0 true, levels 1-3, the lz strategies, wrap = 1), the
   fast twin of                                               Built from DeflInvFast's p1_front_run / p1_run / match_run /
   lit_run / trip_run / loop_run and DeflSlow6_Bridge's strip_inv_of_dpost / flush_ok6_of_drun / lm_ok6_of.
   Pairs are taken apart by rewriting with fst_pairB / snd_pairB (real proof terms), not by cbn: a cbn of
   fst (big, b) leaves the kernel a conversion it can take very long over (DeflFast6u_6's from_match). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel DeflFastModel DeflSlowModel
  DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom RefFlushBlk11 RefFlushPend1 RefDeflFastOk RefDeflSlowOk
  DeflateInv DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw DeflInvFast DeflInvSlow DeflInvSlow2 DeflInvMain DeflInvWk FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free DeflSlow6_Bridge_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflFast6u_S. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
(*         (E16 raw deflate,           ): the bridge takes rb_wrap (wrap 0 or 1) in place of wrap 1. *)
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma fst_pairB : forall (A B : Type) (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma snd_pairB : forall (A B : Type) (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.

(* the binary's front (hash insert, then longest_match when fl_cond) is the model's p1_front *)
Lemma st_lmf_front : forall s1, st_lmf (fst (st_hash s1)) (snd (st_hash s1)) = DeflInvFast.p1_front s1.
Proof.
  intros s1. unfold st_lmf, fl_cond, st_hash, DeflInvFast.p1_front, NIL. rewrite MIN_LOOKAHEAD_eq.
  destruct (if MIN_MATCH <=? ds_lookahead s1 then insert_string s1 (ds_strstart s1) else (s1, 0)) as [s2 hh].
  rewrite fst_pairB, snd_pairB.
  destruct (negb (hh =? 0) && (wrap32 (ds_strstart s2 - hh) <=? ds_w_size s2 - 262)); [| reflexivity].
  destruct (longest_match s2 hh) as [s3 ml]. rewrite fst_pairB, snd_pairB. reflexivity.
Qed.

(* the binary's dispatch is the model's fast_disp *)
Lemma fast_disp_fdisp : forall X, DeflInvFast.fast_disp X = fdisp X.
Proof.
  intros X. unfold DeflInvFast.fast_disp, fdisp, MIN_MATCH.
  destruct (3 <=? ds_match_length X).
  - destruct (fdist_tally_eq X) as [E1 E2]. cbv zeta in E1.
    destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET. rewrite fst_pairB in E1. rewrite snd_pairB in E2. subst b. rewrite E1.
    unfold fmatch_st, ins_cond, fins_st. cbv zeta.
    destruct ((ds_match_length (fdist_st X) <=? ds_max_lazy_match (fdist_st X)) && (3 <=? ds_lookahead (fdist_st X)));
      [reflexivity | rewrite fml0_eq; reflexivity].
  - pose proof (flit_tally_eq X) as E. cbv zeta in E |- *. rewrite E. reflexivity.
Qed.

Lemma lit_core_disp : forall X, ds_match_length X < MIN_MATCH -> DeflFastModel.lit_core X = DeflInvFast.fast_disp X.
Proof.
  intros X H. unfold DeflFastModel.lit_core, DeflInvFast.fast_disp. rewrite (proj2 (Z.leb_gt _ _) H).
  destruct (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X))) as [s1 b]. reflexivity.
Qed.

Section TRIPF.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.
  Let KML : MIN_LOOKAHEAD = 262 := eq_refl.
  Let KMM : MIN_MATCH = 3 := eq_refl.

  Local Notation flush_ok := (flush_ok6 FB6).

  (* (DeflInst6u.BSI_of_drun, restated to keep the import cone small) *)
  Lemma BSI_of_drunF : forall rm hb fz s, 0 <= rm -> DRUN rm hb fz s -> BSI s.
  Proof.
    intros rm hb fz s Hrm D. pose proof D as [P _ _].
    pose proof (drun_span _ _ _ _ _ _ _ _ _ s Hrm P) as (SP & STR & _).
    unfold BSI. clear -SP STR. lia.
  Qed.

  (* the dispatch at X: the match / literal facts and the flush of a full sym_buf *)
  Lemma fdisp_ok_of : forall X, DRUN 3 1 false X -> 1 <= ds_lookahead X -> ds_strstart X + 262 <= 2 * ds_w_size X ->
    (MIN_MATCH <= ds_match_length X ->
       1 <= ds_strstart X - ds_match_start X <= ds_w_size X - MIN_LOOKAHEAD /\ ds_match_length X <= ds_lookahead X) ->
    (MIN_LOOKAHEAD <= ds_lookahead X \/ ds_strstart X + ds_lookahead X <= 2 * ds_w_size X - 2) ->
    1 <= ds_level X <= 3 -> lz_strat X ->
    fdisp_ok FB6 ws X.
  Proof.
    intros X D Hlook Hstr Hval G Hlv Hst. pose proof D as [P _ _]. pose proof P as [C I CL Ews Ehs Epbl _ _ _ _].
    pose proof (dcfg_sizes X C) as (Sw & Sh & Sl & Shl). pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_str _ _ _ _ I) as Istr.
    unfold fdisp_ok. split; [exact (strip_inv_of_dpost 3 1 false ws hs PBL ILEN OCAP tot0 X ltac:(lia) P)|].
    split; [rewrite <- Ews; lia|]. split; [rewrite <- Ews; exact Hstr|].
    split.
    { intros Hm. destruct (Hval ltac:(rewrite KMM; exact Hm)) as [V1 V2]. rewrite KML in V1. split; [exact V2|].
      unfold fdist_D. rewrite Z.mod_small by lia. lia. }
    intros Hsn. rewrite <- fast_disp_fdisp.
    assert (Eb : snd (DeflInvFast.fast_disp X) = true).
    { rewrite fast_disp_fdisp. unfold fdisp. rewrite snd_pairB. apply Z.eqb_eq. exact Hsn. }
    destruct (Z.leb_spec MIN_MATCH (ds_match_length X)) as [Hm|Hm].
    - destruct (Hval Hm) as [V1 V2].
      destruct (match_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL X D Hm V1 V2 G Hlv Hst) as [_ POST].
      revert POST Eb. destruct (DeflInvFast.fast_disp X) as [s' b]. rewrite fst_pairB, snd_pairB. intros POST Eb. subst b.
      destruct POST as (D' & _).
      exact (flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 0 0 true s' 0 ltac:(lia) D' (or_introl eq_refl)).
    - assert (Hml : ds_match_length X < MIN_MATCH) by lia.
      destruct (lit_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL 1 false X ltac:(lia) D Hlook
                  ltac:(intros _; split; [exact Hlv | exact Hml])) as [_ POST].
      rewrite (lit_core_disp X Hml) in POST.
      revert POST Eb. destruct (DeflInvFast.fast_disp X) as [s' b]. rewrite fst_pairB, snd_pairB. intros POST Eb. subst b.
      destruct POST as (D' & _).
      exact (flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 0 0 true s' 0 ltac:(lia) D' (or_introl eq_refl)).
  Qed.

  (* after the fill: INSERT_STRING, longest_match when it runs (lm_ok6), then the dispatch *)
  Lemma fhash_ok_of : forall s1, DRUN 3 0 true s1 -> 1 <= ds_lookahead s1 -> ds_strstart s1 + 262 <= 2 * ds_w_size s1 ->
    (MIN_LOOKAHEAD <= ds_lookahead s1 \/ ds_strstart s1 + ds_lookahead s1 <= 2 * ds_w_size s1 - 2) ->
    1 <= ds_level s1 <= 3 -> lz_strat s1 -> fhash_ok FB6 ws s1.
  Proof.
    intros s1 D1 Hlook Hstr G Hlv Hst. pose proof D1 as [P1 _ _]. pose proof P1 as [C I CL Ews Ehs Epbl _ _ _ _].
    pose proof (dcfg_sizes s1 C) as (Sw & Sh & Sl & Shl). pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_str _ _ _ _ I) as Istr.
    unfold fhash_ok. split; [exact (strip_inv_of_dpost 3 0 true ws hs PBL ILEN OCAP tot0 s1 ltac:(lia) P1)|].
    split; [rewrite <- Ews; lia|]. split; [rewrite <- Ews; exact Hstr|].
    pose proof (p1_front_run ws hs PBL ILEN OCAP tot0 s1 D1 Hlook ltac:(rewrite KML; exact Hstr) Hlv Hst) as FR. cbv zeta in FR.
    destruct FR as (D4 & LF4 & EL4 & ES4 & EW4 & EM4 & V4).
    split.
    - (* longest_match's precondition: p1_run's p1_ok, and lzw of the result from D4 *)
      intros CND.
      destruct (p1_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush (DeflInvFast.lzm s1) s1 D1 Hlook
                  ltac:(rewrite KML; exact Hstr) G Hlv Hst (Z.le_refl _)) as [P1OK _].
      unfold p1_ok in P1OK. destruct P1OK as (_ & _ & P2).
      pose proof D4 as [[C4 I4 _ _ _ _ _ _ _ _] _ _].
      pose proof (dinv_lzw 3 1 false _ ltac:(lia) C4 I4) as LZ4. unfold DeflInvFast.p1_front in LZ4.
      assert (H2 : let '(s2, hh) := (if MIN_MATCH <=? ds_lookahead s1 then insert_string s1 (ds_strstart s1) else (s1, NIL)) in
                   dcfg s2 /\ 0 <= hh < 65536).
      { destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1)) as [L3|L3]; [| split; [exact C | unfold NIL; lia]].
        pose proof (dinv_insert_string 3 true s1 C I L3) as INS. pose proof (dcfg_insert_string s1 (ds_strstart s1) C) as C2.
        destruct (insert_string s1 (ds_strstart s1)) as [s2 hh]. rewrite fst_pairB in C2. destruct INS as (_ & Hhh & _). split; [exact C2 | exact Hhh]. }
      revert CND P2 LZ4 H2. unfold st_hash.
      destruct (if MIN_MATCH <=? ds_lookahead s1 then insert_string s1 (ds_strstart s1) else (s1, NIL)) as [s2 hh].
      rewrite fst_pairB, snd_pairB. intros CND P2 LZ4 [C2 Hhh].
      destruct P2 as [LZ2 BR]. unfold fl_cond in CND. unfold NIL in BR, LZ4. rewrite KML in BR, LZ4. rewrite CND in BR, LZ4.
      destruct BR as [PRE _].
      apply (lm_ok6_of ws hs PBL ILEN OCAP tot0 s2 hh C2 LZ2 PRE Hhh).
      destruct (longest_match s2 hh) as [s4 ml]. exact LZ4.
    - rewrite st_lmf_front.
      apply fdisp_ok_of;
        [ exact D4 | rewrite EL4; exact Hlook | rewrite ES4, EW4; exact Hstr | exact V4 | rewrite EL4, ES4, EW4; exact G
        | rewrite (zf_level _ _ LF4); exact Hlv | unfold lz_strat; rewrite (zf_strategy _ _ LF4); exact Hst ].
  Qed.

  (* one loop step's fill, then the front *)
  Lemma fstep_ok_of : forall s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s -> rb_wrap (ds_wrap s) ->
    fstep_ok FB6 ws hs s flush.
  Proof.
    intros s D Hlv Hst Hw. pose proof D as [P _ _]. pose proof P as [C I CL Ews Ehs Epbl _ _ _ _].
    pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl). pose proof (di_sl _ _ _ _ I) as Isl. pose proof (di_str _ _ _ _ I) as Istr.
    pose proof (di_look _ _ _ _ I) as Ilk.
    unfold fstep_ok. split; [rewrite <- Ews; lia|].
    split.
    { intros Hl. split; [exact (dwin_fw_wf _ _ _ _ _ _ (drun_dwin _ _ _ _ _ _ _ _ _ D))|].
      split; [exact Hw | exact (BSI_of_drunF 3 0 true s ltac:(lia) D)]. }
    destruct (Z.ltb_spec (ds_lookahead s) 262) as [Hl|Hl].
    - rewrite (st_fill_lo s flush Hl). rewrite fst_pairB, snd_pairB.
      pose proof (drun_dwin _ _ _ _ _ _ _ _ _ D) as W.
      destruct (fw_run _ _ _ _ _ _ W ltac:(rewrite KML; exact Hl)) as (W1 & Z1 & L1 & CONS & EX & ST1 & _).
      pose proof (dwin_drun _ _ _ _ _ _ _ _ _ _ D W1 Z1) as D1. pose proof D1 as [[C1 I1 _ Ews1 _ _ _ _ _ _] _ _].
      pose proof (di_sl _ _ _ _ I1) as Isl1. pose proof (di_str _ _ _ _ I1) as Istr1. pose proof (di_look _ _ _ _ I1) as Ilk1.
      split; [rewrite <- Ews1; lia|].
      unfold fill_out, Z_NO_FLUSH.
      destruct (Z.ltb_spec (ds_lookahead (fill_window s)) 262) as [Hl1|Hl1]; destruct (Z.eqb_spec flush 0) as [F0|F0]; cbn [andb];
        [intros X; discriminate X | ..];
        destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; intros X; try discriminate X;
        (apply fhash_ok_of; [exact D1 | lia | rewrite Ews1; rewrite KML in ST1; lia | rewrite KML in ST1 |- *; rewrite Ews1; lia
                            | rewrite (fw_level _ _ Z1); exact Hlv | unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact Hst]).
    - rewrite (st_fill_hi s flush Hl). rewrite fst_pairB, snd_pairB. split; [rewrite <- Ews; lia|]. intros _.
      apply fhash_ok_of; [exact D | lia | lia | left; rewrite KML; exact Hl | exact Hlv | exact Hst].
  Qed.

  (* the loop, by fuel *)
  Lemma floop_ok_of : forall n s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s -> rb_wrap (ds_wrap s) ->
    DeflInvFast.lzm s < Z.of_nat n -> floop_ok FB6 ws hs n s flush.
  Proof.
    induction n as [|n IH]; intros s D Hlv Hst Hw HM.
    - exfalso. pose proof D as [[C I CL _ _ _ _ _ _ _] _ _]. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      unfold DeflInvFast.lzm in HM. cbn [Z.of_nat] in HM. lia.
    - rewrite floop_ok_S. split; [exact (fstep_ok_of s D Hlv Hst Hw)|].
      rewrite <- f_body_eq. pose proof (wk_deflate_fast_body s flush) as WK. unfold wk in WK.
      destruct (trip_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush s D Hlv Hst) as [_ PQ].
      revert WK PQ. destruct (deflate_fast_body s flush) as [s' o]. rewrite fst_pairB, snd_pairB. intros WK PQ.
      unfold DeflInvFast.LZPOST in PQ.
      destruct PQ as [[EL ES] PQ]. destruct o; [| exact Logic.I | exact Logic.I].
      destruct PQ as [D' M']. apply IH; [exact D' | rewrite EL; exact Hlv | unfold lz_strat; rewrite ES; exact Hst | rewrite WK; exact Hw | lia].
  Qed.

  (* the tail: insert := min(strstart, 2), then the last flush *)
  Lemma ftail_ok_of : forall s, DRUN 3 0 true s -> ds_lookahead s = 0 -> ftail_ok FB6 s flush.
  Proof.
    intros s D Hlook. pose proof D as [P _ _]. pose proof P as [C I CL Ews Ehs Epbl _ _ _ _].
    pose proof (drun_span 3 0 true _ _ _ _ _ _ s ltac:(lia) P) as (SP & STR & _).
    pose proof (dinv_lzw 3 0 true s ltac:(lia) C I) as LZ. pose proof (lz_sn _ LZ) as SN. rewrite (cf_symend _ C) in SN.
    pose proof (dcfg_sizes s C) as (Sw & _ & Sl & _).
    unfold ftail_ok. split; [lia|]. split; [lia|]. split; [lia|].
    assert (DT : DRUN 3 0 true (tail_st s)).
    { unfold tail_st. pose proof (di_str _ _ _ _ I) as Istr.
      set (v := if ds_strstart s <? MIN_MATCH - 1 then ds_strstart s else MIN_MATCH - 1).
      assert (Hv : 0 <= v <= ds_strstart s) by (subst v; rewrite KMM; destruct (Z.ltb_spec (ds_strstart s) (3 - 1)); lia).
      exact (drun_lzf ws hs PBL ILEN OCAP tot0 _ _ _ _ _ _ _ _ D (dinv_set_insert _ _ _ _ _ I Hv) (dcfg_set_insert _ _ C) ltac:(constructor; reflexivity)). }
    split; [intros _; exact (flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 3 0 true _ 1 ltac:(lia) DT (or_intror eq_refl))|].
    intros _ _. exact (flush_ok6_of_drun ws hs PBL ILEN OCAP tot0 HPBL 3 0 true _ 0 ltac:(lia) DT (or_introl eq_refl)).
  Qed.

  (* THE BRIDGE: deflate_fast's lz contract SAFE holds at every state the run invariant allows *)
  Theorem fast_safe6u_of_drun : forall s, DRUN 3 0 true s -> 1 <= ds_level s <= 3 -> lz_strat s -> rb_wrap (ds_wrap s) ->
    ds_w_size s = ws -> ds_hash_size s = hs ->
    fast_safe6u FB6 s flush.
  Proof.
    intros s D Hlv Hst Hw Ews Ehs. pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    unfold fast_safe6u. rewrite Ews, Ehs.
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
    split; [exact (floop_ok_of (lz_fuel s) s D Hlv Hst Hw HM)|].
    destruct (loop_run ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL flush (lz_fuel s) s D Hlv Hst HM) as [_ LP].
    revert LP. destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 r]. rewrite fst_pairB, snd_pairB. intros LP.
    destruct r as [bs|]; [exact Logic.I|].
    destruct LP as (_ & _ & D1 & L1 & _).
    exact (ftail_ok_of s1 D1 L1).
  Qed.
End TRIPF.
End FXG.

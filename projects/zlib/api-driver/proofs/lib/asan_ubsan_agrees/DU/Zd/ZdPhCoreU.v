(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 6): the whole
   call. [PK s] = the three facts carried from call to call at a level <> 0: ZdPhFwU.PH3 (the hash chains with the
   three bounds), the lead's DeflPendFwPost.FWQ (the insert loop has run to its end), and matches = 0.
   - the compress function (fast / slow / rle / huff): ZdPhFastU, ZdPhSlowU, ZdPhRleU, ZdPhMzU, from the drained BUSY
     state DeflInvCore's front invariants give (dcore_drun);
   - the blocks' epilogue: set_status, set_last_flush, tr_align, tr_stored_block, flush_pending keep every field PK
     reads; Z_FULL_FLUSH's CLEAR_HASH leaves an all-zero head, where PH3 holds with the EMPTY set of positions
     (with lookahead = 0 the three stores strstart := 0, block_start := 0, insert := 0 follow: still the empty set);
   - the front and the tail keep ZdDeqDeflateU.wproj, which holds every field PK reads;
   - a header record: the blocks run on the record-free copy (set_gzhead t 0, ZdDeflInvG11U.bb_gz0).
   The walk of the call follows             's DU/Zd/ZdCpCoreU (core_cp0 / core_cpG), read only.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFbo DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDeflateU ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG10U
  ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdPhFwU ZdPhFastU ZdPhSlowU ZdPhRleU ZdPhMzU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** the three facts, and what keeps them *)

Definition PK (s : deflate_state) : Prop := PH3 s /\ FWQ s /\ ds_matches s = 0.

Lemma PK_keep : forall s t, fq t = fq s -> ds_matches t = ds_matches s -> PK s -> PK t.
Proof.
  intros s t F M (P & Q & Z). split; [exact (PH3_fq _ _ F P) | split; [exact (FWQ_fq _ _ F Q) | rewrite M; exact Z]].
Qed.

Lemma PK_lf : forall t (b : bool), PK t -> PK (if b then set_last_flush t (-1) else t).
Proof. intros t [] K; [exact (PK_keep t _ eq_refl eq_refl K) | exact K]. Qed.

Lemma PK_st : forall t v, PK t -> PK (set_status t v).
Proof. intros t v K. exact (PK_keep t _ eq_refl eq_refl K). Qed.

(** the record-free copy *)
Lemma gz0_fields : forall t,
  fq (set_gzhead t 0) = fq t /\ ds_matches (set_gzhead t 0) = ds_matches t
  /\ ds_pending (set_gzhead t 0) = ds_pending t /\ ds_pending_out (set_gzhead t 0) = ds_pending_out t
  /\ ds_status (set_gzhead t 0) = ds_status t /\ ds_level (set_gzhead t 0) = ds_level t.
Proof. intros []; repeat split; reflexivity. Qed.

Lemma PK_gz : forall t, PK t <-> PK (set_gzhead t 0).
Proof.
  intros t. destruct (gz0_fields t) as (F & M & _). split; intros K.
  - exact (PK_keep t _ F M K).
  - exact (PK_keep _ t (eq_sym F) (eq_sym M) K).
Qed.

(** the front's and the tail's frame *)
Lemma PK_wp : forall s t, ZdDeqDeflateU.wproj t = ZdDeqDeflateU.wproj s -> PK s -> PK t /\ ds_level t = ds_level s.
Proof.
  intros s t E ((Ins & H) & Q & M). unfold ZdDeqDeflateU.wproj in E.
  injection E as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins.
  split; [| exact Wlv]. split; [| split].
  - exists Ins. unfold KH, KX in *. rewrite Wws, Whead, Wprev, Whs, Wss, Wins, Wlk. exact H.
  - unfold FWQ, FWQ0 in *. rewrite Wlk, Wins. exact Q.
  - rewrite Wma. exact M.
Qed.

Lemma wk_f1 : forall s f a c, f1_spec s f = Some (a, c) -> ZdDeqDeflateU.wproj a = ZdDeqDeflateU.wproj s.
Proof.
  intros s f a c. unfold f1_spec, err_return.
  destruct (deflateStateCheck s || (Z_BLOCK <? f) || (f <? 0)); [intros F; injection F as <- <-; reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH));
    [intros F; injection F as <- <-; apply ZdDeqDeflateU.wp_strm|].
  destruct (cs_avail_out (ds_strm s) =? 0);
    [intros F; injection F as <- <-; apply ZdDeqDeflateU.wp_strm | intros F; discriminate F].
Qed.

Lemma wk_f3 : forall s, ZdDeqDeflateU.wproj (fst (f3_spec s)) = ZdDeqDeflateU.wproj s.
Proof.
  intros s. unfold f3_spec. cbv zeta.
  set (s0 := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
  assert (E0 : ZdDeqDeflateU.wproj s0 = ZdDeqDeflateU.wproj s)
    by (unfold s0; destruct (_ && _); [apply ZdDeqDeflateU.wp_status | reflexivity]).
  clearbody s0.
  destruct (ds_status s0 =? INIT_STATE).
  - pose proof (ZdDeqDeflateU.wk_zlib s0) as Z. unfold ZdDeqDeflateU.wkeep in Z.
    destruct (deflate_zlib_header s0) as [s1 [rc|]]; cbn [fst] in Z |- *; [congruence|].
    destruct (ds_status s1 =? GZIP_STATE); [| cbn [fst]; congruence].
    pose proof (ZdDeqDeflateU.wk_gzip0 s1) as G. unfold ZdDeqDeflateU.wkeep in G. congruence.
  - cbv beta iota. destruct (ds_status s0 =? GZIP_STATE); [| cbn [fst]; congruence].
    pose proof (ZdDeqDeflateU.wk_gzip0 s0) as G. unfold ZdDeqDeflateU.wkeep in G. congruence.
Qed.

(* ===================================================================== *)
(** ** the blocks' epilogue *)

Lemma clear_hash_keeps : forall s,
  ds_hash_size (clear_hash s) = ds_hash_size s /\ ds_lookahead (clear_hash s) = ds_lookahead s
  /\ ds_insert (clear_hash s) = ds_insert s /\ ds_matches (clear_hash s) = ds_matches s.
Proof. intros s. destruct s. repeat split; reflexivity. Qed.

(** what a block-done return does before flush_pending *)
Definition bd_book (s : deflate_state) (flush : Z) : deflate_state :=
  if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
  else if negb (Z.eqb flush Z_BLOCK) then
    let s := tr_stored_block s None 0 0 in
    if Z.eqb flush Z_FULL_FLUSH then
      let s := clear_hash s in
      if Z.eqb (ds_lookahead s) 0 then
        let s := set_strstart s 0 in
        let s := set_block_start s 0 in
        set_insert s 0
      else s
    else s
  else s.

Lemma bd_book_k : forall s flush, arr_len (ds_head s) = ds_hash_size s -> PK s -> PK (bd_book s flush).
Proof.
  intros s flush HL K. unfold bd_book.
  destruct (flush =? Z_PARTIAL_FLUSH).
  { exact (PK_keep s _ (fq_kp _ _ (kp_tr_align s)) (kp_matches _ _ (kp_tr_align s)) K). }
  destruct (negb (flush =? Z_BLOCK)); [| exact K].
  cbv zeta.
  pose proof (kp_tr_stored_block s None 0 0) as KT.
  pose proof (PK_keep s _ (fq_kp _ _ KT) (kp_matches _ _ KT) K) as Kt.
  assert (HLt : arr_len (ds_head (tr_stored_block s None 0 0)) = ds_hash_size (tr_stored_block s None 0 0))
    by (rewrite (kp_head _ _ KT), (kp_hash_size _ _ KT); exact HL).
  (* the stored block's result as a variable *)
  (* (C) setter-chain cure, proof only (s5,           ): `remember` leaves a let whose body the kernel still
     sees; a real `generalize` here and for the cleared state below *)
  clear KT. revert Kt HLt. generalize (tr_stored_block s None 0 0). intros t Kt HLt.
  destruct (flush =? Z_FULL_FLUSH); [| exact Kt].
  destruct (clear_hash_keeps t) as (Ch & Cl & Ci & Cm).
  assert (Z0 : forall h, 0 <= h < ds_hash_size (clear_hash t) -> arr_get (ds_head (clear_hash t)) h = 0)
    by (intros h Hh; rewrite Ch in Hh; exact (DeflInvCore.clear_hash_head0 t h HLt Hh)).
  destruct Kt as (Pt & Qt & Mt).
  assert (Qc : FWQ (clear_hash t)) by (unfold FWQ, FWQ0 in *; rewrite Cl, Ci; exact Qt).
  assert (Mc : ds_matches (clear_hash t) = 0) by (rewrite Cm; exact Mt).
  (* the cleared state as a variable *)
  clear Ch Cl Ci Cm. revert Z0 Qc Mc. generalize (clear_hash t). intros c Z0 Qc Mc.
  destruct (ds_lookahead c =? 0).
  - split; [| split].
    + exists (fun _ : Z => False). unfold KH. apply KX_empty. exact Z0.
    + unfold FWQ, FWQ0. right. left. reflexivity.
    + exact Mc.
  - split; [| split; [exact Qc | exact Mc]].
    exists (fun _ : Z => False). unfold KH. apply KX_empty. exact Z0.
Qed.

(* ===================================================================== *)
(** ** the compress function, the blocks, the call *)
Section COREK.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Local Notation dc := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).
  Local Notation TS := DeflInvMain.tfb_safe_holds.
  Local Notation TR := DeflInvMain.tfb_room_holds.

  Lemma cfunc_k : forall s, 0 <= flush <= 5 -> dc s -> ds_pending s = 0 -> ds_pending_out s = 0 ->
    ds_status s = BUSY_STATE -> ds_level s <> 0 -> PK s -> PK (fst (run_compress_func s flush)).
  Proof.
    intros s HF D P0 PO0 SB LZ (P & Q & M).
    pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB LZ) as DR.
    pose proof (mz_strategies s flush LZ M) as M1.
    assert (PQ : PH3 (fst (run_compress_func s flush)) /\ FWQ (fst (run_compress_func s flush))).
    { unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) LZ).
      pose proof (cf_level _ (DeflInvCore.co_cfg _ _ _ _ _ _ _ D)) as LV.
      destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [Hh|Hh].
      { assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hh; intros [A _]; exact (A eq_refl)).
        first [ exact (huff_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush HF s DR NLZ P Q)
              | exact (huff_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s DR NLZ P Q) ]. }
      destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [Hr|Hr].
      { assert (NLZ : ~ lz_strat s) by (unfold lz_strat; rewrite Hr; intros [_ B]; exact (B eq_refl)).
        first [ exact (rle_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush HF s DR NLZ P Q)
              | exact (rle_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s DR NLZ P Q) ]. }
      assert (LZS : lz_strat s) by (split; assumption).
      destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
      - assert (LR : 1 <= ds_level s <= 3) by lia.
        first [ exact (fast_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush HF s DR LR LZS P Q)
              | exact (fast_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s DR LR LZS P Q) ].
      - assert (LR : 4 <= ds_level s) by lia.
        first [ exact (slow_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush HF s DR LR LZS P Q)
              | exact (slow_k ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s DR LR LZS P Q) ]. }
    destruct PQ as [P1 Q1]. split; [exact P1 | split; [exact Q1 | exact M1]].
  Qed.

  Lemma blocks_k : forall s, 0 <= flush <= 5 -> dc s -> ds_pending s = 0 -> ds_pending_out s = 0 ->
    ds_status s = BUSY_STATE -> ds_level s <> 0 -> PK s -> PK (fst (blocks_body s flush)).
  Proof.
    intros s HF D P0 PO0 SB LZ K.
    pose proof (cfunc_k s HF D P0 PO0 SB LZ K) as K1.
    assert (HF16 : 0 <= flush < 16) by lia.
    destruct (DeflInvCore.cfunc_inv ws hs PBL ILEN OCAP tot0 TS TR HPBL flush HF16 s (conj D (conj P0 PO0)) SB
                (proj2 HF)) as [_ CP].
    unfold blocks_body.
    destruct (run_compress_func s flush) as [s1 bs]. cbn [fst] in K1.
    destruct CP as (D1 & _).
    pose proof (cf_hl _ (DeflInvCore.co_cfg _ _ _ _ _ _ _ D1)) as HL1.
    clear D1 D K.
    destruct bs; cbn [block_state_eqb orb]; cbv zeta.
    - (* need_more *)
      cbn [fst]. apply PK_lf. exact K1.
    - (* block_done *)
      match goal with |- context [flush_pending ?x] => change x with (bd_book s1 flush) end.
      pose proof (bd_book_k s1 flush HL1 K1) as KB.
      remember (bd_book s1 flush) as xb eqn:Exb. clear Exb.
      pose proof (PK_keep xb _ (fq_flush_pending xb) (mz_flush_pending xb) KB) as KF.
      remember (flush_pending xb) as xf eqn:Exf. clear Exf.
      destruct (cs_avail_out (ds_strm xf) =? 0); cbn [fst]; [exact (PK_keep xf _ eq_refl eq_refl KF) | exact KF].
    - (* finish_started *)
      cbn [fst]. apply PK_lf. apply PK_st. exact K1.
    - (* finish_done *)
      cbn [fst]. apply PK_st. exact K1.
  Qed.

  (** gzhead 0: deflate_core *)
  Theorem core_k0 : forall s, 0 <= flush < 16 -> dc s -> ds_level s <> 0 -> PK s -> PK (fst (deflate_core s flush)).
  Proof.
    intros s HF D L0 K. rewrite deflate_core_front. unfold front_spec.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 flush HF s D) as F1.
    pose proof (fun a c E => wk_f1 s flush a c E) as P1.
    destruct (f1_spec s flush) as [[s1 rc1]|].
    { cbn [fst]. exact (proj1 (PK_wp s s1 (P1 s1 rc1 eq_refl) K)). }
    destruct F1 as (F5 & A0 & _).
    destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL flush HF s D F5 A0) as [_ P2].
    pose proof (ZdDeqDeflateU.wk_f2 s flush) as Q2.
    destruct (f2_spec s flush) as [s2 rc2 | s2 | s2]; cbn [ZdDeqDeflateU.f2_st] in Q2; cbv beta iota;
      destruct (PK_wp s s2 Q2 K) as (K2 & L2).
    - cbn [fst]. exact K2.
    - destruct P2 as (Z2 & NF2 & A2 & _).
      destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      pose proof (wk_f3 s2) as Q3.
      destruct (f3_spec s2) as [s3 [rc3|]]; cbn [fst] in Q3; cbv beta iota;
        destruct (PK_wp s2 s3 Q3 K2) as (K3 & L3).
      + cbn [fst]. exact K3.
      + destruct P3 as (Z3 & SB3 & _). unfold blocks_or_idle.
        destruct (blocks_cond s3 flush) eqn:BC; cbv beta iota.
        * destruct Z3 as (D3 & P03 & PO03).
          assert (LZ3 : ds_level s3 <> 0) by congruence.
          pose proof (blocks_k s3 (conj (proj1 HF) F5) D3 P03 PO03 SB3 LZ3 K3) as B.
          destruct (blocks_body s3 flush) as [s4 [rc4|]]; cbn [fst] in B |- *; [exact B|].
          exact (proj1 (PK_wp s4 _ (ZdDeqDeflateU.wk_tail s4 flush) B)).
        * destruct (flush =? Z_NO_FLUSH); cbn [fst]; [exact K3|].
          exact (proj1 (PK_wp s3 _ (ZdDeqDeflateU.wk_tail s3 flush) K3)).
    - destruct P2 as (Z2 & SF2 & AI2 & A2 & _). pose proof (proj1 Z2) as D2.
      pose proof (di_finlook _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D2) SF2) as [LK2 SN2].
      unfold blocks_or_idle.
      replace (blocks_cond s2 flush) with false
        by (unfold blocks_cond; rewrite AI2, LK2, SF2, !Z.eqb_refl; cbn [negb orb andb]; rewrite Bool.andb_false_r;
            reflexivity).
      cbv beta iota.
      destruct (flush =? Z_NO_FLUSH); cbn [fst]; [exact K2|].
      exact (proj1 (PK_wp s2 _ (ZdDeqDeflateU.wk_tail s2 flush) K2)).
  Qed.

  (** a header record: the blocks run on the record-free copy *)
  Theorem core_kG : forall gzh s, ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    ds_level s <> 0 -> PK s -> PK (fst (deflate_core_g gzh s flush)).
  Proof.
    intros gzh s BY Hs G W L0 K. rewrite ZdDeqEarlyU.deflate_core_g_front.
    pose proof (ZdDeflInvG10U.DIGc_front ws hs PBL ILEN OCAP tot0 HPBL gzh s flush BY Hs G W) as R.
    pose proof (ZdDeqDeflateU.wk_front gzh s flush) as QF.
    destruct (ZdDeqEarlyU.front_spec_g gzh s flush) as [a rc | t | t]; cbn [ZdDeflInvG10U.FRG] in R;
      cbn [ZdDeqDeflateU.fo_st] in QF; cbv beta iota; destruct (PK_wp s _ QF K) as (Ka & La).
    - cbn [fst]. exact Ka.
    - destruct R as ((Dt & _) & St & Pt & Pot & F5 & BC).
      assert (Ht4 : ZdDeflInvGU.hdr4 (ds_status t) = false) by (rewrite St; reflexivity).
      rewrite (ZdDeflInvG11U.hn_gz0 t Pt Ht4) in Dt.
      destruct (gz0_fields t) as (_ & _ & Gp & Gpo & Gs & Gl).
      pose proof (blocks_k (set_gzhead t 0) F5 Dt (eq_trans Gp Pt) (eq_trans Gpo Pot) (eq_trans Gs St)
                    ltac:(rewrite Gl, La; exact L0) (proj1 (PK_gz t) Ka)) as B.
      rewrite (ZdDeflInvG11U.bb_gz0 t flush BC) in B. cbn [fst] in B.
      apply PK_gz in B.
      destruct (blocks_body t flush) as [s2 [rc|]]; cbn [fst] in B |- *; [exact B|].
      exact (proj1 (PK_wp s2 _ (ZdDeqDeflateU.wk_tail s2 flush) B)).
    - exact (proj1 (PK_wp t _ (ZdDeqDeflateU.wk_tail t flush) Ka)).
  Qed.
End COREK.

(*              (Part D, FG,           item 3): BSE's stage facts, generic in the block function's SAFE (so U and P
   share them,                         ): Defl6x_G.bsafe_f CS s f Y at a block entry Y that FG's invariant reaches
   (       's ZdDeflSafeG7U.BSE: BUSY, nothing pending, and DeflInvCore's dcore on the record-free copy set_gzhead Y 0).
   - bsafe_f_ZB: at a record-free ZB state, from F0b's pieces (DeflInvCore.cfunc_inv / bd_inv, ZdSafe0bU.bd_facts /
     trl_facts; the block function's SAFE from the premise CS0, F0b's csafe_of / csafe_ofP), as dsafe6h_Y's block and
     trailer clauses at X4g;
   - bsafe_f_gz: bsafe_f reads no gzhead, given the same for CS (CSgz: the five arms' transfers and FB6's);
   - BSE_gen: the two together at the block entry. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdSafe0aU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Set Default Proof Using "All".
Section B.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Hypothesis HILEN : ILEN < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.
Variable CS : deflate_state -> Z -> Prop.
Hypothesis CS0 : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CS X f.

(** bsafe_f at a record-free block entry (dsafe6h_Y's block and trailer clauses, at Y0 in place of X4g) *)
Lemma bsafe_f_ZB : forall s Y0, PBL = ds_lit_bufsize s * 4 -> ZB ws hs PBL ILEN OCAP tot0 Y0 ->
  ds_status Y0 = BUSY_STATE -> Defl6x_G.bsafe_f CS s f Y0.
Proof.
  intros s Y0 EP ZB0 SB. pose proof ZB0 as (D0 & P0 & PO0).
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D0) as BB0. pose proof (dcore_status_range _ _ _ _ _ _ _ D0) as SR0.
  unfold Defl6x_G.bsafe_f. cbv zeta. rewrite <- EP.
  split; [exact Hf|].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  { (* the block function *)
    intros BC.
    destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f
                (ZdSafe0bU.Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB0 SB ltac:(lia)) as (_ & CP).
    rewrite (surjective_pairing (run_compress_func Y0 f)) in CP. cbv beta iota in CP.
    change (fst (run_compress_func Y0 f)) with (Defl6x_G.X5f f Y0) in CP.
    change (snd (run_compress_func Y0 f)) with (Defl6x_G.BSf f Y0) in CP.
    destruct CP as (D5 & SB5 & FL5 & R5).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D5) as BB5.
    split; [exact (CS0 _ ZB0 SB)|].
    split; [lia|].
    intros EBD. rewrite EBD in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & MA5 & NF4 & NF0).
    assert (ZB5 : ZB ws hs PBL ILEN OCAP tot0 (Defl6x_G.X5f f Y0)) by (split; [exact D5 | split; assumption]).
    destruct (bd_inv _ _ _ _ _ _ HPBL f _ ZB5 SB5 SN5 LK5 MA5) as (BOK & _).
    destruct BOK as (B1 & B2 & _ & _).
    destruct (ZdSafe0bU.bd_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ ZB5 SB5 SN5 LK5 MA5) as (FP6 & AO6).
    split; [unfold Z_FINISH, Z_NO_FLUSH in *; lia|].
    split; [intros F1; exact (B1 F1)|].
    split; [intros F1 F5; exact (B2 F1 F5)|].
    split; [exact FP6|]. split; [exact AO6|].
    intros _. rewrite LK5. lia. }
  (* the trailer *)
  intros CASE.
  assert (T7 : ZB ws hs PBL ILEN OCAP tot0 (Defl6x_G.X7f f Y0)
               /\ (f = 4 -> ds_status (Defl6x_G.X7f f Y0) = FINISH_STATE)).
  { unfold Defl6x_G.X7f. destruct CASE as [[BCf F0] | [BCt EBS]].
    - rewrite BCf. cbv beta iota. split; [exact ZB0|]. intros F4.
      exfalso. unfold blocks_cond in BCf. rewrite SB in BCf.
      replace (f =? Z_NO_FLUSH) with false in BCf by (rewrite F4; reflexivity).
      cbn [negb andb Z.eqb] in BCf. rewrite Bool.orb_true_r in BCf. discriminate BCf.
    - rewrite BCt. cbv beta iota.
      destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f
                  (ZdSafe0bU.Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB0 SB ltac:(lia)) as (_ & CP).
      rewrite (surjective_pairing (run_compress_func Y0 f)) in CP. cbv beta iota in CP.
      change (fst (run_compress_func Y0 f)) with (Defl6x_G.X5f f Y0) in CP.
      change (snd (run_compress_func Y0 f)) with (Defl6x_G.BSf f Y0) in CP.
      destruct CP as (D5 & SB5 & FL5 & R5). rewrite EBS in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & F4).
      unfold Defl6x_G.X6f. rewrite EBS.
      change (Defl6_5_free.bst_st (Defl6x_G.X5f f Y0) finish_done) with (set_status (Defl6x_G.X5f f Y0) 666).
      pose proof (sst_keeps (Defl6x_G.X5f f Y0) 666) as (Qs & Qp & Qpo & _).
      split; [| intros _; exact Qs].
      split; [apply dcore_set_status; [exact D5 | right; split; [reflexivity | split; assumption]]|].
      rewrite Qp, Qpo. split; assumption. }
  destruct T7 as ((D7 & P7 & PO7) & S7).
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D7) as BB7.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros F4 W. pose proof (S7 F4) as SF.
  destruct (ZdSafe0bU.trl_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ (conj D7 (conj P7 PO7)) SF W)
    as (FP & W8 & P8).
  split; [exact FP|]. split; [exact W8|]. split; [exact P8|]. split; [lia|].
  intros _. split; lia.
Qed.
End B.

(** ** bsafe_f reads no gzhead *)
Section Gz.
Variable g : Z.

Lemma gz_bd_stg : forall f X, bd_stg f (set_gzhead X g) = set_gzhead (bd_stg f X) g.
Proof.
  intros f X. unfold bd_stg.
  destruct (f =? 1); [apply gzsw_tr_align|]. destruct (f =? 5); [reflexivity|].
  destruct (f =? 3); [| apply gzsw_tr_stored_block].
  unfold Defl6_M_free.bd_st. cbv zeta. rewrite gzsw_tr_stored_block, gzsw_clear_hash.
  generalize (clear_hash (tr_stored_block X None 0 0)). intros Y. destruct Y; cbn.
  destruct (_ =? 0); reflexivity.
Qed.
Lemma gz_trl_stg : forall X, trl_stg (set_gzhead X g) = set_gzhead (trl_stg X) g.
Proof. intros X. destruct X. unfold trl_stg. cbn -[tb_post Defl6_6_free.trl_st]. destruct (_ =? 2); reflexivity. Qed.
Lemma gz_bst_st : forall X bs, Defl6_5_free.bst_st (set_gzhead X g) bs = set_gzhead (Defl6_5_free.bst_st X bs) g.
Proof. intros X bs. unfold Defl6_5_free.bst_st. destruct bs; destruct X; reflexivity. Qed.
Lemma gz_blocks_cond : forall X f, blocks_cond (set_gzhead X g) f = blocks_cond X f.
Proof. intros X f. destruct X; reflexivity. Qed.
Lemma gz_BINV : forall P X, BINV P (set_gzhead X g) <-> BINV P X.
Proof. intros P X. destruct X; reflexivity. Qed.
Lemma gz_fp_pre6 : forall P X, fp_pre6 P (set_gzhead X g) <-> fp_pre6 P X.
Proof.
  intros P X. unfold fp_pre6. cbv zeta. rewrite gzsw_tr_flush_bits, gz_BINV.
  generalize (tr_flush_bits X). intros X1. destruct X1; reflexivity.
Qed.

Variable CS : deflate_state -> Z -> Prop.
Variable f : Z.
Hypothesis CSgz : forall Y, CS (set_gzhead Y g) f <-> CS Y f.

Lemma bsafe_f_gz : forall s Y, Defl6x_G.bsafe_f CS s f (set_gzhead Y g) <-> Defl6x_G.bsafe_f CS s f Y.
Proof.
  intros s Y. unfold Defl6x_G.bsafe_f, Defl6x_G.G7f, Defl6x_G.X8f, Defl6x_G.X7f, Defl6x_G.X6ff, Defl6x_G.X6df,
    Defl6x_G.X6f, Defl6x_G.BSf, Defl6x_G.X5f.
  cbv zeta. rewrite gz_blocks_cond, gzsw_run_compress_func.
  (* the compressor's result generalized and the block test cased before the rewrites (       's cost trap) *)
  generalize (run_compress_func Y f). intros [X5 bs]. unfold gzP. cbn [fst snd].
  (*             speed (    ): whole passes of the same rewrites, repeated while one changes the goal (z14: 9.2 s u as
     repeat first [...], which restarts from the first lemma after every rewrite) *)
  (* g10: 5.8 s u as one sentence; now per branch: the Leibniz rewrites to a fixpoint, then the three iff (setoid)
     rewrites once, then (fallback) the old mixed passes *)
  destruct (blocks_cond Y f).
  - (* g11: 2.7 s u as one sentence: the first pass, then the remaining passes to the fixpoint *)
    rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
            ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
            ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block.
    repeat progress (rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
                     ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
                     ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block).
    rewrite ?gz_BINV, ?gz_fp_pre6, ?CSgz.
    first [ reflexivity
          | (repeat progress (rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
                     ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gz_BINV, ?gz_fp_pre6, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
                     ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block, ?CSgz); reflexivity) ].
  - (* g11: 2.7 s u as one sentence: the first pass, then the remaining passes to the fixpoint *)
    rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
            ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
            ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block.
    repeat progress (rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
                     ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
                     ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block).
    rewrite ?gz_BINV, ?gz_fp_pre6, ?CSgz.
    first [ reflexivity
          | (repeat progress (rewrite ?gzsw_ds_strm, ?gzsw_ds_lookahead, ?gzsw_ds_status, ?gzsw_ds_level, ?gzsw_ds_strategy,
                     ?gzsw_ds_pending, ?gzsw_ds_wrap, ?gz_BINV, ?gz_fp_pre6, ?gzsw_flush_pending, ?gz_trl_stg, ?gz_bd_stg,
                     ?gz_bst_st, ?gzsw_tr_align, ?gzsw_tr_stored_block, ?CSgz); reflexivity) ].
Qed.
End Gz.

(** ** BSE's stage facts at a block entry FG's invariant reaches, generic in the block SAFE *)
Theorem BSE_gen : forall (CS : deflate_state -> Z -> Prop) s f ws hs PBL ILEN OCAP tot0 Y,
  (forall Y', CS (set_gzhead Y' 0) f <-> CS Y' f) ->
  (forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CS X f) ->
  0 <= f <= 5 -> 512 <= PBL -> PBL = ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
  ds_status Y = BUSY_STATE -> ds_pending Y = 0 -> ds_pending_out Y = 0 ->
  dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0) -> Defl6x_G.bsafe_f CS s f Y.
Proof.
  intros CS s f ws hs PBL ILEN OCAP tot0 Y CSgz CS0 Hf HP EP HI HO SY PY POY D0.
  apply (proj1 (bsafe_f_gz 0 CS f CSgz s Y)).
  apply (bsafe_f_ZB ws hs PBL ILEN OCAP tot0 HP HO HI f Hf CS CS0 s (set_gzhead Y 0) EP).
  - split; [exact D0|]. split; [exact PY | exact POY].
  - exact SY.
Qed.

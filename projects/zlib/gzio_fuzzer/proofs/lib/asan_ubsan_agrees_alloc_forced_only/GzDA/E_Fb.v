(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Fb: the output-budget laws for a block flush and for the block functions' tail ([DeflateBlk.deflate_tail])

    For the four modes that buffer symbols (huff, rle, fast, slow): a flush of a block with a symbol does not raise
    [E_Pot.EG] ([EG_fboW], [EG_bflush0]); the tail raises it by at most 5, and only when it ends the stream
    ([EG_tail]: finish_started / finish_done, after which deflate_blocks sets FINISH_STATE and [Rres] drops by 5). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeFB RefDeflSafeI1 RefDeflSafeI6 RefDeflSafeL2
  RefDeflSafeLF BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the block states after which deflate_blocks sets FINISH_STATE *)
Definition efin (bs : block_state) : bool := block_state_eqb bs finish_started || block_state_eqb bs finish_done.

Lemma EG_fboW : forall c0 x last, C0OK c0 -> dwf x -> SV c0 x -> DXX x -> fb_entry x last -> ds_status x <> FINISH_STATE ->
  dmode x <> 0 -> EG (flush_block_only x last) <= EG x + (if nsym x =? 0 then 5 else 0).
Proof.
  intros c0 x last HC D V XX FE Hst Hm.
  pose proof (flush_block_only_factsW c0 x last FB_CALL_ok HC D V XX FE Hst Hm) as F. cbv zeta in F.
  destruct F as (_ & _ & _ & _ & EPF & Estr & Elook & Ebs & _ & _ & Esn & _ & _ & Enin).
  destruct (FB_CALL_ok x last FE) as [_ FP].
  exact (EG_fbo x last FE FP (sv_aout _ _ V) (fe_lbs _ _ FE) EPF Estr Ebs Elook Esn Enin).
Qed.

Lemma EG_bflush0 : forall s7 (bf : bool), (bf = true -> EG (flush_block_only s7 0) <= EG s7) ->
  EG (fst (st_bflush0 s7 bf)) <= EG s7.
Proof.
  intros s7 bf H. unfold st_bflush0. destruct bf; [| cbn [fst]; lia].
  specialize (H eq_refl). rewrite flush_block_eq'. revert H. generalize (flush_block_only s7 0). intros sf H.
  destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst]; exact H.
Qed.

(** the tail after [set_insert s v], from a state with no lookahead left (the kit's [huff_tail] and its siblings'
    entry; huff and rle insert 0, fast and slow [min strstart 2]) *)
Lemma EG_tailv : forall c0 s v fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= v <= ds_strstart s -> v <= ds_w_size s ->
  EG (fst (deflate_tail (set_insert s v) fl)) <= EG s + (if efin (snd (deflate_tail (set_insert s v) fl)) then 5 else 0).
Proof.
  intros c0 s v fl HC [[D X] V] Hp Hm Hst Hss Hws.
  set (st := set_insert s v).
  destruct (DD_set_insert s v D X ltac:(lia) ltac:(lia)) as [Dst Xst]. fold st in Dst, Xst.
  assert (Vst : SV c0 st) by (apply (SV_strm c0 s st eq_refl V)).
  assert (EGst : EG st = EG s) by reflexivity.
  assert (FBO : forall last, 0 <= last <= 1 -> EG (flush_block_only st last) <= EG st + (if nsym st =? 0 then 5 else 0)).
  { intros last Hl.
    exact (EG_fboW c0 st last HC Dst Vst (DX_DXX _ Xst) (DC_fb_entry c0 st last HC (conj (conj Dst Xst) Vst) Hp Hm Hl) Hst Hm). }
  unfold deflate_tail.
  destruct (Z.eqb_spec fl Z_FINISH) as [F|F].
  - rewrite flush_block_eq'. specialize (FBO 1 ltac:(lia)).
    assert (K : (if nsym st =? 0 then 5 else 0) <= 5) by (destruct (_ =? 0); lia).
    revert FBO. generalize (flush_block_only st 1). intros sf FBO.
    destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst snd negb Z.eqb efin block_state_eqb orb]; lia.
  - destruct (Z.eqb_spec (ds_sym_next st) 0) as [N0|N0]; cbn [negb].
    + cbn [fst snd efin block_state_eqb orb]. lia.
    + rewrite flush_block_eq'. specialize (FBO 0 ltac:(lia)).
      assert (Nn : (nsym st =? 0) = false).
      { apply Z.eqb_neq. pose proof (dx_sn _ Xst) as Esn. intros N. apply N0. rewrite Esn, N. reflexivity. }
      replace (if nsym st =? 0 then 5 else 0) with 0 in FBO by (rewrite Nn; reflexivity).
      revert FBO. generalize (flush_block_only st 0). intros sf FBO.
      destruct (cs_avail_out (ds_strm sf) =? 0); cbn [fst snd negb Z.eqb efin block_state_eqb orb]; lia.
Qed.

Lemma EG_tail : forall c0 s fl, C0OK c0 -> DC c0 s -> ds_pending s = 0 -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
  0 <= ds_strstart s -> 0 <= ds_w_size s ->
  EG (fst (tail0 s fl)) <= EG s + (if efin (snd (tail0 s fl)) then 5 else 0).
Proof. intros c0 s fl HC HD Hp Hm Hst Hss Hws. exact (EG_tailv c0 s 0 fl HC HD Hp Hm Hst ltac:(lia) ltac:(lia)). Qed.

(*         (Part D, ZI_RESET2_P,           ): the plain-build twins of DU/Zi/ZiReset2Rep's exact-part facts and of
   DU/Zi/ZiReset2Mem, over ZiRepP / IS6P / ZiReset2KitP. The model side (ir2_post, ir2_free_st, ir2_reset_model, the WDW
   and SEQ lemmas) is image-free and cited from ZiReset2Rep, not copied; the ranges the tail writes are
   ZiReset2Mem.ir2_set_W (image-free; zlib 1.4: the pair's four cells, then H_reset2U.ir_body_W), as in H_reset2P.
   - [ir2_rangesP] / [_f], [ir2_invP] / [_f], [ir2_apartP] / [_f]: ZiRepP's isk_ranges / isk_inv / isk_apart for the result;
   - [is6_set_ir2P] / [_f]: the struct's scalars after the stores, from the cells the machine leaves (H_ir2RunP). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU H_reset2U ZiReset2Rep ZiReset2Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP ZiReset2KitP.
Import ZiReset2Rep.   (* ir2_post, ir2_free_st, ir2_arr0, ir2p *)
Import ListNotations.
Open Scope Z_scope.
(*                                (      G10;              unchanged r2a texts are the group's      work):     speed only,
   SUPERSEDES r2a          (zr13: fupdWP_go 2.84 s, 2 sentences over 2.0 s): the struct's field walk is a local copy
   (fupdWP_go_c,                     ) of ZiReset2KitP.fupdWP_go that tries the written cell first, found by its address
   (cell_hyp: one syntactic match, one exact, instead of a list of 21 exacts), and runs each unchanged field's
   disjointness lia with the cell hypotheses cleared. Statements unchanged *)
(* the written field's cell, found by its address (a syntactic match on psegs m' (S + o) w), one exact: an unchanged field
   has no such hypothesis and falls through at once (Ltac profile, zs10: 713 failing / succeeding exacts were 46% of the
   walk) *)
Local Ltac cell_hyp :=
  lazymatch goal with |- MemRel.cell ?p ?m ?a ?w _ =>
    match goal with H : MemRel.cell p m a w _ |- _ => exact H end end.
Local Ltac fupdWP_go_c :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [ right; cell_hyp
            | left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                             repeat match goal with |- _ /\ _ => split | |- True => exact I end;
                             repeat match goal with H : MemRel.cell _ _ _ _ _ |- _ => clear H end; lia] ]
  end.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the exact part's facts for the result *)
(* ===================================================================== *)
Lemma ir2_rangesP : forall s wr w, isk_ranges s -> 0 <= wr <= 7 -> 0 <= w <= 15 -> isk_ranges (ir2_post s wr w).
Proof. intros s wr w RG WR W. unfold isk_ranges in *. ir2p. unfold HEAD, SYNC. ZiResetU.conj_map2 RG. Qed.

Lemma ir2_ranges_fP : forall s, isk_ranges s -> isk_ranges (ir2_free_st s).
Proof.
  intros s RG. unfold isk_ranges in *. unfold ir2_free_st.
  cbn [iset_window iset_window_blk is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
    is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
    is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
    is_self_blk is_reqwrap is_reqbits].
  repeat match type of RG with
  | (forall i, 0 <= i < arr_len (is_window _) -> _) /\ ?B => destruct RG as [_ RG]; split; [rewrite ir2_arr0; intros i Hi; lia|]
  | ?A /\ ?B => let H := fresh in destruct RG as [H RG]; split; [exact H|]
  end.
  exact RG.
Qed.

Lemma ir2_invP : forall s wr w S W, isk_inv s S W -> 0 <= w <= 15 -> (W <> 0 -> is_wbits s = w) ->
  isk_inv (ir2_post s wr w) S W.
Proof.
  intros s wr w S W (I1 & I2 & I3 & I4 & I5 & _) WR KW. unfold isk_inv. ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
  split; [intros WNZ; destruct (I5 WNZ) as (J1 & J2 & J3 & J4); rewrite <- (KW WNZ); split; [lia| exact (conj J2 (conj J3 J4))]|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma ir2_inv_fP : forall s wr w S W, isk_inv s S W -> isk_inv (ir2_post (ir2_free_st s) wr w) S 0.
Proof.
  intros s wr w S W (I1 & I2 & I3 & _). unfold isk_inv. ir2p.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [split; reflexivity|].
  split; [intros H; exfalso; apply H; reflexivity|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

Lemma ir2_apartP : forall s wr w pv S W, isk_apart pv S W s -> isk_apart pv S W (ir2_post s wr w).
Proof. intros s wr w pv S W AP. unfold isk_apart in *. ir2p. exact AP. Qed.

Lemma ir2_apart_fP : forall s wr w pv S W, isk_apart pv S W s -> isk_apart pv S 0 (ir2_post (ir2_free_st s) wr w).
Proof.
  intros s wr w pv S W (A1 & _). unfold isk_apart. split; [exact A1| intros H; exfalso; apply H; reflexivity].
Qed.

(** reqwrap (S + 20) and reqbits (S + 64): the scalar list's last two entries (ZiUpdU.is6_reqwrap_cell and
    ZiReset2Mem.is6_reqbits_cell, over IS6P) *)
Lemma is6_reqwrap_cellP : forall (m : mem) S p s, IS6P.is6_scalars m S p s -> MemRel.cell psegs m (S + 20) 4 (is_reqwrap s).
Proof. intros m S p s H. exact (MemRel.fields_nth psegs m S _ _ 32 20 4%nat _ H eq_refl eq_refl). Qed.
Lemma is6_reqbits_cellP : forall (m : mem) S p s, IS6P.is6_scalars m S p s -> MemRel.cell psegs m (S + 64) 4 (is_reqbits s).
Proof. intros m S p s H. exact (MemRel.fields_nth psegs m S _ _ 33 64 4%nat _ H eq_refl eq_refl). Qed.

(* ===================================================================== *)
(** ** the struct's scalars after the stores (zlib 1.4: DU/Zi/ZiReset2Mem's twins; the write set is its image-free
    [ZiReset2Mem.ir2_set_W]: the pair's four cells, then inflateReset's body) *)
(* ===================================================================== *)
Lemma is6_set_ir2P : forall (m m' : mem) S pv W s h wr w e1 e2,
  IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (e2 <= S \/ S + 7176 <= e1) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  (forall x, 0 <= x < 2^64 -> outside ((e1, e2) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 16) 4 wr -> MemRel.cell psegs m' (S + 20) 4 wr ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 64) 4 w -> MemRel.cell psegs m' (S + 68) 4 w ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head (ir2_post s wr w) 0).
Proof.
  intros m m' S pv W s h wr w e1 e2 SC S0 S1 E PVS AG C8 C12 C16 C20 C24 C28 C32 C48 C56 C64 C68 C72 C76 C80 C96 C104
    C120 C128 C160 C7160 C7164.
  eapply is6_fupdWP; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, ZiReset2Mem.ir2_set_W, H_reset2U.ir_body_W.
  cbn [fupdWP].
  fupdWP_go_c.
Qed.

Lemma is6_set_ir2_fP : forall (m m' : mem) S pv W s h wr w e1 e2,
  IS6P.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (e2 <= S \/ S + 7176 <= e1) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  (forall x, 0 <= x < 2^64 -> outside ((S + 88, S + 96) :: (e1, e2) :: ZiReset2Mem.ir2_set_W pv S) x -> m' (wa x) = m (wa x)) ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 16) 4 wr -> MemRel.cell psegs m' (S + 20) 4 wr ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 64) 4 w -> MemRel.cell psegs m' (S + 68) 4 w ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 88) 8 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv 0) (iset_head (ir2_post (ir2_free_st s) wr w) 0).
Proof.
  intros m m' S pv W s h wr w e1 e2 SC S0 S1 E PVS AG C8 C12 C16 C20 C24 C28 C32 C48 C56 C64 C68 C72 C76 C80 C88 C96 C104
    C120 C128 C160 C7160 C7164.
  unfold IS6P.is6_scalars in *. unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  eapply (fields_fupdWP m m' _ S _ _ _ 7176 SC IS6P.is6_layout_within AG); [| exact S0| exact S1].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals, ZiReset2Mem.ir2_set_W, H_reset2U.ir_body_W.
  cbn [fupdWP].
  fupdWP_go_c.
Qed.

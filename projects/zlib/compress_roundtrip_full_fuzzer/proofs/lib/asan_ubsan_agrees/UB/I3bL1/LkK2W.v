(* UB twin of               (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.LkK2W — the fixed block leg, good direction, with the bound (              ,           ;        I3b
      link 1).

    [ZrHuffFixedLegSelGoodW_STMT] is Gap7LeaveKill.ZrHuffFixedLegSelGood_STMT (K2) with a bound W: three premises
    appended after the last one (the offset at q at most W, syms_within_b W syms, 0 <= W <= (rt_bud - 1)) and two
    conjuncts appended after the last one (SegW W c q k; the end state's offset at most W).
    [k2_fixed_leg_goodW] is LkK2.k2_fixed_leg_good's proof with the loop swapped for LkLoopGoodW's twin. The LEN_
    state q steps exactly as its LEN alias qm := qmode q M_LEN, and inf_LEN reads the same record at both
    ([goodw_alias_len_], [segw_alias]). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Huff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  DeflateSpec.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6I.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6Q.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6R.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6HuffResidue.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6M.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtDecHsel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtBrAlign.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Gap7LeaveKill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.LkLoopGood.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.SegTrip.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.LkLoopGoodW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.A1trip14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.                                    

Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** A LEN_ state is good when its LEN alias is. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma goodw_alias_len_ : forall W c q, h_mode (s_hdr (q_st q)) = M_LEN_ ->
  GoodW W c (qmode q M_LEN) -> GoodW W c q.
Proof.
  intros W c q Hm (Ho & Hf & Hd). split; [exact Ho|]. split.
  - intros a E. apply Hf.
    assert (Ea : rt_fast_args q = rt_fast_args (qmode q M_LEN)).
    { unfold rt_fast_args, q_mode. rewrite Hm. reflexivity. }
    rewrite <- Ea. exact E.
  - intros qx a E. assert (N : rt_dyn_entry c q = None) by (apply rt_dyn_entry_none; rewrite Hm; discriminate).
    rewrite N in E. discriminate E.
Qed.

(** A state that steps as another one, and is good itself, is good wherever the other one's segment is. *)
Lemma segw_alias : forall W c q qm k, inf_step14 c q = inf_step14 c qm -> GoodW W c q -> SegW W c qm k ->
  SegW W c q k.
Proof.
  intros W c q qm k HAL H0 HS j x Hj Hx.
  destruct j as [|j'].
  - cbn [inf_iter14] in Hx. injection Hx as <-. exact H0.
  - apply (HS (S j') x Hj). cbn [inf_iter14] in Hx |- *. rewrite <- HAL. exact Hx.
Qed.

Definition ZrHuffFixedLegSelGoodW_STMT : Prop :=
  forall c q syms r3 out W,
    zr_cflush_ok c ->
    br_wf (q_br q) ->
    W2Stream.br_haligned (q_br q) ->
    br_have (q_br q) + br_bits (q_br q) / 8 <= (rt_bud - 6) ->
    0 <= o_put (q_ob q) ->
    0 <= o_left (q_ob q) ->
    q_out q = o_put (q_ob q) + o_left (q_ob q) ->
    q_out q <= (rt_bud - 1) ->
    w_whave (s_win (q_st q)) = 0 ->
    t_sane (s_tab (q_st q)) <> 0 ->
    h_mode (s_hdr (q_st q)) = M_LEN_ ->
    t_lencode (s_tab (q_st q)) = TRlenfix ->
    t_lenbits (s_tab (q_st q)) = 9 ->
    t_distcode (s_tab (q_st q)) = TRdistfix ->
    t_distbits (s_tab (q_st q)) = 5 ->
    decode_symbols fixed_lit_lengths fixed_dist_lengths
      (br_stream (q_br q)) = Some (syms, r3) ->
    resolve_lz syms (ob_slice (q_ob q) 0 (o_put (q_ob q))) = Some out ->
    zlen out <= q_out q ->
    u_offset (s_cur (q_st q)) <= W ->
    syms_within_b W syms = true ->
    0 <= W <= (rt_bud - 1) ->
    exists k q',
      inf_iter14 k c q = Some q'
      /\ br_stream (q_br q') = r3
      /\ br_wf (q_br q')
      /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
      /\ o_put (q_ob q') + o_left (q_ob q')
         = o_put (q_ob q) + o_left (q_ob q)
      /\ 0 <= o_put (q_ob q')
      /\ 0 <= o_left (q_ob q')
      /\ h_mode (s_hdr (q_st q')) = M_TYPE
      /\ h_last (s_hdr (q_st q')) = h_last (s_hdr (q_st q))
      /\ zr_blk_frame q q'
      /\ W2Stream.br_haligned (q_br q')
      /\ br_have (q_br q') + br_bits (q_br q') / 8 <= (rt_bud - 6)
      /\ SegW W c q k
      /\ u_offset (s_cur (q_st q')) <= W.

Theorem k2_fixed_leg_goodW : ZrHuffFixedLegSelGoodW_STMT.
Proof.
  unfold ZrHuffFixedLegSelGoodW_STMT.
  intros c q syms r3 out W Hc Hwf Hha Hbud Hput Hleft Htie Hcap Hwh Hsn
         Hm HpL HpLb HpD HpDb Hdec Hres Hroom HoW HWs HWr.
  set (qm := qmode q M_LEN).
  assert (Hshm : GtDecHsel.lcode_root_opshape
            (tbl_of (q_st qm) (t_lencode (s_tab (q_st qm))))
            (t_lenbits (s_tab (q_st qm)))).
  { assert (Hviewl : tbl_of (q_st qm) (t_lencode (s_tab (q_st qm)))
                     = lenfix).
    { assert (HpLm : t_lencode (s_tab (q_st qm)) = TRlenfix) by exact HpL.
      rewrite HpLm. reflexivity. }
    assert (Hrootl : t_lenbits (s_tab (q_st qm)) = 9) by exact HpLb.
    rewrite Hviewl, Hrootl. exact GtDecHsel.lenfix_root_opshape. }
  assert (HAL : inf_step14 c q = inf_step14 c qm).
  { rewrite (zr_step14_at_len c qm ltac:(reflexivity)).
    unfold inf_step14, q_mode. rewrite Hm.
    unfold inf_LEN_14. reflexivity. }
  assert (Hviewl : tbl_of (q_st qm) (t_lencode (s_tab (q_st qm)))
                   = lenfix).
  { assert (HpLm : t_lencode (s_tab (q_st qm)) = TRlenfix) by exact HpL.
    rewrite HpLm. reflexivity. }
  assert (Hviewd : tbl_of (q_st qm) (t_distcode (s_tab (q_st qm)))
                   = distfix).
  { assert (HpDm : t_distcode (s_tab (q_st qm)) = TRdistfix) by exact HpD.
    rewrite HpDm. reflexivity. }
  assert (Hrootl : t_lenbits (s_tab (q_st qm)) = 9) by exact HpLb.
  assert (Hrootd : t_distbits (s_tab (q_st qm)) = 5) by exact HpDb.
  destruct (lk_sym_loop_fix_goodW
              (S (length (br_stream (q_br qm)))) c qm
              zr_entl_fix zr_entd_fix syms r3 out W
              ltac:(exact HpL) ltac:(exact HpLb)
              ltac:(exact HpD) ltac:(exact HpDb)
              fixed_lit_valid fixed_dist_valid
              ltac:(rewrite Hviewl, Hrootl; exact zr_ownl_fix)
              ltac:(rewrite Hviewd, Hrootd; exact zr_ownd_fix)
              ltac:(rewrite Hrootl; lia)
              ltac:(rewrite Hrootd; lia)
              zr_subl_fix zr_subd_fix zr_entsl_fix zr_entsd_fix
              Hshm
              ltac:(lia) Hwf Hput Hleft Htie Hcap Hwh Hsn
              ltac:(reflexivity) Hha Hbud
              Hdec Hres Hroom HoW HWs HWr)
    as (k & q' & HI & HS & HR' & HM & C6 & C7 & C8 & C9 & C10 & C11
        & C12 & C13 & CF & CK & CT & C14 & C15 & C16 & CH & CSeg & COff).
  destruct k as [|k'].
  { exfalso. cbn [inf_iter14] in HI. injection HI as <-.
    assert (HmM : h_mode (s_hdr (q_st qm)) = M_LEN) by reflexivity.
    rewrite HmM in HM. discriminate. }
  exists (S k'), q'.
  split. { exact (inf_iter14_alias_S c q qm k' q' HAL HI). }
  split. { exact HS. }
  split. { exact C6. }
  split.
  { assert (Eob : q_ob qm = q_ob q) by reflexivity.
    rewrite Eob in HR'.
    rewrite Hres in HR'. injection HR' as E. exact (eq_sym E). }
  split. { exact C9. }
  split. { exact C7. }
  split. { exact C8. }
  split. { exact HM. }
  split. { exact C12. }
  assert (Hbud' : br_have (q_br q') + br_bits (q_br q') / 8
                  <= (rt_bud - 6)).
  { pose proof (decode_symbols_shorter _ _ _ _ _ Hdec) as HLn.
    pose proof (br_budget_mono (q_br q) (q_br q') Hwf C6
                  ltac:(rewrite HS; lia)) as HBM.
    lia. }
  split.
  { split. { exact C15. }
    split. { exact C16. }
    split. { exact C14. }
    split. { rewrite C11. reflexivity. }
    split. { exact C13. }
    split. { exact CF. }
    split. { exact CK. }
    split. { exact CT. }
    split. { rewrite C11. reflexivity. }
    rewrite C10. reflexivity. }
  split. { exact CH. }
  split. { exact Hbud'. }
  split.
  { apply (segw_alias W c q qm (S k') HAL); [|exact CSeg].
    apply (goodw_alias_len_ W c q Hm).
    exact (CSeg 0%nat qm ltac:(lia) eq_refl). }
  exact COff.
Qed.

End RtBudS.

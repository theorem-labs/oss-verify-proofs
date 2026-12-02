(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.FastW2 — FastW at RT's LEN states, at fixed and at dynamic tables (              ,           ;
             I3b link 1).

    [fastw_q_fix] / [fastw_q_dyn]: at a LEN state with room, under LkFast's / LkFastDyn's premise band, if the
    stream there decodes (decode_symbols) to symbols all within W, every body trip of the fast call decodes a
    distance at most W ([FastW1.fastw_args] at inf_LEN's argument record [w5_args q], which is [rt_fast_args q]).
    [fast_step_off]: the fast step keeps the offset (inflate_fast holds len and dist in locals). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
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
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateThy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsBridge.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.DecodeBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W1Content.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3Trip.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4Fold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W5Bridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6P.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6Q.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.FixSelCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3Sel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4Sel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6M.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.A1StmtsV3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Gap7Ents.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W3DSel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W4DSel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtDecHsel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.LkBody.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.LkFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.FastW1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma rt_fast_args_w5 : forall q,
  (h_mode (s_hdr (q_st q)) = M_LEN \/ h_mode (s_hdr (q_st q)) = M_LEN_) ->
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
  rt_fast_args q = Some (w5_args q).
Proof.
  intros q Hm Hg. unfold rt_fast_args, q_mode.
  destruct Hm as [Hm|Hm]; rewrite Hm; rewrite Hg; reflexivity.
Qed.

Lemma rt_fast_args_none : forall q,
  h_mode (s_hdr (q_st q)) <> M_LEN -> h_mode (s_hdr (q_st q)) <> M_LEN_ -> rt_fast_args q = None.
Proof.
  intros q H1 H2. unfold rt_fast_args, q_mode.
  destruct (h_mode (s_hdr (q_st q))); try reflexivity; congruence.
Qed.

Lemma rt_fast_args_noroom : forall q,
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = false -> rt_fast_args q = None.
Proof.
  intros q Hg. unfold rt_fast_args, q_mode. rewrite Hg.
  destruct (h_mode (s_hdr (q_st q))); reflexivity.
Qed.

(** ** FastW at fixed tables (LkFast's band) *)

Lemma fastw_q_fix : forall q (entl entd : nat -> Code) syms r3 W,
    t_lencode (s_tab (q_st q)) = TRlenfix ->
    t_lenbits (s_tab (q_st q)) = 9 ->
    t_distcode (s_tab (q_st q)) = TRdistfix ->
    t_distbits (s_tab (q_st q)) = 5 ->
    ValidLengths fixed_lit_lengths 15%nat ->
    ValidLengths fixed_dist_lengths 15%nat ->
    ZReproQ6M.zr_root_own (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
        (t_lenbits (s_tab (q_st q))) fixed_lit_lengths 15%nat entl ->
    ZReproQ6M.zr_root_own (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
        (t_distbits (s_tab (q_st q))) fixed_dist_lengths 15%nat entd ->
    0 < t_lenbits (s_tab (q_st q)) <= 15 ->
    0 < t_distbits (s_tab (q_st q)) <= 15 ->
    zr_len_ents fixed_lit_lengths entl ->
    zr_dist_ents fixed_dist_lengths entd ->
    br_wf (q_br q) ->
    0 <= o_put (q_ob q) ->
    q_out q = o_put (q_ob q) + o_left (q_ob q) ->
    q_out q <= (rt_bud - 1) ->
    w_whave (s_win (q_st q)) = 0 ->
    t_sane (s_tab (q_st q)) <> 0 ->
    (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
    W2Stream.br_haligned (q_br q) ->
    br_have (q_br q) <= (rt_bud - 6) ->
    decode_symbols fixed_lit_lengths fixed_dist_lengths (br_stream (q_br q)) = Some (syms, r3) ->
    syms_within_b W syms = true -> 0 <= W <= (rt_bud - 1) ->
    FastW W (w5_args q).
Proof.
  intros q entl entd syms r3 W Hpin1 Hpin2 Hpin3 Hpin4 HVl HVd HownL HownD HrL HrD Hle Hde Hwf Hput Htie
         Hcap Hwh Hsn Hg Halb Hhcap HD HW HWr.
  assert (Hviewl : tbl_of (q_st q) (t_lencode (s_tab (q_st q))) = lenfix) by (rewrite Hpin1; reflexivity).
  assert (Hviewd : tbl_of (q_st q) (t_distcode (s_tab (q_st q))) = distfix) by (rewrite Hpin3; reflexivity).
  assert (HownLf : ZReproQ6M.zr_root_own lenfix 9 fixed_lit_lengths 15%nat entl)
    by (rewrite <- Hviewl, <- Hpin2; exact HownL).
  assert (HownDf : ZReproQ6M.zr_root_own distfix 5 fixed_dist_lengths 15%nat entd)
    by (rewrite <- Hviewd, <- Hpin4; exact HownD).
  pose proof (zr_invl_own entl HownLf) as Hinvl.
  pose proof (zr_invd_own entd HownDf) as Hinvd.
  pose proof Hg as Hg2.
  apply andb_prop in Hg2. destruct Hg2 as (Hg2 & _).   (* [14] the 3-way gate: drop bits < 8 here *)
  apply andb_prop in Hg2. destruct Hg2 as (Hg6 & Hg258).
  apply Z.leb_le in Hg6. apply Z.leb_le in Hg258.
  pose proof Hwf as (Hwb & Hwh2 & Hwhave & Hwbytes).
  assert (Hpack : w4sel_ctxpack (if_ctx (w5_args q)) (t_lenbits (s_tab (q_st q))) (t_distbits (s_tab (q_st q)))
                    fixed_lit_lengths fixed_dist_lengths entl entd).
  { unfold w4sel_ctxpack.
    split; [exact HVl|]. split; [exact HVd|].
    split; [exact HownL|]. split; [exact HownD|].
    split; [exact Hle|]. split; [exact Hde|].
    split; [exact Hinvl|]. split; [exact Hinvd|].
    split; [exact HrL|]. split; [exact HrD|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hwh|]. split; [exact Hsn|].
    split; [intros i; exact (Hwbytes i)|].
    assert (Ee : f_end (if_ctx (w5_args q)) = o_put (q_ob q) + (o_left (q_ob q) - 257)) by reflexivity.
    lia. }
  assert (Hent : w4_entry_pack (w5_args q) (q_br q)).
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (w2_restore_hold q) | exact (w2_restore_bits q)]. }
  assert (Hsumcap : a_next_out (w5_args q) + a_avail_out (w5_args q) <= (rt_bud - 1)).
  { assert (En : a_next_out (w5_args q) = o_put (q_ob q)) by reflexivity.
    assert (El : a_avail_out (w5_args q) = o_left (q_ob q)) by reflexivity.
    lia. }
  assert (Hend : f_end (if_ctx (w5_args q)) <= (rt_bud - 1))
    by (destruct Hpack as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); exact E).
  exact (fastw_args (w5_args q) (q_br q) fixed_lit_lengths fixed_dist_lengths syms r3 W
           (trip_fix _ _ _ _ _ _ _ Hpack) (lk_fixed_ctx0 q Hpin1 Hpin2 Hpin3 Hpin4 Hwh Hsn) Hend
           Hent Hwf Halb Hg6 Hhcap Hput Hg258 Hsumcap Htie HD HW HWr).
Qed.

(** ** FastW at dynamic tables (LkFastDyn's band) *)

Lemma fastw_q_dyn : forall q (ll dl : list nat) (entl entd : nat -> Code) syms r3 W,
    ValidLengths ll 15%nat ->
    ValidLengths dl 15%nat ->
    zr_two_own_v3 (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q))) ll entl ->
    zr_two_own_v3 (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q))) dl entd ->
    0 < t_lenbits (s_tab (q_st q)) <= 15 ->
    0 < t_distbits (s_tab (q_st q)) <= 15 ->
    zr_len_ents3 ll entl ->
    zr_dist_ents1 dl entd ->
    (length ll <= 286)%nat ->
    (length dl <= 30)%nat ->
    lk_ctx_wf0 (if_ctx (w5_args q)) ->
    br_wf (q_br q) ->
    0 <= o_put (q_ob q) ->
    q_out q = o_put (q_ob q) + o_left (q_ob q) ->
    q_out q <= (rt_bud - 1) ->
    w_whave (s_win (q_st q)) = 0 ->
    t_sane (s_tab (q_st q)) <> 0 ->
    (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
    W2Stream.br_haligned (q_br q) ->
    br_have (q_br q) <= (rt_bud - 6) ->
    decode_symbols ll dl (br_stream (q_br q)) = Some (syms, r3) ->
    syms_within_b W syms = true -> 0 <= W <= (rt_bud - 1) ->
    FastW W (w5_args q).
Proof.
  intros q ll dl entl entd syms r3 W HVl HVd HownL HownD HrL HrD Hle Hde Hpl Hpd Hctx0 Hwf Hput Htie Hcap
         Hwh Hsn Hg Halb Hhcap HD HW HWr.
  pose proof Hg as Hg2.
  apply andb_prop in Hg2. destruct Hg2 as (Hg2 & _).   (* [14] the 3-way gate: drop bits < 8 here *)
  apply andb_prop in Hg2. destruct Hg2 as (Hg6 & Hg258).
  apply Z.leb_le in Hg6. apply Z.leb_le in Hg258.
  pose proof Hwf as (Hwb & Hwh2 & Hwhave & Hwbytes).
  assert (Hpack : w4dsel_ctxpack (if_ctx (w5_args q)) (t_lenbits (s_tab (q_st q))) (t_distbits (s_tab (q_st q)))
                    ll dl entl entd).
  { unfold w4dsel_ctxpack.
    split; [exact HVl|]. split; [exact HVd|].
    split; [exact HownL|]. split; [exact HownD|].
    split; [exact Hle|]. split; [exact Hde|].
    split; [exact Hpl|]. split; [exact Hpd|].
    split; [exact HrL|]. split; [exact HrD|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hwh|]. split; [exact Hsn|].
    split; [intros i; exact (Hwbytes i)|].
    assert (Ee : f_end (if_ctx (w5_args q)) = o_put (q_ob q) + (o_left (q_ob q) - 257)) by reflexivity.
    lia. }
  assert (Hent : w4_entry_pack (w5_args q) (q_br q)).
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (w2_restore_hold q) | exact (w2_restore_bits q)]. }
  assert (Hsumcap : a_next_out (w5_args q) + a_avail_out (w5_args q) <= (rt_bud - 1)).
  { assert (En : a_next_out (w5_args q) = o_put (q_ob q)) by reflexivity.
    assert (El : a_avail_out (w5_args q) = o_left (q_ob q)) by reflexivity.
    lia. }
  assert (Hend : f_end (if_ctx (w5_args q)) <= (rt_bud - 1))
    by (destruct Hpack as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); exact E).
  exact (fastw_args (w5_args q) (q_br q) ll dl syms r3 W
           (trip_dyn _ _ _ _ _ _ _ Hpack) Hctx0 Hend
           Hent Hwf Halb Hg6 Hhcap Hput Hg258 Hsumcap Htie HD HW HWr).
Qed.

(** ** The fast step keeps the offset *)

Lemma fast_step_shape : forall c q,
  h_mode (s_hdr (q_st q)) = M_LEN ->
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
  inf_step14 c q
  = match if_model (w5_args q) with
    | None => InfFuel
    | Some y =>
        InfCont (match y_exit y with
                 | ExLen => w5_qL q y
                 | ExType => w5_qT q y
                 | ExBad m => w5_qB q y m
                 end)
    end.
Proof.
  intros c q Hm Hg.
  unfold inf_step14, q_mode. rewrite Hm. cbv iota.
  unfold inf_LEN14. cbv zeta. rewrite Hg. cbv iota.
  unfold w5_qL, w5_qT, w5_qB, w5_args, w5_q3.
  match goal with
  | |- context[if_model ?A] => destruct (if_model A) as [y|]
  end; [|reflexivity].
  destruct (y_exit y) as [| |m].
  - match goal with
    | |- context[q_mode (q_load ?Q3)] =>
        assert (Em5 : q_mode (q_load Q3) = M_LEN) by exact Hm
    end.
    rewrite Em5. reflexivity.
  - match goal with
    | |- context[q_mode (q_load (qmode ?Q3 M_TYPE))] =>
        assert (Em5 : q_mode (q_load (qmode Q3 M_TYPE)) = M_TYPE) by reflexivity
    end.
    rewrite Em5. reflexivity.
  - match goal with
    | |- context[q_mode (q_load (qbad ?Q3 m))] =>
        assert (Em5 : q_mode (q_load (qbad Q3 m)) = M_BAD) by reflexivity
    end.
    rewrite Em5. reflexivity.
Qed.

Lemma fast_step_off : forall c q r,
  h_mode (s_hdr (q_st q)) = M_LEN ->
  (Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8) = true ->
  inf_step14 c q = InfCont r ->
  u_offset (s_cur (q_st r)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q r Hm Hg E. rewrite (fast_step_shape c q Hm Hg) in E.
  destruct (if_model (w5_args q)) as [y|]; [|discriminate E].
  injection E as <-.
  destruct (y_exit y) as [| |m]; reflexivity.
Qed.

End RtBudS.

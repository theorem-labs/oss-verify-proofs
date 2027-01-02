(** * J2Top.S5JI — J2's RT session invariant along an RT run from the junk entry, for G1's bounds
      (            , 2026-11-03)

    [JI t F]: M3All's four-class invariant at m3_face_closed's class invariants, gzip framing, fed [F].
    - [ji_start]: it holds at the junk entry with nothing fed (M3FaceK's starts);
    - [ji_keep]: one M1 / M2 / M3 operation keeps it (M3Gen.m3_keep_of over M3All's pieces);
    - [ji_tin]: off FINISH_STATE the stream's total_in is the input consumed (DsInv's WinInv, under whatever view
      of the lz state a class keeps: [ins_view], an [insh] / [rset] repair, level 0's [l0_view]).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwInv SwPend ZRepro RtSession DhPre DrPre
  J2M1.M1Session J2M1.M1ClsHR J2M1.M1L0Session J2M1.M1End J2M1.M1Junk J2M1.M1L0Junk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Pend M2Inv M2HRFill M2HRWalkH M2HRWalkR M2KitHR
  M2L0Session M2L0Keep M2L0Mark.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3All M3Inst M3InstL0 M3FaceK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require RtGzK.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition JI (t : DSt) (F : list Z) : Prop :=
  m3_all m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) m2_inv0 31 t F.

Theorem ji_start : forall level strategy s0 (k : RtGzK.Junk),
  defl_new level Z_DEFLATED 31 8 strategy = Some s0 -> JI (RtGzK.setD_junkk k s0) [].
Proof.
  intros level strategy s0 k Hnew.
  exact (all_start_junk m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) m2_inv0
           m2_start_junk_sf0 (m2_start_junk_x HSt Z_HUFFMAN_ONLY) (m2_start_junk_x RSt Z_RLE) m2_start0_junk
           level 31 strategy s0 k eq_refl (or_intror eq_refl) Hnew).
Qed.

Theorem ji_keep : forall t F o c t1, JI t F -> m3_op o -> rt_op_step o t = DfRet c t1 -> JI t1 (F ++ op_fed o).
Proof.
  intros t F o c t1 H Ho E.
  pose proof (m3_keep_of (m3_all m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) m2_inv0) m1_ended
                (all_keep _ _ _ _ pieces_S pieces_H pieces_R (pieces_L m2_start0 (m2_keep0 m2_l0_marker)))
                (all_block _ _ _ _ pieces_S pieces_H pieces_R (pieces_L m2_start0 (m2_keep0 m2_l0_marker)))
                (all_pk _ _ _ _ pieces_S pieces_H pieces_R (pieces_L m2_start0 (m2_keep0 m2_l0_marker))))
    as K.
  exact (proj1 (K 31 t F o c t1 H Ho E)).
Qed.

Lemma dsinv_tin : forall g w sl I tk s, DsInv g w sl I tk s -> zs_totalin (d_strm s) = zlen (zs_done (d_strm s)).
Proof. intros g w sl I tk s H. exact (wi_totin _ _ _ _ (di_win _ _ _ _ _ _ H)). Qed.

Lemma wininv_tin : forall g sl l st, WinInv g sl l st -> zs_totalin st = zlen (zs_done st).
Proof. intros g sl l st H. exact (wi_totin _ _ _ _ H). Qed.

Lemma d_strm_l0_view : forall t, d_strm (l0_view t) = d_strm t.
Proof. intros t. unfold l0_view, park_view, ins_view. destruct (Z.eqb _ 0); reflexivity. Qed.

Ltac ji_open :=
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac ji_close :=
  first
  [ match goal with H : DsInv _ _ _ _ _ _ |- _ =>
      let E := fresh "E" in pose proof (dsinv_tin _ _ _ _ _ _ H) as E; rewrite ?d_strm_l0_view in E; exact E end
  | match goal with H : WinInv _ _ _ _ |- _ => exact (wininv_tin _ _ _ _ H) end
  | (exfalso; match goal with H : d_status _ = FINISH_STATE, N : d_status _ <> FINISH_STATE |- _ =>
                exact (N H) end) ].

Theorem ji_tin : forall t F, JI t F -> d_status t <> FINISH_STATE -> zs_totalin (d_strm t) = zlen (zs_done (d_strm t)).
Proof.
  intros t F (_ & _ & H) N.
  unfold m3_cls, m2_inv, m2_inv_x, m2_inv0, m1_init, m1_init_k, m2_open, m2_open_x, m2_closing, m1_fin, m1_dead,
    m2_init0, m1_init0, m2_open0, m2_closing0, DsInvP, HSt, RSt, DsInvHP, DsInvRP, DsInvH, DsInvR in H.
  destruct H as [[_ [H|[H|[H|[H|H]]]]] | [[_ [H|[H|[H|[H|H]]]]] | [[_ [H|[H|[H|[H|H]]]]] | [_ [H|[H|[H|[H|H]]]]]]]];
    ji_open; ji_close.
Qed.

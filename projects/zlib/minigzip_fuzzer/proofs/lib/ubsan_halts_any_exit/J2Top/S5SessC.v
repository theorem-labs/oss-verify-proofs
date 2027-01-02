(** * J2Top.S5SessC — J2's top theorem in s5_run form, for the R2L amendment (            , 2026-11-03; TL 23:01Z
      item 1; pc-inflate 22:57Z)

    [j2_top_s5f_c]: S5Sess.j2_top_s5f's premises, word for word; the conclusion RT's whole call answer at wbits 31
    with ALL of the member consumed, and the member's first four bytes:
      zr_infc Z_NO_FLUSH 31 (zlen fed) outs = Some (Z_STREAM_END, zlen outs, s', z', fed),
      firstn 4 outs = [31; 139; 8; 0].
    [zr_infc] (S5EndC) is ZRepro.zr_inflate before its STREAM_END test: inflateInit2 z_fresh state_fresh 31's pair,
    then zr_inf_call, so this is R2L's new premise at pc-inflate's rt_st31 / rt_z31 by unfolding; and
    [j2_top_s5f_old] gives the old zr_inflate form back from it.
    Through m4_sess_b (as j2_top_s5f) and S5FaceC's closed face at Pc.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro RtSession RtGzK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require Import S5Top S5Sess.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5EndC S5FaceC.
Import ListNotations.
Open Scope Z_scope.

Theorem j2_top_s5f_c : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  Forall s5_op_ok ops -> fin_tail ops ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
  last codes Z_OK = Z_STREAM_END ->
  RC.zlen (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
  RC.zlen outs <= 4294967290 ->
  (exists s' z', S5EndC.zr_infc RB.Z_NO_FLUSH 31 (RC.zlen (s5_fed ops)) outs
                   = Some (RB.Z_STREAM_END, RC.zlen outs, s', z', s5_fed ops))
  /\ firstn 4 outs = [31; 139; 8; 0].
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hcap Hout.
  destruct (m4_sess_b Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hcap Hout) as (s0 & k & t & Hnew & Hrt & Eo).
  assert (Hc : RC.zlen (RS.rt_fed (map to_rt ops)) < ZRepro.ZR_MAX_INPUT) by (rewrite rt_fed_map; exact Hcap).
  assert (Ho : RC.zlen (RD5.zs_out (RD5.d_strm t)) <= 4294967290) by (rewrite Eo; exact Hout).
  pose proof (S5FaceC.m1_face_junk_closedP S5FaceC.Pc S5FaceC.m1_end_c lv 31 st s0 k (map to_rt ops) codes t
                eq_refl (or_intror eq_refl) Hnew (ops_m1 ops Hok) Hrt Hlast Hc Ho eq_refl) as R.
  rewrite rt_fed_map, Eo in R. exact R.
Qed.

(** the old form back *)
Theorem j2_top_s5f_old : J2_top_s5f.
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hcap Hout.
  destruct (j2_top_s5f_c Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hcap Hout) as ((s' & z' & E) & _).
  exact (S5EndC.zr_inflate_of_infc _ _ _ _ _ _ _ _ E).
Qed.

(** * J2Top.S5Top — J2's top theorem in        's s5_run form (            , 2026-11-03; TL 09:09Z item 2 and 09:36Z
      item 2; statement report                                item 1; G0 union twin env95)

    [J2_top_s5]: a write session in the S5 model (Mg3.MgS5Sess: gzio's / minigzip's [gd_deflate_of] calls, each on
    the input the previous one left unread plus the bytes added since), from deflateInit2's state [dinitG2_of] at
    gzip framing, any level 0-9, any strategy 0-4 and any malloc junk, whose calls are Z_NO_FLUSH / Z_FINISH with
    byte input and room, and whose last code is Z_STREAM_END, wrote a gzip stream that RT's inflater decodes to the
    bytes fed.  The two length bounds are the ones RtSession's faces carry (the output bound is G3: a hypothesis
    here; gzio's S1 / S2 discharge it from unit-d's BndGz,                              ).

    [M4_sess] (G1, OPEN): the S5 session is related to an RT session that starts at the junk entry
    [RtGzK.setD_junkk k s0] (s0 defl_new's state), with the same return codes and the same output.

    [j2_top_s5_of : M4_sess -> J2_top_s5]: from J2's closed junk face [M3FaceK.m1_face_junk_closed].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro RtSession RtGzK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require M1Junk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require M3FaceK.
Import ListNotations.
Open Scope Z_scope.

Module RB := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Base.
Module RC := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Chunk.
Module RD := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Deflate.
Module RS := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.RtSession.

(** ** 1. The statement *)

(** One call as the gz layer makes it at minigzip / gzio's write side. *)
Definition s5_op_ok (o : s5op) : Prop :=
  bytes_ok (op_extra o) /\ 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH).

Definition J2_top_s5 : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall s5_op_ok ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    last codes Z_OK = Z_STREAM_END ->
    RC.zlen (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
    RC.zlen outs <= 4294967290 ->
    ZRepro.zr_inflate RB.Z_NO_FLUSH 31 (RC.zlen (s5_fed ops)) outs = Some (s5_fed ops).

(** ** 2. G1: the S5-to-RT session relation (OPEN) *)

(** An S5 call as RT's session operation. *)
Definition to_rt (o : s5op) : RS.rt_op := RS.RtCall (op_extra o) (op_ao o) (op_flush o).

Definition M4_sess : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall s5_op_ok ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    exists (s0 : RD.DSt) (k : RtGzK.Junk) (t : RD.DSt),
      RD.defl_new lv RB.Z_DEFLATED 31 8 st = Some s0
      /\ RS.rt_run (map to_rt ops) (RtGzK.setD_junkk k s0) = Some (codes, t)
      /\ RD.zs_out (RD.d_strm t) = outs.

(** ** 3. The top from G1 and J2's junk face *)

Lemma rt_fed_map : forall ops, RS.rt_fed (map to_rt ops) = s5_fed ops.
Proof.
  induction ops as [|o os IH]; [reflexivity|].
  cbn [map RS.rt_fed to_rt]. rewrite IH. unfold s5_fed. cbn [map concat]. reflexivity.
Qed.

Lemma ops_m1 : forall ops, Forall s5_op_ok ops -> Forall RS.m1_op (map to_rt ops).
Proof.
  intros ops H. induction H as [|o os Ho _ IH]; cbn [map]; constructor; [|exact IH].
  destruct Ho as (B & A & F). unfold RS.m1_op, RS.rt_call_ok, to_rt.
  split; [exact B|]. split; [lia|].
  destruct F as [F | F]; rewrite F; [left | right]; reflexivity.
Qed.

Theorem j2_top_s5_of : M4_sess -> J2_top_s5.
Proof.
  intros M Gj lv st ops xe u codes outs Hlv Hst Hok Hrun Hlast Hcap Hout.
  destruct (M Gj lv st ops xe u codes outs Hlv Hst Hok Hrun) as (s0 & k & t & Hnew & Hrt & Eo).
  rewrite <- Eo, <- rt_fed_map.
  apply (M3FaceK.m1_face_junk_closed lv 31 st s0 k (map to_rt ops) codes t eq_refl (or_intror eq_refl) Hnew
           (ops_m1 ops Hok) Hrt).
  - exact Hlast.
  - rewrite rt_fed_map. exact Hcap.
  - rewrite Eo. exact Hout.
Qed.

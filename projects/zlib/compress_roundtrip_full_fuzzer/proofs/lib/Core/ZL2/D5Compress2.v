(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            (          s2, pc-inflate's I4D6 cure): DH5 gains the compressed data's length bound `rlen c <= c_bound zo (rlen X)`, IH6 takes it as a premise (                 ). *)
(** * ZL2.D5Compress2 — D5 (DH5): compress2 on RT's deflate. DRAFT (              ,           ).

    mmap-port         the zops instance DH is proved for takes [rt_compress2] as its [c_compress2] and compressBound
    ([rt_cbound], = [zr_deflate_bound 15], ZRepro.zr_compress_bound_agrees) as its [c_bound]; so [dh5_of_rt] turns
    [DH5_rt] into [DH5] for that instance with no other lift.

    [rt_compress2] is compress.c's compress2 (1.4: compress2_z) over RT's deflate: deflateInit(level) =
    deflateInit2(level, Z_DEFLATED, 15, 8, Z_DEFAULT_STRATEGY), all the input and [bound] bytes of room, Z_FINISH.
    Under 2^32 bytes of input and room the loop's FIRST deflate sees everything, so only it can return Z_STREAM_END;
    if it returns Z_OK (room ran out) the loop calls deflate again with no room, which returns Z_BUF_ERROR. A
    refused init or an unmodelled arm (RT's honest refusal) is Z_STREAM_ERROR with no bytes; DH5_rt rules both out at
    the harness's settings. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dRank Core.ZL2.D4dStored
  Core.ZL2.D4dCall Core.ZL2.D4dRoom3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M1.M1Start.
Import ListNotations.
Local Open Scope Z_scope.


Definition rt_compress2 (X : list Z) (bound level : Z) : Z * list Z :=
  match PngModel.Deflate.defl_new level 8 15 8 Core.ZRepro.ZR_STRATEGY with
  | None => (Base.Z_STREAM_ERROR, [])
  | Some s0 =>
      let s1 := PngModel.Deflate.setD_strm (PngModel.Deflate.setZ_availout bound (PngModel.Deflate.setZ_in X
        (PngModel.Deflate.d_strm s0))) s0 in
      match PngModel.Deflate.deflate Base.Z_FINISH s1 with
      | PngModel.Deflate.DfUnmodelled => (Base.Z_STREAM_ERROR, [])
      | PngModel.Deflate.DfRet code s2 =>
          if Z.eqb code Base.Z_STREAM_END then (RZ_OK, PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s2))
          else if Z.eqb code Base.Z_OK then (RZ_BUF_ERROR, PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s2))
          else (code, PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s2))
      end
  end.

(** compressBound (compress.c), the harness's room. *)
Definition rt_cbound (n : Z) : Z := Core.ZRepro.zr_deflate_bound 15 n.

(** D5's statement on RT's functions: [DH5]'s text with [rt_compress2] / [rt_cbound]. *)
Definition DH5_rt : Prop :=
  forall X level, bytes X -> -1 <= level <= 9 -> rlen X <= RT_INPUT_CAP ->
    exists c, rt_compress2 X (rt_cbound (rlen X)) level = (RZ_OK, c) /\ J1Frame J1Zlib 15 c X.

(** compress2's one call is ZRepro's [zr_deflate] at window 15: the same init, input, room and flush. So every
    level face [zr_deflate L 15 x = Some enc] (the campaign's emitter faces, RtL<L>ZEmit) is compress2's RZ_OK. *)
Lemma rt_compress2_of_zr_deflate : forall level X c,
  Core.ZRepro.zr_deflate level 15 X = Some c -> rt_compress2 X (rt_cbound (rlen X)) level = (RZ_OK, c).
Proof.
  intros level X c H. unfold Core.ZRepro.zr_deflate in H. unfold rt_compress2, rt_cbound.
  destruct (PngModel.Deflate.defl_new level 8 15 8 Core.ZRepro.ZR_STRATEGY) as [s0|]; [|discriminate H].
  change (rlen X) with (Chunk.zlen X).
  destruct (PngModel.Deflate.deflate Base.Z_FINISH _) as [code s2|]; [|discriminate H].
  destruct (Z.eqb code Base.Z_STREAM_END); [|discriminate H].
  injection H as <-. reflexivity.
Qed.

(** unit-d            (          s2): an RZ_OK compress2 writes at most its room. deflateInit2's fresh state has
    no output, and one deflate call pays every byte it writes from the room (g-residue's D4dRoom3.call_oi: OI keeps
    output + room). *)
Lemma rt_compress2_room : forall X b level c, 0 <= b -> rt_compress2 X b level = (RZ_OK, c) -> rlen c <= b.
Proof.
  intros X b level c Hb E. unfold rt_compress2 in E.
  destruct (PngModel.Deflate.defl_new level 8 15 8 Core.ZRepro.ZR_STRATEGY) as [s0|] eqn:EN; [|discriminate E].
  unfold PngModel.Deflate.defl_new in EN.
  match type of EN with
  | match ?d with Some _ => _ | None => _ end = _ => destruct d as [g|] eqn:Eg; [|discriminate EN]
  end.
  injection EN as <-.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.J2M1.M1Start.m1_init2 level 15
    Core.ZRepro.ZR_STRATEGY g (or_introl eq_refl) Eg)
    as (-> & _ & _).
  match type of E with
  | context [PngModel.Deflate.deflate Base.Z_FINISH ?s] => set (s1 := s) in E
  end.
  destruct (PngModel.Deflate.deflate Base.Z_FINISH s1) as [code s2|] eqn:ED; [|discriminate E].
  assert (Ec : c = PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s2)).
  { destruct (Z.eqb_spec code Base.Z_STREAM_END) as [_|N1]; [injection E as E2; symmetry; exact E2|].
    destruct (Z.eqb_spec code Base.Z_OK) as [_|N2]; [discriminate E|].
    injection E as E1 _. exfalso. apply N2. rewrite E1. reflexivity. }
  subst c.
  assert (RK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dRank.rkI s1).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dRank.rkI. subst s1. cbn. lia. }
  assert (GWs : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dCall.GW s1).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dCall.GW,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dStored.SV.
    subst s1. cbn. repeat split; vm_compute; intros HH; discriminate HH. }
  assert (A1 : PngModel.Deflate.zs_availout (PngModel.Deflate.d_strm s1) = b) by (subst s1; reflexivity).
  assert (O1 : PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s1) = []) by (subst s1; reflexivity).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D4dRoom3.call_oi Base.Z_FINISH s1 code s2
    RK GWs
              ltac:(rewrite A1; exact Hb) ED) as (_ & _ & Ro).
  destruct (Ro ltac:(rewrite A1; exact Hb)) as (R0 & _ & R2).
  rewrite O1, A1 in R2.
  assert (L0 : Chunk.zlen (@nil Z) = 0) by reflexivity. rewrite L0 in R2.
  change (rlen (PngModel.Deflate.zs_out (PngModel.Deflate.d_strm s2))) with (Chunk.zlen (PngModel.Deflate.zs_out
    (PngModel.Deflate.d_strm s2))). lia.
Qed.

(** The instance's two fields are these functions, so [DH5_rt] is [DH5]. *)
Lemma dh5_of_rt : forall zo : zops,
  (forall X b l, c_compress2 zo X b l = rt_compress2 X b l) ->
  (forall n, c_bound zo n = rt_cbound n) ->
  DH5_rt -> DH5 zo.
Proof.
  intros zo HC HB H X level Hb Hl Hn. rewrite HB, HC.
  destruct (H X level Hb Hl Hn) as (c & Ec & HJ). exists c. split; [exact Ec|]. split; [exact HJ|].
  apply (rt_compress2_room X _ level c); [| exact Ec].
  unfold rt_cbound. rewrite Core.ZRepro.zr_compress_bound_agrees. rewrite !Z.shiftr_div_pow2 by lia.
  assert (0 <= rlen X) by (unfold rlen; lia).
  assert (0 <= rlen X / 2 ^ 12) by (apply Z.div_pos; lia).
  assert (0 <= rlen X / 2 ^ 14) by (apply Z.div_pos; lia).
  assert (0 <= rlen X / 2 ^ 25) by (apply Z.div_pos; lia).
  lia.
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live M0J/DRebase64.v md5
   39bc633bcd2c415b31c6f5594aec20f7: the harness call is the 1.4 one, D4d14.rt_dcall14 RtDeflate14.deflate (as the
   1.4 DM0Tot / DCallRTG / DTinRTG state it,         m0j14); the RD shift is M0J.DShiftE14.rd_shift_call14 and the
   output-total fact RtDeflate14Facts.call_ot (as the 1.4 DM0Tot uses it).  Edits marked [14]. *)
(** * M0J.DRebase64 — the W3 rebase's harness call at the 64-bit input total (unit-d           , NEW;           s1:
      streaming-file mode feeds deflate a whole file, up to 2^63 - 1 bytes, so the G file arm's input-total premise
      goes from 2^32 to 2^64).

    - [dm0_call_tot64]: M0J.DM0Tot.dm0_call_tot with its input premise [zs_totalin mod 2^64 + |din| < 2^32]
      replaced by [zs_totalin + |din| < 2^64], the one fact its proof read from it (through DTinRT.tin_bounds);
    - [dm0w_call64]: M0J.DRebaseStmt.DM0W_CALL at that premise: DRebaseStmt.dm0w_call_of's proof with
                    's M0J.DM0Call64.dm0G_call_all64 for DM0Pure.dm0_call_all (DM0Pure.dm0 IS DM0G.dm0G), closed by
      DRebaseTz.dm0_tz, DShiftE.rd_shift_call_proved and DTotShiftS.ds_core_shift (as DRebaseDone closes DM0W_CALL);
    - [dm0w_call_tot64]: M0J.DRebaseFaces.dm0w_call_tot over [dm0_call_tot64].
    The output side is W3's: no output-total premise.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dRank Core.ZL2.D4dCall
  Core.ZL2.D4dTot Core.ZL2.D4dTot3 Core.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.RtDeflate14
  Core.ZL2.RtDeflate14Facts.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftE14.
  (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0Tot.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0Call64.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseTz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DShiftE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTotShiftS.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. One call moves M0's totals by what it took and wrote, at the 64-bit input total *)
Theorem dm0_call_tot64 : forall sa t din room fl rc t1 used made,
  dm0 sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl = (rc, t1, used, made) ->   (* [14] *)
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + used
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + Chunk.zlen made.
Proof.
  intros sa t din room fl rc t1 used made (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hc2 Hto Hfl E.
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  pose proof Hrel as (_ & _ & _ & _ & _ & (Nn0 & Na0 & Nl0 & _ & Sl0 & Dn0 & Out0 & _ & Ti0 & To0 & _)).
  assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
  assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + room + 2 ^ 17 < 2 ^
    64) by (rewrite <- To0; exact Hto).
  destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1' & E' & Hr1).
  rewrite E' in E. injection E as Erc Et1 Eu Em. subst t1 used made.
  pose proof Hr1 as (Hrel1 & Hm1 & _ & Hem1 & _).
  pose proof Hrel1 as (_ & _ & _ & _ & _ & (Nn1 & Na1 & Nl1 & _ & Sl1 & Dn1 & Out1 & _ & Ti1 & To1 & _)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi din
    room fl _ t1' _ _ Hrel Hm Hem ltac:(lia) Ht E') as Ht1.
  split.
  - unfold rtin in Ht, Ht1. rewrite Ht1, Ht, Dn1, Dn0.
    rewrite !DM0Tot.zlen_app_tot, !DM0Tot.zlen_slice_tot by lia. lia.
  - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel
    Hm Hem) as (Hi & Hgw).
    pose proof E' as E0. unfold D4d14.rt_dcall14 in E0.   (* [14] *)
    change (RtSession.next_call_rt t din room) with (next_call_rt t din room) in E0.
    destruct (RtDeflate14.deflate fl (next_call_rt t din room)) as [c t1''|] eqn:Ed.
    + injection E0 as _ Et _ _. subst t1''.
      destruct (RtDeflate14Facts.call_ot fl (next_call_rt t din room) c t1' Hi Hgw ltac:(cbn; lia) Ed) as (_ & T).   (* [14] *)
      destruct (T ltac:(cbn; lia)) as (To & _).
      change (RtDeflate14.zs_totalout (RtDeflate14.d_strm (next_call_rt t din room))) with (RtDeflate14.zs_totalout
        (RtDeflate14.d_strm t)) in To.
      change (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room))) with (RtDeflate14.zs_out
        (RtDeflate14.d_strm t)) in To.
      rewrite Out1, Out0 in To. rewrite <- app_assoc in To. rewrite !DM0Tot.zlen_app_tot in To. lia.
    + injection E0 as _ Et _ Emd. rewrite <- Et, <- Emd. unfold Chunk.zlen. cbn [length Z.of_nat]. lia.
Qed.

(** ** 2. One harness call keeps M0 modulo the output total, at the 64-bit input total *)
Definition DM0W_CALL64 : Prop := forall sa t din room fl,
  dm0w sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl   (* [14] *)
      = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst
        (dc_res sa din room fl))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0w (fst (dc_res sa din room fl)) t1.

Theorem dm0w_call64 : DM0W_CALL64.
Proof.
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DRebaseTz.dm0_tz as Htz.
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftE14.rd_shift_call14 as Hrd.   (*
    [14] *)
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTotShiftS.ds_core_shift as Hds.
  intros sa t din room fl (H0 & Hnn & Hmod) Hb Hdl Hroom Hti Hfl.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftE14.RD_SHIFT_CALL14 in Hrd.   (* [14]
    *)
  assert (Hti0 : RtDeflate14.zs_totalin (RtDeflate14.d_strm (tzR t)) + Chunk.zlen din < 2 ^ 64)
    by (destruct t; destruct d_strm; exact Hti).
  assert (Hto0 : RtDeflate14.zs_totalout (RtDeflate14.d_strm (tzR t)) + room + 2 ^ 17 < 2 ^ 64)
    by (destruct t; destruct d_strm; cbn; lia).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0Call64.dm0G_call_all64 (tz sa) (tzR t)
    din room fl H0 Hb Hdl
              Hroom Hti0 Hto0 Hfl) as (t1 & E & H1).
  set (T := RtDeflate14.zs_totalout (RtDeflate14.d_strm t)) in *.
  set (T' := ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm sa)) in *.
  assert (HT' : 0 <= T' < 2 ^ 64) by (rewrite Hmod; apply Z.mod_pos_bound; lia).
  assert (Ea : dc_res sa din room fl
               = (shiftS T' (fst (dc_res (tz sa) din room fl)), snd (dc_res (tz sa) din room fl))).
  { rewrite <- (dc_res_shift Hds). unfold T'. rewrite (tz_shift sa HT'). reflexivity. }
  assert (Et : D4d14.rt_dcall14 RtDeflate14.deflate t din room fl   (* [14] *)
               = let '(c, t2, used, made) := D4d14.rt_dcall14 RtDeflate14.deflate (tzR t) din room fl in
                 (c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out T t2, used,
                   made)).
  { rewrite <- (Hrd T (tzR t) din room fl). unfold T. rewrite (shift_tzR t Hnn). reflexivity. }
  rewrite E in Et. cbv iota beta in Et.
  rewrite Ea, Et. cbn [fst snd].
  set (R0 := dc_res (tz sa) din room fl) in *. clearbody R0. destruct R0 as [S1 rc1]. cbn [fst snd] in *.
  exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out T t1). split.
  - reflexivity.
  - split; [|split].
    + rewrite tz_shiftS, tzR_shift. exact (Htz _ _ H1).
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      pose proof (Dinv6G.dinvq6G_zok _ (dm0_inv _ _ H1)) as (_ & Z2 & _).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out. destruct t1;
        destruct d_strm; cbn in To1 |- *.
      cbn in Z2. lia.
    + destruct (dm0_totals _ _ H1) as (_ & To1).
      unfold shiftS at 1. cbn [ubsan_halts.Z.DeflateState.ds_strm ubsan_halts.Z.DeflateState.set_strm
        ubsan_halts.Z.DeflateState.cs_total_out ubsan_halts.Z.DeflateState.cset_total_out].
      rewrite wrap64_mod.
      replace (RtDeflate14.zs_totalout (RtDeflate14.d_strm
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out T t1))) with
        (RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) + T)
        by (destruct t1; destruct d_strm; reflexivity).
      rewrite <- To1, Hmod. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

(** ** 3. One call moves RT's totals by what it took and wrote, with no output-total premise, at the 64-bit input
    total *)
Theorem dm0w_call_tot64 : forall sa t din room fl rc t1 used made,
  dm0w sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  m2f fl ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl = (rc, t1, used, made) ->   (* [14] *)
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + used
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + Chunk.zlen made.
Proof.
  intros sa t din room fl rc t1 used made (H0 & Hnn & _) Hb Hdl Hroom Hti Hfl E.
  set (T := RtDeflate14.zs_totalout (RtDeflate14.d_strm t)) in *.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftE14.rd_shift_call14 T (tzR t) din
    room fl) as Esh.   (* [14] *)
  unfold T in Esh. rewrite (shift_tzR t Hnn) in Esh. fold T in Esh.
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate (tzR t) din room fl) as [[[rc0 t10] used0] made0] eqn:E0.   (* [14] *)
  rewrite E in Esh. injection Esh as Erc Et1 Eu Em. subst rc t1 used made.
  assert (Hti0 : RtDeflate14.zs_totalin (RtDeflate14.d_strm (tzR t)) + Chunk.zlen din < 2 ^ 64)
    by (destruct t; destruct d_strm; exact Hti).
  assert (Hto0 : RtDeflate14.zs_totalout (RtDeflate14.d_strm (tzR t)) + room + 2 ^ 17 < 2 ^ 64)
    by (destruct t; destruct d_strm; cbn; lia).
  destruct (dm0_call_tot64 (tz sa) (tzR t) din room fl rc0 t10 used0 made0 H0 Hb Hdl Hroom Hti0 Hto0 Hfl E0)
    as (Ti & To).
  replace (RtDeflate14.zs_totalin (RtDeflate14.d_strm
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out T t10))) with
    (RtDeflate14.zs_totalin (RtDeflate14.d_strm t10))
    by (destruct t10; destruct d_strm; reflexivity).
  replace (RtDeflate14.zs_totalout (RtDeflate14.d_strm
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DShiftStmt.shift_out T t10))) with
    (RtDeflate14.zs_totalout (RtDeflate14.d_strm t10) + T)
    by (destruct t10; destruct d_strm; reflexivity).
  rewrite Ti, To.
  replace (RtDeflate14.zs_totalin (RtDeflate14.d_strm (tzR t))) with (RtDeflate14.zs_totalin (RtDeflate14.d_strm t))
    by (destruct t; destruct d_strm; reflexivity).
  replace (RtDeflate14.zs_totalout (RtDeflate14.d_strm (tzR t))) with 0 by (destruct t; destruct d_strm; reflexivity).
  split; lia.
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DOutLoop — (c) through a harness deflate step (              ,           , NEW;           option A: an
      invariant of the M1 harness model; every conjunct proved from the harness model).
    r1 (          , the dm0 -> dm0G REPLACE): obc_call takes dm0 apart at its geometry (w, m).

    Two predicates on the RT deflate state, over M0's relation dm0 (the S5 shadow) and (c)'s budget OBud:
    - [obb F t], between harness steps: no unread input, [F] bytes consumed, and OBud at a step count [k <= F];
    - [obc fl R k F t din], at a call of a step with flush [fl] and room [R] ([R] is RtLoop.droom of the step room):
      OBud k fl t, the call input [din] is the unread input plus the bytes the step adds, consumed + [din] = [F]
      (the bytes fed after the step), [din] at most a piece (65536), [F < 2^32] (the contract input bound), and
      [k <= F + 1], [k <= F] off Z_FINISH (a step off Z_FINISH feeds at least one byte, RtGlueIface.harness_dstep).
    THE LEMMAS (Section [Step], over DOutStmt.OB_CALL, which DOutCall.ob_call gives from the three path lemmas):
    - [obb_init]: deflateInit2 state ((15, 8) geometry, M0 dm0_init);
    - [obc_start]: a harness step start (piece p, flush fl) from [obb];
    - [obc_call]: one call of the step keeps [obc], with the next call input RtLoop dloop / (D4d14.rt_dstep14 RtDeflate14.deflate) take
      (skipn used din);
    - [obc_bound]: at every call, total_out + R + 2^17 < 2^64 (the contract conjunct (c), dm0_call premise);
    - [obc_break], [obc_dstep]: a step that breaks ((D4d14.rt_dstep14 RtDeflate14.deflate) DXBreak) lands in [obb] with F.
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
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallM5R
  Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop Core.ZL2.D4dLoop Core.ZL2.D4d14
  Core.ZL2.RtDeflate14 Core.ZL2.D4dRank Core.ZL2.D4dCall Core.ZL2.D4dRoom Core.ZL2.D4dRoom3 Core.ZL2.D4d14Calls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZero.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. Between steps *)

Definition obb (F : Z) (t : RtDeflate14.DSt) : Prop :=
  (exists sa, dm0 sa t) /\ RtDeflate14.zs_in (RtDeflate14.d_strm t) = [] /\ Chunk.zlen (RtDeflate14.zs_done
    (RtDeflate14.d_strm t)) = F
  /\ exists k fl0, 0 <= k <= F /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OBud k fl0
    t.

(** deflateInit2 at the (15, 8) geometry M0 covers *)
Lemma obb_init : forall w lv sg, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  obb 0 (RtDeflate14.deflate_reset (cf_geom_g w lv 15 8 sg) w).
Proof.
  intros w lv sg Hw Hl Hs.
  split; [eexists; exact (dm0_init OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DZero.G0 w lv
    sg Hw Hl Hs)|].
  split; [reflexivity|]. split; [reflexivity|].
  exists 0, 0. split; [lia | apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_init].
Qed.

Lemma rbind_ok : forall {A B : Type} (m : RtLoop.rres A) (f : A -> RtLoop.rres B) (b : B),
  RtLoop.rbind m f = RtLoop.ROk b -> exists a, m = RtLoop.ROk a /\ f a = RtLoop.ROk b.
Proof.
  intros A B m f b H. destruct m as [a| |]; cbn [RtLoop.rbind] in H;
    [exists a; split; [reflexivity | exact H] | discriminate H | discriminate H].
Qed.

(** ** 2. The calls of one step *)

Section Step.
Hypothesis HOB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_CALL.
Variable fl R : Z.
Hypothesis HR : 1 <= R <= 65536.
Hypothesis HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= R.
Hypothesis Hfl : 0 <= fl <= 5.

Definition obc (k F : Z) (t : RtDeflate14.DSt) (din : list Z) : Prop :=
  (exists sa, dm0 sa t) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OBud k fl t /\ 0
    <= k <= F + 1 /\ (fl <> 4 -> k <= F)
  /\ (exists extra, din = RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra /\ Forall (fun b => 0 <= b < 256) extra)
  /\ Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen din = F /\ Chunk.zlen din <= 65536 /\ F < 2 ^
    32.

(** a harness step starts: the piece [p] is the first call extra; off Z_FINISH it has at least one byte *)
Lemma obc_start : forall F t p, obb F t -> Forall (fun b => 0 <= b < 256) p -> Chunk.zlen p <= 65536 ->
  (fl <> 4 -> 1 <= Chunk.zlen p) -> F + Chunk.zlen p < 2 ^ 32 ->
  exists k, obc k (F + Chunk.zlen p) t p.
Proof.
  intros F t p (Hdm & Hin & Hd & k & fl0 & Hk & HO) Hp Hlp Hp1 HF.
  assert (Lp : 0 <= Chunk.zlen p) by (unfold Chunk.zlen; lia).
  exists (k + 1).
  split; [exact Hdm|]. split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_step_start k fl0 fl t HO)|].
  split; [lia|]. split; [intros N; specialize (Hp1 N); lia|].
  split; [exists p; rewrite Hin; split; [reflexivity | exact Hp]|].
  split; [rewrite Hd; reflexivity|]. split; [exact Hlp | exact HF].
Qed.

(** the bound the call needs (the contract conjunct (c)) *)
Lemma obc_bound : forall k F t din, obc k F t din -> RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + R + 2 ^ 17 < 2 ^
  64.
Proof.
  intros k F t din (_ & HO & Hk & _ & (extra & Ed & _) & HF & _ & HF32).
  assert (Le : Chunk.zlen din = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + Chunk.zlen extra)
    by (rewrite Ed; unfold Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= Chunk.zlen extra) by (unfold Chunk.zlen; lia).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_bound k fl t R HO); lia.
Qed.

(** one call of the step: OBud by OB_CALL, dm0 by dm0_call_all, the next input and the consumed count by the
    S5 shadow (DCallRT.dcall_rbi_all, DOutCall.dc_sum) and g-residue D4dRoom3.call_oi *)
Lemma obc_call : forall k F t din c t1 used made, obc k F t din ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din R fl = (c, t1, used, made) -> obc k F t1 (skipn (Z.to_nat used) din).
Proof using HOB fl R HR HR7 Hfl.
  intros k F t din c t1 used made Hc E.
  pose proof Hc as ((sa & Hdm) & HO & Hk & Hkf & (extra & Ed & Hx) & HF & Hlen & HF32).
  pose proof E as E0. unfold D4d14.rt_dcall14 in E0.
  change (RtSession.next_call_rt t din R) with (next_call_rt t din R) in E0.
  destruct (RtDeflate14.deflate fl (next_call_rt t din R)) as [c2 t2|] eqn:Ed2.
  2:{ injection E0 as _ <- <- _. change (skipn (Z.to_nat 0) din) with din. exact Hc. }
  injection E0 as _ Et2 Eu _. subst t2.
  pose proof Hdm as (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  assert (Le : Chunk.zlen din = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + Chunk.zlen extra)
    by (rewrite Ed; unfold Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= Chunk.zlen extra) by (unfold Chunk.zlen; lia).
  assert (Li : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Ld : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Hbd : Forall (fun b => 0 <= b < 256) din)
    by (rewrite Ed; apply Forall_app; split; [exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutCall.zs_in_bytes _ _ _ _ Hrel) | exact
      Hx]).
  assert (Hdl : zlength din < 2 ^ 31) by (unfold zlength; unfold Chunk.zlen in Hlen; lia).
  (* OBud after the call *)
  assert (O1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OBud k fl t1).
  { refine (HOB k fl sa t extra R c t1 used made Hdm Hx _ HR HR7 Hfl _ _ HO _).
    - rewrite <- Ed. lia.
    - rewrite <- Ed. lia.
    - lia.
    - rewrite <- Ed. exact E. }
  (* dm0 after the call *)
  assert (Hto : RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + R + 2 ^ 17 < 2 ^ 64) by exact (obc_bound k F t din Hc).
  assert (Hti : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32).
  { unfold rtin in Ht. rewrite Ht. rewrite Z.mod_small by lia. lia. }
  assert (Hm2f : m2f fl) by (unfold m2f, mk_flush, Z_NO_FLUSH, Z_FINISH; lia).
  destruct (dm0_call_all sa t din R fl Hdm Hbd Hdl ltac:(lia) Hti Hto Hm2f) as (t1a & Ea & Hdm1).
  rewrite Ea in E. injection E as _ Et1a _ _. subst t1a.
  (* the consumed count, by the zero-junk shadow *)
  pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & Done0 & _ & _ & Ti0 & To0 & _)).
  assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + R + 2 ^ 17 < 2 ^ 64)
    by (rewrite <- To0; exact Hto).
  assert (Hti0 : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64) by (unfold rtin in Ht; rewrite
    Ht; lia).
  assert (Hfed : Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen din < 2 ^ 32) by lia.
  (* B4 (                       ): the per-call bound, from [Hdl] *)
  assert (Hpc : Chunk.zlen din + 2 ^ 16 < 2 ^ 32)
    by (unfold zlength in Hdl; unfold Chunk.zlen; change (2 ^ 16) with 65536; change (2 ^ 32) with 4294967296;
        change (2 ^ 31) with 2147483648 in Hdl; lia).
  destruct (dcall_rbiG w m s0 t po pi din R fl Hg Hr Hbd Hdl ltac:(lia) Hpc Hti0 Hto0 Hm2f) as (t1b & Eb & Hr1).
  rewrite Ea in Eb. injection Eb as _ Et1b _ _. subst t1b.
  pose proof Hr1 as (Hrel1 & _ & _ & _ & _ & _).
  assert (HF5 : 0 <= fl <= Z_BLOCK) by (unfold Z_BLOCK; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutCall.dc_sum w m s0 t po pi din R fl
    Hr Hbd Hdl ltac:(lia) HF5) as Sum.
  pose proof Hrel1 as (_ & _ & _ & _ & _ & (N1 & A1 & _ & _ & Sl1 & Done1 & _)).
  assert (Fed1 : Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t1)) + Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t1))
                 = Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen din).
  { rewrite Done1, <- Done0, <- Sl1. unfold Chunk.zlen. rewrite length_app.
    pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res
      s0 din R fl)))) 0
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din R
                    fl))))) as L1.
    pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res
      s0 din R fl))))
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din R
                    fl))))
                  (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din R
                    fl))))) as L2.
    unfold zlength in L1, L2, Sum. lia. }
  (* the next input is the unread input (g-residue OI: the call consumes a prefix) *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel Hm
    Hem) as (Ri & Rg).
  destruct (D4d14Calls.call_oi14 fl (next_call_rt t din R) c2 t1 Ri Rg ltac:(cbn; lia) Ed2) as (_ & (kp & Hkp) & _).
  change (RtDeflate14.zs_in (RtDeflate14.d_strm (next_call_rt t din R))) with din in Hkp.
  assert (U : Z.to_nat used = length kp).
  { rewrite <- Eu. unfold Chunk.zlen. rewrite Hkp, length_app. lia. }
  assert (Hd1 : skipn (Z.to_nat used) din = RtDeflate14.zs_in (RtDeflate14.d_strm t1)).
  { rewrite U, Hkp, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Hd1.
  split; [exists (fst (dc_res sa din R fl)); exact Hdm1|]. split; [exact O1|].
  split; [exact Hk|]. split; [exact Hkf|].
  split; [exists []; rewrite app_nil_r; split; [reflexivity | constructor]|].
  assert (Lk : Chunk.zlen din = Chunk.zlen kp + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t1)))
    by (rewrite Hkp; unfold Chunk.zlen; rewrite length_app; lia).
  assert (Lkp : 0 <= Chunk.zlen kp) by (unfold Chunk.zlen; lia).
  split; [lia|]. split; [lia | exact HF32].
Qed.

(** a step that breaks: no input left, off Z_FINISH *)
Lemma obc_break : forall k F t, obc k F t [] -> fl <> 4 -> obb F t.
Proof.
  intros k F t (Hdm & HO & Hk & Hkf & (extra & Ed & _) & HF & _ & _) N.
  symmetry in Ed. apply app_eq_nil in Ed. destruct Ed as (Ein & _).
  split; [exact Hdm|]. split; [exact Ein|].
  split; [change (Chunk.zlen []) with 0 in HF; lia|].
  exists k, fl. split; [specialize (Hkf N); lia | exact HO].
Qed.

(** a whole step ((D4d14.rt_dstep14 RtDeflate14.deflate), RtLoop dstep_only on RT): a break lands in [obb] *)
Theorem obc_dstep : forall fuel k F t din stall x t' o, obc k F t din ->
  (D4d14.rt_dstep14 RtDeflate14.deflate) fuel t din fl R stall = RtLoop.ROk (x, t', o) -> x = RtLoop.DXBreak -> obb F t'.
Proof using HOB fl R HR HR7 Hfl.
  induction fuel as [|fuel IH]; intros k F t din stall x t' o Hc E Hx; [discriminate E|].
  cbn [D4d14.rt_dstep14] in E.
  destruct ((D4d14.rt_dcall14 RtDeflate14.deflate) t din R fl) as [[[ret t1] used] made] eqn:Ec.
  pose proof (obc_call k F t din ret t1 used made Hc Ec) as Hc1.
  apply rbind_ok in E. destruct E as ([] & _ & E). cbv beta zeta in E.
  revert E. destruct (ret =? RtLoop.RZ_STREAM_END) eqn:Es; intros E.
  { injection E as <- _ _. discriminate Hx. }
  revert E. destruct (negb (fl =? RtLoop.RZ_FINISH) && RtLoop.is_nil (skipn (Z.to_nat used) din)
            && negb (RtLoop.rlen made =? R)) eqn:Eb; intros E.
  { injection E as <- <- _.
    apply andb_true_iff in Eb. destruct Eb as (Eb & _). apply andb_true_iff in Eb. destruct Eb as (Ef & En).
    apply negb_true_iff, Z.eqb_neq in Ef. unfold RtLoop.RZ_FINISH in Ef.
    assert (E1 : skipn (Z.to_nat used) din = [])
      by (destruct (skipn (Z.to_nat used) din); [reflexivity | discriminate En]).
    rewrite E1 in Hc1. exact (obc_break k F t1 Hc1 Ef). }
  revert E. destruct (RtLoop.RT_STALL_MAX <? (if negb (RtLoop.rlen made =? 0) || negb (used =? 0) then 0 else stall + 1))
    eqn:Est; intros E; [discriminate E|].
  apply rbind_ok in E. destruct E as ([[x2 s2] more] & E2 & E3). cbn in E3.
  injection E3 as Ex Es2 _. subst x2 s2.
  exact (IH k F t1 (skipn (Z.to_nat used) din) _ x t' more Hc1 E2 Hx).
Qed.

End Step.

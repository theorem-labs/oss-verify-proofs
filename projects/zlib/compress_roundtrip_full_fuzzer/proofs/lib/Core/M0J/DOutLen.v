(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DOutLen — the deflate stream length law DH_LEN at RT's zops, from the OBud potential (              ,
                , r0, NEW;           s2: the memory-mode glue link,           's        s3 shape).

    [DH_LEN_P]:           's DH_LEN text, word for word (RtGlueIface r9 will carry it; this file re-points to the
    r9 name when r9 lays).
    [dh_reach_ob]: DhRt.dh_reach_rt, plus DOutLoop.obb at the bytes fed while they are under 2^32 (every harness
    setting: DM0InitAll.dm0_init_all and DOutStmt.ob_init at deflateInit2_'s state, DOutClose.ob_dh_step at a step).
    [obc_dstep_out]: a whole harness step keeps DOutLoop.obc at its end state, and the stream grows by the step's
    bytes (D4dRoom3.call_oi at each call).
    [dh_len_rt]: DH_LEN_P at zoRT for [dh_reach_ob]: the step's end state has OBud, so its total_out (the stream's
    length, DhCls.Reach and DOutStmt.rtout) plus 2^17 is below 2^64.
    [dh_ob_len]: DH_INIT, DH_STEP, DH_CNT and DH_LEN_P for the same reach [dh_reach_ob].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.
    [14] unit-d            (RT_MODEL14, the rt14 tree): the 1.4 twin IN PLACE, as        's fb14 port of
    DOutLoop / DOutStmt / DOutClose: the call and step are D4d14's at RtDeflate14.deflate (the 1.4 tree's
    DOutLoop.obc_call / DOutClose.obc_call_c / ob_dh_step are stated there), D4dRoom3.call_oi is
    D4d14Calls.call_oi14, and the zops is DhRt14.zo14RT (rt_dcall14 at D4d14Twin.deflate14c, which is
    RtDeflate14.deflate by RtDeflate14.deflate_tw); INIT / STEP / CNT are DhRt14b.dh14_init / DhRt14.dh_step14_rt /
    DhRt14b.dh14_cnt.  Edits marked [14]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop Core.ZL2.RtGlueIface
  Core.ZL2.D4dLoop Core.ZL2.D4dExit Core.ZL2.D4dRoom3 Core.ZL2.DhCls Core.ZL2.DhRt Core.ZL2.DhStart
  Core.ZL2.D3bL0Start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.RtDeflate14
  Core.ZL2.D4d14Calls Core.ZL2.D4d14Twin Core.ZL2.DhRt14 Core.ZL2.DhRt14b.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DOutLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutClose.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0InitAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZero.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. The law (                  s3, word for word) *)

Definition DH_LEN_P (zo : RtLoop.zops) (dh_reach : Core.ZL2.RtGlueIface.DH_REACH zo) : Prop :=
  forall st s fed out p room fl fuel x s' o,
    Core.ZL2.RtGlueIface.harness_set st -> dh_reach st s fed out -> Core.ZL2.RtGlueIface.harness_dstep p room fl ->
    RtLoop.rlen (fed ++ p) < 2 ^ 32 ->
    Core.ZL2.RtGlueIface.dstep_only zo fuel s p fl (RtLoop.droom fl room) 0 = RtLoop.ROk (x, s', o) ->
    RtLoop.rlen (out ++ o) <= 2 ^ 64 - 6.

Lemma rlen_app : forall a b : list Z, RtLoop.rlen (a ++ b) = RtLoop.rlen a + RtLoop.rlen b.
Proof. intros a b. unfold RtLoop.rlen. rewrite length_app. lia. Qed.

(** ** 2. A whole step keeps obc, and the stream grows by the step's bytes *)

Section Step.
Variable fl R : Z.
Hypothesis HR : 1 <= R <= 65536.
Hypothesis HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= R.
Hypothesis Hfl : 0 <= fl <= 5.

(** one call: the stream it returns is what it appended *)
Lemma obc_call_out : forall k F t din c t1 used made, obc fl k F t din ->
  D4d14.rt_dcall14 RtDeflate14.deflate t din R fl = (c, t1, used, made) ->   (* [14] *)
  PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t1) = PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t) ++ made.
Proof.
  intros k F t din c t1 used made Hc E.
  pose proof Hc as ((sa & Hdm) & _ & _ & _ & _ & _ & _ & _).
  unfold D4d14.rt_dcall14 in E.   (* [14] *)
  destruct (RtDeflate14.deflate fl (RtSession.next_call_rt t din R)) as [c2 t2|] eqn:Ed2.   (* [14] *)
  2:{ injection E as _ <- _ <-. rewrite app_nil_r. reflexivity. }
  injection E as _ Et2 _ Em. subst t2.
  pose proof Hdm as (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel Hm
    Hem) as (Ri & Rg).
  destruct (D4d14Calls.call_oi14 fl (RtSession.next_call_rt t din R) c2 t1 Ri Rg ltac:(cbn; lia) Ed2)   (* [14] *)
    as ((mo & Hmo) & _ & _).
  change (PngModel.Deflate.zs_out (PngModel.Deflate.d_strm (RtSession.next_call_rt t din R))) with
    (PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t)) in Hmo.
  rewrite <- Em, Hmo. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem obc_dstep_out : forall fuel k F t din stall x t' o, obc fl k F t din ->
  D4d14.rt_dstep14 RtDeflate14.deflate fuel t din fl R stall = RtLoop.ROk (x, t', o) ->   (* [14] *)
  (exists k' din', obc fl k' F t' din') /\ PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t') =
    PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t) ++ o.
Proof using fl R HR HR7 Hfl.
  induction fuel as [|fuel IH]; intros k F t din stall x t' o Hc E; [discriminate E|].
  cbn [D4d14.rt_dstep14] in E.   (* [14] *)
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate t din R fl) as [[[ret t1] used] made] eqn:Ec.   (* [14] *)
  pose proof (DOutClose.obc_call_c fl R HR HR7 Hfl k F t din ret t1 used made Hc Ec) as Hc1.
  pose proof (obc_call_out k F t din ret t1 used made Hc Ec) as Ho1.
  apply rbind_ok in E. destruct E as ([] & _ & E). cbv beta zeta in E.
  revert E. destruct (ret =? RtLoop.RZ_STREAM_END) eqn:Es; intros E.
  { injection E as <- <- <-. split; [exists k, (skipn (Z.to_nat used) din); exact Hc1 | exact Ho1]. }
  revert E. destruct (negb (fl =? RtLoop.RZ_FINISH) && RtLoop.is_nil (skipn (Z.to_nat used) din)
            && negb (RtLoop.rlen made =? R)) eqn:Eb; intros E.
  { injection E as <- <- <-. split; [exists k, (skipn (Z.to_nat used) din); exact Hc1 | exact Ho1]. }
  revert E. destruct (RtLoop.RT_STALL_MAX <? (if negb (RtLoop.rlen made =? 0) || negb (used =? 0) then 0 else stall +
    1))
    eqn:Est; intros E; [discriminate E|].
  apply rbind_ok in E. destruct E as ([[x2 s2] more] & E2 & E3). cbn in E3.
  injection E3 as Ex Es2 Eo. subst x2 s2 o.
  destruct (IH k F t1 (skipn (Z.to_nat used) din) _ x t' more Hc1 E2) as (Hk' & Ho2).
  split; [exact Hk'|]. rewrite Ho2, Ho1, app_assoc. reflexivity.
Qed.

(** the end state's stream is below 2^64 - 2^17 *)
Lemma obc_out_bound : forall k F t din, obc fl k F t din ->
  Chunk.zlen (PngModel.Deflate.zs_out (PngModel.Deflate.d_strm t)) + 2 ^ 17 < 2 ^ 64.
Proof.
  intros k F t din (_ & HO & Hk & _ & (extra & Ed & _) & HF & _ & HF32).
  assert (Le : Chunk.zlen din = Chunk.zlen (PngModel.Deflate.zs_in (PngModel.Deflate.d_strm t)) + Chunk.zlen extra)
    by (rewrite Ed; unfold Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= Chunk.zlen extra) by (unfold Chunk.zlen; lia).
  pose proof (DOutStmt.ob_bound k fl t 0 HO ltac:(lia) ltac:(lia) ltac:(lia)) as B.
  destruct HO as (O & _). unfold DOutStmt.rtout in O. rewrite O in B. lia.
Qed.

End Step.

(** ** 3. The reach: dh_reach_rt plus obb under 2^32 bytes fed *)

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition zo : RtLoop.zops := DhRt14.zo14RT IS ii ic ie iti ito cu.   (* [14] *)

Definition dh_reach_ob (st : RtLoop.rt_settings) (s : PngModel.Deflate.DSt) (fed out : list Z) : Prop :=
  DhRt.dh_reach_rt st s fed out /\ (RtLoop.rlen fed < 2 ^ 32 -> obb (RtLoop.rlen fed) s).

(** dh_reach_rt's stream is the bytes written *)
Lemma reach_out : forall st s fed out, DhRt.dh_reach_rt st s fed out -> PngModel.Deflate.zs_out (PngModel.Deflate.d_strm
  s) = out.
Proof.
  intros st s fed out H. unfold DhRt.dh_reach_rt in H. cbv zeta in H.
  repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    destruct H as (_ & _ & _ & Eo & _); exact Eo.
Qed.

(** deflateInit2_ at every harness setting: obb 0 *)
Lemma obb_init_all : forall st, Core.ZL2.RtGlueIface.harness_set st -> forall s0,
  DhRt.rt_dinit (RtLoop.s_level st) (RtLoop.s_wbits st) (RtLoop.s_mem st) (RtLoop.s_strategy st) = (RtLoop.RZ_OK, s0) ->
    obb 0 s0.
Proof.
  intros st Hst s0 E.
  pose proof (DhRt.wb_ok_of_set st Hst) as Hw.
  pose proof Hst as ((Hl1 & Hl2) & (Hs1 & Hs2) & _ & _ & _ & Hm & _).
  assert (Hzl : 0 <= Chunk.zdefl_level (RtLoop.s_level st) <= 9)
    by (unfold Chunk.zdefl_level; destruct (Z.eqb_spec (RtLoop.s_level st) (-1)); lia).
  unfold DhRt.rt_dinit, PngModel.Deflate.defl_new in E.
  rewrite (DhStart.init2_ok (RtLoop.s_level st) (RtLoop.s_wbits st) (RtLoop.s_mem st) (RtLoop.s_strategy st) Hw Hm
             ltac:(lia) ltac:(lia)) in E.
  injection E as E. subst s0.
  pose proof (DhStart.m1_w_range (RtLoop.s_wbits st) Hw) as Hw9.
  assert (Hwr : 0 <= M1Session.m1_wrap (RtLoop.s_wbits st) <= 2)
    by (unfold M1Session.m1_wrap; destruct (RtLoop.s_wbits st <? 0); [lia|]; destruct (15 <? RtLoop.s_wbits st); lia).
  assert (Hsg : 0 <= RtLoop.s_strategy st <= 4) by lia.
  split; [eexists; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0InitAll.dm0_init_all
                            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DZero.G0
                              (M1Session.m1_wrap (RtLoop.s_wbits st))
                            (M1Session.m1_w (RtLoop.s_wbits st)) (RtLoop.s_mem st) (Chunk.zdefl_level (RtLoop.s_level
                              st))
                            (RtLoop.s_strategy st) Hwr Hw9 Hm Hzl Hsg)|].
  split; [reflexivity|]. split; [reflexivity|].
  exists 0, 0. split; [lia | apply DOutStmt.ob_init].
Qed.

Lemma dh_init_ob : Core.ZL2.RtGlueIface.DH_INIT zo dh_reach_ob.
Proof.
  intros st Hst.
  destruct (DhRt14b.dh14_init IS ii ic ie iti ito cu (DhStart.dh_start_of D3bL0Start.l0_start) st Hst)   (* [14] *)
    as (s0 & E0 & R0).
  exists s0. split; [exact E0|]. split; [exact R0|].
  intros _. change (RtLoop.rlen []) with 0.
  exact (obb_init_all st Hst s0 E0).
Qed.

Lemma dh_step_ob : Core.ZL2.RtGlueIface.DH_STEP zo dh_reach_ob.
Proof.
  (* [14] the goal and DhRt14's step are BOTH moved to the record at RtDeflate14.deflate first (deflate_tw), so no
     term of the proof meets a projection of zo14RT (deflate14c) where one of that record is expected: the kernel
     compares two such projections structurally, unfolds both deflate functions, and does not finish *)
  pose proof (DhRt14.dh_step14_rt IS ii ic ie iti ito cu) as D.   (* [14] *)
  unfold zo, DhRt14.zo14RT in *. rewrite <- RtDeflate14.deflate_tw in *.   (* [14] *)
  intros st s fed out p room fl Hst (R0 & Hob) Hh.
  destruct (D st s fed out p room fl Hst R0 Hh) as (fuel & x & s' & o & E & Hbrk & Hend).   (* [14] *)
  exists fuel, x, s', o. split; [exact E|]. split; [|exact Hend].
  intros Hx. destruct (Hbrk Hx) as (R1 & Hfp). split; [|exact Hfp]. split; [exact R1|].
  intros Hlt. rewrite rlen_app in Hlt |- *.
  assert (Lp : 0 <= RtLoop.rlen p) by (unfold RtLoop.rlen; lia).
  subst x.
  exact (DOutClose.ob_dh_step IS _ _ _ _ ii ic ie iti ito _ _ cu fuel (RtLoop.rlen fed) s p room fl s' o
           (Hob ltac:(lia)) Hh Hlt E).
Qed.

Lemma dh_cnt_ob : Core.ZL2.RtGlueIface.DH_CNT zo dh_reach_ob.
Proof. intros st s fed out (R0 & _). exact (DhRt14b.dh14_cnt IS ii ic ie iti ito cu st s fed out R0). Qed.   (* [14] *)

(** ** 4. The law at the instance *)

Theorem dh_len_rt : DH_LEN_P zo dh_reach_ob.
Proof.
  (* [14] the goal moves to the record at RtDeflate14.deflate BEFORE intros (see dh_step_ob), so s' is born at it *)
  unfold DH_LEN_P, zo, DhRt14.zo14RT. rewrite <- RtDeflate14.deflate_tw.   (* [14] *)
  intros st s fed out p room fl fuel x s' o Hst (R0 & Hob) Hh Hlt E.
  rewrite D4d14.dstep14_rt in E.   (* [14] *)
  rewrite rlen_app in Hlt.
  assert (Lp : 0 <= RtLoop.rlen p) by (unfold RtLoop.rlen; lia).
  pose proof (Hob ltac:(lia)) as Hb.
  destruct Hh as (Hp & Hroom & Hfl).
  unfold RtLoop.RT_PIECE_MAX in *.
  assert (Lpz : RtLoop.rlen p = Chunk.zlen p) by reflexivity.
  assert (Hf5 : 0 <= fl <= 5 /\ Chunk.zlen p <= 65536 /\ (fl <> 4 -> 1 <= Chunk.zlen p)).
  { destruct Hfl as [(Hin & L1 & L2) | (F4 & L2)].
    - cbn [In] in Hin. unfold RtLoop.RZ_NO_FLUSH, RtLoop.RZ_PARTIAL_FLUSH, RtLoop.RZ_SYNC_FLUSH,
        RtLoop.RZ_FULL_FLUSH, RtLoop.RZ_BLOCK in Hin.
      rewrite <- Lpz. split; [lia|]. split; [lia | intros _; lia].
    - unfold RtLoop.RZ_FINISH in F4. rewrite <- Lpz. split; [lia|]. split; [lia | intros N; lia]. }
  destruct Hf5 as (Hf5 & Hlp & Hp1).
  assert (HR : 1 <= RtLoop.droom fl room <= 65536) by (unfold RtLoop.droom; destruct (_ && _); lia).
  assert (HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= RtLoop.droom fl room).
  { intros Hm. unfold RtLoop.droom.
    assert (Em : ((fl =? RtLoop.RZ_PARTIAL_FLUSH) || (fl =? RtLoop.RZ_SYNC_FLUSH) || (fl =? RtLoop.RZ_FULL_FLUSH)) =
      true)
      by (unfold RtLoop.RZ_PARTIAL_FLUSH, RtLoop.RZ_SYNC_FLUSH, RtLoop.RZ_FULL_FLUSH;
          destruct Hm as [-> | [-> | ->]]; reflexivity).
    rewrite Em. cbn [andb]. destruct (room <? 7) eqn:Er; [lia | apply Z.ltb_ge in Er; lia]. }
  rewrite Lpz in Hlt.
  destruct (obc_start fl (RtLoop.rlen fed) s p Hb Hp Hlp Hp1 Hlt) as (k & Hc).
  destruct (obc_dstep_out fl (RtLoop.droom fl room) HR HR7 Hf5 fuel k _ s p 0 x s' o Hc E) as ((k' & din' & Hc') & Ho).
  pose proof (obc_out_bound fl k' _ s' din' Hc') as B.
  rewrite Ho, (reach_out st s fed out R0) in B.
  change (RtLoop.rlen (out ++ o)) with (Chunk.zlen (out ++ o)). lia.
Qed.

(** ** 5. The bundle: one reach for DH_INIT, DH_STEP, DH_CNT and DH_LEN *)

Theorem dh_ob_len : exists dh_reach : Core.ZL2.RtGlueIface.DH_REACH zo,
  Core.ZL2.RtGlueIface.DH_INIT zo dh_reach /\ Core.ZL2.RtGlueIface.DH_STEP zo dh_reach /\ Core.ZL2.RtGlueIface.DH_CNT zo
    dh_reach /\ DH_LEN_P zo dh_reach.
Proof.
  exists dh_reach_ob. split; [exact dh_init_ob|]. split; [exact dh_step_ob|]. split; [exact dh_cnt_ob|].
  exact dh_len_rt.
Qed.

End Zo.

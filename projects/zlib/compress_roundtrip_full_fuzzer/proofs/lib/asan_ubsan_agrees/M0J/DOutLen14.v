(** * M0J.DOutLen14 — DH_LEN at zlib 1.4's RT zops (DhRt14.zo14RT), by transfer through D4d14's twin property
      (              ,           , r0, NEW;            the 1.4 measure).

    No OBud twin over the 1.4 deflate is needed.  D4d14Twin.tw14c says every 1.4 call answers what RT's call
    answers, or it is the one FINISH arm where RT answers Z_OK and 1.4 answers Z_STREAM_END on RT's end state with
    last_flush reset.  So along a 1.4 step every call is an RT call (DOutLoop.obc_call keeps obc), except possibly the
    last, which ends the step on RT's call result: the bound and the stream come from RT's call there.
    [obc_dstep14_out]: the stream grows by the step's bytes, its length plus 2^17 is below 2^64 at the end, and a
    break lands in obb.
    [dh_len_rt14]: DM0Len.DH_LEN_P at zo14RT for DOutLen.dh_reach_ob; [dh_ob_len14]: the bundle for that reach.
    r1 (unit-d,           ;           s2, the model choice (a)): DOutLoop / DOutClose state the 1.4 twin call since
                , so [obc_dstep14_out] no longer goes through RT's 1.3.1 call (D4d14Twin.tw14c and the FINISH arm are
    gone).  Each call is the twin call at RtDeflate14.deflate (RtDeflate14.deflate_tw turns TW.deflate14c into it),
    [OCl.obc_call_c] keeps obc on it, and the NEW [obc_call_out14] (r0's DOutLen.obc_call_out over
    D4d14Calls.call_oi14) gives its bytes.  The statements of r0 are unchanged.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkit.
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4d14 ubsan_agrees.ZL2.D4d14Twin ubsan_agrees.ZL2.DhRt ubsan_agrees.ZL2.DhRt14 ubsan_agrees.ZL2.DhRt14b
  ubsan_agrees.ZL2.DhStart ubsan_agrees.ZL2.D3bL0Start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2.D4d14Calls ubsan_agrees.ZL2.RtDeflate14.   (* r1 *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DTinRTG.   (* r1 *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutClose.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutLen.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkit.slia_W5R_P_Z_dkit. (* slia pin (        applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module RD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Module RC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Module OCl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutClose.
Module OL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DOutLen.
Module GI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.
Module RL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.
Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt.
Module D14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D4d14.
Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D4d14Twin.

(** ** 1. A 1.4 step from obc *)

Section Step.
Variable fl R : Z.
Hypothesis HR : 1 <= R <= 65536.
Hypothesis HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= R.
Hypothesis Hfl : 0 <= fl <= 5.

Lemma setlf_out : forall lf t, RD.zs_out (RD.d_strm (RD.setD_lastflush lf t)) = RD.zs_out (RD.d_strm t).
Proof. intros lf t. destruct t. reflexivity. Qed.

(** r1: one twin call: the stream it returns is what it appended (r0's DOutLen.obc_call_out, at the twin call) *)
Lemma obc_call_out14 : forall k F t din c t1 used made, obc fl k F t din ->
  D14.rt_dcall14 RtDeflate14.deflate t din R fl = (c, t1, used, made) ->
  RD.zs_out (RD.d_strm t1) = RD.zs_out (RD.d_strm t) ++ made.
Proof.
  intros k F t din c t1 used made Hc E.
  pose proof Hc as ((sa & Hdm) & _ & _ & _ & _ & _ & _ & _).
  unfold D14.rt_dcall14 in E.
  destruct (RtDeflate14.deflate fl (RtSession.next_call_rt t din R)) as [c2 t2|] eqn:Ed2.
  2:{ injection E as _ <- _ <-. rewrite app_nil_r. reflexivity. }
  injection E as _ Et2 _ Em. subst t2.
  pose proof Hdm as (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel Hm Hem) as (Ri & Rg).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D4d14Calls.call_oi14 fl (RtSession.next_call_rt t din R) c2 t1
              Ri Rg ltac:(cbn; lia) Ed2) as ((mo & Hmo) & _ & _).
  change (RD.zs_out (RD.d_strm (RtSession.next_call_rt t din R))) with (RD.zs_out (RD.d_strm t)) in Hmo.
  rewrite <- Em, Hmo. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem obc_dstep14_out : forall fuel k F t din stall x t' o, obc fl k F t din ->
  D14.rt_dstep14 TW.deflate14c fuel t din fl R stall = RL.ROk (x, t', o) ->
  RD.zs_out (RD.d_strm t') = RD.zs_out (RD.d_strm t) ++ o
  /\ RC.zlen (RD.zs_out (RD.d_strm t')) + 2 ^ 17 < 2 ^ 64
  /\ (x = RL.DXBreak -> obb F t').
Proof using fl R HR HR7 Hfl.
  induction fuel as [|fuel IH]; intros k F t din stall x t' o Hc E; [discriminate E|].
  cbn [D14.rt_dstep14] in E.
  destruct (D14.rt_dcall14 TW.deflate14c t din R fl) as [[[ret t1] used] made] eqn:Ec.
  assert (Ec' : D14.rt_dcall14 RtDeflate14.deflate t din R fl = (ret, t1, used, made))
    by (rewrite RtDeflate14.deflate_tw; exact Ec).
  pose proof (OCl.obc_call_c fl R HR HR7 Hfl k F t din ret t1 used made Hc Ec') as Hc1.
  pose proof (obc_call_out14 k F t din ret t1 used made Hc Ec') as Ho1.
  apply rbind_ok in E. destruct E as ([] & _ & E). cbv beta zeta in E.
  revert E. destruct (ret =? RL.RZ_STREAM_END) eqn:Es; intros E.
  { injection E as <- <- <-. split; [exact Ho1|].
    split; [exact (OL.obc_out_bound fl k F t1 _ Hc1) | intros D; discriminate D]. }
  revert E. destruct (negb (fl =? RL.RZ_FINISH) && RL.is_nil (skipn (Z.to_nat used) din)
            && negb (RL.rlen made =? R)) eqn:Eb; intros E.
  { injection E as <- <- <-. split; [exact Ho1|].
    split; [exact (OL.obc_out_bound fl k F t1 _ Hc1)|]. intros _.
    apply andb_true_iff in Eb. destruct Eb as (Eb & _). apply andb_true_iff in Eb. destruct Eb as (Efin & En).
    apply negb_true_iff, Z.eqb_neq in Efin. unfold RL.RZ_FINISH in Efin.
    assert (E1 : skipn (Z.to_nat used) din = [])
      by (destruct (skipn (Z.to_nat used) din); [reflexivity | discriminate En]).
    rewrite E1 in Hc1. exact (obc_break fl k F t1 Hc1 Efin). }
  revert E. destruct (RL.RT_STALL_MAX <? (if negb (RL.rlen made =? 0) || negb (used =? 0) then 0 else stall + 1))
    eqn:Est; intros E; [discriminate E|].
  apply rbind_ok in E. destruct E as ([[x2 s2] more] & E2 & E3). cbn in E3.
  injection E3 as Ex Es2 Eo. subst x2 s2 o.
  destruct (IH k F t1 (skipn (Z.to_nat used) din) _ x t' more Hc1 E2) as (Ho2 & B2 & Br2).
  split; [rewrite Ho2, Ho1, app_assoc; reflexivity|]. split; [exact B2 | exact Br2].
Qed.

End Step.

(** ** 2. The instance at zo14RT *)

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition zo14 : RL.zops := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt14.zo14RT IS ii ic ie iti ito cu.

Lemma dstep14_eq : forall fuel s p fl R stall,
  GI.dstep_only zo14 fuel s p fl R stall = D14.rt_dstep14 TW.deflate14c fuel s p fl R stall.
Proof.
  intros. unfold zo14, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt14.zo14RT. apply D14.dstep14_rt.
Qed.

(** the step's room and flush facts, from the harness's step shape *)
Lemma step_facts : forall p room fl, GI.harness_dstep p room fl ->
  Forall (fun b => 0 <= b < 256) p /\ RC.zlen p <= 65536 /\ (fl <> 4 -> 1 <= RC.zlen p) /\ 0 <= fl <= 5
  /\ 1 <= RL.droom fl room <= 65536 /\ ((fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= RL.droom fl room).
Proof.
  intros p room fl (Hp & Hroom & Hfl).
  unfold RL.RT_PIECE_MAX in *.
  assert (Lpz : RL.rlen p = RC.zlen p) by reflexivity.
  assert (Hf5 : 0 <= fl <= 5 /\ RC.zlen p <= 65536 /\ (fl <> 4 -> 1 <= RC.zlen p)).
  { destruct Hfl as [(Hin & L1 & L2) | (F4 & L2)].
    - cbn [In] in Hin. unfold RL.RZ_NO_FLUSH, RL.RZ_PARTIAL_FLUSH, RL.RZ_SYNC_FLUSH,
        RL.RZ_FULL_FLUSH, RL.RZ_BLOCK in Hin.
      rewrite <- Lpz. split; [lia|]. split; [lia | intros _; lia].
    - unfold RL.RZ_FINISH in F4. rewrite <- Lpz. split; [lia|]. split; [lia | intros N; lia]. }
  destruct Hf5 as (Hf5 & Hlp & Hp1).
  split; [exact Hp|]. split; [exact Hlp|]. split; [exact Hp1|]. split; [exact Hf5|].
  split; [unfold RL.droom; destruct (_ && _); lia|].
  intros Hm. unfold RL.droom.
  assert (Em : ((fl =? RL.RZ_PARTIAL_FLUSH) || (fl =? RL.RZ_SYNC_FLUSH) || (fl =? RL.RZ_FULL_FLUSH)) = true)
    by (unfold RL.RZ_PARTIAL_FLUSH, RL.RZ_SYNC_FLUSH, RL.RZ_FULL_FLUSH;
        destruct Hm as [-> | [-> | ->]]; reflexivity).
  rewrite Em. cbn [andb]. destruct (room <? 7) eqn:Er; [lia | apply Z.ltb_ge in Er; lia].
Qed.

Lemma dh_init_ob14 : GI.DH_INIT zo14 OL.dh_reach_ob.
Proof.
  intros st Hst.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt14b.dh14_init IS ii ic ie iti ito cu
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhStart.dh_start_of
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3bL0Start.l0_start) st Hst) as (s0 & E0 & R0).
  exists s0. split; [exact E0|]. split; [exact R0|].
  intros _. change (RL.rlen []) with 0.
  exact (OL.obb_init_all st Hst s0 E0).
Qed.

Lemma dh_step_ob14 : GI.DH_STEP zo14 OL.dh_reach_ob.
Proof.
  intros st s fed out p room fl Hst (R0 & Hob) Hh.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt14.dh_step14_rt IS ii ic ie iti ito cu st s fed out p room fl
              Hst R0 Hh) as (fuel & x & s' & o & E & Hbrk & Hend).
  exists fuel, x, s', o. split; [exact E|]. split; [|exact Hend].
  intros Hx. destruct (Hbrk Hx) as (R1 & Hfp). split; [|exact Hfp]. split; [exact R1|].
  intros Hlt. rewrite OL.rlen_app in Hlt |- *.
  assert (Lp : 0 <= RL.rlen p) by (unfold RL.rlen; lia).
  destruct (step_facts p room fl Hh) as (Hp & Hlp & Hp1 & Hf5 & HR & HR7).
  change (RL.rlen p) with (RC.zlen p) in Hlt |- *.
  destruct (obc_start fl (RL.rlen fed) s p (Hob ltac:(change (RC.zlen p) with (RL.rlen p) in Hlt; lia)) Hp Hlp Hp1 Hlt)
    as (k & Hc).
  rewrite dstep14_eq in E.
  destruct (obc_dstep14_out fl (RL.droom fl room) HR HR7 Hf5 fuel k _ s p 0 x s' o Hc E) as (_ & _ & Hb).
  exact (Hb Hx).
Qed.

Lemma dh_cnt_ob14 : GI.DH_CNT zo14 OL.dh_reach_ob.
Proof.
  intros st s fed out (R0 & _).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt14b.dh14_cnt IS ii ic ie iti ito cu st s fed out R0).
Qed.

Theorem dh_len_rt14 : OL.DH_LEN_P zo14 OL.dh_reach_ob.
Proof.
  intros st s fed out p room fl fuel x s' o Hst (R0 & Hob) Hh Hlt E.
  rewrite dstep14_eq in E.
  rewrite OL.rlen_app in Hlt.
  assert (Lp : 0 <= RL.rlen p) by (unfold RL.rlen; lia).
  pose proof (Hob ltac:(lia)) as Hb.
  destruct (step_facts p room fl Hh) as (Hp & Hlp & Hp1 & Hf5 & HR & HR7).
  change (RL.rlen p) with (RC.zlen p) in Hlt.
  destruct (obc_start fl (RL.rlen fed) s p Hb Hp Hlp Hp1 Hlt) as (k & Hc).
  destruct (obc_dstep14_out fl (RL.droom fl room) HR HR7 Hf5 fuel k _ s p 0 x s' o Hc E) as (Ho & B & _).
  rewrite Ho, (OL.reach_out st s fed out R0) in B.
  change (RL.rlen (out ++ o)) with (RC.zlen (out ++ o)). lia.
Qed.

Theorem dh_ob_len14 : exists dh_reach : GI.DH_REACH zo14,
  GI.DH_INIT zo14 dh_reach /\ GI.DH_STEP zo14 dh_reach /\ GI.DH_CNT zo14 dh_reach /\ OL.DH_LEN_P zo14 dh_reach.
Proof.
  exists OL.dh_reach_ob. split; [exact dh_init_ob14|]. split; [exact dh_step_ob14|]. split; [exact dh_cnt_ob14|].
  exact dh_len_rt14.
Qed.

End Zo.

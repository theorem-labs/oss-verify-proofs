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

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5B.SliaPin.S_W5R_P_Z_dkit.
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D4d14 asan_agrees.ZL2.D4d14Twin asan_agrees.ZL2.DhRt asan_agrees.ZL2.DhRt14 asan_agrees.ZL2.DhRt14b
  asan_agrees.ZL2.DhStart asan_agrees.ZL2.D3bL0Start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14Calls RtDeflate14.   (* r1 *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.   (* r1 *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutClose.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5B.SliaPin.S_W5R_P_Z_dkit.slia_W5R_P_Z_dkit. (* slia pin (        applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module RC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module OCl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutClose expanded *)
(* kitfix4 alias stage: Module OL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen expanded *)
(* kitfix4 alias stage: Module GI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtGlueIface expanded *)
(* kitfix4 alias stage: Module RL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt expanded *)
(* kitfix4 alias stage: Module D14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14 expanded *)
(* kitfix4 alias stage: Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin expanded *)

(** ** 1. A 1.4 step from obc *)

Section Step.
Variable fl R : Z.
Hypothesis HR : 1 <= R <= 65536.
Hypothesis HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= R.
Hypothesis Hfl : 0 <= fl <= 5.

Lemma setlf_out : forall lf t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.setD_lastflush lf t)) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t).
Proof. intros lf t. destruct t. reflexivity. Qed.

(** r1: one twin call: the stream it returns is what it appended (r0's DOutLen.obc_call_out, at the twin call) *)
Lemma obc_call_out14 : forall k F t din c t1 used made, obc fl k F t din ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 RtDeflate14.deflate t din R fl = (c, t1, used, made) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t1) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t) ++ made.
Proof.
  intros k F t din c t1 used made Hc E.
  pose proof Hc as ((sa & Hdm) & _ & _ & _ & _ & _ & _ & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 in E.
  destruct (RtDeflate14.deflate fl (RtSession.next_call_rt t din R)) as [c2 t2|] eqn:Ed2.
  2:{ injection E as _ <- _ <-. rewrite app_nil_r. reflexivity. }
  injection E as _ Et2 _ Em. subst t2.
  pose proof Hdm as (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel Hm Hem) as (Ri & Rg).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Calls.call_oi14 fl (RtSession.next_call_rt t din R) c2 t1
              Ri Rg ltac:(cbn; lia) Ed2) as ((mo & Hmo) & _ & _).
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm (RtSession.next_call_rt t din R))) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t)) in Hmo.
  rewrite <- Em, Hmo. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem obc_dstep14_out : forall fuel k F t din stall x t' o, obc fl k F t din ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dstep14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c fuel t din fl R stall = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.ROk (x, t', o) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t') = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t) ++ o
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t')) + 2 ^ 17 < 2 ^ 64
  /\ (x = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.DXBreak -> obb F t').
Proof using fl R HR HR7 Hfl.
  induction fuel as [|fuel IH]; intros k F t din stall x t' o Hc E; [discriminate E|].
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dstep14] in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c t din R fl) as [[[ret t1] used] made] eqn:Ec.
  assert (Ec' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 RtDeflate14.deflate t din R fl = (ret, t1, used, made))
    by (rewrite RtDeflate14.deflate_tw; exact Ec).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutClose.obc_call_c fl R HR HR7 Hfl k F t din ret t1 used made Hc Ec') as Hc1.
  pose proof (obc_call_out14 k F t din ret t1 used made Hc Ec') as Ho1.
  apply rbind_ok in E. destruct E as ([] & _ & E). cbv beta zeta in E.
  revert E. destruct (ret =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_STREAM_END) eqn:Es; intros E.
  { injection E as <- <- <-. split; [exact Ho1|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.obc_out_bound fl k F t1 _ Hc1) | intros D; discriminate D]. }
  revert E. destruct (negb (fl =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FINISH) && OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.is_nil (skipn (Z.to_nat used) din)
            && negb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen made =? R)) eqn:Eb; intros E.
  { injection E as <- <- <-. split; [exact Ho1|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.obc_out_bound fl k F t1 _ Hc1)|]. intros _.
    apply andb_true_iff in Eb. destruct Eb as (Eb & _). apply andb_true_iff in Eb. destruct Eb as (Efin & En).
    apply negb_true_iff, Z.eqb_neq in Efin. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FINISH in Efin.
    assert (E1 : skipn (Z.to_nat used) din = [])
      by (destruct (skipn (Z.to_nat used) din); [reflexivity | discriminate En]).
    rewrite E1 in Hc1. exact (obc_break fl k F t1 Hc1 Efin). }
  revert E. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RT_STALL_MAX <? (if negb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen made =? 0) || negb (used =? 0) then 0 else stall + 1))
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

Definition zo14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.zops := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt14.zo14RT IS ii ic ie iti ito cu.

Lemma dstep14_eq : forall fuel s p fl R stall,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.dstep_only zo14 fuel s p fl R stall = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dstep14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c fuel s p fl R stall.
Proof.
  intros. unfold zo14, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt14.zo14RT. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.dstep14_rt.
Qed.

(** the step's room and flush facts, from the harness's step shape *)
Lemma step_facts : forall p room fl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.harness_dstep p room fl ->
  Forall (fun b => 0 <= b < 256) p /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p <= 65536 /\ (fl <> 4 -> 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p) /\ 0 <= fl <= 5
  /\ 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom fl room <= 65536 /\ ((fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom fl room).
Proof.
  intros p room fl (Hp & Hroom & Hfl).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RT_PIECE_MAX in *.
  assert (Lpz : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p) by reflexivity.
  assert (Hf5 : 0 <= fl <= 5 /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p <= 65536 /\ (fl <> 4 -> 1 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p)).
  { destruct Hfl as [(Hin & L1 & L2) | (F4 & L2)].
    - cbn [In] in Hin. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_NO_FLUSH, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_PARTIAL_FLUSH, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_SYNC_FLUSH,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FULL_FLUSH, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_BLOCK in Hin.
      rewrite <- Lpz. split; [lia|]. split; [lia | intros _; lia].
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FINISH in F4. rewrite <- Lpz. split; [lia|]. split; [lia | intros N; lia]. }
  destruct Hf5 as (Hf5 & Hlp & Hp1).
  split; [exact Hp|]. split; [exact Hlp|]. split; [exact Hp1|]. split; [exact Hf5|].
  split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom; destruct (_ && _); lia|].
  intros Hm. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom.
  assert (Em : ((fl =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_PARTIAL_FLUSH) || (fl =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_SYNC_FLUSH) || (fl =? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FULL_FLUSH)) = true)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_PARTIAL_FLUSH, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_SYNC_FLUSH, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_FULL_FLUSH;
        destruct Hm as [-> | [-> | ->]]; reflexivity).
  rewrite Em. cbn [andb]. destruct (room <? 7) eqn:Er; [lia | apply Z.ltb_ge in Er; lia].
Qed.

Lemma dh_init_ob14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_INIT zo14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.dh_reach_ob.
Proof.
  intros st Hst.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt14b.dh14_init IS ii ic ie iti ito cu
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhStart.dh_start_of
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D3bL0Start.l0_start) st Hst) as (s0 & E0 & R0).
  exists s0. split; [exact E0|]. split; [exact R0|].
  intros _. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen []) with 0.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.obb_init_all st Hst s0 E0).
Qed.

Lemma dh_step_ob14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_STEP zo14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.dh_reach_ob.
Proof.
  intros st s fed out p room fl Hst (R0 & Hob) Hh.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt14.dh_step14_rt IS ii ic ie iti ito cu st s fed out p room fl
              Hst R0 Hh) as (fuel & x & s' & o & E & Hbrk & Hend).
  exists fuel, x, s', o. split; [exact E|]. split; [|exact Hend].
  intros Hx. destruct (Hbrk Hx) as (R1 & Hfp). split; [|exact Hfp]. split; [exact R1|].
  intros Hlt. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.rlen_app in Hlt |- *.
  assert (Lp : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen; lia).
  destruct (step_facts p room fl Hh) as (Hp & Hlp & Hp1 & Hf5 & HR & HR7).
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p) in Hlt |- *.
  destruct (obc_start fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen fed) s p (Hob ltac:(change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p) in Hlt; lia)) Hp Hlp Hp1 Hlt)
    as (k & Hc).
  rewrite dstep14_eq in E.
  destruct (obc_dstep14_out fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom fl room) HR HR7 Hf5 fuel k _ s p 0 x s' o Hc E) as (_ & _ & Hb).
  exact (Hb Hx).
Qed.

Lemma dh_cnt_ob14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_CNT zo14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.dh_reach_ob.
Proof.
  intros st s fed out (R0 & _).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt14b.dh14_cnt IS ii ic ie iti ito cu st s fed out R0).
Qed.

Theorem dh_len_rt14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.DH_LEN_P zo14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.dh_reach_ob.
Proof.
  intros st s fed out p room fl fuel x s' o Hst (R0 & Hob) Hh Hlt E.
  rewrite dstep14_eq in E.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.rlen_app in Hlt.
  assert (Lp : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen; lia).
  pose proof (Hob ltac:(lia)) as Hb.
  destruct (step_facts p room fl Hh) as (Hp & Hlp & Hp1 & Hf5 & HR & HR7).
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen p) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen p) in Hlt.
  destruct (obc_start fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen fed) s p Hb Hp Hlp Hp1 Hlt) as (k & Hc).
  destruct (obc_dstep14_out fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom fl room) HR HR7 Hf5 fuel k _ s p 0 x s' o Hc E) as (Ho & B & _).
  rewrite Ho, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.reach_out st s fed out R0) in B.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen (out ++ o)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen (out ++ o)). lia.
Qed.

Theorem dh_ob_len14 : exists dh_reach : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_REACH zo14,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_INIT zo14 dh_reach /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_STEP zo14 dh_reach /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_CNT zo14 dh_reach /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.DH_LEN_P zo14 dh_reach.
Proof.
  exists OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLen.dh_reach_ob. split; [exact dh_init_ob14|]. split; [exact dh_step_ob14|]. split; [exact dh_cnt_ob14|].
  exact dh_len_rt14.
Qed.

End Zo.

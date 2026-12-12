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
    r14 (unit-d,           ;           s2, the model choice (a)): a 1.4 world states DH_LEN over the 1.4 model only,
    M0J.DOutLen14's [dh_ob_len14] at DhRt14.zo14RT.  This file keeps the model-independent pieces DOutLen14 reads:
    [DH_LEN_P], [rlen_app], [obc_out_bound], [dh_reach_ob], [reach_out], [obb_init_all].  CUT: the 1.3.1 step lemmas
    [obc_call_out] / [obc_dstep_out] and the zoRT instance ([zo], [dh_init_ob], [dh_step_ob], [dh_cnt_ob],
    [dh_len_rt], [dh_ob_len]).  They fed 1.3.1 call facts to DOutLoop / DOutClose, whose lemmas state the 1.4 twin
    call since             , and no conversion between the two models exists (the 1800 s hang at r0's l.89).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D4dExit asan_agrees.ZL2.D4dRoom3 asan_agrees.ZL2.DhCls asan_agrees.ZL2.DhRt asan_agrees.ZL2.DhStart
  asan_agrees.ZL2.D3bL0Start.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutClose.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0InitAll.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.slia_W5R_P_Z_dkit. (* slia pin (        applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module RC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module OS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt expanded *)
(* kitfix4 alias stage: Module OCl := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutClose expanded *)
(* kitfix4 alias stage: Module GI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtGlueIface expanded *)
(* kitfix4 alias stage: Module RL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop expanded *)
(* kitfix4 alias stage: Module DR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt expanded *)
(* kitfix4 alias stage: Module DS0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhStart expanded *)
(* kitfix4 alias stage: Module M1S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.J2M1.M1Session expanded *)

(** ** 1. The law (                  s3, word for word) *)

Definition DH_LEN_P (zo : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.zops) (dh_reach : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.DH_REACH zo) : Prop :=
  forall st s fed out p room fl fuel x s' o,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.harness_set st -> dh_reach st s fed out -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.harness_dstep p room fl ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen (fed ++ p) < 2 ^ 32 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.dstep_only zo fuel s p fl (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.droom fl room) 0 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.ROk (x, s', o) ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen (out ++ o) <= 2 ^ 64 - 6.

Lemma rlen_app : forall a b : list Z, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen (a ++ b) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen a + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen b.
Proof. intros a b. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen. rewrite length_app. lia. Qed.

(** ** 2. A whole step keeps obc, and the stream grows by the step's bytes *)

Section Step.
Variable fl R : Z.
Hypothesis HR : 1 <= R <= 65536.
Hypothesis HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= R.
Hypothesis Hfl : 0 <= fl <= 5.

(** the end state's stream is below 2^64 - 2^17 *)
Lemma obc_out_bound : forall k F t din, obc fl k F t din ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t)) + 2 ^ 17 < 2 ^ 64.
Proof.
  intros k F t din (_ & HO & Hk & _ & (extra & Ed & _) & HF & _ & HF32).
  assert (Le : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen din = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm t)) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen extra)
    by (rewrite Ed; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen extra) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zlen; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.ob_bound k fl t 0 HO ltac:(lia) ltac:(lia) ltac:(lia)) as B.
  destruct HO as (O & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.rtout in O. rewrite O in B. lia.
Qed.

End Step.

(** ** 3. The reach: dh_reach_rt plus obb under 2^32 bytes fed *)

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition dh_reach_ob (st : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rt_settings) (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) (fed out : list Z) : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.dh_reach_rt st s fed out /\ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen fed < 2 ^ 32 -> obb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen fed) s).

(** dh_reach_rt's stream is the bytes written *)
Lemma reach_out : forall st s fed out, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.dh_reach_rt st s fed out -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm s) = out.
Proof.
  intros st s fed out H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.dh_reach_rt in H. cbv zeta in H.
  repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    destruct H as (_ & _ & _ & Eo & _); exact Eo.
Qed.

(** deflateInit2_ at every harness setting: obb 0 *)
Lemma obb_init_all : forall st, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGlueIface.harness_set st -> forall s0,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dinit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_level st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_mem st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_strategy st) = (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_OK, s0) -> obb 0 s0.
Proof.
  intros st Hst s0 E.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.wb_ok_of_set st Hst) as Hw.
  pose proof Hst as ((Hl1 & Hl2) & (Hs1 & Hs2) & _ & _ & _ & Hm & _).
  assert (Hzl : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_level st) <= 9)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level; destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_level st) (-1)); lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dinit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new in E.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhStart.init2_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_level st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_mem st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_strategy st) Hw Hm
             ltac:(lia) ltac:(lia)) in E.
  injection E as E. subst s0.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhStart.m1_w_range (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st) Hw) as Hw9.
  assert (Hwr : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.J2M1.M1Session.m1_wrap (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st) <= 2)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.J2M1.M1Session.m1_wrap; destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st <? 0); [lia|]; destruct (15 <? OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st); lia).
  assert (Hsg : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_strategy st <= 4) by lia.
  split; [eexists; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0InitAll.dm0_init_all
                            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.G0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.J2M1.M1Session.m1_wrap (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st))
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.J2M1.M1Session.m1_w (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_wbits st)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_mem st) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_level st))
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.s_strategy st) Hwr Hw9 Hm Hzl Hsg)|].
  split; [reflexivity|]. split; [reflexivity|].
  exists 0, 0. split; [lia | apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.ob_init].
Qed.

(* r14: the zoRT instance ([dh_init_ob], [dh_step_ob], [dh_cnt_ob], [dh_len_rt], [dh_ob_len]) is cut; the 1.4
   instance is M0J.DOutLen14.dh_ob_len14 at DhRt14.zo14RT. *)

End Zo.

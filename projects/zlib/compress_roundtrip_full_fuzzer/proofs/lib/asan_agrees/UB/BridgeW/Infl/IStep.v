(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(* U twin of                      (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                      (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IStep — one trip of the mode machine (pair I3, the step half).

    S5's [dispatch] is an [if] chain on the integer mode, RT's [inf_step] a [match] on the
    [Mode]; [hdr_rel] equates S5's mode with [m_val] of RT's, so the two select the same
    arm.  [trip_ok] is the union of the per-arm lemmas over the modes [imode] admits. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmHead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmGz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmType.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmStored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmCheck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmTable.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmLen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmLit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inv_mode : forall w q, inv w q -> IS.is_mode (IS.w_s w) = RI.m_val (RI.q_mode q).
Proof. intros w q [[Hrel _] _]. exact (proj1 (proj1 (proj1 Hrel))). Qed.

End RtBudS.
Ltac dispatch_to m :=
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch, IS.abind, IS.gs;
  match goal with H : IS.is_mode (IS.w_s ?w) = _ |- _ => rewrite H end;
  cbn [RI.m_val];
  cbv [IS.HEAD IS.FLAGS IS.TIME IS.OS IS.EXLEN IS.EXTRA IS.NAME IS.COMMENT IS.HCRC IS.DICTID
       IS.DICT IS.TYPE IS.TYPEDO IS.STORED IS.COPY_ IS.COPY IS.TABLE IS.LENLENS IS.CODELENS
       IS.LEN_ IS.LEN IS.LENEXT IS.DIST IS.DISTEXT IS.MATCH IS.LIT IS.CHECK IS.LENGTH IS.DONE
       IS.BAD IS.MEM];
  cbn [Z.eqb Pos.eqb].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem trip_ok : forall c w q,
  ctx_rel FL c -> inv w q ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.dispatch IS.ivar_ref FL w) (RI14.inf_step14 c q).
Proof.
  intros c w q Hc Hi.
  pose proof (inv_mode w q Hi) as Hm.
  pose proof Hi as [_ Hmd]. unfold imode in Hmd.
  unfold RI14.inf_step14. revert Hm Hmd.
  destruct (RI.q_mode q) eqn:E; intros Hm Hmd; cbv zeta in Hmd; try contradiction; dispatch_to E.
  - apply arm_HEAD_ok; assumption.
  - apply (arm_FLAGS_gz_ok c); assumption.
  - apply arm_DICTID_ok; assumption.
  - apply arm_TYPE_ok; assumption.
  - apply arm_TYPEDO_ok; [assumption | exact (proj1 Hi) | left; assumption].
  - apply arm_STORED_ok; assumption.
  - apply arm_COPY__ok; [exact (proj1 Hi) | assumption | exact Hmd].
  - apply arm_COPY_ok; [exact (proj1 Hi) | assumption | exact Hmd].
  - apply arm_TABLE_ok; assumption.
  - apply arm_LEN__ok; assumption.
  - apply arm_LEN_ok; assumption.
  - apply arm_MATCH_ok; assumption.
  - apply arm_LIT_ok; assumption.
  - apply arm_CHECK_ok; assumption.
Qed.

End RtBudS.

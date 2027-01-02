(*        2026-11-12 (minigzip at zlib 1.4, road (b')): trip_ok takes the premise [gate_ok q] (IGate: the state on
   which zlib 1.4's LEN gate and RT 1.3.1's agree) and concludes IGateOk.step_okg: the trip is lock-step, and RT's
   result keeps gate_ok (per arm: the IGate lemmas; TABLE, LEN_ and LEN carry it themselves).  RT's side is still
   1.3.1's inf_step.  Edits marked [14]. *)
(** * Bridge.Infl.IStep — one trip of the mode machine (pair I3, the step half).

    S5's [dispatch] is an [if] chain on the integer mode, RT's [inf_step] a [match] on the
    [Mode]; [hdr_rel] equates S5's mode with [m_val] of RT's, so the two select the same
    arm.  [trip_ok] is the union of the per-arm lemmas over the modes [imode] admits. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require Import IRelArr IRelInfl IFuelInfl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IInv IArmHead IArmGz IArmType IArmStored
  IArmCheck IArmTable IArmLen IArmLit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require IArmLitKit.   (* [14] icore_cur *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IGate IGateOk.   (* [14] *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma inv_mode : forall w q, inv w q -> IS.is_mode (IS.w_s w) = RI.m_val (RI.q_mode q).
Proof. intros w q [[Hrel _] _]. exact (proj1 (proj1 (proj1 Hrel))). Qed.

Ltac dispatch_to m :=
  unfold IA.dispatch, IS.abind, IS.gs;
  match goal with H : IS.is_mode (IS.w_s ?w) = _ |- _ => rewrite H end;
  cbn [RI.m_val];
  cbv [IS.HEAD IS.FLAGS IS.TIME IS.OS IS.EXLEN IS.EXTRA IS.NAME IS.COMMENT IS.HCRC IS.DICTID
       IS.DICT IS.TYPE IS.TYPEDO IS.STORED IS.COPY_ IS.COPY IS.TABLE IS.LENLENS IS.CODELENS
       IS.LEN_ IS.LEN IS.LENEXT IS.DIST IS.DISTEXT IS.MATCH IS.LIT IS.CHECK IS.LENGTH IS.DONE
       IS.BAD IS.MEM];
  cbn [Z.eqb Pos.eqb].

Theorem trip_ok : forall c w q,
  ctx_rel FL c -> inv w q -> gate_ok q ->   (* [14] *)
  step_okg (IA.dispatch IS.ivar_ref FL w) (RI.inf_step c q).   (* [14] *)
Proof.
  intros c w q Hc Hi Hg.
  pose proof (inv_mode w q Hi) as Hm.
  pose proof Hi as [_ Hmd]. unfold imode in Hmd.
  (* [14] what the RT lemmas of IGate ask of the state: nonnegative have / left (icore) *)
  pose proof (icore_pos w q (proj1 Hi)) as [Hh0 Hl0].
  unfold RI.inf_step. revert Hm Hmd.
  destruct (RI.q_mode q) eqn:E; intros Hm Hmd; cbv zeta in Hmd; try contradiction; dispatch_to E.
  (* [14] each arm: its lock-step lemma, and RT's result keeps gate_ok (IGate) *)
  - split; [apply arm_HEAD_ok; assumption | apply gate_HEAD; exact Hg].
  - split; [apply (arm_FLAGS_gz_ok c); assumption | apply gate_FLAGS].
  - split; [apply arm_DICTID_ok; assumption | apply gate_DICTID].
  - split; [apply arm_TYPE_ok; assumption | apply gate_TYPE; exact Hg].
  - split; [apply arm_TYPEDO_ok; [assumption | exact (proj1 Hi) | left; assumption] | apply gate_TYPEDO; exact Hg].
  - split; [apply arm_STORED_ok; assumption | apply gate_STORED; [exact Hh0 | exact Hl0]].
  - split; [apply arm_COPY__ok; [exact (proj1 Hi) | assumption | exact Hmd]|].
    apply gate_COPY_; [exact Hh0 | exact Hl0 | | exact Hg].
    rewrite <- (proj1 (IArmLitKit.icore_cur w q (proj1 Hi))). exact (proj1 Hmd).
  - split; [apply arm_COPY_ok; [exact (proj1 Hi) | assumption | exact Hmd]|].
    apply gate_COPY; [exact Hh0 | exact Hl0 | | exact Hg].
    rewrite <- (proj1 (IArmLitKit.icore_cur w q (proj1 Hi))). exact (proj1 Hmd).
  - apply arm_TABLE_ok; assumption.
  - apply arm_LEN__ok; assumption.
  - apply arm_LEN_ok; assumption.
  - split; [apply arm_MATCH_ok; assumption | apply gate_MATCH; exact Hg].
  - split; [apply arm_LIT_ok; assumption | apply gate_LIT; exact Hg].
  - split; [apply arm_CHECK_ok; assumption | apply gate_CHECK].
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* BridgeW twin of                            (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmHeadKit — helpers shared by IArmHead.v (HEAD, DICTID) and IArmCheck.v
    (CHECK, LENGTH, DONE).

    - facts every arm reads off [icore] ([icore_hd]) and off a [brel] ([brel_rng]);
    - [rt_cbn]: reduce RT's state moves and projections (RT records are small, so [cbn] is
      cheap on them);
    - S5 step lemmas on a state written as [ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r]: one bind past a getter
      or an updater, with the new state again an [ubsan_halts.ZlibSpec.zmodel.InflateState.mkW].  They are proved by
      [reflexivity], so the setters [IS.wset_*] are only unfolded by conversion inside these proofs, never in a goal. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IBits.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma ok_ne_end : Base.Z_OK <> Base.Z_STREAM_END.
Proof. discriminate. Qed.

(** The header facts the three arms read.          (R2 B1): the wrap is zlib's 5 or gzip's 6, the same on both
    sides; I3a stage 2 (pc-inflate           ): or raw's 0. *)
Lemma icore_hd : forall w q, icore w q ->
  Core.Spec.PngModel.Inflate.q_ret q = Base.Z_OK
  /\ Core.Spec.PngModel.Inflate.h_wrap (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) /\
    Core.Spec.PngModel.Inflate.h_havedict (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) = 0
  /\ Core.Spec.PngModel.Inflate.w_wbits (Core.Spec.PngModel.Inflate.s_win (Core.Spec.PngModel.Inflate.q_st q)) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0 \/
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5 \/
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 6
      \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7)
  /\ wb_rng (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)).
Proof.
  intros w q H. unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel in H. cbv zeta in H. unfold wb_rng in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; first [congruence | assumption].
Qed.

(** I3a: the same window bits written on both sides, inside the range, keeps the frame (no window is allocated
    inside the call, so no window clause reads them). *)
Lemma icore_setwb : forall w q k, icore w q -> wb_rng k ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_wbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) k) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) (Core.Spec.PngModel.Inflate.qset_st q
    (Core.Spec.PngModel.Inflate.set_wbits (Core.Spec.PngModel.Inflate.q_st q) k)).
Proof.
  intros w q k H Hk.
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in H |- *.
  cbv zeta in H |- *. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in H |- *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  autorewrite with s5i_wbits.
  cbn [Core.Spec.PngModel.Inflate.set_wbits Core.Spec.PngModel.Inflate.q_st Core.Spec.PngModel.Inflate.qset_st
    Core.Spec.PngModel.Inflate.s_hdr Core.Spec.PngModel.Inflate.s_win Core.Spec.PngModel.Inflate.s_cur
    Core.Spec.PngModel.Inflate.s_tab Core.Spec.PngModel.Inflate.s_bld Core.Spec.PngModel.Inflate.w_wbits
    Core.Spec.PngModel.Inflate.w_wsize
       Core.Spec.PngModel.Inflate.w_whave Core.Spec.PngModel.Inflate.w_wnext Core.Spec.PngModel.Inflate.w_alloc
         Core.Spec.PngModel.Inflate.w_win Core.Spec.PngModel.Inflate.q_z Core.Spec.PngModel.Inflate.q_br
         Core.Spec.PngModel.Inflate.q_ob Core.Spec.PngModel.Inflate.q_in Core.Spec.PngModel.Inflate.q_out
         Core.Spec.PngModel.Inflate.q_ret Core.Spec.PngModel.Inflate.s_hold
       Core.Spec.PngModel.Inflate.s_bits].
  repeat match goal with |- _ /\ _ => split end.
  all: try solve [ assumption | reflexivity | lia
                 | (match goal with Hi : _ <> None <-> Core.Spec.PngModel.Inflate.w_alloc _ = true, Hn :
                   ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk _ = None |- _ =>
                      intros Ha; exfalso; exact (proj2 Hi Ha Hn) end) ].
Qed.

(** Past HEAD in a zlib stream: no gzip flags and the Adler-32 still at its start, on both sides.  I3a stage 3: a
    zlib stream is wrap 5, or wrap 7 with flags 0. *)
Lemma icore_past_head : forall w q, icore w q -> Core.Spec.PngModel.Inflate.q_mode q <>
  Core.Spec.PngModel.Inflate.M_HEAD ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5 \/
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0)) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 1
  /\ Core.Spec.PngModel.Inflate.h_flags (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) = 0 /\
    Core.Spec.PngModel.Inflate.h_check (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) = 1.
Proof.
  intros w q H Hm Hw5. unfold icore, iw_rel, ist_core_rel, hdr_rel in H. cbv zeta in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hnh : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <>
    ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD).
  { intros E. apply Hm. unfold Core.Spec.PngModel.Inflate.q_mode.
    match goal with Hmd : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
      w) = Core.Spec.PngModel.Inflate.m_val _ |- _ => rewrite E in Hmd; revert Hmd end.
    destruct (Core.Spec.PngModel.Inflate.h_mode (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)));
      cbv; intros Hx; first [reflexivity | discriminate Hx]. }
  match goal with H : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD -> (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap _ = 5 \/ _) ->
    _ |- _ =>
    destruct (H Hnh Hw5) as [Hf Hc] end.
  repeat split; congruence.
Qed.

Lemma brel_rng : forall w b, brel w b ->
  0 <= ZBitsIn.br_bits b <= 39 /\ 0 <= ZBitsIn.br_hold b < 2 ^ ZBitsIn.br_bits b
  /\ 0 <= ZBitsIn.br_next b /\ 0 <= ZBitsIn.br_have b /\ ZBitsIn.br_next b + ZBitsIn.br_have b < 2 ^ 32.
Proof.
  intros w b (Hh & Hbt & Hn & Hv & Hn0 & Hv0 & Hnv & Hbr & Hhr & _).
  rewrite <- Hh, <- Hbt, <- Hn, <- Hv. tauto.
Qed.

Ltac conjs := repeat match goal with |- _ /\ _ => split end.

Lemma inv_eta : forall w q, inv (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) q -> inv w q.
Proof. intros [s c r] q H. exact H. Qed.

Ltac rt_cbn :=
  cbn [Core.Spec.PngModel.Inflate.q_st Core.Spec.PngModel.Inflate.q_z Core.Spec.PngModel.Inflate.q_br
    Core.Spec.PngModel.Inflate.q_ob Core.Spec.PngModel.Inflate.q_in Core.Spec.PngModel.Inflate.q_out
    Core.Spec.PngModel.Inflate.q_ret Core.Spec.PngModel.Inflate.qset_st Core.Spec.PngModel.Inflate.qset_z
    Core.Spec.PngModel.Inflate.qset_br
       Core.Spec.PngModel.Inflate.qset_ob Core.Spec.PngModel.Inflate.qset_in Core.Spec.PngModel.Inflate.qset_out
         Core.Spec.PngModel.Inflate.qset_ret Core.Spec.PngModel.Inflate.qmode Core.Spec.PngModel.Inflate.qcheck
         Core.Spec.PngModel.Inflate.qbad Core.Spec.PngModel.Inflate.q_mode Core.Spec.PngModel.Inflate.set_mode
       Core.Spec.PngModel.Inflate.set_check Core.Spec.PngModel.Inflate.set_flags Core.Spec.PngModel.Inflate.set_dmax
         Core.Spec.PngModel.Inflate.set_total Core.Spec.PngModel.Inflate.s_hdr Core.Spec.PngModel.Inflate.s_win
         Core.Spec.PngModel.Inflate.s_cur Core.Spec.PngModel.Inflate.s_tab Core.Spec.PngModel.Inflate.s_bld
       Core.Spec.PngModel.Inflate.h_mode Core.Spec.PngModel.Inflate.h_last Core.Spec.PngModel.Inflate.h_wrap
         Core.Spec.PngModel.Inflate.h_havedict Core.Spec.PngModel.Inflate.h_flags Core.Spec.PngModel.Inflate.h_dmax
         Core.Spec.PngModel.Inflate.h_check Core.Spec.PngModel.Inflate.h_total Core.Spec.PngModel.Inflate.h_head
       Core.Spec.PngModel.Inflate.z_tin Core.Spec.PngModel.Inflate.z_tout Core.Spec.PngModel.Inflate.z_adler
         Core.Spec.PngModel.Inflate.z_dtype Core.Spec.PngModel.Inflate.zset_adler Core.Spec.PngModel.Inflate.zset_tout
         Core.Spec.PngModel.Inflate.zset_msg Core.Spec.PngModel.Inflate.o_buf Core.Spec.PngModel.Inflate.o_put
       Core.Spec.PngModel.Inflate.o_left ZBitsIn.br_in ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits
         ZBitsIn.br_initbits ZBitsIn.br_dropbits].

(* ------------------------------------------------------------------------- *)
(* S5 steps on an [ubsan_halts.ZlibSpec.zmodel.InflateState.mkW] state                                             *)
(* ------------------------------------------------------------------------- *)

Lemma ab_gs : forall {A B} (f : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state -> A) (k : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs f) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k (f s) (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r).
Proof. reflexivity. Qed.
Lemma ab_gr : forall {A B} (f : ubsan_halts.ZlibSpec.zmodel.InflateState.iregs -> A) (k : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gr f) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k (f r) (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r).
Proof. reflexivity. Qed.
Lemma ab_us : forall {B} f (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us f) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (f s) c
    r).
Proof. reflexivity. Qed.
Lemma ab_uc : forall {B} f (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.uc f) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s (f c)
    r).
Proof. reflexivity. Qed.
Lemma ab_ur : forall {B} f (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.ur f) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (f
    r)).
Proof. reflexivity. Qed.
Lemma ab_aret : forall {A B} (a : A) (k : A -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.aret a) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k a (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r).
Proof. reflexivity. Qed.
Lemma ab_sac : forall {B} v (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_adler_check v) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r)
  = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check s v)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler c v) r).
Proof. reflexivity. Qed.
Lemma ab_mode : forall {B} m (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode m) k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s m) c r).
Proof. reflexivity. Qed.
Lemma ab_hold : forall {B} (k : Z -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r).
Proof. reflexivity. Qed.
Lemma ab_init : forall {B} (k : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) s c r,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS k
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = k tt (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c
    (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold r 0) 0)).
Proof. reflexivity. Qed.

Lemma ab_assoc : forall {A B C} (m : ubsan_halts.ZlibSpec.zmodel.InflateState.AM A) (f : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) (k : B -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM C) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.abind m f) k w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind m (fun x => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (f x) k)
    w.
Proof. intros. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. destruct (m w); reflexivity. Qed.

Lemma wbr_mkW : forall s c r b, wbr (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b =
  ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c (setbr r b).
Proof. reflexivity. Qed.

Lemma aleave_mkW : forall {A} s c r, (@ubsan_halts.ZlibSpec.zmodel.InflateState.aleave A)
  (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave
  (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r).
Proof. reflexivity. Qed.

(** Step S5 past every bind whose head is a getter or an updater; stops at a macro, a
    branch on a value, or the end. *)
Ltac s5run :=
  repeat (first [ rewrite ab_assoc | rewrite ab_gs | rewrite ab_gr | rewrite ab_us | rewrite ab_uc
                | rewrite ab_ur | rewrite ab_aret | rewrite ab_sac | rewrite ab_mode | rewrite ab_hold
                | rewrite ab_init ]; cbv beta).

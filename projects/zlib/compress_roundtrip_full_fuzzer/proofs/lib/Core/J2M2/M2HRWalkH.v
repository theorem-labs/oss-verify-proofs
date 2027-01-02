(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2HRWalkH — deflate_huff's calls from M2's open state at the huff class (       ,           )

    Part 1, the walk machinery:
    - a call at a flush marker runs the Z_FINISH loop ([dh_loop_flush]); a fill right after a fill changes nothing
      ([dh_fill_idem]), so a trip from a state is the trip from its fill ([dh_step_fill], [dh_loop_fill]); the fuel
      is the same after a fill ([fuel_fill]); the huff / rle tails set [insert] to 0 ([ds_tail_ins0]);
    - [HSt], the huff class's state between calls (DsInvH at the parked-insert view, the fast side facts, room, and
      parked inserts only at lookahead 0).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwLm Core.SwInv Core.SwEv Core.SwArmPre Core.SwDrain Core.SwStep Core.SwLoop Core.SwTail
  Core.SwPend Core.ZRTreeState Core.DfArm Core.DfIns Core.DfArm1 Core.DfArm2 Core.DfStep Core.DfLoop Core.DfFast
  Core.SwTailS Core.DhPre Core.DhStep Core.DhLoop Core.DhHuff Core.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1HuffCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M2.M2Pend Core.J2M2.M2Small
  Core.J2M2.M2Fill Core.J2M2.M2Tail Core.J2M2.M2HRFill Core.J2M2.M2HRTail Core.J2M2.M2HRRun.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Steps, loops and fills *)

Lemma dh_step_flush : forall f s, f <> Z_NO_FLUSH -> dh_step f s = dh_step Z_FINISH s.
Proof.
  intros f s Hf. unfold dh_step.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  replace (Z.eqb Z_FINISH Z_NO_FLUSH) with false by reflexivity.
  rewrite (dh_body_flush f Z_FINISH). reflexivity.
Qed.

Lemma dh_loop_flush : forall n f s, f <> Z_NO_FLUSH -> dh_loop n f s = dh_loop n Z_FINISH s.
Proof.
  induction n as [|n IH]; intros f s Hf; [reflexivity|].
  cbn [dh_loop]. rewrite (dh_step_flush f s Hf).
  destruct (dh_step Z_FINISH s) as [d|b d|d]; [rewrite (IH f d Hf)|..]; reflexivity.
Qed.

Lemma dh_need_ds : forall s, dh_need s = true -> ds_need s = true.
Proof.
  intros s E. unfold dh_need, ds_need in *. apply Z.eqb_eq in E. apply Z.ltb_lt. rewrite E.
  unfold MIN_LOOKAHEAD. lia.
Qed.

Lemma dh_fill_idem : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  dh_fill (dh_fill s) = dh_fill s.
Proof.
  intros g slid s Hg Ecfg HW HK.
  destruct (dh_need s) eqn:En.
  - pose proof (dh_need_ds s En) as Eds.
    pose proof (ds_fill_idem g slid s Hg Ecfg HW HK) as Hid. unfold ds_fill in Hid. rewrite Eds in Hid.
    unfold dh_fill. rewrite En.
    destruct (dh_need (fill_if true s)) eqn:En2; [|reflexivity].
    rewrite (dh_need_ds _ En2) in Hid. exact Hid.
  - unfold dh_fill. rewrite En. cbn [fill_if]. rewrite En. reflexivity.
Qed.

Lemma dh_step_fill : forall f s, dh_fill (dh_fill s) = dh_fill s -> dh_step f s = dh_step f (dh_fill s).
Proof.
  intros f s Hid. unfold dh_step at 2. rewrite Hid.
  unfold dh_step.
  destruct (dh_need s) eqn:En.
  - cbn [andb]. destruct (dh_need (dh_fill s)); reflexivity.
  - assert (Ef : dh_fill s = s) by (unfold dh_fill; rewrite En; reflexivity).
    rewrite Ef, En. reflexivity.
Qed.

Lemma dh_loop_fill : forall n f s, dh_fill (dh_fill s) = dh_fill s ->
  dh_loop (S n) f s = dh_loop (S n) f (dh_fill s).
Proof. intros n f s Hid. cbn [dh_loop]. rewrite (dh_step_fill f s Hid). reflexivity. Qed.

Lemma fuel_fill : forall g slid slid' s sf,
  WinInv g slid (d_ls s) (d_strm s) -> StepPres g slid slid' (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) ->
  ds_fuel sf = ds_fuel s.
Proof.
  intros g slid slid' s sf HW HSP.
  pose proof (wi_done _ _ _ _ HW) as D0. pose proof (wi_done _ _ _ _ (sp_inv _ _ _ _ _ _ _ HSP)) as D1.
  pose proof (sp_ss _ _ _ _ _ _ _ HSP) as Ess. pose proof (sp_cons _ _ _ _ _ _ _ HSP) as Hc.
  apply (f_equal (@length Z)) in Hc. rewrite !length_app in Hc.
  unfold ds_fuel. unfold zlen in *. f_equal. f_equal. lia.
Qed.


(** The huff / rle tails set [insert] to 0. *)
Lemma ds_tail_ins0 : forall f e s, ls_insert (d_ls (snd (ds_tail f e false s))) = 0.
Proof.
  intros f e s. unfold ds_tail. cbv beta zeta iota.
  set (s2 := setD_ls (setL_insert 0 _) _).
  assert (E2 : ls_insert (d_ls s2) = 0) by reflexivity.
  destruct (Z.eqb f Z_FINISH).
  - pose proof (proj1 (flush_block_ins_la 1 s2)) as Ei.
    destruct (flush_block 1 s2) as [[bs|] s3]; cbn [snd] in Ei |- *; rewrite Ei; exact E2.
  - destruct (negb (Z.eqb (ts_symnext (d_ts s2)) 0)).
    + pose proof (proj1 (flush_block_ins_la 0 s2)) as Ei.
      destruct (flush_block 0 s2) as [[bs|] s3]; cbn [snd] in Ei |- *; rewrite Ei; exact E2.
    + exact E2.
Qed.

(** The huff class's state between calls: DsInvH up to the parked inserts,             's [ins_ok] (r2: the parked
    inserts are few, or the lookahead is 0, as after a level-0 switch), the fast side facts, room, and (huff only)
    parked inserts only at lookahead 0. *)
Definition HSt (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (s : DSt) : Prop :=
  DsInvHP g wrap slid Ins toks s /\ ins_ok s /\ BsFloor g s /\ DfSide (d_ls s)
  /\ 0 <= zs_availout (d_strm s) /\ (ls_insert (d_ls s) <> 0 -> ls_lookahead (d_ls s) = 0)
  (* D1b (mmap-port): D2's window clause on the pending tokens *)
  /\ Forall (WinOkTok (dg_max_dist g)) toks
  (* D3 (a) huff (g-residue): the pending tokens are literals *)
  /\ Forall LitTok toks.

Lemma hst_win : forall g wrap slid Ins toks s, HSt g wrap slid Ins toks s -> Forall (WinOkTok (dg_max_dist g)) toks.
Proof. intros g wrap slid Ins toks s (_ & _ & _ & _ & _ & _ & Hw & _). exact Hw. Qed.

Lemma hst_lit : forall g wrap slid Ins toks s, HSt g wrap slid Ins toks s -> Forall LitTok toks.
Proof. intros g wrap slid Ins toks s (_ & _ & _ & _ & _ & _ & _ & Hl). exact Hl. Qed.

Lemma ins_ok_ins0 : forall s, ls_insert (d_ls s) = 0 -> ins_ok s.
Proof. intros s E0. unfold ins_ok, ins_ok_l. left. unfold ins_small_l. intros N. exfalso. exact (N E0). Qed.

Lemma hst_of_dsinvh : forall g wrap slid Ins toks s, DsInvH g wrap slid Ins toks s -> BsFloor g s ->
  DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) toks ->
  Forall LitTok toks ->
  HSt g wrap slid Ins toks s.
Proof.
  intros g wrap slid Ins toks s HI HB HS Ha Hw Hl.
  pose proof HI as [h Hh]. pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ Hh)) as E0.
  cbn [d_ls setD_ls ls_insert setL_insh] in E0.
  split; [exact (dsinvhp_of_dsinvh _ _ _ _ _ _ HI)|].
  split; [exact (ins_ok_ins0 s E0)|].
  split; [exact HB|]. split; [exact HS|]. split; [exact Ha|]. split; [intros N; exfalso; exact (N E0)|].
  split; [exact Hw | exact Hl].
Qed.




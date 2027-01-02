(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance DSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Br_qzd Br_dpq E_Inst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require MWInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzEqStmt DJunk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation VS := (gvs_of F_fpglue.FPP_gz).
(** E0's two instances: GzEq/PDInst's [popsC], and the reference of its [rcallR]. *)
Local Notation popsC CE := (@pops CE ISs i_init2_s i_inflate_s i_reset_s i_end_s VS).
Local Notation refopsI := (@refops (ISs Z) gm_strerror VS (i_init2_s RSt Z r_malloc r_free r_fresh) (i_inflate_s RSt Z)
                             (i_reset_s Z) (i_end_s RSt Z r_free)).

Local Ltac zk := unfold GzDefs.Z_OK, GzDefs.Z_STREAM_END, GzDefs.Z_STREAM_ERROR, GzDefs.Z_BUF_ERROR, GzDefs.Z_FINISH,
  ZIface.Z_OK, ZIface.Z_STREAM_END, ZIface.Z_STREAM_ERROR, ZIface.Z_BUF_ERROR, ZIface.Z_FINISH in *.

(* ------------------------------------------------------------------------- *)
(* One deflate call on a dinvq state                                         *)
(* ------------------------------------------------------------------------- *)

(** On a finished stream, deflate refuses every flush but Z_FINISH (Deflate's second test). *)
Lemma dead_se x c fl : ds_status x = FINISH_STATE -> fl <> 4 ->
  snd (deflate_core (DeflateState.set_strm x c) fl) = -2.
Proof.
  intros Hs Hf. unfold deflate_core.
  destruct (deflateStateCheck (DeflateState.set_strm x c) || Z.ltb ZIface.Z_BLOCK fl || Z.ltb fl 0); [reflexivity|].
  change (ds_status (DeflateState.set_strm x c)) with (ds_status x). rewrite Hs, (Z.eqb_refl FINISH_STATE).
  destruct (Z.eqb_spec fl ZIface.Z_FINISH) as [E|E]; [unfold ZIface.Z_FINISH in E; contradiction | reflexivity].
Qed.

(** The bounds, and the all-input rule: a call short of Z_FINISH that is not refused and leaves room uses all its
    input. *)
Lemma dq_call x inb ao fl : Br_qzd.dinvq x -> zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> 0 <= fl <= 5 ->
  0 <= cs_next_in (ds_strm (fst (deflate_core (d_call x inb ao) fl))) <= zlen inb
  /\ zlen (rev (cs_out_rev (ds_strm (fst (deflate_core (d_call x inb ao) fl))))) <= ao
  /\ (fl <> 4 -> snd (deflate_core (d_call x inb ao) fl) <> -2 ->
      zlen (rev (cs_out_rev (ds_strm (fst (deflate_core (d_call x inb ao) fl))))) < ao ->
      cs_next_in (ds_strm (fst (deflate_core (d_call x inb ao) fl))) = zlen inb).
Proof.
  intros Q HL HA Hfl. unfold zlen in *. rewrite length_rev.
  unfold d_call, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm.
  pose proof (E_Inst.dcall_ok (ds_strm x) inb ao (Br_dpq.dinvq_zok _ Q) ltac:(lia) HL) as Hzc.
  pose proof (E_Inst.dcall_len (ds_strm x) inb ao HL) as HL'.
  assert (HA' : zc_avail_out (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x) inb ao) < 2 ^ 31) by (cbn; lia).
  assert (Ein : zlength (zc_input (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x) inb ao)) = Z.of_nat (length inb))
    by (unfold zlength; cbn [OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall zc_input]; rewrite length_map; reflexivity).
  pose proof (Br_dpq.dinvq_core x _ fl Q Hzc Hfl HL' HA') as C.
  pose proof (DSpecsI.dinvq_rc4 x _ fl Q Hzc Hfl HL' HA') as R4.
  pose proof (DSpecsI.dinvq_all_in x _ fl Q Hzc Hfl HL' HA') as AI.
  pose proof (DSpecsI.dinvq_buf_error x _ fl Q Hzc Hfl HL' HA') as BE.
  pose proof (dead_se x (cstrm_of_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x) inb ao)) fl) as DS.
  cbv zeta in C, R4, AI.
  change (zc_avail_out (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x) inb ao)) with ao in C, AI, BE.
  rewrite Ein in C, AI.
  destruct (deflate_core (DeflateState.set_strm x (cstrm_of_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x) inb ao))) fl)
    as [x1 rc].
  cbn [fst snd] in C, R4, AI, BE, DS |- *.
  destruct C as (_ & C1 & _ & C3 & C4 & _).
  split; [exact C1|]. split; [lia|].
  intros Hnf Hse Hlt.
  destruct R4 as [E|[E|[E|E]]].
  - destruct (Z.eq_dec (ds_status x) FINISH_STATE) as [Hs|Hs].
    + pose proof (DS Hs Hnf) as E'. rewrite E in E'. zk. lia.
    + pose proof (BE E Hs (proj1 HA)) as E0. apply (f_equal (@length Z)) in E0.
      change (length (map (fun v => v mod 256) inb) = length (@nil Z)) in E0.
      rewrite length_map in E0. cbn [length] in E0. rewrite E0 in C1 |- *. cbn [Z.of_nat] in C1 |- *. lia.
  - exfalso. apply Hse. rewrite E. reflexivity.
  - apply AI; [left; exact E | exact Hlt].
  - apply AI; [right; exact E | exact Hlt].
Qed.

Lemma gd_deflate_of_eq {p} (d : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dstate p) inb ao fl :
  OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_deflate_of d inb ao fl =
  (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.set_dx d (fst (deflate_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) inb ao) fl)),
   cs_next_in (ds_strm (fst (deflate_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) inb ao) fl))),
   rev (cs_out_rev (ds_strm (fst (deflate_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) inb ao) fl)))),
   snd (deflate_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) inb ao) fl)).
Proof. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_deflate_of, d_call. cbv zeta. destruct (deflate_core _ fl). reflexivity. Qed.

Lemma gd_params_of_eq {p} (d : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dstate p) ao lv sg :
  OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Bridge.gd_params_of d ao lv sg =
  (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.set_dx d (fst (deflateParams_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) [] ao) lv sg)),
   rev (cs_out_rev (ds_strm (fst (deflateParams_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) [] ao) lv sg)))),
   snd (deflateParams_core (d_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d) [] ao) lv sg)).
Proof. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Bridge.gd_params_of, d_call. cbv zeta. destruct (deflateParams_core _ lv sg). reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The two relations and the pure fields                                     *)
(* ------------------------------------------------------------------------- *)

Definition RDz (d1 : GDS) (d2 : RDS) : Prop := DJR (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d2).
Definition RIz (i1 : ISs gptr) (i2 : ISs Z) : Prop := True.

Lemma RDz_dinvq d1 d2 : RDz d1 d2 -> Br_qzd.dinvq (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1).
Proof. intros (_ & _ & _ & Q & _). exact Q. Qed.

Lemma rz_d_deflate : forall (d1 : GDS) (d2 : RDS) inb ao fl, RDz d1 d2 -> zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  0 <= fl <= Z_BLOCK ->
  let r1 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_deflate_of d1 inb ao fl in let r2 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_deflate_of d2 inb ao fl in
  RDz (dz_st r1) (dz_st r2) /\ dz_used r1 = dz_used r2 /\ dz_out r1 = dz_out r2 /\ dz_rc r1 = dz_rc r2
  /\ 0 <= dz_used r1 <= zlen inb /\ zlen (dz_out r1) <= ao
  /\ (fl <> Z_FINISH -> dz_rc r1 <> Z_STREAM_ERROR -> zlen (dz_out r1) < ao -> dz_used r1 = zlen inb).
Proof.
  intros d1 d2 inb ao fl R HL HA Hfl. cbv zeta. rewrite !gd_deflate_of_eq.
  unfold dz_st, dz_used, dz_out, dz_rc, RDz. cbn [fst snd OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.set_dx].
  destruct (DJR_deflate (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d2) inb ao fl R (conj HL HA) Hfl) as (Erc & Es & R').
  destruct (dq_call (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) inb ao fl (RDz_dinvq _ _ R) HL HA Hfl) as (B1 & B2 & AI).
  split; [exact R'|]. split; [rewrite Es; reflexivity|]. split; [rewrite Es; reflexivity|].
  split; [exact Erc|]. split; [exact B1|]. split; [exact B2|]. exact AI.
Qed.

Lemma rz_d_reset : forall (d1 : GDS) (d2 : RDS), RDz d1 d2 -> RDz (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_reset_of d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_reset_of d2).
Proof. intros d1 d2 R. exact (DJR_reset (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d2) R). Qed.

Lemma rz_d_params : forall (d1 : GDS) (d2 : RDS) ao lv sg, RDz d1 d2 -> 0 <= ao < 2 ^ 31 ->
  let r1 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Bridge.gd_params_of d1 ao lv sg in let r2 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Bridge.gd_params_of d2 ao lv sg in
  RDz (fst (fst r1)) (fst (fst r2)) /\ snd (fst r1) = snd (fst r2) /\ snd r1 = snd r2 /\ zlen (snd (fst r1)) <= ao.
Proof.
  intros d1 d2 ao lv sg R HA. cbv zeta.
  pose proof (MWInst.mi_HPARAMS d1 ao lv sg (RDz_dinvq _ _ R) HA) as HP.
  rewrite gd_params_of_eq in HP. cbv beta iota in HP. destruct HP as (_ & _ & HO & _).
  rewrite !gd_params_of_eq. unfold RDz. cbn [fst snd OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.set_dx].
  destruct (DJR_params (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d2) ao lv sg R HA) as (Erc & Es & R').
  split; [exact R'|]. split; [rewrite Es; reflexivity|]. split; [exact Erc | exact HO].
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocating fields, and the record                                     *)
(* ------------------------------------------------------------------------- *)

Section Mon.
Context {CE : Ceiling}.
Local Notation ops1 := (popsC CE).
Local Notation ops2 := refopsI.
Variable RM : forall A B, (A -> B -> Prop) -> M GSt A -> M RSt B -> Prop.
Arguments RM {A B}.

(** RelHyps' monad and allocator fields, at the instance's functions. *)
Hypothesis Hret : forall A B (R : A -> B -> Prop) a b, R a b -> RM R (mret a) (mret b).
Hypothesis Hbind : forall A B C D (Ra : A -> B -> Prop) (Rc : C -> D -> Prop) m1 m2 f1 f2,
  RM Ra m1 m2 -> (forall a b, Ra a b -> RM Rc (f1 a) (f2 b)) -> RM Rc (mbind m1 f1) (mbind m2 f2).
Hypothesis Hmono : forall A B (R R' : A -> B -> Prop) m1 m2, RM R m1 m2 -> (forall a b, R a b -> R' a b) -> RM R' m1 m2.
Hypothesis Hmalloc : forall n, RM Rsome (g_malloc n) (r_malloc n).
Hypothesis Hfree : forall o1 o2, RM (fun _ _ => True) (g_free o1) (r_free o2).
Hypothesis Hfresh : forall q1 q2 n,
  RM (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n) (g_fresh q1 n) (r_fresh q2 n).

Lemma RM_ofree (r1 : option gptr) (r2 : option Z) : Rsome r1 r2 ->
  RM (fun _ _ => True) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofree g_free r1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofree r_free r2).
Proof.
  destruct r1, r2; cbn [Rsome OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofree]; intros H; first [contradiction | apply Hfree | apply Hret; exact I].
Qed.

Lemma RM_ofresh (r1 : option gptr) (r2 : option Z) n : Rsome r1 r2 ->
  RM (fun _ _ => True) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofresh g_fresh r1 n) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofresh r_fresh r2 n).
Proof.
  destruct r1, r2; cbn [Rsome OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.ofresh]; intros H;
    first [contradiction | eapply Hmono; [apply Hfresh | intros; exact I] | apply Hret; exact I].
Qed.

(** deflateInit2: the guard is the same on both sides; then five allocations that fail together or not at all. *)
Lemma rz_d_init2 : forall lv sg, RM (Rsum RDz eq) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_init2_of g_malloc g_free g_fresh lv sg)
                                                  (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_init2_of r_malloc r_free r_fresh lv sg).
Proof.
  intros lv sg. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_init2_of. cbv zeta.
  destruct (_ || _ || _ || _) eqn:Eg; [apply Hret; exact eq_refl|].
  apply orb_false_iff in Eg as [Eg E4]. apply orb_false_iff in Eg as [Eg E3]. apply orb_false_iff in Eg as [E1 E2].
  apply Z.ltb_ge in E1, E2, E3, E4.
  eapply Hbind; [apply Hmalloc|]. intros r0 q0 H0. cbv beta.
  destruct r0 as [p0|], q0 as [q0'|]; cbn [Rsome] in H0; try contradiction; [| apply Hret; exact eq_refl].
  cbv beta iota.
  eapply Hbind; [eapply Hmono; [apply Hfresh | intros; exact I]|]. intros j0 k0 _. cbv beta.
  eapply Hbind; [apply Hmalloc|]. intros rw qw Hw. cbv beta.
  eapply Hbind; [apply RM_ofresh; exact Hw|]. intros jw kw _. cbv beta.
  eapply Hbind; [apply Hmalloc|]. intros rp qp Hp. cbv beta.
  eapply Hbind; [apply RM_ofresh; exact Hp|]. intros jp kp _. cbv beta.
  eapply Hbind; [apply Hmalloc|]. intros rh qh Hh. cbv beta.
  eapply Hbind; [apply RM_ofresh; exact Hh|]. intros jh kh _. cbv beta.
  eapply Hbind; [apply Hmalloc|]. intros rb qb Hb. cbv beta.
  eapply Hbind; [apply RM_ofresh; exact Hb|]. intros jb kb _. cbv beta.
  destruct rw as [pw|], qw as [qw'|]; cbn [Rsome] in Hw; try contradiction;
  destruct rp as [pp|], qp as [qp'|]; cbn [Rsome] in Hp; try contradiction;
  destruct rh as [ph|], qh as [qh'|]; cbn [Rsome] in Hh; try contradiction;
  destruct rb as [pb|], qb as [qb'|]; cbn [Rsome] in Hb; try contradiction; cbv beta iota.
  1: apply Hret; cbn [Rsum RDz OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x]; apply DJR_init; [lia | unfold GzDefs.Z_FIXED, ZIface.Z_FIXED in *; lia].
  all: repeat (eapply Hbind; [first [apply RM_ofree; exact I | apply Hfree]|]; intros ? ? _; cbv beta).
  all: apply Hret; exact eq_refl.
Qed.

(** deflateEnd: five frees, then the status code (DJR keeps the status). *)
Lemma rz_d_end : forall (d1 : GDS) (d2 : RDS), RDz d1 d2 ->
  RM eq (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_end_of g_free d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_end_of r_free d2).
Proof.
  intros d1 d2 R. destruct (DJR_strm (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d1) (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dd_x d2) R) as [_ Es].
  unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.gd_end_of.
  do 5 (eapply Hbind; [apply Hfree|]; intros ? ? _; cbv beta).
  apply Hret. rewrite Es. reflexivity.
Qed.

Lemma rz_i_init2 : RM (Rsum RIz eq) (IInstance.gi_init2_of g_malloc) (IInstance.gi_init2_of r_malloc).
Proof.
  unfold IInstance.gi_init2_of. eapply Hbind; [apply Hmalloc|]. intros r1 r2 H. cbv beta.
  destruct r1, r2; cbn [Rsome] in H; first [contradiction | apply Hret; exact I | apply Hret; exact eq_refl].
Qed.

Lemma rz_i_end : forall (i1 : ISs gptr) (i2 : ISs Z), RIz i1 i2 ->
  RM eq (IInstance.gi_end_of g_free i1) (IInstance.gi_end_of r_free i2).
Proof.
  intros i1 i2 _. unfold IInstance.gi_end_of. eapply Hbind; [apply Hfree|]. intros ? ? _. cbv beta.
  apply Hret. reflexivity.
Qed.

Lemma rz_i_inflate : forall (i1 : ISs gptr) (i2 : ISs Z) inb ao, RIz i1 i2 ->
  RM (fun r1 r2 => RIz (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                   /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
     (i_inflate_s GSt gptr i1 inb ao) (i_inflate_s RSt Z i2 inb ao).
Proof.
  intros i1 i2 inb ao _. unfold i_inflate_s. apply Hret.
  unfold iz_st, iz_used, iz_out, iz_rc, iz_msg, RIz, zlen. cbn [fst snd length Z.of_nat]. repeat split; lia.
Qed.

(** RelHyps' other fields (the courier's: GzEq/PDSound), at the instance's records. *)
Hypothesis Hunr : forall A B (R : A -> B -> Prop) (m2 : M RSt B), RM R (gunr ops1 (A := A)) m2.
Hypothesis Hunr_bind : forall A B C (R : B -> C -> Prop) (k : A -> M GSt B) (m2 : M RSt C),
  RM R (gbind ops1 (gunr ops1) k) m2.
Hypothesis Hassoc1 : forall A B C D (R : C -> D -> Prop) (m : M GSt A) (f : A -> M GSt B) (k : B -> M GSt C)
  (m2 : M RSt D), RM R (gbind ops1 m (fun x => gbind ops1 (f x) k)) m2 -> RM R (gbind ops1 (gbind ops1 m f) k) m2.
Hypothesis Hassoc2 : forall A B C D (R : C -> D -> Prop) (m1 : M GSt C) (m : M RSt A) (f : A -> M RSt B)
  (k : B -> M RSt D), RM R m1 (gbind ops2 m (fun x => gbind ops2 (f x) k)) -> RM R m1 (gbind ops2 (gbind ops2 m f) k).
Hypothesis Hwrite : forall fd bs, RM (Rsysw bs) (gsys_write ops1 fd bs) (gsys_write ops2 fd bs).
Hypothesis Hread : forall fd n, RM (Rsysr n) (gsys_read ops1 fd n) (gsys_read ops2 fd n).
Hypothesis Hlseek : forall fd off w, RM Rsys (gsys_lseek ops1 fd off w) (gsys_lseek ops2 fd off w).
Hypothesis Hclose : forall fd, RM Rsys (gsys_close ops1 fd) (gsys_close ops2 fd).
Hypothesis Hopen : forall path fl md, open_pathb path = true ->
  RM Ropen (gsys_open ops1 path fl md) (gsys_open ops2 path fl md).
Hypothesis Hfcntl : forall fd c a, RM Rsys (gsys_fcntl ops1 fd c a) (gsys_fcntl ops2 fd c a).

(** THE RECORD at E0's instance. *)
Theorem relhyps_inst : RelHyps (popsC CE) refopsI RDz RIz (@RM).
Proof.
  exact (@Build_RelHyps _ _ _ _ _ _ _ _ (popsC CE) refopsI RDz RIz (@RM)
           Hret Hbind Hunr Hunr_bind Hmono Hassoc1 Hassoc2 Hmalloc Hfree Hfresh
           Hwrite Hread Hlseek Hclose Hopen Hfcntl (fun _ => eq_refl) (fun _ _ => eq_refl)
           rz_d_init2 rz_d_deflate rz_d_reset rz_d_params rz_d_end rz_i_init2 rz_i_inflate (fun _ _ _ => I) rz_i_end).
Qed.

End Mon.

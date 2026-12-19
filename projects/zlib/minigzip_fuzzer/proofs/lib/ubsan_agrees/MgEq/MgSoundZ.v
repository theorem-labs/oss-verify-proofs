(** * MgEq.MgSoundZ — S5's zlib fields: RelHyps at minigzip's two records (       , 2026-11-03; S5 P4, gzio's
      GzEq/PDSoundZ in minigzip's form)

    GzM/MRel's [RelHyps ops1 ops2 RD RI RM] with [ops1] = GzOblMg's [gr_opsMg vsnprintf] (the plain record) and
    [ops2] = MgRef's [mrefops vsnprintf] (the reference's), for any monadic relation [RM] that meets RelHyps' monad,
    allocator and file fields (MgSound's / MgSoundF's / MgSoundO's RMiE meets them).
    - deflate: GzEq/PDSoundZ's proofs, word for word but for the states ([MRDS] for gzio's [RDS]) and the
      deflateParams output bound, which is read off gz-deflate-arms' [DA_ParamsBr.dparams_strm] (gzio read it off
      its GzMW/MWInst, not in this tree).  [RDz d1 d2 := DJR (dd_x d1) (dd_x d2)] (       's S6 copy MgEq/DJunk).
    - inflate: both records run GzI/IRealS (the plain on picked fresh bytes, the reference on zeros), so the four
      inflate fields are SECTION HYPOTHESES here at a relation [RI]: inflate's independence of its fresh bytes
      (IJUNK,        's, by Route I or S; TL 21:52Z item 6).
    - strerror, vsnprintf: the same functions on both sides. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance DSpecsI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qzd Br_dpq E_Inst DA_ParamsBr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRef MgDJunkStmt DJunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac zk := unfold GzDefs.Z_OK, GzDefs.Z_STREAM_END, GzDefs.Z_STREAM_ERROR, GzDefs.Z_BUF_ERROR, GzDefs.Z_FINISH,
  ZIface.Z_OK, ZIface.Z_STREAM_END, ZIface.Z_STREAM_ERROR, ZIface.Z_BUF_ERROR, ZIface.Z_FINISH in *.

(* ------------------------------------------------------------------------- *)
(* One deflate call on a dinvq state (gzio's PDSoundZ, unchanged)            *)
(* ------------------------------------------------------------------------- *)

Lemma dead_se x c fl : ds_status x = FINISH_STATE -> fl <> 4 ->
  snd (deflate_core (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateState.set_strm x c) fl) = -2.
Proof.
  intros Hs Hf. unfold deflate_core.
  match goal with |- context [if ?g then _ else _] => destruct g; [reflexivity|] end.
  change (ds_status (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateState.set_strm x c)) with (ds_status x).
  rewrite Hs, (Z.eqb_refl FINISH_STATE).
  match goal with |- context [negb (fl =? ?F)] => destruct (Z.eqb_spec fl F) as [E|E] end;
    [exfalso; apply Hf; rewrite E; reflexivity | reflexivity].
Qed.

Lemma dq_call x inb ao fl : Br_qzd.dinvq x -> zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> 0 <= fl <= 5 ->
  0 <= cs_next_in (ds_strm (fst (deflate_core (d_call x inb ao) fl))) <= zlen inb
  /\ zlen (rev (cs_out_rev (ds_strm (fst (deflate_core (d_call x inb ao) fl))))) <= ao
  /\ (fl <> 4 -> snd (deflate_core (d_call x inb ao) fl) <> -2 ->
      zlen (rev (cs_out_rev (ds_strm (fst (deflate_core (d_call x inb ao) fl))))) < ao ->
      cs_next_in (ds_strm (fst (deflate_core (d_call x inb ao) fl))) = zlen inb).
Proof.
  intros Q HL HA Hfl. unfold zlen in *. rewrite length_rev.
  unfold d_call, DInstance.call_strm.
  pose proof (E_Inst.dcall_ok (ds_strm x) inb ao (Br_dpq.dinvq_zok _ Q) ltac:(lia) HL) as Hzc.
  pose proof (E_Inst.dcall_len (ds_strm x) inb ao HL) as HL'.
  assert (HA' : zc_avail_out (DInstance.dcall (ds_strm x) inb ao) < 2 ^ 31) by (cbn; lia).
  assert (Ein : zlength (zc_input (DInstance.dcall (ds_strm x) inb ao)) = Z.of_nat (length inb))
    by (unfold zlength; cbn [DInstance.dcall zc_input]; rewrite length_map; reflexivity).
  pose proof (Br_dpq.dinvq_core x _ fl Q Hzc Hfl HL' HA') as C.
  pose proof (DSpecsI.dinvq_rc4 x _ fl Q Hzc Hfl HL' HA') as R4.
  pose proof (DSpecsI.dinvq_all_in x _ fl Q Hzc Hfl HL' HA') as AI.
  pose proof (DSpecsI.dinvq_buf_error x _ fl Q Hzc Hfl HL' HA') as BE.
  pose proof (dead_se x (cstrm_of_call (DInstance.dcall (ds_strm x) inb ao)) fl) as DS.
  cbv zeta in C, R4, AI.
  change (zc_avail_out (DInstance.dcall (ds_strm x) inb ao)) with ao in C, AI, BE.
  rewrite Ein in C, AI.
  destruct (deflate_core (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateState.set_strm x (cstrm_of_call (DInstance.dcall (ds_strm x) inb ao))) fl)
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

Lemma gd_deflate_of_eq {p} (d : DInstance.dstate p) inb ao fl :
  DInstance.gd_deflate_of d inb ao fl =
  (DInstance.set_dx d (fst (deflate_core (d_call (DInstance.dd_x d) inb ao) fl)),
   cs_next_in (ds_strm (fst (deflate_core (d_call (DInstance.dd_x d) inb ao) fl))),
   rev (cs_out_rev (ds_strm (fst (deflate_core (d_call (DInstance.dd_x d) inb ao) fl)))),
   snd (deflate_core (d_call (DInstance.dd_x d) inb ao) fl)).
Proof. unfold DInstance.gd_deflate_of, d_call. cbv zeta. destruct (deflate_core _ fl). reflexivity. Qed.

Lemma gd_params_of_eq {p} (d : DInstance.dstate p) ao lv sg :
  DP_Bridge.gd_params_of d ao lv sg =
  (DInstance.set_dx d (fst (deflateParams_core (d_call (DInstance.dd_x d) [] ao) lv sg)),
   rev (cs_out_rev (ds_strm (fst (deflateParams_core (d_call (DInstance.dd_x d) [] ao) lv sg)))),
   snd (deflateParams_core (d_call (DInstance.dd_x d) [] ao) lv sg)).
Proof. unfold DP_Bridge.gd_params_of, d_call. cbv zeta. destruct (deflateParams_core _ lv sg). reflexivity. Qed.

(** deflateParams writes at most the room it is given (gz-deflate-arms' [dparams_strm]). *)
Lemma params_out_le {p} (d : DInstance.dstate p) ao lv sg : Br_qzd.dinvq (DInstance.dd_x d) -> 0 <= ao < 2 ^ 31 ->
  zlen (snd (fst (DP_Bridge.gd_params_of d ao lv sg))) <= ao.
Proof.
  intros HI HA. pose proof (DA_ParamsBr.dparams_strm (DInstance.dd_x d) lv sg ao) as S.
  repeat match type of S with
         | ?A -> _ => let A' := fresh "A" in assert (A' : A) by first [exact (proj1 HI) | exact HA];
                      specialize (S A'); clear A'
         end.
  unfold DP_Bridge.gd_params_of, DInstance.call_strm. cbv zeta in S |- *.
  change (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.DeflateState.set_strm (DInstance.dd_x d) (cstrm_of_call (DInstance.dcall (ds_strm (DInstance.dd_x d)) [] ao)))
    with (DA_ParamsBr.dp_x0 (DInstance.dd_x d) ao).
  destruct (deflateParams_core (DA_ParamsBr.dp_x0 (DInstance.dd_x d) ao) lv sg) as [x1 rc].
  cbn [fst snd] in S |- *. destruct S as (_ & _ & S3 & _). unfold zlen. rewrite length_rev. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The deflate relation and the pure fields                                  *)
(* ------------------------------------------------------------------------- *)

Definition RDz (d1 : GDS) (d2 : MRDS) : Prop := DJR (DInstance.dd_x d1) (DInstance.dd_x d2).

Lemma RDz_dinvq d1 d2 : RDz d1 d2 -> Br_qzd.dinvq (DInstance.dd_x d1).
Proof. intros (_ & _ & _ & Q & _). exact Q. Qed.

Lemma rz_d_deflate : forall (d1 : GDS) (d2 : MRDS) inb ao fl, RDz d1 d2 -> zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  0 <= fl <= Z_BLOCK ->
  let r1 := DInstance.gd_deflate_of d1 inb ao fl in let r2 := DInstance.gd_deflate_of d2 inb ao fl in
  RDz (dz_st r1) (dz_st r2) /\ dz_used r1 = dz_used r2 /\ dz_out r1 = dz_out r2 /\ dz_rc r1 = dz_rc r2
  /\ 0 <= dz_used r1 <= zlen inb /\ zlen (dz_out r1) <= ao
  /\ (fl <> Z_FINISH -> dz_rc r1 <> Z_STREAM_ERROR -> zlen (dz_out r1) < ao -> dz_used r1 = zlen inb).
Proof.
  intros d1 d2 inb ao fl R HL HA Hfl. cbv zeta. rewrite !gd_deflate_of_eq.
  unfold dz_st, dz_used, dz_out, dz_rc, RDz. cbn [fst snd DInstance.dd_x DInstance.set_dx].
  destruct (DJR_deflate (DInstance.dd_x d1) (DInstance.dd_x d2) inb ao fl R (conj HL HA) Hfl) as (Erc & Es & R').
  destruct (dq_call (DInstance.dd_x d1) inb ao fl (RDz_dinvq _ _ R) HL HA Hfl) as (B1 & B2 & AI).
  split; [exact R'|]. split; [rewrite Es; reflexivity|]. split; [rewrite Es; reflexivity|].
  split; [exact Erc|]. split; [exact B1|]. split; [exact B2|]. exact AI.
Qed.

Lemma rz_d_reset : forall (d1 : GDS) (d2 : MRDS), RDz d1 d2 -> RDz (DInstance.gd_reset_of d1) (DInstance.gd_reset_of d2).
Proof. intros d1 d2 R. exact (DJR_reset (DInstance.dd_x d1) (DInstance.dd_x d2) R). Qed.

Lemma rz_d_params : forall (d1 : GDS) (d2 : MRDS) ao lv sg, RDz d1 d2 -> 0 <= ao < 2 ^ 31 ->
  let r1 := DP_Bridge.gd_params_of d1 ao lv sg in let r2 := DP_Bridge.gd_params_of d2 ao lv sg in
  RDz (fst (fst r1)) (fst (fst r2)) /\ snd (fst r1) = snd (fst r2) /\ snd r1 = snd r2 /\ zlen (snd (fst r1)) <= ao.
Proof.
  intros d1 d2 ao lv sg R HA. cbv zeta.
  pose proof (params_out_le d1 ao lv sg (RDz_dinvq _ _ R) HA) as HO.
  rewrite !gd_params_of_eq in *. unfold RDz. cbn [fst snd DInstance.dd_x DInstance.set_dx] in *.
  destruct (DJR_params (DInstance.dd_x d1) (DInstance.dd_x d2) ao lv sg R HA) as (Erc & Es & R').
  split; [exact R'|]. split; [rewrite Es; reflexivity|]. split; [exact Erc | exact HO].
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocating fields, and the record                                     *)
(* ------------------------------------------------------------------------- *)

Section Mon.
Context {CE : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation ops2 := (mrefops vsnprintf).
Variable RM : forall A B, (A -> B -> Prop) -> M GSt A -> M MSt B -> Prop.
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
  RM (fun _ _ => True) (DInstance.ofree g_free r1) (DInstance.ofree r_free r2).
Proof.
  destruct r1, r2; cbn [Rsome DInstance.ofree]; intros H; first [contradiction | apply Hfree | apply Hret; exact I].
Qed.

Lemma RM_ofresh (r1 : option gptr) (r2 : option Z) n : Rsome r1 r2 ->
  RM (fun _ _ => True) (DInstance.ofresh g_fresh r1 n) (DInstance.ofresh r_fresh r2 n).
Proof.
  destruct r1, r2; cbn [Rsome DInstance.ofresh]; intros H;
    first [contradiction | eapply Hmono; [apply Hfresh | intros; exact I] | apply Hret; exact I].
Qed.

Lemma rz_d_init2 : forall lv sg, RM (Rsum RDz eq) (DInstance.gd_init2_of g_malloc g_free g_fresh lv sg)
                                                  (DInstance.gd_init2_of r_malloc r_free r_fresh lv sg).
Proof.
  intros lv sg. unfold DInstance.gd_init2_of. cbv zeta.
  set (lv' := if lv =? Z_DEFAULT_COMPRESSION then 6 else lv). clearbody lv'.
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
  1: apply Hret; cbn [Rsum RDz DInstance.dd_x]; apply DJR_init; [lia | unfold GzDefs.Z_FIXED, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z.ZIface.Z_FIXED in *; lia].
  all: repeat (eapply Hbind; [first [apply RM_ofree; exact I | apply Hfree]|]; intros ? ? _; cbv beta).
  all: apply Hret; exact eq_refl.
Qed.

Lemma rz_d_end : forall (d1 : GDS) (d2 : MRDS), RDz d1 d2 ->
  RM eq (DInstance.gd_end_of g_free d1) (DInstance.gd_end_of r_free d2).
Proof.
  intros d1 d2 R. destruct (DJR_strm (DInstance.dd_x d1) (DInstance.dd_x d2) R) as [_ Es].
  unfold DInstance.gd_end_of.
  do 5 (eapply Hbind; [apply Hfree|]; intros ? ? _; cbv beta).
  apply Hret. rewrite Es. reflexivity.
Qed.

(** The inflate fields at a relation [RI] (IJUNK's,        ). *)
Variable RI : GISR -> MRIS -> Prop.
Hypothesis HI_init2 : RM (Rsum RI eq) (gi_init2 ops1) (gi_init2 ops2).
Hypothesis HI_inflate : forall i1 i2 inb ao, RI i1 i2 ->
  RM (fun r1 r2 => RI (iz_st r1) (iz_st r2) /\ iz_used r1 = iz_used r2 /\ iz_out r1 = iz_out r2 /\ iz_rc r1 = iz_rc r2
                   /\ iz_msg r1 = iz_msg r2 /\ 0 <= iz_used r1 <= zlen inb /\ zlen (iz_out r1) <= Z.max 0 ao)
     (gi_inflate ops1 i1 inb ao) (gi_inflate ops2 i2 inb ao).
Hypothesis HI_reset : forall i1 i2, RI i1 i2 -> RI (gi_reset ops1 i1) (gi_reset ops2 i2).
Hypothesis HI_end : forall i1 i2, RI i1 i2 -> RM eq (gi_end ops1 i1) (gi_end ops2 i2).

(** RelHyps' other fields (MgSound / MgSoundF / MgSoundO), at the instance's records. *)
(* zlib 1.4 (      , 2026-11-12; S1's kit m1-gzm-rel): RelHyps' rh_unr / rh_unr_bind are ONE-SIDED (side 1 is
   unreachable, side 2 is any computation), as a forward simulation gives them *)
Hypothesis Hunr : forall A B (R : A -> B -> Prop) (m2 : M MSt B), RM R (gunr ops1 (A := A)) m2.
Hypothesis Hunr_bind : forall A B C (R : B -> C -> Prop) (k : A -> M GSt B) (m2 : M MSt C),
  RM R (gbind ops1 (gunr ops1) k) m2.
Hypothesis Hassoc1 : forall A B C D (R : C -> D -> Prop) (m : M GSt A) (f : A -> M GSt B) (k : B -> M GSt C)
  (m2 : M MSt D), RM R (gbind ops1 m (fun x => gbind ops1 (f x) k)) m2 -> RM R (gbind ops1 (gbind ops1 m f) k) m2.
Hypothesis Hassoc2 : forall A B C D (R : C -> D -> Prop) (m1 : M GSt C) (m : M MSt A) (f : A -> M MSt B)
  (k : B -> M MSt D), RM R m1 (gbind ops2 m (fun x => gbind ops2 (f x) k)) -> RM R m1 (gbind ops2 (gbind ops2 m f) k).
Hypothesis Hwrite : forall fd bs, RM (Rsysw bs) (gsys_write ops1 fd bs) (gsys_write ops2 fd bs).
Hypothesis Hread : forall fd n, RM (Rsysr n) (gsys_read ops1 fd n) (gsys_read ops2 fd n).
Hypothesis Hlseek : forall fd off w, RM Rsys (gsys_lseek ops1 fd off w) (gsys_lseek ops2 fd off w).
Hypothesis Hclose : forall fd, RM Rsys (gsys_close ops1 fd) (gsys_close ops2 fd).
Hypothesis Hopen : forall path fl md, open_pathb path = true ->
  RM Ropen (gsys_open ops1 path fl md) (gsys_open ops2 path fl md).
Hypothesis Hfcntl : forall fd c a, RM Rsys (gsys_fcntl ops1 fd c a) (gsys_fcntl ops2 fd c a).

(** THE RECORD at minigzip's instance. *)
Theorem relhyps_mg : RelHyps ops1 ops2 RDz RI (@RM).
Proof.
  exact (@Build_RelHyps _ _ _ _ _ _ _ _ ops1 ops2 RDz RI (@RM)
           Hret Hbind Hunr Hunr_bind Hmono Hassoc1 Hassoc2 Hmalloc Hfree Hfresh
           Hwrite Hread Hlseek Hclose Hopen Hfcntl (fun _ => eq_refl) (fun _ _ => eq_refl)
           rz_d_init2 rz_d_deflate rz_d_reset rz_d_params rz_d_end HI_init2 HI_inflate HI_reset HI_end).
Qed.

End Mon.

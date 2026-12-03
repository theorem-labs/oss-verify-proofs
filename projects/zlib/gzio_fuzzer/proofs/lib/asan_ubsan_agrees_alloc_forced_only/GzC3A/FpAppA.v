(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require FmtFp_split.
Import ListNotations.
Open Scope Z_scope.

Module GF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GS := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P.FmtFp_split.

(** an output [o] in front of a result's output *)
Definition lapp (o : list Z) (r : option (list Z)) : option (list Z) :=
  match r with Some y => Some (o ++ y) | None => None end.
Definition oapp (o : list Z) (r : option (list Z * Z)) : option (list Z * Z) :=
  match r with Some (y, v) => Some (o ++ y, v) | None => None end.
Definition papp (o : list Z) (r : option (Z * list Z)) : option (Z * list Z) :=
  match r with Some (d, y) => Some (d, o ++ y) | None => None end.
Definition tapp (o : list Z) (r : option (Z * Z * list Z)) : option (Z * Z * list Z) :=
  match r with Some (d, p, y) => Some (d, p, o ++ y) | None => None end.

(* left-nested tuples into their components *)
Ltac tup p :=
  lazymatch type of p with
  | (_ * _)%type => let a := fresh "a" in let b := fresh "b" in destruct p as [a b]; tup a
  | _ => idtac
  end.

(* one step: a scrutinee or test that does not mention the prefix [o] (the computation both sides share).  Tests
   go first: an output built under a test ([if .. then out o [c] else o]) must be split before the callee that
   takes it can be rewritten on the left, or the right side's copy of that callee would be split alone. *)
Ltac shared o :=
  first
  [ match goal with
    | |- context [if ?b then _ else _] =>
        lazymatch b with context [o] => fail | _ => destruct b end
    end
  | match goal with
    | |- context [match ?E with pair _ _ => _ end] =>
        lazymatch E with context [o] => fail | _ => let q := fresh "q" in generalize E; intros q; tup q end
    end
  | match goal with
    | |- context [match ?E with GF.Ret _ => _ | GF.Cont _ => _ end] =>
        lazymatch E with context [o] => fail | _ => let v := fresh "v" in let q := fresh "q" in
                                                    destruct E as [v|q]; [|tup q] end
    end
  | match goal with
    | |- context [match ?E with Some _ => _ | None => _ end] =>
        lazymatch E with context [o] => fail | _ => let p := fresh "p" in destruct E as [p|]; [tup p|] end
    end ].

(* [rw] rewrites the callees' append lemmas at the prefix [o] *)
Ltac app_norm rw :=
  cbn beta iota zeta; unfold GF.out; cbn [lapp oapp papp tapp]; rewrite <- ?app_assoc; rw;
  cbn [lapp oapp papp tapp]; rewrite <- ?app_assoc.
Ltac app_solve o rw := repeat (app_norm rw; try reflexivity; shared o).

Lemma pad_loop_app : forall c fuel l o x,
  GF.pad_loop c fuel (l, o ++ x) = papp o (GF.pad_loop c fuel (l, x)).
Proof.
  intros c fuel. induction fuel as [|f IH]; intros l o x; cbn [GF.pad_loop]; [reflexivity|].
  destruct (256 <=? l); [|reflexivity].
  unfold GF.pad_loop_body, GF.out. cbn beta iota zeta. rewrite <- app_assoc. apply IH.
Qed.

Lemma pad_app : forall o x c w l fl, GF.pad (o ++ x) c w l fl = lapp o (GF.pad x c w l fl).
Proof.
  intros o x c w l fl. unfold GF.pad.
  app_solve o ltac:(rewrite ?(pad_loop_app _ _ _ o)).
Qed.

Lemma fint_body_app : forall big a d o x,
  GF.fmt_fp_fint_body big a (d, o ++ x) = papp o (GF.fmt_fp_fint_body big a (d, x)).
Proof. intros big a d o x. unfold GF.fmt_fp_fint_body. app_solve o idtac. Qed.

Lemma fint_app : forall fuel big a r d o x,
  GF.fmt_fp_fint fuel big a r (d, o ++ x) = papp o (GF.fmt_fp_fint fuel big a r (d, x)).
Proof.
  intros fuel big a r. induction fuel as [|f IH]; intros d o x; cbn [GF.fmt_fp_fint]; [reflexivity|].
  destruct (d <=? r); [|reflexivity].
  rewrite fint_body_app. destruct (GF.fmt_fp_fint_body big a (d, x)) as [[d1 y1]|]; [|reflexivity].
  cbn [papp]. apply IH.
Qed.

Lemma ffrac_body_app : forall big d p o x,
  GF.fmt_fp_ffrac_body big (d, p, o ++ x) = tapp o (GF.fmt_fp_ffrac_body big (d, p, x)).
Proof. intros big d p o x. unfold GF.fmt_fp_ffrac_body. app_solve o idtac. Qed.

Lemma ffrac_app : forall fuel big z d p o x,
  GF.fmt_fp_ffrac fuel big z (d, p, o ++ x) = tapp o (GF.fmt_fp_ffrac fuel big z (d, p, x)).
Proof.
  intros fuel big z. induction fuel as [|f IH]; intros d p o x; cbn [GF.fmt_fp_ffrac]; [reflexivity|].
  destruct ((d <? z) && (0 <? p)); [|reflexivity].
  rewrite ffrac_body_app. destruct (GF.fmt_fp_ffrac_body big (d, p, x)) as [[[d1 p1] y1]|]; [|reflexivity].
  cbn [tapp]. apply IH.
Qed.

Lemma emit_f_app : forall o x big a r z p fl,
  GF.fmt_fp_emit_f (o ++ x) big a r z p fl = lapp o (GF.fmt_fp_emit_f x big a r z p fl).
Proof.
  intros o x big a r z p fl. unfold GF.fmt_fp_emit_f.
  app_solve o ltac:(rewrite ?(fint_app _ _ _ _ _ o), ?(ffrac_app _ _ _ _ _ o), ?(pad_app o)).
Qed.

Lemma eloop_body_app : forall big a fl d p o x,
  GF.fmt_fp_eloop_body big a fl (d, p, o ++ x) = tapp o (GF.fmt_fp_eloop_body big a fl (d, p, x)).
Proof. intros big a fl d p o x. unfold GF.fmt_fp_eloop_body. app_solve o idtac. Qed.

Lemma eloop_app : forall fuel big a z fl d p o x,
  GF.fmt_fp_eloop fuel big a z fl (d, p, o ++ x) = tapp o (GF.fmt_fp_eloop fuel big a z fl (d, p, x)).
Proof.
  intros fuel big a z fl. induction fuel as [|f IH]; intros d p o x; cbn [GF.fmt_fp_eloop]; [reflexivity|].
  destruct ((d <? z) && (0 <=? p)); [|reflexivity].
  rewrite eloop_body_app. destruct (GF.fmt_fp_eloop_body big a fl (d, p, x)) as [[[d1 p1] y1]|]; [|reflexivity].
  cbn [tapp]. apply IH.
Qed.

Lemma emit_e_app : forall o x big a z p fl ebuf0 estr,
  GF.fmt_fp_emit_e (o ++ x) big a z p fl ebuf0 estr = lapp o (GF.fmt_fp_emit_e x big a z p fl ebuf0 estr).
Proof.
  intros o x big a z p fl ebuf0 estr. unfold GF.fmt_fp_emit_e.
  app_solve o ltac:(rewrite ?(eloop_app _ _ _ _ _ _ _ o), ?(pad_app o)).
Qed.

Lemma nonfin_app : forall o x y w fl t prefix pl,
  GF.fmt_fp_nonfin (o ++ x) y w fl t prefix pl = oapp o (GF.fmt_fp_nonfin x y w fl t prefix pl).
Proof.
  intros o x y w fl t prefix pl. unfold GF.fmt_fp_nonfin.
  app_solve o ltac:(rewrite ?(pad_app o)).
Qed.

Lemma ffp_H_app : forall o x w fl t p prefix pl big a r z e,
  GS.ffp_H (o ++ x) w fl t p prefix pl big a r z e = oapp o (GS.ffp_H x w fl t p prefix pl big a r z e).
Proof.
  intros o x w fl t p prefix pl big a r z e. unfold GS.ffp_H.
  app_solve o ltac:(rewrite ?(pad_app o), ?(emit_f_app o), ?(emit_e_app o)).
Qed.

Lemma ffp_G_app : forall o x w fl t p prefix pl big a r z,
  GS.ffp_G (o ++ x) w fl t p prefix pl big a r z = oapp o (GS.ffp_G x w fl t p prefix pl big a r z).
Proof.
  intros o x w fl t p prefix pl big a r z. rewrite !GS.ffp_G_eq.
  app_solve o ltac:(rewrite ?(ffp_H_app o)).
Qed.

Lemma ffp_C_app : forall o x w fl t y p prefix pl,
  GS.ffp_C (o ++ x) w fl t y p prefix pl = oapp o (GS.ffp_C x w fl t y p prefix pl).
Proof.
  intros o x w fl t y p prefix pl.
  unfold GS.ffp_C, GS.ffp_C2, GS.ffp_D, GS.ffp_E, GS.ffp_F.
  app_solve o ltac:(rewrite ?(ffp_G_app o)).
Qed.

Lemma fmt_fp_app : forall o x y w p fl t, GF.fmt_fp (o ++ x) y w p fl t = oapp o (GF.fmt_fp x y w p fl t).
Proof.
  intros o x y w p fl t. rewrite !GS.fmt_fp_split.
  app_solve o ltac:(rewrite ?(nonfin_app o), ?(ffp_C_app o)).
Qed.

Lemma fmt_fp_app0 : forall o y w p fl t, GF.fmt_fp o y w p fl t = oapp o (GF.fmt_fp [] y w p fl t).
Proof. intros o y w p fl t. pose proof (fmt_fp_app o [] y w p fl t) as H. rewrite app_nil_r in H. exact H. Qed.

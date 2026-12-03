(* [comment removed for export]








 *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_convs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition renders (F : list Z) (args : list parg) (line : list Z) : Prop :=
  exists ps, printf_pieces F args = Some (ps, zlength line) /\ concat ps = line.

Lemma renders_intro : forall F args line ps r,
  printf_pieces F args = Some (ps, r) -> concat ps = line -> renders F args line.
Proof.
  intros F args line ps r P C. exists ps. pose proof (printf_pieces_length _ _ _ _ P) as L. rewrite C in L. subst r. split; [exact P | exact C].
Qed.

(** what a consumer reads off [renders] *)
Lemma renders_elim : forall F args line, renders F args line ->
  exists ps r, printf_pieces F args = Some (ps, r) /\ concat ps = line /\ r = zlength line.
Proof. intros F args line [ps [P C]]. exists ps, (zlength line). split; [exact P|]. split; [exact C | reflexivity]. Qed.

(* ----------------------------------------------------------------- *)
(** bridges in the shapes the lines use *)
Lemma sdecZ_nonneg : forall x, 0 <= x -> sdecZ x = udecZ x.
Proof. intros x Hx. unfold sdecZ. replace (x <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.
Lemma concat_pct_d_pieces_N : forall n, Z.of_N n < 2^31 -> concat (pct_d_conv_pieces (Z.of_N n)) = udecN n.
Proof. intros n Hn. unfold udecN. rewrite concat_pct_d_pieces by lia. apply sdecZ_nonneg. lia. Qed.
Lemma concat_udec_pieces_N : forall n, Z.of_N n < 2^64 -> concat (udec_pieces (Z.of_N n)) = udecN n.
Proof. intros n Hn. unfold udecN. apply concat_udec_pieces. lia. Qed.

(* ----------------------------------------------------------------- *)
(** the evaluation tactic: fuel, then literal / directive / NUL steps; then the concat side *)
Ltac pp_fuel := unfold printf_pieces;
  match goal with |- context [printf_pieces_loop (Datatypes.length ?l) ?f ?a ?c] =>
    let n := eval vm_compute in (Datatypes.length l) in let f' := eval vm_compute in f in
    change (printf_pieces_loop (Datatypes.length l) f a c) with (printf_pieces_loop n f' a c) end.
Ltac pp_step := first [ pp_nul | pp_lit
                      | pp_conv conv_pieces_u | pp_conv conv_pieces_lu | pp_conv conv_pieces_d' | pp_conv conv_pieces_ld
                      | pp_conv conv_pieces_x16 | pp_conv conv_pieces_s' ].
Ltac pp_concat :=
  cbn [concat]; repeat (rewrite concat_app; cbn [concat]);
  rewrite ?concat_udec_pieces_N, ?concat_pct_d_pieces_N by lia;
  rewrite ?concat_udec_pieces, ?concat_pct_d_pieces, ?concat_x16_pieces by lia;
  cbn [Datatypes.app]; rewrite ?app_nil_r; try reflexivity.
Ltac pp_bounds :=
  repeat match goal with
  | |- context [PA_u ?u] => lazymatch goal with | _ : 1 <= udec_len u <= 20 |- _ => fail | _ => pose proof (udec_len_bound u ltac:(lia)) end
  | |- context [PA_lu ?u] => lazymatch goal with | _ : 1 <= udec_len u <= 20 |- _ => fail | _ => pose proof (udec_len_bound u ltac:(lia)) end
  | |- context [PA_i ?i] => lazymatch goal with | _ : 1 <= pct_d_conv_len i <= 21 |- _ => fail | _ => pose proof (pct_d_conv_len_bound i) end
  | |- context [PA_li ?i] => lazymatch goal with | _ : 1 <= pct_d_conv_len i <= 21 |- _ => fail | _ => pose proof (pct_d_conv_len_bound i) end
  end.
Ltac pp_line := pp_bounds; eapply renders_intro; [pp_fuel; repeat pp_step; reflexivity | pp_concat].

(* ================================================================= *)
(** ** dsl_vop / vop_check lines (dsl.h VM frames) *)
(* ================================================================= *)
Lemma line_expect_short : renders FMT_expect_short [] (s"expect short sub=- FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_allocs : forall a, 0 <= a < 2^32 ->
  renders FMT_allocs [PA_u a] (s"allocs n=" ++ udecZ a ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_digest_short : renders FMT_expect_digest_short [] (s"expect digest short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_digest : forall want got (ok : bool), 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_digest [PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_count_short : renders FMT_expect_count_short [] (s"expect count short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_count_unknown : forall sel, 0 <= sel < 2^32 ->
  renders FMT_expect_count_unknown [PA_u sel] (s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_count : forall sel want got (ok : bool), 0 <= sel < 2^32 -> 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_count [PA_u sel; PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want ++ s" got=" ++ udecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_last_short : renders FMT_expect_last_short [] (s"expect last short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_last_unknown : forall want, 0 <= want < 2^32 ->
  renders FMT_expect_last_unknown [PA_u want] (s"expect last want=" ++ udecZ want ++ s" unknown FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_last : forall want got (ok : bool), 0 <= want < 2^32 -> -2^31 <= got < 2^31 ->
  renders FMT_expect_last [PA_u want; PA_i got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect last want=" ++ udecZ want ++ s" got=" ++ sdecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_live_short : renders FMT_expect_live_short [] (s"expect live short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_live_range : forall kind, 0 <= kind < 2^32 ->
  renders FMT_expect_live_range [PA_u kind] (s"expect live kind=" ++ udecZ kind ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_live : forall kind want (got : N) (ok : bool), 0 <= kind < 2^32 -> 0 <= want < 2^32 -> Z.of_N got < 2^32 ->
  renders FMT_expect_live [PA_u kind; PA_u want; PA_u (Z.of_N got); PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect live kind=" ++ udecZ kind ++ s" want=" ++ udecZ want ++ s" got=" ++ udecN got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_slot_short : renders FMT_expect_slot_short [] (s"expect slot short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_slot_range : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_slot_range [PA_u slot] (s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_slot : forall slot kind hk (ok : bool), 0 <= slot < 2^32 -> 0 <= kind < 2^32 -> -2^31 <= hk < 2^31 ->
  renders FMT_expect_slot [PA_u slot; PA_u kind; PA_i hk; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ kind ++ s" got=" ++ sdecZ hk ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_obj_short : renders FMT_expect_obj_short [] (s"expect obj short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_obj_range : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_obj_range [PA_u slot] (s"expect obj slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_dead : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_obj_dead [PA_u slot] (s"expect obj slot=" ++ udecZ slot ++ s" dead FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_kind : forall slot kind hk, 0 <= slot < 2^32 -> 0 <= kind < 2^32 -> -2^31 <= hk < 2^31 ->
  renders FMT_expect_obj_kind [PA_u slot; PA_u kind; PA_i hk]
          (s"expect obj slot=" ++ udecZ slot ++ s" want kind=" ++ udecZ kind ++ s" got kind=" ++ sdecZ hk ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_unsupported : forall slot kind, 0 <= slot < 2^32 -> 0 <= kind < 2^32 ->
  renders FMT_expect_obj_unsupported [PA_u slot; PA_u kind]
          (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind ++ s" unsupported FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj : forall slot kind want_n want_h (n : N) h (sfx : list Z) (ok : bool),
  0 <= slot < 2^32 -> 0 <= kind < 2^32 -> 0 <= want_n < 2^64 -> 0 <= want_h < 2^64 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 -> zlength sfx <= 16 ->
  renders FMT_expect_obj [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N n); PA_lu h; PA_s sfx; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
           ++ s" want=" ++ udecZ want_n ++ s"/" ++ hex16 want_h
           ++ s" got=" ++ udecN n ++ s"/" ++ hex16 h
           ++ sfx ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof.
  intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity).
  pose proof (zlength_nonneg' sfx). pp_line.
Qed.

Lemma line_expect_alloc_short : renders FMT_expect_alloc_short [] (s"expect alloc short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_alloc : forall want got (ok : bool), 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_alloc [PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_unknown : forall sub, 0 <= sub < 2^32 ->
  renders FMT_expect_unknown [PA_u sub] (s"expect unknown sub=" ++ udecZ sub ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

(* ================================================================= *)
(** ** dsl_snap lines *)
(* ================================================================= *)
Lemma line_snap_slot_noser : forall (i : N) kind, Z.of_N i < 2^31 -> -2^31 <= kind < 2^31 ->
  renders FMT_snap_slot_noser [PA_i (Z.of_N i); PA_i kind]
          (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ kind ++ s" ser=-" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_snap_slot : forall (i : N) kind (n : N) h (sfx : list Z),
  Z.of_N i < 2^31 -> -2^31 <= kind < 2^31 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 -> zlength sfx <= 16 ->
  renders FMT_snap_slot [PA_i (Z.of_N i); PA_i kind; PA_lu (Z.of_N n); PA_lu h; PA_s sfx]
          (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ kind ++ s" ser=" ++ udecN n ++ s"/" ++ hex16 h ++ sfx ++ [10]).
Proof. intros. pose proof (zlength_nonneg' sfx). pp_line. Qed.

Lemma line_snap_digest : forall dg st ok err skip last (live : N),
  0 <= dg < 2^64 -> 0 <= st < 2^64 -> 0 <= ok < 2^64 -> 0 <= err < 2^64 -> 0 <= skip < 2^64 -> -2^31 <= last < 2^31 -> Z.of_N live < 2^32 ->
  renders FMT_snap_digest [PA_lu dg; PA_lu st; PA_lu ok; PA_lu err; PA_lu skip; PA_i last; PA_u (Z.of_N live)]
          (s"snap digest=" ++ hex16 dg ++ s" steps=" ++ udecZ st ++ s" ok=" ++ udecZ ok ++ s" err=" ++ udecZ err
           ++ s" skip=" ++ udecZ skip ++ s" last=" ++ sdecZ last ++ s" live=" ++ udecN live ++ [10]).
Proof. intros. pp_line. Qed.

(* ================================================================= *)
(** ** dsl_unreached, the summary line, dsl_report *)
(* ================================================================= *)
Lemma line_expect_unreached : forall n budget, 0 <= n < 2^64 -> 0 <= budget < 2^64 ->
  renders FMT_expect_unreached [PA_lu n; PA_lu budget]
          (s"expect unreached n=" ++ udecZ n ++ s" budget=" ++ udecZ budget ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_summary : forall (name : list Z) rep st ok err skip chk fail out dg,
  zlength name <= 64 -> 0 <= rep < 2^32 -> 0 <= st < 2^64 -> 0 <= ok < 2^64 -> 0 <= err < 2^64 -> 0 <= skip < 2^64 ->
  0 <= chk < 2^64 -> 0 <= fail < 2^64 -> 0 <= out < 2^64 -> 0 <= dg < 2^64 ->
  renders FMT_summary [PA_s name; PA_u rep; PA_lu st; PA_lu ok; PA_lu err; PA_lu skip; PA_lu chk; PA_lu fail; PA_lu out; PA_lu dg]
          (name ++ s" rep=" ++ udecZ rep ++ s" steps=" ++ udecZ st
           ++ s" ok=" ++ udecZ ok ++ s" err=" ++ udecZ err
           ++ s" skip=" ++ udecZ skip ++ s" chk=" ++ udecZ chk
           ++ s" fail=" ++ udecZ fail ++ s" out=" ++ udecZ out
           ++ s" digest=" ++ hex16 dg ++ [10]).
Proof. intros. pose proof (zlength_nonneg' name). pp_line. Qed.

Lemma line_report : forall (what : list Z) rc (n : N) h,
  zlength what <= 64 -> -2^31 <= rc < 2^31 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 ->
  renders FMT_report [PA_s what; PA_i rc; PA_lu (Z.of_N n); PA_lu h]
          (what ++ s" rc=" ++ sdecZ rc ++ s" n=" ++ udecN n ++ s" h=" ++ hex16 h ++ [10]).
Proof. intros. pose proof (zlength_nonneg' what). pp_line. Qed.

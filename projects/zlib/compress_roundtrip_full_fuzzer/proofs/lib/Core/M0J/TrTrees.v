(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): inflate_table of the two models (Z/Inftrees against
   spec/zmodel/Inftrees) gives the same answer at the translated code type. The helpers over shared types are equal
   through the loop lemmas (never by conversion: their loops have literal bounds); it_step is walked in lockstep;
   it_loop by tr_iterZ. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLoop
  Core.M0J.TrFastA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.Inftrees
  ubsan_halts.ZlibSpec.zmodel.Inftrees.
Open Scope Z_scope.

Lemma loopZ_id : forall {A} n (step step' : A -> bool * A) a,
  (forall a, step' a = step a) -> ubsan_halts.ZlibSpec.zmodel.ZIface.loopZ n step' a = ubsan_halts.Z.ZIface.loopZ n step
    a.
Proof.
  intros A n step step' a H. symmetry. apply (tr_loopZ (fun x : A => x)). intros a0. rewrite H. split; reflexivity.
Qed.

Lemma iterZ_id : forall {A B} n (step step' : A -> A + B) (d d' : A -> B) a,
  (forall a, step' a = step a) -> (forall a, d' a = d a) -> ubsan_halts.ZlibSpec.zmodel.ZIface.iterZ n step' d' a =
    ubsan_halts.Z.ZIface.iterZ n step d a.
Proof.
  intros A B n step step' d d' a H HD. symmetry.
  apply (tr_iterZ (fun x : A => x) (fun x : B => x)); [| intros a0; rewrite HD; reflexivity].
  intros a0. rewrite H. destruct (step a0); reflexivity.
Qed.

Lemma forZ_id : forall {A} lo hi (body body' : Z -> A -> A) a,
  (forall i a, body' i a = body i a) -> ubsan_halts.ZlibSpec.zmodel.ZIface.forZ lo hi body' a =
    ubsan_halts.Z.ZIface.forZ lo hi body a.
Proof.
  intros A lo hi body body' a H. unfold ubsan_halts.ZlibSpec.zmodel.ZIface.forZ, ubsan_halts.Z.ZIface.forZ. f_equal.
    apply loopZ_id.
  intros [i a0]. rewrite H. reflexivity.
Qed.

Definition trCT (t : ubsan_halts.Z.InflateState.codetype) : ubsan_halts.ZlibSpec.zmodel.InflateState.codetype :=
  match t with ubsan_halts.Z.InflateState.CODES => ubsan_halts.ZlibSpec.zmodel.InflateState.CODES |
    ubsan_halts.Z.InflateState.LENS => ubsan_halts.ZlibSpec.zmodel.InflateState.LENS | ubsan_halts.Z.InflateState.DISTS
    => ubsan_halts.ZlibSpec.zmodel.InflateState.DISTS end.

Lemma t_zero_count : forall c, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_zero_count c =
  ubsan_halts.Z.Inftrees.it_zero_count c.
Proof. intros c. apply forZ_id; reflexivity. Qed.
Lemma t_count : forall l o n c, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_count l o n c = ubsan_halts.Z.Inftrees.it_count
  l o n c.
Proof. intros l o n c. apply forZ_id; reflexivity. Qed.
Lemma t_find_max : forall c, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_find_max c = ubsan_halts.Z.Inftrees.it_find_max c.
Proof. intros c. apply loopZ_id; reflexivity. Qed.
Lemma t_find_min : forall c m, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_find_min c m = ubsan_halts.Z.Inftrees.it_find_min
  c m.
Proof. intros c m. apply loopZ_id; reflexivity. Qed.
Lemma t_left_check : forall c, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_left_check c =
  ubsan_halts.Z.Inftrees.it_left_check c.
Proof. intros c. apply iterZ_id; intros a0; try destruct a0; reflexivity. Qed.
Lemma t_offs : forall c o, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_offs c o = ubsan_halts.Z.Inftrees.it_offs c o.
Proof. intros c o. unfold ubsan_halts.ZlibSpec.zmodel.Inftrees.it_offs, ubsan_halts.Z.Inftrees.it_offs. apply forZ_id;
  reflexivity. Qed.
Lemma t_sort : forall l o n ow, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_sort l o n ow = ubsan_halts.Z.Inftrees.it_sort l
  o n ow.
Proof. intros l o n ow. apply forZ_id; intros i [of w]; reflexivity. Qed.
Lemma t_fill : forall h i hu d n f t, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_fill h i hu d n f t =
  ubsan_halts.Z.Inftrees.it_fill h i hu d n f t.
Proof. intros. unfold ubsan_halts.ZlibSpec.zmodel.Inftrees.it_fill, ubsan_halts.Z.Inftrees.it_fill. f_equal; apply
  loopZ_id; intros [f0 t0]; reflexivity. Qed.
Lemma t_incr_back : forall h l, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_incr_back h l =
  ubsan_halts.Z.Inftrees.it_incr_back h l.
Proof. intros h l. apply loopZ_id; reflexivity. Qed.
Lemma t_subtable_curr : forall c l d m, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_subtable_curr c l d m =
  ubsan_halts.Z.Inftrees.it_subtable_curr c l d m.
Proof. intros. unfold ubsan_halts.ZlibSpec.zmodel.Inftrees.it_subtable_curr, ubsan_halts.Z.Inftrees.it_subtable_curr.
  f_equal; apply loopZ_id; intros [cu lf]; reflexivity. Qed.
Lemma t_match : forall t, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_match (trCT t) = ubsan_halts.Z.Inftrees.it_match t.
  Proof. intros []; reflexivity. Qed.
Lemma t_base : forall t w i, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_base (trCT t) w i = ubsan_halts.Z.Inftrees.it_base
  t w i. Proof. intros []; reflexivity. Qed.
Lemma t_extra : forall t w i, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_extra (trCT t) w i =
  ubsan_halts.Z.Inftrees.it_extra t w i. Proof. intros []; reflexivity. Qed.
Lemma t_not_enough : forall t u, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_not_enough (trCT t) u =
  ubsan_halts.Z.Inftrees.it_not_enough t u. Proof. intros []; reflexivity. Qed.
Lemma t_eqb_codes : forall t, ubsan_halts.ZlibSpec.zmodel.Inftrees.codetype_eqb (trCT t)
  ubsan_halts.ZlibSpec.zmodel.InflateState.CODES = ubsan_halts.Z.Inftrees.codetype_eqb t
  ubsan_halts.Z.InflateState.CODES. Proof. intros []; reflexivity. Qed.
Lemma h_code_pack : ubsan_halts.ZlibSpec.zmodel.InflateState.code_pack = ubsan_halts.Z.InflateState.code_pack. Proof.
  reflexivity. Qed.
Lemma h_wrap16 : ubsan_halts.ZlibSpec.zmodel.ZIface.wrap16 = ubsan_halts.Z.ZIface.wrap16. Proof. reflexivity. Qed.
Lemma h_swrap32 : ubsan_halts.ZlibSpec.zmodel.ZIface.swrap32 = ubsan_halts.Z.ZIface.swrap32. Proof. reflexivity. Qed.
Lemma h_arr_make : forall A, @ubsan_halts.ZlibSpec.zmodel.ZIface.arr_make A = @ubsan_halts.Z.ZIface.arr_make A. Proof.
  reflexivity. Qed.
#[global] Hint Rewrite t_zero_count t_count t_find_max t_find_min t_left_check t_offs t_sort t_fill t_incr_back
  t_subtable_curr t_match t_base t_extra t_not_enough t_eqb_codes h_code_pack h_wrap16 h_swrap32 h_arr_make : trt.

(* the same helpers as FUNCTION equalities (closed left sides match syntactically; an applied left side lets rewrite
   unify two different helpers by unfolding their literal-bound loops) *)
Lemma f_zero_count : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_zero_count = ubsan_halts.Z.Inftrees.it_zero_count.
Proof. apply functional_extensionality. exact t_zero_count. Qed.
Lemma f_count : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_count = ubsan_halts.Z.Inftrees.it_count.
Proof. do 4 (apply functional_extensionality; intro). apply t_count. Qed.
Lemma f_find_max : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_find_max = ubsan_halts.Z.Inftrees.it_find_max.
Proof. apply functional_extensionality. exact t_find_max. Qed.
Lemma f_find_min : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_find_min = ubsan_halts.Z.Inftrees.it_find_min.
Proof. do 2 (apply functional_extensionality; intro). apply t_find_min. Qed.
Lemma f_left_check : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_left_check = ubsan_halts.Z.Inftrees.it_left_check.
Proof. apply functional_extensionality. exact t_left_check. Qed.
Lemma f_offs : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_offs = ubsan_halts.Z.Inftrees.it_offs.
Proof. do 2 (apply functional_extensionality; intro). apply t_offs. Qed.
Lemma f_sort : ubsan_halts.ZlibSpec.zmodel.Inftrees.it_sort = ubsan_halts.Z.Inftrees.it_sort.
Proof. do 4 (apply functional_extensionality; intro). apply t_sort. Qed.
#[global] Hint Rewrite f_zero_count f_count f_find_max f_find_min f_left_check f_offs f_sort h_code_pack h_wrap16
  h_swrap32 h_arr_make : trtf.

Definition trCtx (x : ubsan_halts.Z.Inftrees.ItCtx) : ubsan_halts.ZlibSpec.zmodel.Inftrees.ItCtx :=
  ubsan_halts.ZlibSpec.zmodel.Inftrees.mkItCtx (trCT (ubsan_halts.Z.Inftrees.x_ty x)) (ubsan_halts.Z.Inftrees.x_lens x)
    (ubsan_halts.Z.Inftrees.x_lens_ofs x) (ubsan_halts.Z.Inftrees.x_table x) (ubsan_halts.Z.Inftrees.x_root x)
    (ubsan_halts.Z.Inftrees.x_max x) (ubsan_halts.Z.Inftrees.x_mask x).
Definition trSt (st : ubsan_halts.Z.Inftrees.ItSt) : ubsan_halts.ZlibSpec.zmodel.Inftrees.ItSt :=
  ubsan_halts.ZlibSpec.zmodel.Inftrees.mkItSt (ubsan_halts.Z.Inftrees.t_huff st) (ubsan_halts.Z.Inftrees.t_sym st)
    (ubsan_halts.Z.Inftrees.t_len st) (ubsan_halts.Z.Inftrees.t_next st) (ubsan_halts.Z.Inftrees.t_curr st)
    (ubsan_halts.Z.Inftrees.t_drop st) (ubsan_halts.Z.Inftrees.t_low st)
            (ubsan_halts.Z.Inftrees.t_used st) (ubsan_halts.Z.Inftrees.t_min st) (ubsan_halts.Z.Inftrees.t_count st)
              (ubsan_halts.Z.Inftrees.t_tbl st) (ubsan_halts.Z.Inftrees.t_work st).
Definition trStep (r : ubsan_halts.Z.Inftrees.ItStep) : ubsan_halts.ZlibSpec.zmodel.Inftrees.ItStep :=
  match r with ubsan_halts.Z.Inftrees.ItCont s => ubsan_halts.ZlibSpec.zmodel.Inftrees.ItCont (trSt s) |
    ubsan_halts.Z.Inftrees.ItBreak s => ubsan_halts.ZlibSpec.zmodel.Inftrees.ItBreak (trSt s) |
    ubsan_halts.Z.Inftrees.ItFail s => ubsan_halts.ZlibSpec.zmodel.Inftrees.ItFail (trSt s) end.

Lemma t_step : forall x st, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_step (trCtx x) (trSt st) = trStep
  (ubsan_halts.Z.Inftrees.it_step x st).
Proof.
  intros [ty lens lo tb rt mx mk] [hu sy ln nx cu dr lw us mn co tl wk].
  cbv beta zeta delta [ubsan_halts.ZlibSpec.zmodel.Inftrees.it_step ubsan_halts.Z.Inftrees.it_step trCtx trSt
    ubsan_halts.ZlibSpec.zmodel.Inftrees.x_ty ubsan_halts.ZlibSpec.zmodel.Inftrees.x_lens
    ubsan_halts.ZlibSpec.zmodel.Inftrees.x_lens_ofs ubsan_halts.ZlibSpec.zmodel.Inftrees.x_table
    ubsan_halts.ZlibSpec.zmodel.Inftrees.x_root ubsan_halts.ZlibSpec.zmodel.Inftrees.x_max
    ubsan_halts.ZlibSpec.zmodel.Inftrees.x_mask
    ubsan_halts.Z.Inftrees.x_ty ubsan_halts.Z.Inftrees.x_lens ubsan_halts.Z.Inftrees.x_lens_ofs
      ubsan_halts.Z.Inftrees.x_table ubsan_halts.Z.Inftrees.x_root ubsan_halts.Z.Inftrees.x_max
      ubsan_halts.Z.Inftrees.x_mask ubsan_halts.ZlibSpec.zmodel.Inftrees.t_huff
      ubsan_halts.ZlibSpec.zmodel.Inftrees.t_sym ubsan_halts.ZlibSpec.zmodel.Inftrees.t_len
      ubsan_halts.ZlibSpec.zmodel.Inftrees.t_next ubsan_halts.ZlibSpec.zmodel.Inftrees.t_curr
    ubsan_halts.ZlibSpec.zmodel.Inftrees.t_drop ubsan_halts.ZlibSpec.zmodel.Inftrees.t_low
      ubsan_halts.ZlibSpec.zmodel.Inftrees.t_used ubsan_halts.ZlibSpec.zmodel.Inftrees.t_min
      ubsan_halts.ZlibSpec.zmodel.Inftrees.t_count ubsan_halts.ZlibSpec.zmodel.Inftrees.t_tbl
      ubsan_halts.ZlibSpec.zmodel.Inftrees.t_work ubsan_halts.Z.Inftrees.t_huff ubsan_halts.Z.Inftrees.t_sym
      ubsan_halts.Z.Inftrees.t_len ubsan_halts.Z.Inftrees.t_next ubsan_halts.Z.Inftrees.t_curr
    ubsan_halts.Z.Inftrees.t_drop ubsan_halts.Z.Inftrees.t_low ubsan_halts.Z.Inftrees.t_used
      ubsan_halts.Z.Inftrees.t_min ubsan_halts.Z.Inftrees.t_count ubsan_halts.Z.Inftrees.t_tbl
      ubsan_halts.Z.Inftrees.t_work].
  cbv iota.
  autorewrite with trt trh.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv iota beta).
  all: reflexivity.
Qed.

Definition trLoopR (r : ubsan_halts.Z.Inftrees.ItSt + ubsan_halts.Z.Inftrees.ItSt) :
  ubsan_halts.ZlibSpec.zmodel.Inftrees.ItSt + ubsan_halts.ZlibSpec.zmodel.Inftrees.ItSt :=
  match r with inl s => inl (trSt s) | inr s => inr (trSt s) end.

Lemma t_loop : forall x codes st, ubsan_halts.ZlibSpec.zmodel.Inftrees.it_loop (trCtx x) codes (trSt st) = trLoopR
  (ubsan_halts.Z.Inftrees.it_loop x codes st).
Proof.
  intros x codes st. unfold ubsan_halts.ZlibSpec.zmodel.Inftrees.it_loop, ubsan_halts.Z.Inftrees.it_loop. symmetry.
  apply (tr_iterZ trSt trLoopR); [| intros s; reflexivity].
  intros s. rewrite t_step. destruct (ubsan_halts.Z.Inftrees.it_step x s); reflexivity.
Qed.

Theorem t_inflate_table : forall ty lens lo codes tbl table bits work,
  ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table (trCT ty) lens lo codes tbl table bits work =
    ubsan_halts.Z.Inftrees.inflate_table ty lens lo codes tbl table bits work.
Proof.
  intros. unfold ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table, ubsan_halts.Z.Inftrees.inflate_table. autorewrite
    with trtf trh. rewrite ?t_not_enough, ?t_eqb_codes.
  destruct (ubsan_halts.Z.Inftrees.it_find_max _ =? 0); [reflexivity|].
  destruct (ubsan_halts.Z.Inftrees.it_left_check _) as [lft|]; [| reflexivity].
  destruct (_ && _); [reflexivity|].
  destruct (ubsan_halts.Z.Inftrees.it_sort _ _ _ _) as [of wk].
  destruct (ubsan_halts.Z.Inftrees.it_not_enough _ _); [reflexivity|].
  lazymatch goal with |- context [ubsan_halts.ZlibSpec.zmodel.Inftrees.it_loop ?X codes ?S] =>
    lazymatch goal with |- context [ubsan_halts.Z.Inftrees.it_loop ?X0 codes ?S0] =>
      replace (ubsan_halts.ZlibSpec.zmodel.Inftrees.it_loop X codes S) with
        (ubsan_halts.ZlibSpec.zmodel.Inftrees.it_loop (trCtx X0) codes (trSt S0)) by reflexivity end end.
  rewrite t_loop. destruct (ubsan_halts.Z.Inftrees.it_loop _ _ _) as [s|s]; cbn [trLoopR trSt
    ubsan_halts.ZlibSpec.zmodel.Inftrees.t_huff ubsan_halts.ZlibSpec.zmodel.Inftrees.t_tbl
    ubsan_halts.ZlibSpec.zmodel.Inftrees.t_next ubsan_halts.ZlibSpec.zmodel.Inftrees.t_len
    ubsan_halts.ZlibSpec.zmodel.Inftrees.t_drop
    ubsan_halts.ZlibSpec.zmodel.Inftrees.t_used ubsan_halts.ZlibSpec.zmodel.Inftrees.t_work]; autorewrite with trh trt;
      reflexivity.
Qed.

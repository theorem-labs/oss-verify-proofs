(** * spec/zmodel/InfBackArrs5 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, V: what the helpers keep (g-residue,           ;        's ARRAYS_FREE)

    [tabs s]: the three arrays and LEN's table fields (next, the two code pointers, their root bits).  [LV s (wa s L W C)]
    reads only [tabs s] and [C] ([LV_tabs]), so LEN's relation survives every step that keeps [tabs]:
    - the record updates of LEN and STORED keep [tabs] ([put_byte_tabs], [match_copy_trip_tabs], [back_fast_tabs], ...);
    - so do the decoders and the header helpers, which change registers and scalar fields only ([back_lsym_am_tabs],
      [back_dist_am_tabs], [back_stored_am_tabs]);
    - TYPE's header ends in LEN only through the fixed tables, which are valid and not dynamic ([back_type_am_len]);
    - STORED's header answers [false] only after a [go_bad] ([back_stored_am_bad]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InfBackArrs1 InfBackArrs2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** the three arrays and LEN's table fields *)
Definition tabs (s : inflate_state) : arr * arr * arr * Z * codeptr * codeptr * Z * Z :=
  (is_lens s, is_work s, is_codes s, is_next s, is_lencode s, is_distcode s, is_lenbits s, is_distbits s).

(** an answer's record keeps [tabs s] *)
Definition atabs {A} (s : inflate_state) (a : ares A) : Prop :=
  match a with ARun _ w | ALeave w | ARet _ w => tabs (w_s w) = tabs s end.

Lemma LV_tabs : forall s s' L W C, tabs s' = tabs s -> LV s (wa s L W C) -> LV s' (wa s' L W C).
Proof.
  intros s s' L W C E (T1 & T2 & D). unfold tabs in E.
  injection E as El Ew Ec En Elc Edc Elb Edb.
  unfold LV, TVL, TVD, dyn, CAG in *. rewrite wa_codes in D |- *.
  rewrite ?Ec, ?En, ?Elc, ?Edc, ?Elb, ?Edb. exact (conj T1 (conj T2 D)).
Qed.

(** the arrays of [tabs] give the lengths *)
Lemma AL3_tabs : forall s s', tabs s' = tabs s -> arr_len (is_lens s') = arr_len (is_lens s) /\
  arr_len (is_work s') = arr_len (is_work s) /\ arr_len (is_codes s') = arr_len (is_codes s).
Proof.
  intros s s' E. unfold tabs in E. injection E as El Ew Ec _ _ _ _ _. rewrite El, Ew, Ec. split; [|split]; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the record updates *)
(* ------------------------------------------------------------------------ *)

Lemma put_byte_tabs : forall w v, tabs (w_s (put_byte w v)) = tabs (w_s w).
Proof. intros [s c r] v. destruct s; reflexivity. Qed.

Lemma stored_copy_tabs : forall w, tabs (w_s (stored_copy w)) = tabs (w_s w).
Proof. intros [s c r]. destruct s; reflexivity. Qed.

Lemma match_copy_trip_tabs : forall w, tabs (w_s (match_copy_trip w)) = tabs (w_s w).
Proof.
  intros [s c r]. dst s. unfold match_copy_trip. wred.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma iset_mode_tabs : forall s m, tabs (iset_mode s m) = tabs s.
Proof. intros [] m; reflexivity. Qed.

Lemma iset_whave_tabs : forall s v, tabs (iset_whave s v) = tabs s.
Proof. intros [] v; reflexivity. Qed.

Lemma back_fast_tabs : forall w, tabs (w_s (back_fast w)) = tabs (w_s w).
Proof.
  intros [s c r]. dst s. unfold back_fast, inflate_fast_bk. wred.
  destruct (f_whave <? f_wsize); wred;
  (match goal with |- context [iterZ ?n ?st ?d ?a] => destruct (iterZ n st d a) as [f mm] end);
  (destruct mm as [[m [msg|]]|]; reflexivity).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the helpers, one run *)
(* ------------------------------------------------------------------------ *)

(** NEEDBITS / a decode on one run: the record keeps its state *)
Ltac nb1 :=
  match goal with |- context [NEEDBITS ?n (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (NEEDBITS_free n s s c c r eq_refl) as [_ K];
    destruct (NEEDBITS n (mkW s c r)) as [[] ?w|?w|?rc ?w]; destruct K as (?r' & -> & _)
  end.
Ltac dc1 :=
  match goal with |- context [DECODE_k ?k ?p ?ix ?nd (mkW ?s ?c ?r)] =>
    let K := fresh "K" in
    destruct (DECODE_k_par k p ix nd s s c c r eq_refl (fun h => eq_refl)) as [_ K];
    destruct (DECODE_k k p ix nd (mkW s c r)) as [?here ?w|?w|?rc ?w];
    [destruct K as (?hq & ?r' & ?Hhere & -> & _) | destruct K as (?r' & -> & _) | destruct K as (?r' & -> & _)]
  end.
(** drive one run to its answers *)
Ltac run1 := repeat (first [ progress nb1 | progress dc1
                           | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred).

Lemma go_bad_tabs : forall m s c r, atabs s (go_bad m (mkW s c r)).
Proof. intros m [] c r; reflexivity. Qed.

Lemma back_stored_am_tabs : forall s c r, atabs s (back_stored_am (mkW s c r)).
Proof. intros s c r. dst s. unfold back_stored_am. wred. run1; reflexivity. Qed.

Lemma back_lsym_am_tabs : forall s c r, atabs s (back_lsym_am (mkW s c r)).
Proof. intros s c r. dst s. unfold back_lsym_am. wred. run1; reflexivity. Qed.

Lemma back_dist_am_tabs : forall op s c r, atabs s (back_dist_am op (mkW s c r)).
Proof. intros op s c r. dst s. unfold back_dist_am, back_extra_am. wred. run1; reflexivity. Qed.

(** TYPE's header: LEN only through the fixed tables *)
Lemma back_type_am_len : forall s c r,
  match back_type_am (mkW s c r) with
  | ARun _ w' => is_mode (w_s w') = LEN -> TVL (w_s w') /\ TVD (w_s w') /\ ~ dyn (w_s w')
  | _ => True
  end.
Proof.
  intros s c r. dst s. unfold back_type_am. wred. run1; try exact I;
  first [ intros X; unfold DONE, STORED, TABLE, BAD, LEN in X; discriminate X
        | intros _; unfold TVL, TVD, TV, dyn; cbn [is_codes is_next is_lencode is_lenbits is_distcode is_distbits];
          split; [lia|]; split; [lia | intros F; exact F] ].
Qed.

(** STORED's header: [false] only after a [go_bad] *)
Lemma back_stored_am_bad : forall s c r,
  match back_stored_am (mkW s c r) with
  | ARun ok w' => ok = false -> is_mode (w_s w') = BAD
  | _ => True
  end.
Proof.
  intros s c r. dst s. unfold back_stored_am. wred. run1; try exact I;
  first [ intros _; reflexivity | intros X; discriminate X ].
Qed.

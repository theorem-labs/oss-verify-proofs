(* SPDX-License-Identifier: MIT *)
(* The image-free STAGED form of the plan check's anonymous-mmap grant, for the start-up hole-state pieces and their
   certificates. A PMmap plan node computes AsanPlanCore's mmap_null on a state with a knowledge list of about 1800
   entries in ONE vm sentence. Here the same computation is cut at its own let bindings into five stages (the size and
   guard, the grant facts, the grant filter, the new entry, the visible-range step), so a piece pays one stage per
   sentence. The equation lemma proves the stages compose to mmap_null exactly; nothing else is stated. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

Module HMM.
Section Staged.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.

(* the size and the guard of the grant: Some (ne, nlo, nhi) when mmap_null grants *)
Definition mn_args (cs : acs) (eager : bool) : option (expr * Z * Z) :=
  match mmap_len cs with
  | Some (ne, nlo, nhi) =>
      if (fresh_ok nx0 cs && expr_vars_lt (nxt cs) ne
          && gap_ok A cs nhi && (negb eager || budget_ok LIMIT cs nhi)
          && no_holes (a_maps cs))%bool then Some (ne, nlo, nhi) else None
  | None => None
  end.

(* the new facts of the granted range *)
Definition mn_kf (cs : acs) (ne : expr) (nlo : Z) : list kentry :=
  let v := nxt cs in
  let base := escale 4096 (EVar v) in
  let lb := lowbound A (a_maps cs) nlo in
  grant_facts A (kn cs) (a_maps cs) v base ne lb nlo ++ kdisj_new (a_maps cs) base ne.

(* the old facts the grant keeps *)
Definition mn_kg (cs : acs) : list kentry := kn_grant_filter A (kn cs) (a_maps cs).

(* the state with the new map entry *)
Definition mn_c1 (cs : acs) (kind : mkind) (eager : bool) (ne : expr) (nhi : Z) (kf kg : list kentry) : acs :=
  let v := nxt cs in
  let base := escale 4096 (EVar v) in
  add_entry cs (sr_upd (s_regs (a_ss cs)) 10 base) (kf ++ kg) (S v) (AM base ne kind) nhi eager (a_ylo cs).

(* the visible-range step *)
Definition mn_fin (cs : acs) (visible : bool) (ne : expr) (cs1 : acs) : option acs :=
  let base := escale 4096 (EVar (nxt cs)) in
  if visible then vis_add A LIMIT cs1 base ne ([KWr (SA base 0) ne; KZero (SA base 0) ne] ++ kn cs1) else Some cs1.

(* the grant filter in FOUR windows of the knowledge list (the predicate keeps the whole list as its context; only the
   list it walks is cut), then one clip of their concatenation *)
Definition h1 (l : list kentry) : list kentry := firstn (Nat.div (length l) 2) l.
Definition h2 (l : list kentry) : list kentry := skipn (Nat.div (length l) 2) l.
Definition hq (i : nat) (l : list kentry) : list kentry :=
  match i with O => h1 (h1 l) | 1%nat => h2 (h1 l) | 2%nat => h1 (h2 l) | _ => h2 (h2 l) end.
Definition gk_part (k : list kentry) (ms : list amap) (l : list kentry) : list kentry := List.filter (grant_keep_b A k ms) l.
Definition gk_join (ps : list (list kentry)) : list kentry := kimg_clip A (concat ps).

Lemma mn_kg_windows : forall cs,
  mn_kg cs = gk_join [gk_part (kn cs) (a_maps cs) (hq 0 (kn cs)); gk_part (kn cs) (a_maps cs) (hq 1 (kn cs));
                      gk_part (kn cs) (a_maps cs) (hq 2 (kn cs)); gk_part (kn cs) (a_maps cs) (hq 3 (kn cs))].
Proof.
  intros cs. unfold mn_kg, kn_grant_filter, gk_join, gk_part. cbn [hq concat]. rewrite app_nil_r.
  rewrite <- !filter_app. f_equal. f_equal.
  rewrite app_assoc. unfold h1, h2. rewrite !firstn_skipn. reflexivity.
Qed.

(* the stages over the guard's option result, so that no piece sentence matches on a computed value *)
Definition mo_kf (cs : acs) (o : option (expr * Z * Z)) : list kentry :=
  match o with Some (ne, nlo, _) => mn_kf cs ne nlo | None => [] end.
Definition mo_c1 (cs : acs) (kind : mkind) (eager : bool) (o : option (expr * Z * Z)) (kf kg : list kentry) : acs :=
  match o with Some (ne, _, nhi) => mn_c1 cs kind eager ne nhi kf kg | None => cs end.
Definition mo_fin (cs : acs) (visible : bool) (o : option (expr * Z * Z)) (cs1 : acs) : option acs :=
  match o with Some (ne, _, _) => mn_fin cs visible ne cs1 | None => None end.

Lemma mmap_null_staged_o : forall cs kind eager visible,
  mmap_null A nx0 LIMIT cs kind eager visible =
  mo_fin cs visible (mn_args cs eager)
    (mo_c1 cs kind eager (mn_args cs eager) (mo_kf cs (mn_args cs eager)) (mn_kg cs)).
Proof.
  intros cs kind eager visible. unfold mmap_null, mn_args, mo_fin, mo_c1, mo_kf, mn_fin, mn_c1, mn_kf, mn_kg.
  destruct (mmap_len cs) as [[[ne nlo] nhi]|]; [|reflexivity].
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma mmap_null_staged : forall cs kind eager visible,
  mmap_null A nx0 LIMIT cs kind eager visible =
  match mn_args cs eager with
  | Some (ne, nlo, nhi) => mn_fin cs visible ne (mn_c1 cs kind eager ne nhi (mn_kf cs ne nlo) (mn_kg cs))
  | None => None
  end.
Proof.
  intros cs kind eager visible. unfold mmap_null, mn_args, mn_fin, mn_c1, mn_kf, mn_kg.
  destruct (mmap_len cs) as [[[ne nlo] nhi]|]; [|reflexivity].
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
End Staged.

(* a piece's state from an option result (the default is never taken when the grant holds) *)
Definition optd (o : option acs) (d : acs) : acs := match o with Some c => c | None => d end.
End HMM.

(* SPDX-License-Identifier: MIT *)
(** * GzB.GzGetsKitB — gzgets' model steps under implMA

    Plain GzRU.PGets' model pieces ([pg_kl], [pg_ks], [pg_unfold], [pg_body], [pg_loop_have], [pg_loop_fetch],
    [pg_body_found], [pg_body_nf]) under [GzA.ImplMA.implMA], for PGzgetsOkB:
    - [gs_ks] / [gs_kl]: what gzgets does after its pending seek and after its copy loop;
    - [gs_unfold]: gzgets on a handle;
    - [gs_body]: one round of the copy loop with bytes in out; [gsA_have] / [gsA_fetch]: a round from the loop's
      head (bytes in out, or gz_fetch first);
    - [gs_body_found] / [gs_body_nf]: the round after memchr's answer (the newline found, or not). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzSkipKitB.
Import ListNotations.
Local Open Scope Z_scope.

Section GetsModel.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA bsegs node nstep obsF).

(** After the copy loop: NULL when nothing was read, else the string.  zlib 1.4 (Gz/GzRead's gzgets, as plain
    [pg_kl] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets.v): the loop's flag (a failed fetch that left nothing) no longer turns the result into NULL. *)
Definition gs_kl (x : G * list Z * bool) : @M St (option G * option (list Z))%type :=
  match x with
  | (g2, got, _) => gret gops (Some g2, match got with [] => None | _ => Some got end)
  end.

(** After the pending seek: NULL on its failure, the empty string for len = 1 (zlib 1.4; 1.3.1: NULL), else the
    copy loop with left = len - 1. *)
Definition gs_ks (len : Z) (r : G * Z) : @M St (option G * option (list Z))%type :=
  match r with
  | (g1, r1) =>
      if r1 =? -1 then gret gops (Some g1, None)
      else if len - 1 =? 0 then gret gops (Some g1, Some [])
      else gbind gops (gzgets_loop gops gfuel gfuel g1 (len - 1) []) gs_kl
  end.

(** zlib 1.4: read_unstall first (plain [pg_unfold] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets.v). *)
Lemma gs_unfold : forall (g : G) len,
  gzgets gops gfuel (Some g) len =
  if len <? 1 then gret gops (Some g, None)
  else if not_reading g then gret gops (Some g, None)
  else gbind gops (read_unstall gops g) (fun g' => gbind gops (gz_skip_pending gops gfuel g') (gs_ks len)).
Proof. reflexivity. Qed.

(** No stall: read_unstall is the identity (plain [pg_unstall0] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzRU/PGets.v). *)
Lemma gs_unstall0 : forall g : G, g_again g = 0 -> read_unstall gops g = gret gops g.
Proof. intros g H. unfold read_unstall. rewrite H. reflexivity. Qed.

(** The window memchr searches: [min(x.have, left)] bytes of out from x.next. *)
Definition gs_w (g : G) (left : Z) : list Z := lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left).

(** One round of the copy loop with bytes in out. *)
Definition gs_body (n : nat) (g : G) (left : Z) (acc : list Z) : @M St (G * list Z * bool)%type :=
  let k := Z.min (x_have (g_x g)) left in
  let window := lsub (b_data (g_out g)) (x_next (g_x g)) k in
  let '(k', eol) :=
    match find (fun p => snd p =? 10) (combine (seq 0 (length window)) window) with
    | Some (i, _) => (Z.of_nat i + 1, true)
    | None => (k, false)
    end in
  let bs := firstn (Z.to_nat k') window in
  let g2 := set_pos (x_pos (g_x g) + k') (set_xnext (x_next (g_x g) + k') (set_have (x_have (g_x g) - k') g)) in
  if negb (left - k' =? 0) && negb eol then gzgets_loop gops gfuel n g2 (left - k') (acc ++ bs)
  else gret gops (g2, acc ++ bs, false).

Lemma gsA_have : forall n (g : G) left acc s Q c, x_have (g_x g) <> 0 ->
  implMA (gs_body n g left acc) s Q c -> implMA (gzgets_loop gops gfuel (S n) g left acc) s Q c.
Proof.
  intros n g left acc s Q c Hh H. cbn [gzgets_loop].
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gret gops gret_mret nstep). cbv beta iota.
  replace (0 =? -1) with false by reflexivity.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  exact H.
Qed.

Lemma gsA_fetch : forall n (g : G) left acc s Q c, x_have (g_x g) = 0 ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then Q (fst r, acc, true) s' c'
                    else if x_have (g_x (fst r)) =? 0 then Q (set_past 1 (fst r), acc, false) s' c'
                    else implMA (gs_body n (fst r) left acc) s' Q c') c ->
  implMA (gzgets_loop gops gfuel (S n) g left acc) s Q c.
Proof.
  intros n g left acc s Q c Hh H. cbn [gzgets_loop]. rewrite Hh.
  replace (0 =? 0) with true by reflexivity.
  apply (sk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H|].
  intros [g1 r1] s' c' H'. cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply (sk_gret gops gret_mret nstep); exact H'|].
  destruct (x_have (g_x g1) =? 0); [apply (sk_gret gops gret_mret nstep); exact H'| exact H'].
Qed.

Lemma gs_body_found : forall n (g : G) left acc i v,
  find (fun p => snd p =? 10) (combine (seq 0 (length (gs_w g left))) (gs_w g left)) = Some (i, v) ->
  gs_body n g left acc
  = gret gops (sk_upd g (Z.of_nat i + 1), acc ++ firstn (Z.to_nat (Z.of_nat i + 1)) (gs_w g left), false).
Proof.
  intros n g left acc i v H. unfold gs_body, gs_w in *. cbv zeta. rewrite H. rewrite andb_false_r. reflexivity.
Qed.

Lemma gs_body_nf : forall n (g : G) left acc,
  find (fun p => snd p =? 10) (combine (seq 0 (length (gs_w g left))) (gs_w g left)) = None ->
  gs_body n g left acc
  = if negb (left - Z.min (x_have (g_x g)) left =? 0)
    then gzgets_loop gops gfuel n (sk_upd g (Z.min (x_have (g_x g)) left)) (left - Z.min (x_have (g_x g)) left)
           (acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left)) (gs_w g left))
    else gret gops (sk_upd g (Z.min (x_have (g_x g)) left),
                    acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left)) (gs_w g left), false).
Proof.
  intros n g left acc H. unfold gs_body, gs_w in *. cbv zeta. rewrite H. cbn [negb]. rewrite andb_true_r.
  reflexivity.
Qed.

End GetsModel.

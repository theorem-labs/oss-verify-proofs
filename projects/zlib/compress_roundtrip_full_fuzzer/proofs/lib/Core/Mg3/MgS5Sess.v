(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Mg3.MgS5Sess — an S5 deflate session as gzio drives it (       , minigzip S3,           )

    gzio calls deflate on a fresh stream record per call (GzW.DInstance's [gd_deflate_of] / [call_strm]): the call's
    input is what the previous call left unread, then the bytes added since ([extra]); [ao] bytes of room; the gz
    layer advances its own input by the count used ([in_advance]).  That is J2-M4's call boundary
    ([Bridge.IRelCall.M4a_boundary]: "gzio keeps the unread input at the front of the next call's input").
    [s5_run x u ops]: from state [x] with [u] unread, the calls [ops]: the last state, the input left unread, the
    return codes and the output, in order.  [s5_fed ops]: the bytes the calls were fed.  The session of a write
    handle is the list of its deflate calls; minigzip's file is that session's output (Mg3.MgWSess). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.DInstance.
Import ListNotations.
Open Scope Z_scope.

(** The output of a state's last call. *)
Definition s5_out (x : deflate_state) : list Z := rev (cs_out_rev (ds_strm x)).

(** The count a state's last call used. *)
Definition s5_used (x : deflate_state) : Z := cs_next_in (ds_strm x).

(** One call on input [inb]. *)
Definition s5_call (x : deflate_state) (inb : list Z) (ao flush : Z) : deflate_state * Z :=
  deflate_core (DeflateState.set_strm x (call_strm (ds_strm x) inb ao)) flush.

Record s5op : Type := mkOp { op_extra : list Z; op_ao : Z; op_flush : Z }.

(** The calls [ops] from [x] with [u] unread: the last state, the unread input, the codes, the output. *)
Fixpoint s5_run (x : deflate_state) (u : list Z) (ops : list s5op) : deflate_state * list Z * list Z * list Z :=
  match ops with
  | [] => (x, u, [], [])
  | o :: ops' =>
      let inb := u ++ op_extra o in
      let r1 := s5_call x inb (op_ao o) (op_flush o) in
      let '(x2, u2, codes, out) := s5_run (fst r1) (skipn (Z.to_nat (s5_used (fst r1))) inb) ops' in
      (x2, u2, snd r1 :: codes, s5_out (fst r1) ++ out)
  end.

Definition s5_fed (ops : list s5op) : list Z := concat (map op_extra ops).

Lemma s5_run_snoc : forall ops x u o,
  s5_run x u (ops ++ [o]) =
  let '(x1, u1, codes, out) := s5_run x u ops in
  let r := s5_call x1 (u1 ++ op_extra o) (op_ao o) (op_flush o) in
  (fst r, skipn (Z.to_nat (s5_used (fst r))) (u1 ++ op_extra o), codes ++ [snd r], out ++ s5_out (fst r)).
Proof.
  induction ops as [|o0 ops IH]; intros x u o.
  - cbn [app s5_run]. cbn. rewrite !app_nil_r. reflexivity.
  - cbn [app s5_run]. rewrite IH.
    destruct (s5_run (fst (s5_call x (u ++ op_extra o0) (op_ao o0) (op_flush o0)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o0) (op_ao o0) (op_flush o0)))))
                   (u ++ op_extra o0)) ops) as [[[x1 u1] codes] out].
    cbn. rewrite app_assoc. reflexivity.
Qed.

Lemma s5_fed_snoc : forall ops o, s5_fed (ops ++ [o]) = s5_fed ops ++ op_extra o.
Proof. intros ops o. unfold s5_fed. rewrite map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.

(** gzio's deflate call is [s5_call]. *)
Lemma gd_deflate_s5 : forall {ptr} (d : dstate ptr) (inb : list Z) (ao flush : Z),
  gd_deflate_of d inb ao flush =
  (set_dx d (fst (s5_call (dd_x d) inb ao flush)), s5_used (fst (s5_call (dd_x d) inb ao flush)),
   s5_out (fst (s5_call (dd_x d) inb ao flush)), snd (s5_call (dd_x d) inb ao flush)).
Proof.
  intros ptr d inb ao flush. unfold gd_deflate_of, s5_call, s5_out, s5_used.
  destruct (deflate_core _ flush) as [x1 rc]. reflexivity.
Qed.

Definition bytes_ok (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Lemma bytes_ok_app : forall l1 l2, bytes_ok l1 -> bytes_ok l2 -> bytes_ok (l1 ++ l2).
Proof. intros l1 l2 H1 H2. unfold bytes_ok. apply Forall_app. exact (conj H1 H2). Qed.

Lemma bytes_ok_skipn : forall n l, bytes_ok l -> bytes_ok (skipn n l).
Proof.
  intros n l H. unfold bytes_ok in *. rewrite Forall_forall in *. intros x Hx. apply H.
  rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Hx.
Qed.

Lemma bytes_ok_firstn : forall n l, bytes_ok l -> bytes_ok (firstn n l).
Proof.
  intros n l H. unfold bytes_ok in *. rewrite Forall_forall in *. intros x Hx. apply H.
  rewrite <- (firstn_skipn n l). apply in_or_app. left. exact Hx.
Qed.

(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Den — denied window answers (pc-inflate,           ; Z1's 5d)

    [grant d]: an op with a NULL window answer replaced by [d].
    [split_den]: a session runs as its granted twin, or as its granted twin up to a first call that asks for the
    window, has none, and gets NULL (       's ZB3Null: a NULL answer is irrelevant to a call that asks nothing or
    already has a window).
    [zi_run_app]: a session over [ops1 ++ ops2] is the session over [ops1], then over [ops2]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZB3Null.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Den.
Context {ptr : Type}.

Definition grant (d : ptr * list Z) (o : @ziop ptr) : @ziop ptr :=
  mkZIOp (zop_extra o) (zop_ao o) (match zop_alloc o with Some a => Some a | None => Some d end).

Lemma zi_fed_grant : forall d ops, zi_fed (map (grant d) ops) = zi_fed ops.
Proof. intros d ops. unfold zi_fed. rewrite map_map. reflexivity. Qed.

Lemma grant_ao : forall d ops, Forall (fun o => 0 < zop_ao o < 2 ^ 64) ops ->
  Forall (fun o => 0 < zop_ao o < 2 ^ 64) (map (grant d) ops).
Proof. intros d ops H. apply Forall_map. exact H. Qed.

Lemma grant_x : forall d (x : list Z) ops, Forall (fun o => zlength x + zop_ao o < 2 ^ 64) ops ->
  Forall (fun o => zlength x + zop_ao o < 2 ^ 64) (map (grant d) ops).
Proof. intros d x ops H. apply Forall_map. exact H. Qed.

Lemma grant_some : forall d ops, Forall (fun o => zop_alloc o <> None) (map (grant d) ops).
Proof.
  intros d ops. apply Forall_map. apply Forall_forall. intros o _. unfold grant. cbn.
  destruct (zop_alloc o); discriminate.
Qed.

Lemma zi_run_app : forall ops1 ops2 (i : istate ptr) u,
  zi_run i u (ops1 ++ ops2) =
    let '(i1, u1, c1, o1) := zi_run i u ops1 in
    let '(i2, u2, c2, o2) := zi_run i1 u1 ops2 in (i2, u2, c1 ++ c2, o1 ++ o2).
Proof.
  induction ops1 as [|o ops1 IH]; intros ops2 i u.
  - cbn. destruct (zi_run i u ops2) as [[[i2 u2] c2] o2]. reflexivity.
  - cbn [app zi_run]. destruct (zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[i1 us] ob] rc] m].
    rewrite IH. destruct (zi_run i1 (skipn (Z.to_nat us) (u ++ zop_extra o)) ops1) as [[[i2 u2] c2] o2].
    destruct (zi_run i2 u2 ops2) as [[[i3 u3] c3] o3]. rewrite app_assoc. reflexivity.
Qed.

(** One op: granting changes nothing unless the call asks for the window, has none, and the answer is NULL. *)
Lemma step_grant : forall d (i : istate ptr) u o,
  ~ (ii_w i = None /\ zop_alloc o = None
     /\ exists n, snd (inflate_p ivar_ref None (ii_x i) (izc i (u ++ zop_extra o) (zop_ao o)) Z_NO_FLUSH) = Some n) ->
  zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o) = zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc (grant d o)).
Proof.
  intros d i u o H. unfold grant. cbn [zop_alloc]. destruct (zop_alloc o) as [a|] eqn:Al; [reflexivity|].
  apply zi_step_alloc_irrel.
  destruct (ii_w i) as [w|] eqn:W; [left; discriminate|]. right.
  destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i (u ++ zop_extra o) (zop_ao o)) Z_NO_FLUSH)) as [n|] eqn:A;
    [| reflexivity].
  exfalso. apply H. split; [reflexivity|]. split; [reflexivity|]. exists n. first [exact A | reflexivity].
Qed.

Theorem split_den : forall d ops (i : istate ptr) u,
  zi_run i u ops = zi_run i u (map (grant d) ops)
  \/ exists ops1 o ops2 n i1 u1 c1 o1, ops = ops1 ++ o :: ops2 /\ zop_alloc o = None
       /\ zi_run i u ops1 = (i1, u1, c1, o1) /\ zi_run i u (map (grant d) ops1) = (i1, u1, c1, o1)
       /\ ii_w i1 = None
       /\ snd (inflate_p ivar_ref None (ii_x i1) (izc i1 (u1 ++ zop_extra o) (zop_ao o)) Z_NO_FLUSH) = Some n.
Proof.
  intros d. induction ops as [|o ops IH]; intros i u; [left; reflexivity|].
  destruct (ii_w i) as [w|] eqn:W.
  2: destruct (zop_alloc o) as [a|] eqn:Al.
  3: destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i (u ++ zop_extra o) (zop_ao o)) Z_NO_FLUSH)) as [n|] eqn:A.
  3: { right. exists [], o, ops, n, i, u, [], []. split; [reflexivity|]. split; [exact Al|].
       split; [reflexivity|]. split; [reflexivity|]. split; [exact W | exact A]. }
  all: assert (Hs : zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o)
                    = zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc (grant d o)))
         by (apply step_grant; intros (X1 & X2 & n0 & X3); congruence).
  all: cbn [zi_run map]; change (zop_extra (grant d o)) with (zop_extra o);
       change (zop_ao (grant d o)) with (zop_ao o); rewrite <- Hs;
       destruct (zi_step i (u ++ zop_extra o) (zop_ao o) (zop_alloc o)) as [[[[i1 us] ob] rc] m] eqn:Ez;
       destruct (IH i1 (skipn (Z.to_nat us) (u ++ zop_extra o))) as [E | (ops1 & o' & ops2 & n' & i2 & u2 & c2 & o2 &
                   -> & Al' & R1 & R1g & W2 & A2)];
       [ left; rewrite E; reflexivity
       | right; exists (o :: ops1), o', ops2, n', i2, u2, (rc :: c2), (ob ++ o2); split; [reflexivity|];
         split; [exact Al'|]; cbn [zi_run app map]; change (zop_extra (grant d o)) with (zop_extra o);
         change (zop_ao (grant d o)) with (zop_ao o); rewrite <- Hs, Ez; cbv beta iota; rewrite R1, R1g;
         cbv beta iota; split; [reflexivity|]; split; [reflexivity|]; split; [exact W2 | exact A2] ].
Qed.

End Den.

End RtBudS.

(** * ZL2.I4bLeave — a call's exit at every flush but Z_FINISH is the no-flush exit (pc-inflate,           ;
             I4b)

    The exit ([inf_leave_p]) reads the flush in two places only, both against Z_FINISH: [leave_need] (no window
    update at mode CHECK or later) and [leave_tail] (Z_OK becomes Z_BUF_ERROR). So at Z_NO_FLUSH, Z_SYNC_FLUSH,
    Z_BLOCK and Z_TREES the exit is the no-flush exit. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  HarnessFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma leave_need_nf : forall fl s c r, fl <> Z_FINISH -> leave_need fl s c r = leave_need Z_NO_FLUSH s c r.
Proof. intros fl s c r H. unfold leave_need. rewrite (proj2 (Z.eqb_neq fl Z_FINISH) H). reflexivity. Qed.

Lemma leave_tail_nf : forall fl s c r, fl <> Z_FINISH -> leave_tail fl s c r = leave_tail Z_NO_FLUSH s c r.
Proof. intros fl s c r H. unfold leave_tail. rewrite (proj2 (Z.eqb_neq fl Z_FINISH) H). reflexivity. Qed.

Lemma inf_leave_p_nf : forall ans fl w, fl <> Z_FINISH -> inf_leave_p ans fl w = inf_leave_p ans Z_NO_FLUSH w.
Proof.
  intros ans fl w H. unfold inf_leave_p, leave_need, leave_tail. rewrite (proj2 (Z.eqb_neq fl Z_FINISH) H).
  reflexivity.
Qed.

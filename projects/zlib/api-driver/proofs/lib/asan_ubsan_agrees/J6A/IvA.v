(*                    driver-world (dsl-ASan,                   tree) edition of my        IvA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (HNE-2,           ): J6A runs at ivar_ref (gzio's zlib stores wbits before the window-size check);
   J6U stays at ivar_16 (the U image is the set-16 zlib). The two ivariants differ only in iv_16, and of inflate's
   arms only HEAD reads it (InflateState: ivar_ref = mkIV true true true lay_ref false, ivar_16 = ... true). So for
   every other arm, `arm_X ivar_ref` and `arm_X ivar_16` are the same term up to conversion.
   - iv16 turns such terms in the GOAL to ivar_16, so that J6U's arm lemmas (stated at ivar_16) rewrite;
     iv16_in H does the same in one hypothesis;
   - ivref / ivref_in H turn them back.
   None touches HEAD, the dispatch or the loops (they read iv_16): iv_skip refuses those heads. Each step must make
   progress, so the loops end. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState InflateArms Inflate InflateHead.

Ltac iv_skip f :=
  lazymatch f with
  | arm_HEAD => fail | dispatch => fail | inf_loop => fail
  | harm_HEAD => fail | dispatch_h => fail | inf_loop_h => fail
  | _ => idtac
  end.

Ltac iv16 :=
  repeat match goal with
  | |- context [?f ivar_ref] => iv_skip f; progress change (f ivar_ref) with (f ivar_16)
  end.

Ltac iv16_in H :=
  repeat match type of H with
  | context [?f ivar_ref] => iv_skip f; progress change (f ivar_ref) with (f ivar_16) in H
  end.

Ltac ivref :=
  repeat match goal with
  | |- context [?f ivar_16] => iv_skip f; progress change (f ivar_16) with (f ivar_ref)
  end.

(** The same facts as rewrite lemmas, proved at variables. Use these, not change, where the arm's argument is concrete
    enough for the kernel to unroll the arm's loop while it re-checks a change's cast (InflA_LlR6a's ll_c: the kernel
    compared two unrolled codelens loops and did not finish in 900 s). *)
Lemma arm_CODELENS_ivref : forall f w, arm_CODELENS ivar_16 f w = arm_CODELENS ivar_ref f w.
Proof. reflexivity. Qed.
Lemma arm_LENLENS_iv16 : forall f w, arm_LENLENS ivar_ref f w = arm_LENLENS ivar_16 f w.
Proof. reflexivity. Qed.

Ltac ivref_in H :=
  repeat match type of H with
  | context [?f ivar_16] => iv_skip f; progress change (f ivar_16) with (f ivar_ref) in H
  end.

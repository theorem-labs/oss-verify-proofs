(*           (ASan footprint form kit, r0,           , the   's        option (A)): what a Part D-style ASan walk needs
   beyond LibA/StepF to run in the footprint form (evtF over a footprint RNG). StepF re-exports Lib/Walk and replaces
   zstep / if_true / if_false with footprint-checking versions, which discharge each access from the `rng RNG lo len`
   facts in the context. DU/Sp/USpTac's br_t / br_f match plain evt goals only; brF_t / brF_f are their evtF twins.
   Import this file after the walk's other kit imports. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Export StepF.

(** branch taken / not taken on an evtF goal; the refuted side by lia over the zified condition *)
Ltac brF_t K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; lia ]
  end.
Ltac brF_f K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; lia | zify_cond K ]
  end.
(** same, when the refutation needs a user tactic [tac] *)
Ltac brF_t_by K tac :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; tac ]
  end.
Ltac brF_f_by K tac :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; tac | zify_cond K ]
  end.

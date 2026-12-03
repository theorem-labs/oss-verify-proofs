(*         (lane A, P3;           ): P3 closed, and the PBL batch's top theorem.
   P3_KB_ok: lane B's K bound (PblK.pbl_kb,        ) in PblACost's form. P3_ok : P3_obl. dyn_need_LS: OverlayNeed's
   dyn_need at LS = 128 and 256, through lane B's PblK.dyn_need_pbl. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState OverlayFBS OverlayFlush OverlayNeed
  PblShare PblDepth PblK PblACost.
Local Open Scope Z_scope.

Lemma P3_KB_ok : P3_KB_obl.
Proof.
  intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP. split.
  - intros H128 y Hy. apply (pbl_kb syms s buf len last fY1 fY2 fY3 fY4 fY5 NP (or_introl H128)).
    rewrite H128. unfold pbl_hd. cbn. lia.
  - intros H256 y Hy. apply (pbl_kb syms s buf len last fY1 fY2 fY3 fY4 fY5 NP (or_intror H256)).
    rewrite H256. unfold pbl_hd. cbn. lia.
Qed.

Theorem P3_ok : P3_obl.
Proof. exact (P3_obl_of_KB P3_KB_ok). Qed.

(** the top theorem of the PBL batch *)
Theorem dyn_need_LS : forall syms s buf len last, FBS syms s buf len last -> (LS s = 128 \/ LS s = 256) ->
  dyn_need syms s last.
Proof. exact (dyn_need_pbl P3_ok). Qed.

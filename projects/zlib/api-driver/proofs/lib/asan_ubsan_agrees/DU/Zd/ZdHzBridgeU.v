(*                   (the HZ restatement, stage 1): DU/Zd/ZdHzNewU's definitions ARE the lead's
   (spec/zmodel/DeflPend.pend_view / HZn / PH), by reflexivity: if either side moves, this text fails.
   Then the lead's model rows in the layer's names: zlib 1.4's deflateCopy keeps the pair.
   A leaf: only texts that need DeflPend's rows load it. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflPend DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU.
Local Open Scope Z_scope.

Lemma pend_view_is : ZdHzNewU.pend_view = DeflPend.pend_view.
Proof. reflexivity. Qed.

Lemma HZn_is : ZdHzNewU.HZn = DeflPend.HZn.
Proof. reflexivity. Qed.

Lemma PH_is : ZdHzNewU.PH = DeflPend.PH.
Proof. reflexivity. Qed.

(** HZ14's fourth conjunct reads the lead's FWQ (a copy in ZdHzNewU, so that it loads no spine text) *)
Lemma FWQ14_is : ZdHzNewU.FWQ14 = DeflPendFwPost.FWQ.
Proof. reflexivity. Qed.

(** zlib 1.4's deflateCopy keeps the pair (the lead's HZn_dcpy14 and PH_dcpy14, on the layer's names) *)
Lemma HZn_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  HZn s1 s2 -> dcoreq s2 = dcoreq s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  HZn (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof. rewrite HZn_is. exact DeflPend.HZn_dcpy14. Qed.

(** HZ row 7: the boundary fact (the lead's PH_dcpy14) and the whole pair across the copy *)
Lemma PH_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  PH s -> 0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  PH (DeflPend.dcpy14 s b0 bw bp bh bb gw gp gb).
Proof. rewrite PH_is. exact DeflPend.PH_dcpy14. Qed.

Lemma HZ14_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  HZ14 s1 s2 -> dcoreq s2 = dcoreq s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  HZ14 (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' (HN & HP & HM & HQ) C W R. split; [| split; [| split]].
  - exact (HZn_dcpy14 s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' HN C W R).
  - exact (PH_dcpy14 s1 b0 bw bp bh bb gw gp gb HP W R).
  - (* the copy keeps level and matches *) exact HM.
  - (* and lookahead and insert *) intros L. exact (FWQ14_by s1 _ eq_refl eq_refl (HQ L)).
Qed.

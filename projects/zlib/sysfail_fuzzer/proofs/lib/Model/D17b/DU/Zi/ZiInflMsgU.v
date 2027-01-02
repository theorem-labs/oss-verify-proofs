(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6.
Local Open Scope Z_scope.

Lemma zmsgU_msg6 : forall c, ZRepU.zmsgU c <> None -> ZRepU.zmsgU c = Some (InflCtx6.msg6_addr c).
Proof.
  intros c H. destruct (ZRepU.zmsgU c) as [a|] eqn:EZ; [| contradiction].
  revert EZ. unfold ZRepU.zmsgU.
  repeat (match goal with
          | |- (if (c =? ?k) then _ else _) = _ -> _ =>
              let E := fresh "E" in destruct (Z.eqb_spec c k) as [E|E];
              [subst c; intros EZ; injection EZ as <-; vm_compute; reflexivity| cbv beta iota]
          end).
  destruct ((10 <=? c) && (c <=? 27)) eqn:EL; [| intros X; discriminate X].
  intros EZ. cbv beta iota in EZ. injection EZ as <-.
  apply andb_prop in EL. destruct EL as [L1 L2]. apply Z.leb_le in L1, L2.
  assert (Hc : c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16 \/ c = 17 \/ c = 18 \/ c = 19
               \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27) by lia.
  repeat (destruct Hc as [Hc|Hc]; [subst c; vm_compute; reflexivity|]).
  subst c. vm_compute. reflexivity.
Qed.

(*         (FP1 on P): the P twin of       's                  by renames (                ). *)
(*        (Part D, the inflate DU lift, FP1,           ): the one msg table. With FP1's rows (ZRepP.zmsgP gains inflate's
   literal codes, J6U's msg6_addr gains zmsgU's z_errmsg codes), the two agree on zmsgU's whole domain: the DU post's
   zsrep msg part and J6U's izs_cells msg cell (FL_MSGA = msg6_addr) are the same fact. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflCtx6p.
Local Open Scope Z_scope.

Lemma zmsgP_msg6p : forall c, ZRepP.zmsgP c <> None -> ZRepP.zmsgP c = Some (InflCtx6p.msg6p_addr c).
Proof.
  intros c H. destruct (ZRepP.zmsgP c) as [a|] eqn:EZ; [| contradiction].
  revert EZ. unfold ZRepP.zmsgP.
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

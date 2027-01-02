(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv
     InflateInvKit InflateInvLoop InflateInvApi InflateInvCall InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.    
Import ListNotations.
Local Open Scope Z_scope.



Lemma sr_wb : forall s, SRNGq s -> 0 <= is_wbits s <= 23.    
Proof. intros s H. do 8 (destruct H as [_ H]). destruct H as [H _]. lia. Qed.



Definition win0_stmt : Prop := forall s, UIc s -> is_wrap s <> 0 -> is_wbits s = 0 -> is_window_blk s = None.

 
Definition askwb_stmt : Prop := forall (iv : ivariant) (flush : Z) s zc s' c' r',    
  UIc s -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> is_wrap s <> 0 -> is_mode s' < BAD ->
  inf_loop iv flush (W1M s (icall_of_zcall zc)) = (SLeave, mkW s' c' r') ->
  ir_out r' <> ir_left r' -> 8 <= is_wbits s'.

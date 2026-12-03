(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import DslZlib.
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep ZDefStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.



Definition dsz (ds : deflate_state) : Prop :=
  512 <= ds_w_size ds <= 32768 /\ 256 <= ds_hash_size ds <= 65536 /\ 128 <= ds_lit_bufsize ds <= 32768.

Definition OI_D (o : zobj) : Prop :=
  match o with
  | ZO_def _ ds => dleg ds /\ dsz ds
  | ZO_inf _ st => gmode st /\ (is_wbits st = 0 \/ 8 <= is_wbits st <= 23)    
                   

                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq st
  | _ => True
  end.

 
Definition rqk (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).
Lemma CARq_rqk : forall s s', rqk s' = rqk s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s'.
Proof.
  intros s s' E H. unfold rqk in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq in *. rewrite E1, E2. exact H.
Qed.
Lemma rqk_bits : forall s s', rqk s' = rqk s -> is_reqbits s' = is_reqbits s.
Proof. intros s s' E. unfold rqk in E. injection E as _ E2. exact E2. Qed.

Theorem OI_D_def : forall z ds, OI_D (ZO_def z ds) -> deflateStateCheck ds = false.
Proof. intros z ds [H _]. exact H. Qed.
Theorem OI_D_inf : forall z st, OI_D (ZO_inf z st) -> inflateStateCheck st = false.
Proof. intros z st [G _]. apply (proj1 (gmode_check st)). exact G. Qed.

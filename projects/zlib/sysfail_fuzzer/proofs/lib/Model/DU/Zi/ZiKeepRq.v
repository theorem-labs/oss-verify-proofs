(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepU ZtKeepQ.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR ZiPRqw ZiPRqb.
Local Open Scope Z_scope.

Lemma inflate_p_rqp : forall iv ans s zc fl, ZiSeqR.rqp (fst (fst (inflate_p iv ans s zc fl))) = ZiSeqR.rqp s.
Proof.
  intros iv ans s zc fl. apply ZiSeqR.rqp_mk; [apply ZiPRqw.inflate_p_keep_rqw| apply ZiPRqb.inflate_p_keep_rqb].
Qed.

Lemma inf_loop_rqp : forall iv flush w, ZiSeqR.rqp (w_s (snd (inf_loop iv flush w))) = ZiSeqR.rqp (w_s w).
Proof.
  intros iv flush w. apply ZiSeqR.rqp_mk; [apply ZiPRqw.inf_loop_keep_rqw| apply ZiPRqb.inf_loop_keep_rqb].
Qed.

Lemma brel_rqp : forall h p, InflateHmBridge.brel h p -> ZiSeqR.rqp (fst h) = ZiSeqR.rqp (fst p).
Proof. intros h p (E & _). apply (f_equal ZiSeqR.rqp) in E. exact E. Qed.

 
Lemma rqp_set_head : forall s h, ZiSeqR.rqp (iset_head s h) = ZiSeqR.rqp s.      Proof. reflexivity. Qed.
Lemma rqp_set_mode : forall s v, ZiSeqR.rqp (iset_mode s v) = ZiSeqR.rqp s.      Proof. reflexivity. Qed.
Lemma rqp_set_length : forall s v, ZiSeqR.rqp (iset_length s v) = ZiSeqR.rqp s.  Proof. reflexivity. Qed.



Lemma went_rqp : forall s zc, ZiSeqR.rqp (w_s (InflateHmBridge.went s zc)) = ZiSeqR.rqp s.
Proof.
  intros s zc. unfold InflateHmBridge.went. cbv zeta. destruct (is_mode s =? TYPE); reflexivity.
Qed.

Lemma lv_pre_rqp : forall w, ZiSeqR.rqp (fst (InflateHmBridge.lv_pre w)) = ZiSeqR.rqp (w_s w).
Proof.
  intros [s c r]. unfold InflateHmBridge.lv_pre. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; reflexivity.
Qed.

 
Lemma went_loop_rqp : forall iv flush s zc stop w,
  inf_loop iv flush (InflateHmBridge.went s zc) = (stop, w) -> ZiSeqR.rqp (w_s w) = ZiSeqR.rqp s.
Proof.
  intros iv flush s zc stop w E. pose proof (inf_loop_rqp iv flush (InflateHmBridge.went s zc)) as K.
  rewrite E in K. cbn [snd] in K. rewrite K. apply went_rqp.
Qed.

 
Lemma isetdict_rqp : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> ZiSeqR.rqp s' = ZiSeqR.rqp s.
Proof.
  intros St hooks s zc dict g s' zr g' E. unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; reflexivity).
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; [| reflexivity].
  transitivity (ZiSeqR.rqp s1); [reflexivity| exact (ZtKeepQ.uw_rq _ _ _ _ _ _ _ _ _ E1)].
Qed.

 
Lemma inflate_p_rqp2 : forall iv ans ans' s t zc zc' fl fl', ZiSeqR.rqp t = ZiSeqR.rqp s ->
  ZiSeqR.rqp (fst (fst (inflate_p iv ans' t zc' fl'))) = ZiSeqR.rqp (fst (fst (inflate_p iv ans s zc fl))).
Proof. intros iv ans ans' s t zc zc' fl fl' E. rewrite !inflate_p_rqp. exact E. Qed.

 
Lemma ask_rqp : forall iv ans ans' (x : inflate_state * ZRet) s t zc fl,
  InflateHmBridge.brel x (fst (inflate_p iv ans s zc fl)) -> ZiSeqR.rqp t = ZiSeqR.rqp s ->
  ZiSeqR.rqp (fst (fst (inflate_p iv ans' t zc fl))) = ZiSeqR.rqp (fst x).
Proof.
  intros iv ans ans' x s t zc fl BR E. rewrite (brel_rqp _ _ BR). apply inflate_p_rqp2. exact E.
Qed.



Lemma noask_rqp : forall iv ans (x : inflate_state * ZRet) s t zc fl,
  InflateHmBridge.brel x (fst (inflate_p iv ans s zc fl)) -> ZiSeqR.rqp t = ZiSeqR.rqp s ->
  ZiSeqR.rqp (fst (fst (inflate_p iv ans t zc fl))) = ZiSeqR.rqp (fst x).
Proof.
  intros iv ans x s t zc fl BR E. rewrite (brel_rqp _ _ BR). apply inflate_p_rqp2. exact E.
Qed.

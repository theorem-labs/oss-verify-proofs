(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState Inflate InflateApi2 InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Local Open Scope Z_scope.

Lemma land3_lor4 : forall w, Z.land (Z.lor w 4) 3 = Z.land w 3.
Proof. intros w. rewrite Z.land_lor_distr_l. change (Z.land 4 3) with 0. apply Z.lor_0_r. Qed.

Lemma land3_clr4 : forall w, Z.land (Z.land w (Z.lnot 4)) 3 = Z.land w 3.
Proof. intros w. rewrite <- Z.land_assoc. change (Z.land (Z.lnot 4) 3) with 3. reflexivity. Qed.

Lemma rq8_cases : forall w, 0 <= w < 8 ->
  w = 0 \/ w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7.
Proof. intros w H. lia. Qed.

Lemma rq8_lor4 : forall w, 0 <= w < 8 -> 0 <= Z.lor w 4 < 8.
Proof.
  intros w H. destruct (rq8_cases w H) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst w;
    (split; [intros H0; vm_compute in H0; discriminate H0 | reflexivity]).
Qed.

Lemma rq8_clr4 : forall w, 0 <= w < 8 -> 0 <= Z.land w (Z.lnot 4) < 8.
Proof.
  intros w H. destruct (rq8_cases w H) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst w;
    (split; [intros H0; vm_compute in H0; discriminate H0 | reflexivity]).
Qed.





Lemma carw_set : forall s w q,
  0 <= q < 8 -> (w = 0 \/ Z.land w 3 = Z.land q 3) -> (Z.land w 3 = 0 -> is_flags s = -1) -> CARt s ->
  CARw (iset_reqwrap (iset_wrap s w) q).
Proof. intros s w q Hq Hw Hf Ht. exact (conj Hq (conj Hw (conj Hf Ht))). Qed.

Lemma carw_validate14 : forall s check s' rc,
  Api14.inflateValidate14_m s check = (s', rc) -> CARw s -> CARw s'.
Proof.
  intros s check s' rc E (W8 & WL & WF & WT). unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact (conj W8 (conj WL (conj WF WT)))|].
  cbv zeta in E. injection E as <- _.
  destruct (negb (check =? 0) && negb (is_wrap s =? 0)) eqn:C1; cbv beta iota;
    match goal with |- CARw (if ?c then _ else _) => destruct c end;
    (apply carw_set;
       [ first [exact (rq8_lor4 _ W8) | exact (rq8_clr4 _ W8)]
       | destruct WL as [W0|WL];
         [ first [ exfalso; apply andb_prop in C1; destruct C1 as [_ C1]; apply negb_true_iff in C1;
                   apply Z.eqb_neq in C1; exact (C1 W0)
                 | left; rewrite W0; reflexivity ]
         | right; rewrite ?land3_lor4, ?land3_clr4; exact WL ]
       |  
         rewrite ?land3_lor4, ?land3_clr4; exact WF
       | exact WT ]).
Qed.

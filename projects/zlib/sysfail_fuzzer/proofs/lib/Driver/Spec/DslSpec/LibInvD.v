(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.     From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts ZHooksD ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
Definition oblk (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blks (ds : deflate_state) : list N :=
  ds_self_blk ds :: oblk (ds_window_blk ds) ++ oblk (ds_prev_blk ds) ++ oblk (ds_head_blk ds) ++ oblk (ds_pending_buf_blk ds).
Definition inf_blks (st : inflate_state) : list N := is_self_blk st :: oblk (is_window_blk st).


Definition obj_blks (o : option zobj) : list N :=
  match o with Some (ZO_def _ ds) => def_blks ds | Some (ZO_inf _ st) => inf_blks st
             | Some (ZO_gz g) => GzStateS.gz_blks g | _ => [] end.
Definition slots_blks (h : list (handle zobj)) : list N := flat_map (fun e => obj_blks (h_p e)) h.

Lemma obj_blks_nonlib o : lib_payload o = false -> obj_blks o = [].
Proof. destruct o as [[bs|bs|z ds|z st|g|fd]|]; cbn; intros H; try reflexivity; discriminate H. Qed.
Lemma oblk_len b : (length (oblk b) <= 1)%nat.  Proof. destruct b; cbn; lia. Qed.
 
Lemma gz_oblk_len b : (length (GzStateS.gz_oblk b) <= 1)%nat.  Proof. destruct b; cbn; lia. Qed.
Lemma gz_blks_len g : (length (GzStateS.gz_blks g) <= 10)%nat.
Proof.
  unfold GzStateS.gz_blks. rewrite !length_app. cbn [length].
  assert (A : (length (match GzStateS.gz_in g with Some (b, _) => [b] | None => [] end) <= 1)%nat)
    by (destruct (GzStateS.gz_in g) as [[? ?]|]; cbn; lia).
  assert (B : (length (match GzStateS.gz_out g with Some (b, _) => [b] | None => [] end) <= 1)%nat)
    by (destruct (GzStateS.gz_out g) as [[? ?]|]; cbn; lia).
  assert (C : (length (match GzStateS.gz_msg g with GzStateS.GzMsg b _ => [b] | GzStateS.GzNoMsg => [] end) <= 1)%nat)
    by (destruct (GzStateS.gz_msg g); cbn; lia).
  assert (D : (length (GzStateS.gz_strm_blks (GzStateS.gz_strm g)) <= 5)%nat).
  { unfold GzStateS.gz_strm_blks. destruct (GzStateS.gz_strm g) as [|z ds|z st]; [cbn; lia| |].
    - unfold GzStateS.gz_def_blks. cbn [length]. rewrite !length_app.
      pose proof (gz_oblk_len (DeflateState.ds_window_blk ds)). pose proof (gz_oblk_len (DeflateState.ds_prev_blk ds)).
      pose proof (gz_oblk_len (DeflateState.ds_head_blk ds)). pose proof (gz_oblk_len (DeflateState.ds_pending_buf_blk ds)). lia.
    - unfold GzStateS.gz_inf_blks. cbn [length]. pose proof (gz_oblk_len (InflateState.is_window_blk st)). lia. }
  lia.
Qed.
Lemma obj_blks_len o : (length (obj_blks o) <= 10)%nat.
Proof.
  destruct o as [[bs|bs|z ds|z st|g|fd]|]; cbn; try lia.
  - rewrite !length_app. pose proof (oblk_len (ds_window_blk ds)). pose proof (oblk_len (ds_prev_blk ds)).
    pose proof (oblk_len (ds_head_blk ds)). pose proof (oblk_len (ds_pending_buf_blk ds)). lia.
  - pose proof (oblk_len (is_window_blk st)). lia.
  - apply gz_blks_len.
Qed.
Lemma slots_blks_len h : (length (slots_blks h) <= 10 * length h)%nat.
Proof. induction h as [|e h IH]; cbn [slots_blks flat_map length]; [lia|]. rewrite length_app. pose proof (obj_blks_len (h_p e)). unfold slots_blks in IH. lia. Qed.
Lemma slots_blks_nonlib h : Forall (fun e => lib_payload (h_p e) = false) h -> slots_blks h = [].
Proof. induction h as [|e h IH]; cbn [slots_blks flat_map]; intros HF; [reflexivity|]. apply Forall_cons_iff in HF as [H1 H2]. unfold slots_blks in IH. rewrite (obj_blks_nonlib _ H1), IH; auto. Qed.
Lemma slots_blks_kind0 h : Forall (fun e => h_kind e = 0 -> e = h_empty) h -> Forall (fun e => h_kind e = 0) h -> slots_blks h = [].
Proof.
  intros H0 HK. apply slots_blks_nonlib. apply Forall_forall. intros e He.
  rewrite (proj1 (Forall_forall _ _) H0 e He (proj1 (Forall_forall _ _) HK e He)). reflexivity.
Qed.

 
Lemma slots_blks_set_nth : forall h i e, (i < length h)%nat ->
  Permutation (slots_blks (set_nth i h e) ++ obj_blks (h_p (nth i h h_empty))) (slots_blks h ++ obj_blks (h_p e)).
Proof.
  induction h as [|x h IH]; intros [|i] e Hi; cbn [length set_nth nth slots_blks flat_map] in *; try lia.
  - fold (slots_blks h). rewrite <- !app_assoc. etransitivity; [apply Permutation_app_head; apply Permutation_app_comm|].
    etransitivity; [apply Permutation_app_swap_app|]. apply Permutation_app_head. apply Permutation_app_comm.
  - fold (slots_blks h). fold (slots_blks (set_nth i h e)). rewrite <- !app_assoc. apply Permutation_app_head. apply IH. lia.
Qed.
Lemma slots_blks_set_nthN : forall h i e, (N.to_nat i < length h)%nat ->
  Permutation (slots_blks (set_nthN i h e) ++ obj_blks (h_p (nthN i h h_empty))) (slots_blks h ++ obj_blks (h_p e)).
Proof. intros h i e Hi. rewrite set_nthN_set_nth, nthN_nth. apply slots_blks_set_nth. exact Hi. Qed.
Lemma zcount_le_zlen {A} (f : A -> bool) (l : list A) : 0 <= zcount f l <= zlen l.
Proof. unfold zcount, zlen. induction l as [|x l IH]; cbn; [lia|]. destruct (f x); cbn; lia. Qed.
Lemma Forall_set_nth {A} (P : A -> Prop) : forall (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof. induction l as [|x l IH]; intros [|i] v Hl Hv; cbn; [constructor| constructor| |]; inversion Hl; subst; constructor; auto. Qed.
Lemma set_nth_oob {A} : forall (l : list A) i v, (length l <= i)%nat -> set_nth i l v = l.
Proof. induction l as [|x l IH]; intros [|i] v H; cbn in *; try reflexivity; try lia. rewrite IH; [reflexivity| lia]. Qed.
Lemma nth_oob {A} : forall (l : list A) i d, (length l <= i)%nat -> nth i l d = d.
Proof. intros l i d H. apply nth_overflow. exact H. Qed.

 
 
 
Lemma blk_lookup_in_fst b (bs : list (N * (bptr * Z))) pq :
  blk_lookup b bs = Some pq -> Permutation (map fst bs) (b :: map fst (blk_remove b bs)).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [discriminate|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [apply Permutation_refl|]. cbn. etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.
Lemma blk_lookup_none_notin b (bs : list (N * (bptr * Z))) : blk_lookup b bs = None -> ~ In b (map fst bs).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [tauto|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [discriminate|]. intros [E|Hin]; [congruence| exact (IH Hl Hin)].
Qed.

 
Lemma rapply_frees_perm : forall (F : list N) ps (bs : list (N * (bptr * Z))) rest,
  Permutation (map fst bs) (F ++ rest) -> Permutation (map fst (rapply (map ZF F) ps bs)) rest.
Proof.
  induction F as [|b F IH]; intros ps bs rest HP; cbn in *; [exact HP|].
  destruct (blk_lookup b bs) as [pq|] eqn:HL.
  - apply IH. apply Permutation_cons_inv with (a := b). etransitivity; [| exact HP]. symmetry. apply (blk_lookup_in_fst b bs pq). exact HL.
  - exfalso. apply (blk_lookup_none_notin b bs HL). eapply Permutation_in; [symmetry; exact HP|]. left. reflexivity.
Qed.

Lemma frees_onlyZ_map (l : list N) : frees_onlyZ (map ZF l).
Proof. unfold frees_onlyZ. apply Forall_map. apply Forall_forall. intros; exact I. Qed.

Lemma rev_dend_frees ds : rev (dend_frees ds) = map ZF (rev (def_blks ds)).
Proof.
  unfold dend_frees, def_blks. cbn [rev]. rewrite !rev_app_distr, !map_app. cbn.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.
Lemma rev_iend_frees st : rev (iend_frees st) = map ZF (rev (inf_blks st)).
Proof. unfold iend_frees, inf_blks. cbn [rev]. destruct (is_window_blk st); reflexivity. Qed.

 
 
 


Definition inb (b : N) (ids : list N) : bool := existsb (N.eqb b) ids.
Definition bigE (x : N * (bptr * Z)) : bool := MMAP_THRESHOLD <=? snd (snd x).
Definition nbigE (bs : list (N * (bptr * Z))) (ids : list N) : nat :=
  length (List.filter (fun x => bigE x && inb (fst x) ids) bs).

Lemma inb_In b ids : inb b ids = true <-> In b ids.
Proof.
  unfold inb. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply N.eqb_eq in E. subst y. exact Hy.
  - intros H. exists b. split; [exact H| apply N.eqb_refl].
Qed.
Lemma inb_perm b ids ids' : Permutation ids ids' -> inb b ids = inb b ids'.
Proof.
  intros HP. destruct (inb b ids) eqn:E1, (inb b ids') eqn:E2; try reflexivity; exfalso.
  - apply inb_In in E1. assert (E : inb b ids' = true) by (apply inb_In; eapply Permutation_in; eassumption). congruence.
  - apply inb_In in E2. assert (E : inb b ids = true) by (apply inb_In; eapply Permutation_in; [symmetry; exact HP| exact E2]). congruence.
Qed.
Lemma nbigE_perm bs ids ids' : Permutation ids ids' -> nbigE bs ids = nbigE bs ids'.
Proof.
  intros HP. unfold nbigE. induction bs as [|x bs IH]; [reflexivity|]. cbn [List.filter].
  rewrite (inb_perm (fst x) ids ids' HP). destruct (bigE x && inb (fst x) ids'); cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma nbigE_nil_ids bs : nbigE bs [] = 0%nat.
Proof. unfold nbigE, inb. induction bs as [|x bs IH]; cbn [List.filter existsb]; [reflexivity|]. rewrite andb_false_r. exact IH. Qed.
Lemma nbigE_app bs1 bs2 ids : nbigE (bs1 ++ bs2) ids = (nbigE bs1 ids + nbigE bs2 ids)%nat.
Proof.
  unfold nbigE. induction bs1 as [|x bs1 IH]; [reflexivity|]. cbn [app List.filter].
  destruct (bigE x && inb (fst x) ids); cbn [length]; rewrite IH; reflexivity.
Qed.
Lemma nbigE_cons x bs ids : nbigE (x :: bs) ids = ((if bigE x && inb (fst x) ids then 1 else 0) + nbigE bs ids)%nat.
Proof. unfold nbigE. cbn [List.filter]. destruct (bigE x && inb (fst x) ids); reflexivity. Qed.
 
Lemma nbigE_fresh (newbs bs : list (N * (bptr * Z))) ids : List.NoDup (map fst (newbs ++ bs)) ->
  (forall b, In b ids -> In b (map fst bs)) -> nbigE newbs ids = 0%nat.
Proof.
  induction newbs as [|x newbs IH]; intros HN Hids; [reflexivity|].
  rewrite nbigE_cons. cbn [map app] in HN. apply NoDup_cons_iff in HN as [Hx HN].
  assert (E : inb (fst x) ids = false).
  { destruct (inb (fst x) ids) eqn:E; [| reflexivity]. exfalso. apply inb_In in E. apply Hx. rewrite map_app. apply in_or_app. right. apply Hids. exact E. }
  rewrite E, andb_false_r. rewrite IH; [reflexivity| exact HN| exact Hids].
Qed.

 
Lemma filter_remove_le (f : N * (bptr * Z) -> bool) b bs : (length (List.filter f (blk_remove b bs)) <= length (List.filter f bs))%nat.
Proof.
  induction bs as [|[b' pq] bs IH]; cbn [blk_remove]; [cbn; lia|].
  destruct (b' =? b)%N; cbn [List.filter]; destruct (f (b', pq)); cbn [length]; lia.
Qed.
Lemma filter_rapply_frees_le (f : N * (bptr * Z) -> bool) (F : list N) ps bs :
  (length (List.filter f (rapply (map ZF F) ps bs)) <= length (List.filter f bs))%nat.
Proof.
  revert ps bs. induction F as [|b F IH]; intros ps bs; cbn [map rapply]; [lia|].
  etransitivity; [apply IH|]. destruct (blk_lookup b bs); [apply filter_remove_le| lia].
Qed.
Lemma nbigE_frees_le F ps bs ids : (nbigE (rapply (map ZF F) ps bs) ids <= nbigE bs ids)%nat.
Proof. unfold nbigE. apply filter_rapply_frees_le. Qed.

 
Lemma inb_app_r b l1 l2 : inb b l2 = true -> inb b (l1 ++ l2) = true.
Proof. rewrite !inb_In. intros H. apply in_or_app. right. exact H. Qed.
Lemma nbigE_app_ids_le bs l1 l2 : (nbigE bs l2 <= nbigE bs (l1 ++ l2))%nat.
Proof.
  unfold nbigE. induction bs as [|x bs IH]; [cbn; lia|]. cbn [List.filter].
  destruct (bigE x && inb (fst x) l2) eqn:E.
  - apply andb_prop in E as [E1 E2]. rewrite E1, (inb_app_r _ l1 _ E2). cbn [andb length]. lia.
  - destruct (bigE x && inb (fst x) (l1 ++ l2)); cbn [length]; lia.
Qed.

 
Definition slots_bigL (bs : list (N * (bptr * Z))) (h : list (handle zobj)) : nat :=
  fold_right (fun e acc => (nbigE bs (obj_blks (h_p e)) + acc)%nat) 0%nat h.
Definition indS (x : N * (bptr * Z)) (h : list (handle zobj)) : nat :=
  fold_right (fun e acc => ((if bigE x && inb (fst x) (obj_blks (h_p e)) then 1 else 0) + acc)%nat) 0%nat h.
Lemma slots_bigL_nil h : slots_bigL [] h = 0%nat.
Proof. induction h as [|e h IH]; cbn [slots_bigL fold_right]; [reflexivity|]. unfold slots_bigL in IH. rewrite IH. reflexivity. Qed.
Lemma slots_bigL_cons x bs h : slots_bigL (x :: bs) h = (indS x h + slots_bigL bs h)%nat.
Proof.
  induction h as [|e h IH]; [reflexivity|]. unfold slots_bigL, indS in *. cbn [fold_right]. rewrite nbigE_cons, IH. lia.
Qed.
Lemma indS_pos x h : bigE x = true -> In (fst x) (slots_blks h) -> (1 <= indS x h)%nat.
Proof.
  induction h as [|e h IH]; intros Hb Hin; [destruct Hin|]. unfold indS. cbn [fold_right]. fold (indS x h).
  cbn [slots_blks flat_map] in Hin. apply in_app_or in Hin as [Hin|Hin].
  - rewrite Hb, (proj2 (inb_In _ _) Hin). cbn. lia.
  - unfold slots_blks in IH. specialize (IH Hb Hin). lia.
Qed.
Lemma big_le_slotsL bs h : (forall x, In x bs -> In (fst x) (slots_blks h)) ->
  (length (List.filter bigE bs) <= slots_bigL bs h)%nat.
Proof.
  induction bs as [|x bs IH]; intros Hin; [cbn; lia|]. rewrite slots_bigL_cons.
  assert (IH' : (length (List.filter bigE bs) <= slots_bigL bs h)%nat) by (apply IH; intros y Hy; apply Hin; right; exact Hy).
  cbn [List.filter]. destruct (bigE x) eqn:Hb; cbn [length]; [| lia].
  pose proof (indS_pos x h Hb (Hin x (or_introl eq_refl))). lia.
Qed.
Lemma slots_bigL_le bs h : Forall (fun e => (nbigE bs (obj_blks (h_p e)) <= 5)%nat) h -> (slots_bigL bs h <= 5 * length h)%nat.
Proof. induction h as [|e h IH]; intros HF; [cbn; lia|]. apply Forall_cons_iff in HF as [H1 H2]. specialize (IH H2). cbn [slots_bigL fold_right length]. unfold slots_bigL in IH. lia. Qed.
Lemma filter_map_len {A B} (g : B -> bool) (k : A -> B) (l : list A) : length (List.filter g (map k l)) = length (List.filter (fun x => g (k x)) l).
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (g (k x)); cbn; rewrite IH; reflexivity. Qed.
Lemma n63X_bigE bs : n63X (map snd bs) = Z.of_nat (length (List.filter bigE bs)).
Proof. unfold n63X, zcount, zlen. rewrite filter_map_len. reflexivity. Qed.

 
 
 
Section LibInvD.
   
  Variable OI : zobj -> Prop.
  Hypothesis OI_def : forall z ds, OI (ZO_def z ds) -> deflateStateCheck ds = false.
  Hypothesis OI_inf : forall z st, OI (ZO_inf z st) -> inflateStateCheck st = false.

   
  Definition libinvD (d : DS) : Prop :=
    Permutation (map fst (d_blocks d)) (slots_blks (d_h d))
    /\ Forall (fun e => forall o, h_p e = Some o -> lib_payload (Some o) = true -> OI o) (d_h d)
    /\ Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (d_blocks d)
    /\ Forall (fun e => (nbigE (d_blocks d) (obj_blks (h_p e)) <= 5)%nat) (d_h d).

  Theorem LI_vm_ok : forall d d', libinvD d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> libinvD d'.
  Proof. intros d d' (P & O & S & B) Eh Et Eb. unfold libinvD. rewrite Eh, Eb. auto. Qed.

   
  Lemma big_set_nonlib : forall (h : list (handle zobj)) bs i e, Forall (fun e => (nbigE bs (obj_blks (h_p e)) <= 5)%nat) h ->
    lib_payload (h_p e) = false -> Forall (fun e => (nbigE bs (obj_blks (h_p e)) <= 5)%nat) (set_nthN i h e).
  Proof.
    intros h bs i e B Hnl. rewrite set_nthN_set_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length h)) as [Hi|Hi];
      [| rewrite set_nth_oob by exact Hi; exact B].
    apply Forall_set_nth; [exact B|]. rewrite (obj_blks_nonlib _ Hnl), nbigE_nil_ids. lia.
  Qed.

  Theorem LI_clear_ok : forall d i, libinvD d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinvD (hclr i d).
  Proof.
    intros d i (P & O & S & B) Hnl. unfold libinvD, hclr in *. destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *.
    split; [| split; [| split; [exact S| apply big_set_nonlib; [exact B| reflexivity]]]].
    - destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi].
      + pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. cbn [h_p obj_blks] in HP. rewrite (obj_blks_nonlib _ Hnl), !app_nil_r in HP.
        etransitivity; [exact P| symmetry; exact HP].
      + rewrite set_nthN_set_nth, set_nth_oob by exact Hi. exact P.
    - rewrite set_nthN_set_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi]; [| rewrite set_nth_oob by exact Hi; exact O].
      apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
  Qed.

  Theorem LI_put_ok : forall d i e, libinvD d -> nthN i (d_h d) h_empty = h_empty -> lib_payload (h_p e) = false -> h_kind e <> 0 ->
    libinvD (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e (P & O & S & B) HE Hnl _. unfold libinvD in *. destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *.
    split; [| split; [| split; [exact S| apply big_set_nonlib; [exact B| exact Hnl]]]].
    - destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi].
      + pose proof (slots_blks_set_nthN d_h i e Hi) as HP. rewrite HE in HP. cbn [h_p obj_blks] in HP. rewrite (obj_blks_nonlib _ Hnl), !app_nil_r in HP.
        etransitivity; [exact P| symmetry; exact HP].
      + rewrite set_nthN_set_nth, set_nth_oob by exact Hi. exact P.
    - rewrite set_nthN_set_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi]; [| rewrite set_nth_oob by exact Hi; exact O].
      apply Forall_set_nth; [exact O|]. intros o E Hl. exfalso. rewrite E in Hnl. rewrite Hnl in Hl. discriminate Hl.
  Qed.

  Theorem LI_empty_ok : forall d, libinvD d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [].
  Proof.
    intros d (P & _ & _ & _) HF. rewrite (slots_blks_nonlib _ HF) in P. apply Permutation_sym, Permutation_nil in P. destruct (d_blocks d) as [|b bs]; [reflexivity| discriminate P].
  Qed.

  Theorem LI_init_ok : forall d, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] -> libinvD d.
  Proof.
    intros d HF Hb. unfold libinvD. rewrite Hb, (slots_blks_nonlib _ HF). split; [apply Permutation_refl|].
    split; [| split; [constructor| apply Forall_forall; intros e _; cbn; lia]].
    apply Forall_forall. intros e He o E Hl. exfalso. pose proof (proj1 (Forall_forall _ _) HF e He) as Hn. cbv beta in Hn. rewrite E in Hn. rewrite Hn in Hl. discriminate Hl.
  Qed.

  Theorem LI_facts_ok : forall d, dinv d -> libinvD d -> lib_facts (d_blocks d).
  Proof.
    intros d Hd (P & O & S & B). pose proof (vw_h_len _ (di_wf _ Hd)) as HL.
    pose proof (Permutation_length P) as Hlen. rewrite length_map in Hlen. pose proof (slots_blks_len (d_h d)) as Hsl.
    constructor; [exact S| unfold LIB_CAP; lia|].
     
    assert (Hin : forall x, In x (d_blocks d) -> In (fst x) (slots_blks (d_h d)))
      by (intros x Hx; eapply Permutation_in; [exact P| apply in_map; exact Hx]).
    pose proof (big_le_slotsL (d_blocks d) (d_h d) Hin) as H1.
    pose proof (slots_bigL_le (d_blocks d) (d_h d) B) as H2.
    rewrite n63X_bigE. unfold LIB_BIG_CAP. lia.
  Qed.

   
  Theorem LIBK_def_ok : forall d i z ds, dinv d -> libinvD d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    libinvD (kill_effect_def ds (hclr i d)).
  Proof.
    intros d i z ds Hd (P & O & S & B) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_def z ds)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_def, dend_log, zapply, hclr, libinvD in *. rewrite (OI_def _ _ HOI), rev_dend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split; [| split]].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (def_blks ds)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [symmetry; exact HP|]. etransitivity; [apply Permutation_app_comm|].
      apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
    -  
      apply big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He. eapply Nat.le_trans; [apply nbigE_frees_le| exact He].
  Qed.

  Theorem LIBK_inf_ok : forall d i z st, dinv d -> libinvD d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    libinvD (kill_effect_inf st (hclr i d)).
  Proof.
    intros d i z st Hd (P & O & S & B) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_inf z st)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_inf, iend_log, zapply, hclr, libinvD in *. rewrite (OI_inf _ _ HOI), rev_iend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split; [| split]].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (inf_blks st)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [symmetry; exact HP|]. etransitivity; [apply Permutation_app_comm|].
      apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
    -  
      apply big_set_nonlib; [| reflexivity]. eapply Forall_impl; [| exact B]. intros e He. eapply Nat.le_trans; [apply nbigE_frees_le| exact He].
  Qed.

  

   
  Lemma LI_slot_core : forall d i (e' : handle zobj) (newbs : list (N * (bptr * Z))),
    libinvD d -> (N.to_nat i < length (d_h d))%nat ->
    (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI o') ->
    Permutation (map fst newbs ++ obj_blks (h_p (nthN i (d_h d) h_empty))) (obj_blks (h_p e')) ->
    Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) newbs ->
    Forall (fun e => (nbigE (newbs ++ d_blocks d) (obj_blks (h_p e)) <= 5)%nat) (set_nthN i (d_h d) e') ->
    libinvD (sd_h (sd_blocks d (newbs ++ d_blocks d)) (set_nthN i (d_h d) e')).
  Proof.
    intros d i e' newbs (P & O & S & B) Hi HOI HP HS HB. unfold libinvD in *.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks] in *. split; [| split; [| split; [| exact HB]]].
    - pose proof (slots_blks_set_nthN d_h i e' Hi) as HQ. rewrite map_app.
      apply Permutation_app_inv_r with (l := obj_blks (h_p (nthN i d_h h_empty))).
      etransitivity; [| symmetry; exact HQ]. rewrite <- app_assoc.
      etransitivity; [apply Permutation_app_head; apply Permutation_app_comm|]. rewrite app_assoc.
      etransitivity; [apply Permutation_app; [exact HP| exact P]|]. apply Permutation_app_comm.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| exact HOI].
    - apply Forall_app. split; [exact HS| exact S].
  Qed.

  

  Definition slot_big_ok (newbs : list (N * (bptr * Z))) (d : DS) (e' : handle zobj) : Prop :=
    List.NoDup (map fst (newbs ++ d_blocks d)) /\ (nbigE (newbs ++ d_blocks d) (obj_blks (h_p e')) <= 5)%nat.

  Theorem LI_slot_ok : forall d i (e' : handle zobj) (newbs : list (N * (bptr * Z))),
    libinvD d -> (N.to_nat i < length (d_h d))%nat ->
    (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI o') ->
    Permutation (map fst newbs ++ obj_blks (h_p (nthN i (d_h d) h_empty))) (obj_blks (h_p e')) ->
    Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) newbs ->
    slot_big_ok newbs d e' ->
    libinvD (sd_h (sd_blocks d (newbs ++ d_blocks d)) (set_nthN i (d_h d) e')).
  Proof.
    intros d i e' newbs L Hi HOI HP HS [HND HB']. apply LI_slot_core; try assumption.
    destruct L as (P & O & S & B). rewrite set_nthN_set_nth. apply Forall_set_nth; [| exact HB'].
    apply Forall_forall. intros e He. rewrite nbigE_app.
    rewrite (nbigE_fresh newbs (d_blocks d) (obj_blks (h_p e)) HND).
    - pose proof (proj1 (Forall_forall _ _) B e He) as Be. cbv beta in Be. lia.
    - intros b Hb. eapply Permutation_in; [symmetry; exact P|]. unfold slots_blks. apply in_flat_map. exists e. split; [exact He| exact Hb].
  Qed.

   
  Theorem LI_slot_ok0 : forall d i (e' : handle zobj),
    libinvD d -> (N.to_nat i < length (d_h d))%nat ->
    (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI o') ->
    Permutation (map fst ([] : list (N * (bptr * Z))) ++ obj_blks (h_p (nthN i (d_h d) h_empty))) (obj_blks (h_p e')) ->
    Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) ([] : list (N * (bptr * Z))) ->
    libinvD (sd_h (sd_blocks d ([] ++ d_blocks d)) (set_nthN i (d_h d) e')).
  Proof.
    intros d i e' L Hi HOI HP HS. apply LI_slot_core; try assumption.
    destruct L as (P & O & S & B). cbn [app map] in *. rewrite set_nthN_set_nth. apply Forall_set_nth; [exact B|].
    rewrite <- (nbigE_perm _ _ _ HP). apply (proj1 (Forall_forall _ _) B). rewrite nthN_nth. apply nth_In. exact Hi.
  Qed.
End LibInvD.

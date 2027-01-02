(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts ZHooksD ZLogFacts ZLiftFacts ZKillFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(* ===================================================================== *)
(** ** The block ids a payload names *)
(* ===================================================================== *)
Definition oblk (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blks (ds : deflate_state) : list N :=
  ds_self_blk ds :: oblk (ds_window_blk ds) ++ oblk (ds_prev_blk ds) ++ oblk (ds_head_blk ds) ++ oblk (ds_pending_buf_blk ds).
Definition inf_blks (st : inflate_state) : list N := is_self_blk st :: oblk (is_window_blk st).
Definition obj_blks (o : option zobj) : list N :=
  match o with Some (ZO_def _ ds) => def_blks ds | Some (ZO_inf _ st) => inf_blks st | _ => [] end.
Definition slots_blks (h : list (handle zobj)) : list N := flat_map (fun e => obj_blks (h_p e)) h.

Lemma obj_blks_nonlib o : lib_payload o = false -> obj_blks o = [].
Proof. destruct o as [[bs|bs|z ds|z st]|]; cbn; intros H; try reflexivity; discriminate H. Qed.
Lemma oblk_len b : (length (oblk b) <= 1)%nat.  Proof. destruct b; cbn; lia. Qed.
Lemma obj_blks_len o : (length (obj_blks o) <= 5)%nat.
Proof.
  destruct o as [[bs|bs|z ds|z st]|]; cbn; try lia.
  - rewrite !length_app. pose proof (oblk_len (ds_window_blk ds)). pose proof (oblk_len (ds_prev_blk ds)).
    pose proof (oblk_len (ds_head_blk ds)). pose proof (oblk_len (ds_pending_buf_blk ds)). lia.
  - pose proof (oblk_len (is_window_blk st)). lia.
Qed.
Lemma slots_blks_len h : (length (slots_blks h) <= 5 * length h)%nat.
Proof. induction h as [|e h IH]; cbn [slots_blks flat_map length]; [lia|]. rewrite length_app. pose proof (obj_blks_len (h_p e)). unfold slots_blks in IH. lia. Qed.
Lemma slots_blks_nonlib h : Forall (fun e => lib_payload (h_p e) = false) h -> slots_blks h = [].
Proof. induction h as [|e h IH]; cbn [slots_blks flat_map]; intros HF; [reflexivity|]. apply Forall_cons_iff in HF as [H1 H2]. unfold slots_blks in IH. rewrite (obj_blks_nonlib _ H1), IH; auto. Qed.
Lemma slots_blks_kind0 h : Forall (fun e => h_kind e = 0 -> e = h_empty) h -> Forall (fun e => h_kind e = 0) h -> slots_blks h = [].
Proof.
  intros H0 HK. apply slots_blks_nonlib. apply Forall_forall. intros e He.
  rewrite (proj1 (Forall_forall _ _) H0 e He (proj1 (Forall_forall _ _) HK e He)). reflexivity.
Qed.

(** replacing slot [i]: the multiset of named ids loses the old payload's and gains the new one's *)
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

(* ===================================================================== *)
(** ** Replaying a destructor's frees against the multiset *)
(* ===================================================================== *)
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

(** frees of ids [F], oldest first, against a table whose ids are [F ++ rest] up to permutation, leave [rest] *)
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

(* ===================================================================== *)
(** ** The invariant *)
(* ===================================================================== *)
Section LibInvD.
  (** M2's PER-STREAM invariant of a filed library payload (the deflate / inflate lanes' deep invariants) *)
  Variable OI : zobj -> Prop.
  Hypothesis OI_def : forall z ds, OI (ZO_def z ds) -> deflateStateCheck ds = false.
  Hypothesis OI_inf : forall z st, OI (ZO_inf z st) -> inflateStateCheck st = false.

  Definition libinvD (d : DS) : Prop :=
    Permutation (map fst (d_blocks d)) (slots_blks (d_h d))
    /\ Forall (fun e => forall o, h_p e = Some o -> lib_payload (Some o) = true -> OI o) (d_h d)
    /\ Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (d_blocks d).

  Theorem LI_vm_ok : forall d d', libinvD d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> libinvD d'.
  Proof. intros d d' (P & O & S) Eh Et Eb. unfold libinvD. rewrite Eh, Eb. auto. Qed.

  Theorem LI_clear_ok : forall d i, libinvD d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinvD (hclr i d).
  Proof.
    intros d i (P & O & S) Hnl. unfold libinvD, hclr in *. destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *. split; [| split; [| exact S]].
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
    intros d i e (P & O & S) HE Hnl _. unfold libinvD in *. destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h] in *. split; [| split; [| exact S]].
    - destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi].
      + pose proof (slots_blks_set_nthN d_h i e Hi) as HP. rewrite HE in HP. cbn [h_p obj_blks] in HP. rewrite (obj_blks_nonlib _ Hnl), !app_nil_r in HP.
        etransitivity; [exact P| symmetry; exact HP].
      + rewrite set_nthN_set_nth, set_nth_oob by exact Hi. exact P.
    - rewrite set_nthN_set_nth. destruct (Nat.lt_ge_cases (N.to_nat i) (length d_h)) as [Hi|Hi]; [| rewrite set_nth_oob by exact Hi; exact O].
      apply Forall_set_nth; [exact O|]. intros o E Hl. exfalso. rewrite E in Hnl. rewrite Hnl in Hl. discriminate Hl.
  Qed.

  Theorem LI_empty_ok : forall d, libinvD d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [].
  Proof.
    intros d (P & _ & _) HF. rewrite (slots_blks_nonlib _ HF) in P. apply Permutation_sym, Permutation_nil in P. destruct (d_blocks d) as [|b bs]; [reflexivity| discriminate P].
  Qed.

  Theorem LI_init_ok : forall d, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] -> libinvD d.
  Proof.
    intros d HF Hb. unfold libinvD. rewrite Hb, (slots_blks_nonlib _ HF). split; [apply Permutation_refl|]. split; [| constructor].
    apply Forall_forall. intros e He o E Hl. exfalso. pose proof (proj1 (Forall_forall _ _) HF e He) as Hn. cbv beta in Hn. rewrite E in Hn. rewrite Hn in Hl. discriminate Hl.
  Qed.

  Theorem LI_facts_ok : forall d, dinv d -> libinvD d -> lib_facts (d_blocks d).
  Proof.
    intros d Hd (P & O & S). pose proof (vw_h_len _ (di_wf _ Hd)) as HL.
    pose proof (Permutation_length P) as Hlen. rewrite length_map in Hlen. pose proof (slots_blks_len (d_h d)) as Hsl.
    constructor; [exact S| unfold LIB_CAP; lia|].
    pose proof (zcount_le_zlen (fun xb => MMAP_THRESHOLD <=? snd xb) (map snd (d_blocks d))) as Hb. unfold zlen in Hb. rewrite length_map in Hb.
    unfold n63X, LIB_BIG_CAP. lia.
  Qed.

  (** the destructors: the cleared slot's stream's blocks removed *)
  Theorem LIBK_def_ok : forall d i z ds, dinv d -> libinvD d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    libinvD (kill_effect_def ds (hclr i d)).
  Proof.
    intros d i z ds Hd (P & O & S) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_def z ds)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_def, dend_log, zapply, hclr, libinvD in *. rewrite (OI_def _ _ HOI), rev_dend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (def_blks ds)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [symmetry; exact HP|]. etransitivity; [apply Permutation_app_comm|].
      apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
  Qed.

  Theorem LIBK_inf_ok : forall d i z st, dinv d -> libinvD d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    libinvD (kill_effect_inf st (hclr i d)).
  Proof.
    intros d i z st Hd (P & O & S) Hp.
    assert (Hi : (N.to_nat i < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [exact Hi|]. rewrite nthN_nth, nth_oob in Hp by exact Hi. discriminate Hp. }
    assert (HOI : OI (ZO_inf z st)).
    { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
    unfold kill_effect_inf, iend_log, zapply, hclr, libinvD in *. rewrite (OI_inf _ _ HOI), rev_iend_frees.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks DState.sd_alloc_n DState.d_alloc_n] in *.
    split; [| split].
    - pose proof (slots_blks_set_nthN d_h i h_empty Hi) as HP. rewrite Hp in HP. cbn [h_p obj_blks] in HP. rewrite app_nil_r in HP.
      apply (rapply_frees_perm (rev (inf_blks st)) [] d_blocks).
      etransitivity; [exact P|]. etransitivity; [symmetry; exact HP|]. etransitivity; [apply Permutation_app_comm|].
      apply Permutation_app_tail. apply Permutation_rev.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| cbn; intros o E; discriminate E].
    - eapply incl_Forall; [apply rapply_frees_incl; apply frees_onlyZ_map| exact S].
  Qed.

  (* [comment removed for export]

 *)
  Theorem LI_slot_ok : forall d i (e' : handle zobj) (newbs : list (N * (bptr * Z))),
    libinvD d -> (N.to_nat i < length (d_h d))%nat ->
    (forall o', h_p e' = Some o' -> lib_payload (Some o') = true -> OI o') ->
    Permutation (map fst newbs ++ obj_blks (h_p (nthN i (d_h d) h_empty))) (obj_blks (h_p e')) ->
    Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) newbs ->
    libinvD (sd_h (sd_blocks d (newbs ++ d_blocks d)) (set_nthN i (d_h d) e')).
  Proof.
    intros d i e' newbs (P & O & S) Hi HOI HP HS. unfold libinvD in *.
    destruct d; cbn [DState.d_h DState.d_blocks DState.sd_h DState.sd_blocks] in *. split; [| split].
    - pose proof (slots_blks_set_nthN d_h i e' Hi) as HQ. rewrite map_app.
      apply Permutation_app_inv_r with (l := obj_blks (h_p (nthN i d_h h_empty))).
      etransitivity; [| symmetry; exact HQ]. rewrite <- app_assoc.
      etransitivity; [apply Permutation_app_head; apply Permutation_app_comm|]. rewrite app_assoc.
      etransitivity; [apply Permutation_app; [exact HP| exact P]|]. apply Permutation_app_comm.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact O| exact HOI].
    - apply Forall_app. split; [exact HS| exact S].
  Qed.
End LibInvD.

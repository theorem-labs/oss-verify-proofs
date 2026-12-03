(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Monad Malloc PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps BrkKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Fixpoint stall {R} (P : R -> Prop) (t : M R) : Prop :=
  match t with
  | SRet r => P r
  | SVis _ k => forall a, stall P (k a)
  end.

Lemma stall_mono {R} (P P' : R -> Prop) (t : M R) : stall P t -> (forall r, P r -> P' r) -> stall P' t.
Proof. induction t as [r|e k IH]; cbn; intros H HP; [exact (HP r H)| intros a; exact (IH a (H a) HP)]. Qed.

Lemma stall_sbind {R S} (P : S -> Prop) (t : M R) (f : R -> M S) :
  stall (fun r => stall P (f r)) t -> stall P (sbind t f).
Proof. induction t as [r|e k IH]; cbn; intros H; [exact H| intros a; exact (IH a (H a))]. Qed.

Lemma stall_vis {R} (P : R -> Prop) e (k : Z -> M R) : (forall a, stall P (k a)) -> stall P (SVis e k).
Proof. intros H. exact H. Qed.

Lemma stall_bad {R} (P : R -> Prop) (bail : M R) : stall P bail -> stall P (bad_answer bail).
Proof. intros H a. exact H. Qed.

Lemma stall_guard {R} (P : R -> Prop) tag c (k bail : M R) : stall P k -> stall P bail -> stall P (guard tag c k bail).
Proof. intros HK HB. unfold guard. destruct c; [exact HK| intros a; exact HB]. Qed.

 
Lemma tall_all {nd R} (P : R -> Prop) (t : itree nd R) : (forall r, P r) -> tall P t.
Proof. induction t as [r|n k IH]; cbn; intros H; [apply H| intros rsp; apply IH; exact H]. Qed.

Lemma etall_all {nd A} (P : A -> Prop) (t : itree nd (exc A)) : (forall a, P a) -> etall P t.
Proof. intros H. apply tall_all. intros [|a]; [exact I| apply H]. Qed.

Section MEMBED. Context {rc : runConstT}.
Lemma membed_etall {R} atop (t : M R) (P : R -> Prop) (s : PState) :
  stall P t -> etall (fun p => P (fst p)) (membed atop t s).
Proof.
  revert s. induction t as [r|e k IH]; intros s H.
  - cbn [membed]. unfold mret, etall. cbn. exact H.
  - cbn [membed]. unfold mbind. apply etall_ebind. apply etall_all. intros [z s1]. cbn [fst snd]. apply IH. exact (H z).
Qed.
End MEMBED.

 
Definition mtried (st : mstate) : Prop := c_brk (ctx st) <> BrkUntried.

Section TRANS.
Variable st : mstate.
Hypothesis T : mtried st.

Lemma mt_step_seq : mtried (step_seq st).
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); exact T. Qed.
Lemma mt_record_seq sc : mtried (record_seq sc st).
Proof. unfold record_seq. destruct (sc_in_seq_range sc); exact T. Qed.
Lemma mt_account_bounce sc : mtried (account_bounce sc st).
Proof. unfold account_bounce. destruct (sc_in_seq_range sc); [| exact T]. destruct (_ && _); [| exact T]. destruct (_ <? 100); exact T. Qed.
Lemma mt_decay_bounces sc : mtried (decay_bounces sc st).
Proof. unfold decay_bounces. destruct (_ && _); exact T. Qed.
Lemma mt_upd_region rid f : mtried (upd_region rid f st).
Proof. unfold upd_region. destruct (get_region st rid); exact T. Qed.
Lemma mt_havoc p n : mtried (havoc p n st).
Proof. unfold havoc. destruct (n <=? 0); exact T. Qed.
Lemma mt_set_head h v : mtried (set_head h v st).
Proof. unfold set_head. destruct h; exact T. Qed.
Lemma mt_set_group_active_idx g ai : mtried (set_group_active_idx g ai st).
Proof. unfold set_group_active_idx. destruct (get_group st g); exact T. Qed.
End TRANS.

Lemma mt_dequeue h m st : mtried st -> mtried (dequeue h m st).
Proof.
  intros T. unfold dequeue. cbv zeta.
  destruct (negb _); [| apply mt_set_head; exact T].
  destruct (m_prev (get_meta_rec st m)), (m_next (get_meta_rec st m)); destruct (optr_eqb _ _); try (apply mt_set_head); exact T.
Qed.

Lemma mt_set_size p e n b3 st : mtried st -> mtried (set_size p e n b3 st).
Proof. intros T. unfold set_size. cbv zeta. destruct (negb _); destruct (5 <=? _); exact T. Qed.

Lemma mt_zero_hdrs p size cnt : forall i st, mtried st -> mtried (zero_hdrs p size i cnt st).
Proof. induction cnt as [|c IH]; intros i st T; cbn [zero_hdrs]; [exact T| apply IH; exact T]. Qed.

Lemma mt_enframe_at st g idx n off : mtried st -> mtried (fst (enframe_at st g idx n off)).
Proof. intros T. unfold enframe_at. cbv zeta. destruct (negb (off =? 0)); cbn [fst]; apply mt_set_size; exact T. Qed.

Lemma mt_nest_layout st g idx j size cnt : mtried st -> mtried (nest_layout st g idx j size cnt).
Proof.
  intros T. unfold nest_layout. pose proof (mt_enframe_at st g idx (UNIT * size_class j - IB) 0 T) as E.
  destruct (enframe_at st g idx (UNIT * size_class j - IB) 0) as [st1 p]. cbn [fst] in E. apply mt_zero_hdrs. exact E.
Qed.

Lemma mt_new_region_eq k b l s s1 rid : new_region k b l s = (s1, rid) -> mtried s -> mtried s1.
Proof. unfold new_region. intros E T. injection E as E1 _. subst s1. exact T. Qed.

Lemma stall_ret_m (s : mstate) : mtried s -> stall mtried (ret s).
Proof. intros T. exact T. Qed.

Lemma stall_ret_fst {X} (s : mstate) (x : X) : mtried s -> stall (fun r : mstate * X => mtried (fst r)) (ret (s, x)).
Proof. intros T. exact T. Qed.



Local Ltac bkm_mt :=
  match goal with
  | |- mtried (step_seq _) => apply mt_step_seq; bkm_mt
  | |- mtried (record_seq _ _) => apply mt_record_seq; bkm_mt
  | |- mtried (account_bounce _ _) => apply mt_account_bounce; bkm_mt
  | |- mtried (decay_bounces _ _) => apply mt_decay_bounces; bkm_mt
  | |- mtried (upd_region _ _ _) => apply mt_upd_region; bkm_mt
  | |- mtried (havoc _ _ _) => apply mt_havoc; bkm_mt
  | |- mtried (set_head _ _ _) => apply mt_set_head; bkm_mt
  | |- mtried (set_group_active_idx _ _ _) => apply mt_set_group_active_idx; bkm_mt
  | |- mtried (dequeue _ _ _) => apply mt_dequeue; bkm_mt
  | |- mtried (set_size _ _ _ _ _) => apply mt_set_size; bkm_mt
  | |- mtried (zero_hdrs _ _ _ _ _) => apply mt_zero_hdrs; bkm_mt
  | |- mtried (fst (enframe_at _ _ _ _ _)) => apply mt_enframe_at; bkm_mt
  | |- mtried (nest_layout _ _ _ _ _ _) => apply mt_nest_layout; bkm_mt
  | H : forall _ _ _ _ _ _, mtried _ -> mtried (lh_nest _ _ _ _ _ _ _) |- mtried (lh_nest _ _ _ _ _ _ _) => apply H; bkm_mt
  | H : forall _ _, mtried _ -> mtried (lh_hdr _ _ _) |- mtried (lh_hdr _ _ _) => apply H; bkm_mt
  | |- mtried (fst (new_region _ _ _ ?s)) => change (mtried s); bkm_mt
  | |- mtried (match ?x with _ => _ end) => destruct x; bkm_mt
  | H : new_region _ _ _ ?s = (?x, _) |- mtried ?x => apply (mt_new_region_eq _ _ _ _ _ _ H); bkm_mt
  | |- mtried _ => assumption
  | |- mtried (?f ?s) => change (mtried s); bkm_mt
  | |- mtried _ => unfold mtried, ctx;
                   cbn [s_ctx c_brk upd_ctx set_brk set_avail_meta_area_count set_avail_meta_areas]; discriminate
  end.

Local Ltac bkm_dscr x :=
  lazymatch x with
  | match ?y with _ => _ end => bkm_dscr y
  | _ => let E := fresh "E" in destruct x eqn:E; cbv beta match
  end.

Local Ltac bkm_step lem :=
  match goal with
  | H : stall ?P ?b |- stall ?P ?b => exact H
  | |- mtried _ => bkm_mt
  | E : c_brk _ = BrkUntried, T : mtried _ |- _ => exfalso; exact (T E)
  | |- forall _, _ => intro; cbv beta
  | |- stall _ (guard _ _ _ _) => apply stall_guard
  | |- stall _ (bad_answer _) => apply stall_bad
  | |- stall _ (SVis _ _) => intro; cbv beta
  | |- stall mtried (ret _) => apply stall_ret_m
  | |- stall _ (ret (_, _)) => apply stall_ret_fst
  | |- stall _ (?k _) => is_var k; match goal with H : _ |- _ => apply H end
  | |- stall _ (?k _ _) => is_var k; match goal with H : _ |- _ => apply H end
  | |- stall _ _ => lem
  | |- stall _ (match ?x with _ => _ end) => bkm_dscr x
  | H : _ |- stall _ _ => apply H
  end.

Local Ltac bkm_sa lem := repeat (bkm_step lem).
Local Ltac lem0 := idtac; fail.

 
Lemma st_queue {R} (P : R -> Prop) h m st (k : mstate -> M R) bail :
  mtried st -> (forall s1, mtried s1 -> stall P (k s1)) -> stall P bail -> stall P (queue h m st k bail).
Proof. intros T HK HB. unfold queue. cbv beta zeta match. bkm_sa lem0. Qed.

Lemma st_free_meta {R} (P : R -> Prop) m st (k : mstate -> M R) bail :
  mtried st -> (forall s1, mtried s1 -> stall P (k s1)) -> stall P bail -> stall P (free_meta m st k bail).
Proof. intros T HK HB. unfold free_meta. apply st_queue; [bkm_mt| exact HK| exact HB]. Qed.

Lemma st_activate_group {R} (P : R -> Prop) m st (k : mstate -> Z -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (activate_group m st k bail).
Proof. intros T HK HB. unfold activate_group. cbv beta zeta match. bkm_sa lem0. Qed.

Lemma st_ta_fin {R} (P : R -> Prop) st m mask (k : mstate -> Z -> M R) :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P (ta_fin st m mask k).
Proof. intros T HK. unfold ta_fin. cbv beta zeta. apply HK. bkm_mt. Qed.

Local Ltac lem1 := idtac; match goal with
  | |- stall _ (queue _ _ _ _ _) => apply st_queue
  | |- stall _ (free_meta _ _ _ _) => apply st_free_meta
  | |- stall _ (activate_group _ _ _ _) => apply st_activate_group
  | |- stall _ (ta_fin _ _ _ _) => apply st_ta_fin
  end.

Lemma st_try_avail {R} (P : R -> Prop) sc st (k : mstate -> Z -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (try_avail sc st k bail).
Proof. intros T HK HB. unfold try_avail. cbv beta zeta match. bkm_sa lem1. Qed.

Lemma st_am_take {R} (P : R -> Prop) st (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (am_take st k bail).
Proof. intros T HK HB. unfold am_take. cbv beta zeta match. bkm_sa lem0. Qed.

Lemma st_am_carve {R} (P : R -> Prop) st p (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (am_carve st p k bail).
Proof. intros T HK HB. unfold am_carve. cbv beta zeta match. apply st_am_take; [bkm_mt| exact HK| exact HB]. Qed.

Local Ltac lem2 := idtac; match goal with
  | |- stall _ (am_take _ _ _) => apply st_am_take
  | |- stall _ (am_carve _ _ _ _) => apply st_am_carve
  end.

Lemma st_am_finish {R} (P : R -> Prop) st nu (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (am_finish st nu k bail).
Proof. intros T HK HB. unfold am_finish. cbv beta zeta match. bkm_sa lem2. Qed.

Lemma st_am_after_brk {R} (P : R -> Prop) st nu (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (am_after_brk st nu k bail).
Proof.
  intros T HK HB. unfold am_after_brk. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with |- stall _ (am_finish _ _ _ _) => apply st_am_finish end).
Qed.

Local Ltac lem3 := idtac; match goal with
  | |- stall _ (am_take _ _ _) => apply st_am_take
  | |- stall _ (am_after_brk _ _ _ _) => apply st_am_after_brk
  end.

Lemma st_alloc_meta {R} (P : R -> Prop) st (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_meta st k bail).
Proof.
  intros T HK HB. unfold alloc_meta. cbv beta zeta match.
  destruct (c_init_done (ctx st) =? 0); cbv beta match; bkm_sa lem3.
Qed.

Lemma st_ag_tail {R} (P : R -> Prop) lay (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  st sc m p cnt ai (k : mstate -> optr -> M R) :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P (ag_tail lay st sc m p cnt ai k).
Proof. intros T HK. unfold ag_tail. cbv beta zeta. apply HK. bkm_mt. Qed.

Local Ltac lem4 := idtac; match goal with
  | |- stall _ (queue _ _ _ _ _) => apply st_queue
  | |- stall _ (free_meta _ _ _ _) => apply st_free_meta
  | |- stall _ (alloc_meta _ _ _) => apply st_alloc_meta
  | |- stall _ (ag_tail _ _ _ _ _ _ _ _) => apply st_ag_tail
  end.

Lemma st_alloc_group {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c))
  (asr : mstate -> Z -> Z -> (mstate -> Z -> M R) -> M R -> M R)
  (HAS : forall st sc req (k : mstate -> Z -> M R) bail, mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) ->
         stall P bail -> stall P (asr st sc req k bail))
  st sc req (k : mstate -> optr -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_group R lay asr st sc req k bail).
Proof. intros T HK HB. unfold alloc_group. cbv beta zeta match. bkm_sa lem4. Qed.

Lemma st_alloc_slot {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c)) fuel :
  forall st sc req (k : mstate -> Z -> M R) bail,
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_slot lay fuel st sc req k bail).
Proof.
  induction fuel as [|f IH]; intros st sc req k bail T HK HB; cbn [alloc_slot].
  - intros a. exact HB.
  - apply st_try_avail; [exact T| |exact HB]. intros s1 x T1. cbv beta. destruct (negb (x =? 0)); [apply HK; exact T1|].
    apply (st_alloc_group P lay LH LN); [exact IH| exact T1| |exact HB].
    intros s2 go T2. cbv beta. destruct go as [g|]; [|apply HK; exact T2].
    apply st_queue; [bkm_mt| |exact HB]. intros s4 T4. apply HK. exact T4.
Qed.

Lemma st_malloc_small_ctrl {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c))
  st n (k : mstate -> option (aptr * Z) -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (malloc_small_ctrl lay st n k bail).
Proof.
  intros T HK HB. unfold malloc_small_ctrl. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with |- stall _ (alloc_slot _ _ _ _ _ _ _) => apply st_alloc_slot end).
Qed.

Lemma st_malloc_core lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c)) st n :
  mtried st -> stall (fun r : mstate * option (aptr * Z) => mtried (fst r)) (malloc_core lay st n).
Proof.
  intros T. unfold malloc_core. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with
    | |- stall _ (alloc_meta _ _ _) => apply st_alloc_meta
    | |- stall _ (malloc_small_ctrl _ _ _ _ _) => apply st_malloc_small_ctrl
    end).
Qed.

 
Lemma st_dec_slots {R} (P : R -> Prop) st p (k : aptr -> Z -> M R) bail :
  (forall m idx, stall P (k m idx)) -> stall P bail -> stall P (dec_slots st p k bail).
Proof. intros HK HB. unfold dec_slots. destruct ((s_slots st) !! p) as [[m idx]|]; [apply HK| intros a; exact HB]. Qed.

Lemma st_free_group {R} (P : R -> Prop) (dec : decoder R)
  (HD : forall st p (k : aptr -> Z -> M R) bail, (forall m idx, stall P (k m idx)) -> stall P bail -> stall P (dec st p k bail))
  (nfr : mstate -> aptr -> Z -> (mstate -> mapinfo -> M R) -> M R -> M R)
  (HN : forall st g i (k : mstate -> mapinfo -> M R) bail, mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) ->
        stall P bail -> stall P (nfr st g i k bail))
  st g (k : mstate -> mapinfo -> M R) bail :
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (free_group R dec nfr st g k bail).
Proof. intros T HK HB. unfold free_group. cbv beta zeta match. bkm_sa lem1. Qed.

Lemma st_nontrivial_free {R} (P : R -> Prop) (dec : decoder R)
  (HD : forall st p (k : aptr -> Z -> M R) bail, (forall m idx, stall P (k m idx)) -> stall P bail -> stall P (dec st p k bail))
  fuel :
  forall st g i (k : mstate -> mapinfo -> M R) bail,
  mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (nontrivial_free dec fuel st g i k bail).
Proof.
  induction fuel as [|f IH]; intros st g i k bail T HK HB; cbn [nontrivial_free].
  - intros a. exact HB.
  - cbv beta zeta match.
    bkm_sa ltac:(idtac; match goal with
      | |- stall _ (queue _ _ _ _ _) => apply st_queue
      | |- stall _ (activate_group _ _ _ _) => apply st_activate_group
      | |- stall _ (free_group _ _ _ _ _ _ _) => apply st_free_group
      end).
Qed.

Lemma st_free_tail st g idx : mtried st -> stall mtried (free_tail dec_slots st g idx).
Proof.
  intros T. unfold free_tail. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with
    | |- stall _ (nontrivial_free _ _ _ _ _ _ _) => apply st_nontrivial_free
    | |- stall _ (dec_slots _ _ _ _) => apply st_dec_slots
    end).
Qed.

 
Lemma st_cmalloc cs n : mtried cs -> stall (fun r : mstate * option cptr => mtried (fst r)) (cmalloc cs n).
Proof.
  intros T. unfold cmalloc. apply stall_sbind.
  eapply stall_mono; [apply (st_malloc_core lay_none); [intros ? ? H; exact H| intros ? ? ? ? ? ? H; exact H| exact T]|].
  intros [st1 r] T1. exact T1.
Qed.

Lemma st_cfree cs p : mtried cs -> stall mtried (cfree cs p).
Proof.
  intros T. unfold cfree. destruct p as [s|]; [|exact T].
  destruct ((s_slots cs) !! s) as [[g idx]|]; [|intros a; exact T].
  apply stall_sbind. eapply stall_mono; [apply st_free_tail; exact T|].
  intros st1 T1. exact T1.
Qed.

 
Section RAW. Context {rc : runConstT}.
Lemma brk_keeps_raw_malloc (n : Z) : brk_keeps (raw_malloc n).
Proof.
  intros s T. unfold raw_malloc, mbind, mget. cbv beta. rewrite ebind_ret_ok. cbn [fst snd].
  apply etall_ebind. eapply etall_mono; [apply membed_etall; apply st_cmalloc; exact T|].
  intros [[st' p] s1] T1. exact T1.
Qed.

Lemma brk_keeps_raw_free (p : bptr) : brk_keeps (raw_free p).
Proof.
  intros s T. unfold raw_free, mbind, mget. cbv beta. rewrite ebind_ret_ok. cbn [fst snd].
  apply etall_ebind. eapply etall_mono; [apply membed_etall; apply st_cfree; exact T|].
  intros [st' s1] T1. exact T1.
Qed.
End RAW.

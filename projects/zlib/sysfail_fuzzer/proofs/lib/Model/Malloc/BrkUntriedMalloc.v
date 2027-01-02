(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Monad Malloc MallocCtrl PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocRep MallocTree MallocBlocks BrkKeep BrkKeepMalloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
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
  | |- True => exact I
  | |- mtried _ => bkm_mt
  | E : c_brk _ = BrkUntried, T : mtried _ |- _ => exfalso; exact (T E)
  | |- forall _, _ => intro; cbv beta
  | |- stall _ _ => lem
  | |- stall _ (guard _ _ _ _) => apply stall_guard
  | |- stall _ (bad_answer _) => apply stall_bad
  | |- stall _ (SVis _ _) => intro; cbv beta
  | |- stall mtried (ret _) => apply stall_ret_m
  | |- stall _ (ret (_, _)) => apply stall_ret_fst
  | |- stall _ (ret _) => unfold ret; cbn [stall fst snd]
  | |- stall _ (?k _) => is_var k; match goal with H : _ |- _ => apply H end
  | |- stall _ (?k _ _) => is_var k; match goal with H : _ |- _ => apply H end
  | |- stall _ (match ?x with _ => _ end) => bkm_dscr x
  | H : _ |- stall _ _ => apply H
  end.

Local Ltac bkm_sa lem := repeat (bkm_step lem).
Local Ltac lem0 := idtac; fail.

 
Lemma st_rd8 {R} (P : R -> Prop) st p (k : Z -> M R) : (forall v, stall P (k v)) -> stall P (rd8 st p k).
Proof.
  intros HK. unfold rd8. destruct (cell_read (get_shadow st (fst p)) (snd p)) as [v|h]; cbv beta match; [apply HK|].
  intros v. destruct (peek_answer_ok v); cbv beta match; [apply HK| apply stall_bad, HK].
Qed.

Lemma st_rd16 {R} (P : R -> Prop) st p (k : Z -> M R) : (forall v, stall P (k v)) -> stall P (rd16 st p k).
Proof. intros HK. unfold rd16. apply st_rd8. intros b0. apply st_rd8. intros b1. apply HK. Qed.

Lemma st_rd32 {R} (P : R -> Prop) st p (k : Z -> M R) : (forall v, stall P (k v)) -> stall P (rd32 st p k).
Proof.
  intros HK. unfold rd32. apply st_rd8. intros b0. apply st_rd8. intros b1. apply st_rd8. intros b2. apply st_rd8. intros b3.
  apply HK.
Qed.

Local Ltac lemR := idtac; match goal with
  | |- stall _ (rd8 _ _ _) => apply st_rd8
  | |- stall _ (rd16 _ _ _) => apply st_rd16
  | |- stall _ (rd32 _ _ _) => apply st_rd32
  end.

Lemma st_get_meta {R} (P : R -> Prop) st p (k : aptr -> Z -> Z -> M R) bail :
  (forall m o i, stall P (k m o i)) -> stall P bail -> stall P (get_meta st p k bail).
Proof. intros HK HB. unfold get_meta. cbv beta zeta match. bkm_sa lemR. Qed.

Lemma st_get_nominal_size {R} (P : R -> Prop) st p e (k : Z -> M R) bail :
  (forall v, stall P (k v)) -> stall P bail -> stall P (get_nominal_size st p e k bail).
Proof. intros HK HB. unfold get_nominal_size. cbv beta zeta match. bkm_sa lemR. Qed.

Lemma st_enframe_read_off {R} (P : R -> Prop) st g idx n ctr (k : Z -> M R) :
  (forall v, stall P (k v)) -> stall P (enframe_read_off st g idx n ctr k).
Proof. intros HK. unfold enframe_read_off. cbv beta zeta match. bkm_sa lemR. Qed.

Lemma st_enframe_full {R} (P : R -> Prop) st g idx n ctr (k : mstate -> aptr -> M R) :
  mtried st -> (forall s1 p, mtried s1 -> stall P (k s1 p)) -> stall P (enframe_full st g idx n ctr k).
Proof.
  intros T HK. unfold enframe_full. apply st_enframe_read_off. intros off.
  pose proof (mt_enframe_at st g idx n off T) as T1.
  destruct (enframe_at st g idx n off) as [st1 p]. cbn [fst] in T1. apply HK. exact T1.
Qed.

Lemma st_malloc_full st n : mtried st -> stall (fun r : mstate * optr => mtried (fst r)) (malloc st n).
Proof.
  intros T. unfold malloc. apply stall_sbind.
  eapply stall_mono.
  { apply (st_malloc_core full_lay).
    - intros s b H. exact H.
    - intros s g i j sz c H. apply mt_nest_layout. exact H.
    - exact T. }
  intros [st1 [[g idx]|]] T1; cbn [fst] in T1; cbv beta match; [| exact T1].
  apply st_enframe_full; [exact T1|]. intros s2 p T2. apply mt_havoc. exact T2.
Qed.

Lemma st_free_hdr st p :
  mtried st -> stall (fun r : option (mstate * aptr * Z) => match r with Some (s1, _, _) => mtried s1 | None => True end) (free_hdr st p).
Proof.
  intros T. unfold free_hdr. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with
    | |- stall _ (get_meta _ _ _ _) => apply st_get_meta
    | |- stall _ (get_nominal_size _ _ _ _ _) => apply st_get_nominal_size
    end).
Qed.

Lemma st_free_tail_dec (dec : decoder mstate)
  (HD : forall st p (k : aptr -> Z -> M mstate) bail, (forall m idx, stall mtried (k m idx)) -> stall mtried bail ->
        stall mtried (dec st p k bail))
  st g idx : mtried st -> stall mtried (free_tail dec st g idx).
Proof.
  intros T. unfold free_tail. cbv beta zeta match.
  bkm_sa ltac:(idtac; match goal with
    | |- stall _ (nontrivial_free _ _ _ _ _ _ _) => apply st_nontrivial_free
    end).
Qed.

Lemma st_dec_hdr {R} (P : R -> Prop) st p (k : aptr -> Z -> M R) bail :
  (forall m idx, stall P (k m idx)) -> stall P bail -> stall P (dec_hdr st p k bail).
Proof. intros HK HB. unfold dec_hdr. apply st_get_meta; [intros m o i; apply HK| exact HB]. Qed.

Lemma st_free_full st p : mtried st -> stall mtried (free st p).
Proof.
  intros T. unfold free. destruct p as [p|]; [|exact T].
  apply stall_sbind. eapply stall_mono; [apply st_free_hdr; exact T|].
  intros [[[s1 g] idx]|] T1; cbv beta match; [| exact T].
  apply st_free_tail_dec; [| exact T1].
  intros s q k bail HK HB. apply st_dec_hdr; assumption.
Qed.

 
Definition metafree (st : mstate) : Prop :=
  c_free_meta_head (ctx st) = None /\ c_avail_meta_count (ctx st) = 0 /\ c_avail_meta_area_count (ctx st) = 0
  /\ c_active (ctx st) = ∅.

Lemma mf_active st sc : metafree st -> active st sc = None.
Proof. intros (_ & _ & _ & A). unfold active. rewrite A. apply lookup_empty. Qed.

Lemma mf_step_seq st : metafree st -> metafree (step_seq st).
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); intros H; exact H. Qed.

Lemma u_step_seq st : c_brk (ctx st) = BrkUntried -> c_brk (ctx (step_seq st)) = BrkUntried.
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); intros H; exact H. Qed.

Lemma st_alloc_meta_u {R} (P : R -> Prop) st (k : mstate -> optr -> M R) bail :
  c_brk (ctx st) = BrkUntried -> metafree st ->
  (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_meta st k bail).
Proof.
  intros U MF HK HB. unfold alloc_meta. cbv beta zeta match.
  destruct (c_init_done (ctx st) =? 0); cbv beta match;
  match goal with |- stall _ (match c_free_meta_head (ctx ?X) with _ => _ end) =>
    assert (U' : c_brk (ctx X) = BrkUntried) by exact U;
    assert (MF' : metafree X) by exact MF end;
  destruct MF' as (F1 & F2 & F3 & _);
  rewrite F1; cbv beta match; rewrite F2, F3, U', Z.eqb_refl; cbn [negb andb]; cbv beta match;
  bkm_sa ltac:(idtac; match goal with |- stall _ (am_after_brk _ _ _ _) => apply st_am_after_brk end).
Qed.

Lemma st_try_avail_u {R} (P : R -> Prop) sc st (k : mstate -> Z -> M R) bail :
  metafree st -> stall P (k st 0) -> stall P (try_avail sc st k bail).
Proof. intros MF H. unfold try_avail. rewrite (mf_active st sc MF). exact H. Qed.

Local Ltac lemG := idtac; match goal with
  | |- stall _ (queue _ _ _ _ _) => apply st_queue
  | |- stall _ (free_meta _ _ _ _) => apply st_free_meta
  | |- stall _ (alloc_meta _ _ _) => apply st_alloc_meta
  | |- stall _ (ag_tail _ _ _ _ _ _ _ _) => apply st_ag_tail
  end.

Lemma st_alloc_group_u {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c))
  (asr : mstate -> Z -> Z -> (mstate -> Z -> M R) -> M R -> M R)
  (HAS : forall st sc req (k : mstate -> Z -> M R) bail, mtried st -> (forall s1 x, mtried s1 -> stall P (k s1 x)) ->
         stall P bail -> stall P (asr st sc req k bail))
  st sc req (k : mstate -> optr -> M R) bail :
  c_brk (ctx st) = BrkUntried -> metafree st ->
  (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_group R lay asr st sc req k bail).
Proof.
  intros U MF HK HB. unfold alloc_group. cbv beta zeta match.
  apply st_alloc_meta_u; [exact U| exact MF| |exact HB].
  bkm_sa lemG.
Qed.

Lemma st_alloc_slot_u {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c)) f st sc req (k : mstate -> Z -> M R) bail :
  c_brk (ctx st) = BrkUntried -> metafree st ->
  (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (alloc_slot lay (S f) st sc req k bail).
Proof.
  intros U MF HK HB. cbn [alloc_slot].
  apply st_try_avail_u; [exact MF|]. cbv beta.
  change (negb (0 =? 0)) with false. cbv beta match.
  apply (st_alloc_group_u P lay LH LN); [exact (st_alloc_slot P lay LH LN f)| exact U| exact MF| |exact HB].
  intros s2 go T2. cbv beta. destruct go as [g|]; [|apply HK; exact T2].
  apply st_queue; [bkm_mt| |exact HB]. intros s4 T4. apply HK. exact T4.
Qed.

Lemma st_malloc_small_ctrl_u {R} (P : R -> Prop) lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c))
  st n (k : mstate -> option (aptr * Z) -> M R) bail :
  c_brk (ctx st) = BrkUntried -> metafree st ->
  (forall s1 x, mtried s1 -> stall P (k s1 x)) -> stall P bail -> stall P (malloc_small_ctrl lay st n k bail).
Proof.
  intros U MF HK HB. unfold malloc_small_ctrl. cbv beta zeta.
  pose proof (fun sc => mf_active st sc MF) as AN. rewrite !AN. cbv beta match.
  unfold FUEL. apply (st_alloc_slot_u P lay LH LN); [exact U| exact MF| |exact HB].
  intros s1 idx T1. cbv beta. bkm_sa lem0.
Qed.

 
Definition Pc (r : mstate * option (aptr * Z)) : Prop :=
  (snd r <> None -> mtried (fst r)) /\ (c_brk (ctx (fst r)) = BrkUntried -> metafree (fst r)).

Local Ltac difc := match goal with |- stall _ (if ?c then _ else _) => destruct c; cbv beta match end.

Lemma st_malloc_core_u lay
  (LH : forall st b, mtried st -> mtried (lh_hdr lay st b))
  (LN : forall st g i j s c, mtried st -> mtried (lh_nest lay st g i j s c)) st n :
  c_brk (ctx st) = BrkUntried -> metafree st -> stall Pc (malloc_core lay st n).
Proof.
  intros U MF.
  assert (HB : stall Pc (ret (st, None))).
  { split; [intros C; exfalso; apply C; reflexivity| intros _; exact MF]. }
  assert (HT : forall s1 x, mtried s1 -> stall Pc (ret (s1, x))).
  { intros s1 x T1. split; [intros _; exact T1| intros E; exfalso; exact (T1 E)]. }
  unfold malloc_core. cbv beta zeta match.
  difc; [exact HB|].
  difc.
  - intros r. difc; [apply stall_bad; exact HB|].
    difc; [exact HB|].
    destruct (new_region RKGroup r (n + IB + UNIT) st) as [st1 rid] eqn:E.
    assert (U1 : c_brk (ctx st1) = BrkUntried) by (unfold new_region in E; injection E as E1 _; subst st1; exact U).
    assert (MF1 : metafree st1) by (unfold new_region in E; injection E as E1 _; subst st1; exact MF).
    apply st_alloc_meta_u; [apply u_step_seq; exact U1| apply mf_step_seq; exact MF1| |exact HB].
    intros s3 go T3. cbv beta.
    bkm_sa ltac:(idtac; apply HT).
  - apply (st_malloc_small_ctrl_u Pc lay LH LN); [exact U| exact MF| |exact HB].
    intros s1 x T1. cbv beta. apply HT. exact T1.
Qed.

 
Definition Pm (r : mstate * optr) : Prop :=
  (snd r <> None -> mtried (fst r)) /\ (c_brk (ctx (fst r)) = BrkUntried -> metafree (fst r)).

Lemma st_malloc_u st n : c_brk (ctx st) = BrkUntried -> metafree st -> stall Pm (malloc st n).
Proof.
  intros U MF. unfold malloc. cbv zeta. apply stall_sbind. eapply stall_mono.
  { apply (st_malloc_core_u full_lay).
    - intros s b H. exact H.
    - intros s g i j sz c H. apply mt_nest_layout. exact H.
    - exact U.
    - exact MF. }
  intros [st1 [[g idx]|]] [H1 H2]; cbn [fst snd] in H1, H2; cbv beta match.
  - assert (T1 : mtried st1) by (apply H1; discriminate).
    apply st_enframe_full; [exact T1|]. intros s2 p T2.
    split; [intros _; exact (mt_havoc s2 T2 p n)| intros E; exfalso; exact (mt_havoc s2 T2 p n E)].
  - split; [intros C; exfalso; apply C; reflexivity| exact H2].
Qed.

 
Lemma cmalloc_some_tried cs n :
  (c_brk (ctx cs) = BrkUntried -> metafree cs) ->
  stall (fun r : mstate * option cptr => snd r <> None -> mtried (fst r)) (cmalloc cs n).
Proof.
  intros MF. unfold cmalloc. apply stall_sbind.
  destruct (c_brk (ctx cs)) eqn:B.
  - eapply stall_mono.
    { apply (st_malloc_core_u lay_none); [intros s b H; exact H| intros s g i j sz c H; exact H| exact B| exact (MF eq_refl)]. }
    intros [st1 r] [H1 _]. cbn [fst snd] in H1. intros NN. apply H1.
    destruct r; [discriminate| exfalso; apply NN; reflexivity].
  - eapply stall_mono.
    { apply (st_malloc_core lay_none); [intros s b H; exact H| intros s g i j sz c H; exact H| unfold mtried; rewrite B; discriminate]. }
    intros [st1 r] T1 _. exact T1.
  - eapply stall_mono.
    { apply (st_malloc_core lay_none); [intros s b H; exact H| intros s g i j sz c H; exact H| unfold mtried; rewrite B; discriminate]. }
    intros [st1 r] T1 _. exact T1.
Qed.

 
Lemma stall_mrun {R} (o : mem) (t : M R) (P : R -> Prop) : stall P t -> stall (fun x => P (snd x)) (mrun o t).
Proof.
  revert o. induction t as [r|e k IH]; intros o H; [exact H|].
  unfold mrun, prun. cbn [eruns].
  match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [a|] end.
  - exact (IH a _ (H a)).
  - intros a. exact (IH a _ (H a)).
Qed.

Lemma follow_stall {R} (t : M R) ans (P : R -> Prop) r : stall P t -> follow t ans = Some r -> P r.
Proof.
  revert ans. induction t as [r0|e k IH]; intros ans H F.
  - cbn in F. injection F as <-. exact H.
  - destruct e; destruct ans as [|a ans']; cbn [follow] in F; try discriminate; exact (IH a ans' (H a) F).
Qed.

Section AREA. Context {rc : runConstT}.
Lemma areach_untried resv st LB :
  AREACH_from resv st LB -> c_brk (ctx st) = BrkUntried -> LB = [] /\ metafree st.
Proof.
  induction 1 as [| st LB n o o' ans st' pf cst c AR IH Hn F Fc | st LB n o o' ans st' AR IH Hn F
                  | st LB b pf o o' ans st' AR IH Hin Hs Hc F]; intros U.
  - split; [reflexivity| repeat split].
  - exfalso. destruct (c_brk (ctx st)) eqn:B.
    + destruct (IH eq_refl) as [_ MF].
      destruct (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_u st n B MF)) F) as [H1 _].
      cbn [fst snd] in H1. exact (H1 ltac:(discriminate) U).
    + assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_full st n T)) F U).
    + assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_full st n T)) F U).
  - destruct (c_brk (ctx st)) eqn:B.
    + destruct (IH eq_refl) as [-> MF]. split; [reflexivity|].
      destruct (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_u st n B MF)) F) as [_ H2]. exact (H2 U).
    + exfalso. assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_full st n T)) F U).
    + exfalso. assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_malloc_full st n T)) F U).
  - destruct (c_brk (ctx st)) eqn:B.
    + destruct (IH eq_refl) as [-> _]. destruct Hin.
    + exfalso. assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_free_full st (Some pf) T)) F U).
    + exfalso. assert (T : mtried st) by (unfold mtried; rewrite B; discriminate).
      exact (follow_stall _ _ _ _ (stall_mrun o _ _ (st_free_full st (Some pf) T)) F U).
Qed.

Lemma cmalloc_some_tried_of_areach resv st LB n :
  AREACH_from resv st LB -> stall (fun r : mstate * option cptr => snd r <> None -> mtried (fst r)) (cmalloc (strip st) n).
Proof. intros AR. apply cmalloc_some_tried. intros U. exact (proj2 (areach_untried resv st LB AR U)). Qed.
End AREA.

 
Lemma implM_etall {A} segs (c : Monad.M PState A) (st : PState) (Q : A -> PState -> machine_state -> Prop) ms
  (P : A * PState -> Prop) :
  implM segs c st Q ms -> etall P (c st) -> implM segs c st (fun r st' ms' => Q r st' ms' /\ P (r, st')) ms.
Proof.
  intros H HT. unfold implM in *. eapply impl_mono; [eapply impl_tall; [exact H| exact HT]|].
  intros [|[a s']] ms' [HQ HP]; cbn in *; [exact I| split; [exact HQ| exact HP]].
Qed.

Section RAWU. Context {rc : runConstT}.
Lemma raw_malloc_some_tried resv st LB n (s : PState) :
  AREACH_from resv st LB -> strip st = ps_m s ->
  etall (fun p : option bptr * PState => fst p <> None -> rtried (snd p)) (raw_malloc n s).
Proof.
  intros AR E. unfold raw_malloc, mbind, mget. cbv beta. rewrite ebind_ret_ok. cbn [fst snd].
  apply etall_ebind. eapply etall_mono.
  { apply membed_etall. rewrite <- E. apply (cmalloc_some_tried_of_areach resv st LB n AR). }
  intros [[st' p] s1] T1 NN. apply T1. destruct p; [discriminate| exfalso; apply NN; reflexivity].
Qed.
End RAWU.

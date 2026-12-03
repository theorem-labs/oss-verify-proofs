(* pc-inflate (MokTopA, the inflate groups' CAPS discharges, DEV           ; on MokLogicA r6 / MokCapsA r2): what a
   zliftD replay does to MokCapsA.capsp, for the logs the zmodel's run lemmas describe. These are the capsp halves of
          's H_init / H_put / H_reset2 / H_setdict and pc-inflate's H_hm / H_icopy / H_putc / H_binit / H_bend:
   - GRANT ([caps_grant]): a chronological log of fresh grants (ArmPendP.chrono, at the state's tick counter, within
     the r5 headroom) puts its ids among the PENDING ones;
   - FREE ([caps_free1]): a free of one pending id takes it out;
   - BALANCED ([caps_balanced]): a balanced log (ZLiftFacts.logT's lt_bal, stated over side 1's pointers) leaves the
     blocks as they were at side 2's pointers too ([balanced_A], by renaming pointers through an injection);
   - arm 24's TRANSIENT pair ([caps_transient]) is GRANT then FREE.
   All by MokCapsA.ZLIFT_ok. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 InflateHead InfBack.
Import -(notations) ZIface InflateState Inflate InflateApi2 InflateHead InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DState. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokCapsA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (DState.dstate aptr DslZlib.zt DslZlib.zobj).

(* ================================================================================================================= *)
(** ** The two copies of the log counters agree *)
(* ================================================================================================================= *)
Lemma nZA_eq : forall l, MokLogicA.nZA l = ZLiftFacts.nZA l.
Proof. induction l as [|[b r|t|b] l IH]; cbn; [reflexivity| rewrite IH; reflexivity| exact IH| exact IH]. Qed.
Lemma za_ids_eq : forall l, MokCapsA.za_ids l = ArmPendP.za_ids l.
Proof. induction l as [|[b r|t|b] l IH]; cbn; [reflexivity| rewrite IH; reflexivity| exact IH| exact IH]. Qed.

(* ================================================================================================================= *)
(** ** GRANT: a chronological log of fresh grants *)
(* ================================================================================================================= *)
(** a chrono log's grants: library-sized, at the ticks t + i .. t + i + length - 1 (within 2^32) *)
Lemma chrono_zlift : forall es i t, ArmPendP.chrono i t es -> 0 <= t -> t + Z.of_nat i + Z.of_nat (length es) < 2^32 ->
  Forall (fun e => match e with
                   | ZHooksD.ZA b req => 1 <= req <= ArmSpec.LIBREQ_MAX
                                         /\ t + Z.of_nat i <= Z.of_N b < t + Z.of_nat i + Z.of_nat (length es)
                   | _ => True end) es.
Proof.
  induction es as [|[b r|tk|b] es IH]; cbn [ArmPendP.chrono length]; intros i t H Ht Hn; try contradiction.
  - constructor.
  - destruct H as (-> & Hr & H). constructor.
    + rewrite ZLiftFacts.ticks_eq by lia. rewrite Z2N.id by lia. split; [exact Hr| lia].
    + specialize (IH (S i) t H Ht ltac:(lia)). eapply Forall_impl; [| exact IH].
      intros [b' r'|tk'|b'] He; try exact I. destruct He as [H1 H2]. split; [exact H1| lia].
Qed.

(** replaying a chrono log pushes its grants, newest first *)
Lemma log_apply_chrono : forall es i t (ps : list aptr) bs, ArmPendP.chrono i t es -> length ps = MokLogicA.nZA es ->
  map fst (MokLogicA.log_apply es ps bs) = rev (MokCapsA.za_ids es) ++ map fst bs.
Proof.
  induction es as [|[b r|tk|b] es IH]; intros i t ps bs H Hl; cbn [ArmPendP.chrono] in H; try contradiction.
  - destruct ps; [reflexivity| discriminate Hl].
  - destruct ps as [|p ps]; [discriminate Hl|]. cbn [MokLogicA.log_apply MokCapsA.za_ids rev].
    destruct H as (_ & _ & H). cbn [MokLogicA.nZA length] in Hl. injection Hl as Hl.
    rewrite (IH (S i) t ps _ H Hl). cbn [map fst]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma caps_grant : forall Xdrv P (d : DS) es ps,
  MokCapsA.capsp Xdrv P d -> ArmPendP.chrono 0 (DState.d_alloc_n d) es ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + Z.of_nat (length es) < 2^32 ->
  length ps = MokLogicA.nZA es ->
  MokCapsA.capsp Xdrv (P ++ MokCapsA.za_ids es)
    (DState.sd_alloc_n (DState.sd_blocks d (MokLogicA.log_apply es ps (DState.d_blocks d)))
       (DState.d_alloc_n d + Z.of_nat (length es))).
Proof.
  intros Xdrv P d es ps C Hc H0 Hn Hl.
  apply (MokCapsA.ZLIFT_ok Xdrv P (P ++ MokCapsA.za_ids es) d es ps _ C Hl).
  - pose proof (chrono_zlift es 0 _ Hc H0 ltac:(cbn [Z.of_nat]; lia)) as F.
    eapply Forall_impl; [| exact F]. intros [b r|tk|b] He; try exact I. destruct He as [H1 H2]. cbn [Z.of_nat] in H2.
    split; [exact H1| lia].
  - rewrite za_ids_eq. exact (proj2 (ArmPendP.chrono_ids es 0 _ Hc H0 ltac:(cbn [Z.of_nat]; lia))).
  - lia.
  - rewrite (log_apply_chrono es 0 _ ps _ Hc Hl).
    eapply Permutation_trans; [apply Permutation_app_head, (MokCapsA.cp_slots _ _ _ C)|].
    eapply Permutation_trans; [apply Permutation_app_comm|]. rewrite <- app_assoc.
    apply Permutation_app_head, Permutation_app_head. apply Permutation_sym, Permutation_rev.
Qed.

(* ================================================================================================================= *)
(** ** FREE: a free of one pending id *)
(* ================================================================================================================= *)
Lemma blk_remove_fst : forall b (bs : list (N * (aptr * Z))), In b (map fst bs) ->
  Permutation (map fst bs) (b :: map fst (ZHooksD.blk_remove b bs)).
Proof.
  intros b bs. induction bs as [|[b' pq] bs IH]; intros Hin; cbn in Hin |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|Ne]; [reflexivity|].
  destruct Hin as [E|Hin]; [congruence|]. cbn [map fst].
  eapply Permutation_trans; [apply Permutation_cons, IH; [reflexivity| exact Hin]|]. apply perm_swap.
Qed.

Lemma caps_free1 : forall Xdrv P (d : DS) b t, MokCapsA.capsp Xdrv (P ++ [b]) d -> DState.d_alloc_n d <= t ->
  MokCapsA.capsp Xdrv P
    (DState.sd_alloc_n (DState.sd_blocks d (MokLogicA.log_apply [ZHooksD.ZF b] [] (DState.d_blocks d))) t).
Proof.
  intros Xdrv P d b t C Ht.
  apply (MokCapsA.ZLIFT_ok Xdrv (P ++ [b]) P d [ZHooksD.ZF b] [] t C eq_refl).
  - constructor; [exact I| constructor].
  - constructor.
  - exact Ht.
  - cbn [MokLogicA.log_apply]. pose proof (MokCapsA.cp_slots _ _ _ C) as S.
    assert (Hin : In b (map fst (DState.d_blocks d))).
    { eapply Permutation_in; [apply Permutation_sym, S|]. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
    pose proof (blk_remove_fst b _ Hin) as R.
    apply (Permutation_cons_inv (a := b)).
    eapply Permutation_trans; [apply Permutation_sym, R|].
    eapply Permutation_trans; [exact S|]. rewrite app_assoc. apply Permutation_sym, Permutation_cons_append.
Qed.

(* ================================================================================================================= *)
(** ** BALANCED: side 1's balanced (over bptr) at side 2's pointers *)
(* ================================================================================================================= *)
Section Gen.
  Context {A : Type}.
  Fixpoint rgen (l : list ZHooksD.zev) (ps : list A) (bs : list (N * (A * Z))) : list (N * (A * Z)) :=
    match l with
    | [] => bs
    | ZHooksD.ZA b req :: l' => match ps with p :: ps' => rgen l' ps' ((b, (p, req)) :: bs) | [] => bs end
    | ZHooksD.ZD _ :: l' => rgen l' ps bs
    | ZHooksD.ZF b :: l' => rgen l' ps (ZHooksD.blk_remove b bs)
    end.
End Gen.

Lemma blk_remove_none_gen : forall {A} b (bs : list (N * (A * Z))), ZHooksD.blk_lookup b bs = None -> ZHooksD.blk_remove b bs = bs.
Proof.
  intros A b bs. induction bs as [|[b' pq] bs IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.

Lemma rapply_gen : forall l ps bs, ZLiftFacts.rapply l ps bs = rgen l ps bs.
Proof.
  induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| destruct ps; [reflexivity| apply IH]| apply IH|].
  destruct (ZHooksD.blk_lookup b bs) eqn:E; [apply IH| rewrite (blk_remove_none_gen b bs E); apply IH].
Qed.

Lemma log_apply_gen : forall l (ps : list aptr) bs, MokLogicA.log_apply l ps bs = rgen l ps bs.
Proof. induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| destruct ps; [reflexivity| apply IH]| apply IH| apply IH]. Qed.

(** renaming the pointers commutes with the replay *)
Definition rn {A B} (f : A -> B) (x : N * (A * Z)) : N * (B * Z) := (fst x, (f (fst (snd x)), snd (snd x))).

Lemma blk_remove_rn : forall {A B} (f : A -> B) b bs, ZHooksD.blk_remove b (map (rn f) bs) = map (rn f) (ZHooksD.blk_remove b bs).
Proof.
  intros A B f b bs. induction bs as [|[b' [p n]] bs IH]; cbn; [reflexivity|]. destruct (b' =? b)%N; [reflexivity|].
  cbn. rewrite IH. reflexivity.
Qed.

Lemma rgen_rn : forall {A B} (f : A -> B) l ps bs, rgen l (map f ps) (map (rn f) bs) = map (rn f) (rgen l ps bs).
Proof.
  intros A B f l. induction l as [|[b r|t|b] l IH]; intros ps bs; cbn; [reflexivity| | apply IH|].
  - destruct ps as [|p ps]; [reflexivity|]. cbn. exact (IH ps ((b, (p, r)) :: bs)).
  - rewrite blk_remove_rn. apply IH.
Qed.

Lemma map_rn_inj : forall {A B} (f : A -> B), (forall x y, f x = f y -> x = y) ->
  forall l1 l2, map (rn f) l1 = map (rn f) l2 -> l1 = l2.
Proof.
  intros A B f Hf l1. induction l1 as [|[b1 [p1 n1]] l1 IH]; intros [|[b2 [p2 n2]] l2] E; cbn in E; try discriminate; [reflexivity|].
  injection E as Eb Ep En El. rewrite Eb, (Hf _ _ Ep), En, (IH _ El). reflexivity.
Qed.

(** side 2's pointers into side 1's, injectively *)
Definition a2b (n : aptr) : ProgDeps.bptr := ((0%N, 0), Z.of_N n).
Lemma a2b_inj : forall x y, a2b x = a2b y -> x = y.
Proof. unfold a2b. intros x y E. injection E as E. apply N2Z.inj. exact E. Qed.

Lemma balanced_A : forall l, ZLiftFacts.balanced l ->
  forall (ps : list aptr) bs, (ZLiftFacts.nZA l <= length ps)%nat -> MokLogicA.log_apply (rev l) ps bs = bs.
Proof.
  intros l Hb ps bs Hl. rewrite log_apply_gen. apply (map_rn_inj a2b a2b_inj).
  rewrite <- rgen_rn, <- rapply_gen. apply Hb. rewrite length_map. exact Hl.
Qed.

(** the simpler form: a balanced log leaves d_blocks as it was, so only the tick counter moves up (CAPS_VM) *)
Lemma caps_balanced_vm : forall Xdrv P (d : DS) l ps t,
  MokCapsA.capsp Xdrv P d -> ZLiftFacts.balanced l -> (ZLiftFacts.nZA l <= length ps)%nat -> DState.d_alloc_n d <= t ->
  MokCapsA.capsp Xdrv P (DState.sd_alloc_n (DState.sd_blocks d (MokLogicA.log_apply (rev l) ps (DState.d_blocks d))) t).
Proof.
  intros Xdrv P d l ps t C Hb Hl Ht. rewrite (balanced_A l Hb ps (DState.d_blocks d) Hl).
  apply (MokCapsA.CAPS_VM_ok Xdrv P d); [exact C| destruct d; reflexivity| destruct d; reflexivity| destruct d; reflexivity
                                        | destruct d; reflexivity| destruct d; cbn; exact Ht| destruct d; reflexivity].
Qed.

Lemma caps_balanced : forall Xdrv P (d : DS) l ps t,
  MokCapsA.capsp Xdrv P d -> ZLiftFacts.balanced l -> length ps = MokLogicA.nZA (rev l) ->
  Forall (fun e => match e with
                   | ZHooksD.ZA b req => 1 <= req <= ArmSpec.LIBREQ_MAX /\ DState.d_alloc_n d <= Z.of_N b < t
                   | _ => True end) (rev l) ->
  List.NoDup (MokCapsA.za_ids (rev l)) -> DState.d_alloc_n d <= t ->
  MokCapsA.capsp Xdrv P (DState.sd_alloc_n (DState.sd_blocks d (MokLogicA.log_apply (rev l) ps (DState.d_blocks d))) t).
Proof.
  intros Xdrv P d l ps t C Hb Hl HF HN Ht.
  apply (MokCapsA.ZLIFT_ok Xdrv P P d (rev l) ps t C Hl HF HN Ht).
  rewrite (balanced_A l Hb ps (DState.d_blocks d)); [exact (MokCapsA.cp_slots _ _ _ C)|].
  rewrite Hl, nZA_eq, ZLiftFacts.nZA_rev. lia.
Qed.

(* ================================================================================================================= *)
(** ** Arm 24 (TRANSIENT): inflateBackInit's grant is pending; inflateBackEnd frees it *)
(* ================================================================================================================= *)
(** the state a zliftD leaves (       's kit rplay;        's zl_after) *)
Definition rplay (d : DS) (log : list ZHooksD.zev) (ps : list aptr) (t : Z) : DS :=
  DState.sd_alloc_n (DState.sd_blocks d (MokLogicA.log_apply log ps (DState.d_blocks d))) t.

(** inflateBackInit at a CAPS state within the headroom: a refused stream leaves CAPS (a balanced log), an answered
    one leaves its state block as the one pending id (ZArmsInf5.BIs) *)
Lemma binit_caps : forall Xdrv (d : DS) z wb a g,
  MokCapsA.capsp Xdrv [] d -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 < 2^32 ->
  inflateBackInit_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) z wb false
    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
  match fst (fst a) with
  | None => MokCapsA.capsp Xdrv [] (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  | Some st => MokCapsA.capsp Xdrv [is_self_blk st] (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  end.
Proof.
  intros Xdrv d z wb a g C H0 Hn E ps Hl.
  destruct (ZArmsInf5.inflateBackInit_runN z wb (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d))
    as (a2 & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT HF]|(CH & LEN & TK & HS)].
  - unfold ZArmsInf5.BIf in HF. rewrite HF.
    destruct LT as [_ _ (k & Htk & Hk) _ _ Hbal]. cbn [ZHooksD.zg_tick] in Htk.
    unfold rplay. apply (caps_balanced_vm Xdrv [] d (ZHooksD.zg_log g2) ps _ C Hbal).
    + rewrite Hl, nZA_eq, ZLiftFacts.nZA_rev. lia.
    + rewrite Htk, ZLiftFacts.ticks_eq by lia. lia.
  - destruct HS as (st & Hst & _ & Hids). rewrite Hst.
    unfold rplay. rewrite TK, ZLiftFacts.ticks_eq by lia.
    pose proof (caps_grant Xdrv [] d (rev (ZHooksD.zg_log g2)) ps C CH H0 ltac:(rewrite length_rev; lia) Hl) as G.
    rewrite length_rev in G. cbn [app] in G. rewrite za_ids_eq, <- Hids in G. exact G.
Qed.

(** inflateBackEnd frees exactly the state's block (ZArmsInf5.inflateBackEnd_runF): CAPS again *)
Lemma bend_caps : forall Xdrv (d : DS) s z a g,
  MokCapsA.capsp Xdrv [is_self_blk s] d ->
  inflateBackEnd_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) s z
    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
  MokCapsA.capsp Xdrv [] (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)).
Proof.
  intros Xdrv d s z a g C E ps Hl.
  destruct (ZArmsInf5.inflateBackEnd_runF s z (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d))
    as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & HF).
  rewrite E2 in E. injection E as <- <-. rewrite Hlog, HF in Hl |- *. rewrite Htk.
  cbn [map rev app] in Hl |- *. destruct ps; [| discriminate Hl].
  unfold rplay. apply (caps_free1 Xdrv [] d (is_self_blk s) _ C). lia.
Qed.

(* ================================================================================================================= *)
(** ** ANY allocating entry point with a run lemma (ArmPendP.run_lemmaN): its failure keeps P (a balanced log), its
       success adds its grants to P. One lemma for inflateInit2 (want_inf, arm 14), inflateCopy (arm 23), inflate_hm
       (arm 20), inflateSetDictionary (arm 16), inflateBackInit (arm 24) *)
(* ================================================================================================================= *)
Lemma caps_runN : forall n {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A)
    Rf Rs Xdrv P (d : DS) a g,
  ArmPendP.run_lemmaN n req garb m Rf Rs ->
  MokCapsA.capsp Xdrv P d -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n < 2^32 ->
  m (ZHooksD.hooksD req garb) (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
  (Rf a /\ MokCapsA.capsp Xdrv P (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
  \/ (Rs (DState.d_alloc_n d) a (rev (ZHooksD.zg_log g))
      /\ MokCapsA.capsp Xdrv (P ++ ArmPendP.za_ids (rev (ZHooksD.zg_log g)))
                        (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))).
Proof.
  intros n A req garb m Rf Rs Xdrv P d a g RUN C H0 Hn E ps Hl.
  destruct (RUN (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)) as (a2 & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT HF]|(CH & LEN & TK & HS)].
  - left. split; [exact HF|].
    destruct LT as [_ _ (k & Htk & Hk) _ _ Hbal]. cbn [ZHooksD.zg_tick] in Htk.
    unfold rplay. apply (caps_balanced_vm Xdrv P d (ZHooksD.zg_log g2) ps _ C Hbal).
    + rewrite Hl, nZA_eq, ZLiftFacts.nZA_rev. lia.
    + rewrite Htk, ZLiftFacts.ticks_eq by lia. lia.
  - right. split; [exact HS|].
    unfold rplay. rewrite TK, ZLiftFacts.ticks_eq by lia.
    pose proof (caps_grant Xdrv P d (rev (ZHooksD.zg_log g2)) ps C CH H0 ltac:(rewrite length_rev; lia) Hl) as G.
    rewrite length_rev in G. rewrite za_ids_eq in G. exact G.
Qed.

(** arm 23: inflateCopy at an OI_D stream; an answered copy's blocks are exactly the pending grants (ZArmsInf5.CIs) *)
Lemma copy_caps : forall Xdrv (d : DS) z st a g,
  OIdef.OI_D (DslZlib.ZO_inf z st) ->
  MokCapsA.capsp Xdrv [] d -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 2 < 2^32 ->
  Api14.inflateCopy14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st   (* zlib 1.4 (      ,           ): the 1.4 row *)
    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
  match fst a with
  | None => MokCapsA.capsp Xdrv [] (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  | Some dd => snd a = Z_OK /\ OIdef.OI_D (DslZlib.ZO_inf z dd)
               /\ MokCapsA.capsp Xdrv (LibInvD.inf_blks dd) (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  end.
Proof.
  intros Xdrv d z st a g HOI C H0 Hn E ps Hl.
  destruct (caps_runN 2 _ _ _ _ _ Xdrv [] d a g (ZArmsInf5.inflateCopy_runN z st HOI) C H0 ltac:(lia) E ps Hl)
    as [[HF G]|[HS G]].
  - unfold ZArmsInf5.CIf in HF. rewrite HF. exact G.
  - destruct HS as (dd & Hd & Hrc & Hbl & HO). rewrite Hd. split; [exact Hrc| split; [exact HO|]].
    cbn [app] in G. rewrite <- Hbl in G. exact G.
Qed.

(** want_inf / arm 14 (       's H_init): inflateInit2's answered stream holds exactly the pending grant (ZWantI.RIs) *)
Lemma init2_caps : forall Xdrv (d : DS) zc wb a g,
  MokCapsA.capsp Xdrv [] d -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 < 2^32 ->
  inflateInit2_m ivar_16 (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc wb
    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
  match fst a with
  | None => MokCapsA.capsp Xdrv [] (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  | Some st => zr_rc (snd a) = Z_OK /\ OIdef.OI_D (DslZlib.ZO_inf (zr_strm (snd a)) st)
               /\ MokCapsA.capsp Xdrv (LibInvD.inf_blks st) (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
  end.
Proof.
  intros Xdrv d zc wb a g C H0 Hn E ps Hl.
  destruct (caps_runN 1 _ _ _ _ _ Xdrv [] d a g (ZWantI.inflateInit2_runN zc wb) C H0 ltac:(lia) E ps Hl)
    as [[HF G]|[HS G]].
  - unfold ZWantI.RIf in HF. rewrite HF. exact G.
  - destruct HS as (st & Hs & Hrc & Hbl & HO). rewrite Hs. split; [exact Hrc| split; [exact HO|]].
    cbn [app] in G. rewrite <- Hbl in G. exact G.
Qed.

(* ================================================================================================================= *)
(** ** Slot writes through SET_LAW: a stream stored back (grown, shrunk or the same), and a fresh stream adopted *)
(* ================================================================================================================= *)
Lemma slot_lt16 : forall Xdrv P (d : DS) slot e,
  MokCapsA.capsp Xdrv P d -> nthN slot (DState.d_h d) h_empty = e -> h_kind e <> 0 -> (N.to_nat slot < 16)%nat.
Proof.
  intros Xdrv P d slot e C Hs Hk. destruct (MokCapsA.cp_h _ _ _ C) as [H16 _].
  destruct (Nat.lt_ge_cases (N.to_nat slot) 16) as [Hlt|Hge]; [exact Hlt|]. exfalso. apply Hk. rewrite <- Hs.
  rewrite KitFacts.nthN_nth, nth_overflow by lia. reflexivity.
Qed.

(** a K_INF slot's stream written back: the new stream's blocks are the old ones plus the pending W (a grant: arms 16
    / 20) or minus (W = []: the same blocks: arms 15 / 19 / 21 / 22) *)
Lemma store_caps : forall Xdrv P W (d : DS) slot z st n z' st' n',
  MokCapsA.capsp Xdrv (P ++ W) d ->
  nthN slot (DState.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf z st); h_n := n |} ->
  Permutation (LibInvD.inf_blks st') (W ++ LibInvD.inf_blks st) -> OIdef.OI_D (DslZlib.ZO_inf z' st') ->
  MokCapsA.capsp Xdrv P
    (DState.sd_h d (set_nthN slot (DState.d_h d) {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf z' st'); h_n := n' |})).
Proof.
  intros Xdrv P W d slot z st n z' st' n' C Hs Hbl HO.
  apply (MokCapsA.SET_ok Xdrv (P ++ W) P d slot _ C).
  - eapply slot_lt16; [exact C| exact Hs| cbv; discriminate].
  - cbv. discriminate.
  - exact HO.
  - intros bs [E|E]; discriminate E.
  - unfold MokCapsA.slotA. rewrite Hs. cbn [h_p LibInvD.obj_blks].
    eapply Permutation_trans; [apply Permutation_app_tail, Hbl|].
    rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_comm|].
    rewrite <- app_assoc. apply Permutation_refl.
Qed.

(** a fresh stream adopts ALL the pending ids into an empty slot (PUT-LIB:        's H_put, pc-inflate's H_putc) *)
Lemma adopt_caps : forall Xdrv P (d : DS) slot z dd n,
  MokCapsA.capsp Xdrv P d -> (N.to_nat slot < 16)%nat -> nthN slot (DState.d_h d) h_empty = h_empty ->
  Permutation (LibInvD.inf_blks dd) P -> OIdef.OI_D (DslZlib.ZO_inf z dd) ->
  MokCapsA.capsp Xdrv []
    (DState.sd_h d (set_nthN slot (DState.d_h d) {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf z dd); h_n := n |})).
Proof.
  intros Xdrv P d slot z dd n C Hlt He Hbl HO.
  apply (MokCapsA.SET_ok Xdrv P [] d slot _ C Hlt).
  - cbv. discriminate.
  - exact HO.
  - intros bs [E|E]; discriminate E.
  - unfold MokCapsA.slotA. rewrite He. cbn [h_p LibInvD.obj_blks app]. rewrite app_nil_r. exact Hbl.
Qed.

(** arm 20: inflate at a slot's gmodeW stream; storing the answer back gives CAPS (       's STORE_OK at the state after
    the call), whether the window was granted (ZArmsInf6 RGROWh) or not (RSAMEh) *)
Lemma hm_store_caps : forall Xdrv (d : DS) slot z st n zc flush hd a g,
  MokCapsA.capsp Xdrv [] d ->
  nthN slot (DState.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf z st); h_n := n |} ->
  ZArmsInf2.gmodeW st -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 < 2^32 ->
  InflateHead.inflate_hm ivar_16 (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc flush hd
    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, g) ->
  forall ps, length ps = MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> forall n',
  MokCapsA.capsp Xdrv []
    (DState.sd_h (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
       (set_nthN slot (DState.d_h (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
          {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf (zr_strm (snd (fst a))) (fst (fst a))); h_n := n' |})).
Proof.
  intros Xdrv d slot z st n zc flush hd a g C Hs HW H0 Hn E ps Hl n'.
  assert (Hs' : nthN slot (DState.d_h (rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) h_empty
                = {| h_kind := K_INF; h_p := Some (DslZlib.ZO_inf z st); h_n := n |}) by (destruct d; exact Hs).
  destruct (caps_runN 1 _ _ _ _ _ Xdrv [] d a g (ZArmsInf6.inflate_hm_runN st zc flush hd HW) C H0 ltac:(lia) E ps Hl)
    as [[HF G]|[HS G]].
  - destruct HF as [Hbl HG]. apply (store_caps Xdrv [] [] _ slot z st n _ _ n'); [rewrite app_nil_r; exact G| exact Hs'| |].
    + rewrite Hbl. reflexivity.
    + exact (HG HW).
  - destruct HS as [Hbl HG].
    apply (store_caps Xdrv [] (ArmPendP.za_ids (rev (ZHooksD.zg_log g))) _ slot z st n _ _ n'); [exact G| exact Hs'| exact Hbl|].
    exact (HG HW).
Qed.

(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_MapCap — the request cap of the angelic plain side (        ,           R6-iv,           ). NEW.

    gap_floor2 (ZL2W/RtPlainAngG) closes at the R6' search top page_round_down (min alloc_top mb) only for a
    count-branch request of at most about 2^30 * 1.25. LB_Embed2 takes its request bound from REQ at LBUDGET2
    (2^33), which is too weak there. This file gives the angelic side its own cap [RCAP3] at every map-creating
    mmap of a malloc call with 1 <= n <= 2^30 (the agrees pair's request cap ZL2/RtPairA.PAIR_NMAX):
    - [QC3] / [mcapL]: the cap at one event, and along a tree at every answer the ledger accepts;
    - [mapcap_stmt]: the composition target (malloc's tree under the allocator invariant), stated as a Prop;
    - the three kinds of map Spec/Malloc makes, one case lemma each:
      1. [case1_big]: the big-block map, n + IB + UNIT (malloc_core);
      2. [case2_group]: the group map, from the class tables (alloc_group);
      3. [case3_meta]: the meta area, 2 << meta_alloc_shift pages (am_after_brk), from SINV.qm_shift with
         AQ.aq_carved. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.KStep Core.Spec.Relim Core.Spec.LB_Logic Core.Spec.LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.MI_Inv
  ubsan_halts.Spec.MI_Kit ubsan_halts.Spec.MI_Cnt Core.Spec.LB_Inv Core.Spec.LB_Sum Core.Spec.LB_Tables
  Core.Spec.LB_Bound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Embed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2 Core.Spec.LBC.LB_Mmc.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** [mmu K t]: LB_Mmc's [mmc] where a munmap resets the count to 0. So on every path of t no map-creating
    mmap follows a munmap. The malloc walk below is LB_Mmc's, word for word up to the names and the one munmap
    of malloc_core (its continuation issues nothing). *)
Definition is_munmap (e : ev) : bool := match e with EMunmap _ _ => true | _ => false end.

Fixpoint mmu {R} (K : Z) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis e k => (if is_mapnf e then 1 <= K else True) /\ forall z, mmu (if is_munmap e then 0 else K - (if is_mapnf e then 1 else 0)) (k z)
  end.

Lemma mmu_mono {R} (t : M R) : forall K K', K <= K' -> mmu K t -> mmu K' t.
Proof.
  induction t as [r|e k IH]; intros K K' HK H; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [destruct (is_mapnf e); lia|].
  intros z. destruct (is_munmap e); [exact (H2 z)|].
  apply (IH z (K - (if is_mapnf e then 1 else 0))); [destruct (is_mapnf e); lia| exact (H2 z)].
Qed.

Lemma mmu_vis0 {R} e (k : Z -> M R) K : is_mapnf e || is_munmap e = false -> (forall z, mmu K (k z)) ->
  mmu K (SVis e k).
Proof.
  intros He Hk. apply orb_false_iff in He as [He1 He2]. cbn. rewrite He1, He2. split; [exact I|].
  intros z. replace (K - 0) with K by lia. apply Hk.
Qed.

Lemma mmu_visU {R} e (k : Z -> M R) K : is_munmap e = true -> (forall z, mmu 0 (k z)) -> mmu K (SVis e k).
Proof.
  intros He Hk. assert (Hm : is_mapnf e = false) by (destruct e; cbn in He |- *; congruence).
  cbn. rewrite Hm, He. split; [exact I| exact Hk].
Qed.

Lemma mmu_vis1 {R} e (k : Z -> M R) K : is_mapnf e = true -> 1 <= K -> (forall z, mmu (K - 1) (k z)) ->
  mmu K (SVis e k).
Proof.
  intros He HK Hk. assert (Hu : is_munmap e = false) by (destruct e; cbn in He |- *; congruence).
  cbn. rewrite He, Hu. split; [exact HK| exact Hk].
Qed.

Lemma mmu_sbind {R S} (t : M R) (f : R -> M S) : forall K K', 0 <= K -> 0 <= K' ->
  mmu K t -> (forall r, mmu K' (f r)) -> (forall r, mmu 0 (f r)) -> mmu (K + K') (sbind t f).
Proof.
  induction t as [r|e k IH]; intros K K' HK HK' Ht Hf H0; cbn [sbind].
  - apply (mmu_mono _ K'); [lia| apply Hf].
  - cbn in Ht. destruct Ht as [H1 H2]. cbn. split; [destruct (is_mapnf e); lia|].
    intros z. destruct (is_munmap e) eqn:Eu.
    + replace 0 with (0 + 0) by lia. apply IH; [lia| lia| exact (H2 z)| exact H0| exact H0].
    + replace (K + K' - (if is_mapnf e then 1 else 0)) with ((K - (if is_mapnf e then 1 else 0)) + K')
        by (destruct (is_mapnf e); lia).
      apply IH; [destruct (is_mapnf e); lia| exact HK'| exact (H2 z)| exact Hf| exact H0].
Qed.

(** A walk over unfolded CPS code: events by mmu_vis0 / mmu_vis1, matches and conditionals by case, leaves by the
    continuation hypotheses up to mmu_mono. *)
Ltac mmu_leaf :=
  first
    [ exact I
    | match goal with H : forall _ _, mmu _ (?k _ _) |- mmu _ (?k _ _) => eapply mmu_mono; [|apply H]; lia end
    | match goal with H : forall _, mmu _ (?k _) |- mmu _ (?k _) => eapply mmu_mono; [|apply H]; lia end
    | match goal with H : mmu _ ?b |- mmu _ ?b => eapply mmu_mono; [|exact H]; lia end ].

Ltac mmu_go :=
  repeat first
    [ progress cbv beta iota zeta
    | match goal with
      | |- mmu _ (SRet _) => exact I
      | |- mmu _ (SVis _ _) =>
          first [ apply mmu_vis0; [reflexivity| intros ?] | apply mmu_vis1; [reflexivity| lia| intros ?] ]
      | |- mmu _ (match ?x with _ => _ end) => destruct x
      end
    | mmu_leaf ].

Section Walk.
Context {R : Type}.

Lemma mmu_guard tag c (k bail : M R) K : mmu K k -> mmu K bail -> mmu K (guard tag c k bail).
Proof. intros Hk Hb. unfold guard. destruct c; [exact Hk|]. apply mmu_vis0; [reflexivity| intros _; exact Hb]. Qed.

Lemma mmu_bad (bail : M R) K : mmu K bail -> mmu K (bad_answer bail).
Proof. intros Hb. unfold bad_answer. apply mmu_vis0; [reflexivity| intros _; exact Hb]. Qed.

Lemma mmu_queue h m st (k : mstate -> M R) bail K :
  (forall st', mmu K (k st')) -> mmu K bail -> mmu K (queue h m st k bail).
Proof.
  intros Hk Hb. unfold queue. apply mmu_guard; [|exact Hb]. apply mmu_guard; [|exact Hb].
  destruct (get_head st h); apply Hk.
Qed.

Lemma mmu_free_meta m st (k : mstate -> M R) bail K :
  (forall st', mmu K (k st')) -> mmu K bail -> mmu K (free_meta m st k bail).
Proof. intros Hk Hb. unfold free_meta. apply mmu_queue; assumption. Qed.

Lemma mmu_activate_group m st (k : mstate -> Z -> M R) bail K :
  (forall st' x, mmu K (k st' x)) -> mmu K bail -> mmu K (activate_group m st k bail).
Proof. intros Hk Hb. unfold activate_group. apply mmu_guard; [apply Hk| exact Hb]. Qed.

Lemma mmu_try_avail sc st (k : mstate -> Z -> M R) bail K :
  (forall st' x, mmu K (k st' x)) -> mmu K bail -> mmu K (try_avail sc st k bail).
Proof.
  intros Hk Hb. unfold try_avail, ta_fin. cbv zeta.
  destruct (active st sc) as [m|]; [|apply Hk].
  destruct (negb (m_avail (get_meta_rec st m) =? 0)); [apply Hk|].
  match goal with |- mmu _ (match ?s with _ => _ end) => destruct s as [[st1 m1]|] end.
  - match goal with |- mmu _ (match ?x with _ => _ end) => destruct x as [[st2 m2] mask2] end.
    match goal with |- mmu _ (match ?x with _ => _ end) => destruct x as [st3 m3] end.
    apply mmu_activate_group; [|exact Hb]. intros st4 mask. apply mmu_guard; [apply Hk| exact Hb].
  - destruct (m_freed (get_meta_rec st m) =? 0); [apply Hk|]. apply mmu_vis0; [reflexivity| intros _; exact Hb].
Qed.

Lemma mmu_am_take st (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu K (am_take st k bail).
Proof. intros Hk Hb. unfold am_take. destruct (c_avail_meta (ctx st)); [apply Hk| apply mmu_vis0; [reflexivity| intros _; exact Hb]]. Qed.

Lemma mmu_am_carve st p (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu K (am_carve st p k bail).
Proof. intros Hk Hb. unfold am_carve. cbv zeta. apply mmu_am_take; assumption. Qed.

Lemma mmu_am_finish st nu (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu K (am_finish st nu k bail).
Proof.
  intros Hk Hb. unfold am_finish.
  destruct (c_avail_meta_areas (ctx st)) as [p|]; [|apply mmu_vis0; [reflexivity| intros _; exact Hb]].
  cbv zeta. destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - apply mmu_vis0; [reflexivity|]. intros r.
    destruct (negb (mprotect_answer_ok r)); [apply mmu_bad; exact Hb|].
    destruct ((r =? 0) || (r =? TWO64 - ENOSYS)); [apply mmu_am_carve; assumption| apply Hk].
  - apply mmu_am_carve; assumption.
Qed.

Lemma mmu_am_after_brk st nu (k : mstate -> optr -> M R) bail K : 0 <= K ->
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu (K + 1) (am_after_brk st nu k bail).
Proof.
  intros HK Hk Hb. unfold am_after_brk.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - apply mmu_vis1; [reflexivity| lia|]. intros r. replace (K + 1 - 1) with K by lia.
    destruct (negb _); [apply mmu_bad; exact Hb|].
    destruct (is_err r); [apply Hk|].
    destruct (new_region RKMeta r _ st) as [st1 rid]. cbv zeta.
    apply mmu_am_finish; assumption.
  - apply (mmu_mono _ K); [lia|]. apply mmu_am_finish; assumption.
Qed.

Lemma mmu_alloc_meta st (k : mstate -> optr -> M R) bail K : 0 <= K ->
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu (K + 1) (alloc_meta st k bail).
Proof.
  intros HK Hk Hb.
  assert (Hk1 : forall st' o, mmu (K + 1) (k st' o)) by (intros; apply (mmu_mono _ K); [lia| apply Hk]).
  assert (Hb1 : mmu (K + 1) bail) by (apply (mmu_mono _ K); [lia| exact Hb]).
  unfold alloc_meta. cbv zeta.
  set (st0 := if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st).
  destruct (c_free_meta_head (ctx st0)); [apply Hk1|].
  destruct (negb (c_avail_meta_count (ctx st0) =? 0)); [apply mmu_am_take; assumption|].
  destruct (_ && _); [|apply mmu_am_after_brk; assumption].
  destruct (c_brk (ctx st0)) as [| |rid off].
  - apply mmu_vis0; [reflexivity|]. intros cur.
    destruct (negb (brk0_answer_ok cur)); [apply mmu_bad; exact Hb1|].
    apply mmu_vis0; [reflexivity|]. intros r.
    destruct (negb (brk_answer_ok cur _ r)); [apply mmu_bad; exact Hb1|].
    destruct (negb (r =? _)); [apply mmu_am_after_brk; assumption|].
    destruct (negb (brk_pages_ok st0 _ _)); [apply mmu_bad; exact Hb1|].
    apply mmu_vis0; [reflexivity|]. intros rg.
    destruct (negb (mmap_fixed_answer_ok _ rg)); [apply mmu_bad; exact Hb1|].
    destruct (new_region RKBrk _ _ st0) as [st1 rid]. apply mmu_am_after_brk; assumption.
  - apply mmu_am_after_brk; assumption.
  - apply mmu_vis0; [reflexivity|]. intros r.
    destruct (negb (brk_answer_ok _ _ r)); [apply mmu_bad; exact Hb1|].
    destruct (negb (r =? _)); [apply mmu_am_after_brk; assumption|].
    destruct (negb (brk_pages_ok st0 _ _)); [apply mmu_bad; exact Hb1|].
    apply mmu_am_after_brk; assumption.
Qed.

Lemma mmu_ag_tail lay st sc m p cnt ai (k : mstate -> optr -> M R) K :
  (forall st' o, mmu K (k st' o)) -> mmu K (ag_tail lay st sc m p cnt ai k).
Proof. intros Hk. unfold ag_tail. cbv zeta. apply Hk. Qed.

Lemma mmu_alloc_group lay (asr : mstate -> Z -> Z -> (mstate -> Z -> M R) -> M R -> M R) c : 0 <= c ->
  (forall K st sc req k bail, 0 <= K -> (forall st' i, mmu K (k st' i)) -> mmu K bail -> mmu (K + c) (asr st sc req k bail)) ->
  forall K st sc req (k : mstate -> optr -> M R) bail, 0 <= K ->
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu (K + 2 + c) (alloc_group R lay asr st sc req k bail).
Proof.
  intros Hc Hasr K st sc req k bail HK Hk Hb.
  assert (Hk1 : forall st' o, mmu (K + 1 + c) (k st' o)) by (intros; apply (mmu_mono _ K); [lia| apply Hk]).
  assert (Hb1 : mmu (K + 1 + c) bail) by (apply (mmu_mono _ K); [lia| exact Hb]).
  unfold alloc_group. cbv zeta.
  replace (K + 2 + c) with ((K + 1 + c) + 1) by lia.
  apply mmu_alloc_meta; [lia| |exact Hb1].
  intros st1 mo. cbv beta. destruct mo as [m|]; [|apply Hk1].
  destruct (PGSZ / 2 <? _).
  - match goal with |- mmu _ (match ?x with _ => _ end) => destruct x as [cnt2 needed2] end.
    apply (mmu_mono _ (K + 1)); [lia|].
    apply mmu_vis1; [reflexivity| lia|]. intros r. replace (K + 1 - 1) with K by lia.
    destruct (negb (mmap_answer_ok _ _ r)); [apply mmu_bad; exact Hb|].
    destruct (is_err r); [apply mmu_free_meta; [intros; apply Hk| exact Hb]|].
    destruct (new_region RKGroup r _ _) as [st2 rid]. apply mmu_ag_tail. exact Hk.
  - apply (mmu_mono _ ((K + 1) + c)); [lia|].
    apply Hasr; [lia| |apply (mmu_mono _ K); [lia| exact Hb]].
    intros st2 idx. apply (mmu_mono _ K); [lia|]. cbv beta.
    destruct (idx <? 0); [apply mmu_free_meta; [intros; apply Hk| exact Hb]|].
    destruct (active st2 _) as [g|]; [|apply mmu_vis0; [reflexivity| intros _; exact Hb]].
    apply mmu_ag_tail. exact Hk.
Qed.

Lemma mmu_alloc_slot lay : forall (fuel : nat) K st sc req (k : mstate -> Z -> M R) bail, 0 <= K ->
  (forall st' i, mmu K (k st' i)) -> mmu K bail -> mmu (K + 2 * Z.of_nat fuel) (alloc_slot lay fuel st sc req k bail).
Proof.
  induction fuel as [|f IH]; intros K st sc req k bail HK Hk Hb; cbn [alloc_slot].
  - apply mmu_vis0; [reflexivity| intros _; apply (mmu_mono _ K); [lia| exact Hb]].
  - rewrite Nat2Z.inj_succ.
    apply mmu_try_avail; [|apply (mmu_mono _ K); [lia| exact Hb]].
    intros st1 first. cbv beta.
    destruct (negb (first =? 0)); [apply (mmu_mono _ K); [lia| apply Hk]|].
    replace (K + 2 * Z.succ (Z.of_nat f)) with (K + 2 + 2 * Z.of_nat f) by lia.
    apply (mmu_alloc_group lay (alloc_slot lay f) (2 * Z.of_nat f)); [lia| | exact HK| |exact Hb].
    + intros K' st' sc' req' k' bail' HK' Hk' Hb'. exact (IH K' st' sc' req' k' bail' HK' Hk' Hb').
    + intros st2 go. cbv beta zeta. destruct go as [g|]; [|apply Hk].
      apply mmu_queue; [intros; apply Hk| exact Hb].
Qed.

End Walk.



Lemma mmu_malloc_small_ctrl {R} lay st n (k : mstate -> option (aptr * Z) -> M R) bail K : 0 <= K ->
  (forall st' o, mmu K (k st' o)) -> mmu K bail -> mmu (K + MMC_MALLOC) (malloc_small_ctrl lay st n k bail).
Proof.
  intros HK Hk Hb. unfold malloc_small_ctrl, MMC_MALLOC. cbv zeta.
  repeat match goal with |- mmu _ (match ?x with _ => _ end) => destruct x end.
  all: first [ (apply (mmu_mono _ K); [lia| apply Hk])
             | (apply mmu_alloc_slot; [exact HK| |exact Hb];
                intros st1 idx; cbv beta; destruct (idx <? 0); [apply Hk|];
                destruct (active st1 _); [apply Hk| apply mmu_vis0; [reflexivity| intros _; exact Hb]]) ].
Qed.

Lemma mmu_malloc_core lay st n : mmu MMC_MALLOC (malloc_core lay st n).
Proof.
  unfold malloc_core. cbv zeta.
  destruct (size_overflows n); [exact I|].
  destruct (MMAP_THRESHOLD <=? n).
  - apply mmu_vis1; [reflexivity| rewrite LB_Mmc.MMC_MALLOC_val; lia|]. intros r.
    destruct (negb _); [apply mmu_bad; exact I|].
    destruct (is_err r); [exact I|].
    destruct (new_region RKGroup r _ st) as [st1 rid].
    apply (mmu_mono _ (0 + 1)); [rewrite LB_Mmc.MMC_MALLOC_val; lia|].
    apply mmu_alloc_meta; [lia| |exact I].
    intros st3 go. cbv beta. destruct go as [g|].
    + exact I.
    + apply mmu_visU; [reflexivity|]. intros ru. destruct (munmap_answer_ok ru); [exact I| apply mmu_bad; exact I].
  - replace MMC_MALLOC with (0 + MMC_MALLOC) by lia.
    apply mmu_malloc_small_ctrl; [lia| intros; exact I| exact I].
Qed.

Lemma mmu_cmalloc cs n : mmu MMC_MALLOC (cmalloc cs n).
Proof.
  unfold cmalloc. replace MMC_MALLOC with (MMC_MALLOC + 0) by lia.
  apply mmu_sbind; [rewrite LB_Mmc.MMC_MALLOC_val; lia| lia| apply mmu_malloc_core| intros [st1 r]; exact I|
                    intros [st1 r]; exact I].
Qed.

(** ** helpers *)
Lemma land_4095 : forall a, 0 <= Z.land a (PGSZ - 1) <= 4095.
Proof.
  intros a. replace (PGSZ - 1) with (Z.ones 12) by reflexivity. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound a (2 ^ 12) ltac:(lia)). lia.
Qed.

Lemma round_up_pg_le : forall x, 0 <= x -> round_up_pg x <= x + 4095.
Proof. intros x Hx. unfold round_up_pg. pose proof (land_4095 (- x)). lia. Qed.

Lemma round_up_pg_ge0 : forall x, 0 <= x -> x <= round_up_pg x.
Proof. intros x Hx. unfold round_up_pg. pose proof (land_4095 (- x)). lia. Qed.

Lemma mmap_len_le : forall l, 0 < l -> mmap_len l <= l + 4095.
Proof. intros l Hl. pose proof (mmap_len_ge l Hl). lia. Qed.

(** ** The cap: 2^30 + 2^28 + 2^25. gap_floor2's count branch closes at the R6' top up to 2^30 + 2^28 + 2^26
    (                             , plain and THP-padded, NMAX2 kept, live bound KLIM2). *)
Definition RCAP3 : Z := 2 ^ 30 + 2 ^ 28 + 2 ^ 25.

Section WithCeiling. Context {CE__ : Ceiling}.

(** the angelic side's premise at a map-creating mmap: the ledger count leaves room AND the request is capped *)
Definition QC3 (L : mled) (e : ev) : Prop :=
  match e with
  | EMmap _ len _ flags => (Z.land flags MAP_FIXED =? 0) = true -> lcnt L + 1 <= NMAX2 /\ mmap_len len <= RCAP3
  | _ => True
  end.

(** QC3 along a compiled tree, at every answer the ledger accepts (the answers membed's angelic path takes) *)
Fixpoint mcapL {R} (L : mled) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis e k => QC3 L e /\ forall z, answer_ok L e z = true -> mcapL (event_post L e z) (k z)
  end.

(** ** gm + BB never falls along a path that has no munmap: a break region exists only from the guard on, and the
    break phases only grow BB. [WFL]: the ledger facts this needs. *)
Definition WFL (L : mled) : Prop :=
  (match ld_brk L with
   | BPUntried => ld_brkreg L = None
   | BPQueried c => ld_brkreg L = None /\ 0 <= c
   | BPGuard c => 0 <= c
   | _ => True
   end) /\ (forall b l, ld_brkreg L = Some (b, l) -> 0 <= b /\ 0 <= l).

Lemma gm_bump a l : fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (map (bump_meta a) l))
  = fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) l).
Proof.
  induction l as [|[[b l0] k] l IH]; cbn [map fold_right]; [reflexivity|].
  rewrite IH. unfold bump_meta. destruct (b + (1 + k) * PGSZ =? a); reflexivity.
Qed.

Lemma WFL_post L e z : WFL L -> event_pre L e -> answer_ok L e z = true -> WFL (event_post L e z).
Proof.
  intros [W1 W2] Hpre Hans. assert (W : WFL L) by (split; assumption).
  destruct e as [req|a len prot flags|a len|a len prot|p ca h|u]; cbn [event_post].
  - destruct (req =? 0) eqn:E0.
    + apply Z.eqb_eq in E0. subst req. unfold answer_ok in Hans. cbn [Z.eqb] in Hans.
      unfold brk0_answer_ok in Hans. apply andb_prop in Hans as [Hans _]. apply andb_prop in Hans as [Hz _].
      apply Z.ltb_lt in Hz. unfold WFL, set_brkph. cbn [ld_brk ld_brkreg]. split; [| exact W2].
      cbn [event_pre] in Hpre. destruct Hpre as [[_ Hph]|[(cur & Hph & Er)|(b & l & Hph & Hreg & Er)]].
      * rewrite Hph in W1. split; [exact W1| lia].
      * rewrite Hph in W1. split; [exact (proj1 W1)| lia].
      * exfalso. destruct (W2 b l Hreg). unfold PGSZ in Er. lia.
    + destruct (z =? req).
      * destruct (ld_brk L) as [|cur|c| |] eqn:Hb.
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr; [discriminate W1| exact W].
        -- unfold WFL, set_brkph. cbn [ld_brk ld_brkreg]. split; [exact (proj2 W1)| exact W2].
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr.
           ++ unfold WFL, set_brkreg. cbn [ld_brk ld_brkreg]. rewrite Hb. split; [exact W1|].
              intros b' l' E. injection E as <- <-. destruct (W2 b l eq_refl). unfold PGSZ. lia.
           ++ exact W.
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr.
           ++ unfold WFL, set_brkreg. cbn [ld_brk ld_brkreg]. rewrite Hb. split; [exact I|].
              intros b' l' E. injection E as <- <-. destruct (W2 b l eq_refl). unfold PGSZ. lia.
           ++ exact W.
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr.
           ++ unfold WFL, set_brkreg. cbn [ld_brk ld_brkreg]. rewrite Hb. split; [exact I|].
              intros b' l' E. injection E as <- <-. destruct (W2 b l eq_refl). unfold PGSZ. lia.
           ++ exact W.
      * unfold WFL, set_brkph. cbn [ld_brk ld_brkreg]. split; [exact I| exact W2].
  - destruct (Z.land flags MAP_FIXED =? 0) eqn:Ef.
    + destruct (is_err z); [split; assumption|].
      destruct (prot =? PROT_NONE); unfold WFL, set_metas, set_groups; cbn [ld_brk ld_brkreg]; split; assumption.
    + unfold WFL, set_brkph, set_brkreg. cbn [ld_brk ld_brkreg]. split; [exact I|].
      intros b' l' E. injection E as <- <-.
      cbn [event_pre] in Hpre. destruct Hpre as [(_ & _ & Hf & _)|(cur & Hph & Ea & _ & _ & Hf)].
      * subst flags. vm_compute in Ef. discriminate Ef.
      * rewrite Hph in W1. subst a. pose proof (round_up_pg_ge0 cur W1). unfold PGSZ. lia.
  - unfold WFL, set_groups. cbn [ld_brk ld_brkreg]. split; assumption.
  - destruct (_ || _); [unfold WFL, set_metas; cbn [ld_brk ld_brkreg]; split; assumption| split; assumption].
  - split; assumption.
  - split; assumption.
Qed.

Lemma gmBB_post L e z : WFL L -> event_pre L e -> is_munmap e = false ->
  gm L + BB L <= gm (event_post L e z) + BB (event_post L e z).
Proof.
  intros [W1 W2] Hpre Hu.
  destruct e as [req|a len prot flags|a len|a len prot|p ca h|u]; cbn [event_post].
  - cbn [event_pre] in Hpre.
    assert (NG : forall c, ld_brk L <> BPGuard c).
    { intros c E. destruct Hpre as [[_ H]|[(cur & H & _)|(b & l & H & _)]]; congruence. }
    destruct (req =? 0).
    + unfold gm, BB, set_brkph. cbn [ld_groups ld_metas ld_brk ld_brkreg].
      destruct (ld_brk L) eqn:Hb; [lia| lia| destruct (NG cur eq_refl)| lia| lia].
    + destruct (z =? req).
      * destruct (ld_brk L) as [|cur|c| |] eqn:Hb.
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr; [discriminate W1| lia].
        -- unfold gm, BB, set_brkph. cbn [ld_groups ld_metas ld_brk ld_brkreg]. rewrite Hb, (proj1 W1). unfold PGSZ. lia.
        -- destruct (NG c eq_refl).
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr; [| lia].
           unfold gm, BB, set_brkreg. cbn [ld_groups ld_metas ld_brk ld_brkreg]. rewrite Hb, Hr. unfold PGSZ. lia.
        -- destruct (ld_brkreg L) as [[b l]|] eqn:Hr; [| lia].
           unfold gm, BB, set_brkreg. cbn [ld_groups ld_metas ld_brk ld_brkreg]. rewrite Hb, Hr. unfold PGSZ. lia.
      * unfold gm, BB, set_brkph. cbn [ld_groups ld_metas ld_brk ld_brkreg].
        destruct (ld_brk L) eqn:Hb; [lia| lia| destruct (NG cur eq_refl)| lia| lia].
  - destruct (Z.land flags MAP_FIXED =? 0) eqn:Ef.
    + cbn [event_pre] in Hpre. destruct Hpre as [(_ & _ & _ & _ & Hlen)|(cur & _ & _ & _ & _ & Hf)].
      * pose proof (mmap_len_ge len ltac:(lia)) as Hm.
        destruct (is_err z); [lia|]. destruct (prot =? PROT_NONE).
        -- unfold gm, BB, set_metas. cbn [ld_groups ld_metas ld_brk ld_brkreg map fold_right snd fst]. lia.
        -- unfold gm, BB, set_groups. cbn [ld_groups ld_metas ld_brk ld_brkreg map fold_right snd fst]. lia.
      * subst flags. vm_compute in Ef. discriminate Ef.
    + cbn [event_pre] in Hpre. destruct Hpre as [(_ & _ & Hf & _)|(cur & Hph & _ & _ & _ & _)].
      * subst flags. vm_compute in Ef. discriminate Ef.
      * unfold gm, BB, set_brkph, set_brkreg. cbn [ld_groups ld_metas ld_brk ld_brkreg]. rewrite Hph. lia.
  - discriminate Hu.
  - destruct (_ || _); [| lia].
    unfold gm, BB, set_metas. cbn [ld_groups ld_metas ld_brk ld_brkreg]. rewrite gm_bump. lia.
  - lia.
  - lia.
Qed.

(** ** the combination: a live qtree at budget B, the mmu walk, WFL and a floor [base] for gm + BB while maps may
    still come give QC3 at every event, once B - base <= RCAP3 *)
Lemma mcap_of_qtree {R} B base : forall (t : M R) L Post K,
  qtree B L t Post -> mmu K t -> 0 <= K -> lcnt L + K <= NMAX2 -> WFL L ->
  (0 < K -> base <= gm L + BB L) -> B - base <= RCAP3 -> mcapL L t.
Proof.
  induction t as [r|e k IH]; intros L Post K HQ HM HK HC W HB HR; cbn [mcapL]; [exact I|].
  cbn [qtree] in HQ. destruct HQ as (Hpre & [HB0 HREQ] & Hk).
  cbn [mmu] in HM. destruct HM as [HM1 HM2].
  split.
  - destruct e as [req|a len prot flags|a len|a len prot|p ca h|u]; cbn [QC3]; try exact I. intros Ef.
    cbn [is_mapnf] in HM1. rewrite Ef in HM1. split; [lia|].
    cbn [REQ] in HREQ. rewrite Ef in HREQ. destruct HREQ as [Hs|Hs]; [unfold SMALLREQ, RCAP3 in *; lia|].
    specialize (HB ltac:(lia)). lia.
  - intros z Hz.
    assert (Hmu : is_munmap e = true -> is_mapnf e = false) by (destruct e; cbn; congruence).
    apply (IH z (event_post L e z) Post (if is_munmap e then 0 else K - (if is_mapnf e then 1 else 0))).
    + exact (Hk z Hz).
    + exact (HM2 z).
    + destruct (is_munmap e); [lia|]. destruct (is_mapnf e); lia.
    + pose proof (lcnt_post_le L e z) as Hl. destruct (is_munmap e) eqn:Eu.
      * rewrite (Hmu eq_refl) in Hl. lia.
      * destruct (is_mapnf e); lia.
    + exact (WFL_post L e z W Hpre Hz).
    + intros HK'. destruct (is_munmap e) eqn:Eu; [lia|].
      pose proof (gmBB_post L e z W Hpre Eu) as Hg.
      assert (HK0 : 0 < K) by (destruct (is_mapnf e); lia). specialize (HB HK0). lia.
    + exact HR.
Qed.

(** ** the floor: under the allocator invariant, the live big blocks' reserve     is at most the ledger's group
    bytes (each big block sits in its own class-63 group, whose map is its     term; SINV.qb_cls, g_top) *)
Lemma nodup_map_inj {A B} (f : A -> B) : forall l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; [reflexivity| | |exact (IH x y ND' Hx Hy E)].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
Qed.

Section LOW.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SI : SINV X st BL.
Let IR := proj1 INV.
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Definition c63 (m : aptr) : Z := if m_sizeclass (MR st m) =? 63 then m_maplen (MR st m) * 4096 else 0.

Lemma R63_le_c63 : R63 BL <= zsum (map c63 (map fst (gmetas st))).
Proof.
  unfold R63. rewrite <- (zsum_map_filter isbig (fun k => round_up_pg (bsize k + IB + UNIT))).
  pose proof (proj1 (NoDup_ListNoDup _) (is_nodup _ _ _ IS)) as NDs.
  set (h := fun k : blk => match s_slots st !! bslot k with Some (m, _) => m | None => (0%N, 0) end).
  assert (HK : forall k, In k BL -> isbig k = true -> exists b, In (h k, b) (gmetas st)
            /\ m_sizeclass (MR st (h k)) = 63 /\ m_maplen (MR st (h k)) * 4096 = round_up_pg (bsize k + IB + UNIT)
            /\ bslot k = slot_start' (MR st (h k)) 0).
  { intros k Hk Hbig. destruct (qb_cls _ _ _ SI k Hk) as (m & i & Hs & C48 & C63).
    unfold h. rewrite Hs.
    destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b [ai Hg]] & Hi & Es).
    assert (Hin : In (m, b) (gmetas st)) by (apply (proj2 (gmetas_in _ m b)); exists ai; exact Hg).
    destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & [Hc|(Hc & Hl & _)]).
    - exfalso. unfold isbig in Hbig. apply Z.leb_le in Hbig. destruct (C48 ltac:(lia)) as [Hlt _]. lia.
    - exists b. split; [exact Hin|]. split; [exact Hc|]. split; [exact (proj2 (C63 Hc))|]. rewrite Es. f_equal. lia. }
  apply (zsum_inj_le (fun x y : aptr => decide (x = y)) _ _ h).
  - apply List.NoDup_filter. exact (NoDup_map_inv _ _ NDs).
  - intros k Hk. apply filter_In in Hk as [Hk Hbig]. destruct (HK k Hk Hbig) as (b & Hin & Hc & Hl & _).
    split; [apply in_map_iff; exists (h k, b); split; [reflexivity| exact Hin]|].
    unfold c63. rewrite Hc. cbn. lia.
  - intros x y Hx Hy E. apply filter_In in Hx as [Hx Bx]. apply filter_In in Hy as [Hy By].
    destruct (HK x Hx Bx) as (_ & _ & _ & _ & Sx). destruct (HK y Hy By) as (_ & _ & _ & _ & Sy).
    apply (nodup_map_inj bslot BL x y NDs Hx Hy). rewrite Sx, Sy, E. reflexivity.
  - intros m Hm. apply in_map_iff in Hm as ([m' b] & <- & Hin). cbn [fst].
    destruct (gfacts X st L BL LS INV m' b Hin) as (_ & Hl & _). unfold c63. destruct (_ =? 63); lia.
Qed.

Lemma c63_le_group_bytes : zsum (map c63 (map fst (gmetas st))) <= group_bytes st.
Proof.
  rewrite map_map. unfold c63.
  rewrite <- (zsum_map_filter (fun mb : aptr * aptr => m_sizeclass (MR st (fst mb)) =? 63)
                (fun mb : aptr * aptr => m_maplen (MR st (fst mb)) * 4096)).
  set (g := fun rid : N => match s_regions st !! rid with
                           | Some r => match r_kind r with RKGroup => round_up_pg (r_len r) | _ => 0 end
                           | None => 0 end).
  assert (EG : group_bytes st = zsum (map g (map fst (map_to_list (s_regions st))))).
  { unfold group_bytes, regions_l. rewrite map_map. apply zsum_map_ext. intros [rid r] Hin. apply mtl_in in Hin.
    unfold g. cbn [fst snd]. rewrite Hin. reflexivity. }
  rewrite EG.
  apply (zsum_inj_le (fun x y : N => decide (x = y)) _ _ (fun mb : aptr * aptr => fst (snd mb))).
  - apply List.NoDup_filter. apply gmetas_nodup.
  - intros [m b] Hin. apply filter_In in Hin as [Hin Hc]. cbn [fst snd] in *. apply Z.eqb_eq in Hc.
    destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & [Hc'|(_ & _ & Hml)]); [lia|].
    destruct (gmetas_ok X st L BL LS INV m b Hin) as (ai & Hg & G).
    destruct (g_top _ _ _ _ _ _ G Hml) as (_ & r & Hr & K & E & _).
    split; [apply in_map_iff; exists (fst b, r); split; [reflexivity| apply mtl_in; exact Hr]|].
    unfold g. rewrite Hr, K. lia.
  - intros [m1 b1] [m2 b2] H1 H2 E. cbn [fst snd] in E.
    apply filter_In in H1 as [H1 C1]. apply filter_In in H2 as [H2 C2]. cbn [fst] in C1, C2.
    apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
    destruct (gfacts X st L BL LS INV m1 b1 H1) as (_ & _ & [?|(_ & _ & M1)]); [lia|].
    destruct (gfacts X st L BL LS INV m2 b2 H2) as (_ & _ & [?|(_ & _ & M2)]); [lia|].
    destruct (gmetas_ok X st L BL LS INV m1 b1 H1) as (ai1 & Hg1 & G1).
    destruct (gmetas_ok X st L BL LS INV m2 b2 H2) as (ai2 & Hg2 & G2).
    destruct (g_top _ _ _ _ _ _ G1 M1) as (S1 & _). destruct (g_top _ _ _ _ _ _ G2 M2) as (S2 & _).
    assert (Eb : b1 = b2) by (destruct b1, b2; cbn in *; subst; reflexivity). subst b2.
    rewrite Hg1 in Hg2. inversion Hg2. reflexivity.
  - intros rid _. unfold g. destruct (s_regions st !! rid) as [r|] eqn:Hr; [| lia].
    pose proof (ir_shape _ _ _ IR _ _ Hr) as (_ & _ & L0 & _).
    destruct (r_kind r); try lia. pose proof (round_up_pg_ge0 (r_len r) ltac:(lia)). lia.
Qed.

Lemma group_bytes_le_gm : group_bytes st <= gm L.
Proof.
  unfold gm.
  change (fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L)))
    with (zsum (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L))).
  change (fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L)))
    with (zsum (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L))).
  assert (E1 : zsum (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L)) = group_bytes st).
  { rewrite (zsum_map_perm _ _ _ (ir_groups _ _ _ IR)). rewrite map_map. unfold group_bytes, msum, regions_l.
    rewrite zsum_map_filter. apply zsum_map_ext. intros [rid r] _. cbn. destruct (r_kind r); try reflexivity.
    unfold mmap_len. rewrite round_up_pg_eq. reflexivity. }
  assert (E2 : 0 <= zsum (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L))).
  { rewrite (zsum_map_perm _ _ _ (ir_metas _ _ _ IR)). rewrite map_map. apply zsum_map_nonneg.
    intros [rid r] Hin. apply filter_In in Hin as [Hin _]. apply mtl_in in Hin. cbn [fst snd].
    pose proof (ir_shape _ _ _ IR _ _ Hin) as (_ & _ & L0 & _). pose proof (mmap_len_ge (r_len r) L0). lia. }
  lia.
Qed.

Theorem R63_le_gm : R63 BL <= gm L.
Proof. pose proof R63_le_c63. pose proof c63_le_group_bytes. pose proof group_bytes_le_gm. lia. Qed.

End LOW.

End WithCeiling.

(** ** case 1: the big-block map (malloc_core: needed = n + IB + UNIT) *)
Lemma case1_big : forall n, 0 <= n <= 2 ^ 30 -> mmap_len (n + IB + UNIT) <= RCAP3.
Proof.
  intros n Hn. pose proof (mmap_len_le (n + IB + UNIT) ltac:(unfold IB, UNIT; lia)).
  unfold RCAP3, IB, UNIT in *. lia.
Qed.

(** ** case 2: the group map (alloc_group): needed = round_up_pg (size * cnt + UNIT) with size = UNIT * size_class sc,
    or the one-slot form round_up_pg (req + IB + UNIT). The class tables bound size_class by 8191 and every count
    alloc_group can pick by 32 (small_cnt by 31, med_cnt by 32; halving only lowers; the fix-ups give 2, 3 or 5). *)
Lemma size_class_le : forall i, 0 <= size_class i <= 8191.
Proof.
  intros i. unfold size_class.
  assert (H : Forall (fun z => 0 <= z <= 8191) size_classes) by (repeat constructor; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length size_classes)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

Lemma small_cnt_le : forall sc i, 0 <= small_cnt sc i <= 31.
Proof.
  intros sc i. unfold small_cnt.
  assert (H : Forall (fun row => Forall (fun z => 0 <= z <= 31) row) small_cnt_tab) by (repeat constructor; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat sc) (length small_cnt_tab)) as [Hl|Hl].
  - rewrite Forall_forall in H. specialize (H _ (nth_In _ [] Hl)).
    destruct (Nat.lt_ge_cases (Z.to_nat i) (length (nth (Z.to_nat sc) small_cnt_tab []))) as [Hm|Hm].
    + rewrite Forall_forall in H. apply H. apply nth_In. exact Hm.
    + rewrite nth_overflow by exact Hm. lia.
  - rewrite (nth_overflow small_cnt_tab [] Hl). destruct (Z.to_nat i); cbn; lia.
Qed.

Lemma med_cnt_le : forall i, 0 <= med_cnt i <= 32.
Proof.
  intros i. unfold med_cnt.
  assert (H : Forall (fun z => 0 <= z <= 32) med_cnt_tab) by (repeat constructor; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length med_cnt_tab)) as [Hl|Hl].
  - rewrite Forall_forall in H. apply H. apply nth_In. exact Hl.
  - rewrite nth_overflow by exact Hl. lia.
Qed.

Lemma small_cnt_pick_le : forall sc u, 0 <= small_cnt_pick sc u <= 31.
Proof.
  intros sc u. unfold small_cnt_pick.
  destruct (negb _); [apply small_cnt_le|]. destruct (negb _); apply small_cnt_le.
Qed.

Lemma halve_even_le : forall f c u, 0 <= c -> 0 <= halve_even f c u <= c.
Proof.
  induction f as [|f IH]; intros c u Hc; cbn [halve_even]; [lia|].
  destruct (Z.even c && (u <? 4 * c)); [| lia].
  pose proof (Z.shiftr_nonneg c 1) as S1. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_le_upper_bound c (2 ^ 1) c ltac:(lia) ltac:(nia)).
  specialize (IH (c / 2 ^ 1) u ltac:(apply Z.div_pos; lia)). lia.
Qed.

Lemma halve_big_le : forall f c s, 0 <= c -> 0 <= halve_big f c s <= c.
Proof.
  induction f as [|f IH]; intros c s Hc; cbn [halve_big]; [lia|].
  destruct (_ <=? s * c); [| lia].
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_le_upper_bound c (2 ^ 1) c ltac:(lia) ltac:(nia)).
  specialize (IH (c / 2 ^ 1) s ltac:(apply Z.div_pos; lia)). lia.
Qed.

(** every first count alloc_group can pick (Spec/Malloc alloc_group, the [cnt] before the fix-ups) *)
Lemma group_cnt0_le : forall sc u, 0 <= (if sc <? 9 then small_cnt_pick sc u
    else halve_big 8%nat (halve_even 8%nat (med_cnt (Z.land sc 3)) u) (UNIT * size_class sc)) <= 32.
Proof.
  intros sc u. destruct (sc <? 9).
  - pose proof (small_cnt_pick_le sc u). lia.
  - pose proof (med_cnt_le (Z.land sc 3)) as M.
    pose proof (halve_even_le 8 (med_cnt (Z.land sc 3)) u ltac:(lia)) as E.
    pose proof (halve_big_le 8 (halve_even 8 (med_cnt (Z.land sc 3)) u) (UNIT * size_class sc) ltac:(lia)). lia.
Qed.

Lemma case2_group : forall sc cnt req, 0 <= cnt <= 32 -> 0 <= req <= 2 ^ 29 ->
  mmap_len (round_up_pg (UNIT * size_class sc * cnt + UNIT)) <= RCAP3
  /\ mmap_len (round_up_pg (req + IB + UNIT)) <= RCAP3.
Proof.
  intros sc cnt req Hc Hr. pose proof (size_class_le sc) as Hs.
  assert (Hp : 0 <= UNIT * size_class sc * cnt <= UNIT * 8191 * 32).
  { unfold UNIT. split; [nia|]. apply Z.mul_le_mono_nonneg; lia. }
  split.
  - pose proof (round_up_pg_ge0 (UNIT * size_class sc * cnt + UNIT) ltac:(unfold UNIT in *; lia)).
    pose proof (round_up_pg_le (UNIT * size_class sc * cnt + UNIT) ltac:(unfold UNIT in *; lia)).
    pose proof (mmap_len_le (round_up_pg (UNIT * size_class sc * cnt + UNIT)) ltac:(unfold UNIT in *; lia)).
    unfold RCAP3, UNIT in *. lia.
  - pose proof (round_up_pg_ge0 (req + IB + UNIT) ltac:(unfold IB, UNIT; lia)).
    pose proof (round_up_pg_le (req + IB + UNIT) ltac:(unfold IB, UNIT; lia)).
    pose proof (mmap_len_le (round_up_pg (req + IB + UNIT)) ltac:(unfold IB, UNIT in *; lia)).
    unfold RCAP3, IB, UNIT in *. lia.
Qed.

(** ** case 3: the meta area (am_after_brk: (2 << c_meta_alloc_shift) pages), from the allocator invariant:
    SINV.qm_shift (101 * (2^shift - 1) <= 2 * ncarved + 101) and AQ.aq_carved (ncarved <= NCAP P), with room for
    one more carved meta (alloc_meta's ROOM premise) and NCAP P <= 2^14 (the heap instance: NG PQ2 + 200 <= 2^14). *)
Lemma case3_meta_Z : forall sh nc ncap, (1 <= sh -> 101 * (2 ^ sh - 1) <= 2 * nc + 101) -> 0 <= nc ->
  nc <= ncap -> ncap <= 2 ^ 14 -> mmap_len (Z.shiftl 2 sh * PGSZ) <= RCAP3.
Proof.
  intros sh nc ncap Hq Hn H1 H2.
  destruct (Z.lt_ge_cases sh 1) as [Hs|Hs].
  - assert (E : Z.shiftl 2 sh <= 2).
    { destruct (Z.lt_ge_cases sh 0) as [Hn0|Hn0].
      - rewrite Z.shiftl_div_pow2 by lia. apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
        pose proof (Z.pow_pos_nonneg 2 (- sh) ltac:(lia) ltac:(lia)). nia.
      - replace sh with 0 by lia. reflexivity. }
    assert (E0 : 0 <= Z.shiftl 2 sh) by (apply Z.shiftl_nonneg; lia).
    destruct (Z.eq_dec (Z.shiftl 2 sh) 0) as [Z0|Z0].
    + rewrite Z0. vm_compute. intros Hc. discriminate Hc.
    + pose proof (mmap_len_le (Z.shiftl 2 sh * PGSZ) ltac:(unfold PGSZ; lia)). unfold RCAP3, PGSZ in *. lia.
  - specialize (Hq Hs). rewrite Z.shiftl_mul_pow2 by lia.
    assert (Hp : 2 ^ sh <= 400) by lia.
    pose proof (Z.pow_pos_nonneg 2 sh ltac:(lia) ltac:(lia)).
    pose proof (mmap_len_le (2 * 2 ^ sh * PGSZ) ltac:(unfold PGSZ; lia)). unfold RCAP3, PGSZ in *. lia.
Qed.

Lemma case3_meta : forall X st BL P, SINV X st BL -> AQ st BL P -> NCAP P <= 2 ^ 14 ->
  mmap_len (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ) <= RCAP3.
Proof.
  intros X st BL P SI HAQ HN. unfold ctx.
  exact (case3_meta_Z _ (ncarved st) (NCAP P) (qm_shift _ _ _ SI) (zlen_nonneg _) (aq_carved _ _ _ HAQ) HN).
Qed.

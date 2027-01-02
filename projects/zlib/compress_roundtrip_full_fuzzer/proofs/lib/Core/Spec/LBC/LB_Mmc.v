(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Mmc — how many map-creating mmaps a malloc or free call can issue on one path (pc-inflate,
                ;           s1). NEW.

    [mmc K t]: every path of t has at most K events that are mmaps without MAP_FIXED. Structural only: no
    invariant, no bytes. The CPS functions of Spec/Malloc are walked one by one with their continuations' bounds:
    - alloc_meta issues at most one (the meta area), alloc_group at most two plus its slot allocator's, alloc_slot
      at most 2 * fuel, so cmalloc issues at most [MMC_MALLOC] = 2 * FUEL = 128;
    - cfree issues none.
    [qtree2_of_mmc]: live's qtree plus mmc K, with lcnt L + K <= NMAX2, gives qtree2. Only a map-creating mmap
    raises lcnt, and by at most one ([lcnt_post_le]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.KStep Core.Spec.LB_Logic Core.Spec.LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Embed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition is_mapnf (e : ev) : bool :=
  match e with EMmap _ _ _ flags => Z.land flags MAP_FIXED =? 0 | _ => false end.

Fixpoint mmc {R} (K : Z) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis e k => (if is_mapnf e then 1 <= K else True) /\ forall z, mmc (K - (if is_mapnf e then 1 else 0)) (k z)
  end.

Lemma mmc_mono {R} (t : M R) : forall K K', K <= K' -> mmc K t -> mmc K' t.
Proof.
  induction t as [r|e k IH]; intros K K' HK H; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [destruct (is_mapnf e); lia|].
  intros z. apply (IH z (K - (if is_mapnf e then 1 else 0))); [destruct (is_mapnf e); lia| exact (H2 z)].
Qed.

Lemma mmc_vis0 {R} e (k : Z -> M R) K : is_mapnf e = false -> (forall z, mmc K (k z)) -> mmc K (SVis e k).
Proof. intros He Hk. cbn. rewrite He. split; [exact I|]. intros z. replace (K - 0) with K by lia. apply Hk. Qed.

Lemma mmc_vis1 {R} e (k : Z -> M R) K : is_mapnf e = true -> 1 <= K -> (forall z, mmc (K - 1) (k z)) -> mmc K (SVis e k).
Proof. intros He HK Hk. cbn. rewrite He. split; [exact HK| exact Hk]. Qed.

Lemma mmc_sbind {R S} (t : M R) (f : R -> M S) : forall K K', 0 <= K -> 0 <= K' ->
  mmc K t -> (forall r, mmc K' (f r)) -> mmc (K + K') (sbind t f).
Proof.
  induction t as [r|e k IH]; intros K K' HK HK' Ht Hf; cbn [sbind].
  - apply (mmc_mono _ K'); [lia| apply Hf].
  - cbn in Ht. destruct Ht as [H1 H2]. cbn. split; [destruct (is_mapnf e); lia|].
    intros z. replace (K + K' - (if is_mapnf e then 1 else 0)) with ((K - (if is_mapnf e then 1 else 0)) + K')
      by (destruct (is_mapnf e); lia).
    apply IH; [destruct (is_mapnf e); lia| exact HK'| exact (H2 z)| exact Hf].
Qed.

(** A walk over unfolded CPS code: events by mmc_vis0 / mmc_vis1, matches and conditionals by case, leaves by the
    continuation hypotheses up to mmc_mono. *)
Ltac mmc_leaf :=
  first
    [ exact I
    | match goal with H : forall _ _, mmc _ (?k _ _) |- mmc _ (?k _ _) => eapply mmc_mono; [|apply H]; lia end
    | match goal with H : forall _, mmc _ (?k _) |- mmc _ (?k _) => eapply mmc_mono; [|apply H]; lia end
    | match goal with H : mmc _ ?b |- mmc _ ?b => eapply mmc_mono; [|exact H]; lia end ].

Ltac mmc_go :=
  repeat first
    [ progress cbv beta iota zeta
    | match goal with
      | |- mmc _ (SRet _) => exact I
      | |- mmc _ (SVis _ _) =>
          first [ apply mmc_vis0; [reflexivity| intros ?] | apply mmc_vis1; [reflexivity| lia| intros ?] ]
      | |- mmc _ (match ?x with _ => _ end) => destruct x
      end
    | mmc_leaf ].

Section Walk.
Context {R : Type}.

Lemma mmc_guard tag c (k bail : M R) K : mmc K k -> mmc K bail -> mmc K (guard tag c k bail).
Proof. intros Hk Hb. unfold guard. destruct c; [exact Hk|]. apply mmc_vis0; [reflexivity| intros _; exact Hb]. Qed.

Lemma mmc_bad (bail : M R) K : mmc K bail -> mmc K (bad_answer bail).
Proof. intros Hb. unfold bad_answer. apply mmc_vis0; [reflexivity| intros _; exact Hb]. Qed.

Lemma mmc_queue h m st (k : mstate -> M R) bail K :
  (forall st', mmc K (k st')) -> mmc K bail -> mmc K (queue h m st k bail).
Proof.
  intros Hk Hb. unfold queue. apply mmc_guard; [|exact Hb]. apply mmc_guard; [|exact Hb].
  destruct (get_head st h); apply Hk.
Qed.

Lemma mmc_free_meta m st (k : mstate -> M R) bail K :
  (forall st', mmc K (k st')) -> mmc K bail -> mmc K (free_meta m st k bail).
Proof. intros Hk Hb. unfold free_meta. apply mmc_queue; assumption. Qed.

Lemma mmc_activate_group m st (k : mstate -> Z -> M R) bail K :
  (forall st' x, mmc K (k st' x)) -> mmc K bail -> mmc K (activate_group m st k bail).
Proof. intros Hk Hb. unfold activate_group. apply mmc_guard; [apply Hk| exact Hb]. Qed.

Lemma mmc_try_avail sc st (k : mstate -> Z -> M R) bail K :
  (forall st' x, mmc K (k st' x)) -> mmc K bail -> mmc K (try_avail sc st k bail).
Proof.
  intros Hk Hb. unfold try_avail, ta_fin. cbv zeta.
  destruct (active st sc) as [m|]; [|apply Hk].
  destruct (negb (m_avail (get_meta_rec st m) =? 0)); [apply Hk|].
  match goal with |- mmc _ (match ?s with _ => _ end) => destruct s as [[st1 m1]|] end.
  - match goal with |- mmc _ (match ?x with _ => _ end) => destruct x as [[st2 m2] mask2] end.
    match goal with |- mmc _ (match ?x with _ => _ end) => destruct x as [st3 m3] end.
    apply mmc_activate_group; [|exact Hb]. intros st4 mask. apply mmc_guard; [apply Hk| exact Hb].
  - destruct (m_freed (get_meta_rec st m) =? 0); [apply Hk|]. apply mmc_vis0; [reflexivity| intros _; exact Hb].
Qed.

Lemma mmc_am_take st (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc K (am_take st k bail).
Proof. intros Hk Hb. unfold am_take. destruct (c_avail_meta (ctx st)); [apply Hk| apply mmc_vis0; [reflexivity| intros _; exact Hb]]. Qed.

Lemma mmc_am_carve st p (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc K (am_carve st p k bail).
Proof. intros Hk Hb. unfold am_carve. cbv zeta. apply mmc_am_take; assumption. Qed.

Lemma mmc_am_finish st nu (k : mstate -> optr -> M R) bail K :
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc K (am_finish st nu k bail).
Proof.
  intros Hk Hb. unfold am_finish.
  destruct (c_avail_meta_areas (ctx st)) as [p|]; [|apply mmc_vis0; [reflexivity| intros _; exact Hb]].
  cbv zeta. destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - apply mmc_vis0; [reflexivity|]. intros r.
    destruct (negb (mprotect_answer_ok r)); [apply mmc_bad; exact Hb|].
    destruct ((r =? 0) || (r =? TWO64 - ENOSYS)); [apply mmc_am_carve; assumption| apply Hk].
  - apply mmc_am_carve; assumption.
Qed.

Lemma mmc_am_after_brk st nu (k : mstate -> optr -> M R) bail K : 0 <= K ->
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc (K + 1) (am_after_brk st nu k bail).
Proof.
  intros HK Hk Hb. unfold am_after_brk.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - apply mmc_vis1; [reflexivity| lia|]. intros r. replace (K + 1 - 1) with K by lia.
    destruct (negb _); [apply mmc_bad; exact Hb|].
    destruct (is_err r); [apply Hk|].
    destruct (new_region RKMeta r _ st) as [st1 rid]. cbv zeta.
    apply mmc_am_finish; assumption.
  - apply (mmc_mono _ K); [lia|]. apply mmc_am_finish; assumption.
Qed.

Lemma mmc_alloc_meta st (k : mstate -> optr -> M R) bail K : 0 <= K ->
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc (K + 1) (alloc_meta st k bail).
Proof.
  intros HK Hk Hb.
  assert (Hk1 : forall st' o, mmc (K + 1) (k st' o)) by (intros; apply (mmc_mono _ K); [lia| apply Hk]).
  assert (Hb1 : mmc (K + 1) bail) by (apply (mmc_mono _ K); [lia| exact Hb]).
  unfold alloc_meta. cbv zeta.
  set (st0 := if c_init_done (ctx st) =? 0 then upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st else st).
  destruct (c_free_meta_head (ctx st0)); [apply Hk1|].
  destruct (negb (c_avail_meta_count (ctx st0) =? 0)); [apply mmc_am_take; assumption|].
  destruct (_ && _); [|apply mmc_am_after_brk; assumption].
  destruct (c_brk (ctx st0)) as [| |rid off].
  - apply mmc_vis0; [reflexivity|]. intros cur.
    destruct (negb (brk0_answer_ok cur)); [apply mmc_bad; exact Hb1|].
    apply mmc_vis0; [reflexivity|]. intros r.
    destruct (negb (brk_answer_ok cur _ r)); [apply mmc_bad; exact Hb1|].
    destruct (negb (r =? _)); [apply mmc_am_after_brk; assumption|].
    destruct (negb (brk_pages_ok st0 _ _)); [apply mmc_bad; exact Hb1|].
    apply mmc_vis0; [reflexivity|]. intros rg.
    destruct (negb (mmap_fixed_answer_ok _ rg)); [apply mmc_bad; exact Hb1|].
    destruct (new_region RKBrk _ _ st0) as [st1 rid]. apply mmc_am_after_brk; assumption.
  - apply mmc_am_after_brk; assumption.
  - apply mmc_vis0; [reflexivity|]. intros r.
    destruct (negb (brk_answer_ok _ _ r)); [apply mmc_bad; exact Hb1|].
    destruct (negb (r =? _)); [apply mmc_am_after_brk; assumption|].
    destruct (negb (brk_pages_ok st0 _ _)); [apply mmc_bad; exact Hb1|].
    apply mmc_am_after_brk; assumption.
Qed.

Lemma mmc_ag_tail lay st sc m p cnt ai (k : mstate -> optr -> M R) K :
  (forall st' o, mmc K (k st' o)) -> mmc K (ag_tail lay st sc m p cnt ai k).
Proof. intros Hk. unfold ag_tail. cbv zeta. apply Hk. Qed.

Lemma mmc_alloc_group lay (asr : mstate -> Z -> Z -> (mstate -> Z -> M R) -> M R -> M R) c : 0 <= c ->
  (forall K st sc req k bail, 0 <= K -> (forall st' i, mmc K (k st' i)) -> mmc K bail -> mmc (K + c) (asr st sc req k bail)) ->
  forall K st sc req (k : mstate -> optr -> M R) bail, 0 <= K ->
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc (K + 2 + c) (alloc_group R lay asr st sc req k bail).
Proof.
  intros Hc Hasr K st sc req k bail HK Hk Hb.
  assert (Hk1 : forall st' o, mmc (K + 1 + c) (k st' o)) by (intros; apply (mmc_mono _ K); [lia| apply Hk]).
  assert (Hb1 : mmc (K + 1 + c) bail) by (apply (mmc_mono _ K); [lia| exact Hb]).
  unfold alloc_group. cbv zeta.
  replace (K + 2 + c) with ((K + 1 + c) + 1) by lia.
  apply mmc_alloc_meta; [lia| |exact Hb1].
  intros st1 mo. cbv beta. destruct mo as [m|]; [|apply Hk1].
  destruct (PGSZ / 2 <? _).
  - match goal with |- mmc _ (match ?x with _ => _ end) => destruct x as [cnt2 needed2] end.
    apply (mmc_mono _ (K + 1)); [lia|].
    apply mmc_vis1; [reflexivity| lia|]. intros r. replace (K + 1 - 1) with K by lia.
    destruct (negb (mmap_answer_ok _ _ r)); [apply mmc_bad; exact Hb|].
    destruct (is_err r); [apply mmc_free_meta; [intros; apply Hk| exact Hb]|].
    destruct (new_region RKGroup r _ _) as [st2 rid]. apply mmc_ag_tail. exact Hk.
  - apply (mmc_mono _ ((K + 1) + c)); [lia|].
    apply Hasr; [lia| |apply (mmc_mono _ K); [lia| exact Hb]].
    intros st2 idx. apply (mmc_mono _ K); [lia|]. cbv beta.
    destruct (idx <? 0); [apply mmc_free_meta; [intros; apply Hk| exact Hb]|].
    destruct (active st2 _) as [g|]; [|apply mmc_vis0; [reflexivity| intros _; exact Hb]].
    apply mmc_ag_tail. exact Hk.
Qed.

Lemma mmc_alloc_slot lay : forall (fuel : nat) K st sc req (k : mstate -> Z -> M R) bail, 0 <= K ->
  (forall st' i, mmc K (k st' i)) -> mmc K bail -> mmc (K + 2 * Z.of_nat fuel) (alloc_slot lay fuel st sc req k bail).
Proof.
  induction fuel as [|f IH]; intros K st sc req k bail HK Hk Hb; cbn [alloc_slot].
  - apply mmc_vis0; [reflexivity| intros _; apply (mmc_mono _ K); [lia| exact Hb]].
  - rewrite Nat2Z.inj_succ.
    apply mmc_try_avail; [|apply (mmc_mono _ K); [lia| exact Hb]].
    intros st1 first. cbv beta.
    destruct (negb (first =? 0)); [apply (mmc_mono _ K); [lia| apply Hk]|].
    replace (K + 2 * Z.succ (Z.of_nat f)) with (K + 2 + 2 * Z.of_nat f) by lia.
    apply (mmc_alloc_group lay (alloc_slot lay f) (2 * Z.of_nat f)); [lia| | exact HK| |exact Hb].
    + intros K' st' sc' req' k' bail' HK' Hk' Hb'. exact (IH K' st' sc' req' k' bail' HK' Hk' Hb').
    + intros st2 go. cbv beta zeta. destruct go as [g|]; [|apply Hk].
      apply mmc_queue; [intros; apply Hk| exact Hb].
Qed.

End Walk.

Definition MMC_MALLOC : Z := 2 * Z.of_nat FUEL.
Lemma MMC_MALLOC_val : MMC_MALLOC = 128.
Proof. reflexivity. Qed.

Lemma mmc_malloc_small_ctrl {R} lay st n (k : mstate -> option (aptr * Z) -> M R) bail K : 0 <= K ->
  (forall st' o, mmc K (k st' o)) -> mmc K bail -> mmc (K + MMC_MALLOC) (malloc_small_ctrl lay st n k bail).
Proof.
  intros HK Hk Hb. unfold malloc_small_ctrl, MMC_MALLOC. cbv zeta.
  repeat match goal with |- mmc _ (match ?x with _ => _ end) => destruct x end.
  all: first [ (apply (mmc_mono _ K); [lia| apply Hk])
             | (apply mmc_alloc_slot; [exact HK| |exact Hb];
                intros st1 idx; cbv beta; destruct (idx <? 0); [apply Hk|];
                destruct (active st1 _); [apply Hk| apply mmc_vis0; [reflexivity| intros _; exact Hb]]) ].
Qed.

Lemma mmc_malloc_core lay st n : mmc MMC_MALLOC (malloc_core lay st n).
Proof.
  unfold malloc_core. cbv zeta.
  destruct (size_overflows n); [exact I|].
  destruct (MMAP_THRESHOLD <=? n).
  - apply mmc_vis1; [reflexivity| rewrite MMC_MALLOC_val; lia|]. intros r.
    destruct (negb _); [apply mmc_bad; exact I|].
    destruct (is_err r); [exact I|].
    destruct (new_region RKGroup r _ st) as [st1 rid].
    apply (mmc_mono _ (0 + 1)); [rewrite MMC_MALLOC_val; lia|].
    apply mmc_alloc_meta; [lia| |exact I].
    intros st3 go. cbv beta. destruct go as [g|].
    + exact I.
    + apply mmc_vis0; [reflexivity|]. intros ru. destruct (munmap_answer_ok ru); [exact I| apply mmc_bad; exact I].
  - replace MMC_MALLOC with (0 + MMC_MALLOC) by lia.
    apply mmc_malloc_small_ctrl; [lia| intros; exact I| exact I].
Qed.

Lemma mmc_cmalloc cs n : mmc MMC_MALLOC (cmalloc cs n).
Proof.
  unfold cmalloc. replace MMC_MALLOC with (MMC_MALLOC + 0) by lia.
  apply mmc_sbind; [rewrite MMC_MALLOC_val; lia| lia| apply mmc_malloc_core|].
  intros [st1 r]. exact I.
Qed.

(** ** free issues no map-creating mmap *)
Section FreeWalk.
Context {R : Type}.

Lemma mmc_free_group (dec : decoder R) (rec : mstate -> aptr -> Z -> (mstate -> mapinfo -> M R) -> M R -> M R) :
  (forall st p k bail K, (forall m i, mmc K (k m i)) -> mmc K bail -> mmc K (dec st p k bail)) ->
  (forall st m i k bail K, (forall st' mi, mmc K (k st' mi)) -> mmc K bail -> mmc K (rec st m i k bail)) ->
  forall st g k bail K, (forall st' mi, mmc K (k st' mi)) -> mmc K bail -> mmc K (free_group R dec rec st g k bail).
Proof.
  intros Hdec Hrec st g k bail K Hk Hb. unfold free_group. cbv zeta.
  destruct (m_mem (get_meta_rec st g)) as [p|]; [|apply mmc_vis0; [reflexivity| intros _; exact Hb]].
  destruct (negb (m_maplen (get_meta_rec st g) =? 0)).
  - apply mmc_free_meta; [intros; apply Hk| exact Hb].
  - apply Hdec; [|exact Hb]. intros m idx. cbv beta.
    apply Hrec; [|exact Hb]. intros st3 mi. cbv beta.
    apply mmc_free_meta; [intros; apply Hk| exact Hb].
Qed.

Lemma mmc_nontrivial_free (dec : decoder R) :
  (forall st p k bail K, (forall m i, mmc K (k m i)) -> mmc K bail -> mmc K (dec st p k bail)) ->
  forall fuel st g i k bail K, (forall st' mi, mmc K (k st' mi)) -> mmc K bail -> mmc K (nontrivial_free dec fuel st g i k bail).
Proof.
  intros Hdec. induction fuel as [|f IH]; intros st g i k bail K Hk Hb; cbn [nontrivial_free].
  - apply mmc_vis0; [reflexivity| intros _; exact Hb].
  - cbv zeta.
    assert (FG : forall st', mmc K (free_group R dec (nontrivial_free dec f) st' g k bail)).
    { intros st'. apply (mmc_free_group dec (nontrivial_free dec f) Hdec); [| exact Hk| exact Hb].
      intros st1 m1 i1 k1 b1 K1 Hk1 Hb1. exact (IH st1 m1 i1 k1 b1 K1 Hk1 Hb1). }
    destruct (_ && okay_to_free st g).
    + destruct (m_next (get_meta_rec st g)); [|apply FG].
      apply mmc_guard; [|exact Hb].
      repeat match goal with |- mmc _ (match ?x with _ => _ end) => destruct x end;
        first [ apply FG | (apply mmc_activate_group; [intros; cbv beta; apply FG| exact Hb]) ].
    + destruct (_ =? 0).
      * apply mmc_guard; [|exact Hb].
        destruct (negb _); [apply mmc_queue; [intros; apply Hk| exact Hb]| apply Hk].
      * apply Hk.
Qed.

End FreeWalk.

Lemma mmc_dec_slots {R} : forall st p (k : aptr -> Z -> M R) bail K,
  (forall m i, mmc K (k m i)) -> mmc K bail -> mmc K (dec_slots st p k bail).
Proof.
  intros st p k bail K Hk Hb. unfold dec_slots.
  destruct (s_slots st !! p) as [[m idx]|]; [apply Hk| apply mmc_vis0; [reflexivity| intros _; exact Hb]].
Qed.

Lemma mmc_free_tail st g idx : mmc 0 (free_tail dec_slots st g idx).
Proof.
  unfold free_tail. cbv zeta.
  apply mmc_guard; [|exact I].
  destruct (negb (_ || _)); [exact I|].
  apply (mmc_nontrivial_free dec_slots mmc_dec_slots); [|exact I].
  intros st2 mi. cbv beta.
  destruct mi as [[base len]|]; [|exact I].
  destruct (negb (len =? 0)); [|exact I].
  apply mmc_vis0; [reflexivity|]. intros ru. destruct (munmap_answer_ok ru); [exact I| apply mmc_bad; exact I].
Qed.

Lemma mmc_cfree cs p : mmc 0 (cfree cs p).
Proof.
  unfold cfree. destruct p as [s|]; [|exact I].
  destruct (s_slots cs !! s) as [[g idx]|]; [|apply mmc_vis0; [reflexivity| intros _; exact I]].
  replace 0 with (0 + 0) by lia.
  apply mmc_sbind; [lia| lia| apply mmc_free_tail| intros; exact I].
Qed.

(** ** The count along a path *)
Section Count.
Context {CE__ : Ceiling}.

Lemma lcnt_g_remove_le a gs : (length (List.filter gabove (g_remove a gs)) <= length (List.filter gabove gs))%nat.
Proof.
  induction gs as [|g gs IH]; cbn [g_remove]; [lia|].
  destruct (fst g =? a); cbn [List.filter]; destruct (gabove g); cbn [length]; lia.
Qed.

Lemma lcnt_post_le L e z : lcnt (event_post L e z) <= lcnt L + (if is_mapnf e then 1 else 0).
Proof.
  destruct e as [req|a len prot flags|a len|a len prot|? ? ?|?]; cbn [is_mapnf].
  - rewrite lcnt_brk_post. lia.
  - unfold event_post. destruct (Z.land flags MAP_FIXED =? 0).
    + destruct (is_err z); [lia|]. destruct (prot =? PROT_NONE).
      * rewrite lcnt_add_meta. destruct (mabove _); lia.
      * rewrite lcnt_add_group. destruct (gabove _); lia.
    + unfold lcnt. cbn. lia.
  - unfold event_post, lcnt. cbn [ld_groups ld_metas set_groups].
    pose proof (lcnt_g_remove_le a (ld_groups L)). lia.
  - unfold event_post. destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); [rewrite lcnt_bump|]; lia.
  - cbn. lia.
  - cbn. lia.
Qed.

Theorem qtree2_of_mmc {Rr} (t : M Rr) : forall B L Post K,
  qtree B L t Post -> mmc K t -> 0 <= K -> lcnt L + K <= NMAX2 -> qtree2 B L t Post.
Proof.
  induction t as [r|e k IH]; intros B L Post K Hq Hm HK HC; cbn in Hq, Hm |- *; [exact Hq|].
  destruct Hq as (Hpre & HB & Hk). destruct Hm as [Hm1 Hm2].
  split; [exact Hpre|]. split; [exact HB|]. split.
  - destruct e as [| a len prot flags | | | |]; cbn [QB2]; try exact I.
    intros Hf. cbn [is_mapnf] in Hm1. rewrite Hf in Hm1. right. lia.
  - intros z Hz. apply (IH z B (event_post L e z) Post (K - (if is_mapnf e then 1 else 0))).
    + exact (Hk z Hz).
    + exact (Hm2 z).
    + destruct (is_mapnf e); lia.
    + pose proof (lcnt_post_le L e z). destruct (is_mapnf e); lia.
Qed.

End Count.

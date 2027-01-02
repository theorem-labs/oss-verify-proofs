(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtPDM —           (          , lps #2049): the allocator-tree and decoder facts of GzEq/PDMalloc that
    ZL2/RtHeapInst uses, as PDMalloc states and proves them (its text, byte for byte), without PDMalloc's gzio
    imports (GzInst/GzSt, GzProg, GzEq/PDW, PDNodes): those bring GzH/GzioNodesFO / GzioNodesMF, whose
    forced-only file layer is on the old file model and is not part of the round trip. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.MallocCtrl
  ubsan_halts.Spec.Prog.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Fixpoint oktree {R} (t : stree ev Z R) (P : R -> Prop) : Prop :=
  match t with
  | SRet r => P r
  | SVis e k =>
      match e with
      | EUndef _ | EPeek _ _ _ => True
      | EMmap _ _ _ flags =>
          if Z.land flags MAP_FIXED =? 0 then forall z, is_err z = false -> oktree (k z) P
          else forall z, oktree (k z) P
      | EMprotect _ _ _ => oktree (k 0) P
      | _ => forall z, oktree (k z) P
      end
  end.

Lemma oktree_mono : forall {R} (t : stree ev Z R) (P P' : R -> Prop),
  oktree t P -> (forall r, P r -> P' r) -> oktree t P'.
Proof.
  intros R t. induction t as [r|e k IH]; intros P P' H HP; cbn in *; [auto|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; eauto.
  destruct (Z.land flags MAP_FIXED =? 0); intros; eauto.
Qed.

Lemma oktree_sbind : forall {R S} (t : stree ev Z R) (f : R -> stree ev Z S) P,
  oktree t (fun r => oktree (f r) P) -> oktree (sbind t f) P.
Proof.
  intros R S t. induction t as [r|e k IH]; intros f P H; cbn in *; [exact H|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; eauto.
  destruct (Z.land flags MAP_FIXED =? 0); intros; eauto.
Qed.

Lemma oktree_true : forall {R} (t : stree ev Z R), oktree t (fun _ => True).
Proof.
  intros R t. induction t as [r|e k IH]; cbn; [exact I|].
  destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; auto. destruct (Z.land flags MAP_FIXED =? 0); auto.
Qed.

Lemma guard_ok : forall {R} tag c (k bail : Malloc.M R) P, (c = true -> oktree k P) -> oktree (guard tag c k bail) P.
Proof. intros R tag c k bail P H. unfold guard. destruct c; [apply H; reflexivity| exact I]. Qed.

Section Walk.
Context {R : Type}.
Variable P : R -> Prop.

Lemma queue_ok : forall h m st (k : mstate -> Malloc.M R) bail,
  (forall st', oktree (k st') P) -> oktree (queue h m st k bail) P.
Proof.
  intros h m st k bail Hk. unfold queue. apply guard_ok; intros _. apply guard_ok; intros _.
  destruct (get_head st h); apply Hk.
Qed.

Lemma activate_group_ok : forall m st (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' mask, oktree (k st' mask) P) -> oktree (activate_group m st k bail) P.
Proof. intros m st k bail Hk. unfold activate_group. apply guard_ok; intros _. apply Hk. Qed.

Lemma am_take_ok : forall st (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_take st k bail) P.
Proof. intros st k bail Hk. unfold am_take. destruct (c_avail_meta (ctx st)); [apply Hk| exact I]. Qed.

Lemma am_carve_ok : forall st p (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_carve st p k bail) P.
Proof. intros st p k bail Hk. unfold am_carve. apply am_take_ok. exact Hk. Qed.

Lemma am_finish_ok : forall st nu (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_finish st nu k bail) P.
Proof.
  intros st nu k bail Hk. unfold am_finish. destruct (c_avail_meta_areas (ctx st)) as [p|]; [|exact I].
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu).
  - cbn [oktree]. change (mprotect_answer_ok 0) with true. cbn [negb].
    change ((0 =? 0) || (0 =? TWO64 - ENOSYS)) with true. apply am_carve_ok. exact Hk.
  - apply am_carve_ok. exact Hk.
Qed.

Lemma am_after_brk_ok : forall st nu (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (am_after_brk st nu k bail) P.
Proof.
  intros st nu k bail Hk. unfold am_after_brk.
  destruct (c_avail_meta_area_count (ctx st) =? 0).
  - cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. intros z Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [exact I|]. rewrite Hz.
    destruct (new_region RKMeta z _ st). apply am_finish_ok. exact Hk.
  - apply am_finish_ok. exact Hk.
Qed.

Lemma alloc_meta_ok : forall st (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (alloc_meta st k bail) P.
Proof.
  intros st k bail Hk. unfold alloc_meta. cbv zeta.
  set (st1 := if c_init_done (ctx st) =? 0 then _ else st).
  destruct (c_free_meta_head (ctx st1)); [apply Hk|].
  destruct (negb (c_avail_meta_count (ctx st1) =? 0)); [apply am_take_ok; exact Hk|].
  destruct ((c_avail_meta_area_count (ctx st1) =? 0) && _); [|apply am_after_brk_ok; exact Hk].
  destruct (c_brk (ctx st1)) as [| |rid off].
  - cbn [oktree]. intros cur. destruct (negb (brk0_answer_ok cur)); [exact I|].
    cbn [oktree]. intros r. destruct (negb (brk_answer_ok _ _ r)); [exact I|].
    destruct (negb (r =? _)); [apply am_after_brk_ok; exact Hk|].
    destruct (negb (brk_pages_ok _ _ _)); [exact I|].
    cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. intros rg.
    destruct (negb (mmap_fixed_answer_ok _ rg)); [exact I|].
    destruct (new_region RKBrk _ _ st1). apply am_after_brk_ok. exact Hk.
  - apply am_after_brk_ok. exact Hk.
  - cbn [oktree]. intros r. destruct (negb (brk_answer_ok _ _ r)); [exact I|].
    destruct (negb (r =? _)); [apply am_after_brk_ok; exact Hk|].
    destruct (negb (brk_pages_ok _ _ _)); [exact I|]. apply am_after_brk_ok. exact Hk.
Qed.

Ltac okcase :=
  match goal with
  | |- oktree (match ?x with _ => _ end) _ => destruct x
  | |- oktree (if ?x then _ else _) _ => destruct x
  end.

Lemma try_avail_ok : forall sc st (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' first, oktree (k st' first) P) -> oktree (try_avail sc st k bail) P.
Proof.
  intros sc st k bail Hk. unfold try_avail. destruct (active st sc) as [m|]; [|apply Hk]. cbv zeta.
  destruct (negb _); [unfold ta_fin; apply Hk|].
  repeat okcase; try first [ apply Hk | exact I ];
  apply activate_group_ok; intros st4 mask; apply guard_ok; intros _; unfold ta_fin; apply Hk.
Qed.

Section AllocGroup.
Variable lay : layout_hook.
Variable rec : mstate -> Z -> Z -> (mstate -> Z -> Malloc.M R) -> Malloc.M R -> Malloc.M R.
Hypothesis Hrec : forall st sc req k bail,
  (forall st' idx, 0 <= idx -> oktree (k st' idx) P) -> oktree (rec st sc req k bail) P.

Lemma alloc_group_ok : forall st sc req (k : mstate -> optr -> Malloc.M R) bail,
  (forall st' m, oktree (k st' (Some m)) P) -> oktree (alloc_group R lay rec st sc req k bail) P.
Proof.
  intros st sc req k bail Hk. unfold alloc_group. apply alloc_meta_ok. intros st' m. cbv zeta.
  destruct (PGSZ / 2 <? _).
  - match goal with |- oktree (match ?x with _ => _ end) _ => destruct x as [cnt needed] end.
    cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. intros z Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [exact I|]. rewrite Hz.
    match goal with |- oktree (match ?x with _ => _ end) _ => destruct x end.
    unfold ag_tail. apply Hk.
  - apply Hrec. intros st1 idx Hidx. destruct (Z.ltb_spec idx 0); [lia|].
    destruct (active st1 _); [unfold ag_tail; apply Hk| exact I].
Qed.
End AllocGroup.

Lemma alloc_slot_ok : forall lay fuel st sc req (k : mstate -> Z -> Malloc.M R) bail,
  (forall st' idx, 0 <= idx -> oktree (k st' idx) P) -> oktree (alloc_slot lay fuel st sc req k bail) P.
Proof.
  intros lay fuel. induction fuel as [|f IH]; intros st sc req k bail Hk; cbn [alloc_slot]; [exact I|].
  apply try_avail_ok. intros st1 first. destruct (negb (first =? 0)).
  - apply Hk. unfold ctz32. apply Z.log2_nonneg.
  - apply alloc_group_ok; [exact IH|]. intros st2 g. cbv zeta. apply queue_ok. intros st4. apply Hk. lia.
Qed.

Lemma malloc_small_ctrl_ok : forall lay st n (k : mstate -> option (aptr * Z) -> Malloc.M R) bail,
  (forall st' gi, oktree (k st' (Some gi)) P) -> oktree (malloc_small_ctrl lay st n k bail) P.
Proof.
  intros lay st n k bail Hk. unfold malloc_small_ctrl. cbv zeta.
  assert (Hs : forall sc, oktree (alloc_slot lay FUEL st sc n (fun st1 idx =>
              if idx <? 0 then k st1 None else match active st1 sc with Some gp => k st1 (Some (gp, idx))
                                                | None => SVis (EUndef UBadPtr) (fun _ => bail) end) bail) P).
  { intros sc. apply alloc_slot_ok. intros st1 idx Hidx. destruct (Z.ltb_spec idx 0); [lia|].
    destruct (active st1 sc); [apply Hk| exact I]. }
  repeat okcase; first [ apply Hk | apply Hs ].
Qed.

End Walk.

Lemma malloc_core_ok : forall lay st n, size_overflows n = false ->
  oktree (malloc_core lay st n) (fun r => snd r <> None).
Proof.
  intros lay st n Hn. unfold malloc_core. cbv zeta. rewrite Hn. destruct (MMAP_THRESHOLD <=? n).
  - cbn [oktree]. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. intros z Hz.
    destruct (negb (mmap_answer_ok _ _ z)); [exact I|]. rewrite Hz.
    match goal with |- oktree (match ?x with _ => _ end) _ => destruct x end.
    apply alloc_meta_ok. intros st' g. cbn [oktree snd]. discriminate.
  - apply malloc_small_ctrl_ok. intros st' gi. cbn [oktree snd]. discriminate.
Qed.

Lemma cmalloc_ok : forall cs n, size_overflows n = false -> oktree (cmalloc cs n) (fun r => snd r <> None).
Proof.
  intros cs n Hn. unfold cmalloc. apply oktree_sbind. eapply oktree_mono; [apply malloc_core_ok; exact Hn|].
  intros [st1 [[g idx]|]] H; cbn in *; [discriminate| contradiction].
Qed.

Lemma is_err_errno_none : forall w, errno_of w = None -> is_err (bv_unsigned w) = false.
Proof.
  intros w H. unfold errno_of in H. unfold is_err, TWO64.
  destruct (Z.leb_spec0 (2^64 - 4095) (bv_unsigned w)); [discriminate|]. apply Z.ltb_ge. lia.
Qed.

(*           l: PDMalloc's Section PS (GzEq/PDMalloc.v l.209-210) *)
Section PS.
Context {CE__ : Ceiling}.

Lemma dec_mmap_MmOk : forall len avoid rsp x, dec_mmap len avoid rsp = Some (MmOk x) -> x = bv_unsigned (eff_ret rsp).
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap in H.
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|? ?]]; try discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_of r); discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. injection H as <-. reflexivity.
Qed.

Lemma dec_mmap_none_MmOk : forall len avoid rsp x, dec_mmap_none len avoid rsp = Some (MmOk x) -> x = bv_unsigned (eff_ret rsp).
Proof.
  intros len avoid [r ws zs us cs ci] x H. unfold dec_mmap_none in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate].
  destruct us as [|[a n] [|? ?]]; try discriminate; destruct cs; try discriminate; destruct ci; try discriminate.
  - destruct (errno_of r); discriminate.
  - destruct (_ && _ && _); [|discriminate]. injection H as <-. reflexivity.
Qed.

Lemma dec_mmap_MmErr : forall len avoid rsp e, dec_mmap len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros len avoid rsp e H. pose proof (dec_mmap_Some _ _ _ _ H) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

Lemma dec_mmap_none_MmErr : forall len avoid rsp e, dec_mmap_none len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros len avoid rsp e H. pose proof (dec_mmap_none_Some _ _ _ _ H) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

Lemma dec_mprotect_rw_RgErr : forall addr len rsp e, dec_mprotect_rw addr len rsp = Some (RgErr e) -> errno_of (eff_ret rsp) <> None.
Proof.
  intros addr len rsp e H. unfold dec_mprotect_rw in H.
  destruct (dec_mprotect addr len rsp) as [[e'|[|]]|] eqn:E; try discriminate.
  destruct (e' =? ENOSYS); [discriminate|]. injection H as <-.
  pose proof (dec_mprotect_Some _ _ _ _ E) as [-> He]. cbn [eff_ret efferr eff0].
  rewrite errno_of_errno_ret by exact He. discriminate.
Qed.

End PS.

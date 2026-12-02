(* w5b-carry (          ): A/RT_vmgrow.v, from W5A md5                                  *)
(*             ,                    MALLOC (B) of the RT frame (            ), on top of option (A)'s rt_frame.
   The allocation class: a model predicate kept across every step that keeps the RT frame AND only allocates:
   the map list only grows at its head ([vm_alloc]'s first clause; a grant conses its entry, a contained MAP_FIXED
   keeps the list), and no old entry's charge falls (its bytes less the no-access and lazy ranges; a contained MAP_FIXED
   only shrinks those).  Both clauses read nothing a materialization changes.  The V node statements take this class;
   fdfs_only implies it ([fdfs_vmgrow]), so every old caller still discharges it.  The MALLOC twin instantiates the
   contract at [vm_grow mo0] ([vm_grow_from_stable], [vm_grow_from_mat]) and reads the end charge off [eager_grow].
   r2 (            ,           ;                  (a), the MR_clV fit gap): [vm_grow] gains a THIRD conjunct,
   [vm_shkeep]: an allocation-class step adds no shadow map (every shadow map of the new config is an old one) and
   frees no no-access range over a shadow range.  [vm_shadow] is JInstS.shadow_map's body word for word (the two
   ASan shadow windows of W5A/A/Layout), so JInstS.MRS's SH1 / SH2 survive a [vm_grow] step.  The first two
   conjuncts and every lemma about them are unchanged. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Import ListNotations.
Open Scope Z_scope.

(** the charge of one map entry at a model *)
Definition ent_charge (m : Model) (e : word * word) : Z :=
  live_bytes (maps_subtract_all (maps_subtract_all [e] (vm_noaccess (m_vmmaps m))) (m_vm_lazy m)).

(* r2 (                   ): every NEW entry is charged at least its size (so U, the uncharged mapped bytes, cannot
   rise across an allocation step: FREE's class then gives this one) *)
Definition vm_alloc (mo mo' : Model) : Prop :=
  (exists l, vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo)
             /\ forall e, In e l -> bv_unsigned (snd e) <= ent_charge mo' e)
  /\ (forall e, In e (vm_maps (m_vmmaps mo)) -> ent_charge mo e <= ent_charge mo' e).

(* r2: a SHADOW range: positive size, inside one of the two ASan shadow windows (JInstS.shadow_map's body) *)
Definition vm_shadow (e : word * word) : Prop :=
  let a := bv_unsigned (fst e) in let b := a + bv_unsigned (snd e) in
  0 < bv_unsigned (snd e) /\
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_lo <= a
    /\ b <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_hi)
   \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_lo <= a
       /\ b <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_hi)).

(* r2: the shadow keep: (K1) every shadow map of the new config is an old one; (K2) over a shadow range, the new
   no-access ledger is free only where the old one is *)
Definition vm_shkeep (mo mo' : Model) : Prop :=
  (forall e, In e (vm_maps (m_vmmaps mo')) -> vm_shadow e -> In e (vm_maps (m_vmmaps mo)))
  /\ (forall a n : word, vm_shadow (a, n) ->
        region_free (vm_noaccess (m_vmmaps mo')) a n = true -> region_free (vm_noaccess (m_vmmaps mo)) a n = true).

Definition vm_grow (mo mo' : Model) : Prop := rt_frame mo mo' /\ vm_alloc mo mo' /\ vm_shkeep mo mo'.

(* r2: grant_ok's conjunct 4 word for word: a range below the low shadow window or above the high one.  The fixed
   commit's bridge also needs the range's end below 2 ^ 64 (lps's maps_subtract works on words): [vm_outside_b]. *)
Definition vm_outside (b n : Z) : Prop :=
  b + n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_lo
  \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_hi <= b.

Definition vm_outside_b (b n : Z) : Prop := vm_outside b n /\ b + n < 2 ^ 64.

Lemma vm_outside_not_shadow : forall (a n : word), vm_outside (bv_unsigned a) (bv_unsigned n) -> ~ vm_shadow (a, n).
Proof.
  intros a n HO Hs. unfold vm_shadow in Hs. cbv zeta in Hs. cbn [fst snd] in Hs. unfold vm_outside in HO.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_lo,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_hi,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_lo,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_hi in *.
  lia.
Qed.

Lemma vm_shkeep_refl : forall mo, vm_shkeep mo mo.
Proof. intros mo. split; [intros e He _; exact He | intros a n _ H; exact H]. Qed.

Lemma vm_shkeep_trans : forall a b c, vm_shkeep a b -> vm_shkeep b c -> vm_shkeep a c.
Proof.
  intros a b c (S1 & R1) (S2 & R2). split.
  - intros e He Hs. exact (S1 e (S2 e He Hs) Hs).
  - intros x n Hs H. exact (R1 x n Hs (R2 x n Hs H)).
Qed.

(* r2: a step that keeps the map list and the no-access ledger keeps the shadow facts *)
Lemma vm_shkeep_same : forall mo mo', vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo) ->
  vm_noaccess (m_vmmaps mo') = vm_noaccess (m_vmmaps mo) -> vm_shkeep mo mo'.
Proof. intros mo mo' EM EN. split; [intros e He _; rewrite <- EM; exact He | intros a n _ H; rewrite <- EN; exact H]. Qed.

(* r2: a step that conses only non-shadow entries and frees no no-access range over a shadow range *)
Lemma vm_shkeep_cons : forall mo mo' l, vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  (forall e, In e l -> ~ vm_shadow e) ->
  (forall a n : word, vm_shadow (a, n) ->
     region_free (vm_noaccess (m_vmmaps mo')) a n = true -> region_free (vm_noaccess (m_vmmaps mo)) a n = true) ->
  vm_shkeep mo mo'.
Proof.
  intros mo mo' l EL NS R. split; [| exact R].
  intros e He Hs. rewrite EL in He. apply in_app_or in He as [He|He]; [exfalso; exact (NS e He Hs) | exact He].
Qed.

Definition vmgrow_stable (PMc : Model -> Prop) : Prop :=
  forall mo mo', vm_grow mo mo' -> PMc mo -> PMc mo'.

Lemma fdfs_vmgrow : forall PMc, fdfs_only PMc -> vmgrow_stable PMc.
Proof. intros PMc H mo mo' (HF & _) Hp. exact (H mo mo' HF Hp). Qed.

Lemma rt_frame_trans : forall a b c, rt_frame a b -> rt_frame b c -> rt_frame a c.
Proof.
  unfold rt_frame. intros a b c (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12)
    (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  repeat split; congruence.
Qed.

Lemma vm_alloc_trans : forall a b c, vm_alloc a b -> vm_alloc b c -> vm_alloc a c.
Proof.
  intros a b c ((l1 & L1 & N1) & C1) ((l2 & L2 & N2) & C2). split.
  - exists (l2 ++ l1). split; [rewrite L2, L1, app_assoc; reflexivity|].
    intros e He. apply in_app_or in He as [He|He]; [exact (N2 e He)|].
    assert (He' : In e (vm_maps (m_vmmaps b))) by (rewrite L1; apply in_or_app; left; exact He).
    specialize (N1 e He). specialize (C2 e He'). lia.
  - intros e He. specialize (C1 e He). assert (He' : In e (vm_maps (m_vmmaps b))) by (rewrite L1; apply in_or_app; right; exact He).
    specialize (C2 e He'). lia.
Qed.

Lemma vm_grow_trans : forall a b c, vm_grow a b -> vm_grow b c -> vm_grow a c.
Proof.
  intros a b c (F1 & A1 & K1) (F2 & A2 & K2).
  split; [exact (rt_frame_trans a b c F1 F2) | split; [exact (vm_alloc_trans a b c A1 A2) | exact (vm_shkeep_trans a b c K1 K2)]].
Qed.

Lemma vm_grow_from_stable : forall mo0, vmgrow_stable (fun mo => vm_grow mo0 mo).
Proof. intros mo0 mo mo' H2 H1. exact (vm_grow_trans mo0 mo mo' H1 H2). Qed.

Lemma vm_grow_from_mat : forall mo0, mat_stable (fun mo => vm_grow mo0 mo).
Proof. intros mo0 mo mo' Hs H. unfold same_but_materialized in Hs. rewrite Hs. exact H. Qed.

(** ** the end charge *)

Lemma vg_live_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] r IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma vg_sub_app : forall l1 l2 lo hi,
  maps_subtract (l1 ++ l2) lo hi = maps_subtract l1 lo hi ++ maps_subtract l2 lo hi.
Proof.
  induction l1 as [|[a s] r IH]; intros l2 lo hi; cbn [app maps_subtract]; [reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma vg_suball_app : forall cuts l1 l2,
  maps_subtract_all (l1 ++ l2) cuts = maps_subtract_all l1 cuts ++ maps_subtract_all l2 cuts.
Proof.
  induction cuts as [|[c k] rest IH]; intros l1 l2; cbn [maps_subtract_all]; [reflexivity|].
  rewrite vg_sub_app. apply IH.
Qed.

Lemma vg_live_nonneg : forall l, 0 <= live_bytes l.
Proof.
  induction l as [|[a s] r IH]; cbn [live_bytes]; [lia|].
  pose proof (bv_unsigned_in_range _ s). lia.
Qed.

Definition sum_charge (m : Model) (l : list (word * word)) : Z :=
  fold_right (fun e acc => ent_charge m e + acc) 0 l.

(* lia (LiaTuning's) fails on goals carrying the fold's lambda, so the sum lemmas use Z's lemmas directly *)
Lemma sum_charge_app : forall m l1 l2, sum_charge m (l1 ++ l2) = sum_charge m l1 + sum_charge m l2.
Proof.
  intros m l1 l2. unfold sum_charge. induction l1 as [|e r IH]; cbn [app fold_right].
  - symmetry. apply Z.add_0_l.
  - rewrite IH. apply Z.add_assoc.
Qed.

Lemma vg_suball_nil : forall cuts, maps_subtract_all [] cuts = [].
Proof. induction cuts as [|[c k] rest IH]; cbn [maps_subtract_all maps_subtract]; [reflexivity | exact IH]. Qed.

Lemma eager_sum : forall m, eager_used m = sum_charge m (vm_maps (m_vmmaps m)).
Proof.
  intros m. unfold eager_used, vm_backed_maps.
  assert (G : forall l, live_bytes (maps_subtract_all (maps_subtract_all l (vm_noaccess (m_vmmaps m))) (m_vm_lazy m))
                        = sum_charge m l).
  { induction l as [|e r IH].
    - rewrite !vg_suball_nil. reflexivity.
    - replace (e :: r) with ([e] ++ r) by reflexivity. rewrite !vg_suball_app, vg_live_app, IH. reflexivity. }
  apply G.
Qed.

Lemma sum_charge_nonneg : forall m l, 0 <= sum_charge m l.
Proof.
  intros m l. unfold sum_charge. induction l as [|e r IH]; cbn [fold_right].
  - apply Z.le_refl.
  - apply Z.add_nonneg_nonneg; [unfold ent_charge; apply vg_live_nonneg | exact IH].
Qed.

Lemma sum_charge_mono : forall mo mo' l, (forall e, In e l -> ent_charge mo e <= ent_charge mo' e) ->
  sum_charge mo l <= sum_charge mo' l.
Proof.
  intros mo mo' l H. unfold sum_charge. induction l as [|e r IH]; cbn [fold_right].
  - apply Z.le_refl.
  - apply Z.add_le_mono; [exact (H e (or_introl eq_refl)) | apply IH; intros x Hx; exact (H x (or_intror Hx))].
Qed.

Lemma sum_charge_in : forall m l e, In e l -> ent_charge m e <= sum_charge m l.
Proof.
  intros m l e Hin. induction l as [|x r IH]; [destruct Hin|].
  change (sum_charge m (x :: r)) with (ent_charge m x + sum_charge m r).
  pose proof (sum_charge_nonneg m r) as Nr.
  assert (Nx : 0 <= ent_charge m x) by (unfold ent_charge; apply vg_live_nonneg).
  destruct Hin as [<-|Hin].
  - rewrite <- (Z.add_0_r (ent_charge m x)) at 1. apply Z.add_le_mono_l. exact Nr.
  - eapply Z.le_trans; [exact (IH Hin)|]. rewrite <- (Z.add_0_l (sum_charge m r)) at 1.
    apply Z.add_le_mono_r. exact Nx.
Qed.

(** the twin's charge fact: across an allocation-class run, the end charge is the entry charge plus every new entry's
    end charge, at least *)
Lemma eager_grow : forall mo mo' l e, vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  (forall x, In x (vm_maps (m_vmmaps mo)) -> ent_charge mo x <= ent_charge mo' x) -> In e l ->
  eager_used mo + ent_charge mo' e <= eager_used mo'.
Proof.
  intros mo mo' l e L C He. rewrite (eager_sum mo), (eager_sum mo'), L, sum_charge_app.
  rewrite (Z.add_comm (sum_charge mo' l)).
  apply Z.add_le_mono; [exact (sum_charge_mono mo mo' _ C) | exact (sum_charge_in mo' l e He)].
Qed.

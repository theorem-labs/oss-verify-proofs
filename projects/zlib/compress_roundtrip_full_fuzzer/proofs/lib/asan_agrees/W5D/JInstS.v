(** * W5D.JInstS — J's kernel-model relation for the ALLOCATOR J twins, [MRS] (                 s2, route (ii) at
            's MRS, note-mr-alloc-maps       ), and its laws.        ,              NEW (W5D/JInstA's MRJ stays).

    [MRS mm mo]: the model's kernel state [mm] against the config's [mo]:
    - fds 1 and 2 of [mo] are the channels (MRJ's clause);
    - the NON-VM parts are equal (fd tables and pipes, io, fs, proc, limits, time);
    - the VM maps' scalars are equal (reserved, start_brk, brk, limit, mmap_base, init_sp);
    - SUB-MAP: every address in an [mm] map is in one of [mo]'s (the model lacks only maps the machine's allocator
      made: refills, chunk tables).  r1 (             ,             's pilot finding N): NO clause on the no-access
      ranges.  A contained rw MAP_FIXED (lps mmap_fixed_rw_next) subtracts its range from vm_noaccess, and the model
      on the no-refill path keeps it, so "mm's no-access inside mo's" fails after the machine's first refill.  Nothing
      reads it: lps's placement test is region_free over reserved ++ maps, and a range the model keeps no-access is
      only uncharged there, which the charge clause already allows.
      r2 (             ,             's        Z0): the sub-map clause is ENTRY-based, `incl (vm_maps mm) (vm_maps
      mo)`, which implies the address form and also covers zero-size entries (lps iv_overlap counts a zero-size entry
      strictly inside a range as an overlap, so an address clause cannot see it).  The machine keeps entries: a fresh
      grant conses its entry, a contained rw MAP_FIXED keeps vm_maps, and munmap removes an exact entry;
    - NO MORE CHARGED: [vm_charge mm <= vm_charge mo], [vm_charge] being lps's [vm_backing_used] WITHOUT its first-touch
      term (the map charge: backed maps less the lazy ranges).  r3: against [mo]'s charge over mm's OWN entries,
      [charge_on (vm_maps mm) mo] (<= vm_charge mo, charge_on_le), so a machine-only entry made or released keeps it.
      r4 (                   ): REPLACED by [chg_ok mm mo], per entry plus a sub-multiset (see [chg_ok] below); the
      sum form follows ([charge_le]);
    - the model has TOUCHED NOTHING: [m_vm_materialized mm = []].
    So lps's backed total of [mm] is at most [mo]'s ([backing_le]), and the clauses read no part of [mo] that a
    materialization changes: [MRS] is closed under [same_but_materialized] on the right ([MRS_mat]), as JM_evt's MR_mat
    needs.  (r0 of the proposal said "backing used in mm at most mo's", which an sbm of [mo] can break.)

    The laws, by the name their consumers give them:
    - [MRS_mat] (MR_mat: JM_evt, every J walk, unit-d's JLiftIo); [MRS_std] (MR_std), [MRS_chan] (MR_chan);
    - [MRS_fdfs] (unit-d's MR_fdfs), [MRS_wfds] (unit-d's MR_wfds), its        replacements of MR_sbm / MR_fds;
    - [MRS_clear] (the top's MR_fds0): MRS (clear_mat mo) mo when mo's fd table is fds0, [clear_mat] dropping only
      the materialized list, so the top runs J_full at [clear_mat (cfg_model c)];
    - [MRS_init]: at lps's initial model (no page materialized) against itself;
    - [backing_le]: the budget fact a twin's grant reads.

    r6 (                        ,             's        Z0, option (a)): MRS gains Z0 as its LAST conjunct,
    [entries_nonzero (vm_maps (m_vmmaps mm))] (lps State's predicate: the MODEL holds no zero-size map entry; lps's
    maps_subtract_nonzero / maps_subtract_all_nonzero keep it under every cut).  [clear_mat] now also drops mo's
    zero-size entries (W5D/ZmapsA.zmaps), so MRS_clear / MRS_clear_chan witness Z0; and [shadow_map] requires a
    POSITIVE size (            's        erratum, verbatim), so SH1 never asks mm for a zero-size entry. *)

From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ZmapsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
(* kitfix4 alias stage: Module LYT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout expanded *)
Import ListNotations.
Open Scope Z_scope.

(** an address in one of a list's (start, size) ranges *)
Definition rng_in (a : Z) (l : list (word * word)) : Prop :=
  exists b n, In (b, n) l /\ bv_unsigned b <= a < bv_unsigned b + bv_unsigned n.

(** lps's [vm_backing_used] less its first-touch term *)
Definition vm_charge (m : Model) : Z :=
  live_bytes (maps_subtract_all (vm_backed_maps (m_vmmaps m)) (m_vm_lazy m)).

(** the model with its first-touch ledger emptied; r6: and its zero-size map entries dropped (ZmapsA.zmaps) *)
Definition clear_mat (m : Model) : Model := with_vm_backing (m_vm_lazy m) [] (with_vmmaps (zmaps (m_vmmaps m)) m).

(** r3 (             ,             's        FREE finding): [mo]'s map charge counted over the entries of a list [S]
    only (numeric equality of (start, size)).  The machine may make and release entries the model never has (FREE's
    drain of such a chunk, a fake-stack map); counting [mo] only over the model's own entries keeps the clause
    across those, as             's slack form asks, with no ghost notion in MR. *)
Definition ent_eqb (e e' : word * word) : bool :=
  (bv_unsigned (fst e) =? bv_unsigned (fst e')) && (bv_unsigned (snd e) =? bv_unsigned (snd e')).
Definition in_ents (S : list (word * word)) (e : word * word) : bool := existsb (ent_eqb e) S.
Definition charge_on (S : list (word * word)) (m : Model) : Z :=
  live_bytes (maps_subtract_all (maps_subtract_all (List.filter (in_ents S) (vm_maps (m_vmmaps m)))
                                                   (vm_noaccess (m_vmmaps m))) (m_vm_lazy m)).

(** the per-entry structure of lps's subtraction, and the two facts about charge_on that MRS's laws read *)
Lemma ms_app : forall l1 l2 lo hi, maps_subtract (l1 ++ l2) lo hi = maps_subtract l1 lo hi ++ maps_subtract l2 lo hi.
Proof. induction l1 as [|[a s] r IH]; intros l2 lo hi; cbn [app maps_subtract]; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.

Lemma msa_app : forall cuts l1 l2, maps_subtract_all (l1 ++ l2) cuts = maps_subtract_all l1 cuts ++ maps_subtract_all l2 cuts.
Proof. induction cuts as [|[a n] r IH]; intros l1 l2; cbn [maps_subtract_all]; [reflexivity|]. rewrite ms_app. apply IH. Qed.

Lemma live_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] r IH]; intros l2; cbn [app live_bytes]; [lia|]. rewrite IH. lia. Qed.

Lemma live_nonneg : forall l, 0 <= live_bytes l.
Proof. induction l as [|[a s] r IH]; cbn [live_bytes]; [lia|]. pose proof (bv_unsigned_in_range 64 s). lia. Qed.

Lemma charge_filter_le : forall (p : word * word -> bool) l N L,
  live_bytes (maps_subtract_all (maps_subtract_all (List.filter p l) N) L)
  <= live_bytes (maps_subtract_all (maps_subtract_all l N) L).
Proof.
  intros p l N L. induction l as [|e r IH]; cbn [List.filter]; [lia|].
  change (e :: r) with ([e] ++ r). rewrite (msa_app N [e] r), (msa_app L).
  destruct (p e).
  - change (e :: List.filter p r) with ([e] ++ List.filter p r). rewrite (msa_app N [e] (List.filter p r)), (msa_app L), !live_app. lia.
  - rewrite live_app. pose proof (live_nonneg (maps_subtract_all (maps_subtract_all [e] N) L)). lia.
Qed.

Lemma in_ents_self : forall S e, In e S -> in_ents S e = true.
Proof.
  intros S e H. unfold in_ents. apply existsb_exists. exists e. split; [exact H|].
  unfold ent_eqb. rewrite !Z.eqb_refl. reflexivity.
Qed.

(** every entry of S passes S's own test, so restricting S's charge to S is S's whole charge *)
Lemma filter_all_in : forall S l, (forall e, In e l -> In e S) -> List.filter (in_ents S) l = l.
Proof.
  intros S l H. induction l as [|e r IH]; [reflexivity|]. cbn [List.filter].
  rewrite (in_ents_self S e (H e (or_introl eq_refl))). f_equal. apply IH. intros x Hx. exact (H x (or_intror Hx)).
Qed.

Lemma charge_on_self : forall m, charge_on (vm_maps (m_vmmaps m)) m = vm_charge m.
Proof.
  intros m. unfold charge_on, vm_charge, vm_backed_maps. rewrite (filter_all_in _ _ (fun e H => H)). reflexivity.
Qed.

Lemma charge_on_le : forall S m, charge_on S m <= vm_charge m.
Proof. intros S m. unfold charge_on, vm_charge, vm_backed_maps. apply charge_filter_le. Qed.

(** r4 (             ,             's         the sum form is not kept by a mirrored FREE release unless every
    released model chunk is fully charged): the charge clause PER ENTRY, [ent_chg mm e <= ent_chg mo e] for each of
    mm's entries, with the sub-map read as a SUB-MULTISET ([exists rest, Permutation (maps mo) (maps mm ++ rest)]),
    so the sum [vm_charge mm <= vm_charge mo] ([charge_le]) needs no NoDup.  [ent_chg] is W5A RT_vmgrow's
    [ent_charge], by conversion.  Kept by a release of the same exact entry on both sides, a grant consed on both, a
    machine-only step (only [rest] and mo's charges move, and an entry's machine charge does not fall), and a
    materialization (nothing read changes). *)
Definition ent_chg (m : Model) (e : word * word) : Z :=
  live_bytes (maps_subtract_all (maps_subtract_all [e] (vm_noaccess (m_vmmaps m))) (m_vm_lazy m)).
Definition sum_chg (m : Model) (l : list (word * word)) : Z := fold_right (fun e acc => ent_chg m e + acc) 0 l.

Lemma sum_chg_app : forall m l1 l2, sum_chg m (l1 ++ l2) = sum_chg m l1 + sum_chg m l2.
Proof. intros m l1 l2. induction l1 as [|e r IH]; cbn [app fold_right sum_chg] in *; unfold sum_chg in *; cbn [fold_right]; lia. Qed.

Lemma msa_nil : forall cuts, maps_subtract_all [] cuts = [].
Proof. induction cuts as [|[c k] rest IH]; cbn [maps_subtract_all maps_subtract]; [reflexivity | exact IH]. Qed.

Lemma chg_list : forall m l,
  live_bytes (maps_subtract_all (maps_subtract_all l (vm_noaccess (m_vmmaps m))) (m_vm_lazy m)) = sum_chg m l.
Proof.
  intros m l. induction l as [|e r IH].
  - rewrite !msa_nil. reflexivity.
  - change (e :: r) with ([e] ++ r). rewrite (msa_app _ [e] r), (msa_app _ _ (maps_subtract_all r _)), live_app, IH.
    reflexivity.
Qed.

Lemma vm_charge_sum : forall m, vm_charge m = sum_chg m (vm_maps (m_vmmaps m)).
Proof. intros m. unfold vm_charge, vm_backed_maps. apply chg_list. Qed.

Lemma ent_chg_nonneg : forall m e, 0 <= ent_chg m e.
Proof. intros m e. apply live_nonneg. Qed.

Lemma sum_chg_nonneg : forall m l, 0 <= sum_chg m l.
Proof. intros m l. induction l as [|e r IH]; unfold sum_chg in *; cbn [fold_right]; [lia|]. pose proof (ent_chg_nonneg m e). lia. Qed.

Lemma sum_chg_perm : forall m l1 l2, Permutation l1 l2 -> sum_chg m l1 = sum_chg m l2.
Proof. intros m l1 l2 H. induction H; unfold sum_chg in *; cbn [fold_right] in *; lia. Qed.

Lemma sum_chg_le_pt : forall m1 m2 l, (forall e, In e l -> ent_chg m1 e <= ent_chg m2 e) -> sum_chg m1 l <= sum_chg m2 l.
Proof.
  intros m1 m2 l H. induction l as [|e r IH]; unfold sum_chg in *; cbn [fold_right]; [lia|].
  pose proof (H e (or_introl eq_refl)). assert (IH' := IH (fun x Hx => H x (or_intror Hx))). lia.
Qed.

(** r4b (                   ): the sub-multiset is over the POSITIVE entries only ([pos_ent] is W5A RT_state's
    [vpos], by conversion), the entries ARTM_A ties to rt_maps Σ; a zero-size entry carries no charge
    ([ent_chg_zero]), so the sum is the sum over the positive entries ([sum_chg_pos]) *)
Definition pos_ent (e : word * word) : bool := Z.ltb 0 (bv_unsigned (snd e)).

Definition zero_ents (l : list (word * word)) : Prop := Forall (fun e => bv_unsigned (snd e) = 0) l.

Lemma bv64_0 : bv_unsigned (Z_to_bv 64 0) = 0.
Proof. reflexivity. Qed.

Lemma zero_iv_subtract : forall a sz lo hi, bv_unsigned sz = 0 -> zero_ents (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi H. unfold iv_subtract. rewrite H.
  destruct (bv_unsigned a <? lo) eqn:E1; destruct (hi <? bv_unsigned a + 0) eqn:E2; cbn [app]; unfold zero_ents;
    repeat constructor; cbn [snd]; try (apply Z.ltb_lt in E1); try (apply Z.ltb_lt in E2).
  all: first [ rewrite (Z.min_l 0 (lo - bv_unsigned a)) by lia; reflexivity
             | rewrite (Z.max_l (bv_unsigned a) hi) by lia; rewrite Z.add_0_r, Z.sub_diag; reflexivity ].
Qed.

Lemma zero_maps_subtract : forall l lo hi, zero_ents l -> zero_ents (maps_subtract l lo hi).
Proof.
  induction l as [|[a s] r IH]; intros lo hi H; cbn [maps_subtract]; [constructor|].
  inversion H as [|x y Hs Hr]; subst. unfold zero_ents. apply Forall_app. split.
  - exact (zero_iv_subtract a s lo hi Hs).
  - exact (IH lo hi Hr).
Qed.

Lemma zero_msa : forall cuts l, zero_ents l -> zero_ents (maps_subtract_all l cuts).
Proof. induction cuts as [|[a n] rest IH]; intros l H; cbn [maps_subtract_all]; [exact H|]. apply IH. now apply zero_maps_subtract. Qed.

Lemma live_zero : forall l, zero_ents l -> live_bytes l = 0.
Proof. induction l as [|[a s] r IH]; intros H; cbn [live_bytes]; [reflexivity|]. inversion H; subst. rewrite IH by assumption. cbn [snd] in *. lia. Qed.

Lemma ent_chg_zero : forall m e, bv_unsigned (snd e) = 0 -> ent_chg m e = 0.
Proof.
  intros m e H. unfold ent_chg. apply live_zero. apply zero_msa. apply zero_msa. unfold zero_ents. constructor; [exact H| constructor].
Qed.

Lemma sum_chg_pos : forall m l, sum_chg m l = sum_chg m (List.filter pos_ent l).
Proof.
  intros m l. induction l as [|e r IH]; [reflexivity|]. cbn [List.filter]. unfold sum_chg in *. cbn [fold_right].
  destruct (pos_ent e) eqn:E; cbn [fold_right]; [lia|].
  unfold pos_ent in E. apply Z.ltb_ge in E. pose proof (bv_unsigned_in_range 64 (snd e)) as R.
  rewrite (ent_chg_zero m e ltac:(lia)). lia.
Qed.

(** the r4 charge clause *)
Definition chg_ok (mm mo : Model) : Prop :=
  (forall e, In e (vm_maps (m_vmmaps mm)) -> ent_chg mm e <= ent_chg mo e)
  /\ (exists rest, Permutation (List.filter pos_ent (vm_maps (m_vmmaps mo)))
                               (List.filter pos_ent (vm_maps (m_vmmaps mm)) ++ rest)).

Lemma chg_ok_self : forall m, chg_ok m m.
Proof. intros m. split; [intros e _; lia|]. exists []. rewrite app_nil_r. apply Permutation_refl. Qed.

Lemma chg_ok_le : forall mm mo, chg_ok mm mo -> vm_charge mm <= vm_charge mo.
Proof.
  intros mm mo (Hpe & rest & Hp). rewrite !vm_charge_sum, (sum_chg_pos mm), (sum_chg_pos mo).
  rewrite (sum_chg_perm mo _ _ Hp), sum_chg_app.
  assert (Hpe' : forall e, In e (List.filter pos_ent (vm_maps (m_vmmaps mm))) -> ent_chg mm e <= ent_chg mo e).
  { intros e He. apply filter_In in He. exact (Hpe e (proj1 He)). }
  pose proof (sum_chg_le_pt mm mo _ Hpe'). pose proof (sum_chg_nonneg mo rest). lia.
Qed.

(** r2 (                   ,            the shadow-only clause): a SHADOW MAP is an entry inside one of RT_rep's two
    shreg windows.  Every allocator map lies outside both (grant_ok / a_rel_ok), so the clauses below are about maps
    the allocator never makes. *)
Definition shadow_map (e : word * word) : Prop :=
  let a := bv_unsigned (fst e) in let b := a + bv_unsigned (snd e) in
  (* r6:             's        erratum, verbatim: a shadow map has a POSITIVE size *)
  0 < bv_unsigned (snd e) /\
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.K_LOW_SHADOW_lo <= a /\ b <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.K_LOW_SHADOW_hi) \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.K_HIGH_SHADOW_lo <= a /\ b <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.K_HIGH_SHADOW_hi)).

Definition MRS (mm mo : Model) : Prop :=
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1))
  /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2))
  /\ m_fd mm = m_fd mo /\ m_io mm = m_io mo /\ m_fsys mm = m_fsys mo /\ m_proc mm = m_proc mo
  /\ m_lim mm = m_lim mo /\ m_time mm = m_time mo
  /\ vm_reserved (m_vmmaps mm) = vm_reserved (m_vmmaps mo)
  /\ vm_start_brk (m_vmmaps mm) = vm_start_brk (m_vmmaps mo)
  /\ vm_brk (m_vmmaps mm) = vm_brk (m_vmmaps mo)
  /\ vm_limit (m_vmmaps mm) = vm_limit (m_vmmaps mo)
  /\ vm_mmap_base (m_vmmaps mm) = vm_mmap_base (m_vmmaps mo)
  /\ vm_init_sp (m_vmmaps mm) = vm_init_sp (m_vmmaps mo)
  /\ incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mo))
  /\ chg_ok mm mo
  /\ m_vm_materialized mm = []
  (* r2 SH1: every shadow map of the config is the model's (the model's release madvises inside one);
     r6: a shadow map is positive (shadow_map's first conjunct), so Z0 below never contradicts SH1 *)
  /\ (forall e, In e (vm_maps (m_vmmaps mo)) -> shadow_map e -> In e (vm_maps (m_vmmaps mm)))
  (* r2 SH2: over a shadow-map range, the model's no-access ledger is free wherever the config's is *)
  /\ (forall a n : word, shadow_map (a, n) ->
        region_free (vm_noaccess (m_vmmaps mo)) a n = true -> region_free (vm_noaccess (m_vmmaps mm)) a n = true)
  (* r6 Z0 (                   ): the model holds no zero-size map entry *)
  /\ entries_nonzero (vm_maps (m_vmmaps mm)).

(** a materialization of the config's model changes only its first-touch ledger *)
Lemma sbm_parts : forall m m', same_but_materialized m m' ->
  m_fd m' = m_fd m /\ m_io m' = m_io m /\ m_fsys m' = m_fsys m /\ m_proc m' = m_proc m /\ m_lim m' = m_lim m
  /\ m_time m' = m_time m /\ m_vmmaps m' = m_vmmaps m /\ m_vm_lazy m' = m_vm_lazy m.
Proof.
  intros m m' H. unfold same_but_materialized in H. rewrite H.
  destruct m as [fd [maps lazy mat] io fs proc lim tm]. repeat split; reflexivity.
Qed.

Lemma MRS_mat : forall mm mo mo', MRS mm mo -> same_but_materialized mo mo' -> MRS mm mo'.
Proof.
  intros mm mo mo' H Hs. destruct (sbm_parts _ _ Hs) as (Efd & Eio & Efs & Epr & Eli & Eti & Emp & Elz).
  unfold MRS, chg_ok, ent_chg, m_fds in *. rewrite Efd, Eio, Efs, Epr, Eli, Eti, Emp, Elz. exact H.
Qed.

(** the charge clause at the top's model state *)
Lemma filter_comm : forall (f g : word * word -> bool) l,
  List.filter f (List.filter g l) = List.filter g (List.filter f l).
Proof.
  intros f g l. induction l as [|e r IH]; [reflexivity|]. cbn [List.filter].
  destruct (g e) eqn:G, (f e) eqn:F; cbn [List.filter]; rewrite ?G, ?F, IH; reflexivity.
Qed.

Lemma zfilter_idem : forall l, List.filter zpos (List.filter zpos l) = List.filter zpos l.
Proof.
  intros l. induction l as [|e r IH]; [reflexivity|]. cbn [List.filter].
  destruct (zpos e) eqn:E; cbn [List.filter]; rewrite ?E, IH; reflexivity.
Qed.

(** r6: the charge is unchanged by dropping zero-size entries *)
Lemma charge_clear : forall mo, vm_charge (clear_mat mo) <= charge_on (vm_maps (m_vmmaps (clear_mat mo))) mo.
Proof.
  intros mo.
  assert (E1 : vm_charge (clear_mat mo) = vm_charge mo).
  { unfold vm_charge, vm_backed_maps. exact (zfilter_live_msa _ _ (vm_maps (m_vmmaps mo))). }
  assert (E2 : charge_on (vm_maps (m_vmmaps (clear_mat mo))) mo = vm_charge mo).
  { change (vm_maps (m_vmmaps (clear_mat mo))) with (List.filter zpos (vm_maps (m_vmmaps mo))).
    unfold charge_on. rewrite chg_list, vm_charge_sum.
    rewrite (sum_chg_pos mo (List.filter (in_ents (List.filter zpos (vm_maps (m_vmmaps mo)))) (vm_maps (m_vmmaps mo)))).
    rewrite (sum_chg_pos mo (vm_maps (m_vmmaps mo))).
    change pos_ent with zpos. rewrite filter_comm.
    rewrite (filter_all_in (List.filter zpos (vm_maps (m_vmmaps mo))) (List.filter zpos (vm_maps (m_vmmaps mo)))
               (fun e H => H)).
    reflexivity. }
  lia.
Qed.

Lemma MRS_std : forall mm mo, MRS mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
Proof. intros mm mo (F1 & F2 & _). rewrite F1, F2. split; discriminate. Qed.

Lemma MRS_chan : forall mm mo, MRS mm mo -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 k) = Some (FdChannel (Z_to_bv 64 k)).
Proof. intros mm mo (F1 & F2 & _) k [-> | ->]; assumption. Qed.

Lemma MRS_fdfs : forall mm mo, MRS mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Proof. intros mm mo (_ & _ & Efd & _ & Efs & _). unfold m_fds, m_fs. rewrite Efd, Efs. split; reflexivity. Qed.

Lemma MRS_wfds : forall mm mo f, MRS mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) ->
  MRS (with_fds f mm) (with_fds f mo).
Proof.
  intros mm mo f (F1 & F2 & Efd & R) E1 E2. unfold MRS.
  change (m_fds (with_fds f mo)) with f.
  rewrite E1, E2. split; [exact F1|]. split; [exact F2|].
  split; [|exact R].
  change (m_fd (with_fds f mm)) with (mkFdState f (m_pipes mm)).
  change (m_fd (with_fds f mo)) with (mkFdState f (m_pipes mo)).
  unfold m_pipes. rewrite Efd. reflexivity.
Qed.

(**          (CALL C, lps         ): ZL2W/JLiftIo's two MR facts for the v6 driver's open (NOpenR) at MRS: the cwd
    is equal (MRS: m_fsys equal), and one stat-pin drop on both sides (a device's open) keeps MRS (it changes only
    m_proc's stat pins, and MRS equates m_proc) *)
Lemma MRS_cwd : forall mm mo, MRS mm mo -> m_cwd mo = m_cwd mm.
Proof.
  intros mm mo (_ & _ & _ & _ & Efs & _).
  destruct mm as [fd1 vm1 io1 fs1 pr1 li1 tm1], mo as [fd2 vm2 io2 fs2 pr2 li2 tm2].
  cbn [m_fsys] in Efs. subst fs2. reflexivity.
Qed.

Lemma MRS_unpin : forall mm mo n, MRS mm mo -> MRS (with_fd_unpinned n mm) (with_fd_unpinned n mo).
Proof.
  intros mm mo n H. destruct H as (F1 & F2 & Efd & Eio & Efs & Epr & R). unfold MRS.
  split; [exact F1|]. split; [exact F2|]. split; [exact Efd|]. split; [exact Eio|]. split; [exact Efs|].
  split; [|exact R].
  destruct mm as [fd1 vm1 io1 fs1 pr1 li1 tm1], mo as [fd2 vm2 io2 fs2 pr2 li2 tm2].
  cbn [m_proc] in Epr. subst pr2. reflexivity.
Qed.

Lemma MRS_clear : forall mo,
  m_fds mo = [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
              (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))] -> MRS (clear_mat mo) mo.
Proof.
  intros mo H. unfold MRS. rewrite H.
  split; [reflexivity|]. split; [reflexivity|].
  repeat split; try reflexivity; try exact (zfilter_incl (vm_maps (m_vmmaps mo)));
    try (intros e _; apply Z.le_refl);
    (* r6: the multiset clause over the filtered maps *)
    try (exists []; rewrite app_nil_r; change pos_ent with zpos;
         change (vm_maps (m_vmmaps (clear_mat mo))) with (List.filter zpos (vm_maps (m_vmmaps mo)));
         rewrite zfilter_idem; apply Permutation_refl);
    (* r6: SH1 over the positive entries; SH2, the same vm_noaccess; Z0 *)
    try (intros e He Hs; exact (zfilter_in _ e He (proj1 Hs))); try (intros ? ? _ Hr; exact Hr);
    try exact (zmaps_nonzero (m_vmmaps mo)).
Qed.

(** the same wherever fds 1 / 2 are the channels (a twin's witness end: mm' := clear_mat of the machine's end model) *)
Lemma MRS_clear_chan : forall mo,
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) -> MRS (clear_mat mo) mo.
Proof.
  intros mo F1 F2. unfold MRS. split; [exact F1|]. split; [exact F2|].
  repeat split; try reflexivity; try exact (zfilter_incl (vm_maps (m_vmmaps mo)));
    try (intros e _; apply Z.le_refl);
    try (exists []; rewrite app_nil_r; change pos_ent with zpos;
         change (vm_maps (m_vmmaps (clear_mat mo))) with (List.filter zpos (vm_maps (m_vmmaps mo)));
         rewrite zfilter_idem; apply Permutation_refl);
    try (intros e He Hs; exact (zfilter_in _ e He (proj1 Hs))); try (intros ? ? _ Hr; exact Hr);
    try exact (zmaps_nonzero (m_vmmaps mo)).
Qed.

Lemma MRS_init : forall reserved brk0 mbase sp lim inp,
  MRS (init_model reserved brk0 mbase sp lim inp) (init_model reserved brk0 mbase sp lim inp).
Proof.
  intros reserved brk0 mbase sp lim inp. unfold MRS.
  split; [reflexivity|]. split; [reflexivity|].
  repeat split; try reflexivity; try (intros a Ha; exact Ha); try exact (chg_ok_self _);
    try (intros e _; apply Z.le_refl); try (exists []; rewrite app_nil_r; apply Permutation_refl);
    try (intros e He _; exact He); try (intros ? ? _ Hr; exact Hr);
    (* r6 Z0: lps init_model's vm_maps is [] *)
    try exact entries_nonzero_nil.
Qed.

(** r4: the map charge of the model is at most the config's *)
Lemma charge_le : forall mm mo, MRS mm mo -> vm_charge mm <= vm_charge mo.
Proof.
  intros mm mo H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc & _).
  exact (chg_ok_le mm mo Hc).
Qed.

(** the budget fact: the model's backed total is at most the config's *)
Lemma backing_le : forall mm mo, MRS mm mo -> vm_backing_used mm <= vm_backing_used mo.
Proof.
  intros mm mo H. pose proof (charge_le mm mo H) as Hle.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _).
  unfold vm_backing_used. unfold vm_charge in Hle. rewrite Hm. cbn [List.length Z.of_nat].
  assert (0 <= Z.of_nat (List.length (m_vm_materialized mo)) * page_size).
  { apply Z.mul_nonneg_nonneg; [lia|]. unfold page_size. lia. }
  lia.
Qed.

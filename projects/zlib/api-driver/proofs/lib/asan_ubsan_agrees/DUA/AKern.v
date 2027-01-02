(*           (ASan row, 7a' / 7b' kernel facts; trial, union library e1/envuni): the kernel lemma the ASan allocator
   model's fixed read-write mappings need (populate_free_array / ensure_free_array: AMmap beg len PROT_RW F_FIXED),
   in Part D's node semantics (Lib/Nodes.nstep, alloc_forced_cfg). Part D's Lib/NodesMm04 has the MAP_FIXED PROT_NONE
   twin (nstep_mmap_fixed_none_no_err, mallocng's brk guard); this is the read-write case of the same check_mmap
   branch structure: whatever the region case, a response WITHOUT an errno returns the requested address and emits no
   event (under the lockstep's guard PhiP, NF rules the errno responses out). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import KStep KLink KEv.
Import ListNotations.
Open Scope Z_scope.

Section FixedRw.
Variables (a len prot flags : Z).
Hypothesis Hlen : 0 < len < 2^64.
Hypothesis Ha : 0 <= a.
Hypothesis Hal : a mod 4096 = 0.
Hypothesis Hwrap : a + mmap_len len < 2^64.

Lemma nstep_mmap_fixed_rw_noerr : forall mo rsp mo' evs,
  mmap_fixed_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false ->
  mmap_fixed_rw_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
  nstep (NMmap a len prot flags) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = None ->
  eff_ret rsp = Z_to_bv 64 a /\ evs = [].
Proof.
  intros mo rsp mo' evs Hna Hshape H Hno.
  Ltac feed X := repeat match type of X with ?P -> _ => specialize (X ltac:(first [assumption | lia])) end.
  pose proof (fixed_len_facts a len) as FL. feed FL. destruct FL as (L0 & L1 & La).
  pose proof (fixed_shape_pre prot flags) as FS. feed FS.
  specialize (FS ltac:(rewrite Hshape, orb_true_r; reflexivity)). destruct FS as (G1 & G2 & G3 & G4).
  pose proof (fixed_gate_wrap a len) as GW. feed GW.
  pose proof (fixed_gate_align a len) as GA. feed GA.
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H.  (*            u1, as        mm1 *)
  rewrite G1, G2, L0, G3, G4, Hna, Hshape in H. cbv iota beta in H. cbv zeta in H.
  rewrite GW in H.
  destruct (negb (bv_unsigned (Z_to_bv 64 a) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <=? alloc_top (m_vmmaps mo))); [discriminate|].
  rewrite GA in H.
  destruct (negb (0 <? bv_unsigned (Z_to_bv 64 a))); [discriminate|].
  rewrite L1 in H.
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Hno |- *.
  destruct (region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))
            && map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S1.
  2: destruct (region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S2.
  3: destruct (region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S3; [|discriminate].
  all: destruct ws; [|discriminate]; destruct cs; [|destruct us; discriminate]; destruct ci; [|destruct us; discriminate].
  all: case_errno_in_eqn H Herr;
    [ exfalso; apply errno_ret_in_true in Herr as (e0 & He0 & ->); destruct He0 as [<- | []];
      rewrite errno_of_errno_ret in Hno by (unfold ENOMEM; lia); discriminate
    | ].
  all: try (destruct us; [|discriminate]).
  all: destruct (bv_eqb r (Z_to_bv 64 a) && _ && _) eqn:E; [|discriminate].
  all: apply andb_prop in E as [E _]; apply andb_prop in E as [E _]; apply bv_eqb_eq in E; subst r.
  all: injection H as _ <-; auto.
Qed.
End FixedRw.

(** the points the kernel model holds (reserved or mapped), and a step that only adds to them *)
Definition vcovers (h : VmMaps) (x : Z) : Prop := exists e, In e (vm_reserved h ++ vm_maps h) /\ elo e <= x < ehi e.
Definition vgrow (h h' : VmMaps) : Prop := forall x, vcovers h x -> vcovers h' x.

Lemma vgrow_cons : forall h h' e, vm_reserved h' = vm_reserved h -> vm_maps h' = e :: vm_maps h -> vgrow h h'.
Proof.
  intros h h' e Er Em x (e0 & He & Hx). exists e0. split; [|exact Hx]. rewrite Er, Em.
  apply in_app_or in He as [He|He]; apply in_or_app; [left|right; right]; exact He.
Qed.

Lemma mmap_noreserve_50 : mmap_noreserve_b (Z_to_bv 64 50) = false. Proof. vm_compute. reflexivity. Qed.

(** the ASan allocator's fixed read-write map (AMmap addr len PROT_RW F_FIXED: flags 50 = MAP_PRIVATE | MAP_ANONYMOUS |
    MAP_FIXED) at a representable address and length, with no gate assumed: a response WITHOUT an errno passes every
    gate of check_mmap's fixed read-write branch (the address is positive, page aligned and below alloc_top), decodes
    to the address, emits nothing, and the post-state only grows the held points (region case S1 keeps vm_maps, S2
    conses the range, S3 conses it onto vm_maps minus the range). *)
Lemma nstep_fixed_rw : forall a len atop mo rsp mo' evs,
  0 <= a < 2^64 -> 0 < len < 2^63 -> alloc_top (m_vmmaps mo) <= atop ->
  nstep (NMmap a len 3 50) mo rsp mo' evs ->
  errno_of (eff_ret rsp) = None ->
  evs = [] /\ vm_only mo mo' /\ 0 < a /\ a + mmap_len len <= alloc_top (m_vmmaps mo)
  /\ dec_mmap atop len [] rsp = Some (MmOk a) /\ vgrow (m_vmmaps mo) (m_vmmaps mo').
Proof.
  intros a len atop mo rsp mo' evs Ha Hlen Htop H Hno.
  pose proof (mmap_len_bound len ltac:(lia)) as Hb.
  pose proof (alloc_top_lt64 (m_vmmaps mo)) as Hat.
  pose proof (nstep_mm_vm_only (NMmap a len 3 50) mo rsp mo' evs ltac:(vm_compute; reflexivity) H) as (Hv & -> & _).
  (*            u1: on lps          nstep_mm_vm_only asks that the mmap is no NORESERVE one (flags 50: it is not)
     and also gives eff_copyins = [] (a third conjunct) *)
  apply nstep_mmap_fwd04 in H. destruct H as [H _]. unfold check_mmap in H.  (*            u1, as        mm1 *)
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H.
  change (mmap_anon_b (Z_to_bv 64 50)) with true in H. cbn [negb] in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0)) with false in H.
  change (mmap_noaccess_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0)) with false in H.
  change (mmap_fixed_noaccess_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0)) with false in H.
  change (mmap_fixed_rw_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0)) with true in H.
  cbv iota beta zeta in H.
  rewrite (unsigned_lit len), (unsigned_lit a) in H by lia. fold (mmap_len len) in H.
  set (h := m_vmmaps mo) in *.
  destruct (two_pow_64 <=? a + mmap_len len) eqn:G1.
  { (*            u1: on lps          the overflow arm is check_mmap_fixed_overflow; at an error-range address it also
       admits the address itself as the answer, which is an errno value too *)
    exfalso. unfold check_mmap_fixed_overflow in H.
    destruct (mmap_fixed_err_addr_b (Z_to_bv 64 a) (mmap_len len)) eqn:EA.
    - destruct rsp as [r ws zs us cs ci]. destruct ws, zs, us, cs, ci; try discriminate.
      destruct (errno_ret_in mmap_errnos r || bv_eqb r (Z_to_bv 64 a)) eqn:ER; [|discriminate].
      cbn [eff_ret] in Hno. apply orb_true_iff in ER as [ER|ER].
      + apply errno_ret_in_true in ER as (e0 & He0 & ->). destruct He0 as [<- | []].
        rewrite errno_of_errno_ret in Hno by (unfold ENOMEM; lia). discriminate.
      + apply bv_eqb_eq in ER. subst r. unfold mmap_fixed_err_addr_b, addr_is_error_b in EA.
        apply andb_prop in EA as [EA _]. apply Z.ltb_lt in EA. unfold two_pow_64 in EA.
        unfold errno_of in Hno. rewrite (proj2 (Z.leb_le _ _)) in Hno; [discriminate Hno| lia].
    - apply check_ret_only_ok_iff in H as (E & _ & _). rewrite E in Hno. cbn in Hno.
      rewrite errno_of_errno_ret in Hno by (unfold ENOMEM; lia). discriminate. }
  destruct (negb (a + mmap_len len <=? alloc_top h)) eqn:G2; [discriminate|].
  destruct (negb (a mod page_size =? 0)) eqn:G3.
  { exfalso. apply check_ret_only_ok_iff in H as (E & _ & _). rewrite E in Hno. cbn in Hno.
    rewrite errno_of_errno_ret in Hno by (unfold EINVAL; lia). discriminate. }
  destruct (negb (0 <? a)) eqn:G4; [discriminate|].
  apply negb_false_iff, Z.leb_le in G2. apply negb_false_iff, Z.eqb_eq in G3. apply negb_false_iff, Z.ltb_lt in G4.
  rewrite page_size_4096 in G3.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 (mmap_len len)) = mmap_len len) by (apply unsigned_lit; lia).
  assert (DEC : forall ci, dec_mmap atop len [] (mkEffectU (Z_to_bv 64 a) [] [(Z_to_bv 64 a, Z_to_bv 64 (mmap_len len))] [] [] ci)
                  = Some (MmOk a)).
  { intros ci. unfold dec_mmap. rewrite !bv_eqb_refl. cbn [andb].
    replace (mmap_addr_ok atop len [] (bv_unsigned (Z_to_bv 64 a))) with true; [rewrite Ua; reflexivity|].
    symmetry. unfold mmap_addr_ok. rewrite Ua, page_size_4096, G3, Z.eqb_refl.
    rewrite (proj2 (Z.ltb_lt 0 a) G4), (proj2 (Z.leb_le (a + mmap_len len) atop)) by lia. reflexivity. }
  assert (MR : forall X, m_vmmaps (with_mmap_replacement (Z_to_bv 64 50) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))
                                     (with_vmmaps X mo)) = X)
    by (intros X; unfold with_mmap_replacement, with_mmap_backing; rewrite mmap_noreserve_50; reflexivity).
  assert (MB : forall X, m_vmmaps (with_mmap_backing (Z_to_bv 64 50) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))
                                     (with_vmmaps X mo)) = X)
    by (intros X; unfold with_mmap_backing; rewrite mmap_noreserve_50; reflexivity).
  split; [reflexivity|]. split; [exact Hv|]. split; [exact G4|]. split; [exact G2|].
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Hno.
  destruct (region_free (vm_reserved h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))
            && map_contains (vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S1.
  2: destruct (region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S2.
  3: destruct (region_free (vm_reserved h) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len))) eqn:S3; [|discriminate].
  all: destruct ws; [|discriminate]; destruct cs; [|destruct us; discriminate]; destruct ci; [|destruct us; discriminate].
  all: case_errno_in_eqn H Herr;
    [ exfalso; apply errno_ret_in_true in Herr as (e0 & He0 & ->); destruct He0 as [<- | []];
      rewrite errno_of_errno_ret in Hno by (unfold ENOMEM; lia); discriminate
    | ].
  all: try (destruct us; [|discriminate]).
  all: destruct (bv_eqb r (Z_to_bv 64 a) && _ && _) eqn:E; [|discriminate].
  all: apply andb_prop in E as [E _]; apply andb_prop in E as [E1 E2]; apply bv_eqb_eq in E1; apply listNN_eqb_eq in E2; subst r zs.
  all: split; [apply DEC|].
  all: injection H as <-.
  all: first [rewrite MR | rewrite MB].
  - (* S1: vm_maps kept *)
    intros x Hx. exact Hx.
  - (* S2: the range consed *)
    eapply vgrow_cons; reflexivity.
  - (* S3: the range consed onto vm_maps minus the range *)
    intros x (e & He & Hx). unfold mmap_fixed_rw_span_next. cbn [vm_reserved vm_maps].
    apply in_app_or in He as [He|He]; [exists e; split; [apply in_or_app; left; exact He| exact Hx]|].
    destruct (Z_lt_le_dec x a) as [Lx|Lx]; [|destruct (Z_lt_le_dec x (a + mmap_len len)) as [Rx|Rx]].
    + destruct e as [eb es]. unfold elo, ehi in Hx. cbn [fst snd] in Hx.
      destruct (iv_subtract_contains eb es (bv_unsigned (Z_to_bv 64 a)) (bv_unsigned (Z_to_bv 64 a) + bv_unsigned (Z_to_bv 64 (mmap_len len))) x (x + 1))
        as (e' & He' & Hlo & Hhi); try (rewrite ?Ua, ?Un; lia).
      exists e'. split; [apply in_or_app; right; right; eapply maps_subtract_In_intro; [exact He| exact He']| lia].
    + exists (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)). split; [apply in_or_app; right; left; reflexivity|].
      unfold elo, ehi. cbn [fst snd]. rewrite Ua, Un. lia.
    + destruct e as [eb es]. unfold elo, ehi in Hx. cbn [fst snd] in Hx.
      destruct (iv_subtract_contains eb es (bv_unsigned (Z_to_bv 64 a)) (bv_unsigned (Z_to_bv 64 a) + bv_unsigned (Z_to_bv 64 (mmap_len len))) x (x + 1))
        as (e' & He' & Hlo & Hhi); try (rewrite ?Ua, ?Un; lia).
      exists e'. split; [apply in_or_app; right; right; eapply maps_subtract_In_intro; [exact He| exact He']| lia].
Qed.

(** * W5D.FreeJM — FREEC's model path, the FMP hypothesis of W5D/FreeJA (            ,           ).  NEW.
    Stage 1: one secondary chunk's release on the model side, at [nstep_ok]:
    - [fm_madv_step]: the flush's MADV_DONTNEED, under lps's madvise_dontneed_ok (the range inside one map, apart
      from the reserved and no-access ledgers); the model's next state is madvise_dontneed_next;
    - [fm_munmap_step]: the munmap of an EXACT entry (lps check_munmap's map_has arm); the next state is mdl_munmap;
    - [fm_release]: RtMSpecA.a_release = a_flush ;;; a_unmap, from the two;
    - [fm_item_rel]: a_item's release arm at the picks [1; p / 4096; n - 64513] (a_fit_any, a_fit_secn). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Madvise.
Require LinuxProcessSemantics.LinuxProcessSem.Sys.Syscall.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ITree Nodes Decode Ceiling NodesRt NodesA_mm NodesA_madv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_sys_fixed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_frameB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
(* r2 (                   ): no MallocJA import; section 0's fh_* are mj_*'s texts *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MrsKeepA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require BackingAlgebra.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.MmapSim.   (* maps_subtract_exact for the lps munmap cut *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RNRa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation St := Prog.PState.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** 0. path and size helpers (MallocJA's path and size lemmas, mj-prefixed, and RT_mallocJcore's
    smsz lower bound, the same texts, so FREEC's cone reads none of MALLC's MRS proofs) *)

Lemma fh_bind : forall {A B} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St A) (k : A -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St B) s mo a s1 mo1 r mo2,
  tpath nstep_ok (m s) mo [] (Ok (a, s1)) mo1 -> tpath nstep_ok (k a s1) mo1 [] r mo2 ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind m k s) mo [] r mo2.
Proof.
  intros A B m k s mo a s1 mo1 r mo2 H1 H2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind. apply tpath_ebind. right.
  exists [], (a, s1), mo1, []. split; [exact H1|]. split; [exact H2| reflexivity].
Qed.

Lemma fh_pick : forall (n : Z) s mo bs, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit n bs = bs -> tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick St n s) mo [] (Ok (bs, s)) mo.
Proof. intros n s mo bs E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick. cbn [tpath]. exists bs. rewrite E. repeat split. Qed.

Lemma fh_ret : forall {A} (a : A) (s : St) mo, tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret St A a s) mo [] (Ok (a, s)) mo.
Proof. intros A a s mo. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret. cbn [tpath]. repeat split. Qed.

Lemma fh_smsz_al : forall n, smsz n mod 4096 = 0.
Proof.
  intros n. unfold smsz, pg_up. set (q := (needed n + rz_size n + 4095) / 4096).
  replace (q * 4096 + 4096) with ((q + 1) * 4096) by ring. apply Z.mod_mul. lia.
Qed.

Lemma fh_pru : forall z, z mod 4096 = 0 -> page_round_up_Z z = z.
Proof.
  intros z Hz. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.pru_ge z) as H1. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.pru_le_al z z Hz (Z.le_refl z)) as H2. lia.
Qed.

Lemma fh_smsz_ge : forall n, 64512 < n -> n + 4096 <= smsz n.
Proof.
  intros n Hn. unfold smsz, needed, rz_size, rz_log, rounded, pg_up.
  repeat match goal with |- context [n <=? ?c] => destruct (Z.leb_spec n c); [lia|] end.
  rewrite (Z.max_l n 1) by lia. rewrite (Z.max_l n 8) by lia.
  change (16 * 2 ^ 7) with 2048.
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)) as M1.
  remember ((n + 7) / 8) as q eqn:Eq. remember ((n + 7) mod 8) as r eqn:Er.
  pose proof (Z.div_mod (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as M2.
  remember ((8 * q + 2048 + 2048 + 4095) / 4096) as q2 eqn:Eq2.
  remember ((8 * q + 2048 + 2048 + 4095) mod 4096) as r2 eqn:Er2.
  clear Eq Er Eq2 Er2. lia.
Qed.

(** ** 1. the two kernel calls *)

Lemma fm_madv_step : forall (mm : Model) (pb n : Z), 0 <= pb -> pb mod 4096 = 0 -> 0 < n -> n mod 4096 = 0 ->
  pb + n <= 2 ^ 47 ->
  madvise_dontneed_ok (m_vmmaps mm) (Z_to_bv 64 pb) (Z_to_bv 64 n) = true ->
  nstep_ok (NMadvise pb n OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_DONTNEED) mm
    (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 0) [] [(Z_to_bv 64 pb, Z_to_bv 64 n)] [] [] [])
    (madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 n)) [].
Proof.
  intros mm pb n H0 Ha Hn Hna Ht Hok.
  assert (Ep : bv_unsigned (Z_to_bv 64 pb) = pb) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (E2 : madvise_dontneed_b (LinuxProcessSemantics.LinuxProcessSem.Sys.Syscall.int32 (Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_DONTNEED))
               = true) by (vm_compute; reflexivity).
  split; [|exact I].
  cbn [nstep_rt]. apply nstep_madvise_iff. split.
  - unfold check_madvise. rewrite Ep, En, E2.
    replace (pb mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; unfold page_size; lia).
    rewrite (w_is0_lit n) by lia. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite (fh_pru n Hna).
    replace (two_pow_64 <=? pb + n) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
    cbn [negb]. cbv zeta. rewrite Hok.
    rewrite (w_is0_lit 0) by lia.
    cbn [Z.eqb andb LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.listNN_eqb].
    rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity.
  - apply spurious_refusal_not_refusal. reflexivity.
Qed.

(* the model's munmap cuts the range out of the ledger (Mmap.mmap_fixed_destroyed_next:
   maps_subtract), while mdl_munmap removes the entry (map_remove). The two agree on a separated ledger
   (AS/MmapSim.maps_subtract_exact): [msep] is that separation (non-empty entries, two entries equal or apart). *)
Definition msep (l : list (word * word)) : Prop :=
  (forall e, In e l -> 0 < bv_unsigned (snd e))
  /\ (forall e e', In e l -> In e' l -> e = e'
        \/ bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned (fst e')
        \/ bv_unsigned (fst e') + bv_unsigned (snd e') <= bv_unsigned (fst e)).

Lemma msep_cut : forall l (a n : word), msep l -> In (a, n) l ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n) = map_remove l a.
Proof.
  intros l a n (P & A) Hin.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.MmapSim.maps_subtract_exact.
  - exact (P _ Hin).
  - intros b s Hb. exact (P _ Hb).
  - intros b s Hb Eb. subst b. destruct (A _ _ Hb Hin) as [E|D].
    + congruence.
    + exfalso. pose proof (P _ Hb) as Ps. pose proof (P _ Hin) as Pn. cbn [fst snd] in *. lia.
  - intros b s Hb Hne. destruct (A _ _ Hb Hin) as [E|D].
    + exfalso. apply Hne. congruence.
    + cbn [fst snd] in D. lia.
Qed.

Lemma msep_sub : forall l l', msep l -> (forall x, In x l' -> In x l) -> msep l'.
Proof.
  intros l l' (P & A) Hs. split.
  - intros e He. exact (P e (Hs e He)).
  - intros e e' He He'. exact (A e e' (Hs e He) (Hs e' He')).
Qed.

Lemma fm_munmap_step : forall (mm : Model) (a n : Z), 0 <= a -> a mod 4096 = 0 -> 0 < n -> n mod 4096 = 0 ->
  a + n <= 2 ^ 47 -> In (Z_to_bv 64 a, Z_to_bv 64 n) (vm_maps (m_vmmaps mm)) -> msep (vm_maps (m_vmmaps mm)) ->
  nstep_ok (NMunmap a n) mm
    (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 n)] [] [])
    (NodesA_mm.mdl_munmap mm (Z_to_bv 64 a) (Z_to_bv 64 n)) [].
Proof.
  intros mm a n H0 Ha Hn Hna Ht Hin Hsep.
  assert (Ea : bv_unsigned (Z_to_bv 64 a) = a) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  pose proof (msep_cut _ _ _ Hsep Hin) as Hcut. rewrite Ea, En in Hcut.
  assert (Hee : LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.errno_ret_in
                  LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.munmap_errnos (Z_to_bv 64 0) = false)
    by (vm_compute; reflexivity).
  assert (Hmh : map_has (vm_maps (m_vmmaps mm)) (Z_to_bv 64 a) (Z_to_bv 64 n) = true).
  { unfold map_has. apply existsb_exists. exists (Z_to_bv 64 a, Z_to_bv 64 n). split; [exact Hin|].
    cbn [fst snd]. rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity. }
  split.
  - cbn [nstep_rt]. apply nstep_munmap_iff. split; [|apply spurious_refusal_not_refusal; reflexivity].
    unfold check_munmap. rewrite Ea, En.
    rewrite (w_is0_lit n) by lia. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (a mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; unfold page_size; lia).
    cbn [negb orb]. rewrite (fh_pru n Hna).
    replace (TASK_SIZE <? a + n) with false by (symmetry; apply Z.ltb_ge; unfold TASK_SIZE; lia).
    cbv zeta. rewrite Hmh.
    rewrite (w_is0_lit 0) by lia.
    cbn [Z.eqb andb LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.listNN_eqb].
    rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl.
    unfold NodesA_mm.mdl_munmap, mmap_fixed_destroyed_next. rewrite ?Ea, ?En, Hcut.
    try rewrite Hee. reflexivity.
  - cbn [mem_granted eff_ret]. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.errno_of_small. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. lia.
Qed.

(** ** 2. one chunk's release *)

Section Rel.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.

Lemma fm_release : forall (s : St) (mm : Model) (p len pb pe : Z),
  0 <= p -> p mod 4096 = 0 -> 0 < len -> len mod 4096 = 0 -> p + len <= 2 ^ 47 ->
  pb = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_up (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_shad p) -> pe = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_dn (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_shad (p + len)) -> 0 <= pb < pe -> pe <= 2 ^ 47 ->
  madvise_dontneed_ok (m_vmmaps mm) (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb)) = true ->
  In (Z_to_bv 64 p, Z_to_bv 64 len) (vm_maps (m_vmmaps mm)) -> msep (vm_maps (m_vmmaps mm)) ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_release p len s) mm [] (Ok (tt, s))
    (NodesA_mm.mdl_munmap (madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb)))
       (Z_to_bv 64 p) (Z_to_bv 64 len)).
Proof.
  intros s mm p len pb pe H0 Ha Hl Hla Ht Epb Epe Hpe Hpe47 Hok Hin Hsep.
  assert (Hpba : pb mod 4096 = 0) by (rewrite Epb; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_up; apply Z.mod_mul; lia).
  assert (Hpea : pe mod 4096 = 0) by (rewrite Epe; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_dn; apply Z.mod_mul; lia).
  assert (Hda : (pe - pb) mod 4096 = 0) by (rewrite Zminus_mod, Hpba, Hpea; reflexivity).
  set (mm1 := madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb))).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_release.
  apply fh_bind with (a := tt) (s1 := s) (mo1 := mm1).
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_flush. cbv zeta. rewrite <- Epb, <- Epe.
    rewrite (proj2 (Z.ltb_lt pb pe) (proj2 Hpe)).
    apply fh_bind with (a := 0) (s1 := s) (mo1 := mm1).
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys. apply tpath_enode.
      exists (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 0) []
                [(Z_to_bv 64 pb, Z_to_bv 64 (pe - pb))] [] [] []).
      split; [exact (fm_madv_step mm pb (pe - pb) ltac:(lia) Hpba ltac:(lia) Hda ltac:(lia) Hok)|].
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_dec_madvise, mmap_len. rewrite (fh_pru (pe - pb) Hda), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia.
      cbn [Z.eqb andb]. rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity.
    + cbv beta. apply fh_ret.
  - cbv beta. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_unmap.
    assert (Hin1 : In (Z_to_bv 64 p, Z_to_bv 64 len) (vm_maps (m_vmmaps mm1))).
    { unfold mm1. change (madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb)))
        with (mdl_madvise mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb))). rewrite mdl_madvise_vmmaps. exact Hin. }
    assert (Hsep1 : msep (vm_maps (m_vmmaps mm1))).
    { unfold mm1. change (madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb)))
        with (mdl_madvise mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb))). rewrite mdl_madvise_vmmaps. exact Hsep. }
    apply fh_bind with (a := RgDone true) (s1 := s) (mo1 := NodesA_mm.mdl_munmap mm1 (Z_to_bv 64 p) (Z_to_bv 64 len)).
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys. apply tpath_enode.
      exists (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 0) [] []
                [(Z_to_bv 64 p, Z_to_bv 64 len)] [] []).
      split; [exact (fm_munmap_step mm1 p len H0 Ha Hl Hla Ht Hin1 Hsep1)|].
      unfold dec_munmap, mmap_len. rewrite (fh_pru len Hla), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia.
      cbn [Z.eqb andb]. rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity.
    + cbv beta iota. apply fh_ret.
Qed.

(** ** 3. a_item's release arm, a_items, a_free_k *)

Lemma fm_item_rel : forall (s : St) (mm mm' : Model) (p n : Z),
  0 <= p < 2 ^ 47 -> p mod 4096 = 0 -> 64513 <= n < 64513 + 2 ^ 40 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rel_ok p (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) = true ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_release p (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) s) mm [] (Ok (tt, s)) mm' ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item s) mm [] (Ok (tt, s)) mm'.
Proof.
  intros s mm mm' p n Hp Hpa Hn Hok HR.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item.
  apply fh_bind with (a := [1; p / 4096; n - 64513]) (s1 := s) (mo1 := mm).
  - apply fh_pick. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit_id. reflexivity.
  - cbv beta. cbn [nth].
    replace (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_any (p / 4096)) with p.
    2: { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_any. rewrite Z.mod_small.
         - pose proof (Z.div_mod p 4096 ltac:(lia)) as D. lia.
         - split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
    replace (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_secn (n - 64513)) with n.
    2: { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_secn. rewrite Z.mod_small by lia. lia. }
    change (Z.odd 1) with true. cbv iota zeta. rewrite Hok. exact HR.
Qed.

(** a run of k call groups, each an item path *)
Inductive items_path (s : St) : nat -> Model -> Model -> Prop :=
| ip_nil : forall mm, items_path s O mm mm
| ip_cons : forall k mm mm1 mm2, tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item s) mm [] (Ok (tt, s)) mm1 ->
    items_path s k mm1 mm2 -> items_path s (S k) mm mm2.

Lemma fm_items : forall s k mm mm', items_path s k mm mm' -> tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_items k s) mm [] (Ok (tt, s)) mm'.
Proof.
  intros s k mm mm' H. induction H as [mm|k mm mm1 mm2 H1 _ IH]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_items].
  - apply fh_ret.
  - apply fh_bind with (a := tt) (s1 := s) (mo1 := mm1); [exact H1| exact IH].
Qed.

Lemma fm_free_k : forall (s : St) (a : Z) (k : nat) (mm mm' : Model), Z.of_nat k < 2 ^ 32 ->
  items_path s k mm mm' -> tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k a s) mm [] (Ok (tt, s)) mm'.
Proof.
  intros s a k mm mm' Hk H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
  apply fh_bind with (a := [Z.of_nat k]) (s1 := s) (mo1 := mm).
  - apply fh_pick. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit_id. reflexivity.
  - cbv beta. cbn [hd]. rewrite Z.mod_small by lia. rewrite Nat2Z.id. exact (fm_items s k mm mm' H).
Qed.

(** ** 4. the release chain *)

(** the two shadow maps (RT_state.shadow_res's first and third entries; RT_rep's shreg windows) *)
Definition SH_LO : word * word := (Z_to_bv 64 0x7fff7000, Z_to_bv 64 0x10000000).
Definition SH_HI : word * word := (Z_to_bv 64 0x2008fff7000, Z_to_bv 64 0xdfff0001000).

(** a nonempty range inside one window *)
Definition sh_rng (a n : Z) : Prop :=
  0 < n /\ ((0x7fff7000 <= a /\ a + n <= 0x8fff7000) \/ (0x2008fff7000 <= a /\ a + n <= 0x10007fff8000)).

(** what each release reads of the model: both shadow maps, the reserved ledger (the image's entries, then the
    launch's extra entries, each at or above VDLO), no-access free over the
    windows (SH1 / SH2 of MRS r5, at the model's side) *)
Definition MC (mm : Model) : Prop :=
  In SH_LO (vm_maps (m_vmmaps mm)) /\ In SH_HI (vm_maps (m_vmmaps mm))
  /\ (exists rx : list (word * word), vm_reserved (m_vmmaps mm) = segments_reserved asegs ++ rx
        /\ Forall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.resx_ok rx /\ (length rx <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.RESX_N)%nat
        /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.sum_sizes rx <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.RESX_BYTES)
  /\ (forall a n : word, sh_rng (bv_unsigned a) (bv_unsigned n) -> region_free (vm_noaccess (m_vmmaps mm)) a n = true)
  /\ msep (vm_maps (m_vmmaps mm)).   (* the ledger separation the lps munmap cut needs *)

Definition rel_pb (p : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_up (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_shad p).
Definition rel_pe (p len : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_dn (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_shad (p + len)).

(** a chunk the model can release: (base, n) of a secondary map *)
Definition CG (c : Z * Z) : Prop :=
  0 <= fst c /\ fst c mod 4096 = 0 /\ 64513 <= snd c < 64513 + 2 ^ 40 /\ fst c + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) <= 2 ^ 47
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rel_ok (fst c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c)) = true.

Definition rel_step (mm : Model) (c : Z * Z) : Model :=
  let p := fst c in let len := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) in
  NodesA_mm.mdl_munmap (madvise_dontneed_next mm (Z_to_bv 64 (rel_pb p)) (Z_to_bv 64 (rel_pe p len - rel_pb p)))
    (Z_to_bv 64 p) (Z_to_bv 64 len).

Fixpoint rel_all (mm : Model) (cs : list (Z * Z)) : Model :=
  match cs with [] => mm | c :: cs' => rel_all (rel_step mm c) cs' end.

Lemma fm_smsz : forall n, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n = smsz n.
Proof. reflexivity. Qed.

Lemma fm_smsz_facts : forall n, 64512 < n -> 4096 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n mod 4096 = 0 /\ n + 4096 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n.
Proof.
  intros n Hn. rewrite fm_smsz. pose proof (fh_smsz_ge n Hn). split; [lia|]. split; [exact (fh_smsz_al n)| lia].
Qed.

Lemma fm_rel_sh : forall p len, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rel_ok p len = true -> p + len <= 2 ^ 47 /\ (p + len <= 0x7fff7000 \/ 0x10007fff8000 <= p).
Proof.
  intros p len H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rel_ok in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H _]. apply andb_prop in H as [H1 _].
  apply Z.leb_le in H1. split; [exact H1|].
  apply orb_prop in H4. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_SHLO, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_SHHI in H4.
  destruct H4 as [H4|H4]; apply Z.leb_le in H4; [left| right]; lia.
Qed.

Lemma fm_bv_neq : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> x <> y -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof.
  intros x y Hx Hy Hn. unfold LinuxProcessSemantics.Riscv.Prelude.bv_eqb. rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. apply Z.eqb_neq. exact Hn.
Qed.

(** the flush range of a releasable chunk: page-aligned, nonempty, inside one window *)
Lemma fm_flush_geo : forall p len, 0 <= p -> 65536 <= len -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_rel_ok p len = true ->
  rel_pb p mod 4096 = 0 /\ rel_pe p len mod 4096 = 0 /\ 0 <= rel_pb p < rel_pe p len /\ rel_pe p len <= 2 ^ 47
  /\ sh_rng (rel_pb p) (rel_pe p len - rel_pb p).
Proof.
  intros p len H0 H64 Hok. destruct (fm_rel_sh p len Hok) as (Ht & H4).
  unfold rel_pb, rel_pe, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_up, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_pg_dn, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_shad.
  pose proof (Z.div_mod p 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as M1.
  pose proof (Z.div_mod (p + len) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (p + len) 8 ltac:(lia)) as M2.
  set (x := p / 8) in *. set (y := (p + len) / 8) in *.
  set (rx := p mod 8) in *. set (ry := (p + len) mod 8) in *.
  pose proof (Z.div_mod (x + 0x7fff8000 + 4095) 4096 ltac:(lia)) as D3.
  pose proof (Z.mod_pos_bound (x + 0x7fff8000 + 4095) 4096 ltac:(lia)) as M3.
  pose proof (Z.div_mod (y + 0x7fff8000) 4096 ltac:(lia)) as D4.
  pose proof (Z.mod_pos_bound (y + 0x7fff8000) 4096 ltac:(lia)) as M4.
  set (u := (x + 0x7fff8000 + 4095) / 4096) in *. set (v := (y + 0x7fff8000) / 4096) in *.
  set (ru := (x + 0x7fff8000 + 4095) mod 4096) in *. set (rv := (y + 0x7fff8000) mod 4096) in *.
  clearbody x y rx ry u v ru rv.
  split; [apply Z.mod_mul; lia|]. split; [apply Z.mod_mul; lia|].
  unfold sh_rng. destruct H4 as [H4|H4]; repeat split; lia.
Qed.

(** one release: a_item's path to rel_step, the model's facts kept, its maps less the chunk's start *)
Lemma fm_step : forall (s : St) (mm : Model) (p n : Z), CG (p, n) -> MC mm ->
  In (Z_to_bv 64 p, Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n)) (vm_maps (m_vmmaps mm)) ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_item s) mm [] (Ok (tt, s)) (rel_step mm (p, n)) /\ MC (rel_step mm (p, n))
  /\ vm_maps (m_vmmaps (rel_step mm (p, n))) = map_remove (vm_maps (m_vmmaps mm)) (Z_to_bv 64 p).
Proof.
  intros s mm p n (H0 & Ha & Hn & Ht & Hok) (L1 & L2 & R & NA & SEP) Hin. cbn [fst snd] in *.
  (* the ledger's extra entries lie at or above VDLO, so they miss every range that ends at or below it *)
  pose proof R as (rx & Rx & RXok & _).
  assert (RXF : forall lo n0 : word, bv_unsigned lo + bv_unsigned n0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.VDLO -> region_free rx lo n0 = true).
  { clear - RXok. revert RXok. induction rx as [|[b s0] r IH]; intros RXok lo n0 Hle; [reflexivity|].
    apply Forall_cons_iff in RXok as [Hb Hr]. cbn [region_free]. rewrite (IH Hr lo n0 Hle), andb_true_r.
    apply negb_true_iff. unfold iv_overlap. apply andb_false_iff.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.resx_ok in Hb. cbn [fst snd] in Hb. right. apply Z.ltb_ge. lia. }
  pose proof (fm_smsz_facts n ltac:(lia)) as (S1 & S2 & S3).
  destruct (fm_rel_sh p _ Hok) as (_ & H4).
  set (len := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) in *.
  destruct (fm_flush_geo p len H0 ltac:(lia) Hok) as (Gb & Ge & Gbe & Ge47 & GS).
  set (pb := rel_pb p) in *. set (pe := rel_pe p len) in *.
  assert (Ep : bv_unsigned (Z_to_bv 64 pb) = pb) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (En : bv_unsigned (Z_to_bv 64 (pe - pb)) = pe - pb) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (HOK : madvise_dontneed_ok (m_vmmaps mm) (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb)) = true).
  { destruct GS as (G0 & [(G1 & G2)|(G1 & G2)]).
    - refine (madvise_dontneed_ok_intro _ _ _ SH_LO L1 _ _ _ _).
      + unfold SH_LO. cbn [fst]. rewrite Ep, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. lia.
      + unfold SH_LO. cbn [fst snd]. rewrite Ep, En, !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. lia.
      + rewrite Rx, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MrsKeepA.region_free_app. apply andb_true_intro. split.
        * apply reserved_free_above. rewrite Ep. unfold SEGTOP_A. lia.
        * apply RXF. rewrite Ep, En. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.VDLO, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.MBASE_MIN, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.RESX_BYTES. lia.
      + apply NA. rewrite Ep, En. split; [lia| left; lia].
    - refine (madvise_dontneed_ok_intro _ _ _ SH_HI L2 _ _ _ _).
      + unfold SH_HI. cbn [fst]. rewrite Ep, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. lia.
      + unfold SH_HI. cbn [fst snd]. rewrite Ep, En, !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia. lia.
      + rewrite Rx, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MrsKeepA.region_free_app. apply andb_true_intro. split.
        * apply reserved_free_above. rewrite Ep. unfold SEGTOP_A. lia.
        * apply RXF. rewrite Ep, En. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.VDLO, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.MBASE_MIN, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.APC.RESX_BYTES. lia.
      + apply NA. rewrite Ep, En. split; [lia| right; lia]. }
  pose proof (fm_release s mm p len pb pe H0 Ha ltac:(lia) S2 Ht eq_refl eq_refl ltac:(lia) Ge47 HOK Hin SEP) as HR.
  set (mm1 := madvise_dontneed_next mm (Z_to_bv 64 pb) (Z_to_bv 64 (pe - pb))) in *.
  assert (V1 : m_vmmaps mm1 = m_vmmaps mm) by exact (mdl_madvise_vmmaps mm _ _).
  assert (Ea : bv_unsigned (Z_to_bv 64 p) = p) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (El : bv_unsigned (Z_to_bv 64 len) = len) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  assert (VM : vm_maps (m_vmmaps (rel_step mm (p, n))) = map_remove (vm_maps (m_vmmaps mm)) (Z_to_bv 64 p)).
  { change (rel_step mm (p, n)) with (NodesA_mm.mdl_munmap mm1 (Z_to_bv 64 p) (Z_to_bv 64 len)).
    rewrite NodesA_mm.mdl_munmap_vmmaps. cbn [vm_maps]. rewrite V1. reflexivity. }
  split; [|split; [|exact VM]].
  - exact (fm_item_rel s mm _ p n ltac:(lia) Ha ltac:(lia) Hok HR).
  - change (rel_step mm (p, n)) with (NodesA_mm.mdl_munmap mm1 (Z_to_bv 64 p) (Z_to_bv 64 len)) in VM |- *.
    split; [|split; [|split; [|split]]].
    + rewrite VM. unfold map_remove. apply filter_In. split; [exact L1|]. unfold SH_LO. cbn [fst].
      rewrite fm_bv_neq; [reflexivity| lia| lia| lia].
    + rewrite VM. unfold map_remove. apply filter_In. split; [exact L2|]. unfold SH_HI. cbn [fst].
      rewrite fm_bv_neq; [reflexivity| lia| lia| lia].
    + rewrite NodesA_mm.mdl_munmap_vmmaps. cbn [vm_reserved]. rewrite V1. exact R.
    + intros a' n' Hr. rewrite NodesA_mm.mdl_munmap_vmmaps. cbn [vm_noaccess]. rewrite V1, Ea, El.
      pose proof (proj1 Hr) as Hn'.
      rewrite (region_free_subtract_disjoint (vm_noaccess (m_vmmaps mm)) a' n' p (p + len)); [exact (NA a' n' Hr)| lia| lia| lia| lia|].
      destruct Hr as (_ & [(R1 & R2)|(R1 & R2)]); destruct H4 as [H4|H4]; lia.
    + (* map_remove keeps a sub-list, so the separation stays *)
      rewrite VM. apply (msep_sub _ _ SEP). intros x Hx. unfold map_remove in Hx. apply filter_In in Hx as [Hx _]. exact Hx.
Qed.

(** the chain: k releases, each chunk's map still there when its turn comes (distinct bases) *)
Lemma fm_chain : forall s cs mm, Forall CG cs -> List.NoDup (map fst cs) -> MC mm ->
  Forall (fun c => In (Z_to_bv 64 (fst c), Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c))) (vm_maps (m_vmmaps mm))) cs ->
  items_path s (length cs) mm (rel_all mm cs) /\ MC (rel_all mm cs).
Proof.
  intros s cs. induction cs as [|[p n] cs IH]; intros mm HG HN HM HI.
  - split; [apply ip_nil| exact HM].
  - inversion HG as [|? ? G1 G2]; subst. inversion HN as [|? ? N1 N2]; subst. inversion HI as [|? ? I1 I2]; subst.
    destruct (fm_step s mm p n G1 HM I1) as (P1 & M1 & V1).
    assert (I2' : Forall (fun c => In (Z_to_bv 64 (fst c), Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c)))
                                      (vm_maps (m_vmmaps (rel_step mm (p, n))))) cs).
    { rewrite Forall_forall in I2, G2 |- *. intros [q k] Hq. pose proof (I2 (q, k) Hq) as Iq.
      pose proof (G2 (q, k) Hq) as (Q0 & _ & Qn & Qt & _). pose proof G1 as (P0 & _ & Pn & Pt & _).
      cbn [fst snd] in *. rewrite V1. unfold map_remove. apply filter_In. split; [exact Iq|]. cbn [fst].
      assert (Hne : q <> p).
      { intros ->. apply N1. apply (in_map fst) in Hq. exact Hq. }
      pose proof (fm_smsz_facts k ltac:(lia)) as (K1 & _). pose proof (fm_smsz_facts n ltac:(lia)) as (K2 & _).
      rewrite fm_bv_neq; [reflexivity| lia| lia| exact Hne]. }
    destruct (IH (rel_step mm (p, n)) G2 N2 M1 I2') as (P2 & M2).
    split; [exact (ip_cons s (length cs) mm _ _ P1 P2)| exact M2].
Qed.

(** ** 5. the model after the chain: what each release keeps *)

Lemma madv_vmmaps : forall mm (a n : word), m_vmmaps (madvise_dontneed_next mm a n) = m_vmmaps mm.
Proof. intros mm a n. exact (mdl_madvise_vmmaps mm a n). Qed.

Lemma madv_lazy : forall mm (a n : word), m_vm_lazy (madvise_dontneed_next mm a n) = m_vm_lazy mm.
Proof. intros mm a n. exact (mdl_madvise_lazy mm a n). Qed.

Lemma madv_mat_nil : forall mm (a n : word), m_vm_materialized mm = [] ->
  m_vm_materialized (madvise_dontneed_next mm a n) = [].
Proof. intros mm a n H. pose proof (mdl_madvise_mat mm a n) as E. unfold mdl_madvise in E. rewrite E, H. reflexivity. Qed.

Lemma rel_step_maps : forall mm c,
  vm_maps (m_vmmaps (rel_step mm c)) = map_remove (vm_maps (m_vmmaps mm)) (Z_to_bv 64 (fst c)).
Proof.
  intros mm [p n]. unfold rel_step. cbn [fst snd]. rewrite NodesA_mm.mdl_munmap_vmmaps. cbn [vm_maps].
  rewrite madv_vmmaps. reflexivity.
Qed.

Lemma rel_step_frame : forall mm c, rt_frame mm (rel_step mm c).
Proof.
  intros mm [p n]. unfold rel_step. cbn [fst snd].
  set (m1 := madvise_dontneed_next mm _ _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_frameB.mdl_munmap_frame m1 (Z_to_bv 64 p) (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n))) as F2.
  assert (F1 : rt_frame mm m1).
  { pose proof (mdl_madvise_same mm (Z_to_bv 64 (rel_pb p)) (Z_to_bv 64 (rel_pe p (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) - rel_pb p))) as Hs.
    unfold m1. change (madvise_dontneed_next mm ?x ?y) with (mdl_madvise mm x y).
    unfold same_but_materialized in Hs. rewrite Hs. unfold rt_frame. repeat split; reflexivity. }
  unfold rt_frame in *. intuition congruence.
Qed.

Lemma rt_frame_trans : forall a b c, rt_frame a b -> rt_frame b c -> rt_frame a c.
Proof. intros a b c H1 H2. unfold rt_frame in *. intuition congruence. Qed.

Lemma rel_all_frame : forall cs mm, rt_frame mm (rel_all mm cs).
Proof.
  induction cs as [|c cs IH]; intros mm; cbn [rel_all].
  - unfold rt_frame. repeat split; reflexivity.
  - exact (rt_frame_trans _ _ _ (rel_step_frame mm c) (IH _)).
Qed.

Lemma rel_all_mat : forall cs mm, m_vm_materialized mm = [] -> m_vm_materialized (rel_all mm cs) = [].
Proof.
  induction cs as [|c cs IH]; intros mm H; cbn [rel_all]; [exact H|]. apply IH.
  destruct c as [p n]. unfold rel_step. cbn [fst snd]. rewrite NodesA_mm.mdl_munmap_mat, madv_mat_nil by exact H.
  reflexivity.
Qed.

Lemma rel_all_maps : forall cs mm e, In e (vm_maps (m_vmmaps (rel_all mm cs))) <->
  In e (vm_maps (m_vmmaps mm)) /\ Forall (fun c => bv_eqb (fst e) (Z_to_bv 64 (fst c)) = false) cs.
Proof.
  induction cs as [|c cs IH]; intros mm e; cbn [rel_all].
  - split; [intros H; split; [exact H| constructor]| intros (H & _); exact H].
  - rewrite IH, rel_step_maps. unfold map_remove. rewrite filter_In, Forall_cons_iff, negb_true_iff. tauto.
Qed.

(** the no-access and lazy cuts of a release, read pointwise: no well-formedness of the ledger is needed *)
Lemma iv_subtract_cov : forall (c sz : word) lo hi x, 0 <= lo -> lo <= hi -> hi < 2 ^ 64 ->
  BackingAlgebra.covered (iv_subtract c sz lo hi) x
  = BackingAlgebra.in_iv (c, sz) x && negb (BackingAlgebra.in_rng lo hi x).
Proof.
  intros c sz lo hi x H0 H1 H2.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.wrange c) as Hc. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.wrange sz) as Hs.
  unfold iv_subtract. cbv zeta.
  destruct (Z.ltb_spec (bv_unsigned c) lo) as [E1|E1];
    destruct (Z.ltb_spec hi (bv_unsigned c + bv_unsigned sz)) as [E2|E2];
    unfold BackingAlgebra.covered, BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S;
    cbn [app existsb fst snd]; rewrite ?OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia;
    repeat match goal with |- context [Z.leb ?x ?y] => destruct (Z.leb_spec x y) end;
    repeat match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end;
    cbn [negb andb orb]; first [reflexivity | exfalso; lia].
Qed.

Lemma cov_subtract : forall l lo hi x, 0 <= lo -> lo <= hi -> hi < 2 ^ 64 ->
  BackingAlgebra.covered (maps_subtract l lo hi) x = BackingAlgebra.covered l x && negb (BackingAlgebra.in_rng lo hi x).
Proof.
  induction l as [|[c sz] r IH]; intros lo hi x H0 H1 H2; [reflexivity|].
  cbn [maps_subtract]. rewrite BackingAlgebra.covered_app, (iv_subtract_cov c sz lo hi x H0 H1 H2), (IH lo hi x H0 H1 H2).
  change (BackingAlgebra.covered ((c, sz) :: r) x) with (BackingAlgebra.in_iv (c, sz) x || BackingAlgebra.covered r x).
  destruct (BackingAlgebra.in_iv (c, sz) x), (BackingAlgebra.covered r x), (BackingAlgebra.in_rng lo hi x); reflexivity.
Qed.

(** a release leaves the charge of every entry apart from the chunk *)
Lemma ent_chg_rel_step : forall mm c e, BackingAlgebra.iv_wf e ->
  (bv_unsigned (fst e) + bv_unsigned (snd e) <= fst c \/ fst c + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) <= bv_unsigned (fst e)) ->
  0 <= fst c -> 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) -> fst c + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) < 2 ^ 64 ->
  ent_chg (rel_step mm c) e = ent_chg mm e.
Proof.
  intros mm [p n] e We HD H0 Hl Ht. cbn [fst snd] in *.
  unfold ent_chg. rewrite <- !BackingAlgebra.maps_subtract_all_app_cuts.
  destruct (BackingAlgebra.live_msa (vm_noaccess (m_vmmaps (rel_step mm (p, n))) ++ m_vm_lazy (rel_step mm (p, n))) [e]
              (BackingAlgebra.ivs_wf_cons e [] We BackingAlgebra.ivs_wf_nil)) as [L1 _].
  destruct (BackingAlgebra.live_msa (vm_noaccess (m_vmmaps mm) ++ m_vm_lazy mm) [e]
              (BackingAlgebra.ivs_wf_cons e [] We BackingAlgebra.ivs_wf_nil)) as [L0 _].
  rewrite L1, L0. cbn [BackingAlgebra.sum_count]. unfold BackingAlgebra.iv_count. f_equal.
  apply BackingAlgebra.zcount_ext. intros x Hx. cbv beta.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.wrange (snd e)) as Rs.
  unfold BackingAlgebra.B, BackingAlgebra.S in Hx. rewrite Z2Nat.id in Hx by lia.
  unfold rel_step. cbn [fst snd]. rewrite NodesA_mm.mdl_munmap_vmmaps, NodesA_mm.mdl_munmap_lazy. cbn [vm_noaccess].
  rewrite madv_vmmaps, madv_lazy.
  rewrite !BackingAlgebra.covered_app, !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l by lia.
  rewrite !cov_subtract by lia.
  replace (BackingAlgebra.in_rng p (p + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) x) with false.
  - destruct (BackingAlgebra.covered (vm_noaccess (m_vmmaps mm)) x), (BackingAlgebra.covered (m_vm_lazy mm) x); reflexivity.
  - symmetry. unfold BackingAlgebra.in_rng.
    destruct (Z.leb_spec p x), (Z.ltb_spec x (p + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n)); cbn [andb]; [exfalso; lia| reflexivity| reflexivity| reflexivity].
Qed.

Lemma ent_chg_rel_all : forall cs mm e, BackingAlgebra.iv_wf e ->
  Forall (fun c => (bv_unsigned (fst e) + bv_unsigned (snd e) <= fst c \/ fst c + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) <= bv_unsigned (fst e))
                   /\ 0 <= fst c /\ 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) /\ fst c + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz (snd c) < 2 ^ 64) cs ->
  ent_chg (rel_all mm cs) e = ent_chg mm e.
Proof.
  induction cs as [|c cs IH]; intros mm e We HF; cbn [rel_all]; [reflexivity|].
  inversion HF as [|? ? (H1 & H2 & H3 & H4) HF']; subst.
  rewrite (IH _ e We HF'). exact (ent_chg_rel_step mm c e We H1 H2 H3 H4).
Qed.

End Rel.

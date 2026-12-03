(* w5b-carry (          ): A/RT_vgB.v, from W5A md5                                  *)
(*             ,                  , MALLOC (B): the bridges the 3 V node records use in place of the old (fds, fs)
   equality pair: the allocation steps of NodesA_mm keep [RT_vmgrow.vm_grow].
   - [mdl_mmap_rw_vg]: a fresh grant conses its entry and leaves the cuts alone (closed);
   - [mdl_fixed_vg]: a contained rw MAP_FIXED (flags50, never MAP_NORESERVE) keeps the map list and only SHRINKS the
     no-access and lazy cuts, so no entry's charge falls.  It needs [model_ivs_wf mo] (part of ARTM_A's artm_sys), which
     the record holds at its use site:             's tool names that local.
   Same section shape and argument order as NodesA_mm's mdl_*_fds lemmas (Variables mo a n).
   r3 (            ,           ;                  (a), the MR_clV fit gap): RT_vmgrow r2's vm_grow carries a third
   conjunct, vm_shkeep, so each bridge takes ONE more premise, the record's shadow fact:
   - [mdl_mmap_rw_vg]: [vm_outside] of the grant (grant_ok's conjunct 4): the new entry is no shadow map;
   - [mdl_fixed_vg]: [vm_outside_b] of the commit range: its no-access cut is disjoint from every shadow range
     ([shadow_cut_free], through W5D.MrsKeepA.region_free_subtract_disjoint), and the map list is kept. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import NodesA_mm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.MrsKeepA.
Import ListNotations.
Open Scope Z_scope.

(** r3: cutting a range that lies outside both shadow windows leaves region_free over a shadow range unchanged *)
Lemma shadow_cut_free : forall l (lo hi : Z) (x m : word), 0 <= lo -> lo <= hi -> hi < 2 ^ 64 ->
  vm_outside lo (hi - lo) -> vm_shadow (x, m) -> region_free (maps_subtract l lo hi) x m = region_free l x m.
Proof.
  intros l lo hi x m H0 H1 H2 HO Hs. unfold vm_shadow in Hs. cbv zeta in Hs. cbn [fst snd] in Hs.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.MrsKeepA.region_free_subtract_disjoint; [lia | lia | lia | lia |].
  unfold vm_outside in HO.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_lo,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_LOW_SHADOW_hi,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_lo,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.K_HIGH_SHADOW_hi in *.
  lia.
Qed.

Section VG.
Variables (mo : Model) (a n : word).

Lemma vg_charge_sem : forall m e, iv_wf e -> ent_charge m e
  = sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) [e].
Proof.
  intros m e We. unfold ent_charge. rewrite <- maps_subtract_all_app_cuts.
  apply (proj1 (live_msa _ [e] (ivs_wf_cons e [] We ivs_wf_nil))).
Qed.

(** r2: the grant's new entry is charged its full size when no no-access or lazy range covers it (the record holds
    both premises at its use site: iv_wf from lps's choose, the cover fact from ARTM_A's confined0 and sgrant_ok) *)
Lemma mdl_mmap_rw_vg : iv_wf (a, n) ->
  (forall x, in_iv (a, n) x = true -> covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x = false) ->
  vm_outside (bv_unsigned a) (bv_unsigned n) ->
  vm_grow mo (mdl_mmap_rw mo a n).
Proof.
  intros Wan Hcov HO. split; [unfold rt_frame; repeat split|]. split; [split|].
  - exists [(a, n)]. split; [reflexivity|]. intros e [<-|[]].
    rewrite (vg_charge_sem (mdl_mmap_rw mo a n) (a, n) Wan). cbn [sum_count]. unfold iv_count.
    pose proof (S_range (a, n)) as Rs.
    rewrite zcount_true.
    + rewrite Z2Nat.id by lia. unfold S. cbn [snd]. lia.
    + intros x Hx. rewrite Z2Nat.id in Hx by lia.
      change (vm_noaccess (m_vmmaps (mdl_mmap_rw mo a n))) with (vm_noaccess (m_vmmaps mo)).
      change (m_vm_lazy (mdl_mmap_rw mo a n)) with (m_vm_lazy mo).
      rewrite Hcov; [reflexivity|]. unfold in_iv, in_rng. apply andb_true_iff.
      split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  - intros e _. apply Z.le_refl.
  - apply (vm_shkeep_cons mo (mdl_mmap_rw mo a n) [(a, n)]); [reflexivity | |].
    + intros e [<-|[]]. exact (vm_outside_not_shadow a n HO).
    + intros x m _ H. exact H.
Qed.

Lemma mdl_fixed_vg : model_ivs_wf mo -> vm_outside_b (bv_unsigned a) (bv_unsigned n) ->
  vm_grow mo (mdl_fixed flags50 mo a n).
Proof.
  intros (WM & WN & WL & _) (HO & HB).
  split.
  { unfold rt_frame, mdl_fixed, with_mmap_replacement, with_mmap_backing. rewrite noreserve50. repeat split. }
  pose proof (mdl_fixed_vmmaps mo a n flags50) as EV. pose proof (mdl_fixed_lazy50 mo a n) as EL.
  split; [split|].
  - exists []. split; [rewrite EV; reflexivity | intros e []].
  - intros e He. pose proof (WM e He) as We.
    rewrite (vg_charge_sem mo e We), (vg_charge_sem (mdl_fixed flags50 mo a n) e We).
    rewrite EV, EL. unfold mmap_fixed_rw_next. cbn [vm_noaccess].
    pose proof (bv_unsigned_in_range 64 n) as Rn.
    destruct (maps_subtract_sem (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) WN
                ltac:(lia)) as (_ & _ & CN).
    destruct (maps_subtract_sem (m_vm_lazy mo) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) WL ltac:(lia))
      as (_ & _ & CL).
    apply sum_count_mono. intros x Hx. rewrite covered_app in *. rewrite CN, CL.
    destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x),
      (in_rng (bv_unsigned a) (bv_unsigned a + bv_unsigned n) x); cbn in *; congruence.
  - pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 n) as Rn.
    change (bv_modulus 64) with (2 ^ 64) in Ra, Rn.
    split.
    + intros e He _. rewrite EV in He. exact He.
    + intros x m Hs H. rewrite EV in H. unfold mmap_fixed_rw_next in H. cbn [vm_noaccess] in H.
      erewrite (shadow_cut_free _ (bv_unsigned a) (bv_unsigned a + bv_unsigned n) x m) in H;
        [exact H | lia | lia | lia | | exact Hs].
      replace (bv_unsigned a + bv_unsigned n - bv_unsigned a) with (bv_unsigned n) by lia. exact HO.
Qed.

End VG.

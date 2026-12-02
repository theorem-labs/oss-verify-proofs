(** * W5D.InvMainGlueA — A5 (      ,           ): main's facts for INV, from the start-up's PROVED layout.  NEW.
    At main (STARTM / ASTA at RT := RTA), the runtime state Σ has [layout_ok (lay Σ)] (rt_wf, inside ART_A) and the
    model has [ARTM_A Σ mo].  From those,        's entry counts and the limit (            vm_limit = lim_target), this
    file builds:
    - [AR_main]: the AsanRes instance at main, a_rb := l_SB (lay Σ), a_pab := l_PAB (lay Σ), its four facts from
      layout_ok (TL rider      proved start-up facts, never assumed);
    - [main_facts_glue]: W5D/InvMainA's [MainFacts] at that instance for any model with mo's address space and lazy
      ranges and nothing materialized (the top's clear_mat), with PRB := l_PRB (lay Σ) and RTOP := SEGTOP_A.
    Every field is a layout / ARTM_A fact; field 10 is r10d's form (<= alloc_top).
    r2 (                        , MRS r6's Z0): the model's VM maps record is [zmaps] of mo's (the top's clear_mat
    now drops mo's zero-size entries), not mo's own.  Every field reads the maps through a sublist-monotone fact (or
    the eager total, which a zero-size entry does not change), so each survives the filter (W5D/ZmapsA).
             (G18A, N-11-25, lps 7706): ARTM_A's reserved ledger is the image's ++ rx (the launch's vDSO pair); the
    mf_rsv field takes rx by [rsv_apart_grants] (the vehicle: [artm_mres]); Htot / Hlen are entry_counts' new bounds. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require BackingAlgebra.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanImages.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.InvMainA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ZmapsA.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module API := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanImages expanded *)
(* kitfix4 alias stage: Module APSd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(**        's entry count reads APS.sum_sizes; INV reads AsanPlacement.gw_sizes: the same sum *)
Lemma sum_sizes_gw : forall l, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.sum_sizes l = gw_sizes l.
Proof. induction l as [|e l IH]; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.APS.sum_sizes gw_sizes]; [reflexivity| rewrite IH; reflexivity]. Qed.

(** every image reservation ends at or below SEGTOP_A (AsanPlanImages.asan_res_hull; rta_psegs IS the image's
    loaded_segments) *)
Lemma res_below_segtop : forall e, In e (segments_reserved RtImageA.rta_psegs) ->
  bv_unsigned (fst e) + bv_unsigned (snd e) <= SEGTOP_A.
Proof.
  intros e He. pose proof (proj1 (Forall_forall _ _) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanImages.asan_res_hull e He) as [_ H]. exact H.
Qed.

(** r2: the entry sizes after dropping zero-size entries *)
Lemma gw_zfilter : forall r l, gw_sizes (r ++ List.filter zpos l) <= gw_sizes (r ++ l).
Proof.
  induction r as [|e r IH]; intros l; cbn [app gw_sizes].
  - induction l as [|e l IH]; cbn [List.filter gw_sizes]; [lia|].
    destruct (zpos e); cbn [gw_sizes]; [lia|]. pose proof (bv_unsigned_in_range 64 (snd e)). lia.
  - specialize (IH l). lia.
Qed.

Section Glue.
Variables (Σ : rtsA) (mo m : Model).
Hypothesis HL : layout_ok (lay Σ).
Hypothesis HA : ARTM_A Σ mo.
Hypothesis Hvm : m_vmmaps m = zmaps (m_vmmaps mo).
Hypothesis Hlz : m_vm_lazy m = m_vm_lazy mo.
Hypothesis Hmat : m_vm_materialized m = [].
Hypothesis Hea : eager_used mo <= 16519168.
Hypothesis Htot : gw_sizes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= 17729664598016 + 81920.
Hypothesis Hlen : (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= 24)%nat.
Hypothesis Hlim : vm_limit (m_vmmaps mo) = 2 ^ 39.

Local Notation L := (lay Σ).

(** r2: the record's fields, from Hvm *)
Lemma Em_maps : vm_maps (m_vmmaps m) = List.filter zpos (vm_maps (m_vmmaps mo)).
Proof using Hvm. rewrite Hvm. reflexivity. Qed.
Lemma Em_res : vm_reserved (m_vmmaps m) = vm_reserved (m_vmmaps mo).
Proof using Hvm. rewrite Hvm. reflexivity. Qed.
Lemma Em_noacc : vm_noaccess (m_vmmaps m) = vm_noaccess (m_vmmaps mo).
Proof using Hvm. rewrite Hvm. reflexivity. Qed.
Lemma Em_isp : vm_init_sp (m_vmmaps m) = vm_init_sp (m_vmmaps mo).
Proof using Hvm. rewrite Hvm. reflexivity. Qed.
Lemma Em_lim : vm_limit (m_vmmaps m) = vm_limit (m_vmmaps mo).
Proof using Hvm. rewrite Hvm. reflexivity. Qed.
Lemma Em_eager : eager_used m = eager_used mo.
Proof using Hvm Hlz.
  unfold eager_used, vm_backed_maps. rewrite Em_maps, Em_noacc, Hlz.
  exact (zfilter_live_msa _ _ (vm_maps (m_vmmaps mo))).
Qed.
Lemma Em_ivs : BackingAlgebra.model_ivs_wf mo -> BackingAlgebra.model_ivs_wf m.
Proof using Hvm Hlz.
  unfold BackingAlgebra.model_ivs_wf. rewrite Em_maps, Em_noacc, Hlz, Hvm. intros (W1 & W2).
  split; [intros q Hq; exact (W1 q (zfilter_incl (vm_maps (m_vmmaps mo)) q Hq))| exact W2].
Qed.
Lemma Em_grant : forall e, In e (vm_maps (m_vmmaps mo)) -> 0 < bv_unsigned (snd e) -> In e (vm_maps (m_vmmaps m)).
Proof using Hvm. intros e He Hp. rewrite Em_maps. exact (zfilter_in _ e He Hp). Qed.

Lemma lay_facts :
  l_sp0 L <= sp_window_hi
  /\ grant_ok L (l_PRB L) 0x2000011000 /\ l_SB L mod 2 ^ 16 = 0 /\ l_PRB L <= l_SB L <= l_PRB L + 2 ^ 16
  /\ grant_ok L (l_PAB L) 0x800000 /\ apart (l_PRB L) 0x2000011000 (l_PAB L) 0x800000 /\ maps0_ok L.
Proof using HL.
  destruct HL as ((_ & H1) & _ & _ & _ & H5 & H6 & H7 & H8 & _ & _ & _ & _ & _ & _ & H15 & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & H30 & _).
  exact (conj H1 (conj H5 (conj H6 (conj H7 (conj H8 (conj H15 H30)))))).
Qed.

Lemma lay_sb_al : l_SB L mod 2 ^ 16 = 0.
Proof using HL. pose proof lay_facts as (_ & _ & H & _). exact H. Qed.

Lemma lay_sb_rng : 0 < l_SB L /\ l_SB L + 2 ^ 37 <= 2 ^ 47.
Proof using HL.
  pose proof lay_facts as (Hsp & (G1 & _ & G3 & _) & _ & HS & _).
  clear - Hsp G1 G3 HS. unfold l_ACEIL, STACK_WIN, sp_window_hi in *. lia.
Qed.

Lemma lay_pab_al : l_PAB L mod 4096 = 0.
Proof using HL. pose proof lay_facts as (_ & _ & _ & _ & (_ & G2 & _) & _). exact G2. Qed.

Lemma lay_pab_rng : 0 < l_PAB L /\ l_PAB L + 0x800000 <= 2 ^ 47.
Proof using HL.
  pose proof lay_facts as (Hsp & _ & _ & _ & (G1 & _ & G3 & _) & _).
  clear - Hsp G1 G3. unfold l_ACEIL, STACK_WIN, sp_window_hi in *. lia.
Qed.

(** the instance at main *)
Definition AR_main : RtMSpecA.AsanRes :=
  ar_main (l_SB L) (l_PAB L) lay_sb_al lay_sb_rng lay_pab_al lay_pab_rng.

(** a start-up grant is a map of the model *)
Lemma in_maps_of_l0 : forall e, In e (l_maps0 L) -> In e (vm_maps (m_vmmaps mo)).
Proof.
  intros e He. destruct HA as (HP & _).
  assert (Hr : In e (rt_maps Σ)) by (unfold rt_maps; apply in_or_app; right; exact He).
  pose proof (Permutation_in _ (Permutation_sym HP) Hr) as Hf. apply filter_In in Hf. exact (proj1 Hf).
Qed.

Lemma grant_in : forall g, In g (startup_grants L) -> In (Z_to_bv 64 (fst g), Z_to_bv 64 (snd g)) (vm_maps (m_vmmaps mo)).
Proof.
  intros g Hg. apply in_maps_of_l0. pose proof lay_facts as (_ & _ & _ & _ & _ & _ & (HM & _)).
  exact (proj1 (Forall_forall _ _) HM g (in_or_app _ _ _ (or_introl Hg))).
Qed.

(**          (G18A): the launch's extra reserved entries (the lps 7706 vDSO pair, ARTM_A's rx) are apart from
    every map (ARTM_A's maps_res_apart:    's ARTM1, the launch fact cs_ok.co_mres), so from the R grant and the PAB
    grant.  [artm_mres] is the ONE place that reads the vehicle. *)
Lemma artm_mres : maps_res_apart mo.
Proof using HA.
  destruct HA as (_ & _ & _ & _ & HS). unfold artm_sys in HS. decompose [and] HS. assumption.
Qed.

Lemma rsv_apart_grants : forall e, In e (vm_reserved (m_vmmaps mo)) ->
  rsv_apart e (l_PRB L) 0x2000011000 /\ rsv_apart e (l_PAB L) 0x800000.
Proof using HA HL.
  intros e He. pose proof artm_mres as HM. unfold maps_res_apart in HM.
  pose proof lay_facts as (Hsp & (P1 & P2 & P3 & P4 & P5) & _ & _ & (Q1 & Q2 & Q3 & Q4 & Q5) & _ & _).
  unfold l_ACEIL, STACK_WIN, sp_window_hi in *.
  pose proof (grant_in (l_PRB L, 0x2000011000) ltac:(unfold startup_grants; left; reflexivity)) as GR.
  pose proof (grant_in (l_PAB L, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity)) as GP.
  pose proof (proj2 (proj1 (Forall_forall _ _) HM _ GR)) as AR.
  pose proof (proj2 (proj1 (Forall_forall _ _) HM _ GP)) as AP.
  pose proof (proj1 (Forall_forall _ _) AR e He) as A1.
  pose proof (proj1 (Forall_forall _ _) AP e He) as A2.
  unfold iv_apart in A1, A2. unfold rsv_apart. cbn [fst snd] in A1, A2.
  clear - Hsp P1 P3 Q1 Q3 A1 A2.
  rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l in A1, A2 by lia.
  lia.
Qed.

(**          (G18A): the mf_rsv field: the image's entries end at or below SEGTOP_A, the extra ones are apart *)
Lemma rsv_field : forall e, In e (vm_reserved (m_vmmaps m)) ->
  bv_unsigned (fst e) + bv_unsigned (snd e) <= SEGTOP_A
  \/ (rsv_apart e (l_PRB L) 0x2000011000 /\ rsv_apart e (l_PAB L) 0x800000).
Proof using HA HL Hvm.
  intros e He. rewrite Em_res in He. pose proof HA as (_ & (rx & Hres & _) & _).
  pose proof He as He0. rewrite Hres in He0. apply in_app_or in He0 as [He0|_].
  - left. exact (res_below_segtop e He0).
  - right. exact (rsv_apart_grants e He).
Qed.

Theorem main_facts_glue : MainFacts (AR__ := AR_main) m (l_PRB L) SEGTOP_A.
Proof.
  pose proof lay_facts as (Hsp & (P1 & P2 & P3 & P4 & P5) & HSBal & HSB & (Q1 & Q2 & Q3 & Q4 & Q5) & HAP & _).
  pose proof HA as (_ & HR & _ & _ & (HW & _ & HFOP & HISP & _)).
  unfold l_ACEIL, STACK_WIN, sp_window_hi in *.
  constructor.
  all: change (@RtMSpecA.a_rb AR_main) with (l_SB L); change (@RtMSpecA.a_pab AR_main) with (l_PAB L).
  - exact (Em_ivs HW).
  - exact Hmat.
  - unfold fop_apart in HFOP |- *. rewrite Em_maps. exact (zfilter_ForallOrdPairs _ _ HFOP).
  - apply Em_grant; [exact (grant_in (l_PRB L, 0x2000011000) ltac:(unfold startup_grants; left; reflexivity))|].
    cbn [snd]. vm_compute. reflexivity.
  - apply Em_grant; [exact (grant_in (l_PAB L, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity))|].
    cbn [snd]. vm_compute. reflexivity.
  - lia.
  - lia.
  - lia.
  - unfold apart in HAP. lia.
  - exact rsv_field.
  - unfold SEGTOP_A in *. lia.
  - unfold SEGTOP_A in *. lia.
  - unfold alloc_top, RtMSpecA.A_RSZ, RtMSpecA.A_PABSZ, stack_max_size. rewrite Em_isp, HISP. lia.
  - rewrite Em_eager. exact Hea.
  - rewrite Em_res, Em_maps. exact (Z.le_trans _ _ _ (gw_zfilter _ _) Htot).
  - rewrite Em_res, Em_maps. exact (Nat.le_trans _ _ _ (zfilter_length_app _ _) Hlen).
  - rewrite Em_lim, Hlim. lia.
Qed.

(** the same at ANY instance whose bases are the layout's (RtbArA's lay_link), e.g. AsmTopRtJ's Section AR *)
Theorem main_facts_glue_at : forall (AR : RtMSpecA.AsanRes),
  @RtMSpecA.a_rb AR = l_SB L -> @RtMSpecA.a_pab AR = l_PAB L ->
  MainFacts (AR__ := AR) m (l_PRB L) SEGTOP_A.
Proof.
  intros AR Ea Ep.
  pose proof lay_facts as (Hsp & (P1 & P2 & P3 & P4 & P5) & HSBal & HSB & (Q1 & Q2 & Q3 & Q4 & Q5) & HAP & _).
  pose proof HA as (_ & HR & _ & _ & (HW & _ & HFOP & HISP & _)).
  unfold l_ACEIL, STACK_WIN, sp_window_hi in *.
  constructor.
  all: try rewrite Ea; try rewrite Ep.
  - exact (Em_ivs HW).
  - exact Hmat.
  - unfold fop_apart in HFOP |- *. rewrite Em_maps. exact (zfilter_ForallOrdPairs _ _ HFOP).
  - apply Em_grant; [exact (grant_in (l_PRB L, 0x2000011000) ltac:(unfold startup_grants; left; reflexivity))|].
    cbn [snd]. vm_compute. reflexivity.
  - apply Em_grant; [exact (grant_in (l_PAB L, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity))|].
    cbn [snd]. vm_compute. reflexivity.
  - lia.
  - lia.
  - lia.
  - unfold apart in HAP. lia.
  - rewrite ?Ep. exact rsv_field.
  - unfold SEGTOP_A in *. lia.
  - unfold SEGTOP_A in *. lia.
  - unfold alloc_top, RtMSpecA.A_RSZ, RtMSpecA.A_PABSZ, stack_max_size. rewrite Em_isp, HISP. lia.
  - rewrite Em_eager. exact Hea.
  - rewrite Em_res, Em_maps. exact (Z.le_trans _ _ _ (gw_zfilter _ _) Htot).
  - rewrite Em_res, Em_maps. exact (Nat.le_trans _ _ _ (zfilter_length_app _ _) Hlen).
  - rewrite Em_lim, Hlim. lia.
Qed.
End Glue.

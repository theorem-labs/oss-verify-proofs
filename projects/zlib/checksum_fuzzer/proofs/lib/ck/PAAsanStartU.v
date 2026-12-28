(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: lines 65-66, 126-130, 133-138, 140, 145-155, 170-199, 223-302 and
   331-363 (of its text up to AI_init, the items that differ from the ASan ones of ck/PAAsanStart or name such an item),
   with AsanOK.AI written AIa, EquivPA.init_fds written asan_init_fds and one rewrite in AMI_init restated; and lines
   365-374 (AHAND_init, changed, here asan_start); the rest of that file is left out; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); its tactic inled is Local. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 4 comments are reworded. *)
(** * ck/PAAsanStartU: the ASan+UBSan walk's hand-off state meets [PALaws.AStart]

    [asan_start]: the allocator state and process model that the ASan+UBSan walk hands to the driver
    ([AS/MainEntryBoth.bmodel], at the placement facts [both_pure_facts]) meet [AStart] for [PAAsan.asan_laws], so
    [PALaws.progA_model_stmt] applies to the ASan+UBSan walk's driver tree.  It is [PAAsanStart.asan_start] for the
    ASan+UBSan image.

    ONE BASE.  The two ASan builds share their base modules: this file imports the ASan library's modules, and the three
    modules only the ASan+UBSan library has (MainFactsBoth, MainEntryBoth, BImg), so [PAAsan.asan_laws] and the PA*
    files apply as they are.

    Only the items that name [bsegs], [both_ledger], [both_pure_facts] or [bmodel], or such an item, are here; the
    others are [ck/PAAsanStart]'s.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem ITree Nodes.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore
  AsanMachineSteps_MmapAnswers NodesA.
Import AcctCore AsanMachineSteps_MmapAnswers.ModelX NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra AsanMainEntry.
Import BackingAlgebra AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree Stdio AsanCtrl
  AsanCtrlProps SizeHist AsanProgDeps AsanInv AsanModel.
Import STree Stdio AsanCtrl AsanCtrlProps SizeHist AsanProgDeps AsanInv AsanModel.AsanBudget.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PATot.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ProgA.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AllocatorLemma_PASemAndPALaws PAAsan PAAsanStart.
Import AllocatorLemma_PASemAndPALaws.PALaws PAAsan PAAsanStart.
Local Ltac zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** The start state and its invariant: the items that name the image *)


From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma pfact_In : forall V f, Forall (pfact_ok V) both_pure_facts -> In f both_pure_facts -> pfact_ok V f.
Proof. intros V f H Hin. rewrite Forall_forall in H. apply H, Hin. Qed.

Lemma pfact_find : forall V f, Forall (pfact_ok V) both_pure_facts -> existsb (pfact_eqb f) both_pure_facts = true -> pfact_ok V f.
Proof.
  intros V f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.
Lemma reserved_eval : map uns2 (segments_reserved bsegs) = [(65536, 135168); (200704, 425984); (626688, 8192); (634880, 5619712)].
Proof. vm_compute. reflexivity. Qed.

Definition resv_entries (V : nat -> Z) : list (word * word) :=
  flat_map (fun e => match e with LMap b n _ => [(wa (zv V b), wa n)] | LFog _ => [] end) both_ledger
  ++ segments_reserved bsegs.
Definition resv_of (V : nat -> Z) : list (Z * Z) := map iv_of (resv_entries V).
Lemma reserved_facts :
  Forall (fun e => bv_unsigned (fst e) + bv_unsigned (snd e) <= RES_HI) (segments_reserved bsegs)
  /\ zlen (segments_reserved bsegs) <= LEN0 /\ live_bytes (segments_reserved bsegs) <= RTOT0
  /\ Forall (fun e => 65536 <= bv_unsigned (fst e) /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= 6254592) (segments_reserved bsegs).
Proof.
  pose proof reserved_eval as E. split; [|split; [|split]].
  - apply (Forall_uns2 (fun q => fst q + snd q <= RES_HI)). rewrite E. unfold RES_HI. repeat constructor; cbn; lia.
  - unfold AsanInv.zlen. rewrite <- (length_map uns2), E. unfold LEN0. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  - rewrite live_bytes_uns2, E. unfold RTOT0. cbn -[Z.le Z.pow]. lia.
  - apply (Forall_uns2 (fun q => 65536 <= fst q /\ fst q + snd q <= 6254592)). rewrite E. repeat constructor; cbn; lia.
Qed.

Lemma placement_facts : forall V, Forall (pfact_ok V) both_pure_facts ->
  4295491576 <= V 208%nat <= 34326181871 /\ 0 <= V 209%nat <= 15 /\ 1527 <= V 226%nat <= 34359734272
  /\ (4096 * V 208%nat) mod 65536 = 4096 * V 209%nat
  /\ (0 <= V 6%nat <= 255 /\ 0 <= V 10%nat <= 7 /\ 4294901760 <= V 0%nat <= 4294967295)
  /\ 4096 * V 208%nat + PRIM_SZ <= 32768 * V 0%nat + 4096 * V 10%nat - 8388608
  /\ 4096 * V 226%nat + PTR_SZ <= 32768 * V 0%nat + 4096 * V 10%nat - 8388608.
Proof.
  intros V HP.
  pose proof (pfact_find V (PVar 208 4295491576 34326181871) HP ltac:(vm_compute; reflexivity)) as H1; cbn in H1.
  pose proof (pfact_find V (PVar 209 0 15) HP ltac:(vm_compute; reflexivity)) as H2; cbn in H2.
  pose proof (pfact_find V (PVar 226 1527 34359734272) HP ltac:(vm_compute; reflexivity)) as H3; cbn in H3.
  pose proof (pfact_find V (PRange (ZAdd (ZMul (ZLit (-4096)) (ZV 209)) (ZAnd (ZMul (ZLit 4096) (ZV 208)) (ZLit 65535))) 0 0) HP
                ltac:(vm_compute; reflexivity)) as H4.
  cbn -[Z.mul Z.add Z.land Z.modulo Z.le] in H4.
  pose proof (pfact_find V (PVar 6 0 255) HP ltac:(vm_compute; reflexivity)) as H6; cbn in H6.
  pose proof (pfact_find V (PVar 10 0 7) HP ltac:(vm_compute; reflexivity)) as H10; cbn in H10.
  pose proof (pfact_find V (PVar 0 4294901760 4294967295) HP ltac:(vm_compute; reflexivity)) as H0; cbn in H0.
  pose proof (pfact_find V (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) HP
                ltac:(vm_compute; reflexivity)) as D1. cbn -[Z.mul Z.add Z.le] in D1.
  pose proof (pfact_find V (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) HP
                ltac:(vm_compute; reflexivity)) as D2. cbn -[Z.mul Z.add Z.le] in D2.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split.
  { change 65535 with (Z.ones 16) in H4. rewrite Z.land_ones in H4 by lia. change (2^16) with 65536 in H4.
    pose proof (Z.mod_pos_bound (4096 * V 208%nat) 65536 ltac:(lia)) as B.
    set (u := (4096 * V 208%nat) mod 65536) in *.
    assert (Hv : (-4096 * V 209%nat + u) mod two64 = 0) by lia.
    apply Z.mod_divide in Hv; [| unfold two64; lia]. destruct Hv as [k Hk]. unfold two64 in Hk. lia. }
  split; [lia|]. unfold PRIM_SZ, PTR_SZ. lia.
Qed.

Lemma AMI_init : forall V sp fs mo,
  bmodel V sp fs mo -> Forall (pfact_ok V) both_pure_facts ->
  AMI (resv_of V) (atop_of sp) [] (ainit (a_space_beg0 V) (a_ptr_array0 V)) (MX mo []).
Proof.
  intros V sp fs mo HM HP. destruct (placement_facts V HP) as (F208 & F209 & F226 & FR & _ & _ & _).
  destruct HM as [Hh Hfds Hfs Hres Hlim Hbrk Hsbrk Htop Husp Hmaps Hkinds Hsep Hbnd Hlzb Hnawf Hnasub Htot Hnl Hab Hbud Halw Hnd Hmat
                  Hmres Hrdr].
  (* the reserved list is the image segments followed by the launch's tail rx (the vDSO pair) *)
  destruct Hres as (rx & Hres & Hrx & Hrxlen & Hrxsum & _).
  unfold AMI. rewrite m_vm_materialized_MX, m_vmmaps_MX, m_vm_lazy_MX. change (Pm (MX mo [])) with (Pm mo).
  destruct reserved_facts as (R1 & R2 & R3 & R4).
  set (ATOP := atop_of sp). assert (EA : ATOP = bv_unsigned sp - 8388608) by reflexivity. clearbody ATOP.
  assert (W1 : ivs_wf (vm_maps (m_vmmaps mo))).
  { apply (ivs_wf_of_bounds _ ATOP ltac:(lia)). eapply Forall_impl; [|exact Hbnd]. cbv beta. intros iv (_ & _ & _ & _ & _ & H). lia. }
  assert (W2 : ivs_wf (vm_noaccess (m_vmmaps mo))) by (apply (ivs_wf_of_bounds _ (2^64) ltac:(lia)); exact Hnawf).
  assert (W3 : ivs_wf (m_vm_lazy mo)).
  { apply (ivs_wf_of_bounds _ ATOP ltac:(lia)). eapply Forall_impl; [|exact Hlzb]. cbv beta. intros iv [_ H]. lia. }
  assert (END : forall b n, In (b, n) (vm_maps (m_vmmaps mo)) -> bv_unsigned b + bv_unsigned n <= ATOP
                             /\ (bv_unsigned b + bv_unsigned n <= 65536 \/ 6254592 <= bv_unsigned b)).
  { intros b n Hin. rewrite Forall_forall in Hbnd. destruct (Hbnd _ Hin) as (_ & _ & _ & _ & A5 & A6). cbn [fst snd] in A5, A6.
    unfold MainEntryBoth.BIMG_LO, MainEntryBoth.BIMG_HI in A5. lia. }
  split; [reflexivity|].
  split; [exact Hlim|].
  (* AMI's third conjunct is amodel's am_mres (cs_ok co_mres): AsanPlanSound.APS.iv_disjoint is wsep *)
  split. { eapply Forall_impl; [|exact Hmres]. cbv beta. intros iv H. eapply Forall_impl; [|exact H]. cbv beta.
           intros q Hq. exact Hq. }
  assert (L4 : length (segments_reserved bsegs) = 4%nat).
  { rewrite <- (length_map uns2 (segments_reserved bsegs)), reserved_eval. reflexivity. }
  assert (B4 : live_bytes (segments_reserved bsegs) = 6189056).
  { rewrite live_bytes_uns2, reserved_eval. reflexivity. }
  rewrite Hres.
  split. { unfold AsanInv.zlen, LEN0. rewrite length_app, L4. lia. }
  split. { rewrite live_bytes_app, B4, live_bytes_sum_sizes. unfold RTOT0. pose proof (sum_sizes_nonneg rx). lia. }
  split. { eapply Forall_impl; [|exact Hbnd]. cbv beta. intros iv (A1 & A2 & A3 & A4 & A5 & A6). unfold entry_ok. repeat split; try assumption. lia. }
  split; [exact W2|]. split; [exact W3|]. split; [apply ivs_sep_seps; exact Hsep|].
  split. { split; [unfold atop_ok, ACEIL, AsanInv.ATOP_MAX; lia|]. unfold alloc_top, stack_max_size. rewrite Htop. lia. }
  exists (vm_maps (m_vmmaps mo)). split; [rewrite app_nil_r; reflexivity|]. split.
  -
    cbn [ledger_den both_ledger] in Hmaps.
    pose proof (ledger_den_In V both_ledger _ Hmaps) as HIN. pose proof (ledger_den_length V both_ledger _ Hmaps) as HLEN.
    unfold START, ainit. cbn [a_space_beg a_ptr_array].
    assert (INL : forall b n k, In (LMap b n k) both_ledger -> In (went (zv V b, n)) (vm_maps (m_vmmaps mo))).
    { intros b n k H. exact (HIN b n k H). }
    Local Ltac inled := cbn [In both_ledger]; repeat (try (left; reflexivity); right).
    assert (INP : In (went (4096 * V 208%nat, PRIM_SZ)) (vm_maps (m_vmmaps mo))).
    { apply (INL (ZMul (ZLit 4096) (ZV 208)) _ AsanPlan.AP.KRW); inled. }
    assert (INQ : In (went (4096 * V 226%nat, PTR_SZ)) (vm_maps (m_vmmaps mo))).
    { apply (INL (ZMul (ZLit 4096) (ZV 226)) _ AsanPlan.AP.KNONELAZY); inled. }
    pose proof (END _ _ INP) as [EP _]. pose proof (END _ _ INQ) as [EQ HQ]. cbn [fst snd] in EP, EQ, HQ.
    rewrite !unsigned_lit in EP by (unfold PRIM_SZ; lia). rewrite !unsigned_lit in EQ by (unfold PTR_SZ; lia).
    rewrite !unsigned_lit in HQ by (unfold PTR_SZ; lia).
    split.
    { exists (4096 * V 208%nat). split; [exact INP|]. unfold a_space_beg0, PRIM_SZ, KHIGH in *. lia. }
    split; [exact INQ|].
    split; [unfold a_ptr_array0; lia|].
    split.
    { (* the image's reserved ranges by region_free_of_hull; the tail rx because the pointer array is a map and
         every map is apart from every reserved range (am_mres) *)
      unfold a_ptr_array0. rewrite region_free_app. apply andb_true_intro. split.
      - apply region_free_of_hull; [lia| unfold PTR_SZ; lia| unfold PTR_SZ in *; lia| exact R4| exact HQ].
      - apply region_free_of_wsep. intros e He.
        rewrite Forall_forall in Hmres. pose proof (Hmres _ INQ) as HD. rewrite Forall_forall in HD.
        rewrite Hres in HD. pose proof (HD e (in_or_app _ _ _ (or_intror He))) as HDe. unfold went in HDe. exact HDe. }
    split; [apply (INL (ZLit LS_LO) _ AsanPlan.AP.KRWLAZY); inled|].
    split; [apply (INL (ZLit GAP_LO) _ AsanPlan.AP.KNONELAZY); inled|].
    split; [apply (INL (ZLit HS_LO) _ AsanPlan.AP.KRWLAZY); inled|].
    split; [unfold AsanInv.zlen, LEN0; cbn [length both_ledger] in HLEN; lia|].
    split. { rewrite live_bytes_ivs_sum. rewrite ivs_sum_app in Htot. pose proof (ivs_sum_nonneg (vm_reserved (m_vmmaps mo))).
             unfold TOT0. unfold both_totsz in Htot. lia. }
    unfold resv_of, resv_entries. rewrite map_app. apply Forall_app. split.
    + apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as (e & <- & He). apply in_flat_map in He as (le & Hle & He).
      destruct le as [b n k|n]; [|destruct He]. destruct He as [<-|[]].
      exists (wa (zv V b), wa n). split; [apply in_app_iff; right; exact (INL b n k Hle)|]. unfold iv_of. cbn [fst snd]. lia.
    + apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as (e & <- & He).
      exists e. split; [apply in_app_iff; left; apply in_app_iff; left; exact He|]. unfold iv_of. cbn [fst snd]. lia.
  - rewrite commit_bytes_ainit, Z.add_0_r.
    assert (W4 : AsanCeil.init_sp_ok (m_vmmaps mo)) by (unfold AsanCeil.init_sp_ok, sp_window_lo; rewrite Htop; lia).
    pose proof (nonlazy_sum_count (MX mo []) eq_refl ltac:(split; [exact W1| split; [exact W2| split; [exact W3| rewrite m_vmmaps_MX; exact W4]]])) as NL.
    change (sum_count (Pm (MX mo [])) (vm_maps (m_vmmaps (MX mo [])))) with (sum_count (Pm mo) (vm_maps (m_vmmaps mo))) in NL.
    rewrite <- NL.
    rewrite (same_but_mat_nonlazy mo (MX mo []) (same_but_mat_MX mo [])). unfold EAGER0. unfold both_eager in Hnl. lia.
Qed.


Lemma space_beg0_facts : forall V, Forall (pfact_ok V) both_pure_facts ->
  a_space_beg0 V mod 65536 = 0 /\ 0 < a_space_beg0 V /\ a_ptr_array0 V mod 4096 = 0 /\ 0 < a_ptr_array0 V.
Proof.
  intros V HP. destruct (placement_facts V HP) as (F208 & F209 & F226 & FR & _). unfold a_space_beg0, a_ptr_array0.
  pose proof (Z.div_mod (4096 * V 208%nat) 65536 ltac:(lia)) as E. rewrite FR in E.
  split; [| split; [lia| split; [rewrite Z.mul_comm; apply Z_mod_mult| lia]]].
  replace (4096 * V 208%nat - 4096 * V 209%nat + 65536) with ((4096 * V 208%nat / 65536 + 1) * 65536) by lia.
  apply Z_mod_mult.
Qed.

Theorem AI_init : forall V sp fs mo,
  bmodel V sp fs mo -> Forall (pfact_ok V) both_pure_facts ->
  AIa [] (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) (MX mo [])
  /\ aps_so (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) = stdout_init
  /\ m_fds (MX mo []) = asan_init_fds /\ m_fs (MX mo []) = fs /\ m_halted (MX mo []) = None.
Proof.
  intros V sp fs mo HM HP. destruct (space_beg0_facts V HP) as (S1 & S2 & S3 & S4).
  pose proof (AMI_init V sp fs mo HM HP) as HAMI. pose proof (bm_halted _ _ _ _ HM) as Hh. pose proof (bm_fds _ _ _ _ HM) as Hfds. pose proof (bm_fs _ _ _ _ HM) as Hfs.
  split; [| split; [reflexivity| split; [rewrite m_fds_MX; exact Hfds| split; [rewrite m_fs_MX; exact Hfs| rewrite m_halted_MX; exact Hh]]]].
  unfold AIa, aps_init. cbn [aps_m aps_resv aps_atop]. split.
  { split; [apply AINV_init; assumption|]. rewrite CH_ainit. exact HAMI. }
  split. { unfold live_pairs, ainit. cbn [a_live]. rewrite map_to_list_empty. reflexivity. }
  split; [unfold Q_CACHE; cbn; lia|]. split; [unfold Q_MAX; cbn; lia|].
  split; [| rewrite m_halted_MX; exact Hh].
  rewrite strip_MX. apply minv_fds3.
  - rewrite m_fds_strip. exact Hfds.
  - apply m_tid_strip.
  - reflexivity.
  - reflexivity.
  - change (m_vmmaps (strip mo)) with (m_vmmaps mo). rewrite (bm_top _ _ _ _ HM). pose proof (bm_usp _ _ _ _ HM). unfold sp_window_lo, sp_window_hi. lia.
  - (* amodel's am_rdr; strip keeps the process state *)
    change (m_channel_reader (strip mo)) with (m_channel_reader mo). exact (bm_rdr _ _ _ _ HM).
Qed.

(** ** The start state *)

(** The start state meets [AStart] (as [PAAsanStart.asan_start] for ASan). *)
Theorem asan_start : forall rsA V sp inp mo,
  bmodel V sp (in_fs inp) mo -> Forall (pfact_ok V) both_pure_facts ->
  AStart AAllocAsan nstepA PhiA asan_laws rsA inp
         (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) (MX mo [])
  /\ m_fds (MX mo []) = asan_init_fds.
Proof.
  intros rsA V sp inp mo HM HP. destruct (AI_init V sp (in_fs inp) mo HM HP) as (H1 & H2 & H3 & H4 & _).
  split; [| exact H3].
  unfold AStart. split; [exact H1|]. split; [exact H2|]. split; [rewrite H3; exact fds_ok_init|].
  split; [exact H4|]. split.
  { cbn [al_cost asan_laws]. unfold aps_init. cbn [aps_m]. rewrite acost_ainit0. lia. }
  apply tglob_trivial. intros; exact I.
Qed.

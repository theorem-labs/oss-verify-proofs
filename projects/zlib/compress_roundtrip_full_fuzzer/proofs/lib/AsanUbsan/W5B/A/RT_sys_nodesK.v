(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_sys_nodesK.v, from W5A md5                                  *)
(*                        , FREE of the RT frame: K copies of the munmap and madvise node records.  Each is its
(* kreplay_r: registers renamed (both-p3) *)
   RT_sys_munmap / RT_sys_madvise record, edited by                         the binder HPMc : fdfs_only PMc becomes
   HPMc : vmkeep_stable PMc (RT_vmkeep), munmap's one use passes RT_vmkeep.mdl_munmap_keep mo a n Hwf (Hwf the
   record's own local model_ivs_wf mo) in place of the old (fds, fs) pair, madvise's record never applies HPMc, and
   the root casts name the RT_sys_stmtK statements.  Re-encoded template-free (inline globals only). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS Asan.Lib.NodesA Asan.Lib.NodesA_mm Asan.Lib.NodesA_madv Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frameB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_fixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_munmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_madvise.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.

Ltac2 kr_t_RT_sys_nodesK () := "".

Theorem munmap_okK : munmap_nodeK.
Proof.
  (*         (G23): re-derived by tactic; the stored proof no longer fit ARTM_A; this is munmap_ok's proof with its one PMc step on vmkeep_stable. Statement unchanged. *)
  intros Σ Σ' PMc Pm K mb len HPMc _ EL Eaw Hsm Hperm' Heg HL Haw Heg38 Hlen Hlal Hmb0 Hal Hend Hm.
  assert (EA : rtA_allow Σ' = rtA_allow Σ) by (unfold rtA_allow; rewrite Eaw, EL; reflexivity).
  unfold ASTA. cbn [rt_allow ARTM RTA]. rewrite EA.
  pose proof HL as HL'. unfold layout_ok in HL'. destruct HL' as ((Hsp1 & Hsp2) & _).
  unfold l_ACEIL, STACK_WIN, sp_window_lo, sp_window_hi in *.
  assert (Hrd : page_round_up_Z len = len) by (apply AllocSim.page_round_up_Z_aligned; [lia| unfold page_size; exact Hlal]).
  pose proof (A_bytes_rtA_allow Σ HL Haw) as HAB. unfold CREDIT0 in HAB.
  apply (ast_munmap RtImageB.rtb_psegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) Pm (fun mo => ARTM_A Σ mo /\ PMc mo)
           K (fun mo => ARTM_A Σ' mo /\ PMc mo) mb len).
  - lia.
  - exact Hmb0.
  - unfold page_size. exact Hal.
  - rewrite Hrd. unfold TASK_SIZE. lia.
  - intros ms HPm. destruct (Hm ms HPm) as (S1 & S2 & S3 & S4). rewrite Hrd. repeat (split; [assumption|]). exact S4.
  - intros mo (HA & HPc). pose proof HA as (Hperm & Eres & Elim & Heu & (Hwf & Hlz & Hsep & Hisp & Hcf & Hsl & Hzb & Hnp & Hmr & Hthp)).
    rewrite Hrd.
    assert (Eua : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
    assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
    assert (HinR : In (Z_to_bv 64 mb, Z_to_bv 64 len) (rt_maps Σ)) by (unfold rt_maps; apply in_or_app; left; exact Hsm).
    assert (Hin : In (Z_to_bv 64 mb, Z_to_bv 64 len) (vm_maps (m_vmmaps mo))) by exact (artm_in_maps Σ mo _ HA HinR).
    assert (HsepR : ForallOrdPairs iv_apart (rt_maps Σ)) by exact (FOP_perm _ iv_apart_sym _ _ Hperm (FOP_filter _ vpos _ Hsep)).
    assert (Hnc : forall x, bv_unsigned (Z_to_bv 64 mb) <= x < bv_unsigned (Z_to_bv 64 mb) + bv_unsigned (Z_to_bv 64 len) ->
                  covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x = false).
    { intros x Hx. destruct (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x) eqn:Hc; [|reflexivity].
      exfalso. pose proof (Hcf x Hc) as H0. unfold covered in H0. apply existsb_exists in H0 as (q & Hq & Hqx).
      unfold rt_maps in HsepR. pose proof (FOP_app_cross _ _ _ HsepR _ q Hsm Hq) as D.
      unfold in_iv, in_rng, B, S in Hqx. apply andb_prop in Hqx as [Q1 Q2]. apply Z.leb_le in Q1. apply Z.ltb_lt in Q2.
      unfold iv_apart in D. cbn [fst snd] in D. lia. }
    split; [exact Hwf|].
    split.
    { unfold map_has. apply existsb_exists. exists (Z_to_bv 64 mb, Z_to_bv 64 len). split; [exact Hin|].
      cbn [fst snd]. rewrite !bv_eqb_refl. reflexivity. }
    split.
    { rewrite overlap_sum_zero; [unfold E0_MAX, VMLIMIT, EAGER_MAX, AL0_MAX, AMAIN_MAX in *; lia|].
      apply Forall_forall. intros q Hq. apply filter_In in Hq as [Hq Hb]. apply negb_true_iff in Hb.
      assert (Hne : q <> (Z_to_bv 64 mb, Z_to_bv 64 len)) by (intros ->; cbn [fst] in Hb; rewrite bv_eqb_refl in Hb; discriminate).
      destruct (FOP_In_apart _ _ _ _ Hsep Hq Hin Hne) as [D|D]; unfold iv_apart in D; cbn [fst snd] in D; rewrite Eua, Eul in D;
        unfold B, S; lia. }
    split.
    +
      split.
      { rewrite mdl_munmap_vmmaps. cbn [vm_maps]. rewrite filter_map_remove.
        exact (Permutation_trans (Permutation_map_remove _ _ _ Hperm) (Permutation_sym Hperm')). }
      split; [rewrite mdl_munmap_vmmaps; cbn [vm_reserved]; exact Eres|].
      split; [rewrite mdl_munmap_vmmaps; cbn [vm_limit]; exact Elim|].
      split.
      { pose proof (eager_munmap_exact mo _ _ Hwf Hsep Hin ltac:(rewrite Eul; lia) Hnc) as Hle. rewrite Eul in Hle. lia. }
      pose proof Hwf as (Wm & Wn & Wl & _).
      split; [apply model_ivs_wf_munmap; exact Hwf|].
      split; [exact (lazy_in_maps_munmap' mo _ _ Hwf Hlz Hsep Hin ltac:(rewrite Eul; lia))|].
      split; [rewrite mdl_munmap_vmmaps; cbn [vm_maps]; apply FOP_filter; exact Hsep|].
      split; [rewrite mdl_munmap_vmmaps; cbn [vm_init_sp]; rewrite EL; exact Hisp|].
      split.
      { intros z Hz. rewrite EL. apply Hcf. rewrite mdl_munmap_vmmaps, mdl_munmap_lazy in Hz.
        cbn [vm_noaccess] in Hz. rewrite covered_app in Hz |- *. rewrite Eua, Eul in Hz.
        apply orb_true_iff in Hz as [Hz|Hz]; apply orb_true_iff;
          [left; refine (covered_subtract_le _ _ _ _ Wn _ Hz); lia | right; refine (covered_subtract_le _ _ _ _ Wl _ Hz); lia]. }
      split.
      { apply (shadow_lazy_cut_nc mo _ mb (mb + len) Hwf ltac:(lia) Hal ltac:(rewrite Z.add_mod, Hal, Hlal by lia; reflexivity) Hsl).
        - rewrite mdl_munmap_lazy, Eua, Eul. reflexivity.
        - rewrite mdl_munmap_vmmaps. cbn [vm_noaccess]. rewrite Eua, Eul. reflexivity.
        - intros x Hx. pose proof (Hnc x ltac:(rewrite Eua, Eul; lia)) as C. rewrite covered_app in C.
          apply orb_false_iff in C as [_ C]. exact C. }
      split; [unfold maps_zbound; rewrite mdl_munmap_vmmaps; cbn [vm_maps]; exact (zbound_map_remove _ _ Hzb)|].
      split; [apply NodesA_madv.noaccess_pos_munmap; [exact Hwf| exact Hnp]|].
      split; [unfold maps_res_apart; rewrite mdl_munmap_vmmaps; cbn [vm_maps vm_reserved]; apply Forall_map_remove; exact Hmr | rewrite EL; exact Hthp].
    + apply (HPMc mo); [apply mdl_munmap_keep; exact Hwf| exact HPc].
  - (*          the lps munmap cut (maps_subtract) of the whole entry is map_remove of it: every entry is non-empty (RT_rep.maps_res_apart) and the entries are apart (artm_sys). *)
    intros mo (HA & _). pose proof HA as (_ & _ & _ & _ & (Hwf & _ & Hsep & _ & _ & _ & _ & _ & Hmr & _)).
    rewrite Hrd.
    assert (Eua : bv_unsigned (Z_to_bv 64 mb) = mb) by (apply unsigned_lit; lia).
    assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
    assert (HinR : In (Z_to_bv 64 mb, Z_to_bv 64 len) (rt_maps Σ)) by (unfold rt_maps; apply in_or_app; left; exact Hsm).
    pose proof (artm_in_maps Σ mo _ HA HinR) as Hin.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.MmapSim.maps_subtract_exact (vm_maps
      (m_vmmaps mo)) (Z_to_bv 64 mb) (Z_to_bv 64 len)) as X.
    rewrite Eua, Eul in X. apply X; clear X.
    + lia.
    + intros b s Hbs. exact (proj1 (proj1 (Forall_forall _ _) Hmr _ Hbs)).
    + intros b s Hbs Eb. destruct (bv_eqb s (Z_to_bv 64 len)) eqn:Es; [apply bv_eqb_eq in Es; exact Es|]. exfalso.
      assert (Hne : (b, s) <> (Z_to_bv 64 mb, Z_to_bv 64 len)) by (intros H; injection H as H1 H2; subst s; rewrite bv_eqb_refl in Es; discriminate).
      pose proof (proj1 (proj1 (Forall_forall _ _) Hmr _ Hbs)) as Ps. cbn [snd] in Ps.
      destruct (FOP_In_apart _ _ _ _ Hsep Hbs Hin Hne) as [D|D]; unfold iv_apart in D; cbn [fst snd] in D; subst b; rewrite Eua, Eul in D; lia.
    + intros b s Hbs Hb. assert (Hne : (b, s) <> (Z_to_bv 64 mb, Z_to_bv 64 len)) by (intros H; injection H as H1 H2; exact (Hb H1)).
      destruct (FOP_In_apart _ _ _ _ Hsep Hbs Hin Hne) as [D|D]; unfold iv_apart in D; cbn [fst snd] in D; rewrite Eua, Eul in D; lia.
Qed.

Theorem madvise_okK : madvise_nodeK.
Proof.
  (*         (G23): re-derived by tactic; the stored proof no longer fit ARTM_A; this is madvise_ok's proof, which never uses its PMc premise. Statement unchanged. *)
  intros Σ PMc Pm K PB PE HPMc HPMs HL HPBal HPEal HPBE Hwin Hcov Hm.
  unfold ASTA. cbn [rt_allow ARTM RTA].
  unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hwin.
  set (len := PE - PB) in *.
  assert (Hlen : 0 < len) by (unfold len; lia).
  assert (Hlal : len mod page_size = 0)
    by (unfold page_size, len; first [lia | apply Z.mod_divide in HPBal, HPEal; try lia; apply Z.mod_divide; [lia|]; apply Z.divide_sub_r; assumption]).
  assert (Hrd : page_round_up_Z len = len) by (apply AllocSim.page_round_up_Z_aligned; [lia| unfold page_size; exact Hlal]).
  pose proof (maps0_shadow _ HL) as (HE2 & HE4).
  apply (ast_madvise_dontneed_ms RtImageB.rtb_psegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) Pm (fun mo => ARTM_A Σ mo /\ PMc mo)
           K (fun mo => ARTM_A Σ mo /\ PMc mo) PB len).
  - lia.
  - lia.
  - unfold page_size. exact HPBal.
  - rewrite Hrd. unfold len. lia.
  - intros p H1 H2. rewrite Hrd in H2. apply Hcov; [exact H1| unfold len in H2; lia].
  - apply mat_stable_and; [apply rta_mat_stable| exact HPMs].
  - intros ms HPm. destruct (Hm ms HPm) as (S1 & S2 & S3 & S4 & S5). rewrite Hrd. repeat (split; [assumption|]). exact S5.
  - intros mo (HA & HPc). pose proof HA as (Hperm & Eres & Elim & Heu & (Hwf & Hlz & Hsep & Hisp & Hcf & Hsl & Hzb & Hnp & Hmr & _)).
    rewrite Hrd. split; [|split; [exact HA| exact HPc]].
    assert (Eua : bv_unsigned (Z_to_bv 64 PB) = PB) by (apply unsigned_lit; lia).
    assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
    assert (Hin : exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= PB /\ PB + len <= bv_unsigned (fst e) + bv_unsigned (snd e)).
    { destruct Hwin as [W|W].
      - eexists. split; [exact (artm_in_maps Σ mo _ HA (l_maps0_in_rt_maps Σ _ HE2))|].
        cbn [fst snd]. rewrite !unsigned_lit by lia. unfold len. lia.
      - eexists. split; [exact (artm_in_maps Σ mo _ HA (l_maps0_in_rt_maps Σ _ HE4))|].
        cbn [fst snd]. rewrite !unsigned_lit by lia. unfold len. lia. }
    destruct Hin as (e & He & He1 & He2).
    apply (madvise_dontneed_ok_intro _ _ _ e He); rewrite ?Eua, ?Eul; [exact He1| exact He2| |].
    + apply (res_free_in_map _ e _ _ (proj2 (proj1 (Forall_forall _ _) Hmr _ He))); rewrite ?Eua, ?Eul; lia.
    + apply region_free_noaccess_of_uncovered; [exact Hnp| rewrite Eul; exact Hlen| rewrite Eua, Eul; unfold len; lia|].
      intros a Ha. rewrite Eua, Eul in Ha.
      refine (proj2 (Hsl a _)). unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi. unfold len in Ha. lia.
Qed.


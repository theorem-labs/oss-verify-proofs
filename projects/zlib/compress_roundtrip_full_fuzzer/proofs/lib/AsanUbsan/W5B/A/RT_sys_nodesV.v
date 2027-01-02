(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (PURE): from                       md5           *)
(* w5b-carry (          ): A/RT_sys_nodesV.v, from W5A md5                                  *)
(*                         (             note-1308 s3), MALLOC (B) of the RT frame: V copies of the three allocation
(* kreplay_r: registers renamed (both-p3) *)
   node records.  Each is its RT_sys_fixed / RT_sys_grant record, edited by                         the binder
   HPMc : fdfs_only PMc becomes HPMc : vmgrow_stable PMc, its one use passes RT_vgB's bridge in place of the old
   (fds, fs) equality pair (mdl_fixed_vg mo A L Hwf, with Hwf the record's own local model_ivs_wf mo; mdl_mmap_rw_vg
   mo a n), and the root cast names the RT_sys_stmtV statement.  Re-encoded template-free (inline globals only).
   r3 (            ,           ;           s2, the vm_grow REPLACE): each record's ONE bridge use takes one more
   argument, its shadow fact (fixed_sh / fixed_pab_sh / grant_sh below, over the record's own locals), added by
               's                         on r2's literals (re-decode exact); nothing else changes. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS Asan.Lib.NodesA Asan.Lib.NodesA_mm Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.AS.AsanTablesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.AS.AsanPlanImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.AS.AsanNodesMmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.AllocSim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_fixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_munmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_grant.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vgB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.P04.Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.P04.MmapComplete.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.

Ltac2 kr_t_RT_sys_nodesV () := "".

(** r3: the fixed commits' shadow fact for RT_vgB r3's mdl_fixed_vg, from the record's locals: the commit range lies
    inside [l_SB, l_SB + 2^37), inside the PRB grant (layout_ok: l_PRB <= l_SB <= l_PRB + 2^16), whose grant_ok gives
    conjunct 4 and the ceiling l_ACEIL = l_sp0 - STACK_WIN below sp_window_hi; the PAB commit lies inside the PAB
    grant [l_PAB, l_PAB +         ). *)
Lemma fixed_sh : forall (Sg : rtsA) (addr len : Z), layout_ok (lay Sg) -> l_SB (lay Sg) <= addr ->
  addr + len <= l_SB (lay Sg) + 2 ^ 37 -> 0 < len ->
  bv_unsigned (Z_to_bv 64 addr) = addr -> bv_unsigned (Z_to_bv 64 len) = len ->
  vm_outside_b (bv_unsigned (Z_to_bv 64 addr)) (bv_unsigned (Z_to_bv 64 len)).
Proof.
  intros Sg addr len HL HSB Hend Hlen Eua Eul. rewrite Eua, Eul.
  destruct HL as ((Hs1 & Hs2) & _ & _ & _ & (Gp0 & _ & Gce & G4 & _) & _ & (HB1 & HB2) & _).
  unfold vm_outside_b, vm_outside, l_ACEIL, STACK_WIN, sp_window_hi in *. split; [|lia].
  destruct G4 as [G4|G4]; [left | right]; lia.
Qed.

Lemma fixed_pab_sh : forall (Sg : rtsA) (addr len : Z), layout_ok (lay Sg) -> l_PAB (lay Sg) <= addr ->
  addr + len <= l_PAB (lay Sg) + 0x800000 -> 0 < len ->
  bv_unsigned (Z_to_bv 64 addr) = addr -> bv_unsigned (Z_to_bv 64 len) = len ->
  vm_outside_b (bv_unsigned (Z_to_bv 64 addr)) (bv_unsigned (Z_to_bv 64 len)).
Proof.
  intros Sg addr len HL HSB Hend Hlen Eua Eul. rewrite Eua, Eul.
  destruct HL as ((Hs1 & Hs2) & _ & _ & _ & _ & _ & _ & (Gp0 & _ & Gce & G4 & _) & _).
  unfold vm_outside_b, vm_outside, l_ACEIL, STACK_WIN, sp_window_hi in *. split; [|lia].
  destruct G4 as [G4|G4]; [left | right]; lia.
Qed.

Theorem fixed_commit_okV : fixed_commit_nodeV.
Proof.
  (*         (G23,     item 2): re-derived by tactic; the stored proof no longer fit ARTM_A (ARTM1); this is RT_sys_fixed.fixed_commit_ok's proof with its one PMc step on vmgrow_stable (RT_vgB.mdl_fixed_vg + the shadow fact above, the header's recipe). Statement unchanged. *)
  intros Σ Σ' PMc Pm K addr len HPMc _ EL Es Enr Eaw Heg Heg38 HL Haw Hlen Hlal Hal HSB Hend Hm.
  assert (EA : rtA_allow Σ' = rtA_allow Σ) by (unfold rtA_allow; rewrite Eaw, EL; reflexivity).
  assert (EM : rt_maps Σ' = rt_maps Σ) by (unfold rt_maps; rewrite Es, EL; reflexivity).
  unfold ASTA. cbn [rt_allow ARTM RTA]. rewrite EA.
  pose proof (maps0_prb _ HL) as HM0.

  pose proof HL as HL'. unfold layout_ok in HL'.
  destruct HL' as ((Hsp1 & Hsp2) & _ & _ & _ & (P1 & P2 & P3 & P4 & P5) & _ & (HSB1 & HSB2) & _).
  unfold l_ACEIL, STACK_WIN, sp_window_lo, sp_window_hi, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  assert (Hrd : page_round_up_Z len = len) by (apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.AllocSim.page_round_up_Z_aligned; [lia| unfold
    page_size; exact Hlal]).
  pose proof (A_bytes_rtA_allow Σ HL Haw) as HAB. unfold CREDIT0 in HAB.
  apply (ast_mmap_fixed_commit RtImageB.rtb_psegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) Pm (fun mo => ARTM_A Σ mo /\ PMc mo)
           K (fun mo => ARTM_A Σ' mo /\ PMc mo) addr len).
  - lia.
  - lia.
  - unfold page_size. exact Hal.
  - intros ms HPm. destruct (Hm ms HPm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7). rewrite Hrd.
    repeat (split; [assumption|]). exact S7.
  - intros mo (HA & HPc). pose proof HA as (Hperm & Eres & Elim & Heu & (Hwf & Hlz & Hsep & Hisp & Hcf & Hsl & Hzb & Hnp & Hmr & Hthp)).
    rewrite Hrd.
    assert (Eua : bv_unsigned (Z_to_bv 64 addr) = addr) by (apply unsigned_lit; lia).
    assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
    assert (Hin7 : In (Z_to_bv 64 (l_PRB (lay Σ)), Z_to_bv 64 0x2000011000) (vm_maps (m_vmmaps mo)))
      by (apply (artm_in_maps Σ mo _ HA), l_maps0_in_rt_maps; exact HM0).
    assert (E7a : bv_unsigned (Z_to_bv 64 (l_PRB (lay Σ))) = l_PRB (lay Σ)) by (apply unsigned_lit; lia).
    assert (E7n : bv_unsigned (Z_to_bv 64 0x2000011000) = 0x2000011000) by (apply unsigned_lit; lia).
    assert (Hov : overlap_sum (vm_maps (m_vmmaps mo)) addr (addr + len) <= len).
    { pose proof (overlap_sum_seps_in (vm_maps (m_vmmaps mo)) addr (addr + len) _ Hsep Hin7) as Hov.
      unfold B, S in Hov. cbn [fst snd] in Hov. rewrite E7a, E7n in Hov. specialize (Hov ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
    split; [exact Hwf|].
    split; [unfold alloc_top, stack_max_size; rewrite Hisp; lia|].
    split; [apply (res_free_in_map _ _ _ _ (proj2 (proj1 (Forall_forall _ _) Hmr _ Hin7))); cbn [fst snd]; rewrite ?Eua, ?Eul, ?E7a, ?E7n; lia|].
    split; [apply (map_contains_intro _ _ _ _ Hin7); cbn [fst snd]; rewrite ?Eua, ?Eul, ?E7a, ?E7n; lia|].
    split; [unfold E0_MAX, VMLIMIT, EAGER_MAX, AL0_MAX, AMAIN_MAX in *; lia|].
    split.
    +
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; rewrite EM; exact Hperm|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_reserved]; exact Eres|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_limit]; exact Elim|].
      split.
      { pose proof (eager_used_fixed50_le mo (Z_to_bv 64 addr) (Z_to_bv 64 len) Hwf) as Hle. rewrite Eua, Eul in Hle. lia. }

      pose proof Hwf as (Wm & Wn & Wl & _).
      split; [apply model_ivs_wf_fixed; [exact Hwf| rewrite Eua, Eul; lia]|].
      split; [apply (lazy_in_maps_fixed50 mo _ _ Hwf Hlz)|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; exact Hsep|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_init_sp]; rewrite EL; exact Hisp|].
      split.
      { intros z Hz. rewrite EL. apply Hcf. rewrite mdl_fixed_vmmaps, mdl_fixed_lazy50 in Hz. unfold mmap_fixed_rw_next in Hz.
        cbn [vm_noaccess] in Hz. rewrite covered_app in Hz |- *. rewrite Eua, Eul in Hz.
        apply orb_true_iff in Hz as [Hz|Hz]; apply orb_true_iff;
          [left; refine (covered_subtract_le _ _ _ _ Wn _ Hz); lia | right; refine (covered_subtract_le _ _ _ _ Wl _ Hz); lia]. }
      split.
      { apply (shadow_lazy_cut mo _ addr (addr + len) Hwf ltac:(lia) Hsl).
        - rewrite mdl_fixed_lazy50, Eua, Eul. reflexivity.
        - rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite Eua, Eul. reflexivity.
        - unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia. }

      split; [unfold maps_zbound; rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; exact Hzb|].
      split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_madv.noaccess_pos_fixed;
        [exact Hwf| exact Hnp]|]. split; [unfold maps_res_apart; rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next;
        cbn [vm_maps vm_reserved]; exact Hmr | rewrite EL; exact Hthp].
    + exact (HPMc mo _ (mdl_fixed_vg mo _ _ Hwf (fixed_sh Σ addr len HL HSB Hend Hlen Eua Eul)) HPc).
  - intros mo (HA & _). pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & Hisp & _)). unfold alloc_top, stack_max_size. rewrite Hisp. lia.
Qed.

Theorem fixed_commit_pab_okV : fixed_commit_pab_nodeV.
Proof.
  (*         (G23,     item 2): re-derived by tactic; the stored proof no longer fit ARTM_A (ARTM1); this is RT_sys_fixed.fixed_commit_pab_ok's proof with its one PMc step on vmgrow_stable (RT_vgB.mdl_fixed_vg + the shadow fact above, the header's recipe). Statement unchanged. *)
  intros Σ Σ' PMc Pm K addr len HPMc _ EL Es Eaw Heg Heg38 HL Haw Hlen Hlal Hal HSB Hend Hm.
  assert (EA : rtA_allow Σ' = rtA_allow Σ) by (unfold rtA_allow; rewrite Eaw, EL; reflexivity).
  assert (EM : rt_maps Σ' = rt_maps Σ) by (unfold rt_maps; rewrite Es, EL; reflexivity).
  unfold ASTA. cbn [rt_allow ARTM RTA]. rewrite EA.
  pose proof (maps0_pab _ HL) as HM0.
  pose proof HL as HL'. unfold layout_ok in HL'.
  destruct HL' as ((Hsp1 & Hsp2) & _ & _ & _ & _ & _ & _ & (Q1 & Q2 & Q3 & Q4 & Q5) & _).
  unfold l_ACEIL, STACK_WIN, sp_window_lo, sp_window_hi, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  assert (Hrd : page_round_up_Z len = len) by (apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.AllocSim.page_round_up_Z_aligned; [lia| unfold
    page_size; exact Hlal]).
  pose proof (A_bytes_rtA_allow Σ HL Haw) as HAB. unfold CREDIT0 in HAB.
  apply (ast_mmap_fixed_commit RtImageB.rtb_psegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) Pm (fun mo => ARTM_A Σ mo /\ PMc mo)
           K (fun mo => ARTM_A Σ' mo /\ PMc mo) addr len).
  - lia.
  - lia.
  - unfold page_size. exact Hal.
  - intros ms HPm. destruct (Hm ms HPm) as (S1 & S2 & S3 & S4 & S5 & S6 & S7). rewrite Hrd.
    repeat (split; [assumption|]). exact S7.
  - intros mo (HA & HPc). pose proof HA as (Hperm & Eres & Elim & Heu & (Hwf & Hlz & Hsep & Hisp & Hcf & Hsl & Hzb & Hnp & Hmr & Hthp)).
    rewrite Hrd.
    assert (Eua : bv_unsigned (Z_to_bv 64 addr) = addr) by (apply unsigned_lit; lia).
    assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
    pose proof (artm_in_maps Σ mo _ HA (l_maps0_in_rt_maps _ _ HM0)) as Hin9.
    assert (E9a : bv_unsigned (Z_to_bv 64 (l_PAB (lay Σ))) = l_PAB (lay Σ)) by (apply unsigned_lit; lia).
    match type of Hin9 with In (_, Z_to_bv 64 ?w) _ =>
      assert (E9n : bv_unsigned (Z_to_bv 64 w) = w) by (apply unsigned_lit; lia) end.
    assert (Hov : overlap_sum (vm_maps (m_vmmaps mo)) addr (addr + len) <= len).
    { pose proof (overlap_sum_seps_in (vm_maps (m_vmmaps mo)) addr (addr + len) _ Hsep Hin9) as Hov.
      unfold B, S in Hov. cbn [fst snd] in Hov. rewrite E9a, E9n in Hov. specialize (Hov ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
    split; [exact Hwf|].
    split; [unfold alloc_top, stack_max_size; rewrite Hisp; lia|].
    split; [apply (res_free_in_map _ _ _ _ (proj2 (proj1 (Forall_forall _ _) Hmr _ Hin9))); cbn [fst snd]; rewrite ?Eua, ?Eul, ?E9a, ?E9n; lia|].
    split; [apply (map_contains_intro _ _ _ _ Hin9); cbn [fst snd]; rewrite ?Eua, ?Eul, ?E9a, ?E9n; lia|].
    split; [unfold E0_MAX, VMLIMIT, EAGER_MAX, AL0_MAX, AMAIN_MAX in *; lia|].
    split.
    + split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; rewrite EM; exact Hperm|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_reserved]; exact Eres|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_limit]; exact Elim|].
      split.
      { pose proof (eager_used_fixed50_le mo (Z_to_bv 64 addr) (Z_to_bv 64 len) Hwf) as Hle. rewrite Eua, Eul in Hle. lia. }
      pose proof Hwf as (Wm & Wn & Wl & _).
      split; [apply model_ivs_wf_fixed; [exact Hwf| rewrite Eua, Eul; lia]|].
      split; [apply (lazy_in_maps_fixed50 mo _ _ Hwf Hlz)|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; exact Hsep|].
      split; [rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_init_sp]; rewrite EL; exact Hisp|].
      split.
      { intros z Hz. rewrite EL. apply Hcf. rewrite mdl_fixed_vmmaps, mdl_fixed_lazy50 in Hz. unfold mmap_fixed_rw_next in Hz.
        cbn [vm_noaccess] in Hz. rewrite covered_app in Hz |- *. rewrite Eua, Eul in Hz.
        apply orb_true_iff in Hz as [Hz|Hz]; apply orb_true_iff;
          [left; refine (covered_subtract_le _ _ _ _ Wn _ Hz); lia | right; refine (covered_subtract_le _ _ _ _ Wl _ Hz); lia]. }
      split.
      { apply (shadow_lazy_cut mo _ addr (addr + len) Hwf ltac:(lia) Hsl).
        - rewrite mdl_fixed_lazy50, Eua, Eul. reflexivity.
        - rewrite mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite Eua, Eul. reflexivity.
        - unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia. }
      split; [unfold maps_zbound; rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps]; exact Hzb|].
      split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_madv.noaccess_pos_fixed;
        [exact Hwf| exact Hnp]|].
      split; [unfold maps_res_apart; rewrite mdl_fixed_vmmaps; unfold mmap_fixed_rw_next; cbn [vm_maps vm_reserved]; exact Hmr | rewrite EL; exact Hthp].
    + exact (HPMc mo _ (mdl_fixed_vg mo _ _ Hwf (fixed_pab_sh Σ addr len HL HSB Hend Hlen Eua Eul)) HPc).
  - intros mo (HA & _). pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & Hisp & _)). unfold alloc_top, stack_max_size. rewrite Hisp. lia.
Qed.

(** RT_vgB r2's grant bridge needs: no no-access or lazy range covers the fresh chunk.  From the grant record's
    locals: confined0 (in ARTM_A's artm_sys) puts every such range inside l_maps0, whose entries are machine entries
    (artm_in_maps), and lps's choose put the chunk apart from every machine entry (grant_apart_maps). *)
Lemma grant_cov : forall (Sg : rtsA) (mo : Model) (len : Z) (a : word),
  0 < len -> len <= 2 ^ 32 -> bv_unsigned (Z_to_bv 64 len) = len ->
  (bv_unsigned a mod page_size = 0) /\ (0 < bv_unsigned a) /\ (bv_unsigned a + len <= alloc_top (m_vmmaps mo))
    /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 len) = true ->
  ARTM_A Sg mo ->
  forall x, in_iv (a, Z_to_bv 64 len) x = true -> covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x = false.
Proof.
  intros Sg mo len a Hl Hs Eul Hg HA x Hx.
  destruct (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x) eqn:C; [|reflexivity]. exfalso.
  pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & _ & Hcf & _)).
  pose proof (Hcf x C) as C0. unfold covered in C0. apply existsb_exists in C0 as (e & He & Hie).
  pose proof (artm_in_maps Sg mo e HA (l_maps0_in_rt_maps Sg e He)) as Hm.
  assert (Hl' : 0 < len < 2 ^ 64) by lia.
  pose proof (grant_apart_maps mo len a Hl' Hg e Hm) as Hap. unfold apart in Hap.
  unfold in_iv, in_rng, B, S in Hx, Hie. cbn [fst snd] in Hx. rewrite Eul in Hx.
  apply andb_prop in Hx as [Hx1 Hx2]. apply andb_prop in Hie as [He1 He2].
  apply Z.leb_le in Hx1. apply Z.ltb_lt in Hx2. apply Z.leb_le in He1. apply Z.ltb_lt in He2. lia.
Qed.

(** r3: the grant's shadow fact for RT_vgB r3's mdl_mmap_rw_vg: grant_placement's sgrant_ok, conjunct 4 of its
    grant_ok (the same locals as grant_cov, plus the record's rt_wf) *)
Lemma grant_sh : forall (Sg : rtsA) (mo : Model) (len : Z) (a : word), rt_wf Sg ->
  0 < len -> len <= 2 ^ 32 -> bv_unsigned (Z_to_bv 64 len) = len ->
  (bv_unsigned a mod page_size = 0) /\ (0 < bv_unsigned a) /\ (bv_unsigned a + len <= alloc_top (m_vmmaps mo))
    /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 len) = true ->
  ARTM_A Sg mo ->
  vm_outside (bv_unsigned a) (bv_unsigned (Z_to_bv 64 len)).
Proof.
  intros Sg mo len a HW Hl Hs Eul Hg HA. rewrite Eul.
  assert (Hl' : 0 < len < 2 ^ 64) by lia.
  destruct (grant_placement Sg mo len a HW HA Hl' Hg) as ((_ & _ & _ & G4 & _) & _).
  unfold vm_outside. exact G4.
Qed.

Theorem grant_node_okV : grant_nodeV.
(*             (          ): the stored proof is replaced by        's written grant_node_ok (RT_sys_grant,    
   edition: the NULL-hint conjunct of grant_node and the MInv window premise of NodesA_mm.ast_mmap_anon_rw) with
   this record's one bridge use; statement unchanged. *)
Proof.
(*                           depot surgery on its KReplay proof *)
(*                       decompiled from its KReplay proof *)
(* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
intros __ __' PMc Pm K len HPMc _H HW Hlen Hlal Hsz Heg H__' Hm.
destruct (HW) as [HL _H0].
destruct ((@rt_wf_budget __ HW)) as [Haw Heg38].
destruct (HL) as [[Hsp1 Hsp2] H0].
change (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ASTA
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __ PMc Pm) (fun (c :
  LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@Corelib.Init.Logic.ex Corelib.Numbers.BinNums.Z (fun (P :
  Corelib.Numbers.BinNums.Z) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __ P len)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ASTA
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P) PMc (K P) c)))))).
assert (Hrd : (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@LinuxProcessSemantics.LinuxProcessSem.State.page_round_up_Z len) len)).
{
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.AllocSim.page_round_up_Z_aligned len ?[g1]
    ?[g2]).
  [g1]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1Q !Q  O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S ,Q !Q  O1S )f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q ,Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S +O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q +O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q +O1O2O2[[f2p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S -p/C56Stdlib6ZArith6BinInt1Z7compareS .Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q )O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1O2O2[f5Q +Q -Q .Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S !O1p/I47Corelib4Init9Datatypes4list00Q !O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S !p/C46Stdlib9micromega5Tauto5eKindS #p/I47Corelib4Init9Datatypes4unit00S (Q (p/K46Stdlib9micromega5Tauto4kind01S )p/K46Stdlib9micromega5Tauto8GFormula04S .Q !Q #Q (Q (Q )p/K46Stdlib9micromega=RingMicromega7Formula01S -Q %p/K46Stdlib9micromega7EnvRing5PExpr01Q %Q 'O2S  p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S ,O4p/K47Corelib4Init9Datatypes4unit01S *O7p/K47Corelib4Init9Datatypes6option02Q (O1Q .Q !Q #Q (Q (Q )Q -Q %Q  p/K46Stdlib9micromega=RingMicromega3Op203Q ,O4Q *O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ !Q )O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S )O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q )O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q &Q 'f0O2Q $Q 'f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0o")) ]. }
  [g2]: {
    (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
    exact Hlal.
  }
}
assert (HAB : (@Stdlib.ZArith.BinInt.Z.le
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __))
  (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.add
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.AL0_MAX))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.AMAIN_MAX)))) by exact
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_fixed.A_bytes_rtA_allow __ HL Haw).
assert (EA : (forall (P : Corelib.Numbers.BinNums.Z), (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list
  (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow (__' P))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __)))).
{
  intros P.
  destruct ((H__' P)) as [EL [Eaw _H1]].
  change (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw
    (__' P)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))))).
  refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
    Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __) (fun (l :
    (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)))
    => (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) l (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)))))) _
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw (__' P)) Eaw); cbv beta.
  refine (@Corelib.Init.Logic.eq_ind_r
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __) (fun (l :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA) =>
    (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw
    __) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0 l)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main l)))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)))))) _
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)) EL); cbv beta.
  reflexivity.
}
change (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_allow
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __) Pm (fun (mo :
  LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ARTM
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __ mo) (PMc mo)))) (fun (c :
  LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@Corelib.Init.Logic.ex Corelib.Numbers.BinNums.Z (fun (P :
  Corelib.Numbers.BinNums.Z) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __ P len)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_allow
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P)) (K P) (fun (mo :
  LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ARTM
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P) mo) (PMc mo))) c)))))).
(* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps_conseq
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs) ?[g3] ?[g4] ?[g5] ?[g6]
  ?[g7] ?[g8] ?[g9]).
[g3]: {
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) Pm ?[g10]).
  [g10]: {
    intros mo.
    exact (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A __ mo) (PMc mo)).
  }
}
[g5]: {
  intros c.
  refine (@Corelib.Init.Logic.ex (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) ?[g12]).
  [g12]: {
    intros a.
    refine (Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len) ?[g13]).
    [g13]: {
      refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) (K
        (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) ?[g14] c).
      [g14]: {
        intros mo.
        exact (@Corelib.Init.Logic.and
          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A (__'
          (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) mo) (PMc mo)).
      }
    }
  }
}
[g7]: {
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.ast_mmap_anon_rw
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.asegs_wx)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.asegs_below)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) Pm ?[g18] (fun (a
    : (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))) =>
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)) ?[g19] ?[g20] len
    ?[g21] ?[g22] ?[g23] ?[g24] ?[gHint] ?[gWin]).
  [g21]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q *O1O2O2[[Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1S *O2O2[[Q $Q 'Q !Q #O1O2S -Q +Q ,Q !Q #O1S ,Q !Q  O1S /f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q ,Q /O2S /O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S -p/C56Stdlib6ZArith6BinInt1Z7compareS 0Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q *O2Q &Q 'Q /O2[f5Q +Q -Q 0Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f8Q +Q -Q 0Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S 0p/C46Stdlib9micromega5Tauto5eKindS -p/I47Corelib4Init9Datatypes4unit00S /Q /p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S )Q 0Q -Q /Q /Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 1Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 2p/K46Stdlib9micromega=RingMicromega3Op203p/K46Stdlib9micromega7EnvRing5PExpr07S 3Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 4Q %Q !Q #O1S 5O2S 6p/K47Corelib7Numbers7BinNums1N02S 7Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 8O7p/K47Corelib4Init9Datatypes6option02Q /O1S 9Q ,Q 0Q -Q /Q /Q *Q )Q 0Q -Q /Q /Q *Q 1Q %Q 4Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205S 4Q 2O4Q 8O7S ,Q 9p/K46Stdlib9micromega5Tauto8GFormula05Q 0Q -Q /Q /Q *Q ,Q )Q 0Q -Q /Q /Q *Q 1Q %Q 2Q 4Q 3Q %Q 6Q 7Q  O1O3O4Q 8O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 0Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q &Q 'f2O2Q &f2Q (Q 5Q !Q  O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat45b0h07__sat43b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0o")) ]. }
  [g22]: {
    intros ms HPm.
    destruct ((Hm ms HPm)) as [S1 [S10 [S2 [S3 [S4 [S5 S6]]]]]].
    split.
    { exact S1. }
    {
      split.
      { exact S2. }
      {
        split.
        { exact S3. }
        {
          split.
          { exact S4. }
          {
            split.
            { exact S5. }
            {
              intros a Ha.
              rewrite Hrd.
              ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p,2S6p/C45stdpp9bitvector;definitions;bv_unsignedS  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S #O1S $p,1aO2S %p,2HaO2p,1KQ %p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAS &p,2msp/K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01S 'p/C45stdpp9bitvector;definitions7Z_to_bvS (Q $Q %O2S %p/K47Corelib4Init9Datatypes4list01S )p/I47Corelib4Init9Datatypes4prod00S *p/I45stdpp9bitvector;definitions2bv00S +Q $O1S ,p/I47Corelib4Init9Datatypes4list00S -Q +Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S .O1O1O1O2O1p/K47Corelib4Init9Datatypes4list02S /Q *Q ,Q ,O2S 0p/K47Corelib4Init9Datatypes4prod01S 1Q ,Q ,Q %Q (Q $p,3lenO2O4Q )Q 0O1S 0O3Q 0Q )p/I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00S 0O1Q )Q *Q ,p/I47Corelib4Init9Datatypes3nat00S ,O2O1O6O2O2p/C47Corelib4Init5Logic6eq_indQ +Q !Q #O1S $O1S %Q (Q $Q  Q $p,1aO2S 2O2Q %p,1KQ  Q !Q #O1S #p,1aO2Q &p,2msQ 'f0Q )Q *Q +Q #O1S  Q -Q +Q !Q .O1O1O1O2O1Q /Q *Q  Q  O2S 3Q 1Q  Q  f0Q (Q #p,3lenO2O4Q )Q 3O1S 3O3Q 3Q )Q 0O1Q )Q *Q  Q ,O2O1O6O2O2h01bW0f0p,1ap/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MStateCZ_to_bv_bv_unsignedp,1aO1O6p,1KQ 2Q &p,2msQ 'p,1aQ )Q *Q %Q -Q +Q !Q .O1O1O1O2O1Q /Q *Q %Q %O2S /Q 1Q %Q %p,1aQ (Q $p,3lenO2O4Q )Q /O1S /O3Q /Q )Q 0O1Q )Q *Q %Q ,O2O1O6O2O2f0h01Xb0h01Xb0o")).
            }
          }
        }
      }
    }
  }
  [g23]: {
    intros mo H.
    destruct H as [HA HPc].
    destruct (HA) as [Hperm [Eres [Elim [Heu [Hwf [Hlz [Hsep [Hisp [Hcf [Hsl [Hzb [Hnp [Hmr Hthp]]]]]]]]]]]]].
    refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) =>
      (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.model_ivs_wf mo)
      (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.lazy_in_maps mo)
      (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.FO.P04.Mmap.vm_gap_available
      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo) z) Corelib.Init.Datatypes.true)
      (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.add
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.eager_used mo) z)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __)))
      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_limit (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
      mo))) (forall (a : (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))), (forall (_ :
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.grant_ok34 mo z a)),
      (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)
      (@Corelib.Init.Logic.and (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A
      (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw mo a
      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) z))) (PMc
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw mo a
      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) z)))))))))))) _
      (@LinuxProcessSemantics.LinuxProcessSem.State.page_round_up_Z len) Hrd); cbv beta.
    split.
    { exact Hwf. }
    {
      split.
      { exact Hlz. }
      {
        split.
        { exact (@ledger_gap __ mo len HW HA Hlen Hlal Hsz). }
        {
          split.
          { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_usage:usage_nodep,2__p/C56Stdlib6ZArith6BinInt1Z3addS  p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerS !p,2__O1p,3lenO2p,2HLp/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS #p/K47Corelib7Numbers7BinNums1Z02S $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S %O1S &Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 'O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS (p/K47Corelib7Numbers7BinNums1Z01S )Q &O2p/C56Stdlib6ZArith6BinInt1Z2leS &Q )Q $Q 'O1S *O2Q (Q )p/C56Stdlib6ZArith6BinInt1Z3powS +Q $Q %O1S ,Q $Q 'O1S -O2O2[[Q &Q )Q $Q %O1S .O2S /p/I47Corelib4Init5Logic4True00S 0p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 1Q $Q %O1S 2Q $Q 'O1S 3f1O3Uh02HaW0Q /Q 0Q &Q )Q +Q 2Q 3O2S 3O2[h02Ha]0Q #Q ,Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S /O1O2Q (Q )Q ,O2Q &Q )Q $Q /O1S 4O2Q (Q )Q +Q $Q %O1S 5Q $Q /O1S 6O2O2[[Q &Q )Q 2O2S 7Q 0Q 1Q $Q %O1S 8Q $Q /O1S 9f1O3Uh02HaW0Q 7Q 0Q &Q )Q +Q 8Q 9O2S 7O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS :p,3lenQ $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S ;O1O2Q &Q )p,3lenO2Q &Q )Q $Q ;O1S <O2Q &Q )p/C56Stdlib6ZArith6BinInt1Z6moduloS =p,3lenQ $Q ;O1S >O2O2[[f2p/K47Corelib4Init5Logic2eq01S ?p/I47Corelib4Init9Datatypes:comparison00S @p/C56Stdlib6ZArith6BinInt1Z7compareS AQ )Q 8O2O2Q (Q )Q 8O2eO1Q &Q )Q 9O2Q (Q )Q +Q $Q %O1S 9Q $Q /O1S 8O2S BO2[f5Q ?Q @Q AQ )Q 9O2O2Q (Q )Q 9O2eS CO1Q &Q )Q $Q 'O1O2Q (Q )Q +Q $Q %O1S DQ $Q 'O1S EO2O2[p/I47Corelib7Numbers7BinNums1Z00S FQ FQ FQ Fp/K47Corelib4Init9Datatypes4list01S Gp/I46Stdlib9micromega:ZMicromega;ZArithProof00S HO1p/I47Corelib4Init9Datatypes4list00S IQ HO1p/K46Stdlib9micromega6VarMap1t03S JQ FQ JQ Fp/K46Stdlib9micromega6VarMap1t02S KQ Ff4O2f2p/K46Stdlib9micromega6VarMap1t01S LQ FO1O4f1Q KQ Ff3O2O4p/I46Stdlib9micromega6VarMap1t00S MQ FO1p/K46Stdlib9micromega5Tauto8GFormula08S Np/I46Stdlib9micromega=RingMicromega7Formula00S OQ FO1S Pp/C46Stdlib9micromega5Tauto5eKindS Qp/I47Corelib4Init9Datatypes4unit00S RQ Rp/K46Stdlib9micromega5Tauto4kind01S Sp/K46Stdlib9micromega5Tauto8GFormula04S TQ PQ QQ RQ RQ Sp/K46Stdlib9micromega=RingMicromega7Formula01S UQ Fp/K46Stdlib9micromega7EnvRing5PExpr03S VQ FQ VQ Fp/K46Stdlib9micromega7EnvRing5PExpr02S WQ Fp/K47Corelib7Numbers7BinNums8positive03S XO2S YQ WQ FQ %O2S ZO3Q WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1S [O2S ]O3p/K46Stdlib9micromega=RingMicromega3Op203S ^Q WQ Fp/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1S _O2S `O4p/K47Corelib4Init9Datatypes4unit01S aO7p/K47Corelib4Init9Datatypes6option02S bQ RO1Q TQ PQ QQ RQ RQ SQ UQ FQ VQ FQ YQ VQ FQ ZQ ]O3O3Q ^Q `O4Q aO7O8p/C46Stdlib9micromega5Tauto8BFormulaS `Q PQ SO2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundS Pf0f2Q ?p/I47Corelib4Init9Datatypes4bool00S ]p/K47Corelib4Init9Datatypes4bool01S ZO2p/I47Corelib4Init5Logic2eq00S YQ ]p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerS cf0f2O2Q ZO3dp/C46Stdlib9micromega6VarMap4findS dQ FQ )f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0Q FQ FQ FQ FQ &Q  Q  f0f1O2f2O2f3O2Q &Q  f1Q  f2f3O2O2f4O2[h04__x1]0h04__x2]0h04__x3]0h04__x4]0f0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9EAGER_MAXp,3lenQ !p,2__O1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct7A_bytesS ep/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awp,2__O1O1p,3HegO5h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0O4Q &Q  Q  p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6E0_MAXS fQ  Q !p,2__O1p,3lenO2O2Q ep/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowS gp,2__O1O1O2p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7VMLIMITS hO2Q #Q .Q *O2Q (Q )Q .O2Q &Q )Q -O2Q (Q )Q 3O2[[Q &Q )Q ,O2S ,Q 0Q 1Q 5Q $Q 'O1S 3f1O3Uh02HaW0Q ,Q 0Q &Q )Q +Q 5Q 3O2O2[h02Ha]0Q #Q 2Q 4O2Q (Q )Q 2O2Q &Q )Q 6O2Q (Q )Q 7O2[[Q &Q )Q 5O2S 5Q 0Q 1Q 9Q 8f1O3Uh02HaW0Q 5Q 0Q &Q )Q BO2[h02Ha]0Q :p,3lenQ <O2Q &Q )p,3lenO2Q &Q )Q >O2Q &Q )Q =p,3lenQ $Q ;O1O2O2[[f2Q CO1Q &Q )Q 8O2Q (Q )Q +Q DQ $Q /O1O2O2[f5Q ?Q @Q AQ )Q DO2O2Q (Q )Q DO2eO1Q &Q )Q EO2Q (Q )Q +Q $Q %O1Q $Q 'O1O2O2[Q FQ FQ FQ FQ FQ FQ Fp/K47Corelib4Init9Datatypes4list02Q Hp/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S 'Q Fp/K46Stdlib9micromega=RingMicromega5Psatz02S $Q Fp/K47Corelib4Init9Datatypes3nat02S +Q +Q +Q +p/K47Corelib4Init9Datatypes3nat01S +O1O1S EO1S DO1O2Q 'Q FQ $Q FQ DO2Q 'Q FQ $Q FQ EO2Q $Q FQ +O2O3O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2Q GQ HO1O3Q IQ HO1Q JQ FQ JQ FQ KQ Ff4O2f2Q JQ FQ LQ FO1S Lf7Q KQ Ff6O2O4O4f1Q JQ FQ Lf3Q JQ FQ Lf5Q KQ Ff7O2O4O4O4Q MQ FO1Q NQ OQ FO1S OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ VQ FQ VQ FQ WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O2S MQ VQ FQ WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O2S KQ WQ FQ %O2S %O3O3Q WQ FQ [O2S [O3Q ^Q WQ Fp/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O2S LO4Q aO7Q bQ RO1S bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ WQ FQ XO2S XQ ^Q VQ FQ MQ KO3O4Q aO7Q bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ LQ ^Q WQ FQ _O2S _O4Q aO7Q bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ Fp/K46Stdlib9micromega7EnvRing5PExpr01Q FQ )O2p/K46Stdlib9micromega=RingMicromega3Op205Q %O4Q aO7Q bQ TQ OQ QQ RQ RQ SQ UQ FQ VQ FQ VQ FQ XQ %O3Q [O3Q ^Q _O4Q aO7O8O8O8O8Q `Q OQ SO2Q Pf0f2Q ?Q ]Q ZO2Q YQ ]Q cf0f2O2Q ZO3dQ dQ FQ )f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0h04__x5W0h04__x6W0h04__x7W0Q FQ FQ FQ FQ FQ FQ FQ &Q  Q  f6Q  f4f1O2O2f2O2f5O2Q &f1Q  f7f5O2O2Q &f7f5O2Q (Q )f4O2Q &Q  Q  f4f5O2f6O2f7O2[[[[h04__x1]0h04__x2]0h04__x3]0h04__x4]0h04__x5]0h04__x6]0h04__x7]0f0Q fQ hQ !p,2__O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1Q eQ gp,2__O1O1p,3lenp/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct:eager_usedp,2moO1f8p,3Heup,4Elimp,4HlenO;h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h01Hb0o")) ]. }
          {
            intros a Ha.
            destruct Ha as [G1 [G2 [G3 [G4 G5]]]].
            assert (Hg : (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@Stdlib.ZArith.BinInt.Z.modulo (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) (@LinuxProcessSemantics.LinuxProcessSem.State.page_size)) Corelib.Numbers.BinNums.Z0) (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len) (@LinuxProcessSemantics.LinuxProcessSem.State.alloc_top (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool (@LinuxProcessSemantics.LinuxProcessSem.State.region_free (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_reserved (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Corelib.Init.Datatypes.true))))).
            {
              split.
              { exact G1. }
              {
                split.
                { exact G2. }
                {
                  split.
                  { exact G3. }
                  { exact G4. }
                }
              }
            }
            split.
            {
              refine (@grant_placement __ mo len a HW HA ?[g25] Hg).
              [g25]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1p,1aO2S 0p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q 0O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S 1f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q 1O2S 1O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS )Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q 1O2[f6Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S )p/C46Stdlib9micromega5Tauto5eKindS 0p/I47Corelib4Init9Datatypes4unit00S 1Q 1p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q 0Q 1Q 1Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 2Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 3p/K46Stdlib9micromega=RingMicromega3Op203p/K46Stdlib9micromega7EnvRing5PExpr07S 4Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 5Q %Q !Q #O1S 6O2S 7Q -Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 8O7p/K47Corelib4Init9Datatypes6option02Q 1O1S 9Q ,Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 5Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205S 5Q 3O4Q 8O7S ,Q 9p/K46Stdlib9micromega5Tauto8GFormula05Q )Q 0Q 1Q 1Q *Q ,Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 3Q 5Q 4Q %Q 7Q -Q /O1O3O4Q 8O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q &Q 'f2O2Q &f2Q (Q 6Q !Q /O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ]. }
            }
            {
              destruct ((H__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) as [EL [Eaw [Hperm' [Heg1 Heg2]]]].
              assert (Eul : (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) len)).
              {
                refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.unsigned_lit
                  len ?[g26]).
                [g26]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1S 0p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q )Q 0p,1aO2O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S 1f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q 1O2S 1O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS )Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q 1O2[f6Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S )p/C46Stdlib9micromega5Tauto5eKindS 0p/I47Corelib4Init9Datatypes4unit00S 1Q 1p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q 0Q 1Q 1Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 2Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 3p/K46Stdlib9micromega=RingMicromega3Op203S 4p/K46Stdlib9micromega7EnvRing5PExpr07S 5Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 6Q %Q !Q #O1S 7O2S 8Q -Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 9O7p/K47Corelib4Init9Datatypes6option02Q 1O1S :Q ,Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 6Q %Q 'O2S 6p/K46Stdlib9micromega=RingMicromega3Op205S ,Q 3O4Q 9O7Q :p/K46Stdlib9micromega5Tauto8GFormula05Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 6Q 4Q 3O4Q 9O7Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 3Q ,Q 5Q %Q 8Q -Q /O1O3O4Q 9O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q $Q 'f2O2Q &f2Q (Q 7Q !Q /O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ]. }
              }
              assert (Han : (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 64%positive)))).
              {
                refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) z) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 64%positive)))) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C47Corelib4Init5Logic6eq_indp/I47Corelib7Numbers7BinNums1Z00S  p/C45stdpp9bitvector;definitions;bv_unsignedS !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S $O1S %p/C4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1O2Q  p/C56Stdlib6ZArith6BinInt1Z2leS &p/C56Stdlib6ZArith6BinInt1Z3addS 'Q !Q #Q $O1p,1aO2p,3lenO2p/C56Stdlib6ZArith6BinInt1Z3subS (f0p/C56Stdlib6ZArith6BinInt1Z3mulS )Q )p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S +O1Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1S ,O1S -O2Q -O2O2O2h01zW0p,2G3p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0S -p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layS .p,2__O1O1p,4HispO6Q &Q 'Q !Q %p,1aO2p,3lenO2Q (Q -Q .p,2__O1O1Q )Q )Q *Q +O1Q *Q ,O1S %O2Q %O2O2O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS %Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S /O1S 0Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 1O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS 2p/K47Corelib7Numbers7BinNums1Z01S 3Q 0O2Q &Q 3Q *Q 1O1O2Q 2Q 3p/C56Stdlib6ZArith6BinInt1Z3powS 0Q *Q /O1S 4Q *Q 1O1O2O2[[Q &Q 3Q *Q /O1O2S 5p/I47Corelib4Init5Logic4True00S 6p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 7Q *Q /O1S 8Q *Q 1O1S 9f1O3Uh02HaW0Q 5Q 6Q &Q 3Q 0Q 8Q 9O2O2[h02Ha]0Q %Q 4Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 9O1O2Q 2Q 3Q 4O2Q &Q 3Q *Q 9O1O2Q 2Q 3Q 0Q *Q /O1Q *Q 9O1O2O2[[Q &Q 3Q 8O2S 8Q 6Q 7Q *Q /O1S 4Q *Q 9O1S 5f1O3Uh02HaW0Q 8Q 6Q &Q 3Q 0Q 4Q 5O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS 5Q !Q #Q $O1S 4p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 8O2Q &Q 3Q !Q 4p,1aO2O2Q &Q 3Q 8O2Q &Q 3p/C56Stdlib6ZArith6BinInt1Z6moduloS 4Q !Q #Q $O1p,1aO2Q 8O2O2[[Q 5p,3lenQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S 5O1O2Q &Q 3p,3lenO2Q &Q 3Q *Q 5O1O2Q &Q 3Q 4p,3lenQ *Q 5O1O2O2[[Q %Q *Q /O1S %Q *Q $O1O2Q 2Q 3Q %O2Q &Q 3Q *Q $O1O2Q 2Q 3Q 0Q *Q /O1S %Q *Q $O1S 5O2O2[[Q &Q 3Q *Q /O1O2S 4Q 6Q 7Q *Q /O1S 7Q *Q $O1S 8f1O3Uh02HaW0Q 4Q 6Q &Q 3Q 0Q 7Q 8O2S 8O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 6p/I47Corelib4Init9Datatypes:comparison00S 4p/C56Stdlib6ZArith6BinInt1Z7compareS :Q 3Q %O2O2Q 2Q 3Q %O2eO1Q &Q 3Q 5O2Q 2Q 3Q 8O2[f6Q 6Q 4Q :Q 3Q 7O2O2Q 2Q 3Q 7O2eO1Q &Q 3Q *Q 9O1O2Q 2Q 3Q 0Q *Q /O1S 7Q *Q 9O1O2O2[f9Q 6Q 4Q :Q 3Q 7O2O2Q 2Q 3Q 7O2eO1Q &Q 3Q *Q 1O1O2Q 2Q 3Q 0Q *Q /O1Q *Q 1O1O2O2[Q  Q  Q  p/K47Corelib4Init9Datatypes4list02p/I46Stdlib9micromega:ZMicromega;ZArithProof00S 1p/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S 7Q  p/K46Stdlib9micromega=RingMicromega5Psatz02S :Q  p/K47Corelib4Init9Datatypes3nat02S 4Q 4Q 4Q 4p/K47Corelib4Init9Datatypes3nat01S 4O1O1S 9O1O1O2Q 7Q  Q :Q  Q 9O2Q :Q  Q 4O2O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2p/K47Corelib4Init9Datatypes4list01Q 1O1O3p/I47Corelib4Init9Datatypes4list00Q 1O1p/K46Stdlib9micromega6VarMap1t03S 1Q  Q 1Q  Q 1Q  p/K46Stdlib9micromega6VarMap1t02Q  f3O2f3p/K46Stdlib9micromega6VarMap1t01Q  O1S 1O4f2Q 1O4f1Q 1O4p/I46Stdlib9micromega6VarMap1t00Q  O1p/K46Stdlib9micromega5Tauto8GFormula08S 1p/I46Stdlib9micromega=RingMicromega7Formula00Q  O1S 4p/C46Stdlib9micromega5Tauto5eKindS :p/I47Corelib4Init9Datatypes4unit00S 9Q 9p/K46Stdlib9micromega5Tauto4kind01S 7p/K46Stdlib9micromega5Tauto8GFormula04S 8Q 4Q :Q 9Q 9Q 7p/K46Stdlib9micromega=RingMicromega7Formula01S 5Q  p/K46Stdlib9micromega7EnvRing5PExpr03Q  p/K46Stdlib9micromega7EnvRing5PExpr02S %Q  p/K47Corelib7Numbers7BinNums8positive03O2S ;Q %Q  Q /O2S <O3S =p/K46Stdlib9micromega=RingMicromega3Op203S >p/K46Stdlib9micromega7EnvRing5PExpr04Q  Q %Q  Q +O2S %p/K46Stdlib9micromega7EnvRing5PExpr05S ?Q  Q ?Q  p/K46Stdlib9micromega7EnvRing5PExpr01S ?Q  Q *Q +O1O2Q ?Q  Q *Q ,O1O2S @O3Q @O3O3O4p/K47Corelib4Init9Datatypes4unit01S @O7p/K47Corelib4Init9Datatypes6option02Q 9O1S AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q ?Q  Q 3O2S Bp/K46Stdlib9micromega=RingMicromega3Op205S CQ ;O4Q @O7Q AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q %Q >Q ?Q  Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S %O2O4Q @O7Q AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q BQ CQ <O4Q @O7Q AQ 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q =Q >p/K46Stdlib9micromega7EnvRing5PExpr07Q  Q ?Q  Q *Q /O1O2Q #Q $O1O3O4Q @O7O8O8O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 4Q 7O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 6p/I47Corelib4Init9Datatypes4bool00S 6p/K47Corelib4Init9Datatypes4bool01S 7O2p/I47Corelib4Init5Logic2eq00Q 6p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q 7O3dp/C46Stdlib9micromega6VarMap4findQ  Q 3f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0Q  Q  Q  Q &Q 'f0f1O2Q (f2Q )Q )Q *Q +O1Q *Q ,O1S ,O2Q ,O2O2O2Q 2Q 3f1O2Q &f4Q %O2Q 2Q 3f4O2Q &Q 'f4f5O2Q 0Q *Q /O1Q *Q $O1O2O2[[[[h04__x1]0h04__x2]0h04__x3]0f0Q -Q .p,2__O1O1p,3lenQ !Q #Q $O1p,1aO2f<p,2G2p,4Hsp2p,4HlenO7h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h02G3b0o")) ].
              }
              split.
              {
                split.
                {
                  rewrite
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps mo
                    a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                  change (@Stdlib.Sorting.Permutation.Permutation (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))).
                  assert (E : (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))) (@Corelib.Init.Datatypes.cons
                    (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))).
                  {
                    refine
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.filter_cons_pos
                      (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                      64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) ?[g27]).
                    [g27]: {
                      change (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))).
                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 z)) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                      first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1S 0p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q )Q 0p,1aO2O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S /f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q /O2S /O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS 1Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q /O2[f6Q +Q 0Q 1Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q 1Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S !O1p/I47Corelib4Init9Datatypes4list00Q !O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S !p/C46Stdlib9micromega5Tauto5eKindS #p/I47Corelib4Init9Datatypes4unit00S (Q (p/K46Stdlib9micromega5Tauto4kind01S $p/K46Stdlib9micromega5Tauto8GFormula04Q !Q #Q (Q (Q $p/K46Stdlib9micromega=RingMicromega7Formula01Q %p/K46Stdlib9micromega7EnvRing5PExpr01Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2O4p/K47Corelib4Init9Datatypes4unit01O7S #p/K47Corelib4Init9Datatypes6option02Q (O1Q #O8p/C46Stdlib9micromega5Tauto8BFormulaQ !Q $O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S $O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q $O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q &Q 'f0O2Q &Q 'f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ].
                    }
                  }
                  rewrite E.
                  refine (@Stdlib.Sorting.Permutation.Permutation_trans (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))) (@Corelib.Init.Datatypes.cons
                    (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps __))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) ?[g28]
                    ?[g29]).
                  [g28]: { ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/K46Stdlib7Sorting;Permutation;Permutation02p/I47Corelib4Init9Datatypes4prod00p/I45stdpp9bitvector;definitions2bv00p/K47Corelib7Numbers7BinNums1N02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S  O1S !Q !O2S #p/K47Corelib4Init9Datatypes4prod01Q !Q !p,1ap/C45stdpp9bitvector;definitions7Z_to_bvQ  p,3lenO2O4p/C46Stdlib5Lists4List6filterQ #p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposp/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1O3p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7rt_mapsp,2__O1p,5HpermO5o")). }
                  [g29]: {
                    refine (@Stdlib.Sorting.Permutation.Permutation_sym (@Corelib.Init.Datatypes.prod
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))
                      (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                      (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                      (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps __))
                      ?[g30]).
                    [g30]: {
                      assert (Hperm'0 : (@Stdlib.Sorting.Permutation.Permutation (@Corelib.Init.Datatypes.prod
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                        (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))
                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                        __)))).
                      {
                        refine (@Corelib.Init.Logic.eq_ind (@stdpp.bitvector.definitions.bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.bv_unsigned
                          (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (fun (b : (@stdpp.bitvector.definitions.bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive))) => (@Stdlib.Sorting.Permutation.Permutation
                          (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                          64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                          (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                          a))) (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                          (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                          (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                          (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                          64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) b
                          (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                          __)))) _ a
                   (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.Z_to_bv_bv_unsigned
                          a)); cbv beta.
                        exact Hperm'.
                      }
                      exact Hperm'0.
                    }
                  }
                }
                {
                  split.
                  {
                    rewrite
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                    (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                    exact Eres.
                  }
                  {
                    split.
                    {
                      rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                      (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                      exact Elim.
                    }
                    {
                      split.
                      { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mmEeager_used_mmap_rw_lep,2mop,1ap/C45stdpp9bitvector;definitions7Z_to_bvS  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S #O1S $p,3lenO2p/C47Corelib4Init5Logic5proj1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS>BackingAlgebra6ivs_wfS %p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS &p,2moO1O1O1p/I47Corelib4Init5Logic3and00S 'Q %p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessQ &p,2moO1O1O1Q 'Q %p/C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyp,2moO1O1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanCeil:init_sp_okQ &p,2moO1O1O2O2p,3HwfO3p,3HanO5p/C56Stdlib6ZArith6BinInt1Z2leS &p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct:eager_usedS %p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm;mdl_mmap_rwS 'p,2mop,1aQ  Q $p,3lenO2O3O1p/C56Stdlib6ZArith6BinInt1Z3addS (Q %p,2moO1p/C45stdpp9bitvector;definitions;bv_unsignedS )Q $Q  Q $p,3lenO2O2O2O2p/C47Corelib4Init5Logic6eq_indp/I47Corelib7Numbers7BinNums1Z00S $Q )Q !Q #O1S *Q  Q *p,3lenO2O2Q $Q &Q %Q 'p,2mop,1aQ  Q !Q #O1p,3lenO2O3O1Q (Q %p,2moO1f0O2O2h01zW0f0p,3lenp,3EulO6Q &Q %Q 'p,2mop,1aQ  Q *p,3lenO2O3O1Q (Q %p,2moO1p,3lenO2O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS *p/K47Corelib7Numbers7BinNums1Z02S +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S ,O1S -Q +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS /p/K47Corelib7Numbers7BinNums1Z01S 0Q -O2Q &Q 0Q +Q .O1O2Q /Q 0p/C56Stdlib6ZArith6BinInt1Z3powS -Q +Q ,O1S 1Q +Q .O1O2O2[[Q &Q 0Q +Q ,O1O2S 2p/I47Corelib4Init5Logic4True00S 3p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 4Q +Q ,O1S 5Q +Q .O1S 6f1O3Uh02HaW0Q 2Q 3Q &Q 0Q -Q 5Q 6O2O2[h02Ha]0Q *Q 1Q +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 6O1O2Q /Q 0Q 1O2Q &Q 0Q +Q 6O1O2Q /Q 0Q -Q +Q ,O1Q +Q 6O1O2O2[[Q &Q 0Q 5O2S 5Q 3Q 4Q +Q ,O1S 1Q +Q 6O1S 2f1O3Uh02HaW0Q 5Q 3Q &Q 0Q -Q 1Q 2O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS 2Q )Q !Q #O1S 1p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 5O2Q &Q 0Q )Q 1p,1aO2O2Q &Q 0Q 5O2Q &Q 0p/C56Stdlib6ZArith6BinInt1Z6moduloS 1Q )Q !Q #O1p,1aO2Q 5O2O2[[Q 2p,3lenQ +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S 2O1O2Q &Q 0p,3lenO2Q &Q 0Q +Q 2O1O2Q &Q 0Q 1p,3lenQ +Q 2O1O2O2[[Q *Q +Q ,O1S *Q +Q #O1O2Q /Q 0Q *O2Q &Q 0Q +Q #O1O2Q /Q 0Q -Q +Q ,O1S *Q +Q #O1S 2O2O2[[Q &Q 0Q +Q ,O1O2S 1Q 3Q 4Q +Q ,O1S 4Q +Q #O1S 5f1O3Uh02HaW0Q 1Q 3Q &Q 0Q -Q 4Q 5O2S 5O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 3p/I47Corelib4Init9Datatypes:comparison00S 1p/C56Stdlib6ZArith6BinInt1Z7compareS 7Q 0Q *O2O2Q /Q 0Q *O2eO1Q &Q 0Q 2O2Q /Q 0Q 5O2[f6Q 3Q 1Q 7Q 0Q 4O2O2Q /Q 0Q 4O2eO1Q &Q 0Q +Q 6O1O2Q /Q 0Q -Q +Q ,O1S 4Q +Q 6O1O2O2[f9Q 3Q 1Q 7Q 0Q 4O2O2Q /Q 0Q 4O2eO1Q &Q 0Q +Q .O1O2Q /Q 0Q -Q +Q ,O1Q +Q .O1O2O2[Q $Q $Q $Q $Q $Q $Q $p/K47Corelib4Init9Datatypes4list02p/I46Stdlib9micromega:ZMicromega;ZArithProof00S .p/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S +Q $p/K46Stdlib9micromega=RingMicromega5Psatz02S -Q $p/K47Corelib4Init9Datatypes3nat02S 4Q 4Q 4Q 4Q 4p/K47Corelib4Init9Datatypes3nat01S 4O1O1S 7O1O1S 1O1O2Q +Q $Q -Q $Q 1O2Q +Q $Q -Q $Q 7O2Q -Q $Q 4O2O3O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2p/K47Corelib4Init9Datatypes4list01Q .O1O3p/I47Corelib4Init9Datatypes4list00Q .O1p/K46Stdlib9micromega6VarMap1t03S .Q $Q .Q $Q .Q $p/K46Stdlib9micromega6VarMap1t01Q $O1S 4f4Q .Q $p/K46Stdlib9micromega6VarMap1t02S -Q $f7O2f7Q 4O4O4f2Q 4O4f1Q .Q $Q .Q $Q .Q $Q -Q $f6O2f7Q 4O4f7Q 4O4f3Q -Q $f5O2O4O4p/I46Stdlib9micromega6VarMap1t00Q $O1p/K46Stdlib9micromega5Tauto8GFormula08S -p/I46Stdlib9micromega=RingMicromega7Formula00Q $O1S 4p/C46Stdlib9micromega5Tauto5eKindS .p/I47Corelib4Init9Datatypes4unit00S 7Q 7p/K46Stdlib9micromega5Tauto4kind01S +p/K46Stdlib9micromega5Tauto8GFormula04S 1Q 4Q .Q 7Q 7Q +p/K46Stdlib9micromega=RingMicromega7Formula01S 6Q $p/K46Stdlib9micromega7EnvRing5PExpr02S 5Q $p/K47Corelib7Numbers7BinNums8positive03O2S 2p/K46Stdlib9micromega=RingMicromega3Op203S *p/K46Stdlib9micromega7EnvRing5PExpr03S 8Q $Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O2S 9Q 5Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O2S :O3O4p/K47Corelib4Init9Datatypes4unit01S ;O7p/K47Corelib4Init9Datatypes6option02Q 7O1S <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 8Q $Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O2S =Q :O3Q *Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O2S >O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $p/K46Stdlib9micromega7EnvRing5PExpr01Q $Q 0O2S ?p/K46Stdlib9micromega=RingMicromega3Op205S @Q 5Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O2O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 9Q *Q 8Q $Q 5Q $Q ,O2S ,Q =O3O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q ?Q @Q :O4Q ;O7Q <Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 2Q *Q 8Q $Q ,Q >O3O4Q ;O7O8O8O8O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 4Q +O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 3p/I47Corelib4Init9Datatypes4bool00S 3p/K47Corelib4Init9Datatypes4bool01S +O2p/I47Corelib4Init5Logic2eq00Q 3p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q +O3dp/C46Stdlib9micromega6VarMap4findQ $Q 0f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0h04__x5W0h04__x6W0h04__x7W0Q $Q $Q $Q $Q $Q $Q $Q &f0Q (f5f3O2O2Q &Q (f5f4O2f3O2Q /Q 0f8O2Q &f8Q (f4f7O2O2Q /Q 0f7O2Q &f5Q (f6f7O2O2[[[[[h04__x1]0h04__x2]0h04__x3]0h04__x4]0h04__x5]0h04__x6]0h04__x7]0f0Q )Q !Q #O1S #p,1aO2Q %p,2moO1p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerS !p,2__O1p,3lenQ !p,3__'Q )Q #p,1aO2O1O1p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6E0_MAXQ %Q 'p,2mop,1aQ  Q #p,3lenO2O3O1f<p,4Heg1p,2G2p,3Heup,4HlenO<h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h03Hleb0h03Hleb0o")) ]. }
                      {
                        split.
                        { exact
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.model_ivs_wf_mmap_rw
                          mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)
                          Hwf Han). }
                        {
                          split.
                          { exact
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.lazy_in_maps_mmap_rw
                            mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)
                            Hlz). }
                          {
                            split.
                            {
                              rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive)
                                len)).
                              (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                              ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/K46Stdlib5Lists4List>ForallOrdPairs02p/I47Corelib4Init9Datatypes4prod00S  p/I45stdpp9bitvector;definitions2bv00S !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S $O1S %O1S &Q &O2p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8iv_apartS 'p/K47Corelib4Init9Datatypes4prod01S (Q &Q &p,1ap/C45stdpp9bitvector;definitions7Z_to_bvS &Q %p,3lenO2O4p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS %p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS )p,2moO1O1p/I46Stdlib5Lists4List6Exists00p4p710S *f0p-0[S +p/I47Corelib4Init9Datatypes4list00S ,f1O1S -p/I47Corelib4Init5Logic3and00S .p/I47Corelib5Lists7ListDef6Forall00S /f2f1f0O3f3p/C46Stdlib5Lists4List2InS 0f4f0f2O3f4f1O1[h01x]0S 1[f2Q 0f3f0f1O3f3f1O1[h01x]0Q /f3f2f1O3[S 2Q 1Q /f4f3f2O3[p/C46Stdlib5Lists4List=Forall_forallf2f1f0O3f0n2001000000120000000h01lW0h01PW0h01AW0Q *Q +Q -Q 2h01l]0h01P]0h01A]0f0Q  Q !Q #Q $O1S 2O1S -Q -O2S +Q 'Q (Q -Q -p,1aQ &Q 2p,3lenO2O4O1Q %Q )p,2moO1O1Q +Q 0Q  Q !Q #Q $O1O1S  Q  O2f0Q %Q )p,2moO1O1O3p/c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_sys_grant@grant_apart_mapsp,2mop,3lenp,1ap/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS )p/K47Corelib7Numbers7BinNums1Z02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S  O1S 0Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S +O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS 2p/K47Corelib7Numbers7BinNums1Z01S -Q 0O2p/C56Stdlib6ZArith6BinInt1Z2leS 0Q -Q %Q +O1S *O2Q 2Q -p/C56Stdlib6ZArith6BinInt1Z3powS /Q %Q  O1S 1Q %Q +O1S 3O2O2[[Q 0Q -Q %Q  O1S 4O2S 5p/I47Corelib4Init5Logic4True00S 6p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 7Q %Q  O1S 8Q %Q +O1S 9f1O3Uh02HaW0Q 5Q 6Q 0Q -Q /Q 8Q 9O2S 9O2[h02Ha]0Q )Q 1Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 5O1O2Q 2Q -Q 1O2Q 0Q -Q %Q 5O1S :O2Q 2Q -Q /Q %Q  O1S ;Q %Q 5O1S <O2O2[[Q 0Q -Q 8O2S =Q 6Q 7Q %Q  O1S >Q %Q 5O1S ?f1O3Uh02HaW0Q =Q 6Q 0Q -Q /Q >Q ?O2S ?O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS >p/C45stdpp9bitvector;definitions;bv_unsignedS =Q #Q $O1S @p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS AO2Q 0Q -Q =Q @p,1aO2O2Q 0Q -Q AO2Q 0Q -p/C56Stdlib6ZArith6BinInt1Z6moduloS @Q =Q #Q $O1p,1aO2Q AO2O2[[Q >p,3lenQ %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S BO1O2Q 0Q -p,3lenO2Q 0Q -Q %Q BO1S CO2Q 0Q -Q @p,3lenQ %Q BO1S DO2O2[[Q )Q %Q  O1S EQ %Q $O1O2Q 2Q -Q EO2Q 0Q -Q %Q $O1S FO2Q 2Q -Q /Q %Q  O1S GQ %Q $O1S HO2O2[[Q 0Q -Q %Q  O1S IO2S JQ 6Q 7Q %Q  O1S KQ %Q $O1S Lf1O3Uh02HaW0Q JQ 6Q 0Q -Q /Q KQ LO2S LO2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S Jp/I47Corelib4Init9Datatypes:comparison00S Mp/C56Stdlib6ZArith6BinInt1Z7compareS NQ -Q GO2O2Q 2Q -Q GO2eO1Q 0Q -Q HO2Q 2Q -Q LO2[S Lf6Q JQ MQ NQ -Q KO2O2Q 2Q -Q KO2eO1Q 0Q -Q %Q 5O1O2Q 2Q -Q /Q %Q  O1S KQ %Q 5O1O2O2[f9Q JQ MQ NQ -Q KO2O2Q 2Q -Q KO2eO1Q 0Q -Q %Q +O1O2Q 2Q -Q /Q %Q  O1Q %Q +O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S Np/K47Corelib4Init9Datatypes4list01S Mp/I46Stdlib9micromega:ZMicromega;ZArithProof00S HO1Q ,Q HO1p/K46Stdlib9micromega6VarMap1t02S OQ Nf1O2p/I46Stdlib9micromega6VarMap1t00S PQ NO1p/K46Stdlib9micromega5Tauto8GFormula08S Qp/I46Stdlib9micromega=RingMicromega7Formula00S RQ NO1S Sp/C46Stdlib9micromega5Tauto5eKindS Tp/I47Corelib4Init9Datatypes4unit00S UQ Up/K46Stdlib9micromega5Tauto4kind01S Vp/K46Stdlib9micromega5Tauto8GFormula04S WQ SQ TQ UQ UQ Vp/K46Stdlib9micromega=RingMicromega7Formula01S XQ Np/K46Stdlib9micromega7EnvRing5PExpr02S YQ Np/K47Corelib7Numbers7BinNums8positive03S ZO2S [p/K46Stdlib9micromega=RingMicromega3Op203S ]p/K46Stdlib9micromega7EnvRing5PExpr07S ^Q Np/K46Stdlib9micromega7EnvRing5PExpr01S _Q NQ %Q  O1S `O2S aQ #Q 5O1O3O4p/K47Corelib4Init9Datatypes4unit01S bO7p/K47Corelib4Init9Datatypes6option02S cQ UO1S dQ QQ SQ TQ UQ UQ VQ WQ SQ TQ UQ UQ VQ XQ NQ _Q NQ -O2p/K46Stdlib9micromega=RingMicromega3Op205S _Q [O4Q bO7S eQ dp/K46Stdlib9micromega5Tauto8GFormula05Q SQ TQ UQ UQ VQ eQ WQ SQ TQ UQ UQ VQ XQ NQ [Q _Q ^Q NQ aQ #Q $O1O3O4Q bO7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaS aQ SQ VO2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundS Sf0f2Q Jp/I47Corelib4Init9Datatypes4bool00S ^p/K47Corelib4Init9Datatypes4bool01S _O2p/I47Corelib4Init5Logic2eq00S [Q ^p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerS ef0f2O2Q _O3dp/C46Stdlib9micromega6VarMap4findS dQ NQ -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q NQ 0f0Q /Q %Q  O1Q %Q 5O1O2O2Q 2Q -f1O2Q .Q 2Q -f2O2Q 2f2Q /Q `Q %Q $O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0p,2Hgf1f0O7p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartQ =Q #Q $O1S `p,1aO2p,3lenQ =Q `p/C47Corelib4Init9Datatypes3fstS .Q !Q `O1S fQ ff1O3O2Q =Q `p/C47Corelib4Init9Datatypes3sndS `Q fQ ff1O3O2O4p/C47Corelib4Init5Logic8eq_ind_rQ Np,3lenQ Np/I47Corelib4Init5Logic2or00S fQ 0p/C56Stdlib6ZArith6BinInt1Z3addS gQ =Q #Q $O1S hp,1aO2f0O2Q =Q hQ .Q !Q hO1S iQ if3O3O2S jO2Q 0Q gQ jQ =Q hQ `Q iQ if3O3O2O2Q =Q hp,1aO2O2O2h01zW0Q )Q 4Q *O2Q 2Q -Q 4O2Q 0Q -Q 3O2Q 2Q -Q 9O2[[Q 0Q -Q 1O2S 1Q 6Q 7Q ;Q %Q +O1S +f1O3Uh02HaW0Q 1Q 6Q 0Q -Q /Q ;Q +O2O2[h02Ha]0Q )Q 8Q :O2Q 2Q -Q 8O2Q 0Q -Q <O2Q 2Q -Q ?O2[[Q 0Q -Q ;O2S ;Q 6Q 7Q EQ %Q 5O1S 5f1O3Uh02HaW0Q ;Q 6Q 0Q -Q /Q EQ 5O2O2[h02Ha]0Q >Q =Q #Q $O1S 5p,1aO2Q AO2Q 0Q -Q =Q 5p,1aO2O2Q 0Q -Q AO2Q 0Q -Q @Q =Q #Q $O1p,1aO2Q AO2O2[[Q >p,3lenQ CO2Q 0Q -p,3lenO2Q 0Q -Q DO2Q 0Q -Q @p,3lenQ %Q BO1O2O2[[Q )Q IQ FO2Q 2Q -Q IO2Q L[Q 0Q -Q GO2S GQ 6Q 7Q KQ %Q $O1S %f1O3Uh02HaW0Q GQ 6Q 0Q -Q /Q KQ %O2O2[h02Ha]0Q NQ NQ NQ NQ MQ HO1Q ,Q HO1p/K46Stdlib9micromega6VarMap1t03S HQ NQ HQ NQ OQ Nf4O2f2p/K46Stdlib9micromega6VarMap1t01Q NO1O4f1Q OQ Nf3O2O4Q PQ NO1Q QQ RQ NO1S RQ TQ UQ UQ Vp/K46Stdlib9micromega5Tauto8GFormula06Q RQ TQ UQ UQ VQ WQ RQ TQ UQ UQ VQ XQ Np/K46Stdlib9micromega7EnvRing5PExpr03S QQ NQ YQ NQ ZO2S ZQ YQ NQ  O2O3Q ]Q YQ Np/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O2S  O4Q bO7Q WQ RQ TQ UQ UQ VQ XQ NQ QQ NQ  Q YQ Np/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O2O3Q ]Q ZO4Q bO7O7S bQ cQ UO1Q bO8Q aQ RQ VO2Q Sf0f2Q JQ ^Q _O2Q [Q ^Q ef0f2O2Q _O3dQ dQ NQ -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0Q NQ NQ NQ NQ fQ 0Q gf0f1O2f2O2Q 0Q gf2f3O2f0O2O2Q fQ 0Q gf1f2O2f3O2Q 0Q gf3f4O2f1O2O2[h04__x1]0h04__x2]0h04__x3]0h04__x4]0f0Q =Q #Q $O1S NQ `Q !Q NO1S -Q -f;O3O2Q =Q NQ .Q -Q -f;O3O2p,3lenQ =Q Np,1aO2f9O5h07__arithb0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0Q =Q #Q $O1S $Q &Q $p,3lenO2O2p,3EulO6Q fQ 0Q gQ =Q $Q .Q !Q $O1S !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2Q =Q $Q `Q !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2O2Q =Q $Q .Q !Q !f2O3O2S fO2Q 0Q gQ fQ =Q $Q `Q !Q !f2O3O2O2Q =Q $Q .Q !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2O2O2eQ 'Q (Q !Q !p,1aQ &Q $p,3lenO2O4f2O2eh01Db0h02HeW0h01eW0O4h01Hb0p,4HsepO6o")).
                            }
                            {
                              split.
                              {
                                rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                  mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  len)).
                                change (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z
                                  (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                  64%positive) a))))).
                                refine (@Corelib.Init.Logic.eq_ind_r
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  __) (fun (l :
                              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA)
                                  => (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z
                                  (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
                                  l))) _
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                  64%positive) a))) EL); cbv beta.
                                exact Hisp.
                              }
                              {
                                split.
                                {
                                  (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                                  intros z Hz.
                                  refine (@Corelib.Init.Logic.eq_ind_r
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                    __) (fun (l :
                              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA)
                                    => (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.covered
                             (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_maps0
                                    l) z) Corelib.Init.Datatypes.true)) _
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                    (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                    64%positive) a))) EL); cbv beta.
                                  refine (Hcf z ?[g31]).
                                  [g31]: { ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C47Corelib4Init5Logic6eq_indS  p/I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00S !p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS #p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm;mdl_mmap_rwS $p,2mop,1ap/C45stdpp9bitvector;definitions7Z_to_bvS %p/K47Corelib7Numbers7BinNums1N02S &p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S 'O1S (p,3lenO2O3O1Q !p/I47Corelib4Init5Logic2eq00S !p/I47Corelib4Init9Datatypes4bool00S )p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS>BackingAlgebra7coveredS *p/C47Corelib4Init9Datatypes3appS +p/I47Corelib4Init9Datatypes4prod00S ,p/I45stdpp9bitvector;definitions2bv00S -Q &Q 'O1S .O1S /Q /O2S 0p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessS 1f0O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyS 2Q $p,2mop,1aQ %Q .p,3lenO2O3O1O3p,1zO2p/K47Corelib4Init9Datatypes4bool01S 3O3h01vW0p,2Hzp/K4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01S 4p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedS 5Q #p,2moO1O1p/K47Corelib4Init9Datatypes4list02S 6Q ,Q -Q (O1S 7Q 7O2S 8p/K47Corelib4Init9Datatypes4prod01S 9Q 7Q 7p,1aQ %Q (p,3lenO2O4p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS :Q #p,2moO1O1O3Q 1Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkS ;Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkS <Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitS =Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseS >Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spS ?Q #p,2moO1O1O8p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mmBmdl_mmap_rw_vmmapsp,2mop,1aQ %Q (p,3lenO2O3O6Q !Q )Q *Q +Q 8Q 1Q 4Q 5Q #p,2moO1O1Q 6Q 8Q 9Q 7Q 7p,1aQ %Q (p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1Q 2Q $p,2mop,1aQ %Q (p,3lenO2O3O1O3p,1zO2Q 3O3Q  p/I47Corelib4Init9Datatypes4list00Q 0O1S  Q 2Q $p,2mop,1aQ %Q .p,3lenO2O3O1Q  Q !Q )Q *Q +Q ,Q -Q &Q 'O1S 'O1S &Q &O2S -Q 1Q 4Q 5Q #p,2moO1O1Q 6Q -Q 9Q &Q &p,1aQ %Q 'p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1f0O3p,1zO2Q 3O3h01lW0f0Q 2p,2moO1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm@mdl_mmap_rw_lazyp,2mop,1aQ %Q .p,3lenO2O3O6Q !Q )Q *Q +Q 0Q 1Q 4Q 5Q #p,2moO1O1Q 6Q 0Q 9Q /Q /p,1aQ %Q .p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1Q 2p,2moO1O3p,1zO2Q 3O3f0h02Hzb0h02Hzb0o")). }
                                }
                                {
                                  split.
                                  {
                                    (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                                    intros x Hx.
                                    refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list
                                      (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                      (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                      (@Corelib.Numbers.BinNums.Npos 64%positive))))
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vm_lazy mo) (fun (l :
                                      (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
                                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))))
                                      => (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.page_in_ranges
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.page_base x) l)
                                      Corelib.Init.Datatypes.true) (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.covered
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_noaccess
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)))) (@stdpp.bitvector.definitions.bv_unsigned
                                      (@Corelib.Numbers.BinNums.Npos 64%positive) x)) Corelib.Init.Datatypes.false))) _
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vm_lazy
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_lazy
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len))); cbv beta.
                                    rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)).
                                    (* kr_decomp: the source reduced the goal here (simpl / unfold); the script goes on *)
                                    exact (Hsl x Hx).
                                  }
                                  {
                                    split.
                                    {
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)))))) (@Stdlib.ZArith.BinInt.Z.add
                                        (@Stdlib.ZArith.BinInt.Z.of_nat (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len))))))) (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)).
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      assert (E0 : (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))).
                                      {
                                        refine
                       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.filter_cons_pos
                                          (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                          (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                          (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                          (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                          64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                          (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) ?[g32]).
                                        [g32]: {
                                          change (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))).
                                          refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 z)) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                                          first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegS  p/C47Corelib4Init9Datatypes6lengthS !p/I47Corelib4Init9Datatypes4prod00S #p/I45stdpp9bitvector;definitions2bv00S $p/K47Corelib7Numbers7BinNums1N02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S &O1O1S 'Q 'O2S 'p/C46Stdlib5Lists4List6filterS (Q 'p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposS )p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS *p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS +p,2moO1O1O3O2O1p/C56Stdlib6ZArith6BinInt1Z2leS ,p/K47Corelib7Numbers7BinNums1Z01S -p/C56Stdlib6ZArith6BinInt1Z6of_natS .Q !Q 'Q (Q 'Q )Q *Q +p,2moO1O1O3O2O1O2Q  Q !Q #Q $Q %Q &O1O1S $Q $O2S $Q *Q +p,2moO1O1O2O1Q ,Q -Q .Q !Q $Q *Q +p,2moO1O1O2O1O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS +p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S $O1S !Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS #Q -Q !O2Q ,Q -Q *Q .O1O2Q #Q -p/C56Stdlib6ZArith6BinInt1Z3powS !Q *Q $O1S  Q *Q .O1O2O2[[Q ,Q -Q *Q $O1O2S )p/I47Corelib4Init5Logic4True00S 'p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS (Q *Q $O1S /Q *Q .O1S 0f1O3Uh02HaW0Q )Q 'Q ,Q -Q !Q /Q 0O2O2[h02Ha]0Q +Q  Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 0O1O2Q #Q -Q  O2Q ,Q -Q *Q 0O1O2Q #Q -Q !Q *Q $O1Q *Q 0O1O2O2[[Q ,Q -Q /O2S /Q 'Q (Q *Q $O1S  Q *Q 0O1S )f1O3Uh02HaW0Q /Q 'Q ,Q -Q !Q  Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS )p/C45stdpp9bitvector;definitions;bv_unsignedS  Q %Q &O1S /p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q ,Q -Q  Q /p,1aO2O2Q ,Q -Q 1O2Q ,Q -p/C56Stdlib6ZArith6BinInt1Z6moduloS /Q  Q %Q &O1p,1aO2Q 1O2O2[[Q )p,3lenQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S )O1O2Q ,Q -p,3lenO2Q ,Q -Q *Q )O1O2Q ,Q -Q /p,3lenQ *Q )O1O2O2[[Q +Q *Q $O1S +Q *Q &O1O2Q #Q -Q +O2Q ,Q -Q *Q &O1O2Q #Q -Q !Q *Q $O1S +Q *Q &O1S )O2O2[[Q ,Q -Q *Q $O1O2S /Q 'Q (Q *Q $O1S (Q *Q &O1S &f1O3Uh02HaW0Q /Q 'Q ,Q -Q !Q (Q &O2S &O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 'p/I47Corelib4Init9Datatypes:comparison00S /p/C56Stdlib6ZArith6BinInt1Z7compareS 1Q -Q +O2O2Q #Q -Q +O2eO1Q ,Q -Q )O2Q #Q -Q &O2[f6Q 'Q /Q 1Q -Q (O2O2Q #Q -Q (O2eO1Q ,Q -Q *Q 0O1O2Q #Q -Q !Q *Q $O1S (Q *Q 0O1O2O2[f9Q 'Q /Q 1Q -Q (O2O2Q #Q -Q (O2eO1Q ,Q -Q *Q .O1O2Q #Q -Q !Q *Q $O1Q *Q .O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S .p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S *O1p/I47Corelib4Init9Datatypes4list00Q *O1p/K46Stdlib9micromega6VarMap1t02Q .f1O2p/I46Stdlib9micromega6VarMap1t00Q .O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q .O1S *p/C46Stdlib9micromega5Tauto5eKindS $p/I47Corelib4Init9Datatypes4unit00S !Q !p/K46Stdlib9micromega5Tauto4kind01S ,p/K46Stdlib9micromega5Tauto8GFormula04Q *Q $Q !Q !Q ,p/K46Stdlib9micromega=RingMicromega7Formula01Q .p/K46Stdlib9micromega7EnvRing5PExpr01Q .Q -O2p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q .p/K47Corelib7Numbers7BinNums8positive03O2O4p/K47Corelib4Init9Datatypes4unit01O7S $p/K47Corelib4Init9Datatypes6option02Q !O1Q $O8p/C46Stdlib9micromega5Tauto8BFormulaQ *Q ,O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 'p/I47Corelib4Init9Datatypes4bool00S 'p/K47Corelib4Init9Datatypes4bool01S ,O2p/I47Corelib4Init5Logic2eq00Q 'p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q ,O3dp/C46Stdlib9micromega6VarMap4findQ .Q -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q .Q #Q -f0O2Q #Q -f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h05cstr0b0h04cstrb0o")) ].
                                        }
                                      }
                                      rewrite E0.
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))) (fun (z :
                                        Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le z
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive)))) _ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.Znat.Nat2Z.inj_succ (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))); cbv beta.
                                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))) (fun (z :
                                        Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add z (@Corelib.Numbers.BinNums.Zpos 1%positive)))) _
                                        (@Stdlib.ZArith.BinInt.Z.of_nat (@Corelib.Init.Datatypes.S
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Stdlib.ZArith.Znat.Nat2Z.inj_succ (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))); cbv beta.
                                      first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegS  p/C47Corelib4Init9Datatypes6lengthS !p/I47Corelib4Init9Datatypes4prod00S #p/I45stdpp9bitvector;definitions2bv00S $p/K47Corelib7Numbers7BinNums1N02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S &O1O1S 'Q 'O2S 'p/C46Stdlib5Lists4List6filterS (Q 'p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposS )p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS *p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS +p,2moO1O1O3O2O1p/C56Stdlib6ZArith6BinInt1Z2leS ,p/K47Corelib7Numbers7BinNums1Z01S -p/C56Stdlib6ZArith6BinInt1Z6of_natS .Q !Q 'Q (Q 'Q )Q *Q +p,2moO1O1O3O2O1O2Q  Q !Q #Q $Q %Q &O1O1S  Q  O2S  Q *Q +p,2moO1O1O2O1Q ,Q -Q .Q !Q  Q *Q +p,2moO1O1O2O1O2p/I47Corelib7Numbers7BinNums1Z00S  Q  p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S 'O1p/I47Corelib4Init9Datatypes4list00Q 'O1p/K46Stdlib9micromega6VarMap1t03Q  p/K46Stdlib9micromega6VarMap1t02Q  f2O2f1p/K46Stdlib9micromega6VarMap1t01Q  O1O4p/I46Stdlib9micromega6VarMap1t00Q  O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q  O1S 'p/C46Stdlib9micromega5Tauto5eKindS /p/I47Corelib4Init9Datatypes4unit00S 0Q 0p/K46Stdlib9micromega5Tauto4kind01S 1p/K46Stdlib9micromega5Tauto8GFormula04S 2Q 'Q /Q 0Q 0Q 1p/K46Stdlib9micromega=RingMicromega7Formula01S 3Q  p/K46Stdlib9micromega7EnvRing5PExpr02S 4Q  p/K47Corelib7Numbers7BinNums8positive03S 5O2S 6p/K46Stdlib9micromega=RingMicromega3Op203S 7p/K46Stdlib9micromega7EnvRing5PExpr03S 8Q  Q 4Q  p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O2p/K46Stdlib9micromega7EnvRing5PExpr01Q  p/K47Corelib7Numbers7BinNums1Z02S 4Q 5O1O2S 9O3S :O4p/K47Corelib4Init9Datatypes4unit01S ;O7p/K47Corelib4Init9Datatypes6option02Q 0O1Q 2Q 'Q /Q 0Q 0Q 1Q 3Q  Q 8Q  Q 6Q 9O3Q 7Q 8Q  Q :Q 9O3O4Q ;O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ 'Q 1O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2p/K47Corelib4Init5Logic2eq01p/I47Corelib4Init9Datatypes4bool00S 1p/K47Corelib4Init9Datatypes4bool01S 'O2p/I47Corelib4Init5Logic2eq00Q 1p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q 'O3dp/C46Stdlib9micromega6VarMap4findQ  Q -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0Q  Q  Q ,f0p/C56Stdlib6ZArith6BinInt1Z3addS  f1Q 4Q 5O1O2O2Q ,Q  f1Q 4Q 5O1S 5O2Q  Q  f2Q 5O2Q 5O2O2[h04__x1]0h04__x2]0f0Q .Q !Q #Q $Q %Q &O1O1S &Q &O2S &Q (Q &Q )Q *Q +p,2moO1O1O3O2O1Q .Q !Q &Q *Q +p,2moO1O1O2O1p,3HzbO3h07__arithb0h05cstr0b0h04cstrb0o")) ].
                                    }
                                    { split; [exact
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_madv.noaccess_pos_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len) Hnp) | split; [exact
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_fixed.maps_res_apart_mmap_rw_lit
                                      mo a len Hmr ltac:(lia) G4) | rewrite EL; exact Hthp]]. (*         (G23): the
                                      fresh entry keeps maps_res_apart (ARTM1), as in RT_sys_grant *) }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
              { (*          the V record's one bridge use (header recipe: RT_vgB.mdl_mmap_rw_vg, grant_cov, grant_sh) *)
                exact (HPMc mo (@NodesA_mm.mdl_mmap_rw mo a (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) len))
                  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_vgB.mdl_mmap_rw_vg mo a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) len) Han
                     (grant_cov __ mo len a Hlen Hsz Eul Hg HA) (grant_sh __ mo len a HW Hlen Hsz Eul Hg HA)) HPc). }
            }
          }
        }
      }
    }
  }
  [g24]: {
    intros mo H.
    destruct H as [HA _H1].
    destruct (HA) as [_H2 [_H00 [_H10 [_H20 [_H3 [_H4 [_H5 [Hisp _H6]]]]]]]].
    change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.sub (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) (@Stdlib.ZArith.BinInt.Z.mul (@Stdlib.ZArith.BinInt.Z.mul (@Corelib.Numbers.BinNums.Zpos 8%positive) (@Corelib.Numbers.BinNums.Zpos 1024%positive)) (@Corelib.Numbers.BinNums.Zpos 1024%positive))) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 47%positive))).
    refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)) (fun (z :
      Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.sub z
      (@Stdlib.ZArith.BinInt.Z.mul (@Stdlib.ZArith.BinInt.Z.mul (@Corelib.Numbers.BinNums.Zpos 8%positive)
      (@Corelib.Numbers.BinNums.Zpos 1024%positive)) (@Corelib.Numbers.BinNums.Zpos 1024%positive)))
      (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos
      47%positive)))) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
      mo))) Hisp); cbv beta.
    first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S )Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S *Q !Q .O1S /f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q *Q /O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1Q !Q  O1O2O2[[Q $Q 'Q *O2S *Q +Q ,Q !Q #O1S ,Q !Q  O1S )f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q ,Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S +O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q +O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q +O1O2O2[[f2p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S *p/C56Stdlib6ZArith6BinInt1Z7compareS /Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q )O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1O2O2[f5Q +Q *Q /Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S )Q !Q .O1O2O2[f8Q +Q *Q /Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S &p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S )O1p/I47Corelib4Init9Datatypes4list00Q )O1p/K46Stdlib9micromega6VarMap1t02Q &f1O2p/I46Stdlib9micromega6VarMap1t00Q &O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q &O1S )p/C46Stdlib9micromega5Tauto5eKindS /p/I47Corelib4Init9Datatypes4unit00S *Q *p/K46Stdlib9micromega5Tauto4kind01S .p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q /Q *Q *Q .p/K46Stdlib9micromega=RingMicromega7Formula01S ,Q &p/K46Stdlib9micromega7EnvRing5PExpr02Q &p/K47Corelib7Numbers7BinNums8positive03O2S -p/K46Stdlib9micromega=RingMicromega3Op203S 0p/K46Stdlib9micromega7EnvRing5PExpr01S 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 2O1O2O4p/K47Corelib4Init9Datatypes4unit01S 3O7p/K47Corelib4Init9Datatypes6option02Q *O1Q  Q )Q /Q *Q *Q .Q ,Q &p/K46Stdlib9micromega7EnvRing5PExpr04Q &Q -p/K46Stdlib9micromega7EnvRing5PExpr05S -Q &Q -Q &Q 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S -O1O2Q 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1S ,O1O2S *O3Q *O3O3Q 0p/K46Stdlib9micromega7EnvRing5PExpr07Q &Q 1Q &Q !Q #O1O2p/K47Corelib7Numbers7BinNums1N02Q %O1O3O4Q 3O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q .O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S .O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q .O3dp/C46Stdlib9micromega6VarMap4findQ &Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q &Q $f0Q !Q 2O1O2Q $p/C56Stdlib6ZArith6BinInt1Z3subf1p/C56Stdlib6ZArith6BinInt1Z3mulS $Q $Q !Q -O1Q !Q ,O1S ,O2Q ,O2O2Q (Q !Q #O1Q !Q %O1O2O2[h04__x1]0f0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layp,2__O1O1p,4Hsp2O2h07__arithb0h07__sat45b0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0o")) ].
  }
  [gHint]: {
    (*             item 1: the NULL hint, from grant_node's new Pm conjunct areg ms 10 = 0 *)
    intros ms HPm. destruct (Hm ms HPm) as [_ [S10 _]]. exact S10.
  }
  [gWin]: {
    (*             item 2: the window, from ARTM_A, the AST config's MInv and ledger_gap_win *)
    intros mo Hmo HMI. cbv beta in Hmo. destruct Hmo as [HA HPc]. rewrite Hrd.
    exact (ledger_gap_win __ mo len HW HA HMI Hlen Hlal Hsz Heg).
  }
}
[g8]: {
  intros c Hc.
  exact Hc.
}
[g9]: {
  intros c H.
  destruct H as [a [Ha Hc]].
  exists (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a).
  split.
  { exact Ha. }
  {
    refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
      Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) (fun (l :
      (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)))
      => (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A) l (K
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (fun (mo :
      LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A (__'
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) mo) (PMc mo))) c)) _
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow (__'
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) (EA
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))); cbv beta.
    exact Hc.
  }
}

 Qed.

(* grant_node_okVP: grant_node_okV's text with ast_mmap_anon_rwP, whose new premise gives place_at at the
   grant-time model *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA_mmP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_placeP.

Theorem grant_node_okVP : grant_nodeVP.
Proof.
(*                           depot surgery on its KReplay proof *)
(*                       decompiled from its KReplay proof *)
intros __ __' PMc Pm K len HPMc _H HW Hlen Hlal Hsz Heg H__' Hm.
destruct (HW) as [HL _H0].
destruct ((@rt_wf_budget __ HW)) as [Haw Heg38].
destruct (HL) as [[Hsp1 Hsp2] H0].
change (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ASTA
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __ PMc Pm) (fun (c :
  LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@Corelib.Init.Logic.ex Corelib.Numbers.BinNums.Z (fun (P :
  Corelib.Numbers.BinNums.Z) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __ P len)
  (@Corelib.Init.Logic.and (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at
  PMc __ P len) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ASTA
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P) PMc (K P) c))))))).
assert (Hrd : (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@LinuxProcessSemantics.LinuxProcessSem.State.page_round_up_Z len) len)).
{
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.AllocSim.page_round_up_Z_aligned len ?[g1]
    ?[g2]).
  [g1]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1Q !Q  O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S ,Q !Q  O1S )f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q ,Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S +O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q +O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q +O1O2O2[[f2p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S -p/C56Stdlib6ZArith6BinInt1Z7compareS .Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q )O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1O2O2[f5Q +Q -Q .Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S !O1p/I47Corelib4Init9Datatypes4list00Q !O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S !p/C46Stdlib9micromega5Tauto5eKindS #p/I47Corelib4Init9Datatypes4unit00S (Q (p/K46Stdlib9micromega5Tauto4kind01S )p/K46Stdlib9micromega5Tauto8GFormula04S .Q !Q #Q (Q (Q )p/K46Stdlib9micromega=RingMicromega7Formula01S -Q %p/K46Stdlib9micromega7EnvRing5PExpr01Q %Q 'O2S  p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S ,O4p/K47Corelib4Init9Datatypes4unit01S *O7p/K47Corelib4Init9Datatypes6option02Q (O1Q .Q !Q #Q (Q (Q )Q -Q %Q  p/K46Stdlib9micromega=RingMicromega3Op203Q ,O4Q *O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ !Q )O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S )O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q )O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q &Q 'f0O2Q $Q 'f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0o")) ]. }
  [g2]: {
    exact Hlal.
  }
}
assert (HAB : (@Stdlib.ZArith.BinInt.Z.le
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __))
  (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.add
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.AL0_MAX))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.AMAIN_MAX)))) by exact
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_fixed.A_bytes_rtA_allow __ HL Haw).
assert (EA : (forall (P : Corelib.Numbers.BinNums.Z), (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list
  (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow (__' P))
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __)))).
{
  intros P.
  destruct ((H__' P)) as [EL [Eaw _H1]].
  change (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw
    (__' P)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))))).
  refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
    Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __) (fun (l :
    (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)))
    => (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) l (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)))))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)))))) _
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw (__' P)) Eaw); cbv beta.
  refine (@Corelib.Init.Logic.eq_ind_r
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __) (fun (l :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA) =>
    (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z)) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z
    Corelib.Numbers.BinNums.Z) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw
    __) (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0 l)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main l)))
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.aw __)
    (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_al0
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __))
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.allow_main
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)))))) _
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay (__' P)) EL); cbv beta.
  reflexivity.
}
change (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_allow
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __) Pm (fun (mo :
  LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ARTM
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) __ mo) (PMc mo)))) (fun (c :
  LinuxProcessSemantics.LinuxProcessSem.Run.config) => (@Corelib.Init.Logic.ex Corelib.Numbers.BinNums.Z (fun (P :
  Corelib.Numbers.BinNums.Z) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __ P len)
  (@Corelib.Init.Logic.and (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at
  PMc __ P len) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.rt_allow
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P)) (K P) (fun (mo :
  LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.ARTM
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.RTA) (__' P) mo) (PMc mo)))
  c))))))).
refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.cps_conseq
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs) ?[g3] ?[g4] ?[g5] ?[g6]
  ?[g7] ?[g8] ?[g9]).
[g3]: {
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) Pm ?[g10]).
  [g10]: {
    intros mo.
    exact (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A __ mo) (PMc mo)).
  }
}
[g5]: {
  intros c.
  refine (@Corelib.Init.Logic.ex (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) ?[g12]).
  [g12]: {
    intros a.
    refine (Corelib.Init.Logic.and (Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at PMc __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)) ?[g13]).
    [g13]: {
      refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) (K
        (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) ?[g14] c).
      [g14]: {
        intros mo.
        exact (@Corelib.Init.Logic.and
          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A (__'
          (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) mo) (PMc mo)).
      }
    }
  }
}
[g7]: {
  refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mmP.ast_mmap_anon_rwP
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtImageB.rtb_psegs)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.asegs_wx)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_defs.asegs_below)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) Pm ?[g18] (fun (a
    : (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))) => (@Corelib.Init.Logic.and
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at PMc __
    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len))) ?[g19] ?[g20] len
    ?[g21] ?[g22] ?[g23] ?[g24] ?[gHint] ?[gWin]).
  [g21]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q *O1O2O2[[Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1S *O2O2[[Q $Q 'Q !Q #O1O2S -Q +Q ,Q !Q #O1S ,Q !Q  O1S /f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q ,Q /O2S /O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S -p/C56Stdlib6ZArith6BinInt1Z7compareS 0Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q *O2Q &Q 'Q /O2[f5Q +Q -Q 0Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f8Q +Q -Q 0Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S 0p/C46Stdlib9micromega5Tauto5eKindS -p/I47Corelib4Init9Datatypes4unit00S /Q /p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S )Q 0Q -Q /Q /Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 1Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 2p/K46Stdlib9micromega=RingMicromega3Op203p/K46Stdlib9micromega7EnvRing5PExpr07S 3Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 4Q %Q !Q #O1S 5O2S 6p/K47Corelib7Numbers7BinNums1N02S 7Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 8O7p/K47Corelib4Init9Datatypes6option02Q /O1S 9Q ,Q 0Q -Q /Q /Q *Q )Q 0Q -Q /Q /Q *Q 1Q %Q 4Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205S 4Q 2O4Q 8O7S ,Q 9p/K46Stdlib9micromega5Tauto8GFormula05Q 0Q -Q /Q /Q *Q ,Q )Q 0Q -Q /Q /Q *Q 1Q %Q 2Q 4Q 3Q %Q 6Q 7Q  O1O3O4Q 8O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 0Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q &Q 'f2O2Q &f2Q (Q 5Q !Q  O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat45b0h07__sat43b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0o")) ]. }
  [g22]: {
    intros ms HPm.
    destruct ((Hm ms HPm)) as [S1 [S10 [S2 [S3 [S4 [S5 S6]]]]]].
    split.
    { exact S1. }
    {
      split.
      { exact S2. }
      {
        split.
        { exact S3. }
        {
          split.
          { exact S4. }
          {
            split.
            { exact S5. }
            {
              intros a [Ha Hpa].
              rewrite Hrd.
              ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p,2S6p/C45stdpp9bitvector;definitions;bv_unsignedS  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S #O1S $p,1aO2S %p,2HaO2p,1KQ %p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib5RzCPS5nretAS &p,2msp/K4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01S 'p/C45stdpp9bitvector;definitions7Z_to_bvS (Q $Q %O2S %p/K47Corelib4Init9Datatypes4list01S )p/I47Corelib4Init9Datatypes4prod00S *p/I45stdpp9bitvector;definitions2bv00S +Q $O1S ,p/I47Corelib4Init9Datatypes4list00S -Q +Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S .O1O1O1O2O1p/K47Corelib4Init9Datatypes4list02S /Q *Q ,Q ,O2S 0p/K47Corelib4Init9Datatypes4prod01S 1Q ,Q ,Q %Q (Q $p,3lenO2O4Q )Q 0O1S 0O3Q 0Q )p/I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00S 0O1Q )Q *Q ,p/I47Corelib4Init9Datatypes3nat00S ,O2O1O6O2O2p/C47Corelib4Init5Logic6eq_indQ +Q !Q #O1S $O1S %Q (Q $Q  Q $p,1aO2S 2O2Q %p,1KQ  Q !Q #O1S #p,1aO2Q &p,2msQ 'f0Q )Q *Q +Q #O1S  Q -Q +Q !Q .O1O1O1O2O1Q /Q *Q  Q  O2S 3Q 1Q  Q  f0Q (Q #p,3lenO2O4Q )Q 3O1S 3O3Q 3Q )Q 0O1Q )Q *Q  Q ,O2O1O6O2O2h01bW0f0p,1ap/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib6MStateCZ_to_bv_bv_unsignedp,1aO1O6p,1KQ 2Q &p,2msQ 'p,1aQ )Q *Q %Q -Q +Q !Q .O1O1O1O2O1Q /Q *Q %Q %O2S /Q 1Q %Q %p,1aQ (Q $p,3lenO2O4Q )Q /O1S /O3Q /Q )Q 0O1Q )Q *Q %Q ,O2O1O6O2O2f0h01Xb0h01Xb0o")).
            }
          }
        }
      }
    }
  }
  [g23]: {
    intros mo H.
    destruct H as [HA HPc].
    destruct (HA) as [Hperm [Eres [Elim [Heu [Hwf [Hlz [Hsep [Hisp [Hcf [Hsl [Hzb [Hnp [Hmr Hthp]]]]]]]]]]]]].
    refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) =>
      (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.model_ivs_wf mo)
      (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.lazy_in_maps mo)
      (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.FO.P04.Mmap.vm_gap_available
      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo) z) Corelib.Init.Datatypes.true)
      (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.add
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.eager_used mo) z)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.A_bytes
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __)))
      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_limit (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
      mo))) (forall (a : (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))), (forall (_ :
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.grant_ok34 mo z a)), (forall (_ :
      ((@LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is
      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo) (@LinuxProcessSemantics.LinuxProcessSem.State.kb_thp
      (@LinuxProcessSemantics.LinuxProcessSem.State.m_kernel mo)) (@stdpp.bitvector.definitions.Z_to_bv
      (@Corelib.Numbers.BinNums.Npos 64%positive) 0%Z) z a) = true)), (@Corelib.Init.Logic.and (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_stmt.sgrant_ok __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len)
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at PMc __
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len))
      (@Corelib.Init.Logic.and (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A
      (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw mo a
      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) z))) (PMc
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw mo a
      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) z))))))))))))) _
      (@LinuxProcessSemantics.LinuxProcessSem.State.page_round_up_Z len) Hrd); cbv beta.
    split.
    { exact Hwf. }
    {
      split.
      { exact Hlz. }
      {
        split.
        { exact (@ledger_gap __ mo len HW HA Hlen Hlal Hsz). }
        {
          split.
          { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_usage:usage_nodep,2__p/C56Stdlib6ZArith6BinInt1Z3addS  p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerS !p,2__O1p,3lenO2p,2HLp/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS #p/K47Corelib7Numbers7BinNums1Z02S $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S %O1S &Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 'O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS (p/K47Corelib7Numbers7BinNums1Z01S )Q &O2p/C56Stdlib6ZArith6BinInt1Z2leS &Q )Q $Q 'O1S *O2Q (Q )p/C56Stdlib6ZArith6BinInt1Z3powS +Q $Q %O1S ,Q $Q 'O1S -O2O2[[Q &Q )Q $Q %O1S .O2S /p/I47Corelib4Init5Logic4True00S 0p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 1Q $Q %O1S 2Q $Q 'O1S 3f1O3Uh02HaW0Q /Q 0Q &Q )Q +Q 2Q 3O2S 3O2[h02Ha]0Q #Q ,Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S /O1O2Q (Q )Q ,O2Q &Q )Q $Q /O1S 4O2Q (Q )Q +Q $Q %O1S 5Q $Q /O1S 6O2O2[[Q &Q )Q 2O2S 7Q 0Q 1Q $Q %O1S 8Q $Q /O1S 9f1O3Uh02HaW0Q 7Q 0Q &Q )Q +Q 8Q 9O2S 7O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS :p,3lenQ $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S ;O1O2Q &Q )p,3lenO2Q &Q )Q $Q ;O1S <O2Q &Q )p/C56Stdlib6ZArith6BinInt1Z6moduloS =p,3lenQ $Q ;O1S >O2O2[[f2p/K47Corelib4Init5Logic2eq01S ?p/I47Corelib4Init9Datatypes:comparison00S @p/C56Stdlib6ZArith6BinInt1Z7compareS AQ )Q 8O2O2Q (Q )Q 8O2eO1Q &Q )Q 9O2Q (Q )Q +Q $Q %O1S 9Q $Q /O1S 8O2S BO2[f5Q ?Q @Q AQ )Q 9O2O2Q (Q )Q 9O2eS CO1Q &Q )Q $Q 'O1O2Q (Q )Q +Q $Q %O1S DQ $Q 'O1S EO2O2[p/I47Corelib7Numbers7BinNums1Z00S FQ FQ FQ Fp/K47Corelib4Init9Datatypes4list01S Gp/I46Stdlib9micromega:ZMicromega;ZArithProof00S HO1p/I47Corelib4Init9Datatypes4list00S IQ HO1p/K46Stdlib9micromega6VarMap1t03S JQ FQ JQ Fp/K46Stdlib9micromega6VarMap1t02S KQ Ff4O2f2p/K46Stdlib9micromega6VarMap1t01S LQ FO1O4f1Q KQ Ff3O2O4p/I46Stdlib9micromega6VarMap1t00S MQ FO1p/K46Stdlib9micromega5Tauto8GFormula08S Np/I46Stdlib9micromega=RingMicromega7Formula00S OQ FO1S Pp/C46Stdlib9micromega5Tauto5eKindS Qp/I47Corelib4Init9Datatypes4unit00S RQ Rp/K46Stdlib9micromega5Tauto4kind01S Sp/K46Stdlib9micromega5Tauto8GFormula04S TQ PQ QQ RQ RQ Sp/K46Stdlib9micromega=RingMicromega7Formula01S UQ Fp/K46Stdlib9micromega7EnvRing5PExpr03S VQ FQ VQ Fp/K46Stdlib9micromega7EnvRing5PExpr02S WQ Fp/K47Corelib7Numbers7BinNums8positive03S XO2S YQ WQ FQ %O2S ZO3Q WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1S [O2S ]O3p/K46Stdlib9micromega=RingMicromega3Op203S ^Q WQ Fp/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1S _O2S `O4p/K47Corelib4Init9Datatypes4unit01S aO7p/K47Corelib4Init9Datatypes6option02S bQ RO1Q TQ PQ QQ RQ RQ SQ UQ FQ VQ FQ YQ VQ FQ ZQ ]O3O3Q ^Q `O4Q aO7O8p/C46Stdlib9micromega5Tauto8BFormulaS `Q PQ SO2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundS Pf0f2Q ?p/I47Corelib4Init9Datatypes4bool00S ]p/K47Corelib4Init9Datatypes4bool01S ZO2p/I47Corelib4Init5Logic2eq00S YQ ]p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerS cf0f2O2Q ZO3dp/C46Stdlib9micromega6VarMap4findS dQ FQ )f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0Q FQ FQ FQ FQ &Q  Q  f0f1O2f2O2f3O2Q &Q  f1Q  f2f3O2O2f4O2[h04__x1]0h04__x2]0h04__x3]0h04__x4]0f0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9EAGER_MAXp,3lenQ !p,2__O1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct7A_bytesS ep/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state2awp,2__O1O1p,3HegO5h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0O4Q &Q  Q  p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6E0_MAXS fQ  Q !p,2__O1p,3lenO2O2Q ep/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state9rtA_allowS gp,2__O1O1O2p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7VMLIMITS hO2Q #Q .Q *O2Q (Q )Q .O2Q &Q )Q -O2Q (Q )Q 3O2[[Q &Q )Q ,O2S ,Q 0Q 1Q 5Q $Q 'O1S 3f1O3Uh02HaW0Q ,Q 0Q &Q )Q +Q 5Q 3O2O2[h02Ha]0Q #Q 2Q 4O2Q (Q )Q 2O2Q &Q )Q 6O2Q (Q )Q 7O2[[Q &Q )Q 5O2S 5Q 0Q 1Q 9Q 8f1O3Uh02HaW0Q 5Q 0Q &Q )Q BO2[h02Ha]0Q :p,3lenQ <O2Q &Q )p,3lenO2Q &Q )Q >O2Q &Q )Q =p,3lenQ $Q ;O1O2O2[[f2Q CO1Q &Q )Q 8O2Q (Q )Q +Q DQ $Q /O1O2O2[f5Q ?Q @Q AQ )Q DO2O2Q (Q )Q DO2eO1Q &Q )Q EO2Q (Q )Q +Q $Q %O1Q $Q 'O1O2O2[Q FQ FQ FQ FQ FQ FQ Fp/K47Corelib4Init9Datatypes4list02Q Hp/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S 'Q Fp/K46Stdlib9micromega=RingMicromega5Psatz02S $Q Fp/K47Corelib4Init9Datatypes3nat02S +Q +Q +Q +p/K47Corelib4Init9Datatypes3nat01S +O1O1S EO1S DO1O2Q 'Q FQ $Q FQ DO2Q 'Q FQ $Q FQ EO2Q $Q FQ +O2O3O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2Q GQ HO1O3Q IQ HO1Q JQ FQ JQ FQ KQ Ff4O2f2Q JQ FQ LQ FO1S Lf7Q KQ Ff6O2O4O4f1Q JQ FQ Lf3Q JQ FQ Lf5Q KQ Ff7O2O4O4O4Q MQ FO1Q NQ OQ FO1S OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ VQ FQ VQ FQ WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O2S MQ VQ FQ WQ Fp/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O2S KQ WQ FQ %O2S %O3O3Q WQ FQ [O2S [O3Q ^Q WQ Fp/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O2S LO4Q aO7Q bQ RO1S bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ WQ FQ XO2S XQ ^Q VQ FQ MQ KO3O4Q aO7Q bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ FQ LQ ^Q WQ FQ _O2S _O4Q aO7Q bQ NQ OQ QQ RQ RQ SQ TQ OQ QQ RQ RQ SQ UQ Fp/K46Stdlib9micromega7EnvRing5PExpr01Q FQ )O2p/K46Stdlib9micromega=RingMicromega3Op205Q %O4Q aO7Q bQ TQ OQ QQ RQ RQ SQ UQ FQ VQ FQ VQ FQ XQ %O3Q [O3Q ^Q _O4Q aO7O8O8O8O8Q `Q OQ SO2Q Pf0f2Q ?Q ]Q ZO2Q YQ ]Q cf0f2O2Q ZO3dQ dQ FQ )f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0h04__x5W0h04__x6W0h04__x7W0Q FQ FQ FQ FQ FQ FQ FQ &Q  Q  f6Q  f4f1O2O2f2O2f5O2Q &f1Q  f7f5O2O2Q &f7f5O2Q (Q )f4O2Q &Q  Q  f4f5O2f6O2f7O2[[[[h04__x1]0h04__x2]0h04__x3]0h04__x4]0h04__x5]0h04__x6]0h04__x7]0f0Q fQ hQ !p,2__O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1Q eQ gp,2__O1O1p,3lenp/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct:eager_usedp,2moO1f8p,3Heup,4Elimp,4HlenO;h07__arithb0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h01Hb0o")) ]. }
          {
            intros a Ha Hpl.
            destruct Ha as [G1 [G2 [G3 [G4 G5]]]].
            assert (Hg : (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@Stdlib.ZArith.BinInt.Z.modulo (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) (@LinuxProcessSemantics.LinuxProcessSem.State.page_size)) Corelib.Numbers.BinNums.Z0) (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (@Corelib.Init.Logic.and (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) len) (@LinuxProcessSemantics.LinuxProcessSem.State.alloc_top (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool (@LinuxProcessSemantics.LinuxProcessSem.State.region_free (@Corelib.Init.Datatypes.app (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_reserved (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Corelib.Init.Datatypes.true))))).
            {
              split.
              { exact G1. }
              {
                split.
                { exact G2. }
                {
                  split.
                  { exact G3. }
                  { exact G4. }
                }
              }
            }
            split.
            { split; [|exact
              (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_placeP.place_at_intro __ PMc
              mo len a HPc HA Hpl)].
              refine (@grant_placement __ mo len a HW HA ?[g25] Hg).
              [g25]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1p,1aO2S 0p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q 0O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S 1f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q 1O2S 1O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS )Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q 1O2[f6Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S )p/C46Stdlib9micromega5Tauto5eKindS 0p/I47Corelib4Init9Datatypes4unit00S 1Q 1p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q 0Q 1Q 1Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 2Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 3p/K46Stdlib9micromega=RingMicromega3Op203p/K46Stdlib9micromega7EnvRing5PExpr07S 4Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 5Q %Q !Q #O1S 6O2S 7Q -Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 8O7p/K47Corelib4Init9Datatypes6option02Q 1O1S 9Q ,Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 5Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205S 5Q 3O4Q 8O7S ,Q 9p/K46Stdlib9micromega5Tauto8GFormula05Q )Q 0Q 1Q 1Q *Q ,Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 3Q 5Q 4Q %Q 7Q -Q /O1O3O4Q 8O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q &Q 'f2O2Q &f2Q (Q 6Q !Q /O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ]. }
            }
            {
              destruct ((H__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) as [EL [Eaw [Hperm' [Heg1 Heg2]]]].
              assert (Eul : (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) len)).
              {
                refine (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.unsigned_lit
                  len ?[g26]).
                [g26]: { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1S 0p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q )Q 0p,1aO2O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S 1f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q 1O2S 1O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS )Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q 1O2[f6Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q )Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S ,O1p/I47Corelib4Init9Datatypes4list00Q ,O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08S ,p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S )p/C46Stdlib9micromega5Tauto5eKindS 0p/I47Corelib4Init9Datatypes4unit00S 1Q 1p/K46Stdlib9micromega5Tauto4kind01S *p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q 0Q 1Q 1Q *p/K46Stdlib9micromega=RingMicromega7Formula01S 2Q %p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2S 3p/K46Stdlib9micromega=RingMicromega3Op203S 4p/K46Stdlib9micromega7EnvRing5PExpr07S 5Q %p/K46Stdlib9micromega7EnvRing5PExpr01S 6Q %Q !Q #O1S 7O2S 8Q -Q .O1O3O4p/K47Corelib4Init9Datatypes4unit01S 9O7p/K47Corelib4Init9Datatypes6option02Q 1O1S :Q ,Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 6Q %Q 'O2S 6p/K46Stdlib9micromega=RingMicromega3Op205S ,Q 3O4Q 9O7Q :p/K46Stdlib9micromega5Tauto8GFormula05Q )Q 0Q 1Q 1Q *Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 6Q 4Q 3O4Q 9O7Q  Q )Q 0Q 1Q 1Q *Q 2Q %Q 3Q ,Q 5Q %Q 8Q -Q /O1O3O4Q 9O7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q *O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S *O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q *O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q $f0Q (Q !Q #O1Q !Q .O1O2O2Q &Q 'f1O2p/I47Corelib4Init5Logic3and00Q $Q 'f2O2Q &f2Q (Q 7Q !Q /O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ]. }
              }
              assert (Han : (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 64%positive)))).
              {
                refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.add (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a) z) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 64%positive)))) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C47Corelib4Init5Logic6eq_indp/I47Corelib7Numbers7BinNums1Z00S  p/C45stdpp9bitvector;definitions;bv_unsignedS !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S $O1S %p/C4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1O2Q  p/C56Stdlib6ZArith6BinInt1Z2leS &p/C56Stdlib6ZArith6BinInt1Z3addS 'Q !Q #Q $O1p,1aO2p,3lenO2p/C56Stdlib6ZArith6BinInt1Z3subS (f0p/C56Stdlib6ZArith6BinInt1Z3mulS )Q )p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S +O1Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1S ,O1S -O2Q -O2O2O2h01zW0p,2G3p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0S -p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layS .p,2__O1O1p,4HispO6Q &Q 'Q !Q %p,1aO2p,3lenO2Q (Q -Q .p,2__O1O1Q )Q )Q *Q +O1Q *Q ,O1S %O2Q %O2O2O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS %Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S /O1S 0Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 1O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS 2p/K47Corelib7Numbers7BinNums1Z01S 3Q 0O2Q &Q 3Q *Q 1O1O2Q 2Q 3p/C56Stdlib6ZArith6BinInt1Z3powS 0Q *Q /O1S 4Q *Q 1O1O2O2[[Q &Q 3Q *Q /O1O2S 5p/I47Corelib4Init5Logic4True00S 6p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 7Q *Q /O1S 8Q *Q 1O1S 9f1O3Uh02HaW0Q 5Q 6Q &Q 3Q 0Q 8Q 9O2O2[h02Ha]0Q %Q 4Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 9O1O2Q 2Q 3Q 4O2Q &Q 3Q *Q 9O1O2Q 2Q 3Q 0Q *Q /O1Q *Q 9O1O2O2[[Q &Q 3Q 8O2S 8Q 6Q 7Q *Q /O1S 4Q *Q 9O1S 5f1O3Uh02HaW0Q 8Q 6Q &Q 3Q 0Q 4Q 5O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS 5Q !Q #Q $O1S 4p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 8O2Q &Q 3Q !Q 4p,1aO2O2Q &Q 3Q 8O2Q &Q 3p/C56Stdlib6ZArith6BinInt1Z6moduloS 4Q !Q #Q $O1p,1aO2Q 8O2O2[[Q 5p,3lenQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S 5O1O2Q &Q 3p,3lenO2Q &Q 3Q *Q 5O1O2Q &Q 3Q 4p,3lenQ *Q 5O1O2O2[[Q %Q *Q /O1S %Q *Q $O1O2Q 2Q 3Q %O2Q &Q 3Q *Q $O1O2Q 2Q 3Q 0Q *Q /O1S %Q *Q $O1S 5O2O2[[Q &Q 3Q *Q /O1O2S 4Q 6Q 7Q *Q /O1S 7Q *Q $O1S 8f1O3Uh02HaW0Q 4Q 6Q &Q 3Q 0Q 7Q 8O2S 8O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 6p/I47Corelib4Init9Datatypes:comparison00S 4p/C56Stdlib6ZArith6BinInt1Z7compareS :Q 3Q %O2O2Q 2Q 3Q %O2eO1Q &Q 3Q 5O2Q 2Q 3Q 8O2[f6Q 6Q 4Q :Q 3Q 7O2O2Q 2Q 3Q 7O2eO1Q &Q 3Q *Q 9O1O2Q 2Q 3Q 0Q *Q /O1S 7Q *Q 9O1O2O2[f9Q 6Q 4Q :Q 3Q 7O2O2Q 2Q 3Q 7O2eO1Q &Q 3Q *Q 1O1O2Q 2Q 3Q 0Q *Q /O1Q *Q 1O1O2O2[Q  Q  Q  p/K47Corelib4Init9Datatypes4list02p/I46Stdlib9micromega:ZMicromega;ZArithProof00S 1p/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S 7Q  p/K46Stdlib9micromega=RingMicromega5Psatz02S :Q  p/K47Corelib4Init9Datatypes3nat02S 4Q 4Q 4Q 4p/K47Corelib4Init9Datatypes3nat01S 4O1O1S 9O1O1O2Q 7Q  Q :Q  Q 9O2Q :Q  Q 4O2O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2p/K47Corelib4Init9Datatypes4list01Q 1O1O3p/I47Corelib4Init9Datatypes4list00Q 1O1p/K46Stdlib9micromega6VarMap1t03S 1Q  Q 1Q  Q 1Q  p/K46Stdlib9micromega6VarMap1t02Q  f3O2f3p/K46Stdlib9micromega6VarMap1t01Q  O1S 1O4f2Q 1O4f1Q 1O4p/I46Stdlib9micromega6VarMap1t00Q  O1p/K46Stdlib9micromega5Tauto8GFormula08S 1p/I46Stdlib9micromega=RingMicromega7Formula00Q  O1S 4p/C46Stdlib9micromega5Tauto5eKindS :p/I47Corelib4Init9Datatypes4unit00S 9Q 9p/K46Stdlib9micromega5Tauto4kind01S 7p/K46Stdlib9micromega5Tauto8GFormula04S 8Q 4Q :Q 9Q 9Q 7p/K46Stdlib9micromega=RingMicromega7Formula01S 5Q  p/K46Stdlib9micromega7EnvRing5PExpr03Q  p/K46Stdlib9micromega7EnvRing5PExpr02S %Q  p/K47Corelib7Numbers7BinNums8positive03O2S ;Q %Q  Q /O2S <O3S =p/K46Stdlib9micromega=RingMicromega3Op203S >p/K46Stdlib9micromega7EnvRing5PExpr04Q  Q %Q  Q +O2S %p/K46Stdlib9micromega7EnvRing5PExpr05S ?Q  Q ?Q  p/K46Stdlib9micromega7EnvRing5PExpr01S ?Q  Q *Q +O1O2Q ?Q  Q *Q ,O1O2S @O3Q @O3O3O4p/K47Corelib4Init9Datatypes4unit01S @O7p/K47Corelib4Init9Datatypes6option02Q 9O1S AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q ?Q  Q 3O2S Bp/K46Stdlib9micromega=RingMicromega3Op205S CQ ;O4Q @O7Q AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q %Q >Q ?Q  Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S %O2O4Q @O7Q AQ 1Q 4Q :Q 9Q 9Q 7Q 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q BQ CQ <O4Q @O7Q AQ 8Q 4Q :Q 9Q 9Q 7Q 5Q  Q =Q >p/K46Stdlib9micromega7EnvRing5PExpr07Q  Q ?Q  Q *Q /O1O2Q #Q $O1O3O4Q @O7O8O8O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 4Q 7O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 6p/I47Corelib4Init9Datatypes4bool00S 6p/K47Corelib4Init9Datatypes4bool01S 7O2p/I47Corelib4Init5Logic2eq00Q 6p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q 7O3dp/C46Stdlib9micromega6VarMap4findQ  Q 3f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0Q  Q  Q  Q &Q 'f0f1O2Q (f2Q )Q )Q *Q +O1Q *Q ,O1S ,O2Q ,O2O2O2Q 2Q 3f1O2Q &f4Q %O2Q 2Q 3f4O2Q &Q 'f4f5O2Q 0Q *Q /O1Q *Q $O1O2O2[[[[h04__x1]0h04__x2]0h04__x3]0f0Q -Q .p,2__O1O1p,3lenQ !Q #Q $O1p,1aO2f<p,2G2p,4Hsp2p,4HlenO7h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h02G3b0o")) ].
              }
              split.
              {
                split.
                {
                  rewrite
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps mo
                    a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                  change (@Stdlib.Sorting.Permutation.Permutation (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))).
                  assert (E : (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))) (@Corelib.Init.Datatypes.cons
                    (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))).
                  {
                    refine
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.filter_cons_pos
                      (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                      64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) ?[g27]).
                    [g27]: {
                      change (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))).
                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 z)) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                      first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S )Q !Q .O1S *f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q )Q *O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS *p/C45stdpp9bitvector;definitions;bv_unsignedS )p/K47Corelib7Numbers7BinNums1N02S -p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S /O1S 0p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q $Q 'Q )Q 0p,1aO2O2Q $Q 'Q 1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6moduloS 0Q )Q -Q /O1p,1aO2Q 1O2O2[[Q *p,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S *O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q *O1O2Q $Q 'Q 0p,3lenQ !Q *O1O2O2[[Q  Q !Q #O1S  Q !Q /O1O2Q &Q 'Q  O2Q $Q 'Q !Q /O1O2Q &Q 'Q (Q !Q #O1S  Q !Q /O1S *O2O2[[Q $Q 'Q !Q #O1O2S 0Q +Q ,Q !Q #O1S ,Q !Q /O1S /f1O3Uh02HaW0Q 0Q +Q $Q 'Q (Q ,Q /O2S /O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S 0p/C56Stdlib6ZArith6BinInt1Z7compareS 1Q 'Q  O2O2Q &Q 'Q  O2eO1Q $Q 'Q *O2Q &Q 'Q /O2[f6Q +Q 0Q 1Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S ,Q !Q .O1O2O2[f9Q +Q 0Q 1Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S %p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S !O1p/I47Corelib4Init9Datatypes4list00Q !O1p/K46Stdlib9micromega6VarMap1t02Q %f1O2p/I46Stdlib9micromega6VarMap1t00Q %O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q %O1S !p/C46Stdlib9micromega5Tauto5eKindS #p/I47Corelib4Init9Datatypes4unit00S (Q (p/K46Stdlib9micromega5Tauto4kind01S $p/K46Stdlib9micromega5Tauto8GFormula04Q !Q #Q (Q (Q $p/K46Stdlib9micromega=RingMicromega7Formula01Q %p/K46Stdlib9micromega7EnvRing5PExpr01Q %Q 'O2p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q %p/K47Corelib7Numbers7BinNums8positive03O2O4p/K47Corelib4Init9Datatypes4unit01O7S #p/K47Corelib4Init9Datatypes6option02Q (O1Q #O8p/C46Stdlib9micromega5Tauto8BFormulaQ !Q $O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S $O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q $O3dp/C46Stdlib9micromega6VarMap4findQ %Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q %Q &Q 'f0O2Q &Q 'f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0o")) ].
                    }
                  }
                  rewrite E.
                  refine (@Stdlib.Sorting.Permutation.Permutation_trans (@Corelib.Init.Datatypes.prod
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                    (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                    (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                    (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                    (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))) (@Corelib.Init.Datatypes.cons
                    (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                    (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                    64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps __))
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                    (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) ?[g28]
                    ?[g29]).
                  [g28]: { ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/K46Stdlib7Sorting;Permutation;Permutation02p/I47Corelib4Init9Datatypes4prod00p/I45stdpp9bitvector;definitions2bv00p/K47Corelib7Numbers7BinNums1N02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S  O1S !Q !O2S #p/K47Corelib4Init9Datatypes4prod01Q !Q !p,1ap/C45stdpp9bitvector;definitions7Z_to_bvQ  p,3lenO2O4p/C46Stdlib5Lists4List6filterQ #p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposp/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsp,2moO1O1O3p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state7rt_mapsp,2__O1p,5HpermO5o")). }
                  [g29]: {
                    refine (@Stdlib.Sorting.Permutation.Permutation_sym (@Corelib.Init.Datatypes.prod
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))
                      (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                      (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                      (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                      (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps __))
                      ?[g30]).
                    [g30]: {
                      assert (Hperm'0 : (@Stdlib.Sorting.Permutation.Permutation (@Corelib.Init.Datatypes.prod
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps (__'
                        (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)))
                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Corelib.Init.Datatypes.pair
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                        __)))).
                      {
                        refine (@Corelib.Init.Logic.eq_ind (@stdpp.bitvector.definitions.bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.Z_to_bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.bv_unsigned
                          (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (fun (b : (@stdpp.bitvector.definitions.bv
                          (@Corelib.Numbers.BinNums.Npos 64%positive))) => (@Stdlib.Sorting.Permutation.Permutation
                          (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                          64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                          (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                          a))) (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                          (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                          (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                          (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos
                          64%positive)) (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)) b
                          (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rt_maps
                          __)))) _ a
                   (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.MState.Z_to_bv_bv_unsigned
                          a)); cbv beta.
                        exact Hperm'.
                      }
                      exact Hperm'0.
                    }
                  }
                }
                {
                  split.
                  {
                    rewrite
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                    exact Eres.
                  }
                  {
                    split.
                    {
                      rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)).
                      exact Elim.
                    }
                    {
                      split.
                      { first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mmEeager_used_mmap_rw_lep,2mop,1ap/C45stdpp9bitvector;definitions7Z_to_bvS  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S #O1S $p,3lenO2p/C47Corelib4Init5Logic5proj1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS>BackingAlgebra6ivs_wfS %p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsp/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS &p,2moO1O1O1p/I47Corelib4Init5Logic3and00S 'Q %p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessQ &p,2moO1O1O1Q 'Q %p/C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyp,2moO1O1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanCeil:init_sp_okQ &p,2moO1O1O2O2p,3HwfO3p,3HanO5p/C56Stdlib6ZArith6BinInt1Z2leS &p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS8AsanAcct:eager_usedS %p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm;mdl_mmap_rwS 'p,2mop,1aQ  Q $p,3lenO2O3O1p/C56Stdlib6ZArith6BinInt1Z3addS (Q %p,2moO1p/C45stdpp9bitvector;definitions;bv_unsignedS )Q $Q  Q $p,3lenO2O2O2O2p/C47Corelib4Init5Logic6eq_indp/I47Corelib7Numbers7BinNums1Z00S $Q )Q !Q #O1S *Q  Q *p,3lenO2O2Q $Q &Q %Q 'p,2mop,1aQ  Q !Q #O1p,3lenO2O3O1Q (Q %p,2moO1f0O2O2h01zW0f0p,3lenp,3EulO6Q &Q %Q 'p,2mop,1aQ  Q *p,3lenO2O3O1Q (Q %p,2moO1p,3lenO2O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS *p/K47Corelib7Numbers7BinNums1Z02S +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S ,O1S -Q +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS /p/K47Corelib7Numbers7BinNums1Z01S 0Q -O2Q &Q 0Q +Q .O1O2Q /Q 0p/C56Stdlib6ZArith6BinInt1Z3powS -Q +Q ,O1S 1Q +Q .O1O2O2[[Q &Q 0Q +Q ,O1O2S 2p/I47Corelib4Init5Logic4True00S 3p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 4Q +Q ,O1S 5Q +Q .O1S 6f1O3Uh02HaW0Q 2Q 3Q &Q 0Q -Q 5Q 6O2O2[h02Ha]0Q *Q 1Q +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 6O1O2Q /Q 0Q 1O2Q &Q 0Q +Q 6O1O2Q /Q 0Q -Q +Q ,O1Q +Q 6O1O2O2[[Q &Q 0Q 5O2S 5Q 3Q 4Q +Q ,O1S 1Q +Q 6O1S 2f1O3Uh02HaW0Q 5Q 3Q &Q 0Q -Q 1Q 2O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS 2Q )Q !Q #O1S 1p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 5O2Q &Q 0Q )Q 1p,1aO2O2Q &Q 0Q 5O2Q &Q 0p/C56Stdlib6ZArith6BinInt1Z6moduloS 1Q )Q !Q #O1p,1aO2Q 5O2O2[[Q 2p,3lenQ +p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S 2O1O2Q &Q 0p,3lenO2Q &Q 0Q +Q 2O1O2Q &Q 0Q 1p,3lenQ +Q 2O1O2O2[[Q *Q +Q ,O1S *Q +Q #O1O2Q /Q 0Q *O2Q &Q 0Q +Q #O1O2Q /Q 0Q -Q +Q ,O1S *Q +Q #O1S 2O2O2[[Q &Q 0Q +Q ,O1O2S 1Q 3Q 4Q +Q ,O1S 4Q +Q #O1S 5f1O3Uh02HaW0Q 1Q 3Q &Q 0Q -Q 4Q 5O2S 5O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 3p/I47Corelib4Init9Datatypes:comparison00S 1p/C56Stdlib6ZArith6BinInt1Z7compareS 7Q 0Q *O2O2Q /Q 0Q *O2eO1Q &Q 0Q 2O2Q /Q 0Q 5O2[f6Q 3Q 1Q 7Q 0Q 4O2O2Q /Q 0Q 4O2eO1Q &Q 0Q +Q 6O1O2Q /Q 0Q -Q +Q ,O1S 4Q +Q 6O1O2O2[f9Q 3Q 1Q 7Q 0Q 4O2O2Q /Q 0Q 4O2eO1Q &Q 0Q +Q .O1O2Q /Q 0Q -Q +Q ,O1Q +Q .O1O2O2[Q $Q $Q $Q $Q $Q $Q $p/K47Corelib4Init9Datatypes4list02p/I46Stdlib9micromega:ZMicromega;ZArithProof00S .p/K46Stdlib9micromega:ZMicromega;ZArithProof02p/K46Stdlib9micromega=RingMicromega5Psatz06S +Q $p/K46Stdlib9micromega=RingMicromega5Psatz02S -Q $p/K47Corelib4Init9Datatypes3nat02S 4Q 4Q 4Q 4Q 4p/K47Corelib4Init9Datatypes3nat01S 4O1O1S 7O1O1S 1O1O2Q +Q $Q -Q $Q 1O2Q +Q $Q -Q $Q 7O2Q -Q $Q 4O2O3O3O3p/K46Stdlib9micromega:ZMicromega;ZArithProof01O2p/K47Corelib4Init9Datatypes4list01Q .O1O3p/I47Corelib4Init9Datatypes4list00Q .O1p/K46Stdlib9micromega6VarMap1t03S .Q $Q .Q $Q .Q $p/K46Stdlib9micromega6VarMap1t01Q $O1S 4f4Q .Q $p/K46Stdlib9micromega6VarMap1t02S -Q $f7O2f7Q 4O4O4f2Q 4O4f1Q .Q $Q .Q $Q .Q $Q -Q $f6O2f7Q 4O4f7Q 4O4f3Q -Q $f5O2O4O4p/I46Stdlib9micromega6VarMap1t00Q $O1p/K46Stdlib9micromega5Tauto8GFormula08S -p/I46Stdlib9micromega=RingMicromega7Formula00Q $O1S 4p/C46Stdlib9micromega5Tauto5eKindS .p/I47Corelib4Init9Datatypes4unit00S 7Q 7p/K46Stdlib9micromega5Tauto4kind01S +p/K46Stdlib9micromega5Tauto8GFormula04S 1Q 4Q .Q 7Q 7Q +p/K46Stdlib9micromega=RingMicromega7Formula01S 6Q $p/K46Stdlib9micromega7EnvRing5PExpr02S 5Q $p/K47Corelib7Numbers7BinNums8positive03O2S 2p/K46Stdlib9micromega=RingMicromega3Op203S *p/K46Stdlib9micromega7EnvRing5PExpr03S 8Q $Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O2S 9Q 5Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O2S :O3O4p/K47Corelib4Init9Datatypes4unit01S ;O7p/K47Corelib4Init9Datatypes6option02Q 7O1S <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 8Q $Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O2S =Q :O3Q *Q 5Q $p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O2S >O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $p/K46Stdlib9micromega7EnvRing5PExpr01Q $Q 0O2S ?p/K46Stdlib9micromega=RingMicromega3Op205S @Q 5Q $p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O2O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 9Q *Q 8Q $Q 5Q $Q ,O2S ,Q =O3O4Q ;O7Q <Q -Q 4Q .Q 7Q 7Q +Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q ?Q @Q :O4Q ;O7Q <Q 1Q 4Q .Q 7Q 7Q +Q 6Q $Q 2Q *Q 8Q $Q ,Q >O3O4Q ;O7O8O8O8O8O8p/C46Stdlib9micromega5Tauto8BFormulaQ 4Q +O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 3p/I47Corelib4Init9Datatypes4bool00S 3p/K47Corelib4Init9Datatypes4bool01S +O2p/I47Corelib4Init5Logic2eq00Q 3p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q +O3dp/C46Stdlib9micromega6VarMap4findQ $Q 0f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0h04__x5W0h04__x6W0h04__x7W0Q $Q $Q $Q $Q $Q $Q $Q &f0Q (f5f3O2O2Q &Q (f5f4O2f3O2Q /Q 0f8O2Q &f8Q (f4f7O2O2Q /Q 0f7O2Q &f5Q (f6f7O2O2[[[[[h04__x1]0h04__x2]0h04__x3]0h04__x4]0h04__x5]0h04__x6]0h04__x7]0f0Q )Q !Q #O1S #p,1aO2Q %p,2moO1p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state8rt_eagerS !p,2__O1p,3lenQ !p,3__'Q )Q #p,1aO2O1O1p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state6E0_MAXQ %Q 'p,2mop,1aQ  Q #p,3lenO2O3O1f<p,4Heg1p,2G2p,3Heup,4HlenO<h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h03Hleb0h03Hleb0o")) ]. }
                      {
                        split.
                        { exact
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.model_ivs_wf_mmap_rw
                          mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)
                          Hwf Han). }
                        {
                          split.
                          { exact
                      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.lazy_in_maps_mmap_rw
                            mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)
                            Hlz). }
                          {
                            split.
                            {
                              rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive)
                                len)).
                              ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/K46Stdlib5Lists4List>ForallOrdPairs02p/I47Corelib4Init9Datatypes4prod00S  p/I45stdpp9bitvector;definitions2bv00S !p/K47Corelib7Numbers7BinNums1N02S #p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S $O1S %O1S &Q &O2p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A6RT_rep8iv_apartS 'p/K47Corelib4Init9Datatypes4prod01S (Q &Q &p,1ap/C45stdpp9bitvector;definitions7Z_to_bvS &Q %p,3lenO2O4p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS %p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS )p,2moO1O1p/I46Stdlib5Lists4List6Exists00p4p710S *f0p-0[S +p/I47Corelib4Init9Datatypes4list00S ,f1O1S -p/I47Corelib4Init5Logic3and00S .p/I47Corelib5Lists7ListDef6Forall00S /f2f1f0O3f3p/C46Stdlib5Lists4List2InS 0f4f0f2O3f4f1O1[h01x]0S 1[f2Q 0f3f0f1O3f3f1O1[h01x]0Q /f3f2f1O3[S 2Q 1Q /f4f3f2O3[p/C46Stdlib5Lists4List=Forall_forallf2f1f0O3f0n2001000000120000000h01lW0h01PW0h01AW0Q *Q +Q -Q 2h01l]0h01P]0h01A]0f0Q  Q !Q #Q $O1S 2O1S -Q -O2S +Q 'Q (Q -Q -p,1aQ &Q 2p,3lenO2O4O1Q %Q )p,2moO1O1Q +Q 0Q  Q !Q #Q $O1O1S  Q  O2f0Q %Q )p,2moO1O1O3p/c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A<RT_sys_grant@grant_apart_mapsp,2mop,3lenp,1ap/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS )p/K47Corelib7Numbers7BinNums1Z02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S  O1S 0Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S +O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS 2p/K47Corelib7Numbers7BinNums1Z01S -Q 0O2p/C56Stdlib6ZArith6BinInt1Z2leS 0Q -Q %Q +O1S *O2Q 2Q -p/C56Stdlib6ZArith6BinInt1Z3powS /Q %Q  O1S 1Q %Q +O1S 3O2O2[[Q 0Q -Q %Q  O1S 4O2S 5p/I47Corelib4Init5Logic4True00S 6p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS 7Q %Q  O1S 8Q %Q +O1S 9f1O3Uh02HaW0Q 5Q 6Q 0Q -Q /Q 8Q 9O2S 9O2[h02Ha]0Q )Q 1Q %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 5O1O2Q 2Q -Q 1O2Q 0Q -Q %Q 5O1S :O2Q 2Q -Q /Q %Q  O1S ;Q %Q 5O1S <O2O2[[Q 0Q -Q 8O2S =Q 6Q 7Q %Q  O1S >Q %Q 5O1S ?f1O3Uh02HaW0Q =Q 6Q 0Q -Q /Q >Q ?O2S ?O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS >p/C45stdpp9bitvector;definitions;bv_unsignedS =Q #Q $O1S @p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS AO2Q 0Q -Q =Q @p,1aO2O2Q 0Q -Q AO2Q 0Q -p/C56Stdlib6ZArith6BinInt1Z6moduloS @Q =Q #Q $O1p,1aO2Q AO2O2[[Q >p,3lenQ %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S BO1O2Q 0Q -p,3lenO2Q 0Q -Q %Q BO1S CO2Q 0Q -Q @p,3lenQ %Q BO1S DO2O2[[Q )Q %Q  O1S EQ %Q $O1O2Q 2Q -Q EO2Q 0Q -Q %Q $O1S FO2Q 2Q -Q /Q %Q  O1S GQ %Q $O1S HO2O2[[Q 0Q -Q %Q  O1S IO2S JQ 6Q 7Q %Q  O1S KQ %Q $O1S Lf1O3Uh02HaW0Q JQ 6Q 0Q -Q /Q KQ LO2S LO2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S Jp/I47Corelib4Init9Datatypes:comparison00S Mp/C56Stdlib6ZArith6BinInt1Z7compareS NQ -Q GO2O2Q 2Q -Q GO2eO1Q 0Q -Q HO2Q 2Q -Q LO2[S Lf6Q JQ MQ NQ -Q KO2O2Q 2Q -Q KO2eO1Q 0Q -Q %Q 5O1O2Q 2Q -Q /Q %Q  O1S KQ %Q 5O1O2O2[f9Q JQ MQ NQ -Q KO2O2Q 2Q -Q KO2eO1Q 0Q -Q %Q +O1O2Q 2Q -Q /Q %Q  O1Q %Q +O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S Np/K47Corelib4Init9Datatypes4list01S Mp/I46Stdlib9micromega:ZMicromega;ZArithProof00S HO1Q ,Q HO1p/K46Stdlib9micromega6VarMap1t02S OQ Nf1O2p/I46Stdlib9micromega6VarMap1t00S PQ NO1p/K46Stdlib9micromega5Tauto8GFormula08S Qp/I46Stdlib9micromega=RingMicromega7Formula00S RQ NO1S Sp/C46Stdlib9micromega5Tauto5eKindS Tp/I47Corelib4Init9Datatypes4unit00S UQ Up/K46Stdlib9micromega5Tauto4kind01S Vp/K46Stdlib9micromega5Tauto8GFormula04S WQ SQ TQ UQ UQ Vp/K46Stdlib9micromega=RingMicromega7Formula01S XQ Np/K46Stdlib9micromega7EnvRing5PExpr02S YQ Np/K47Corelib7Numbers7BinNums8positive03S ZO2S [p/K46Stdlib9micromega=RingMicromega3Op203S ]p/K46Stdlib9micromega7EnvRing5PExpr07S ^Q Np/K46Stdlib9micromega7EnvRing5PExpr01S _Q NQ %Q  O1S `O2S aQ #Q 5O1O3O4p/K47Corelib4Init9Datatypes4unit01S bO7p/K47Corelib4Init9Datatypes6option02S cQ UO1S dQ QQ SQ TQ UQ UQ VQ WQ SQ TQ UQ UQ VQ XQ NQ _Q NQ -O2p/K46Stdlib9micromega=RingMicromega3Op205S _Q [O4Q bO7S eQ dp/K46Stdlib9micromega5Tauto8GFormula05Q SQ TQ UQ UQ VQ eQ WQ SQ TQ UQ UQ VQ XQ NQ [Q _Q ^Q NQ aQ #Q $O1O3O4Q bO7O7O8O8p/C46Stdlib9micromega5Tauto8BFormulaS aQ SQ VO2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundS Sf0f2Q Jp/I47Corelib4Init9Datatypes4bool00S ^p/K47Corelib4Init9Datatypes4bool01S _O2p/I47Corelib4Init5Logic2eq00S [Q ^p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerS ef0f2O2Q _O3dp/C46Stdlib9micromega6VarMap4findS dQ NQ -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q NQ 0f0Q /Q %Q  O1Q %Q 5O1O2O2Q 2Q -f1O2Q .Q 2Q -f2O2Q 2f2Q /Q `Q %Q $O1O2O2O2[[h04__x1]0f0p,3lenp,3Hszp,4HlenO3h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0p,2Hgf1f0O7p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5apartQ =Q #Q $O1S `p,1aO2p,3lenQ =Q `p/C47Corelib4Init9Datatypes3fstS .Q !Q `O1S fQ ff1O3O2Q =Q `p/C47Corelib4Init9Datatypes3sndS `Q fQ ff1O3O2O4p/C47Corelib4Init5Logic8eq_ind_rQ Np,3lenQ Np/I47Corelib4Init5Logic2or00S fQ 0p/C56Stdlib6ZArith6BinInt1Z3addS gQ =Q #Q $O1S hp,1aO2f0O2Q =Q hQ .Q !Q hO1S iQ if3O3O2S jO2Q 0Q gQ jQ =Q hQ `Q iQ if3O3O2O2Q =Q hp,1aO2O2O2h01zW0Q )Q 4Q *O2Q 2Q -Q 4O2Q 0Q -Q 3O2Q 2Q -Q 9O2[[Q 0Q -Q 1O2S 1Q 6Q 7Q ;Q %Q +O1S +f1O3Uh02HaW0Q 1Q 6Q 0Q -Q /Q ;Q +O2O2[h02Ha]0Q )Q 8Q :O2Q 2Q -Q 8O2Q 0Q -Q <O2Q 2Q -Q ?O2[[Q 0Q -Q ;O2S ;Q 6Q 7Q EQ %Q 5O1S 5f1O3Uh02HaW0Q ;Q 6Q 0Q -Q /Q EQ 5O2O2[h02Ha]0Q >Q =Q #Q $O1S 5p,1aO2Q AO2Q 0Q -Q =Q 5p,1aO2O2Q 0Q -Q AO2Q 0Q -Q @Q =Q #Q $O1p,1aO2Q AO2O2[[Q >p,3lenQ CO2Q 0Q -p,3lenO2Q 0Q -Q DO2Q 0Q -Q @p,3lenQ %Q BO1O2O2[[Q )Q IQ FO2Q 2Q -Q IO2Q L[Q 0Q -Q GO2S GQ 6Q 7Q KQ %Q $O1S %f1O3Uh02HaW0Q GQ 6Q 0Q -Q /Q KQ %O2O2[h02Ha]0Q NQ NQ NQ NQ MQ HO1Q ,Q HO1p/K46Stdlib9micromega6VarMap1t03S HQ NQ HQ NQ OQ Nf4O2f2p/K46Stdlib9micromega6VarMap1t01Q NO1O4f1Q OQ Nf3O2O4Q PQ NO1Q QQ RQ NO1S RQ TQ UQ UQ Vp/K46Stdlib9micromega5Tauto8GFormula06Q RQ TQ UQ UQ VQ WQ RQ TQ UQ UQ VQ XQ Np/K46Stdlib9micromega7EnvRing5PExpr03S QQ NQ YQ NQ ZO2S ZQ YQ NQ  O2O3Q ]Q YQ Np/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O2S  O4Q bO7Q WQ RQ TQ UQ UQ VQ XQ NQ QQ NQ  Q YQ Np/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O2O3Q ]Q ZO4Q bO7O7S bQ cQ UO1Q bO8Q aQ RQ VO2Q Sf0f2Q JQ ^Q _O2Q [Q ^Q ef0f2O2Q _O3dQ dQ NQ -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0h04__x3W0h04__x4W0Q NQ NQ NQ NQ fQ 0Q gf0f1O2f2O2Q 0Q gf2f3O2f0O2O2Q fQ 0Q gf1f2O2f3O2Q 0Q gf3f4O2f1O2O2[h04__x1]0h04__x2]0h04__x3]0h04__x4]0f0Q =Q #Q $O1S NQ `Q !Q NO1S -Q -f;O3O2Q =Q NQ .Q -Q -f;O3O2p,3lenQ =Q Np,1aO2f9O5h07__arithb0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0Q =Q #Q $O1S $Q &Q $p,3lenO2O2p,3EulO6Q fQ 0Q gQ =Q $Q .Q !Q $O1S !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2Q =Q $Q `Q !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2O2Q =Q $Q .Q !Q !f2O3O2S fO2Q 0Q gQ fQ =Q $Q `Q !Q !f2O3O2O2Q =Q $Q .Q !Q !Q (Q !Q !p,1aQ &Q $p,3lenO2O4O3O2O2O2eQ 'Q (Q !Q !p,1aQ &Q $p,3lenO2O4f2O2eh01Db0h02HeW0h01eW0O4h01Hb0p,4HsepO6o")).
                            }
                            {
                              split.
                              {
                                rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                  mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  len)).
                                change (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z
                                  (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                  64%positive) a))))).
                                refine (@Corelib.Init.Logic.eq_ind_r
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  __) (fun (l :
                              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA)
                                  => (@Corelib.Init.Logic.eq Corelib.Numbers.BinNums.Z
                                  (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp
                                  (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
                                  l))) _
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                  (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                  64%positive) a))) EL); cbv beta.
                                exact Hisp.
                              }
                              {
                                split.
                                {
                                  intros z Hz.
                                  refine (@Corelib.Init.Logic.eq_ind_r
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                    __) (fun (l :
                              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.layoutA)
                                    => (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.covered
                             (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_maps0
                                    l) z) Corelib.Init.Datatypes.true)) _
                                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay
                                    (__' (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos
                                    64%positive) a))) EL); cbv beta.
                                  refine (Hcf z ?[g31]).
                                  [g31]: { ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C47Corelib4Init5Logic6eq_indS  p/I4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps00S !p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS #p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm;mdl_mmap_rwS $p,2mop,1ap/C45stdpp9bitvector;definitions7Z_to_bvS %p/K47Corelib7Numbers7BinNums1N02S &p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S 'O1S (p,3lenO2O3O1Q !p/I47Corelib4Init5Logic2eq00S !p/I47Corelib4Init9Datatypes4bool00S )p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees2AS>BackingAlgebra7coveredS *p/C47Corelib4Init9Datatypes3appS +p/I47Corelib4Init9Datatypes4prod00S ,p/I45stdpp9bitvector;definitions2bv00S -Q &Q 'O1S .O1S /Q /O2S 0p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessS 1f0O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State9m_vm_lazyS 2Q $p,2mop,1aQ %Q .p,3lenO2O3O1O3p,1zO2p/K47Corelib4Init9Datatypes4bool01S 3O3h01vW0p,2Hzp/K4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01S 4p/C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedS 5Q #p,2moO1O1p/K47Corelib4Init9Datatypes4list02S 6Q ,Q -Q (O1S 7Q 7O2S 8p/K47Corelib4Init9Datatypes4prod01S 9Q 7Q 7p,1aQ %Q (p,3lenO2O4p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS :Q #p,2moO1O1O3Q 1Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkS ;Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkS <Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitS =Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseS >Q #p,2moO1O1p/C4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spS ?Q #p,2moO1O1O8p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mmBmdl_mmap_rw_vmmapsp,2mop,1aQ %Q (p,3lenO2O3O6Q !Q )Q *Q +Q 8Q 1Q 4Q 5Q #p,2moO1O1Q 6Q 8Q 9Q 7Q 7p,1aQ %Q (p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1Q 2Q $p,2mop,1aQ %Q (p,3lenO2O3O1O3p,1zO2Q 3O3Q  p/I47Corelib4Init9Datatypes4list00Q 0O1S  Q 2Q $p,2mop,1aQ %Q .p,3lenO2O3O1Q  Q !Q )Q *Q +Q ,Q -Q &Q 'O1S 'O1S &Q &O2S -Q 1Q 4Q 5Q #p,2moO1O1Q 6Q -Q 9Q &Q &p,1aQ %Q 'p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1f0O3p,1zO2Q 3O3h01lW0f0Q 2p,2moO1p/C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3Lib9NodesA_mm@mdl_mmap_rw_lazyp,2mop,1aQ %Q .p,3lenO2O3O6Q !Q )Q *Q +Q 0Q 1Q 4Q 5Q #p,2moO1O1Q 6Q 0Q 9Q /Q /p,1aQ %Q .p,3lenO2O4Q :Q #p,2moO1O1O3Q 1Q #p,2moO1O1Q ;Q #p,2moO1O1Q <Q #p,2moO1O1Q =Q #p,2moO1O1Q >Q #p,2moO1O1Q ?Q #p,2moO1O1O8O1Q 2p,2moO1O3p,1zO2Q 3O3f0h02Hzb0h02Hzb0o")). }
                                }
                                {
                                  split.
                                  {
                                    intros x Hx.
                                    refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list
                                      (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                      (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                      (@Corelib.Numbers.BinNums.Npos 64%positive))))
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vm_lazy mo) (fun (l :
                                      (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
                                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                      (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))))
                                      => (@Corelib.Init.Logic.and (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.page_in_ranges
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.page_base x) l)
                                      Corelib.Init.Datatypes.true) (@Corelib.Init.Logic.eq Corelib.Init.Datatypes.bool
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.BackingAlgebra.covered
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_noaccess
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)))) (@stdpp.bitvector.definitions.bv_unsigned
                                      (@Corelib.Numbers.BinNums.Npos 64%positive) x)) Corelib.Init.Datatypes.false))) _
                                      (@LinuxProcessSemantics.LinuxProcessSem.State.m_vm_lazy
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)))
                          (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_lazy
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len))); cbv beta.
                                    rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len)).
                                    exact (Hsl x Hx).
                                  }
                                  {
                                    split.
                                    {
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)))))) (@Stdlib.ZArith.BinInt.Z.add
                                        (@Stdlib.ZArith.BinInt.Z.of_nat (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len))))))) (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      rewrite
                        (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_mm.mdl_mmap_rw_vmmaps
                                        mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)).
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      assert (E0 : (@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.list
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))
                                        (@Corelib.Init.Datatypes.cons (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                        (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                        64%positive) len)) (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))).
                                      {
                                        refine
                       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.filter_cons_pos
                                          (@Corelib.Init.Datatypes.pair (@stdpp.bitvector.definitions.bv
                                          (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                          (@Corelib.Numbers.BinNums.Npos 64%positive)) a
                                          (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                          64%positive) len)) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                          (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)) ?[g32]).
                                        [g32]: {
                                          change (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len))).
                                          refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z len (fun (z : Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.lt Corelib.Numbers.BinNums.Z0 z)) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos 64%positive) len)) Eul); cbv beta.
                                          first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegS  p/C47Corelib4Init9Datatypes6lengthS !p/I47Corelib4Init9Datatypes4prod00S #p/I45stdpp9bitvector;definitions2bv00S $p/K47Corelib7Numbers7BinNums1N02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S &O1O1S 'Q 'O2S 'p/C46Stdlib5Lists4List6filterS (Q 'p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposS )p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS *p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS +p,2moO1O1O3O2O1p/C56Stdlib6ZArith6BinInt1Z2leS ,p/K47Corelib7Numbers7BinNums1Z01S -p/C56Stdlib6ZArith6BinInt1Z6of_natS .Q !Q 'Q (Q 'Q )Q *Q +p,2moO1O1O3O2O1O2Q  Q !Q #Q $Q %Q &O1O1S $Q $O2S $Q *Q +p,2moO1O1O2O1Q ,Q -Q .Q !Q $Q *Q +p,2moO1O1O2O1O2p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS +p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S $O1S !Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS #Q -Q !O2Q ,Q -Q *Q .O1O2Q #Q -p/C56Stdlib6ZArith6BinInt1Z3powS !Q *Q $O1S  Q *Q .O1O2O2[[Q ,Q -Q *Q $O1O2S )p/I47Corelib4Init5Logic4True00S 'p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS (Q *Q $O1S /Q *Q .O1S 0f1O3Uh02HaW0Q )Q 'Q ,Q -Q !Q /Q 0O2O2[h02Ha]0Q +Q  Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S 0O1O2Q #Q -Q  O2Q ,Q -Q *Q 0O1O2Q #Q -Q !Q *Q $O1Q *Q 0O1O2O2[[Q ,Q -Q /O2S /Q 'Q (Q *Q $O1S  Q *Q 0O1S )f1O3Uh02HaW0Q /Q 'Q ,Q -Q !Q  Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegS )p/C45stdpp9bitvector;definitions;bv_unsignedS  Q %Q &O1S /p,1aO2p/C4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeS 1O2Q ,Q -Q  Q /p,1aO2O2Q ,Q -Q 1O2Q ,Q -p/C56Stdlib6ZArith6BinInt1Z6moduloS /Q  Q %Q &O1p,1aO2Q 1O2O2[[Q )p,3lenQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S )O1O2Q ,Q -p,3lenO2Q ,Q -Q *Q )O1O2Q ,Q -Q /p,3lenQ *Q )O1O2O2[[Q +Q *Q $O1S +Q *Q &O1O2Q #Q -Q +O2Q ,Q -Q *Q &O1O2Q #Q -Q !Q *Q $O1S +Q *Q &O1S )O2O2[[Q ,Q -Q *Q $O1O2S /Q 'Q (Q *Q $O1S (Q *Q &O1S &f1O3Uh02HaW0Q /Q 'Q ,Q -Q !Q (Q &O2S &O2[h02Ha]0f1p/K47Corelib4Init5Logic2eq01S 'p/I47Corelib4Init9Datatypes:comparison00S /p/C56Stdlib6ZArith6BinInt1Z7compareS 1Q -Q +O2O2Q #Q -Q +O2eO1Q ,Q -Q )O2Q #Q -Q &O2[f6Q 'Q /Q 1Q -Q (O2O2Q #Q -Q (O2eO1Q ,Q -Q *Q 0O1O2Q #Q -Q !Q *Q $O1S (Q *Q 0O1O2O2[f9Q 'Q /Q 1Q -Q (O2O2Q #Q -Q (O2eO1Q ,Q -Q *Q .O1O2Q #Q -Q !Q *Q $O1Q *Q .O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S .p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S *O1p/I47Corelib4Init9Datatypes4list00Q *O1p/K46Stdlib9micromega6VarMap1t02Q .f1O2p/I46Stdlib9micromega6VarMap1t00Q .O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q .O1S *p/C46Stdlib9micromega5Tauto5eKindS $p/I47Corelib4Init9Datatypes4unit00S !Q !p/K46Stdlib9micromega5Tauto4kind01S ,p/K46Stdlib9micromega5Tauto8GFormula04Q *Q $Q !Q !Q ,p/K46Stdlib9micromega=RingMicromega7Formula01Q .p/K46Stdlib9micromega7EnvRing5PExpr01Q .Q -O2p/K46Stdlib9micromega=RingMicromega3Op205p/K46Stdlib9micromega7EnvRing5PExpr02Q .p/K47Corelib7Numbers7BinNums8positive03O2O4p/K47Corelib4Init9Datatypes4unit01O7S $p/K47Corelib4Init9Datatypes6option02Q !O1Q $O8p/C46Stdlib9micromega5Tauto8BFormulaQ *Q ,O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q 'p/I47Corelib4Init9Datatypes4bool00S 'p/K47Corelib4Init9Datatypes4bool01S ,O2p/I47Corelib4Init5Logic2eq00Q 'p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q ,O3dp/C46Stdlib9micromega6VarMap4findQ .Q -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q .Q #Q -f0O2Q #Q -f1O2[h04__x1]0f0p,3lenp,4HlenO2h07__arithb0h07__sat46b0h07__sat44b0h07__sat40b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0h07__sat46b0h05cstr0b0h04cstrb0o")) ].
                                        }
                                      }
                                      rewrite E0.
                                      change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive))).
                                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))) (fun (z :
                                        Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le z
                                        (@Stdlib.ZArith.BinInt.Z.add (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Corelib.Numbers.BinNums.Zpos 1%positive)))) _ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.S (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.Znat.Nat2Z.inj_succ (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))); cbv beta.
                                      refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))) (fun (z :
                                        Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le
                                        (@Stdlib.ZArith.BinInt.Z.succ (@Stdlib.ZArith.BinInt.Z.of_nat
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))
                                        (@Stdlib.ZArith.BinInt.Z.add z (@Corelib.Numbers.BinNums.Zpos 1%positive)))) _
                                        (@Stdlib.ZArith.BinInt.Z.of_nat (@Corelib.Init.Datatypes.S
                                        (@Corelib.Init.Datatypes.length (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                                        (@Stdlib.Lists.List.filter (@Corelib.Init.Datatypes.prod
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive))
                                        (@stdpp.bitvector.definitions.bv (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))))))
                                        (@Stdlib.ZArith.Znat.Nat2Z.inj_succ (@Corelib.Init.Datatypes.length
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive))) (@Stdlib.Lists.List.filter
                                        (@Corelib.Init.Datatypes.prod (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)) (@stdpp.bitvector.definitions.bv
                                        (@Corelib.Numbers.BinNums.Npos 64%positive)))
                               (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.vpos)
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.vm_maps
                                        (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo)))))); cbv beta.
                                      first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegS  p/C47Corelib4Init9Datatypes6lengthS !p/I47Corelib4Init9Datatypes4prod00S #p/I45stdpp9bitvector;definitions2bv00S $p/K47Corelib7Numbers7BinNums1N02S %p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S &O1O1S 'Q 'O2S 'p/C46Stdlib5Lists4List6filterS (Q 'p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state4vposS )p/C4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsS *p/C4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsS +p,2moO1O1O3O2O1p/C56Stdlib6ZArith6BinInt1Z2leS ,p/K47Corelib7Numbers7BinNums1Z01S -p/C56Stdlib6ZArith6BinInt1Z6of_natS .Q !Q 'Q (Q 'Q )Q *Q +p,2moO1O1O3O2O1O2Q  Q !Q #Q $Q %Q &O1O1S  Q  O2S  Q *Q +p,2moO1O1O2O1Q ,Q -Q .Q !Q  Q *Q +p,2moO1O1O2O1O2p/I47Corelib7Numbers7BinNums1Z00S  Q  p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S 'O1p/I47Corelib4Init9Datatypes4list00Q 'O1p/K46Stdlib9micromega6VarMap1t03Q  p/K46Stdlib9micromega6VarMap1t02Q  f2O2f1p/K46Stdlib9micromega6VarMap1t01Q  O1O4p/I46Stdlib9micromega6VarMap1t00Q  O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q  O1S 'p/C46Stdlib9micromega5Tauto5eKindS /p/I47Corelib4Init9Datatypes4unit00S 0Q 0p/K46Stdlib9micromega5Tauto4kind01S 1p/K46Stdlib9micromega5Tauto8GFormula04S 2Q 'Q /Q 0Q 0Q 1p/K46Stdlib9micromega=RingMicromega7Formula01S 3Q  p/K46Stdlib9micromega7EnvRing5PExpr02S 4Q  p/K47Corelib7Numbers7BinNums8positive03S 5O2S 6p/K46Stdlib9micromega=RingMicromega3Op203S 7p/K46Stdlib9micromega7EnvRing5PExpr03S 8Q  Q 4Q  p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O2p/K46Stdlib9micromega7EnvRing5PExpr01Q  p/K47Corelib7Numbers7BinNums1Z02S 4Q 5O1O2S 9O3S :O4p/K47Corelib4Init9Datatypes4unit01S ;O7p/K47Corelib4Init9Datatypes6option02Q 0O1Q 2Q 'Q /Q 0Q 0Q 1Q 3Q  Q 8Q  Q 6Q 9O3Q 7Q 8Q  Q :Q 9O3O4Q ;O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ 'Q 1O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2p/K47Corelib4Init5Logic2eq01p/I47Corelib4Init9Datatypes4bool00S 1p/K47Corelib4Init9Datatypes4bool01S 'O2p/I47Corelib4Init5Logic2eq00Q 1p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q 'O3dp/C46Stdlib9micromega6VarMap4findQ  Q -f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0h04__x2W0Q  Q  Q ,f0p/C56Stdlib6ZArith6BinInt1Z3addS  f1Q 4Q 5O1O2O2Q ,Q  f1Q 4Q 5O1S 5O2Q  Q  f2Q 5O2Q 5O2O2[h04__x1]0h04__x2]0f0Q .Q !Q #Q $Q %Q &O1O1S &Q &O2S &Q (Q &Q )Q *Q +p,2moO1O1O3O2O1Q .Q !Q &Q *Q +p,2moO1O1O2O1p,3HzbO3h07__arithb0h05cstr0b0h04cstrb0o")) ].
                                    }
                                    { split; [exact
                    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.NodesA_madv.noaccess_pos_mmap_rw
                                      mo a (@stdpp.bitvector.definitions.Z_to_bv (@Corelib.Numbers.BinNums.Npos
                                      64%positive) len) Hnp) | split; [exact
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_sys_fixed.maps_res_apart_mmap_rw_lit
                                      mo a len Hmr ltac:(lia) G4) | rewrite EL; exact Hthp]].  }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
              {
                exact (HPMc mo (@NodesA_mm.mdl_mmap_rw mo a (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) len))
                  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_vgB.mdl_mmap_rw_vg mo a
                    (@stdpp.bitvector.definitions.Z_to_bv (@Npos 64%positive) len) Han
                     (grant_cov __ mo len a Hlen Hsz Eul Hg HA) (grant_sh __ mo len a HW Hlen Hsz Eul Hg HA)) HPc). }
            }
          }
        }
      }
    }
  }
  [g24]: {
    intros mo H.
    destruct H as [HA _H1].
    destruct (HA) as [_H2 [_H00 [_H10 [_H20 [_H3 [_H4 [_H5 [Hisp _H6]]]]]]]].
    change (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.sub (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps mo))) (@Stdlib.ZArith.BinInt.Z.mul (@Stdlib.ZArith.BinInt.Z.mul (@Corelib.Numbers.BinNums.Zpos 8%positive) (@Corelib.Numbers.BinNums.Zpos 1024%positive)) (@Corelib.Numbers.BinNums.Zpos 1024%positive))) (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos 47%positive))).
    refine (@Corelib.Init.Logic.eq_ind_r Corelib.Numbers.BinNums.Z
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.l_sp0
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.lay __)) (fun (z :
      Corelib.Numbers.BinNums.Z) => (@Stdlib.ZArith.BinInt.Z.le (@Stdlib.ZArith.BinInt.Z.sub z
      (@Stdlib.ZArith.BinInt.Z.mul (@Stdlib.ZArith.BinInt.Z.mul (@Corelib.Numbers.BinNums.Zpos 8%positive)
      (@Corelib.Numbers.BinNums.Zpos 1024%positive)) (@Corelib.Numbers.BinNums.Zpos 1024%positive)))
      (@Stdlib.ZArith.BinInt.Z.pow (@Corelib.Numbers.BinNums.Zpos 2%positive) (@Corelib.Numbers.BinNums.Zpos
      47%positive)))) _ (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive)
      (@LinuxProcessSemantics.LinuxProcessSem.State.vm_init_sp (@LinuxProcessSemantics.LinuxProcessSem.State.m_vmmaps
      mo))) Hisp); cbv beta.
    first [ lia | ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p/C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegS  p/K47Corelib7Numbers7BinNums1Z02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S #O1S $Q !p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S %O1O2p/C56Stdlib6ZArith6BinInt1Z2ltS &p/K47Corelib7Numbers7BinNums1Z01S 'Q $O2p/C56Stdlib6ZArith6BinInt1Z2leS $Q 'Q !Q %O1O2Q &Q 'p/C56Stdlib6ZArith6BinInt1Z3powS (Q !Q #O1S )Q !Q %O1O2O2[[Q $Q 'Q !Q #O1O2S *p/I47Corelib4Init5Logic4True00S +p/C56Stdlib6ZArith6BinInt1Z:pow_nonnegS ,Q !Q #O1S -Q !Q %O1S .f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q -Q .O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S .O1O2Q &Q 'Q )O2Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S )Q !Q .O1O2O2[[Q $Q 'Q -O2S -Q +Q ,Q !Q #O1S *Q !Q .O1S /f1O3Uh02HaW0Q -Q +Q $Q 'Q (Q *Q /O2O2[h02Ha]0Q  Q )Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S  O1O2Q &Q 'Q )O2Q $Q 'Q !Q  O1O2Q &Q 'Q (Q !Q #O1Q !Q  O1O2O2[[Q $Q 'Q *O2S *Q +Q ,Q !Q #O1S ,Q !Q  O1S )f1O3Uh02HaW0Q *Q +Q $Q 'Q (Q ,Q )O2O2[h02Ha]0p/C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegp,3lenQ !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1S +O1O2Q $Q 'p,3lenO2Q $Q 'Q !Q +O1O2Q $Q 'p/C56Stdlib6ZArith6BinInt1Z6modulop,3lenQ !Q +O1O2O2[[f2p/K47Corelib4Init5Logic2eq01S +p/I47Corelib4Init9Datatypes:comparison00S *p/C56Stdlib6ZArith6BinInt1Z7compareS /Q 'Q ,O2O2Q &Q 'Q ,O2eO1Q $Q 'Q )O2Q &Q 'Q (Q !Q #O1S )Q !Q  O1O2O2[f5Q +Q *Q /Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q .O1O2Q &Q 'Q (Q !Q #O1S )Q !Q .O1O2O2[f8Q +Q *Q /Q 'Q )O2O2Q &Q 'Q )O2eO1Q $Q 'Q !Q %O1O2Q &Q 'Q (Q !Q #O1Q !Q %O1O2O2[p/I47Corelib7Numbers7BinNums1Z00S &p/K47Corelib4Init9Datatypes4list01p/I46Stdlib9micromega:ZMicromega;ZArithProof00S )O1p/I47Corelib4Init9Datatypes4list00Q )O1p/K46Stdlib9micromega6VarMap1t02Q &f1O2p/I46Stdlib9micromega6VarMap1t00Q &O1p/K46Stdlib9micromega5Tauto8GFormula08p/I46Stdlib9micromega=RingMicromega7Formula00Q &O1S )p/C46Stdlib9micromega5Tauto5eKindS /p/I47Corelib4Init9Datatypes4unit00S *Q *p/K46Stdlib9micromega5Tauto4kind01S .p/K46Stdlib9micromega5Tauto8GFormula04S  Q )Q /Q *Q *Q .p/K46Stdlib9micromega=RingMicromega7Formula01S ,Q &p/K46Stdlib9micromega7EnvRing5PExpr02Q &p/K47Corelib7Numbers7BinNums8positive03O2S -p/K46Stdlib9micromega=RingMicromega3Op203S 0p/K46Stdlib9micromega7EnvRing5PExpr01S 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 2O1O2O4p/K47Corelib4Init9Datatypes4unit01S 3O7p/K47Corelib4Init9Datatypes6option02Q *O1Q  Q )Q /Q *Q *Q .Q ,Q &p/K46Stdlib9micromega7EnvRing5PExpr04Q &Q -p/K46Stdlib9micromega7EnvRing5PExpr05S -Q &Q -Q &Q 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S -O1O2Q 1Q &Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1S ,O1O2S *O3Q *O3O3Q 0p/K46Stdlib9micromega7EnvRing5PExpr07Q &Q 1Q &Q !Q #O1O2p/K47Corelib7Numbers7BinNums1N02Q %O1O3O4Q 3O7O8p/C46Stdlib9micromega5Tauto8BFormulaQ )Q .O2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundf0f2Q +p/I47Corelib4Init9Datatypes4bool00S +p/K47Corelib4Init9Datatypes4bool01S .O2p/I47Corelib4Init5Logic2eq00Q +p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerf0f2O2Q .O3dp/C46Stdlib9micromega6VarMap4findQ &Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q &Q $f0Q !Q 2O1O2Q $p/C56Stdlib6ZArith6BinInt1Z3subf1p/C56Stdlib6ZArith6BinInt1Z3mulS $Q $Q !Q -O1Q !Q ,O1S ,O2Q ,O2O2Q (Q !Q #O1Q !Q %O1O2O2[h04__x1]0f0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state5l_sp0p/C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3libAasan_ubsan_agrees3W5B1A8RT_state3layp,2__O1O1p,4Hsp2O2h07__arithb0h07__sat45b0h07__sat43b0h07__sat41b0h07__sat39b0h07__sat40b0h07__sat41b0h07__sat42b0h07__sat43b0h07__sat44b0h07__sat45b0o")) ].
  }
  [gHint]: {
    intros ms HPm. destruct (Hm ms HPm) as [_ [S10 _]]. exact S10.
  }
  [gWin]: {
    intros mo Hmo HMI. cbv beta in Hmo. destruct Hmo as [HA HPc]. rewrite Hrd.
    exact (ledger_gap_win __ mo len HW HA HMI Hlen Hlal Hsz Heg).
  }
}
[g8]: {
  intros c Hc.
  exact Hc.
}
[g9]: {
  intros c H.
  destruct H as [a [[Ha Hpa] Hc]].
  exists (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a).
  split.
  { exact Ha. }
  { split; [exact Hpa|].
    refine (@Corelib.Init.Logic.eq_ind_r (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod
      Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z))
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow __) (fun (l :
      (@Corelib.Init.Datatypes.list (@Corelib.Init.Datatypes.prod Corelib.Numbers.BinNums.Z Corelib.Numbers.BinNums.Z)))
      => (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.RzCPS.AST
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SEGTOP_A) l (K
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) (fun (mo :
      LinuxProcessSemantics.LinuxProcessSem.State.Model) => (@Corelib.Init.Logic.and
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_rep.ARTM_A (__'
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a)) mo) (PMc mo))) c)) _
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_state.rtA_allow (__'
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))) (EA
      (@stdpp.bitvector.definitions.bv_unsigned (@Corelib.Numbers.BinNums.Npos 64%positive) a))); cbv beta.
    exact Hc.
  }
}

 Qed.

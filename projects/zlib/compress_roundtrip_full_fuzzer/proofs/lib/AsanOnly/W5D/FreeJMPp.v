(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The free slot's model path at MRSp: its end model made explicit, and the two facts MRSp needs of it.
    [fm_path_rel]: the model path with its end model [rel_all mm (rel_list mm mo' S)] (the model releases exactly
    the secondary maps of [S] it holds that the end config lacks).  [rel_all_kernel]: the releases keep the
    kernel record.  [fm_pos_in]: every positive end-config map is a map of the end model, when every runtime map
    after the free is one from before it, the start model holds every positive start-config map, and the start
    model's maps are pairwise separated (a released chunk with the base of a surviving map would be that map). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Madvise.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt Asan.Lib.NodesA_mm
  Asan.Lib.NodesA_madv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sys_fixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJMP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSPA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMSpecANRa.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation St := Prog.PState.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Section CoreP.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.

Theorem fm_path_rel : forall (L : layoutA -> Prop),
  (forall l, L l -> l_SB l = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB l
    = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab) ->
  forall (S S' : rtsA) (mo0 mo' mm : Model) (st : St) (a : Z),
  L (lay S) -> MRSf mm mo0 -> ARTM_A S mo0 -> ARTM_A S' mo' -> lay S' = lay S -> vm_keep_star mo0 mo' -> rt_wf S ->
  rt_wf S' ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k a st) mm [] (Ok
    (tt, st)) (rel_all mm (rel_list mm mo' S))
  /\ MRSf (rel_all mm (rel_list mm mo' S)) mo'.
Proof.
  intros L LR S S' mo0 mo' mm st a HL HMf HA0 HA' EL VK W0 W1.
  destruct (LR _ HL) as (HSB & HPAB).
  pose proof HMf as (HM & SH1 & SH2 & Z0).
  set (cs := rel_list mm mo' S).
  assert (HCG : Forall CG cs).
  { apply Forall_forall. intros c Hc. destruct (fm_rel_in_sec mm mo' S c Hc) as (s0 & -> & Hs & _).
    exact (fm_sec_CG S s0 W0 HSB HPAB Hs). }
  assert (HND : List.NoDup (map fst cs)).
  { unfold cs, rel_list. rewrite map_map. exact (nodup_map_filter s_mb _ _ (fm_sec_nodup S W0)). }
  pose proof (fm_MC S mo0 mm HA0 W0 HMf) as HMC.
  destruct (fm_chain st cs mm HCG HND HMC (fm_rel_in_mm mm mo' S)) as (HP & HMC').
  assert (Hk : Z.of_nat (length cs) < 2 ^ 32).
  { unfold cs, rel_list. rewrite length_map. pose proof (len_filter_le (rel_sel mm mo') (sec S)) as H1.
    pose proof W0 as (_ & _ & _ & (HS & _) & _). unfold SEC_MAX in HS. lia. }
  set (mm' := rel_all mm cs).
  split; [exact (fm_free_k st a (length cs) mm mm' Hk HP)|].
  (* the parts *)
  pose proof (vks_frame mo0 mo' VK) as FO.
  pose proof (rel_all_frame cs mm) as FM. fold mm' in FM.
  pose proof HA0 as (HPerm0 & _ & _ & _ & (WIV0 & _ & FOP0 & _)).
  pose proof HA' as (HPerm' & _ & _ & _ & (_ & _ & FOP' & _)).
  destruct HM as (F1 & F2 & Efd & Eio & Efs & Epr & Elim & Etm & Eres & Esb & Ebrk & Elm & Emb & Eisp & Hincl
                  & (Hchg & rest0 & Hperm) & Hmat).
  destruct FO as (Ofd & Oio & Ofs & Opr & Olim & Otm & Ores & Osb & Obrk & Olm & Omb & Oisp).
  destruct FM as (Mfd & Mio & Mfs & Mpr & Mlim & Mtm & Mres & Msb & Mbrk & Mlm & Mmb & Misp).
  (* a chunk of cs: a secondary map of S in mm, missing from mo', based outside both windows *)
  assert (HCS : forall c, In c cs -> exists s0, c = (s_mb s0, s_n s0) /\ In s0 (sec S)
                  /\ In (secmap s0) (vm_maps (m_vmmaps mm))).
  { intros c Hc. destruct (fm_rel_in_sec mm mo' S c Hc) as (s0 & -> & Hs & Hsel). exists s0.
    split; [reflexivity|]. split; [exact Hs|]. unfold rel_sel in Hsel. apply andb_prop in Hsel as (H1 & _).
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.map_has_In' in H1. exact H1.
      }
  (* an entry of mm' : in mm, positive, and in mo0 *)
  assert (HE : forall e, In e (vm_maps (m_vmmaps mm')) ->
                 In e (vm_maps (m_vmmaps mm)) /\ In e (vm_maps (m_vmmaps mo0)) /\ 0 < bv_unsigned (snd e)
                 /\ Forall (fun c => bv_eqb (fst e) (Z_to_bv 64 (fst c)) = false) cs).
  { intros e He. apply rel_all_maps in He as (He & Hn). split; [exact He|]. split; [exact (Hincl e He)|].
    split; [|exact Hn]. rewrite Forall_forall in Z0. exact (Z0 e He). }
  (* the sub-map clause against mo' *)
  assert (HINC : incl (vm_maps (m_vmmaps mm')) (vm_maps (m_vmmaps mo'))).
  { intros e He. destruct (HE e He) as (Em & E0 & Ep & En).
    assert (Ev : In e (List.filter vpos (vm_maps (m_vmmaps mo0)))).
    { apply filter_In. split; [exact E0|]. unfold vpos. apply Z.ltb_lt. exact Ep. }
    apply (Permutation_in _ HPerm0) in Ev. unfold rt_maps in Ev. apply in_app_or in Ev as [Ev|Ev].
    - apply in_map_iff in Ev as (s0 & <- & Hs). apply in_rev in Hs.
      destruct (map_has (vm_maps (m_vmmaps mo')) (fst (secmap s0)) (snd (secmap s0))) eqn:Eh.
      + apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.map_has_In' in Eh. exact
        Eh.
      + exfalso. assert (Hc : In (s_mb s0, s_n s0) cs).
        { unfold cs, rel_list. apply in_map_iff. exists s0. split; [reflexivity|]. apply filter_In. split; [exact Hs|].
          unfold rel_sel. rewrite (map_has_of_In _ _ Em), Eh. reflexivity. }
        rewrite Forall_forall in En. pose proof (En _ Hc) as Ec. cbn [fst secmap] in Ec.
        rewrite LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl in Ec. discriminate.
    - apply (artm_in_maps S' mo' e HA'). apply l_maps0_in_rt_maps. rewrite EL. exact Ev. }
  (* an entry of mm' misses every released chunk *)
  assert (HAP : forall e, In e (vm_maps (m_vmmaps mm')) ->
                 Forall (fun c => (bv_unsigned (fst e) + bv_unsigned (snd e) <= fst c
                                   \/ fst c +
                                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_smsz
                                     (snd c) <= bv_unsigned (fst e))
                                  /\ 0 <= fst c /\ 0 <=
                                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_smsz
                                    (snd c) /\ fst c +
                                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_smsz
                                    (snd c) < 2 ^ 64) cs).
  { intros e He. destruct (HE e He) as (Em & E0 & Ep & En). apply Forall_forall. intros c Hc.
    destruct (HCS c Hc) as (s0 & -> & Hs & Hm). cbn [fst snd]. rewrite fm_smsz.
    destruct (fm_sec_facts S s0 W0 Hs) as (Hn0 & B0 & _ & Bt & _ & _ & _ & SG).
    assert (Hne : e <> secmap s0).
    { intros ->. rewrite Forall_forall in En. pose proof (En _ Hc) as Ec. cbn [fst secmap] in Ec.
      rewrite LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl in Ec. discriminate. }
    pose proof (fop_apart _ e (secmap s0) FOP0 E0 (Hincl _ Hm) Hne) as Hap. unfold iv_apart, secmap in Hap.
    cbn [fst snd] in Hap. rewrite
      !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l in Hap by lia.
    split; [lia|]. split; [lia|]. split; [lia| lia]. }
  unfold MRSf. split; [|split; [|split]].
  - (* MRS mm' mo' *)
    unfold MRSb.
    assert (Efds : m_fds mo' = m_fds mo0) by (unfold m_fds; rewrite Ofd; reflexivity).
    split; [rewrite Efds; exact F1|]. split; [rewrite Efds; exact F2|].
    split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    split; [exact HINC|]. split; [|exact (rel_all_mat cs mm Hmat)].
    split.
    + intros e He. destruct (HE e He) as (Em & E0 & _ & _).
      pose proof (WIV0) as (WM0 & _). pose proof (WM0 e E0) as We.
      rewrite (ent_chg_rel_all cs mm e We (HAP e He)).
      pose proof (Hchg e Em) as C1. pose proof (vks_charge mo0 mo' VK e We (HINC e He)) as C2. lia.
    + apply nodup_incl_perm.
      * assert (ND0 : List.NoDup (List.filter JInstS.pos_ent (vm_maps (m_vmmaps mo0)))) by exact (fop_nodup_pos _ FOP0).
        apply (Permutation_NoDup Hperm) in ND0. apply nodup_app_l in ND0.
        assert (Hmaps : forall cs0 m, List.NoDup (List.filter JInstS.pos_ent (vm_maps (m_vmmaps m))) ->
                          List.NoDup (List.filter JInstS.pos_ent (vm_maps (m_vmmaps (rel_all m cs0))))).
        { induction cs0 as [|c cs0 IH]; intros m Hm; cbn [rel_all]; [exact Hm|]. apply IH.
          rewrite rel_step_maps. unfold map_remove. apply nodup_filter2. exact Hm. }
        exact (Hmaps cs mm ND0).
      * intros e He. apply filter_In in He as (He & Hp). apply filter_In. split; [exact (HINC e He)| exact Hp].
  - (* SH1+ at mo' *)
    intros e He Hp Hs.
    assert (Ev : In e (List.filter vpos (vm_maps (m_vmmaps mo')))).
    { apply filter_In. split; [exact He|]. unfold vpos. apply Z.ltb_lt. exact Hp. }
    apply (Permutation_in _ HPerm') in Ev. unfold rt_maps in Ev. apply in_app_or in Ev as [Ev|Ev].
    + exfalso. apply in_map_iff in Ev as (s0 & <- & Hs0). apply in_rev in Hs0.
      destruct (fm_sec_facts S' s0 W1 Hs0) as (Hn0 & B0 & _ & Bt & BS & _ & _ & SG).
      unfold shw, secmap in Hs, Hp. cbn [fst snd] in Hs, Hp.
      assert (Qmb : bv_unsigned (Z_to_bv 64 (s_mb s0)) = s_mb s0) by (apply
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l; lia).
      assert (Qsz : bv_unsigned (Z_to_bv 64 (smsz (s_n s0))) = smsz (s_n s0)) by (apply
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l; lia).
      rewrite ?Qmb, ?Qsz in Hs. rewrite ?Qsz in Hp.
      unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs, BS.
      destruct Hs as [(H1 & H2)|(H1 & H2)]; destruct BS as [H3|H3]; clear - H1 H2 H3 Hp; lia.
    + rewrite EL in Ev. pose proof (artm_in_maps S mo0 e HA0 (l_maps0_in_rt_maps S e Ev)) as E0.
      pose proof (SH1 e E0 Hp Hs) as Em.
      apply rel_all_maps. split; [exact Em|]. apply Forall_forall. intros c Hc.
      rewrite Forall_forall in HCG. pose proof (HCG c Hc) as (C0 & _ & Cn & Ct & Cok).
      destruct (fm_rel_sh _ _ Cok) as (_ & Csh).
      pose proof (fm_smsz_facts (snd c) ltac:(lia)) as (K1 & _).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.wrange (fst e)) as
        Re.
      unfold LinuxProcessSemantics.Riscv.Prelude.bv_eqb. rewrite
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l by lia. apply Z.eqb_neq.
      unfold shw in Hs. cbv zeta in Hs.
      unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs. lia.
  - (* SH2 at mo' *)
    intros a0 n0 Hn Hs _. destruct HMC' as (_ & _ & _ & NA & _). apply NA.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.wrange a0). pose proof
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.wrange n0).
    unfold shw in Hs. cbn [fst snd] in Hs. unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
    unfold sh_rng. split; [exact Hn|]. destruct Hs as [Hs|Hs]; [left| right]; lia.
  - (* Z0 *)
    apply Forall_forall. intros e He. exact (proj1 (proj2 (proj2 (HE e He)))).
Qed.

Lemma rel_all_kernel : forall cs mm, m_kernel (rel_all mm cs) = m_kernel mm.
Proof. induction cs as [|c cs IH]; intros mm; cbn [rel_all]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma fm_pos_in : forall (S S' : rtsA) (mo0 mo' mm : Model),
  ARTM_A S mo0 -> ARTM_A S' mo' -> incl (rt_maps S') (rt_maps S) -> pos_in mm mo0 -> msep (vm_maps (m_vmmaps mm)) ->
  pos_in (rel_all mm (rel_list mm mo' S)) mo'.
Proof.
  intros S S' mo0 mo' mm HA0 HA' INC PI (MP & MA) e He Hp.
  assert (Em : In e (vm_maps (m_vmmaps mm))).
  { apply PI; [| exact Hp]. exact (proj1 (artm_rt_pos S mo0 e HA0 (INC e (artm_pos_rt S' mo' e HA' He Hp)))). }
  apply rel_all_maps. split; [exact Em|]. apply Forall_forall. intros c Hc.
  destruct (fm_rel_in_sec mm mo' S c Hc) as (s0 & -> & Hs & Hsel).
  unfold rel_sel in Hsel. apply andb_prop in Hsel as (H1 & H2). apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.map_has_In' in H1.
  cbn [fst]. destruct (bv_eqb (fst e) (Z_to_bv 64 (s_mb s0))) eqn:Eq; [exfalso| reflexivity].
  unfold LinuxProcessSemantics.Riscv.Prelude.bv_eqb in Eq. apply Z.eqb_eq in Eq.
  pose proof (MP _ H1) as Ps.
  destruct (MA e (secmap s0) Em H1) as [E|[Dj|Dj]].
  - rewrite <- E in H2. rewrite (map_has_of_In _ _ He) in H2. discriminate H2.
  - cbn [fst snd secmap] in Dj, Ps. lia.
  - cbn [fst snd secmap] in Dj, Ps. lia.
Qed.
End CoreP.

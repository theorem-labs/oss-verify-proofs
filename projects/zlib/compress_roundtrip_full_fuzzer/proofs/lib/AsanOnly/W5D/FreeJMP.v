(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.FreeJMP — FREEC's model path FMP, proved (            ,           ).  NEW.
    [fm_path]: FreeJA's FMP hypothesis, at [MRSf] = the base MRS (JInstS r4c) plus the three clauses FREEC's release
    reads, as named slots for       's JInstS (owner       , discharge "the MRS clause"):
    - SH1+ : every POSITIVE shadow map of the config is the model's (                         );
    - SH2  : over a nonempty shadow range, the model's no-access ledger is free wherever the config's is (MRS r5);
    - Z0   : the model holds no zero-size map entry (                         ).
    The layout link [LR] (l_SB = a_rb, l_PAB = a_pab) is RtbArA r4's lay_link, as MallocJA's LC is the ceiling's.
    The model releases exactly mm's secondary maps that mo' lacks (rel_list), one a_item each (W5D/FreeJM). *)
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
(* r2 (                   ): no RT_mallocJcore import; FreeJM's fh_smsz_ge is jc_smsz_ge's text *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_sys_fixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJM.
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

(** ** 1. the relation FREEC's path keeps *)

Definition shw (e : word * word) : Prop :=
  let a := bv_unsigned (fst e) in let b := a + bv_unsigned (snd e) in
  (K_LOW_SHADOW_lo <= a /\ b <= K_LOW_SHADOW_hi) \/ (K_HIGH_SHADOW_lo <= a /\ b <= K_HIGH_SHADOW_hi).

(** MRS's 17 base conjuncts (JInstS r4c,         , word for word), so that MRSf reads the same under r4c and r6 *)
Definition MRSb (mm mo : Model) : Prop :=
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
  /\ m_vm_materialized mm = [].

Definition MRSf (mm mo : Model) : Prop :=
  MRSb mm mo
  /\ (forall e, In e (vm_maps (m_vmmaps mo)) -> 0 < bv_unsigned (snd e) -> shw e -> In e (vm_maps (m_vmmaps mm)))
  /\ (forall a n : word, 0 < bv_unsigned n -> shw (a, n) ->
        region_free (vm_noaccess (m_vmmaps mo)) a n = true -> region_free (vm_noaccess (m_vmmaps mm)) a n = true)
  /\ Forall (fun e => 0 < bv_unsigned (snd e)) (vm_maps (m_vmmaps mm)).

(** ** 2. small list facts *)

Lemma map_has_of_In : forall l (e : word * word), In e l -> map_has l (fst e) (snd e) = true.
Proof.
  intros l e H. unfold map_has. apply existsb_exists. exists e. split; [exact H|].
  rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity.
Qed.

Lemma len_filter_le : forall {A} (f : A -> bool) l, (length (List.filter f l) <= length l)%nat.
Proof. intros A f l. induction l as [|a l IH]; cbn [List.filter length]; [lia|]. destruct (f a); cbn [length]; lia. Qed.

Lemma nodup_map_filter : forall {A B} (f : A -> B) (g : A -> bool) l,
  List.NoDup (map f l) -> List.NoDup (map f (List.filter g l)).
Proof.
  intros A B f g l. induction l as [|a l IH]; intros H; cbn [List.filter]; [constructor|].
  cbn [map] in H. inversion H as [|? ? H1 H2]; subst.
  destruct (g a) eqn:Eg; cbn [map].
  - constructor; [|exact (IH H2)]. intros Hin. apply H1. apply in_map_iff in Hin as (x & Ex & Hx).
    apply filter_In in Hx as (Hx & _). rewrite <- Ex. apply in_map. exact Hx.
  - exact (IH H2).
Qed.

Lemma filter_comm : forall {A} (f g : A -> bool) l, List.filter f (List.filter g l) = List.filter g (List.filter f l).
Proof.
  intros A f g l. induction l as [|a l IH]; [reflexivity|]. cbn [List.filter].
  destruct (g a) eqn:Eg, (f a) eqn:Ef; cbn [List.filter]; rewrite ?Eg, ?Ef, IH; reflexivity.
Qed.

Lemma nodup_filter2 : forall {A} (f g : A -> bool) l, List.NoDup (List.filter f l) -> List.NoDup (List.filter f (List.filter g l)).
Proof. intros A f g l H. rewrite filter_comm. apply NoDup_filter. exact H. Qed.

Lemma nodup_app_l : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros A l1 l2. induction l1 as [|a l1 IH]; intros H; [constructor|]. cbn [app] in H.
  inversion H as [|? ? H1 H2]; subst. constructor; [|exact (IH H2)].
  intros Hin. apply H1. apply in_or_app. left. exact Hin.
Qed.

Lemma nodup_incl_perm : forall (l1 l2 : list (word * word)), List.NoDup l1 -> incl l1 l2 ->
  exists rest, Permutation l2 (l1 ++ rest).
Proof.
  induction l1 as [|a l1 IH]; intros l2 HN HI.
  - exists l2. apply Permutation_refl.
  - inversion HN as [|? ? N1 N2]; subst.
    destruct (in_split a l2 (HI a (or_introl eq_refl))) as (u & v & ->).
    assert (HI' : incl l1 (u ++ v)).
    { intros x Hx. assert (Hxa : x <> a) by (intros ->; exact (N1 Hx)).
      pose proof (HI x (or_intror Hx)) as Hx2. apply in_app_or in Hx2 as [Hx2|[Hx2|Hx2]].
      - apply in_or_app. left. exact Hx2.
      - exfalso. exact (Hxa (eq_sym Hx2)).
      - apply in_or_app. right. exact Hx2. }
    destruct (IH (u ++ v) N2 HI') as (rest & HP).
    exists rest. eapply Permutation_trans; [apply Permutation_sym, Permutation_middle|].
    cbn [app]. apply perm_skip. exact HP.
Qed.

Lemma fop_nodup_pos : forall l, ForallOrdPairs iv_apart l -> List.NoDup (List.filter JInstS.pos_ent l).
Proof.
  intros l H. induction H as [|a l HA HF IH]; cbn [List.filter]; [constructor|].
  destruct (JInstS.pos_ent a) eqn:Ep; [|exact IH].
  constructor; [|exact IH]. intros Hin. apply filter_In in Hin as (Hin & _).
  rewrite Forall_forall in HA. pose proof (HA a Hin) as Ha. unfold iv_apart in Ha.
  unfold JInstS.pos_ent in Ep. apply Z.ltb_lt in Ep. lia.
Qed.

Lemma fop_apart : forall l x y, ForallOrdPairs iv_apart l -> In x l -> In y l -> x <> y -> iv_apart x y.
Proof.
  intros l x y H. induction H as [|a l HA HF IH]; intros Hx Hy Hne; [destruct Hx|].
  rewrite Forall_forall in HA.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - exfalso. exact (Hne eq_refl).
  - exact (HA y Hy).
  - pose proof (HA x Hx) as H1. unfold iv_apart in *. lia.
  - exact (IH Hx Hy Hne).
Qed.

(* two entries of an apart ledger are equal or apart (no decision on entries needed) *)
Lemma fop_eq_or : forall {X} (R : X -> X -> Prop) l x y, ForallOrdPairs R l -> In x l -> In y l -> x = y \/ R x y \/ R y x.
Proof.
  intros X R l x y H. induction H as [|a l HA HF IH]; intros Hx Hy; [destruct Hx|].
  rewrite Forall_forall in HA.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - left. reflexivity.
  - right. left. exact (HA y Hy).
  - right. right. exact (HA x Hx).
  - exact (IH Hx Hy).
Qed.

(** ** 3. the machine's side across the free *)

Lemma vks_frame : forall mo0 mo', vm_keep_star mo0 mo' -> rt_frame mo0 mo'.
Proof.
  intros mo0 mo' H. induction H as [|mo mo' _ IH HK].
  - unfold rt_frame. repeat split; reflexivity.
  - exact (rt_frame_trans _ _ _ IH (proj1 HK)).
Qed.

Lemma vks_charge : forall mo0 mo', vm_keep_star mo0 mo' -> forall e, BackingAlgebra.iv_wf e ->
  In e (vm_maps (m_vmmaps mo')) -> ent_chg mo0 e <= ent_chg mo' e.
Proof.
  intros mo0 mo' H. induction H as [|mo mo' _ IH HK]; intros e We He'; [lia|].
  destruct HK as (_ & HK2 & HK3).
  destruct (map_has (vm_maps (m_vmmaps mo)) (fst e) (snd e)) eqn:Eh.
  - apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.map_has_In' in Eh. destruct
    e as [b s]. cbn [fst snd] in Eh.
    pose proof (IH (b, s) We Eh). pose proof (HK2 (b, s) Eh He'). unfold ent_chg, ent_charge in *. lia.
  - assert (Hn : ~ In e (vm_maps (m_vmmaps mo))).
    { intros Hin. rewrite (map_has_of_In _ e Hin) in Eh. discriminate. }
    pose proof (HK3 e He' Hn) as H3.
    pose proof (ent_charge_le_size mo0 e We) as H4. unfold ent_chg, ent_charge in *. lia.
Qed.

(** ** 4. the chunks *)

Section Core.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.

Definition rel_sel (mm mo' : Model) (s0 : secst) : bool :=
  map_has (vm_maps (m_vmmaps mm)) (fst (secmap s0)) (snd (secmap s0))
  && negb (map_has (vm_maps (m_vmmaps mo')) (fst (secmap s0)) (snd (secmap s0))).

Definition rel_list (mm mo' : Model) (S : rtsA) : list (Z * Z) :=
  map (fun s0 => (s_mb s0, s_n s0)) (List.filter (rel_sel mm mo') (sec S)).

Lemma fm_sec_facts : forall S s0, rt_wf S -> In s0 (sec S) ->
  64513 <= s_n s0 <= SEC_NMAX /\ 0 < s_mb s0 /\ s_mb s0 mod 4096 = 0 /\ s_mb s0 + smsz (s_n s0) <= 2 ^ 47
  /\ (s_mb s0 + smsz (s_n s0) <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= s_mb s0)
  /\ (s_mb s0 + smsz (s_n s0) <= l_SB (lay S) \/ l_SB (lay S) + 2 ^ 37 <= s_mb s0)
  /\ (s_mb s0 + smsz (s_n s0) <= l_PAB (lay S) \/ l_PAB (lay S) + 0x800000 <= s_mb s0)
  /\ s_n s0 + 4096 <= smsz (s_n s0).
Proof.
  intros S s0 HW Hin.
  pose proof (dk_geo S (geo_of_wf S HW)) as (_ & G2 & _ & _ & _ & G6 & G7 & _).
  pose proof HW as (_ & _ & _ & SW & _). destruct SW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
  destruct (SF s0 Hin) as (Hn & (B0 & Ba & Bt & BS & _) & AP & _ & AG).
  rewrite Forall_forall in AG.
  assert (Hpab : In (l_PAB (lay S), 0x800000) (startup_grants (lay S))) by (unfold startup_grants; cbn [In]; right; left; reflexivity).
  pose proof (AG _ Hpab) as APAB. unfold apart in AP, APAB. cbn [fst snd] in APAB.
  pose proof (fh_smsz_ge (s_n s0) ltac:(lia)) as SG.
  split; [exact Hn|]. split; [exact B0|]. split; [exact Ba|]. split; [lia|]. split; [exact BS|].
  split; [destruct AP as [AP|AP]; [left| right]; lia|]. split; [exact APAB| exact SG].
Qed.

Lemma fm_sec_CG : forall S s0, rt_wf S -> l_SB (lay S) =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb -> l_PAB (lay S) =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab -> In s0 (sec S) ->
  CG (s_mb s0, s_n s0).
Proof.
  intros S s0 HW HSB HPAB Hin.
  destruct (fm_sec_facts S s0 HW Hin) as (Hn & B0 & Ba & Bt & BS & ASB & APAB & _).
  unfold CG. cbn [fst snd]. rewrite fm_smsz. unfold SEC_NMAX in Hn.
  split; [lia|]. split; [exact Ba|]. split; [lia|]. split; [exact Bt|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rel_ok. rewrite ?fm_smsz. rewrite
    !andb_true_iff, !orb_true_iff, !Z.leb_le.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.A_RSZ,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.A_PABSZ,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.A_SHLO,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.A_SHHI. rewrite <- HSB, <- HPAB.
  unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in BS.
  repeat split; lia.
Qed.

Lemma fm_sec_nodup : forall S, rt_wf S -> List.NoDup (map s_mb (sec S)).
Proof.
  intros S HW. pose proof HW as (_ & _ & _ & SW & _). destruct SW as (_ & _ & _ & SF & SP & _).
  rewrite Forall_forall in SF.
  apply NoDup_nth_error. intros i j Hi E. rewrite length_map in Hi.
  destruct (nth_error (sec S) i) as [s1|] eqn:E1; [|apply nth_error_None in E1; lia].
  rewrite !nth_error_map, E1 in E. cbn [option_map] in E.
  destruct (nth_error (sec S) j) as [s2|] eqn:E2; [|discriminate]. cbn [option_map] in E. injection E as E.
  destruct (Nat.eq_dec i j) as [|Hne]; [assumption|]. exfalso.
  pose proof (SP i j s1 s2 E1 E2 Hne) as AP. unfold apart in AP.
  pose proof (SF s1 (nth_error_In _ _ E1)) as (Hn1 & _). pose proof (SF s2 (nth_error_In _ _ E2)) as (Hn2 & _).
  pose proof (fh_smsz_ge (s_n s1) ltac:(lia)). pose proof (fh_smsz_ge (s_n s2) ltac:(lia)). lia.
Qed.

Lemma fm_rel_in_mm : forall mm mo' S,
  Forall (fun c => In (Z_to_bv 64 (fst c), Z_to_bv 64
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_smsz (snd c))) (vm_maps (m_vmmaps
    mm))) (rel_list mm mo' S).
Proof.
  intros mm mo' S. unfold rel_list. apply Forall_forall. intros c Hc. apply in_map_iff in Hc as (s0 & <- & Hs).
  apply filter_In in Hs as (_ & Hsel). unfold rel_sel in Hsel. apply andb_prop in Hsel as (H1 & _).
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.map_has_In' in H1. cbn [fst
    snd]. rewrite fm_smsz. exact H1.
Qed.

Lemma fm_rel_in_sec : forall mm mo' S c, In c (rel_list mm mo' S) ->
  exists s0, c = (s_mb s0, s_n s0) /\ In s0 (sec S) /\ rel_sel mm mo' s0 = true.
Proof.
  intros mm mo' S c Hc. unfold rel_list in Hc. apply in_map_iff in Hc as (s0 & <- & Hs).
  apply filter_In in Hs as (Hs & Hsel). exists s0. split; [reflexivity|]. split; assumption.
Qed.

(** the model's side before the chain *)
Lemma fm_MC : forall S mo0 mm, ARTM_A S mo0 -> rt_wf S -> MRSf mm mo0 -> MC mm.
Proof.
  intros S mo0 mm HA HW (HM & SH1 & SH2 & POS).
  pose proof HW as (LO & _).
  pose proof HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & INC & _).
  pose proof HA as (_ & _ & _ & _ & (_ & _ & FOP & _)).
  destruct (maps0_shadow (lay S) LO) as (I1 & I2).
  pose proof (artm_in_maps S mo0 _ HA (l_maps0_in_rt_maps S _ I1)) as J1.
  pose proof (artm_in_maps S mo0 _ HA (l_maps0_in_rt_maps S _ I2)) as J2.
  pose proof HA as (_ & ER & _ & _ & (_ & _ & _ & _ & _ & SL & _ & NP & _)).
  destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & RR & _).
  split; [|split; [|split; [|split]]].
  - apply SH1; [exact J1| |].
    + unfold SH_LO. cbn [snd]. rewrite
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l by lia. lia.
    + unfold shw, SH_LO. cbn [fst snd]. rewrite
      !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l by lia. unfold
      K_LOW_SHADOW_lo, K_LOW_SHADOW_hi. left. lia.
  - apply SH1; [exact J2| |].
    + unfold SH_HI. cbn [snd]. rewrite
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l by lia. lia.
    + unfold shw, SH_HI. cbn [fst snd]. rewrite
      !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.u64l by lia. unfold
      K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi. right. lia.
  - rewrite RR. exact ER.
  - intros a n Hr. pose proof (proj1 Hr) as Hn. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.wrange a) as Ra. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecANRa.wrange n) as Rn.
    apply SH2; [exact Hn| |].
    + unfold shw. cbn [fst snd]. unfold K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi.
      destruct Hr as (_ & [(R1 & R2)|(R1 & R2)]); [left| right]; lia.
    + apply region_free_noaccess_of_uncovered; [exact NP| exact Hn| destruct Hr as (_ & [(R1 & R2)|(R1 & R2)]); lia|].
      intros x Hx. apply (proj2 (SL x ltac:(unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi;
                                            destruct Hr as (_ & [(R1 & R2)|(R1 & R2)]); [left| right]; lia))).
  - (* msep, from mo0's apart ledger (ARTM_A) through incl, and MRSf's non-empty entries *)
    split.
    + intros e He. rewrite Forall_forall in POS. exact (POS e He).
    + intros e e' He He'. destruct (fop_eq_or _ _ _ _ FOP (INC e He) (INC e' He')) as [E|[D|D]];
        [left; exact E| right; unfold iv_apart in D; lia| right; unfold iv_apart in D; lia].
Qed.

(** ** 5. FMP *)

Theorem fm_path : forall (L : layoutA -> Prop),
  (forall l, L l -> l_SB l = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB l
    = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab) ->
  forall (S S' : rtsA) (mo0 mo' mm : Model) (st : St) (a : Z),
  L (lay S) -> MRSf mm mo0 -> ARTM_A S mo0 -> ARTM_A S' mo' -> lay S' = lay S -> vm_keep_star mo0 mo' -> rt_wf S ->
  rt_wf S' ->
  exists mm', tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k a st)
    mm [] (Ok (tt, st)) mm' /\ MRSf mm' mo'.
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
  exists mm'. split; [exact (fm_free_k st a (length cs) mm mm' Hk HP)|].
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

End Core.

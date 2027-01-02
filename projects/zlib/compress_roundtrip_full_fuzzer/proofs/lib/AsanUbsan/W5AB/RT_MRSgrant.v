(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             ,                   (          s2: the lps sub-map lemma, which both MALLOC routes need); r4        
   The fresh rw grant arm of lps mmap_spec (Sys/Mm/Mmap.v l.1561-1580; flags without MAP_NORESERVE, so
   with_mmap_backing is the identity), taken by the MODEL at [mm] at the address the machine got, against       's MRS
   r4c (W5D/JInstS f78c7f40: the sub-map clause ENTRY-based (incl), and the charge clause [chg_ok mm mo], PER ENTRY
   ([ent_chg mm e <= ent_chg mo e] for each of mm's entries) plus a sub-multiset of the POSITIVE entries).  Four facts,
   plus [mg_MRS_keep] for the path where the model takes no VM step:
   - [mg_free_mm]: the machine's region_free at its entry model [mo] gives the model's at [mm] (MRS's entry sub-map
     clause and the equal reservations);
   - [mg_backed_mm]: the model's backing check, from       's [charge_le] (MRS gives vm_charge mm <= vm_charge mo) and
     the machine's end charge;
   - [mg_alloc_top_mm]: the alloc_top bound, from MRS's equal init_sp;
   - [mg_MRS]: MRS of the model after its grant against the machine's END model [mo'], from [mg_step mo mo'] (what the
     machine's run keeps: the frame, the entries kept with new ones in front, and no entry's charge falling), the chunk
     new in [mo'] and fully charged there.
   r4 changes against r3 (53ff7457): [mg_step]'s entry clause is the allocation-class form ([exists l, maps mo' = l ++
   maps mo] and the per-entry charge monotonicity) instead of incl; [mg_MRS] takes the chunk's absence at [mo] and its
   full charge at [mo'] instead of r3's charge_on inequality; [mg_MRS_keep] takes no charge premise.
   [mg_lps] names lps's post-state as [mg_model]. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
Import ListNotations.
Open Scope Z_scope.

Lemma mg_u64 : forall x : word, 0 <= bv_unsigned x < 2 ^ 64.
Proof. intro x. exact (bv_unsigned_in_range _ x). Qed.

Lemma mg_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. exact H. Qed.

(** ** 1. live bytes under subtraction *)

Lemma mg_live_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] r IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma mg_sub_app : forall l1 l2 lo hi,
  maps_subtract (l1 ++ l2) lo hi = maps_subtract l1 lo hi ++ maps_subtract l2 lo hi.
Proof.
  induction l1 as [|[a s] r IH]; intros l2 lo hi; cbn [app maps_subtract]; [reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma mg_suball_app : forall cuts l1 l2,
  maps_subtract_all (l1 ++ l2) cuts = maps_subtract_all l1 cuts ++ maps_subtract_all l2 cuts.
Proof.
  induction cuts as [|[c k] rest IH]; intros l1 l2; cbn [maps_subtract_all]; [reflexivity|].
  rewrite mg_sub_app. apply IH.
Qed.

Lemma mg_iv_live_le : forall (a sz : word) lo hi, lo <= hi -> live_bytes (iv_subtract a sz lo hi) <= bv_unsigned sz.
Proof.
  intros a sz lo hi Hlh. pose proof (mg_u64 a) as Ra. pose proof (mg_u64 sz) as Rs. unfold iv_subtract.
  destruct (Z.ltb_spec (bv_unsigned a) lo) as [El|El];
    destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)) as [Er|Er]; cbn [app live_bytes].
  - rewrite !mg_lit by lia. lia.
  - rewrite mg_lit by lia. lia.
  - rewrite mg_lit by lia. lia.
  - lia.
Qed.

Lemma mg_sub_live_le : forall l lo hi, lo <= hi -> live_bytes (maps_subtract l lo hi) <= live_bytes l.
Proof.
  induction l as [|[a s] r IH]; intros lo hi Hlh; cbn [maps_subtract live_bytes]; [lia|].
  rewrite mg_live_app. pose proof (mg_iv_live_le a s lo hi Hlh). pose proof (IH lo hi Hlh). lia.
Qed.

Lemma mg_suball_live_le : forall cuts l, live_bytes (maps_subtract_all l cuts) <= live_bytes l.
Proof.
  induction cuts as [|[c k] rest IH]; intros l; cbn [maps_subtract_all]; [lia|].
  pose proof (mg_u64 k).
  pose proof (IH (maps_subtract l (bv_unsigned c) (bv_unsigned c + bv_unsigned k))).
  pose proof (mg_sub_live_le l (bv_unsigned c) (bv_unsigned c + bv_unsigned k) ltac:(lia)). lia.
Qed.

(** an entry's charge is at most its size *)
Lemma mg_ent_chg_le : forall m (e : word * word), ent_chg m e <= bv_unsigned (snd e).
Proof.
  intros m [a n]. unfold ent_chg.
  pose proof (mg_suball_live_le (m_vm_lazy m) (maps_subtract_all [(a, n)] (vm_noaccess (m_vmmaps m)))) as H1.
  pose proof (mg_suball_live_le (vm_noaccess (m_vmmaps m)) [(a, n)]) as H2.
  cbn [live_bytes] in H2. cbn [snd]. lia.
Qed.

(** ** 2. the model's grant *)

Definition mg_vm (a n : word) (h : VmMaps) : VmMaps :=
  mkVmMapsFull (vm_reserved h) ((a, n) :: vm_maps h) (vm_noaccess h) (vm_start_brk h) (vm_brk h) (vm_limit h)
    (vm_mmap_base h) (vm_init_sp h).

Definition mg_model (a n : word) (m : Model) : Model := with_vmmaps (mg_vm a n (m_vmmaps m)) m.

(** lps's post-state of the fresh rw grant arm, for flags without MAP_NORESERVE *)
Lemma mg_lps : forall flags a n m, mmap_noreserve_b flags = false ->
  with_mmap_backing flags a n
    (with_vmmaps
       (mkVmMapsFull (vm_reserved (m_vmmaps m)) ((a, n) :: vm_maps (m_vmmaps m)) (vm_noaccess (m_vmmaps m))
          (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m)) (vm_mmap_base (m_vmmaps m))
          (vm_init_sp (m_vmmaps m))) m)
  = mg_model a n m.
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. reflexivity. Qed.

Lemma mg_charge_le : forall a n m, vm_charge (mg_model a n m) <= vm_charge m + bv_unsigned n.
Proof.
  intros a n m. unfold vm_charge.
  change (m_vmmaps (mg_model a n m)) with (mg_vm a n (m_vmmaps m)).
  change (m_vm_lazy (mg_model a n m)) with (m_vm_lazy m).
  unfold vm_backed_maps, mg_vm. cbn [vm_maps vm_noaccess].
  change ((a, n) :: vm_maps (m_vmmaps m)) with ([(a, n)] ++ vm_maps (m_vmmaps m)).
  rewrite !mg_suball_app, mg_live_app.
  pose proof (mg_suball_live_le (m_vm_lazy m) (maps_subtract_all [(a, n)] (vm_noaccess (m_vmmaps m)))) as H1.
  pose proof (mg_suball_live_le (vm_noaccess (m_vmmaps m)) [(a, n)]) as H2.
  cbn [live_bytes] in H2. lia.
Qed.

(** ** 3. the model's choose conditions, from the machine's *)

Lemma mg_free_mm : forall mm mo (a n : word),
  MRS mm mo ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a n = true ->
  region_free (vm_reserved (m_vmmaps mm) ++ vm_maps (m_vmmaps mm)) a n = true.
Proof.
  intros mm mo a n HM HF.
  destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & ERes & _ & _ & _ & _ & _ & SUB & _ & _).
  apply region_free_intro. intros b s Hin. apply (region_free_In _ a n b s HF).
  apply in_app_or in Hin as [Hin|Hin]; apply in_or_app.
  - left. rewrite <- ERes. exact Hin.
  - right. exact (SUB _ Hin).
Qed.

Lemma mg_backed_mm : forall mm mo mo' flags k,
  MRS mm mo -> vm_charge mo + k <= vm_charge mo' -> vm_charge mo' <= vm_limit (m_vmmaps mo') ->
  vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) ->
  mmap_noreserve_backed_ok flags mm k = true.
Proof.
  intros mm mo mo' flags k HM H1 H2 EL. unfold mmap_noreserve_backed_ok.
  destruct (mmap_noreserve_b flags); [reflexivity|]. apply Z.leb_le.
  pose proof (charge_le mm mo HM) as CL.
  destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELim & _ & _ & _ & _ & MAT & _).
  unfold vm_backing_used. rewrite MAT. cbn [List.length Z.of_nat].
  change (live_bytes (maps_subtract_all (vm_backed_maps (m_vmmaps mm)) (m_vm_lazy mm))) with (vm_charge mm).
  rewrite ELim, <- EL. lia.
Qed.

Lemma mg_alloc_top_mm : forall mm mo z, MRS mm mo -> z <= alloc_top (m_vmmaps mo) -> z <= alloc_top (m_vmmaps mm).
Proof.
  intros mm mo z HM H.
  destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESp & _ & _ & _).
  unfold alloc_top in *. rewrite ESp. exact H.
Qed.

(** ** 4. MRS after the machine's run, with or without the model's grant *)

(** what the machine's run between entry [mo] and end [mo'] keeps: the frame, the entries (new ones in front), and
    every entry's charge (it does not fall) *)
Definition mg_step (mo mo' : Model) : Prop :=
  m_fd mo' = m_fd mo /\ m_io mo' = m_io mo /\ m_fsys mo' = m_fsys mo /\ m_proc mo' = m_proc mo
  /\ m_lim mo' = m_lim mo /\ m_time mo' = m_time mo
  /\ vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo)
  /\ vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo)
  /\ vm_brk (m_vmmaps mo') = vm_brk (m_vmmaps mo)
  /\ vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo)
  /\ vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo)
  /\ vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo)
  /\ (exists l, vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo))
  /\ (forall e, In e (vm_maps (m_vmmaps mo)) -> ent_chg mo e <= ent_chg mo' e).

(** the charge clause across such a run: the sub-multiset gains the run's new positive entries *)
Lemma mg_chg_perm : forall mm mo mo' l rest,
  Permutation (List.filter pos_ent (vm_maps (m_vmmaps mo))) (List.filter pos_ent (vm_maps (m_vmmaps mm)) ++ rest) ->
  vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  Permutation (List.filter pos_ent (vm_maps (m_vmmaps mo')))
    (List.filter pos_ent (vm_maps (m_vmmaps mm)) ++ (rest ++ List.filter pos_ent l)).
Proof.
  intros mm mo mo' l rest CPM L.
  rewrite L, filter_app, app_assoc. eapply Permutation_trans; [apply Permutation_app_comm|].
  apply Permutation_app_tail. exact CPM.
Qed.

Lemma mg_chg_ok_keep : forall mm mo mo' l,
  incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mo)) -> chg_ok mm mo ->
  vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  (forall e, In e (vm_maps (m_vmmaps mo)) -> ent_chg mo e <= ent_chg mo' e) ->
  chg_ok mm mo'.
Proof.
  intros mm mo mo' l SUB (CPE & rest & CPM) L MON. split.
  - intros e He. pose proof (CPE e He). pose proof (MON e (SUB e He)). lia.
  - exists (rest ++ List.filter pos_ent l). exact (mg_chg_perm mm mo mo' l rest CPM L).
Qed.

(** the charge clause across such a run, the model granting the machine's new, fully charged chunk *)
Lemma mg_chg_ok_grant : forall mm mo mo' l (a n : word),
  incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mo)) -> chg_ok mm mo ->
  vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  (forall e, In e (vm_maps (m_vmmaps mo)) -> ent_chg mo e <= ent_chg mo' e) ->
  In (a, n) l -> bv_unsigned n <= ent_chg mo' (a, n) ->
  chg_ok (mg_model a n mm) mo'.
Proof.
  intros mm mo mo' l a n SUB CO L MON Hl HN.
  pose proof (mg_chg_ok_keep mm mo mo' l SUB CO L MON) as (CPE' & _).
  destruct CO as (_ & rest & CPM).
  pose proof (mg_chg_perm mm mo mo' l rest CPM L) as KP.
  unfold chg_ok.
  change (vm_maps (m_vmmaps (mg_model a n mm))) with ((a, n) :: vm_maps (m_vmmaps mm)).
  split.
  - intros e [<-|He].
    + eapply Z.le_trans; [apply (mg_ent_chg_le (mg_model a n mm) (a, n))| exact HN].
    + change (ent_chg (mg_model a n mm) e) with (ent_chg mm e). exact (CPE' e He).
  - apply in_split in Hl as (l1 & l2 & El).
    rewrite El, filter_app in KP. cbn [List.filter] in KP |- *.
    exists (rest ++ (List.filter pos_ent l1 ++ List.filter pos_ent l2)).
    destruct (pos_ent (a, n)).
    + eapply Permutation_trans; [exact KP|]. cbn [app]. rewrite !app_assoc.
      apply Permutation_sym, Permutation_middle.
    + exact KP.
Qed.

(** r6 (MRS r5 SH1 / SH2, r6 Z0): the machine side gives SHK and SHF (RT_mallocJcore.jc_shk / jc_shf, from ARTM_A at the two
    ends); the grant's size is positive *)
Lemma mg_MRS : forall mm mo mo' (a n : word),
  MRS mm mo -> mg_step mo mo' ->
  In (a, n) (vm_maps (m_vmmaps mo')) -> ~ In (a, n) (vm_maps (m_vmmaps mo)) ->
  bv_unsigned n <= ent_chg mo' (a, n) ->
  (forall e, In e (vm_maps (m_vmmaps mo')) -> shadow_map e -> In e (vm_maps (m_vmmaps mo))) ->
  (forall a' n' : word, shadow_map (a', n') -> region_free (vm_noaccess (m_vmmaps mo)) a' n' = true) ->
  0 < bv_unsigned n ->
  MRS (mg_model a n mm) mo'.
Proof.
  intros mm mo mo' a n HM HS HIn HNot HN SHK SHF NZ.
  destruct HM as (F1 & F2 & Efd & Eio & Efs & Epr & Eli & Eti & ERes & ESb & EBr & ELim & EMb & ESp & SUB & CH & MAT
                  & SH1 & SH2 & Z0).
  destruct HS as (Efd' & Eio' & Efs' & Epr' & Eli' & Eti' & ERes' & ESb' & EBr' & ELim' & EMb' & ESp' & (l & L) & MON).
  assert (Hl : In (a, n) l).
  { rewrite L in HIn. apply in_app_or in HIn as [X|X]; [exact X | contradiction]. }
  pose proof (mg_chg_ok_grant mm mo mo' l a n SUB CH L MON Hl HN) as CH'.
  unfold MRS.
  change (m_fd (mg_model a n mm)) with (m_fd mm). change (m_io (mg_model a n mm)) with (m_io mm).
  change (m_fsys (mg_model a n mm)) with (m_fsys mm). change (m_proc (mg_model a n mm)) with (m_proc mm).
  change (m_lim (mg_model a n mm)) with (m_lim mm). change (m_time (mg_model a n mm)) with (m_time mm).
  change (m_vm_materialized (mg_model a n mm)) with (m_vm_materialized mm).
  change (vm_reserved (m_vmmaps (mg_model a n mm))) with (vm_reserved (m_vmmaps mm)).
  change (vm_start_brk (m_vmmaps (mg_model a n mm))) with (vm_start_brk (m_vmmaps mm)).
  change (vm_brk (m_vmmaps (mg_model a n mm))) with (vm_brk (m_vmmaps mm)).
  change (vm_limit (m_vmmaps (mg_model a n mm))) with (vm_limit (m_vmmaps mm)).
  change (vm_mmap_base (m_vmmaps (mg_model a n mm))) with (vm_mmap_base (m_vmmaps mm)).
  change (vm_init_sp (m_vmmaps (mg_model a n mm))) with (vm_init_sp (m_vmmaps mm)).
  change (vm_maps (m_vmmaps (mg_model a n mm))) with ((a, n) :: vm_maps (m_vmmaps mm)).
  unfold m_fds in F1, F2 |- *. rewrite Efd'.
  split; [exact F1|]. split; [exact F2|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split.
  { intros e [<-|Hin]; [exact HIn|]. rewrite L. apply in_or_app. right. exact (SUB _ Hin). }
  split; [exact CH'|]. split; [exact MAT|].
  split; [intros e He Hs; right; exact (SH1 e (SHK e He Hs) Hs)|].
  split; [intros a' n' Hs _; change (vm_noaccess (m_vmmaps (mg_model a n mm))) with (vm_noaccess (m_vmmaps mm));
          exact (SH2 a' n' Hs (SHF a' n' Hs))|].
  exact (entries_nonzero_cons a n (vm_maps (m_vmmaps mm)) NZ Z0).
Qed.

(** the primary path: the model takes no VM step and the machine's run keeps the frame, the entries and their
    charges *)
Lemma mg_MRS_keep : forall mm mo mo', MRS mm mo -> mg_step mo mo' ->
  (forall e, In e (vm_maps (m_vmmaps mo')) -> shadow_map e -> In e (vm_maps (m_vmmaps mo))) ->
  (forall a' n' : word, shadow_map (a', n') -> region_free (vm_noaccess (m_vmmaps mo)) a' n' = true) ->
  MRS mm mo'.
Proof.
  intros mm mo mo' HM HS SHK SHF.
  destruct HM as (F1 & F2 & Efd & Eio & Efs & Epr & Eli & Eti & ERes & ESb & EBr & ELim & EMb & ESp & SUB & CH & MAT
                  & SH1 & SH2 & Z0).
  destruct HS as (Efd' & Eio' & Efs' & Epr' & Eli' & Eti' & ERes' & ESb' & EBr' & ELim' & EMb' & ESp' & (l & L) & MON).
  pose proof (mg_chg_ok_keep mm mo mo' l SUB CH L MON) as CH'.
  unfold MRS. unfold m_fds in F1, F2 |- *. rewrite Efd'.
  split; [exact F1|]. split; [exact F2|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [intros e Hin; rewrite L; apply in_or_app; right; exact (SUB _ Hin)|].
  split; [exact CH'|]. split; [exact MAT|].
  split; [intros e He Hs; exact (SH1 e (SHK e He Hs) Hs)|].
  split; [intros a' n' Hs _; exact (SH2 a' n' Hs (SHF a' n' Hs))|].
  exact Z0.
Qed.

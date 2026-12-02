(*           (ASan row, 7a' / 7b' piece 2; trial, union library e1/envuni): the kernel agreement AKLc the side-2
   allocator actions keep, and DUA/AStot's per-event kernel obligation aev_ok for every event DUA/AEvents.EV_A admits.
   AKLc AV mo: the model's allocation top is the run's ATOP, and every range of AV (the large path's must-avoid list:
   the reserved ranges and the live secondary chunks) is non-empty and held point by point by the kernel model's
   reserved or mapped entries. Every allocator event only adds held points (DUA/AKern.vgrow), so AKLc is kept; the
   anonymous map's answer is region-free in the held entries (Lib/Decode.nstep_dec_mmap), hence clear of AV
   (Spec/KEv.wcov_rf_disj). Under the lockstep guard PhiPA the errno answers are ruled out by NF.
   mmap-port (K),             aev_ok_EV's event destruct gains M1's AMadvise, which EV_A excludes. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal KStep KLink KEv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AKern AEvents.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require PhiPAProg.   (*                 item 2 *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma enode_inj {A} (n n' : node) (d d' : resp -> option A) : enode n d = enode n' d' -> n = n' /\ forall rsp, d rsp = d' rsp.
Proof.
  unfold enode. intros E. injection E as En Ek. split; [exact En|]. intros rsp.
  apply (f_equal (fun f => f rsp)) in Ek. cbv beta in Ek. destruct (d rsp), (d' rsp); congruence.
Qed.

Lemma dec_mmap_err_errno_a : forall atop len avoid rsp e,
  dec_mmap atop len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) = Some e.
Proof.
  intros atop len avoid [r ws zs us cs ci] e H. unfold dec_mmap in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|]].
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (errno_of r); congruence.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (_ && _); discriminate.
  - discriminate.
Qed.

Lemma mmap_len_rup : forall l, mmap_len l = rup l PG.
Proof. intros l. unfold mmap_len, page_round_up_Z, rup, PG. rewrite page_size_4096. reflexivity. Qed.

Section AKl. Context {rc : runConstT}.

Definition AKLc (AV : list (Z * Z)) (mo : Model) : Prop :=
  alloc_top (m_vmmaps mo) = ATOP /\
  forall lo hi, In (lo, hi) AV -> lo < hi /\ wcov (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) lo hi.

Lemma AKLc_step : forall AV mo mo', AKLc AV mo -> vm_only mo mo' -> vgrow (m_vmmaps mo) (m_vmmaps mo') -> AKLc AV mo'.
Proof.
  intros AV mo mo' [Ht Hc] Hv Hg. split.
  - rewrite (alloc_top_of_init_sp (m_vmmaps mo) (m_vmmaps mo')); [exact Ht| exact (vm_only_init_sp _ _ Hv)].
  - intros lo hi Hin. destruct (Hc lo hi Hin) as [Hlh Hw]. split; [exact Hlh|].
    intros x Hx. destruct (Hw x Hx) as (e & He & Hr). exact (Hg x (ex_intro _ e (conj He Hr))).
Qed.

(** the large path's anonymous read-write map at hint 0: under NF every response decodes to an address that is a good
    answer for any AV the agreement's list AV' contains, and the post-state also holds the new range (the chunk the
    large path makes of it) *)
Lemma anon_step : forall AV AV' l mo rsp mo' evs, incl AV AV' -> 0 < l < 2^63 -> AKLc AV' mo ->
  NF (NMmap 0 l PROT_RW F_ANON) mo -> nstep (NMmap 0 l PROT_RW F_ANON) mo rsp mo' evs ->
  evs = [] /\ exists a, adec_mmap ATOP l PROT_RW rsp = Some a /\ good_answer AV ATOP (AMmap 0 l PROT_RW F_ANON) a
                       /\ AKLc (AV' ++ [(a, a + l)]) mo'.
Proof.
  intros AV AV' l mo rsp mo' evs Hinc Hl HK Hnf Hst. cbn [NF] in Hnf. pose proof (Hnf _ _ _ Hst) as Hno.
  pose proof HK as [Ht Hc]. pose proof (mmap_len_bound l ltac:(lia)) as Hb. pose proof ATOP_hi as Hat.
  assert (Htop : alloc_top (m_vmmaps mo) <= ATOP) by lia.
  destruct (nstep_dec_mmap ATOP l [] mo rsp mo' evs ltac:(lia) ltac:(lia) (Forall_nil _) Htop Hst)
    as (-> & Hv & x & Hdx & Hx).
  split; [reflexivity|]. destruct x as [e|a].
  - exfalso. rewrite (dec_mmap_err_errno_a _ _ _ _ _ Hdx) in Hno. discriminate.
  - destruct Hx as (Hok & Hrf & Evm). exists a.
    apply mmap_addr_ok_true in Hok as [(A1 & A2 & A3) _]. rewrite page_size_4096 in A1.
    assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
    assert (Un : bv_unsigned (Z_to_bv 64 (mmap_len l)) = mmap_len l) by (apply unsigned_lit; lia).
    split; [unfold adec_mmap; change (PROT_RW =? 0) with false; cbv iota; rewrite Hdx; reflexivity|].
    split.
    + cbn [good_answer Z.eqb]. split; [|split].
      * unfold mmap_answer_ok. rewrite <- mmap_len_rup. apply Bool.orb_true_iff. right.
        rewrite !Bool.andb_true_iff, Z.ltb_lt, Z.eqb_eq, Z.leb_le, Z.ltb_lt. unfold PG, TWO64. lia.
      * unfold is_err, TWO64. apply Z.ltb_ge. lia.
      * unfold avoids_all. apply forallb_forall. intros [lo hi] Hin. unfold iv_clear. cbn [fst snd].
        destruct (Hc lo hi (Hinc _ Hin)) as [Hlh Hw].
        pose proof (wcov_rf_disj _ lo hi _ _ Hw Hrf ltac:(rewrite Un; lia) Hlh) as D. rewrite Ua, Un in D.
        apply Bool.orb_true_iff. destruct D as [D|D]; [left| right]; apply Z.leb_le; lia.
    + assert (G : vgrow (m_vmmaps mo) (m_vmmaps mo')) by (eapply vgrow_cons; rewrite Evm; reflexivity).
      destruct (AKLc_step AV' mo mo' HK Hv G) as [Kt Kc]. split; [exact Kt|].
      intros lo hi Hin. apply in_app_or in Hin as [Hin|[E|[]]]; [exact (Kc lo hi Hin)|].
      injection E as <- <-. split; [lia|]. intros x Hx.
      exists (Z_to_bv 64 a, Z_to_bv 64 (mmap_len l)). split.
      * rewrite Evm. cbn [vm_reserved vm_maps]. apply in_or_app. right. left. reflexivity.
      * unfold elo, ehi. cbn [fst snd]. rewrite Ua, Un. lia.
Qed.

Lemma aev_ok_anon : forall AV AV' l, incl AV AV' -> 0 < l < 2^63 -> aev_ok AV (AKLc AV') (AMmap 0 l PROT_RW F_ANON).
Proof.
  intros AV AV' l Hinc Hl n dec Hn _ mo HK (Hmi & Hh & Hs & Hnf).
  cbn [aev_tree] in Hn. apply enode_inj in Hn as [<- Hd].
  split; [|split].
  - intros rsp mo' evs Hst. destruct (anon_step AV AV' l mo rsp mo' evs Hinc Hl HK Hnf Hst) as (-> & a & Ha & Hg & HK').
    split; [reflexivity|]. exists a. split; [rewrite <- Hd; exact Ha|]. split; [exact Hg|].
    destruct HK' as [Kt Kc]. split; [exact Kt|]. intros lo hi Hin. apply Kc. apply in_or_app. left. exact Hin.
  - intros code mo' Hx. cbn in Hx. exact Hx.
  - apply PhiPAProg.nstep_progress_mmapA; [exact Hs| vm_compute; reflexivity].   (*                 item 2: PhiPA's NMmap safety is NodesA.nsafeA0 *)
Qed.

(** the class and pointer-array commits: fixed read-write maps *)
Lemma aev_ok_fixed : forall AV AV' ad l, 0 <= ad -> 0 < l < 2^63 -> aev_ok AV (AKLc AV') (AMmap ad l PROT_RW F_FIXED).
Proof.
  intros AV AV' ad l Ha Hl n dec Hn (a0 & Ha0) mo HK (Hmi & Hh & Hs & Hnf).
  cbn [aev_tree] in Hn. apply enode_inj in Hn as [<- Hd]. cbn [NF] in Hnf.
  pose proof HK as [Ht _]. pose proof (alloc_top_lt64 (m_vmmaps mo)) as Hat.
  assert (Hab : ad < 2^64).
  { cbn [good_answer] in Ha0. destruct (Z.eqb_spec ad 0) as [->|_]; [lia|].
    destruct Ha0 as [-> He]. unfold is_err, TWO64 in He. apply Z.ltb_ge in He. lia. }
  split; [|split].
  - intros rsp mo' evs Hst. pose proof (Hnf _ _ _ Hst) as Hno.
    assert (Htop0 : alloc_top (m_vmmaps mo) <= ATOP) by lia.
    destruct (nstep_fixed_rw ad l ATOP mo rsp mo' evs ltac:(lia) Hl Htop0 Hst Hno) as (-> & Hv & Hpos & Htop & Hdec & Hg).
    split; [reflexivity|]. exists ad.
    split; [rewrite <- Hd; unfold adec_mmap; change (PROT_RW =? 0) with false; cbv iota; rewrite Hdec; reflexivity|].
    split.
    + cbn [good_answer]. destruct (Z.eqb_spec ad 0); [lia|]. split; [reflexivity|].
      unfold is_err, TWO64. apply Z.ltb_ge. pose proof (mmap_len_bound l ltac:(lia)). lia.
    + exact (AKLc_step AV' mo mo' HK Hv Hg).
  - intros code mo' Hx. cbn in Hx. exact Hx.
  - apply PhiPAProg.nstep_progress_mmapA; [exact Hs| vm_compute; reflexivity].   (*                 item 2: PhiPA's NMmap safety is NodesA.nsafeA0 *)
Qed.

(** every event the allocator's malloc / free trees raise meets the kernel obligation, for any agreement list AV'
    containing the must-avoid list AV *)
Theorem aev_ok_EV : forall AV AV' e, incl AV AV' -> EV_A e -> aev_ok AV (AKLc AV') e.
Proof.
  intros AV AV' [t|b|ad l p f|ad l|ad l p|ad l adv|w] Hinc He; cbn [EV_A] in He; try contradiction.
  - destruct He as (-> & Hl & [(-> & ->)|(Ha & ->)]); [apply aev_ok_anon| apply aev_ok_fixed]; auto.
  - intros n dec Hn. cbn [aev_tree] in Hn. unfold enode in Hn. discriminate.
Qed.

(** the bridge with the event obligation discharged: a malloc / free tree of the allocator, total under good answers,
    is run-level total under PhiPA and keeps AKLc *)
Theorem amembed_stot_A : forall AV AV' {R} (P : R -> Prop) (t : AM R) m s mo, incl AV AV' ->
  AKLc AV' mo -> tevents EV_A t -> gtotal AV ATOP P t m -> tglob nstep PhiPA (amembed t s) mo ->
  STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit) (amembed t s) mo
       (fun r s' mo' => P r /\ s' = s /\ AKLc AV' mo').
Proof.
  intros AV AV' R P t m s mo Hinc HK Hev Hg HT.
  exact (amembed_stot AV (AKLc AV') EV_A (fun e => aev_ok_EV AV AV' e Hinc) P t m s mo HK Hev Hg HT).
Qed.
End AKl.

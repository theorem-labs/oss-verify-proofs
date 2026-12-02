(* mmap-port (K), the reuse code: side 2's kernel agreement under the recycling free
   (M1 / M2). A recycled large chunk is given back by large_dealloc: madvise(MADV_DONTNEED) over its shadow (LN1's
   NMadvise), then munmap of its mapping. The agreement AKLw FV =          's AKLc FV (every must-avoid range held by
   the kernel model) plus lps' ledger invariant vm_wf (Checks/VmMapsDisjoint: no page-aligned address owned twice, no
   empty entry), which every syscall keeps. FV is the must-avoid list AFTER the free: the recycled chunks' ranges have
   left it, and each munmap is of a range disjoint from it, so munmap keeps AKLw FV (base_entry_unique: map_remove at a
   page-aligned base drops exactly the entry map_has matched) and madvise moves no ledger entry. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress VmMapsDisjoint.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes Decode NodesMm04.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal KStep KLink KEv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AKern AEvents AKl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require NodesMem.   (*            f8c: nstep_madvise_iffA (the old Lib/Nodes nstep_madvise_iff) *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the ledger invariant across a memory node                                                                     *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition mem_node (n : node) : Prop :=
  (*                 item 2 (          ): PhiPA's NMmap safety is now the ASan check NodesA.nsafeA0, which does not
     refuse MAP_NORESERVE first as Lib/Nodes.nsafe did; so the memory node's NMmap arm states the non-NORESERVE
     flags itself (the allocator's maps are F_ANON / F_FIXED: DUA/AEvents.EV_A) *)
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ => True
            | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end.

Lemma nstep_vm_wf : forall n mo rsp mo' evs, mem_node n -> nstep n mo rsp mo' evs ->
  vm_wf (m_vmmaps mo) -> vm_wf (m_vmmaps mo').
Proof.
  intros n mo rsp mo' evs Hn H Hwf. destruct n; cbn [mem_node] in Hn; try contradiction; cbn [nstep] in H.
  all: repeat match type of H with _ /\ _ => let H' := fresh in destruct H as [H' H] end.
  all: destruct (node_input _) as [i|]; [|contradiction].
  all: destruct H as [H _]; exact (syscall_spec_preserves_vm_wf i mo rsp mo' evs H Hwf).
Qed.

Section AFreeK. Context {rc : runConstT}.

(** the agreement with the ledger invariant *)
Definition AKLw (FV : list (Z * Z)) (mo : Model) : Prop := AKLc FV mo /\ vm_wf (m_vmmaps mo).

Lemma AKLw_incl : forall AV1 AV2 mo, incl AV1 AV2 -> AKLw AV2 mo -> AKLw AV1 mo.
Proof.
  intros AV1 AV2 mo Hi [[Ht Hc] Hw]. split; [split; [exact Ht|]|exact Hw]. intros lo hi Hin. exact (Hc lo hi (Hi _ Hin)).
Qed.

(** an event whose node is a memory node keeps AKLw as soon as it keeps AKLc *)
Lemma aev_ok_lift : forall AV FV e,
  (forall n dec, aev_tree ATOP e = enode n dec -> mem_node n) -> aev_ok AV (AKLc FV) e -> aev_ok AV (AKLw FV) e.
Proof.
  intros AV FV e Hm Hok n dec Hn Hg mo [HK Hw] Hphi.
  destruct (Hok n dec Hn Hg mo HK Hphi) as (H1 & H2 & H3). split; [|split; [exact H2| exact H3]].
  intros rsp mo' evs Hst. destruct (H1 rsp mo' evs Hst) as (Hev & a & Hd & Hga & HK').
  split; [exact Hev|]. exists a. split; [exact Hd|]. split; [exact Hga|]. split; [exact HK'|].
  exact (nstep_vm_wf n mo rsp mo' evs (Hm n dec Hn) Hst Hw).
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** munmap of a recycled chunk                                                                                     *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** a range the free gives back: page-aligned, a whole number of pages, and clear of every range that stays *)
Definition sec_unmap_ok (FV : list (Z * Z)) (a l : Z) : Prop :=
  0 < a /\ a mod PG = 0 /\ 0 < l < 2^63 /\ l mod PG = 0 /\ a + l <= TASK_SIZE
  /\ Forall (fun iv => a + l <= fst iv \/ snd iv <= a) FV.

(*            f8 (lps         ): check_munmap now also admits a munmap_errnos answer (no unmap) in the map_has arm and
   in the cut arm. Under alloc_forced that answer is a refusal beside the grant (the 0 answer that drops the range), so
   nstep's ~spurious conjunct rules it out (NodesMm04.nstep_refusal_no_grant, as DUA/MokA/MokStepA does for mmap).
   NEW helper munmap_grant_spec: the grant is an answer of the spec in both arms. *)
Lemma munmap_grant_spec : forall a l mo,
  0 < a -> a mod PG = 0 -> 0 < l < 2^63 -> a + mmap_len l <= TASK_SIZE ->
  (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l)) = true
   \/ (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l)) = false
       /\ munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (mmap_len l) = false
       /\ munmap_cut_ok (m_vmmaps mo) (Z_to_bv 64 a) (mmap_len l) = true)) ->
  exists mo2, syscall_spec (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo
    (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok
       (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 (mmap_len l))] [] []) mo2 []).
Proof.
  intros a l mo Ha Hal Hl Ht Harm. assert (TS : TASK_SIZE = 2^47) by reflexivity.
  pose proof (mmap_len_bound l ltac:(lia)) as Hb.
  exists (with_mmap_destroyed (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l))
            (mmap_fixed_destroyed_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l))) mo).
  apply check_syscall_ok_iff. dispatch_pure check_syscall_munmap. unfold check_munmap.
  rewrite (unsigned_lit a) by lia. rewrite page_size_4096. unfold PG in Hal. rewrite Hal.
  rewrite w_is0_lit by lia. replace (l =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn [negb orb Z.eqb]. cbv zeta. rewrite (unsigned_lit l) by lia. fold (mmap_len l).
  replace (TASK_SIZE <? a + mmap_len l) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct Harm as [Hm | (Hm & Hf & Hc)]; rewrite Hm; [| rewrite Hf, Hc]; cbv iota;
    replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false by reflexivity;
    rewrite listNN_eqb_refl_fo; first [reflexivity | (unfold w_is0; rewrite bv_eqb_refl; reflexivity)].
Qed.

(** munmap of a valid range never answers an errno: check_munmap's EINVAL gates are alignment, a zero length and the
    user-space end; past them it either drops the mapping or finds the range free, answering 0 both ways; its
    munmap_errnos answer is a refusal beside that grant, which alloc_forced's node relation drops *)
Lemma munmap_valid_no_err : forall a l mo rsp mo' evs,
  0 < a -> a mod PG = 0 -> 0 < l < 2^63 -> a + mmap_len l <= TASK_SIZE ->
  nstep (NMunmap a l) mo rsp mo' evs -> errno_of (eff_ret rsp) = None.
Proof.
  intros a l mo rsp mo' evs Ha Hal Hl Ht Hst. assert (TS : TASK_SIZE = 2^47) by reflexivity.
  pose proof (mmap_len_bound l ltac:(lia)) as Hb.
  pose proof Hst as Hst0.                     
  apply -> nstep_munmap_iff in Hst. destruct Hst as [Hst _]. destruct rsp as [r ws zs us cs ci]. unfold check_munmap in Hst.
  rewrite (unsigned_lit a) in Hst by lia. rewrite page_size_4096 in Hst. unfold PG in Hal. rewrite Hal in Hst.
  rewrite w_is0_lit in Hst by lia. replace (l =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia).
  cbn [negb orb Z.eqb] in Hst. cbv zeta in Hst. rewrite (unsigned_lit l) in Hst by lia. fold (mmap_len l) in Hst.
  replace (TASK_SIZE <? a + mmap_len l) with false in Hst by (symmetry; apply Z.ltb_ge; lia).
  cbn [eff_ret].
  (*            f8: the errno answer of either arm, against the grant *)
  assert (NOREF : errno_ret_in munmap_errnos r = true ->
                  (exists mo2, syscall_spec (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo
                     (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok
                        (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 (mmap_len l))] [] []) mo2 [])) ->
                  False).
  { intros Herr [mo2 Hs2].
    apply (nstep_refusal_no_grant (NMunmap a l) (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo _ _ _
             (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 (mmap_len l))] [] []) mo2 []
             ltac:(reflexivity) Hst0 ltac:(reflexivity)).
    - first [exact Herr | (rewrite <- Herr; reflexivity)].
    - exact Hs2.
    - reflexivity. }
  match type of Hst with context [map_has ?mm ?x ?n] => destruct (map_has mm x n) eqn:Hm end.
  - destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_ret_in munmap_errnos r) eqn:Herr.
    + exfalso. exact (NOREF ltac:(first [reflexivity | exact Herr]) (munmap_grant_spec a l mo Ha Hal Hl Ht (or_introl Hm))).
    + destruct (w_is0 r && _) eqn:E; [|discriminate]. apply andb_prop in E as [E _].
      unfold w_is0 in E. apply bv_eqb_eq in E. subst r. reflexivity.
  - match type of Hst with context [munmap_free_ok ?v ?x ?z] => destruct (munmap_free_ok v x z) eqn:Hf end.
    + apply check_ret_only_ok_iff in Hst as (E & _ & _). injection E as -> _. reflexivity.
    + match type of Hst with context [munmap_cut_ok ?v ?x ?z] => destruct (munmap_cut_ok v x z) eqn:Hc end;
        [|discriminate].
      destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
      destruct (errno_ret_in munmap_errnos r) eqn:Herr.
      * exfalso. exact (NOREF ltac:(first [reflexivity | exact Herr])
                          (munmap_grant_spec a l mo Ha Hal Hl Ht (or_intror (conj Hm (conj Hf Hc))))).
      * destruct (w_is0 r && _) eqn:E; [|discriminate]. apply andb_prop in E as [E _].
        unfold w_is0 in E. apply bv_eqb_eq in E. subst r. reflexivity.
Qed.

(*            f8b (lps         ): Lib/Decode.nstep_dec_munmap now asks that every OTHER ledger entry be apart from the
   range (its map_remove post-state), which the ledger invariant alone does not give for the exact-mapping arm. Here
   the safe munmap splits into its two arms: the free range (where that apartness holds: region_free) and the exact
   mapping, decoded below WITHOUT the apartness, with lps' own post-state (the range subtracted from every entry);
   the agreement then only needs that subtraction to keep every byte outside the range covered. NEW lemmas:
   munmap_safe_cases, nstep_dec_munmap_has, maps_subtract_cover. *)
Lemma munmap_safe_cases : forall a l mo, 0 < a -> a mod PG = 0 -> 0 < l < 2^63 -> a + mmap_len l <= TASK_SIZE ->
  nsafe (NMunmap a l) mo ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l)) = true
  \/ munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (mmap_len l) = true.
Proof.
  intros a l mo Ha Hal Hl Ht Hs. assert (TS : TASK_SIZE = 2^47) by reflexivity.
  pose proof (mmap_len_bound l ltac:(lia)) as Hb.
  cbn [nsafe] in Hs. unfold munmap_safe_b in Hs.
  rewrite (unsigned_lit a) in Hs by lia. rewrite page_size_4096 in Hs. unfold PG in Hal. rewrite Hal in Hs.
  rewrite w_is0_lit in Hs by lia. replace (l =? 0) with false in Hs by (symmetry; apply Z.eqb_neq; lia).
  cbn [negb orb Z.eqb] in Hs. cbv zeta in Hs. rewrite (unsigned_lit l) in Hs by lia. fold (mmap_len l) in Hs.
  replace (TASK_SIZE <? a + mmap_len l) with false in Hs by (symmetry; apply Z.ltb_ge; lia).
  destruct (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l))) eqn:Hm; [left; reflexivity| right].
  destruct (munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (mmap_len l)) eqn:Hf; [reflexivity| exfalso].
  cbn in Hs. discriminate Hs.
Qed.

Lemma nstep_dec_munmap_has : forall addr len mo rsp mo' evs,
  0 < addr -> addr mod PG = 0 -> 0 < len < 2^63 -> addr + mmap_len len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true ->
  nstep (NMunmap addr len) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\ dec_munmap addr len rsp = Some (RgDone true)
  /\ m_vmmaps mo' = mmap_fixed_destroyed_next (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)).
Proof.
  intros addr len mo rsp mo' evs Ha Hal Hl Ht Hhas H. assert (TS : TASK_SIZE = 2^47) by reflexivity.
  pose proof (mmap_len_bound len ltac:(lia)) as Hb.
  pose proof (munmap_valid_no_err addr len mo rsp mo' evs Ha Hal Hl Ht H) as Hno.
  pose proof (nstep_mm_vm_only (NMunmap addr len) mo rsp mo' evs I H) as (Hv & -> & _).
  split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_munmap_iff in H. destruct H as [H _]. destruct rsp as [r ws zs us cs ci]. unfold check_munmap in H.
  cbn [eff_ret] in Hno.
  rewrite (unsigned_lit addr) in H by lia. rewrite page_size_4096 in H. unfold PG in Hal. rewrite Hal in H.
  rewrite w_is0_lit in H by lia. replace (len =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  cbn [negb orb Z.eqb] in H. cbv zeta in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H.
  replace (TASK_SIZE <? addr + mmap_len len) with false in H by (symmetry; apply Z.ltb_ge; lia).
  rewrite Hhas in H.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_ret_in munmap_errnos r) eqn:Herr.
  - exfalso. exact (errno_of_None_not_errno r munmap_errnos Hno Herr ltac:(reflexivity)).
  - destruct (w_is0 r && _) eqn:E; [|discriminate]. inversion H; subst; clear H.
    apply andb_prop in E as [E1 E2]. apply listNN_eqb_eq in E2. subst us. unfold w_is0 in E1. apply bv_eqb_eq in E1.
    subst r. split.
    + unfold dec_munmap. rewrite !bv_eqb_refl. reflexivity.
    + rewrite m_vmmaps_with_mmap_destroyed. reflexivity.
Qed.

Lemma maps_subtract_cover : forall maps (lo hi : Z) e x,
  0 <= lo -> 0 <= hi < 2^64 -> In e maps -> elo e <= x < ehi e -> (x < lo \/ hi <= x) ->
  exists e', In e' (maps_subtract maps lo hi) /\ elo e' <= x < ehi e'.
Proof.
  induction maps as [|[b s] r IH]; intros lo hi e x Hlo Hhi Hin Hx Hout; [destruct Hin|].
  cbn [maps_subtract]. destruct Hin as [<-|Hin].
  - unfold elo, ehi in Hx. cbn [fst snd] in Hx.
    pose proof (VmMapsDisjoint.word_range b) as Rb. pose proof (VmMapsDisjoint.word_range s) as Rs.
    unfold iv_subtract. cbv zeta.
    destruct Hout as [Hl|Hh].
    + exists (b, Z_to_bv 64 (Z.min (bv_unsigned s) (lo - bv_unsigned b))). split.
      * apply in_or_app. left. apply in_or_app. left.
        replace (bv_unsigned b <? lo) with true by (symmetry; apply Z.ltb_lt; lia). left. reflexivity.
      * unfold elo, ehi. cbn [fst snd]. rewrite unsigned_lit by lia. lia.
    + exists (Z_to_bv 64 (Z.max (bv_unsigned b) hi), Z_to_bv 64 (bv_unsigned b + bv_unsigned s - Z.max (bv_unsigned b) hi)).
      split.
      * apply in_or_app. left. apply in_or_app. right.
        replace (hi <? bv_unsigned b + bv_unsigned s) with true by (symmetry; apply Z.ltb_lt; lia). left. reflexivity.
      * unfold elo, ehi. cbn [fst snd]. rewrite !unsigned_lit by lia. lia.
  - destruct (IH lo hi e x Hlo Hhi Hin Hx Hout) as (e' & He' & Hx').
    exists e'. split; [apply in_or_app; right; exact He'| exact Hx'].
Qed.

Lemma dec_munmap_err_errno : forall a l rsp e, dec_munmap a l rsp = Some (RgErr e) -> errno_of (eff_ret rsp) = Some e.
Proof.
  intros a l [r ws zs us cs ci] e H. unfold dec_munmap in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a0 n0] [|]]; [| |discriminate].
  - destruct cs; [|discriminate]. destruct (errno_of r); [congruence|]. destruct (_ =? _); discriminate.
  - destruct cs; [|discriminate]. destruct (_ && _ && _); discriminate.
Qed.

Lemma mmap_len_page : forall l, 0 < l -> l mod PG = 0 -> mmap_len l = l.
Proof.
  intros l Hl Hm. rewrite mmap_len_rup. unfold rup, PG in *.
  pose proof (Z.div_mod l 4096 ltac:(lia)). rewrite Hm in H.
  replace (l + 4096 - 1) with (l / 4096 * 4096 + 4095) by lia.
  rewrite Z.div_add_l by lia. replace (4095 / 4096) with 0 by reflexivity. lia.
Qed.

Lemma aev_ok_munmap : forall AV FV a l, sec_unmap_ok FV a l -> aev_ok AV (AKLw FV) (AMunmap a l).
Proof.
  intros AV FV a l (Ha & Hal & Hl & Hlp & Hw & HF) n dec Hn _ mo [[Ht Hc] Hwf] (Hmi & Hh & Hs & Hnf).
  cbn [aev_tree] in Hn. apply enode_inj in Hn as [<- Hd]. assert (TS : TASK_SIZE = 2^47) by reflexivity.
  pose proof (mmap_len_page l ltac:(lia) Hlp) as ML.
  split; [|split].
  - intros rsp mo' evs Hst. pose proof (munmap_valid_no_err a l mo rsp mo' evs Ha Hal Hl ltac:(lia) Hst) as Hno.
    pose proof (nstep_vm_wf (NMunmap a l) mo rsp mo' evs I Hst Hwf) as Hwf'.
    (*            f8b: the two arms of the safe munmap (munmap_safe_cases) *)
    destruct (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len l))) eqn:Hhas.
    + (* the exact mapping: lps subtracts the range from every entry; every byte outside it stays covered *)
      destruct (nstep_dec_munmap_has a l mo rsp mo' evs Ha Hal Hl ltac:(rewrite ML; lia) Hhas Hst) as (-> & Hv & Hdx & Evm).
      split; [reflexivity|]. exists 0.
      split; [rewrite <- Hd; unfold adec_munmap; rewrite Hdx; reflexivity|]. split; [reflexivity|].
      split; [|exact Hwf']. split.
      * rewrite (alloc_top_of_init_sp (m_vmmaps mo) (m_vmmaps mo')); [exact Ht| exact (vm_only_init_sp _ _ Hv)].
      * intros lo hi Hin. destruct (Hc lo hi Hin) as [Hlh Hcov]. split; [exact Hlh|].
        rewrite Forall_forall in HF. specialize (HF (lo, hi) Hin). cbn [fst snd] in HF.
        intros x Hx. destruct (Hcov x Hx) as (e & He & Hr).
        rewrite Evm. unfold mmap_fixed_destroyed_next. cbn [vm_reserved vm_maps].
        apply in_app_or in He as [He|He].
        -- exists e. split; [apply in_or_app; left; exact He| exact Hr].
        -- rewrite !unsigned_lit by lia. rewrite ML.
           destruct (maps_subtract_cover (vm_maps (m_vmmaps mo)) a (a + l) e x ltac:(lia) ltac:(lia) He Hr ltac:(lia))
             as (e' & He' & Hr').
           exists e'. split; [apply in_or_app; right; exact He'| exact Hr'].
    + (* the free range: every ledger entry is apart from it (Lib/Decode's apartness premise, from region_free) *)
      assert (Hfree : munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (mmap_len l) = true).
      { destruct (munmap_safe_cases a l mo Ha Hal Hl ltac:(rewrite ML; lia) Hs) as [H1|H1]; [congruence| exact H1]. }
      unfold munmap_free_ok in Hfree. apply andb_prop in Hfree as [Hrf _].
      assert (Hnz : sizes_nonzero (vm_maps (m_vmmaps mo))) by (exact (proj1 Hwf)).
      assert (Hap : forall e, In e (vm_maps (m_vmmaps mo)) -> e <> (Z_to_bv 64 a, Z_to_bv 64 (mmap_len l)) ->
                (bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned (Z_to_bv 64 a)
                 \/ bv_unsigned (Z_to_bv 64 a) + bv_unsigned (Z_to_bv 64 (mmap_len l)) <= bv_unsigned (fst e))
                /\ 0 < bv_unsigned (snd e)).
      { intros [b s] Hin _. cbn [fst snd].
        pose proof (State.region_free_In _ _ _ b s Hrf ltac:(apply in_or_app; right; exact Hin)) as Ho.
        unfold iv_overlap in Ho. apply andb_false_iff in Ho.
        unfold sizes_nonzero in Hnz. rewrite Forall_forall in Hnz.
        pose proof (Hnz (b, s) Hin) as Hs0. cbn [snd] in Hs0. pose proof (VmMapsDisjoint.word_range s) as Rs.
        split; [destruct Ho as [Ho|Ho]; apply Z.ltb_ge in Ho; lia| lia]. }
      destruct (nstep_dec_munmap a l mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(rewrite ML; lia) Hap Hst)
        as (-> & Hv & x & Hdx & Hx).
      split; [reflexivity|]. exists 0.
      destruct x as [e|[|]].
      * exfalso. rewrite (dec_munmap_err_errno _ _ _ _ Hdx) in Hno. discriminate.
      * exfalso. destruct Hx as (Hhas' & _). first [congruence | (rewrite Hhas in Hhas'; discriminate)].
      * destruct Hx as (-> & _).
        split; [rewrite <- Hd; unfold adec_munmap; rewrite Hdx; reflexivity|]. split; [reflexivity|].
        split; [split; [exact Ht| exact Hc]| exact Hwf].
  - intros code mo' Hx. cbn in Hx. exact Hx.
  - apply nstep_progress_munmap. exact Hs.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** madvise(MADV_DONTNEED) of a recycled chunk's shadow (LN1's NMadvise)                                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** madvise moves no ledger entry: every answer either leaves the model or only drops materialized pages *)
Lemma nstep_madvise_vmmaps : forall a l adv mo rsp mo' evs,
  nstep (NMadvise a l adv) mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros a l adv mo rsp mo' evs H. apply -> NodesMem.nstep_madvise_iffA in H. destruct H as [H _]. unfold check_madvise in H.
  destruct (negb _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; reflexivity|].
  destruct (negb _); [discriminate|].
  destruct (w_is0 _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; reflexivity|].
  destruct (_ <=? _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; reflexivity|].
  cbv zeta in H. match type of H with context [if ?b then _ else CheckUnmodeled] => destruct b; [|discriminate] end.
  destruct rsp as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (_ && _); [|discriminate]. injection H as <- _. reflexivity.
Qed.

(*                       (NEW): madvise is a VM-only step (every answer leaves the model or only drops
   materialized pages, lps Sys/Mm/Madvise.madvise_dontneed_next): AFreeOwn.aev_ok_frame's madvise node *)
Lemma nstep_madvise_vm_only : forall a l adv mo rsp mo' evs,
  nstep (NMadvise a l adv) mo rsp mo' evs -> vm_only mo mo'.
Proof.
  intros a l adv mo rsp mo' evs H. apply -> NodesMem.nstep_madvise_iffA in H. destruct H as [H _]. unfold check_madvise in H.
  destruct (negb _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; apply vm_only_refl|].
  destruct (negb _); [discriminate|].
  destruct (w_is0 _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; apply vm_only_refl|].
  destruct (_ <=? _); [apply check_ret_only_ok_iff in H as (_ & Em & _); subst; apply vm_only_refl|].
  cbv zeta in H. match type of H with context [if ?b then _ else CheckUnmodeled] => destruct b; [|discriminate] end.
  destruct rsp as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (_ && _); [|discriminate]. injection H as <- _.
  unfold vm_only. repeat split.
  all: first [ reflexivity | (intros E; exact E) | (cbn; intros E; rewrite ?E; reflexivity)
             | (intros E; cbv in E |- *; rewrite E; reflexivity) ].
Qed.

(*                       (statement change,          's madvise ruling): the ASan side's madvise safety
   NodesA.nsafeA0 (was Lib/Nodes.nsafe, False at NMadvise) *)
Lemma nstep_progress_madvise : forall addr len adv mo,
  NodesA.nsafeA0 (NMadvise addr len adv) mo -> exists rsp mo' evs, nstep (NMadvise addr len adv) mo rsp mo' evs.
Proof.
  intros addr len adv mo Hsafe. set (i := pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 adv]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply NodesMem.nstep_madvise_iffA. split; [| exact Hns2].
    rewrite <- (check_syscall_madvise i) by reflexivity. apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_madvise i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    (*             the ASan madvise check never answers unmodeled (Iface/NodesMem.madvise_safe_no_unmodeledA) *)
    cbn [NodesA.nsafeA0] in Hsafe. exact (NodesMem.madvise_safe_no_unmodeledA _ _ _ _ _ Hsafe Hr).
Qed.

(** g-residue (J3 P1 rebase onto env14 m450,           , DEV): AsanEmbed.adec_madvise now reads the DONTNEED
    zero-fill (          aemb2), so an answer decodes only when its zero range is the page-rounded range. lps rounds
    the WRAPPED length; mmap_len rounds the Z length; the two agree modulo 2^64 since a page divides 2^64. *)
Lemma madv_len_wrap : forall l, Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 l))) = Z_to_bv 64 (mmap_len l).
Proof.
  intros l. unfold mmap_len. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, page_round_up_Z. rewrite page_size_4096.
  change (bv_modulus 64) with (4096 * 2^52).
  rewrite (Z.div_mod l (4096 * 2^52)) at 2 by lia.
  generalize (l / (4096 * 2^52)) (l mod (4096 * 2^52)). intros q r.
  replace (4096 * 2^52 * q + r + 4096 - 1) with ((r + 4096 - 1) + (2^52 * q) * 4096) by ring.
  rewrite Z_div_plus_full by lia.
  replace (((r + 4096 - 1) / 4096 + 2^52 * q) * 4096) with ((r + 4096 - 1) / 4096 * 4096 + q * (4096 * 2^52)) by ring.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

(** every answer the kernel model gives decodes: the ret-only answers, and the zero-fill of exactly the range *)
Lemma nstep_madvise_dec : forall a l adv mo rsp mo' evs,
  nstep (NMadvise a l adv) mo rsp mo' evs -> exists v, adec_madvise a l rsp = Some v.
Proof.
  intros a l adv mo rsp mo' evs H. apply -> NodesMem.nstep_madvise_iffA in H. destruct H as [H _]. unfold check_madvise in H.
  destruct (negb _); [apply check_ret_only_ok_iff in H as (-> & _ & _); cbn [adec_madvise]; eexists; reflexivity|].
  destruct (negb _); [discriminate|].
  destruct (w_is0 _); [apply check_ret_only_ok_iff in H as (-> & _ & _); cbn [adec_madvise]; eexists; reflexivity|].
  destruct (_ <=? _); [apply check_ret_only_ok_iff in H as (-> & _ & _); cbn [adec_madvise]; eexists; reflexivity|].
  cbv zeta in H. match type of H with context [if ?b then _ else CheckUnmodeled] => destruct b; [|discriminate] end.
  destruct rsp as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  match type of H with context [if ?b then _ else CheckReject] => destruct b eqn:E; [|discriminate] end.
  apply andb_prop in E as [Er Ez]. apply listNN_eqb_eq in Ez. subst zs.
  assert (Hr0 : bv_unsigned r = 0).
  { unfold w_is0, bv_eqb in Er. apply Z.eqb_eq in Er. rewrite Er. reflexivity. }
  exists 0. cbn [adec_madvise]. rewrite Hr0, bv_eqb_refl, madv_len_wrap, bv_eqb_refl. reflexivity.
Qed.

(** madvise keeps the agreement whatever FV is; any answer is good (large_dealloc ignores it) *)
Lemma aev_ok_madvise : forall AV FV a l adv, aev_ok AV (AKLw FV) (AMadvise a l adv).
Proof.
  intros AV FV a l adv n dec Hn _ mo [HK Hwf] (Hmi & Hh & Hs & Hnf).
  cbn [aev_tree] in Hn. apply enode_inj in Hn as [<- Hd].
  split; [|split].
  - intros rsp mo' evs Hst. pose proof (nstep_madvise_vmmaps a l adv mo rsp mo' evs Hst) as Ev.
    (*            f8e: nstep_mm_vm_only no longer covers NMadvise; evs = [] from NodesMem's quiet check *)
    split; [apply -> NodesMem.nstep_madvise_iffA in Hst; destruct Hst as [Hc _];
            exact (proj2 (proj2 (NodesMem.check_madvise_quiet _ _ _ _ _ _ _ Hc)))|].
    destruct (nstep_madvise_dec a l adv mo rsp mo' evs Hst) as [v Hv].
    exists v. split; [rewrite <- Hd; exact Hv|]. split; [exact I|].
    split; [unfold AKLc in *; rewrite Ev; exact HK| rewrite Ev; exact Hwf].
  - intros code mo' Hx. cbn in Hx. exact Hx.
  - apply nstep_progress_madvise. exact Hs.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the events of the recycling free                                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

(** what free's tree may raise: the allocator's maps (AEvents.EV_A), the munmap of a range clear of FV, a madvise *)
Definition EV_F (FV : list (Z * Z)) (e : aev) : Prop :=
  EV_A e \/ match e with AMunmap a l => sec_unmap_ok FV a l | AMadvise _ _ _ => True | _ => False end.

Lemma EV_A_F : forall FV e, EV_A e -> EV_F FV e.
Proof. intros FV e H. left. exact H. Qed.

Theorem aev_ok_EVF : forall FV e, EV_F FV e -> aev_ok FV (AKLw FV) e.
Proof.
  intros FV e [HA|HB].
  - apply aev_ok_lift; [| apply aev_ok_EV; [apply incl_refl| exact HA]].
    intros n dec Hn. destruct e; cbn [EV_A] in HA; try contradiction; cbn [aev_tree] in Hn.
    + apply enode_inj in Hn as [<- _]. first [exact I | (
        destruct HA as (_ & _ & [(_ & ->)|(_ & ->)]); vm_compute; reflexivity)].   (*                 item 2: mem_node's NMmap arm *)
    + unfold enode in Hn. discriminate.
  - destruct e; try contradiction.
    + apply aev_ok_munmap. exact HB.
    + apply aev_ok_madvise.
Qed.

End AFreeK.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(** the events a tree raises on its GOOD paths only (AStot.tevents asks for every path): a free that recycles unmaps a
    chunk only on the path the model's good answers take *)
Section GEv. Context {rc : runConstT}.
Variable AV : list (Z * Z).
Variable AKL : Model -> Prop.
Variable EV : aev -> Prop.
Hypothesis AEV : forall e, EV e -> aev_ok AV AKL e.

Fixpoint gevents {R} (t : AM R) : Prop :=
  match t with
  | SRet _ => True
  | SVis e k => EV e /\ forall z, good_answer AV ATOP e z -> gevents (k z)
  end.

Theorem amembed_stot_g : forall {R} (P : R -> Prop) (t : AM R) m s mo,
  AKL mo -> gevents t -> gtotal AV ATOP P t m -> tglob nstep PhiPA (amembed t s) mo ->
  STOTA (amembed t s) mo (fun r s' mo' => P r /\ s' = s /\ AKL mo').
Proof.
  intros R P t. induction t as [r|e k IH]; intros m s mo HK Hev Hg HT.
  - assert (HP : P r) by (destruct m; exact Hg).
    eapply STOT_mono; [apply STOT_ret|].
    intros a s' mo' (-> & -> & ->). auto.
  - destruct m as [|m]; [destruct Hg|]. destruct Hg as [(a0 & Ha0) Hk].
    assert (NE : exists n dec, aev_tree ATOP e = enode n dec).
    { destruct e; cbn [aev_tree]; try (eexists _, _; reflexivity). cbn [good_answer] in Ha0. destruct Ha0. }
    destruct NE as (n & dec & Hn).
    cbn [amembed] in HT |- *. rewrite Hn in HT |- *.
    unfold ebind, enode in HT. cbn [tglob ITree.bind] in HT. destruct HT as [Hphi HTk].
    destruct Hev as [HEe Hevk].
    destruct (AEV e HEe n dec Hn (ex_intro _ a0 Ha0) mo HK Hphi) as (Hst & Hne & Hex).
    apply (STOT_ebind_enode n dec (fun z => amembed (k z) s) mo (fun a mo' => good_answer AV ATOP e a /\ AKL mo' /\
             tglob nstep PhiPA (amembed (k a) s) mo')).
    + intros rsp mo' evs Hs. destruct (Hst _ _ _ Hs) as (-> & a & Hd & Hga & HK').
      split; [reflexivity|]. exists a. split; [exact Hd|]. split; [exact Hga|]. split; [exact HK'|].
      specialize (HTk _ _ _ Hs). rewrite Hd in HTk. cbn [ITree.bind] in HTk. exact HTk.
    + exact Hne.
    + exact Hex.
    + intros a mo' (Hga & HK' & HT'). exact (IH a m s mo' HK' (Hevk a Hga) (Hk a Hga) HT').
Qed.
End GEv.

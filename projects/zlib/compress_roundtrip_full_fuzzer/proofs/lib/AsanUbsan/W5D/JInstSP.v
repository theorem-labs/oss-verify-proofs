(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.JInstSP — [MRSp], the malloc twin's J relation with the two placement clauses (the model-side
      facts that the hint-0 grant's placement premise needs at the model).               NEW: W5D/JInstS's
      [MRS] and its laws stay as they are; this file only adds.  The same text serves both trees.

    [MRSp mm mo] := [MRS mm mo] /\ (K) /\ (M):
    - (K) the SAME [kb_thp] for the model [mm] and the config [mo];
    - (M) [pos_in mm mo]: every POSITIVE map entry of the config is an entry of the model.
    With MRS's incl clause and Z0, (M) makes the two positive entry sets equal; with (K) and MRS's reserved /
    mmap_base / init_sp clauses, lps's placement rule answers the same at both ledgers when the config holds no
    zero-size entry ([MRSp_place], by W5D/PlaceCongr.place_mo_to_mm).

    The laws keep MRS's names with a P suffix ([MRSp_mat] for MRS_mat, ...).  To re-make MRSp at a slot's end:
    [MRSp_step] (the general form: the new MRS, the model's kernel kept, the config's kb_thp kept, the model's entries
    kept, and every new positive config entry the model's), [MRSp_grow] (the config's list grows at its head, the
    model is unchanged), [MRSp_cut] (both sides make the same lps cut, the free path).

    NOT a law: MRS's closure under the config's [vm_grow] (W5D/MrsVmgrowA.MRS_vmgrow, MR_clV_MRS) does NOT hold for
    MRSp: [vm_grow] lets the config's map list grow by entries the model does not have, and it says nothing of the
    config's kernel.  [MRSp_grow] takes the two missing facts as premises. *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5D.ZmapsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5D.PlaceCongr.
Import ListNotations.
Open Scope Z_scope.

(** (M): every positive map entry of the config is one of the model's *)
Definition pos_in (mm mo : Model) : Prop :=
  forall e, In e (vm_maps (m_vmmaps mo)) -> 0 < bv_unsigned (snd e) -> In e (vm_maps (m_vmmaps mm)).

Definition MRSp (mm mo : Model) : Prop :=
  MRS mm mo /\ kb_thp (m_kernel mm) = kb_thp (m_kernel mo) /\ pos_in mm mo.

Lemma MRSp_MRS : forall mm mo, MRSp mm mo -> MRS mm mo.
Proof. intros mm mo (H & _). exact H. Qed.

Lemma MRSp_K : forall mm mo, MRSp mm mo -> kb_thp (m_kernel mm) = kb_thp (m_kernel mo).
Proof. intros mm mo (_ & K & _). exact K. Qed.

Lemma MRSp_M : forall mm mo, MRSp mm mo -> pos_in mm mo.
Proof. intros mm mo (_ & _ & M). exact M. Qed.

Lemma MRSp_intro : forall mm mo, MRS mm mo -> kb_thp (m_kernel mm) = kb_thp (m_kernel mo) -> pos_in mm mo ->
  MRSp mm mo.
Proof. intros mm mo H K M. split; [exact H|]. split; [exact K| exact M]. Qed.

(** ** the laws, by MRS's names *)

Lemma MRSp_mat : forall mm mo mo', MRSp mm mo -> same_but_materialized mo mo' -> MRSp mm mo'.
Proof.
  intros mm mo mo' (H & K & M) Hs. split; [exact (MRS_mat mm mo mo' H Hs)|].
  assert (Ek : m_kernel mo' = m_kernel mo) by (unfold same_but_materialized in Hs; rewrite Hs; reflexivity).
  assert (Ev : m_vmmaps mo' = m_vmmaps mo) by (unfold same_but_materialized in Hs; rewrite Hs; reflexivity).
  split; [rewrite Ek; exact K|]. unfold pos_in. rewrite Ev. exact M.
Qed.

Lemma MRSp_std : forall mm mo, MRSp mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
Proof. intros mm mo H. exact (MRS_std mm mo (MRSp_MRS mm mo H)). Qed.

Lemma MRSp_chan : forall mm mo, MRSp mm mo -> forall k, (k = 1 \/ k = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 k) = Some (FdChannel (Z_to_bv 64 k)).
Proof. intros mm mo H. exact (MRS_chan mm mo (MRSp_MRS mm mo H)). Qed.

Lemma MRSp_fdfs : forall mm mo, MRSp mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Proof. intros mm mo H. exact (MRS_fdfs mm mo (MRSp_MRS mm mo H)). Qed.

Lemma MRSp_wfds : forall mm mo f, MRSp mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) ->
  MRSp (with_fds f mm) (with_fds f mo).
Proof.
  intros mm mo f (H & K & M) E1 E2. split; [exact (MRS_wfds mm mo f H E1 E2)|].
  (* with_fds keeps the VM state: the kernel and the maps of both sides, by conversion *)
  split; [exact K| exact M].
Qed.

Lemma MRSp_cwd : forall mm mo, MRSp mm mo -> m_cwd mo = m_cwd mm.
Proof. intros mm mo H. exact (MRS_cwd mm mo (MRSp_MRS mm mo H)). Qed.

Lemma MRSp_unpin : forall mm mo n, MRSp mm mo -> MRSp (with_fd_unpinned n mm) (with_fd_unpinned n mo).
Proof.
  intros mm mo n (H & K & M). split; [exact (MRS_unpin mm mo n H)|].
  (* with_fd_unpinned changes only m_proc: by conversion *)
  split; [exact K| exact M].
Qed.

Lemma MRSp_clear : forall mo,
  m_fds mo = [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
              (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))] -> MRSp (clear_mat mo) mo.
Proof.
  intros mo H. split; [exact (MRS_clear mo H)|]. split; [reflexivity|].
  intros e He Hp. change (vm_maps (m_vmmaps (clear_mat mo))) with (vm_maps (zmaps (m_vmmaps mo))).
  rewrite zmaps_maps. exact (zfilter_in _ e He Hp).
Qed.

Lemma MRSp_clear_chan : forall mo,
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) -> MRSp (clear_mat mo) mo.
Proof.
  intros mo F1 F2. split; [exact (MRS_clear_chan mo F1 F2)|]. split; [reflexivity|].
  intros e He Hp. change (vm_maps (m_vmmaps (clear_mat mo))) with (vm_maps (zmaps (m_vmmaps mo))).
  rewrite zmaps_maps. exact (zfilter_in _ e He Hp).
Qed.

Lemma MRSp_init : forall reserved brk0 mbase sp lim inp,
  MRSp (init_model reserved brk0 mbase sp lim inp) (init_model reserved brk0 mbase sp lim inp).
Proof.
  intros reserved brk0 mbase sp lim inp. split; [exact (MRS_init reserved brk0 mbase sp lim inp)|].
  split; [reflexivity|]. intros e He _. exact He.
Qed.

Lemma charge_leP : forall mm mo, MRSp mm mo -> vm_charge mm <= vm_charge mo.
Proof. intros mm mo H. exact (charge_le mm mo (MRSp_MRS mm mo H)). Qed.

Lemma backing_leP : forall mm mo, MRSp mm mo -> vm_backing_used mm <= vm_backing_used mo.
Proof. intros mm mo H. exact (backing_le mm mo (MRSp_MRS mm mo H)). Qed.

(** ** re-making MRSp at a slot's end *)

(** the general form: MRS at the end, the model's kernel kept (lps: every spec keeps m_kernel), the config's kb_thp kept
    (ARTM2 at both ends), the model's entries kept, and every NEW positive config entry the model's *)
Lemma MRSp_step : forall mm mo mm' mo', MRSp mm mo -> MRS mm' mo' ->
  m_kernel mm' = m_kernel mm -> kb_thp (m_kernel mo') = kb_thp (m_kernel mo) ->
  incl (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mm')) ->
  (forall e, In e (vm_maps (m_vmmaps mo')) -> 0 < bv_unsigned (snd e) ->
     In e (vm_maps (m_vmmaps mo)) \/ In e (vm_maps (m_vmmaps mm'))) ->
  MRSp mm' mo'.
Proof.
  intros mm mo mm' mo' (_ & K & M) H' Km Ko INC NEW. split; [exact H'|]. split.
  - rewrite Km, Ko. exact K.
  - intros e He Hp. destruct (NEW e He Hp) as [Ho|Hm]; [exact (INC e (M e Ho Hp))| exact Hm].
Qed.

(** the config's map list grows at its head by [l] (a grant, a refill), the model is unchanged: every positive entry of
    [l] must be the model's *)
Lemma MRSp_grow : forall mm mo mo' (l : list (word * word)), MRSp mm mo -> MRS mm mo' ->
  kb_thp (m_kernel mo') = kb_thp (m_kernel mo) ->
  vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) ->
  (forall e, In e l -> 0 < bv_unsigned (snd e) -> In e (vm_maps (m_vmmaps mm))) -> MRSp mm mo'.
Proof.
  intros mm mo mo' l HP H' Ko El Hl. apply (MRSp_step mm mo mm mo' HP H' eq_refl Ko (incl_refl _)).
  intros e He Hp. rewrite El in He. apply in_app_or in He as [He|He]; [right; exact (Hl e He Hp)| left; exact He].
Qed.

(** the same when the grown head holds no positive entry *)
Lemma MRSp_grow_zero : forall mm mo mo' (l : list (word * word)), MRSp mm mo -> MRS mm mo' ->
  kb_thp (m_kernel mo') = kb_thp (m_kernel mo) ->
  vm_maps (m_vmmaps mo') = l ++ vm_maps (m_vmmaps mo) -> zero_ents l -> MRSp mm mo'.
Proof.
  intros mm mo mo' l HP H' Ko El Hz. apply (MRSp_grow mm mo mo' l HP H' Ko El).
  intros e He Hp. unfold zero_ents in Hz. rewrite Forall_forall in Hz. pose proof (Hz e He) as Z. exfalso. lia.
Qed.

(** *** the cut: both sides make the same lps cut (munmap's maps_subtract, the backed view's maps_subtract_all) *)
Lemma iv_sub_in_ms : forall (l : list (word * word)) a sz lo hi e,
  In (a, sz) l -> In e (iv_subtract a sz lo hi) -> In e (maps_subtract l lo hi).
Proof.
  induction l as [|[b n] r IH]; intros a sz lo hi e Hin He; [destruct Hin|].
  cbn [maps_subtract]. apply in_or_app. destruct Hin as [Eq|Hin].
  - left. inversion Eq; subst. exact He.
  - right. exact (IH a sz lo hi e Hin He).
Qed.

Lemma pos_in_ms : forall (lm lc : list (word * word)) lo hi,
  (forall e, In e lc -> 0 < bv_unsigned (snd e) -> In e lm) ->
  forall e, In e (maps_subtract lc lo hi) -> 0 < bv_unsigned (snd e) -> In e (maps_subtract lm lo hi).
Proof.
  intros lm lc. induction lc as [|[a sz] r IH]; intros lo hi HM e He Hp; cbn [maps_subtract] in He; [destruct He|].
  apply in_app_or in He as [He|He].
  - destruct (Z.eq_dec (bv_unsigned sz) 0) as [Hz0|NZ].
    + pose proof (zero_iv_subtract a sz lo hi Hz0) as ZA. unfold zero_ents in ZA. rewrite Forall_forall in ZA.
      pose proof (ZA e He) as Ze. exfalso. lia.
    + apply (iv_sub_in_ms lm a sz lo hi e); [|exact He]. apply HM; [left; reflexivity|].
      cbn [snd]. pose proof (bv_unsigned_in_range 64 sz) as R. lia.
  - apply (IH lo hi); [|exact He| exact Hp]. intros e' He' Hp'. apply HM; [right; exact He'| exact Hp'].
Qed.

Lemma pos_in_msa : forall (cuts lm lc : list (word * word)),
  (forall e, In e lc -> 0 < bv_unsigned (snd e) -> In e lm) ->
  forall e, In e (maps_subtract_all lc cuts) -> 0 < bv_unsigned (snd e) -> In e (maps_subtract_all lm cuts).
Proof.
  induction cuts as [|[a n] rest IH]; intros lm lc HM; cbn [maps_subtract_all]; [exact HM|].
  apply IH. intros e He Hp. exact (pos_in_ms lm lc _ _ HM e He Hp).
Qed.

Lemma MRSp_cut : forall mm mo mm' mo' lo hi, MRSp mm mo -> MRS mm' mo' ->
  m_kernel mm' = m_kernel mm -> kb_thp (m_kernel mo') = kb_thp (m_kernel mo) ->
  vm_maps (m_vmmaps mm') = maps_subtract (vm_maps (m_vmmaps mm)) lo hi ->
  vm_maps (m_vmmaps mo') = maps_subtract (vm_maps (m_vmmaps mo)) lo hi ->
  MRSp mm' mo'.
Proof.
  intros mm mo mm' mo' lo hi (_ & K & M) H' Km Ko Em Eo. split; [exact H'|]. split.
  - rewrite Km, Ko. exact K.
  - intros e He Hp. rewrite Em. rewrite Eo in He. exact (pos_in_ms (vm_maps (m_vmmaps mm)) (vm_maps (m_vmmaps mo)) lo hi M e He Hp).
Qed.

(** ** the placement: the rule's answer at the config's ledger is its answer at the model's (STEP 4 of the chain, the
    8th premise of W5D/MallocJA's mj_grant_step), when the config holds no zero-size entry (ARTM1) *)
Lemma MRSp_place : forall mm mo (hint : word) (nZ : Z) (r : word), MRSp mm mo ->
  entries_nonzero (vm_maps (m_vmmaps mo)) -> 0 < nZ -> nZ mod page_size = 0 ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ r
  = LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm) (kb_thp (m_kernel mm)) hint nZ r.
Proof.
  intros mm mo hint nZ r (H & K & M) NZo Hn Ha.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & ER & _ & _ & _ & EB & ES & INC & _ & _ & _ & _ & HZ).
  rewrite K. unfold pos_in in M.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5D.PlaceCongr.place_mo_to_mm (m_vmmaps mm)
    (m_vmmaps mo)
           (kb_thp (m_kernel mo)) hint nZ r ER EB ES INC HZ M); [| exact Hn| exact Ha].
  intros [a n] He Hz. pose proof (NZo a n He) as P. cbn [snd] in Hz. exfalso. lia.
Qed.

(** the same with the answer read as true at the config: it is true at the model *)
Lemma MRSp_place_true : forall mm mo (hint : word) (nZ : Z) (r : word), MRSp mm mo ->
  entries_nonzero (vm_maps (m_vmmaps mo)) -> 0 < nZ -> nZ mod page_size = 0 ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ r
    = true ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm) (kb_thp (m_kernel mm)) hint nZ r
    = true.
Proof.
  intros mm mo hint nZ r H NZo Hn Ha T. rewrite <- (MRSp_place mm mo hint nZ r H NZo Hn Ha). exact T.
Qed.

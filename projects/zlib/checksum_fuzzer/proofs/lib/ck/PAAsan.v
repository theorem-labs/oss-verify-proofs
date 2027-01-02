(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanOK.v (lines 18-19, 22-199, 256-304,
   363, 368-398, 401, 407-422: its invariant, cost and allocator proofs word for word with AI renamed AIa, and
   asan_ok_MI2, nstepA_io, asan_room and AAllocAsanOK changed, here asan_drv_MI, nstepA_drv, asan_room and asan_laws)
   and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProg.v (lines 412-413:
   HISTOK_amb0, here HISTOK_one), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67; drv_shape and AIa_io are new;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are reworded. *)
(** * ck/PAAsan: the ASan allocator meets [PALaws.AllocLaws]

    [asan_laws : AllocLaws AAllocAsan nstepA PhiA]: the allocator that the ASan walk hands to the driver
    ([AsanProgDeps.AAllocAsan], with the ASan node relation [NodesA.nstepA]) meets the laws of the ASan-allocator lemma,
    so [PALaws.progA_model_stmt] applies to it.

    The invariant is [AIa] and the cost [acost]; the two allocator proofs are [asan_ok_malloc] and [asan_ok_free], from
    the totality of malloc and free (ck/ModelSafety_Progress.AsanTotal, ck/ModelSafety_Progress.AsanFree) with [tglob]
    and [STOT] of ck/PATot.  [asan_drv_MI] and [AIa_io] say that the driver's nodes keep the invariant.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore
  AsanMachineSteps_MmapAnswers NodesA.
Import AcctCore AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  AsanCtrl AsanCtrlProps SizeHist Gap AsanEmbed AsanProgDeps AsanInv AsanModel.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio AsanCtrl
  AsanCtrlProps SizeHist Gap AsanEmbed AsanProgDeps AsanInv AsanModel.AsanBudget.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AsanTotalCore ModelSafety_Progress.
Import AsanTotalCore ModelSafety_Progress.AsanNodeSem ModelSafety_Progress.AsanTotal ModelSafety_Progress.AsanFree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import StepB.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PATot.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ProgA.
Import AsanModel.AsanVol.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AllocatorLemma_PASemAndPALaws.
Import AllocatorLemma_PASemAndPALaws.PALaws.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Abbreviation atot a := (atotal (aok a) (apost a)) (only parsing).
Local Abbreviation STOTA := (STOT (St:=APS) nstepA (fun R0 => texit (R:=R0) nstepA nexit)).

(** ** The invariant, the cost, malloc and free *)

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition live_pairs (st : astate) : list (AsanCtrl.aptr * Z) :=
  map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (a_live st)).

Definition AIa (Y : list (AsanCtrl.aptr * Z)) (s : APS) (mo : Model) : Prop :=
  INV (aps_resv s) (aps_atop s) [] [] (aps_m s) mo
  /\ Permutation Y (live_pairs (aps_m s))
  /\ a_qloc_bytes (aps_m s) <= Q_CACHE /\ a_qglob_bytes (aps_m s) <= Q_MAX
  /\ minv (strip mo) /\ m_halted mo = None.

Fixpoint lcost (Y : list (AsanCtrl.aptr * Z)) : Z := match Y with [] => 0 | p :: Y' => snd p + Q_BATCH_BYTES + lcost Y' end.
Definition acost0 (st : astate) : Z := a_qloc_bytes st + a_qglob_bytes st + lcost (live_pairs st).
Definition nch (st : astate) : Z := zlen (live_pairs st) + nq st.
Definition acost (st : astate) : Z := Z.max (acost0 st) (Q_BATCH_BYTES * nch st).
Lemma acost_ge0 : forall st, acost0 st <= acost st. Proof. intros. unfold acost. apply Z.le_max_l. Qed.
Lemma acost_gen : forall st, Q_BATCH_BYTES * nch st <= acost st. Proof. intros. unfold acost. apply Z.le_max_r. Qed.
Ltac max_le := match goal with |- _ <= ?R => match R with context [Z.max ?A ?B] => pose proof (Z.le_max_l A B); pose proof (Z.le_max_r A B) end end;
               apply Z.max_lub; lia.
Lemma acost_ainit0 : forall sb pa, acost (ainit sb pa) = 0.
Proof.
  intros. unfold acost, acost0, nch, nq, live_pairs, ainit. cbn [a_qloc_bytes a_qglob_bytes a_live a_qloc a_qglob app].
  rewrite map_to_list_empty. reflexivity.
Qed.
Lemma zlen_perm : forall {A} (l l' : list A), Permutation l l' -> zlen l = zlen l'.
Proof. intros A l l' HP. unfold zlen. f_equal. apply Permutation_length. exact HP. Qed.

Lemma bsum_split : forall bs, Forall batch_wf bs -> bsum bs = Q_BATCH_BYTES * zlen bs + zsumc (qchunks bs).
Proof.
  induction bs as [|b bs IH]; intros HF.
  - unfold zlen. cbn. lia.
  - apply Forall_cons_iff in HF as [(B1 & B2 & B3 & B4) HF]. specialize (IH HF).
    cbn [bsum]. rewrite qchunks_cons, zsumc_app, zlen_cons, IH, B3. lia.
Qed.
Lemma lcost_pairs : forall (L : list (AsanCtrl.aptr * achunk)),
  lcost (map (fun kc => (fst kc, chunk_size (snd kc))) L) = zsumc (map snd L) + Q_BATCH_BYTES * zlen (map snd L)
  /\ zlen (map (fun kc => (fst kc, chunk_size (snd kc))) L) = zlen (map snd L).
Proof.
  induction L as [|[k ch] L [IH1 IH2]]; [unfold zlen; cbn; lia|].
  cbn [map lcost zsumc fst snd]. rewrite !zlen_cons, IH1, IH2. lia.
Qed.
Lemma W_cost : forall RESV ATOP st mo, INV RESV ATOP [] [] st mo -> 64 * W [] [] st <= 129 * acost st.
Proof.
  intros RESV ATOP st mo [HA _]. pose proof HA as (_ & _ & HBW & Hb1 & Hb2 & _).
  unfold qbatches in HBW. cbn [app] in HBW.
  pose proof (bsum_split _ HBW) as BS. rewrite bsum_app in BS.
  assert (L1 : lcost (live_pairs st) = zsumc (live_chunks st) + Q_BATCH_BYTES * zlen (live_chunks st))
    by exact (proj1 (lcost_pairs (map_to_list (a_live st)))).
  assert (L2 : zlen (live_pairs st) = zlen (live_chunks st)) by exact (proj2 (lcost_pairs (map_to_list (a_live st)))).
  pose proof (acost_ge0 st) as C0. pose proof (acost_gen st) as C1. unfold acost0, nch, nq in *.
  unfold W, all_chunks, qbatches. cbn [app]. rewrite zsumc_app, zlen_app.
  pose proof (zlen_nonneg (a_qloc st ++ a_qglob st)). pose proof (zlen_nonneg (live_chunks st)).
  rewrite Hb1, Hb2 in C0. unfold Q_BATCH_BYTES in *. lia.
Qed.
Lemma vroom_cost : forall RESV ATOP st mo, INV RESV ATOP [] [] st mo -> acost st <= Q_MAX -> vroom [] [] st.
Proof. intros RESV ATOP st mo HI HC. pose proof (W_cost _ _ _ _ HI). unfold vroom, WPCAP, Q_MAX in *. change (2 ^ 30) with 1073741824. change (2 ^ 22) with 4194304. lia. Qed.

Lemma lcost_perm : forall Y Y', Permutation Y Y' -> lcost Y = lcost Y'.
Proof. intros Y Y' HP. induction HP; cbn [lcost] in *; lia. Qed.
Lemma lcost_nonneg : forall Y, Forall (fun p => 0 <= snd p) Y -> 0 <= lcost Y.
Proof. intros Y HF. induction HF; cbn [lcost] in *; unfold Q_BATCH_BYTES in *; lia. Qed.

Lemma AIa_perm : forall Y Y' s mo, Permutation Y Y' -> AIa Y s mo -> AIa Y' s mo.
Proof. intros Y Y' s mo HP (H1 & H2 & H3). split; [exact H1|]. split; [|exact H3]. eapply Permutation_trans; [apply Permutation_sym; exact HP| exact H2]. Qed.

Lemma AIa_so : forall Y s mo v, AIa Y s mo -> AIa Y (aset_so v s) mo.
Proof. intros Y [m so rv atp] mo v H. exact H. Qed.

Lemma AIa_model : forall Y s mo, AIa Y s mo -> minvA mo /\ m_halted mo = None.
Proof. intros Y s mo (HI & _ & _ & _ & Hmi & Hh). split; [|exact Hh]. split; [exact Hmi|]. destruct HI as [_ (M1 & _)]. exact M1. Qed.

Lemma AIa_fds : forall Y s mo f, AIa Y s mo -> minvA (with_fds f mo) -> m_halted (with_fds f mo) = None -> AIa Y s (with_fds f mo).
Proof.
  intros Y s mo f (HI & HP & Hq1 & Hq2 & Hmi & Hh) [Hmi' _] Hh'. unfold AIa.
  split; [| repeat (split; [assumption|]); assumption].
  destruct HI as [HA HM]. split; [exact HA|]. apply AMI_with_fds. exact HM.
Qed.


Definition FR (mo mo' : Model) : Prop :=
  (minv (strip mo) -> minv (strip mo')) /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ m_halted mo' = m_halted mo.

Lemma FR_refl : forall mo, FR mo mo. Proof. intros. unfold FR. split; [intros H; exact H|]. split; [reflexivity|]. split; reflexivity. Qed.
Lemma FR_trans : forall m1 m2 m3, FR m1 m2 -> FR m2 m3 -> FR m1 m3.
Proof. intros m1 m2 m3 (A1&A2&A3&A4) (B1&B2&B3&B4). unfold FR. split; [intros H; apply B1, A1, H|]. split; [congruence|]. split; congruence. Qed.

Lemma FR_with_vmmaps_strip : forall mo mo' h, strip mo' = with_vmmaps h (strip mo) ->
  vm_init_sp h = vm_init_sp (m_vmmaps mo) ->
  m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> m_halted mo' = m_halted mo -> FR mo mo'.
Proof.
  intros mo mo' h Hs Hsp Hf Hfs Hh. unfold FR. split; [| split; [exact Hf| split; [exact Hfs| exact Hh]]].
  (* minv_with_vmmapsA, since vm_only of Lib/Nodes.v would ask for the same vm_mmap_base too *)
  intros Hmi. rewrite Hs. apply minv_with_vmmapsA; [exact Hsp| exact Hmi].
Qed.

Lemma apost_FR : forall atop e mo z mo', apost atop e mo z mo' -> FR mo mo'.
Proof.
  intros atop e mo z mo' H. destruct e as [t|b|addr len prot flags|addr len|a l p|w]; cbn
    [ModelSafety_Progress.AsanNodeSem.apost] in H; try contradiction.
  - destruct (addr =? 0).
    + destruct H as (_ & _ & _ & _ & ->). unfold grant_model. eapply FR_with_vmmaps_strip; try reflexivity.
    + destruct H as (_ & ->). unfold fixed_model. eapply (FR_with_vmmaps_strip _ _ (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)))).
      * rewrite strip_with_mmap_replacement. apply strip_with_vmmaps.
      * reflexivity.
      * unfold with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b _); reflexivity.
      * unfold with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b _); reflexivity.
      * unfold with_mmap_replacement, with_mmap_backing. destruct (mmap_noreserve_b _); reflexivity.
  - destruct H as (_ & ->). unfold munmap_model. eapply FR_with_vmmaps_strip; try reflexivity.
Qed.

Lemma atotal_FR : forall atop {R} (t : AM R) mo (Post : R -> Model -> Prop),
  atot atop t mo Post -> atot atop t mo (fun r mo' => Post r mo' /\ FR mo mo').
Proof.
  intros atop R t. induction t as [r|e k IH]; intros mo Post H; cbn in *.
  - split; [exact H| apply FR_refl].
  - destruct H as [Hok Hk]. split; [exact Hok|]. intros z mo' Hp.
    eapply atotal_mono; [| apply IH; exact (Hk _ _ Hp)]. cbv beta. intros r mo'' [HP HF]. split; [exact HP|].
    eapply FR_trans; [apply (apost_FR _ _ _ _ _ Hp)| exact HF].
Qed.


Lemma sizes_live_pairs : forall st, map snd (live_pairs st) = sizes (live_chunks st).
Proof. intros. unfold live_pairs, sizes, live_chunks. rewrite !map_map. reflexivity. Qed.

Lemma HISTOK_perm : forall M M', Permutation M M' -> HISTOK M -> HISTOK M'.
Proof.
  intros M M' HP (I & Zl & H1 & H2 & H3 & H4 & H5). exists I, Zl. split; [|auto].
  eapply Permutation_trans; [apply Permutation_sym; exact HP| exact H1].
Qed.

Theorem asan_ok_malloc : forall Y n s mo,
  AIa Y s mo -> 0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
  acost (aps_m s) + n + Q_BATCH_BYTES <= Q_MAX ->
  STOTA (amalloc_M n s) mo
        (fun r s' mo' => exists q, r = Some q /\ AIa ((q, n) :: Y) s' mo' /\ n < 2^63
                         /\ aps_so s' = aps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ acost (aps_m s') <= acost (aps_m s) + n + Q_BATCH_BYTES).
Proof.
  intros Y n [st so RESV ATOP] mo HAI Hn HH HCST. pose proof HAI as (HI & HPY & Hq1 & Hq2 & Hmi & Hh). cbn [aps_m aps_atop aps_resv] in *.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  assert (HWR : W [] [] st + 2 * n + 128 <= WCAP).
  { pose proof (W_cost _ _ _ _ HI). unfold WCAP, Q_MAX, Q_BATCH_BYTES, REQMAX in *. change (2 ^ 33) with 8589934592. lia. }
  unfold amalloc_M. eapply STOT_bind; [apply STOT_get|]. cbv beta. intros s0 s1 mo1 (-> & -> & ->).
  eapply STOT_bind.
  { apply (atotal_STOT_asan ATOP); [split; assumption| reflexivity|]. cbn [aps_m aps_atop aps_resv]. apply atotal_FR. apply (amalloc_core st mo n HI Hq1 Hq2 ltac:(unfold REQMAX in Hn; lia)); [| exact HWR| eapply vroom_cost; [exact HI| unfold Q_BATCH_BYTES in *; lia]].
    intros mb ms.
    set (dummy := mkch n 70368744177664 (sec_map_size n)).
    assert (Hwf : chunk_wf ATOP dummy).
    { unfold dummy, mkch. destruct (is_primary n) eqn:Hp.
      - cbn. split; [|reflexivity]. split; [lia|]. destruct (Z_lt_dec 64512 n) as [Hlt|]; [rewrite (large_not_primary n Hlt) in Hp; discriminate| lia].
      - cbn. pose proof (not_primary_large n ltac:(lia) Hp). pose proof (sec_map_size_bounds n ltac:(unfold REQMAX in Hn; lia)).
        unfold KHIGH. unfold REQMAX in Hn. repeat split; try lia. }
    apply (live_budget_list_sig dummy). { unfold dummy, mkch. destruct (is_primary n); reflexivity. }
    apply (live_budget_of_HISTOK (ATOP:=ATOP)).
    + constructor; [exact Hwf|]. destruct HI as [HA _]. destruct HA as (_ & HW & _). unfold all_chunks in HW. cbn [app] in HW.
      apply Forall_app in HW as [HWl _]. exact HWl.
    + unfold sizes. cbn [map]. replace (chunk_size dummy) with n by (unfold dummy, mkch; destruct (is_primary n); reflexivity).
      fold (sizes (live_chunks st)). rewrite <- sizes_live_pairs. eapply HISTOK_perm; [|exact HH]. apply perm_skip. apply Permutation_map. exact HPY. }
  cbv beta. intros [st' op] s2 mo2 (-> & (ch & Hop & HI2 & Hlive & Hnone & Hsz & Eq1 & Eq2 & Eq3 & Eq4) & HFR). cbn [fst snd] in *.
  eapply STOT_bind; [apply STOT_upd|]. cbv beta. intros [] s3 mo3 (-> & ->).
  eapply STOT_mono; [apply STOT_ret|]. cbv beta. intros r s4 mo4 (-> & -> & ->).
  exists (a_next st). subst op. split; [reflexivity|]. destruct HFR as (F1 & F2 & F3 & F4).
  assert (HPL : Permutation ((a_next st, n) :: live_pairs st) (live_pairs st')).
  { unfold live_pairs. rewrite Hlive.
    eapply Permutation_trans; [| apply Permutation_map; apply Permutation_sym; apply map_to_list_insert; exact Hnone].
    cbn [map fst snd]. rewrite Hsz. apply Permutation_refl. }
  split; [| split; [unfold REQMAX in Hn; lia| split; [auto| split; [auto| split; [auto|]]]]].
  2:{ cbn [aps_m aset_m]. unfold acost, acost0, nch, nq. rewrite Eq1, Eq2, Eq3, Eq4, <- (lcost_perm _ _ HPL), <- (zlen_perm (A:=(AsanCtrl.aptr * Z)%type) _ _ HPL), zlen_cons.
      cbn [lcost snd]. unfold Q_BATCH_BYTES. max_le. }
  unfold AIa. cbn [aps_m aset_m aps_so aps_atop aps_resv]. split; [exact HI2|]. split.
  - eapply Permutation_trans; [| exact HPL]. apply perm_skip. exact HPY.
  - rewrite Eq1, Eq2. split; [exact Hq1|]. split; [exact Hq2|]. split; [apply F1; exact Hmi|]. rewrite F4. exact Hh.
Qed.


Lemma live_pairs_In : forall st p cap, In (p, cap) (live_pairs st) -> exists ch, (a_live st) !! p = Some ch /\ chunk_size ch = cap.
Proof.
  intros st p cap H. unfold live_pairs in H. apply in_map_iff in H as ([k ch] & E & Hin). cbn in E. injection E as -> <-.
  exists ch. split; [|reflexivity]. apply elem_of_map_to_list. apply list_elem_of_In. exact Hin.
Qed.


Lemma live_pairs_nonneg : forall RESV ATOP st mo, INV RESV ATOP [] [] st mo -> Forall (fun p => 0 <= snd p) (live_pairs st).
Proof.
  intros RESV ATOP st mo [HA _]. destruct HA as (_ & HW & _). unfold all_chunks in HW. cbn [app] in HW.
  apply Forall_app in HW as [HWl _]. unfold live_chunks in HWl. unfold live_pairs.
  rewrite Forall_map in HWl |- *. eapply Forall_impl; [| exact HWl]. intros [k ch] Hwf. cbn [fst snd] in *.
  destruct ch; cbn in Hwf |- *; lia.
Qed.

Theorem asan_ok_free : forall Y q n s mo,
  AIa ((q, n) :: Y) s mo -> acost (aps_m s) <= Q_MAX ->
  STOTA (afree_M q s) mo
        (fun _ s' mo' => AIa Y s' mo' /\ aps_so s' = aps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ acost (aps_m s') <= acost (aps_m s)).
Proof.
  intros Y q n [st so RESV ATOP] mo HAI HCOST. pose proof HAI as (HI & HPY & Hq1 & Hq2 & Hmi & Hh). cbn [aps_m aps_atop aps_resv] in *.
  destruct (INV_atop _ _ _ _ HI) as [[AT1 AT2] AT3]. unfold ACEIL, ATOP_MAX in AT1, AT2.
  assert (Hin' : In (q, n) (live_pairs st)) by (eapply Permutation_in; [exact HPY| left; reflexivity]).
  destruct (live_pairs_In _ _ _ Hin') as (ch & Hl & Hsz).
  unfold afree_M. eapply STOT_bind; [apply STOT_get|]. cbv beta. intros s0 s1 mo1 (-> & -> & ->).
  assert (HPD : Permutation ((q, n) :: map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st)))) (live_pairs st)).
  { unfold live_pairs. rewrite <- Hsz.
    change ((q, chunk_size ch) :: map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))
      with (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) ((q, ch) :: map_to_list (delete q (a_live st)))).
    apply Permutation_map. apply map_to_list_delete. exact Hl. }
  pose proof (live_pairs_nonneg _ _ _ _ HI) as HNN.
  assert (HNN' : 0 <= lcost (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))).
  { apply lcost_nonneg. pose proof (Permutation_Forall (Permutation_sym HPD) HNN) as X. apply Forall_cons_iff in X as [_ X]. exact X. }
  assert (HLC : lcost (live_pairs st) = n + Q_BATCH_BYTES + lcost (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))).
  { rewrite <- (lcost_perm _ _ HPD). reflexivity. }
  assert (HROOM : a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES <= Q_MAX).
  { pose proof (acost_ge0 st) as HC0. unfold acost0 in HC0. rewrite Hsz. lia. }
  pose proof (vroom_cost _ _ _ _ HI HCOST) as HVR.
  eapply STOT_bind.
  { apply (atotal_STOT_asan ATOP); [split; assumption| reflexivity|]. cbn [aps_m aps_atop aps_resv]. apply atotal_FR. eapply afree_core; eauto. }
  cbv beta. intros st' s2 mo2 (-> & (HI2 & Hlive & Hnext & Hq1' & Hq2' & HG & HNQ) & (F1 & F2 & F3 & F4)).
  eapply STOT_mono; [apply STOT_upd|]. cbv beta. intros [] s3 mo3 (-> & ->).
  split; [| split; [auto| split; [auto| split; [auto|]]]].
  2:{ cbn [aps_m aset_m]. specialize (HG ch Hl). rewrite Hsz in HG.
      assert (HZ : zlen (live_pairs st) = 1 + zlen (live_pairs st')).
      { rewrite <- (zlen_perm (A:=(AsanCtrl.aptr * Z)%type) _ _ HPD), zlen_cons. unfold live_pairs. rewrite Hlive. reflexivity. }
      assert (HL2 : lcost (live_pairs st') = lcost (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st)))))
        by (unfold live_pairs; rewrite Hlive; reflexivity).
      unfold acost, acost0, nch. rewrite HNQ, HLC, HL2. unfold Q_BATCH_BYTES in *. max_le. }
  unfold AIa. cbn [aps_m aset_m aps_atop aps_resv]. split; [exact HI2|]. split.
  - unfold live_pairs at 1. rewrite Hlive. eapply (Permutation_cons_inv (a := (q, n))).
    eapply Permutation_trans; [exact HPY|]. apply Permutation_sym. exact HPD.
  - split; [exact Hq1'|]. split; [exact Hq2'|]. split; [apply F1; exact Hmi|]. rewrite F4. exact Hh.
Qed.


(** ** The driver's nodes keep the invariant *)

Lemma mat_with_fds : forall x m, m_vm_materialized (with_fds x m) = m_vm_materialized m. Proof. reflexivity. Qed.

Lemma nstep_close_strip : forall fd m eff mo' evs,
  nstep (NClose fd) m eff mo' evs -> nstep (NClose fd) (strip m) eff (strip mo') evs /\ (mo' = m \/ exists x, mo' = with_fds x m).
Proof.
  intros fd m eff mo' evs Hn. cbn [nstep] in Hn |- *. rewrite m_fds_strip. destruct Hn as (He & Hr & H).
  destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)).
  - destruct H as [Heff ->]. rewrite strip_with_fds. split; [| right; eexists; reflexivity]. auto.
  - destruct H as [Heff ->]. split; [| left; reflexivity]. auto.
Qed.

Theorem asan_drv_MI : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> drv_node n -> minvA mo -> m_halted mo = None -> minvA mo' /\ m_halted mo' = None.
Proof.
  intros n mo rsp mo' evs Hst Hio [Hmi Hmat] Hh.
  assert (Hsh : m_halted (strip mo) = None) by (rewrite m_halted_strip; exact Hh).
  destruct n as [fd bs|fd bufs|path|fd buf count|fd|fd req| |code|req|a l p f|a l|a l p]; cbn [drv_node] in Hio; try contradiction.
  - destruct Hst as [-> _]. split; [split|]; assumption.
  - pose proof (minv_preserved _ _ _ _ _ Hmi Hsh (nstep_open_strip _ _ _ _ _ Hst)) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct (nstep_open_shape _ _ _ _ _ Hst) as [-> | (x & ->)]; [exact Hmat| rewrite mat_with_fds; exact Hmat].
  - pose proof (minv_preserved _ _ _ _ _ Hmi Hsh (nstep_read_strip _ _ _ _ _ _ _ Hst)) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct (nstep_read_shape _ _ _ _ _ _ _ Hst) as [(E & _) | (x & ->)]; [rewrite E; exact Hmat| rewrite mat_with_fds; exact Hmat].
  - destruct (nstep_close_strip _ _ _ _ _ Hst) as [Hs Hsh2].
    pose proof (minv_preserved _ _ _ _ _ Hmi Hsh Hs) as [Hh' Hmi']. rewrite m_halted_strip in Hh'.
    split; [split; [exact Hmi'|]| exact Hh'].
    destruct Hsh2 as [-> | (x & ->)]; [exact Hmat| rewrite mat_with_fds; exact Hmat].
  - destruct Hst as (_ & _ & ->). split; [split|]; assumption.
Qed.

(** A driver node leaves the model, or changes only its descriptors. *)
Lemma drv_shape : forall n mo r mo' e, drv_node n -> nstep n mo r mo' e ->
  mo' = mo \/ exists x, mo' = with_fds x mo.
Proof.
  intros n mo r mo' e Hd H.
  destruct n as [fd bs|fd bufs|path|fd buf count|fd|fd req| |code|req|a l p f|a l|a l p]; cbn [drv_node] in Hd; try contradiction.
  - destruct H as [-> _]. left. reflexivity.
  - exact (nstep_open_shape _ _ _ _ _ H).
  - cbn [nstep] in H. destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|]; [|destruct H as [_ ->]; left; reflexivity].
    destruct ent; try contradiction; try (destruct H as [_ ->]; left; reflexivity).
    match type of H with context [fs_lookup ?f ?p] => destruct (fs_lookup f p) as [data|] end; [|contradiction].
    destruct H as [_ ->]. right. eexists. reflexivity.
  - cbn [nstep] in H. destruct H as (_ & _ & H).
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); destruct H as [_ ->]; [right; eexists; reflexivity| left; reflexivity].
  - destruct H as (_ & _ & ->). left. reflexivity.
Qed.

Lemma AIa_io : forall Y s n mo r mo' e, drv_node n -> AIa Y s mo -> nstep n mo r mo' e -> AIa Y s mo'.
Proof.
  intros Y s n mo r mo' e Hd HA Hst.
  destruct (AIa_model _ _ _ HA) as [Hmi Hh].
  destruct (asan_drv_MI n mo r mo' e Hst Hd Hmi Hh) as [Hmi' Hh'].
  destruct (drv_shape n mo r mo' e Hd Hst) as [-> | (x & ->)]; [exact HA|].
  apply AIa_fds; assumption.
Qed.

(** ** The laws *)

Definition PhiA : node -> Model -> Prop := fun _ _ => True.

Lemma nstepA_drv : forall n mo r mo' e, drv_node n -> (nstepA n mo r mo' e <-> nstep n mo r mo' e).
Proof. intros n mo r mo' e Hd. destruct n; cbn [drv_node] in Hd; try contradiction; split; intros H; exact H. Qed.

(** A list of up to four sizes always meets [HISTOK]'s bounds. *)
Lemma HISTOK_one : forall n (L : list Z), (length L <= 3)%nat -> HISTOK (n :: L).
Proof.
  intros n L HL. apply (HISTOK_amb n [] L); [apply Forall_nil| apply Z.leb_le; reflexivity|
    apply Z.leb_le; reflexivity| exact HL].
Qed.

Lemma asan_room : CKq Q_BATCH_BYTES 10 + OModel.MAX_INPUT + Q_BATCH_BYTES <= Q_MAX.
Proof.
  unfold CKq, Q_BATCH_BYTES, OModel.MAX_INPUT, Q_MAX.
  assert (E : 2 ^ (Z.of_nat 10 + 1) = 2048) by reflexivity. rewrite E. lia.
Qed.

Lemma asan_qov0 : 0 <= Q_BATCH_BYTES. Proof. unfold Q_BATCH_BYTES. lia. Qed.

Lemma acost_so : forall v s, acost (aps_m (aset_so v s)) = acost (aps_m s). Proof. intros v [m so rv atp]. reflexivity. Qed.

Lemma asan_malloc_law : forall Y n s mo, AIa Y s mo -> (length Y <= 1)%nat -> 0 <= n <= REQMAX ->
  acost (aps_m s) + n + Q_BATCH_BYTES <= Q_MAX ->
  tglob nstepA PhiA (amalloc_M n s) mo ->
  STOTA (amalloc_M n s) mo
        (fun r s' mo' => exists q, r = Some q /\ AIa ((q, n) :: Y) s' mo'
                         /\ aps_so s' = aps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ acost (aps_m s') <= acost (aps_m s) + n + Q_BATCH_BYTES).
Proof.
  intros Y n s mo HA HY Hn Hc _.
  eapply STOT_mono.
  - apply (asan_ok_malloc Y n s mo HA Hn); [apply HISTOK_one; rewrite length_map; lia| exact Hc].
  - intros r s' mo' (q & -> & H1 & _ & H2). exists q. auto.
Qed.

Lemma asan_free_law : forall Y q n s mo, AIa ((q, n) :: Y) s mo -> acost (aps_m s) <= Q_MAX ->
  tglob nstepA PhiA (afree_M q s) mo ->
  STOTA (afree_M q s) mo
        (fun _ s' mo' => AIa Y s' mo' /\ aps_so s' = aps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ acost (aps_m s') <= acost (aps_m s)).
Proof. intros Y q n s mo HA Hc _. exact (asan_ok_free Y q n s mo HA Hc). Qed.

(** The ASan allocator's laws. *)
Definition asan_laws : AllocLaws AAllocAsan nstepA PhiA :=
  mkAllocLaws AAllocAsan nstepA PhiA nstepA_drv aps_get_set aps_set_set aps_set_get
    AIa AIa_perm AIa_so AIa_io Q_BATCH_BYTES Q_MAX asan_qov0 asan_room (fun s => acost (aps_m s)) acost_so
    asan_malloc_law asan_free_law.

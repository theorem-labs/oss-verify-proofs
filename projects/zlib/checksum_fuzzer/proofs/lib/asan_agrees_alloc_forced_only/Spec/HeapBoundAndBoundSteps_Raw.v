(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 7 section lemmas; the Requires of
   LB_WFree and MI_WEnframe2 removed, as other Requires of this file already load them (the Imports of LB_WFree and
   MI_WEnframe2 kept). *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 25 section lemmas; the Requires of
   LB_AG, LB_Cnt, LB_Count, LB_WAMeta, LB_WFree and LB_WTry removed, as other Requires of this file already load them
   (the Imports of LB_AG, LB_Cnt, LB_Count, LB_WAMeta, LB_WFree and LB_WTry kept). *)
(* Modified by Theorem Labs, 2026-12: the proof of stc_low_b_true gives the computed value to the kernel once, by a VM
   cast at Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); a duplicate tactic deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/KStep.v). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); a duplicate tactic deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/KStep.v); it
   now imports asan_agrees_alloc_forced_only/Spec/KStep.v (for splits), which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 12 section lemmas; a duplicate tactic
   deleted (one copy is kept in asan_agrees_alloc_forced_only/Spec/KStep.v); Spec/TargetSafe left out of the Require
   lines (Spec/TargetSafe.v is deleted). *)
(* Modified by Theorem Labs, 2026-12: 8 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 1 comment is reworded in the module
   LB_Init; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the
   modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Raw.v,
   sha256 4adb9fb477e7c0db27273ca5725a99f13890b5244d49a1ade010a7bf5b9c22b7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Init.v,
   sha256 685b90537986c2290889e2c1030cef3eed280617690cbd30789444367b683e49;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WMalloc.v,
   sha256 0bcd0f1569d16f7c9c255c6361d1f9f5c4efb5aab2064938abbd956937801541;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Alloc.v,
   sha256 d9b404a2d41f84188c6b9db5d9576a72c1d7d6d7a03ff9c02bde4fdf2b07e1a3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_PCaps.v,
   sha256 1c425623df7e43d619760cadc3c255631367cc031caa7b5de33e348c4b3821c4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Hist.v,
   sha256 38df43bcd2131e351f0ed5bf77de82e2fe0071b931f9b9c08fea84d27b792e87;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Proph.v,
   sha256 3192b56b872129a8fe98ee73655444d0262f065be6c26d15383d325b13d26d40;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_PTarget.v,
   sha256 440682a951d1fe12749b8a81ff090209f8c38230f10b896c6d728c937d378925. *)
(* 8 modules, each named after the file that it was; other files name them HeapBoundAndBoundSteps_Raw.<module>. What
   they hold:
   - definitions and lemmas for the bound on the live heap bytes: LB_Raw, LB_Init, LB_Alloc, LB_PCaps, LB_Hist,
     LB_Proph, LB_PTarget;
   - that the steps of the mallocng model keep the bound on the live heap bytes: LB_WMalloc. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad MSafe STree
  Malloc MallocCtrl Prog KInv KStep KLink KEv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt
  MallocngInvariant_MGeom MallocngStepsAndInvariant_AllocMeta MI_WFree2 MI_Cnt LB_Logic HeapBoundAndBoundSteps_QM
  LB_Tables LB_Inv LB_Sum Gap MI_Ext2 MI_Shadow MI_Pres3 MI_Pres4 MI_Bits LB_WNtf PState Stdio ProgramModel Driver
  StepB LB_PStdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Keeps.

Module LB_Raw.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prelim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MSafe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prog
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KInv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KLink
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KEv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Tree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Arith
  MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom
  MallocngInvariant_ListsAndTreesAndMExt.MI_Ext
  MallocngStepsAndInvariant_AllocMeta.MI_TF2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_WFree2
  MallocngStepsAndInvariant_AllocMeta.MI_WGroup
  MallocngStepsAndInvariant_AllocMeta.MI_WSlot
  MallocngStepsAndInvariant_AllocMeta.MI_WMalloc
  MallocngStepsAndInvariant_AllocMeta.MI_WEnframe2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Cnt
  MallocngStepsAndInvariant_AllocMeta.MI_Sim
  MallocngStepsAndInvariant_AllocMeta.MI_Contracts
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Logic
  HeapBoundAndBoundSteps_QM.LB_Kernel
  HeapBoundAndBoundSteps_QM.LB_KCount
  HeapBoundAndBoundSteps_QM.LB_Embed
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Tables
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Inv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Sum
  HeapBoundAndBoundSteps_QM.LB_Bound
  HeapBoundAndBoundSteps_QM.LB_Tree
  HeapBoundAndBoundSteps_QM.LB_StmtA
  HeapBoundAndBoundSteps_QM.LB_WFree
  HeapBoundAndBoundSteps_QM.LB_WSlot.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition bs (k : blk) : cptr * Z := (bslot k, bsize k).
Definition xs (xb : bptr * Z) : cptr * Z := (fst (fst xb), snd xb).

Definition LRX (X : list (bptr * Z)) (c : Z) : Z := zcount (fun xb => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? c)) X.
Definition n63X (X : list (bptr * Z)) : Z := zcount (fun xb => MMAP_THRESHOLD <=? snd xb) X.
Definition R63X (X : list (bptr * Z)) : Z := zsum (map (fun xb => if MMAP_THRESHOLD <=? snd xb then round_up_pg (snd xb + IB + UNIT) else 0) X).
Definition ROOMX (X : list (bptr * Z)) (P : Z -> Z) (n : Z) : Prop :=
  (n < MMAP_THRESHOLD -> LRX X (size_to_class n) + 1 <= P (size_to_class n))
  /\ (MMAP_THRESHOLD <= n -> n63X X + 1 <= P 63).

Lemma zcount_map {A B} (f : A -> B) (p : B -> bool) l : zcount p (map f l) = zcount (fun x => p (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map]. rewrite !zcount_cons, IH. reflexivity. Qed.

Lemma LRX_eq X BL c : Permutation (map xs X) (map bs BL) -> LRX X c = LR BL c.
Proof.
  intros HP. unfold LRX, LR, isbig.
  transitivity (zcount (fun q : cptr * Z => negb (MMAP_THRESHOLD <=? snd q) && (size_to_class (snd q) =? c)) (map xs X)); [rewrite zcount_map; reflexivity|].
  rewrite (zcount_perm _ _ _ HP), zcount_map. reflexivity.
Qed.
Lemma n63X_eq X BL : Permutation (map xs X) (map bs BL) -> n63X X = n63 BL.
Proof.
  intros HP. unfold n63X, n63, isbig.
  transitivity (zcount (fun q : cptr * Z => MMAP_THRESHOLD <=? snd q) (map xs X)); [rewrite zcount_map; reflexivity|].
  rewrite (zcount_perm _ _ _ HP), zcount_map. reflexivity.
Qed.
Lemma R63X_eq X BL : Permutation (map xs X) (map bs BL) -> R63X X = R63 BL.
Proof.
  intros HP. unfold R63X, R63, isbig.
  transitivity (zsum (map (fun q : cptr * Z => if MMAP_THRESHOLD <=? snd q then round_up_pg (snd q + IB + UNIT) else 0) (map xs X))); [rewrite map_map; reflexivity|].
  rewrite (zsum_map_perm _ _ _ HP), map_map. reflexivity.
Qed.
Lemma ROOMX_eq X BL P n : Permutation (map xs X) (map bs BL) -> ROOMX X P n -> ROOM BL P n.
Proof. intros HP [R1 R2]. split; [rewrite <- (LRX_eq X BL _ HP); exact R1| rewrite <- (n63X_eq X BL HP); exact R2]. Qed.

Lemma R63X_cons p n X : R63X ((p, n) :: X) = bigb n + R63X X.
Proof. unfold R63X, bigb. cbn [map snd]. rewrite zsum_cons. reflexivity. Qed.
Lemma R63X_nonneg X : 0 <= R63X X.
Proof.
  unfold R63X. apply zsum_map_nonneg. intros xb _. destruct (Z.leb_spec MMAP_THRESHOLD (snd xb)); [| lia].
  pose proof (round_up_pg_spec (snd xb + IB + UNIT)). unfold MMAP_THRESHOLD, IB, UNIT in *. lia.
Qed.
Lemma bigb_nonneg n : 0 <= bigb n.
Proof. unfold bigb. destruct (Z.leb_spec MMAP_THRESHOLD n); [| lia]. pose proof (round_up_pg_spec (n + IB + UNIT)). unfold MMAP_THRESHOLD, IB, UNIT in *. lia. Qed.


Definition LBUDGET : Z := 2^31 - 2^26.

Definition QI (X : list (bptr * Z)) (P : Z -> Z) : assn PState := fun s mo =>
  (exists st L BL LS, strip st = ps_m s /\ INVL x0 st L BL LS /\ SINV x0 st BL /\ AQ st BL P
      /\ KL L (ps_brk s) mo /\ LI L mo /\ LN L mo /\ Permutation (map xs X) (map bs BL))
  /\ PHI P + R63X X <= LBUDGET.

Lemma QI_GB st L BL LS P X : INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P ->
  Permutation (map xs X) (map bs BL) -> PHI P + R63X X <= LBUDGET -> gm L + BB L <= LBUDGET.
Proof.
  intros INV SI HAQ HP HB. rewrite (R63X_eq _ _ HP) in HB.
  exact (state_bytes_B x0 st L BL LS P LBUDGET INV eq_refl eq_refl SI HAQ ltac:(unfold PGSZ; lia)).
Qed.

Lemma QI_live X P s mo : QI X P s mo -> live mo <= LBUDGET.
Proof.
  intros [(st & L & BL & LS & _ & INV & SI & HAQ & HK & HL & HN & HP) HB].
  pose proof (live_bound x0 st L BL LS P INV SI HAQ (ps_brk s) mo eq_refl HK HL) as LB.
  unfold ORPH in LB. cbn [x_orph x0] in LB. rewrite <- (R63X_eq X BL HP) in LB. unfold live, PGSZ in *. lia.
Qed.

Lemma QI_perm X Y P s mo : Permutation X Y -> QI X P s mo -> QI Y P s mo.
Proof.
  intros HXY [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB]. split.
  - exists st, L, BL, LS. repeat (split; [assumption|]). etransitivity; [| exact HP]. apply Permutation_map. apply Permutation_sym. exact HXY.
  - rewrite <- (zsum_map_perm _ _ _ HXY) || idtac. unfold R63X in *. rewrite (zsum_map_perm _ _ _ (Permutation_sym HXY)). exact HB.
Qed.

Lemma QI_fds X P s mo mo' : QI X P s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> QI X P s mo'.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hvm Hmi Hh. split; [| exact HB].
  exists st, L, BL, LS. repeat (split; [assumption|]). split; [| split; [| split; [| exact HP]]].
  - destruct HK; constructor; try (rewrite Hvm); auto.
  - unfold LI in *. rewrite Hvm. exact HL.
  - apply (LN_frame L L mo); try (rewrite Hvm); auto.
Qed.

Lemma QI_minv X P s mo : QI X P s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(st & L & BL & LS & _ & _ & _ & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.

Lemma QI_after_node X P s mo n rsp mo' evs :
  QI X P s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> QI X P s mo'.
Proof.
  intros HQ Hst Hvm. destruct (QI_minv _ _ _ _ HQ) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply QI_fds; eauto.
Qed.

Lemma QI_other X P s s' mo : QI X P s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> QI X P s' mo.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hm Hb. split; [| exact HB].
  exists st, L, BL, LS. rewrite Hm, Hb. repeat (split; [assumption|]). exact HP.
Qed.
Lemma QI_set_so X P s mo v : QI X P s mo -> QI X P (set_so_ps v s) mo.
Proof. intros H. eapply QI_other; [exact H| reflexivity| reflexivity]. Qed.
Lemma QI_set_fa X P s mo v : QI X P s mo -> QI X P (set_fa_ps v s) mo.
Proof. intros H. eapply QI_other; [exact H| reflexivity| reflexivity]. Qed.

Lemma zsum_map_le' {A} (f g : A -> Z) l : (forall x, In x l -> f x <= g x) -> zsum (map f l) <= zsum (map g l).
Proof. apply zsum_map_le. Qed.

Lemma CAP_mono P P' c : (forall c, P c <= P' c) -> CAP P c <= CAP P' c.
Proof.
  intros HP. unfold CAP, HOSTSTD.
  assert (zsum (map (fun c' => if bighost c' =? c then (CAP0 P c' + 32) / cmax c' else 0) guests)
          <= zsum (map (fun c' => if bighost c' =? c then (CAP0 P' c' + 32) / cmax c' else 0) guests)); [| assert (C0 : CAP0 P c <= CAP0 P' c) by (unfold CAP0; specialize (HP c); lia); lia].
  apply zsum_map_le. intros c' Hc'. destruct (bighost c' =? c); [| lia].
  assert (G : 0 <= c' < 48) by (unfold guests in Hc'; cbn in Hc'; lia).
  pose proof (tab_basic_ok c' G) as (_ & CM & _). apply Z.div_le_mono; [lia|]. assert (C0 : CAP0 P c' <= CAP0 P' c') by (unfold CAP0; specialize (HP c'); lia). lia.
Qed.
Lemma NCAP_mono P P' : (forall c, P c <= P' c) -> NCAP P <= NCAP P'.
Proof.
  intros HP. unfold NCAP, NG.
  assert (zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes) <= zsum (map (fun c => (CAP P' c + 32) / cmax c + 160) classes)); [| specialize (HP 63); lia].
  apply zsum_map_le. intros c Hc. apply In_classes in Hc. pose proof (tab_basic_ok c Hc) as (_ & CM & _).
  pose proof (CAP_mono P P' c HP). apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
Qed.
Lemma AQ_monoP st BL P P' : (forall c, P c <= P' c) -> PQOK P' -> AQ st BL P -> AQ st BL P'.
Proof.
  intros HP PQ A. destruct A as [A1 A2 A3 A4 A5 A6]. constructor.
  - intros c Hc. specialize (A1 c Hc). specialize (HP c). lia.
  - intros c Hc. pose proof (CAP_mono P P' c HP). specialize (A2 c Hc). lia.
  - specialize (HP 63). lia.
  - pose proof (NCAP_mono P P' HP). lia.
  - intros c. specialize (A5 c). specialize (HP c). lia.
  - exact PQ.
Qed.
Lemma QI_monoP X P P' s mo : (forall c, P c <= P' c) -> PQOK P' -> PHI P' + R63X X <= LBUDGET -> QI X P s mo -> QI X P' s mo.
Proof.
  intros HP PQ HB [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HPm) _]. split; [| exact HB].
  exists st, L, BL, LS. repeat (split; [assumption|]). split; [exact (AQ_monoP st BL P P' HP PQ HAQ)|]. auto.
Qed.

Lemma QI_nodup X P s mo : QI X P s mo -> List.NoDup (map (fun xb => fst (fst xb)) X).
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) _].
  pose proof (is_nodup _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))) as ND.
  assert (ND' : List.NoDup (map bslot BL)) by (apply NoDup_ListNoDup; exact ND).
  assert (E1 : map (fun xb : bptr * Z => fst (fst xb)) X = map fst (map xs X)) by (rewrite map_map; reflexivity).
  assert (E2 : map bslot BL = map fst (map bs BL)) by (rewrite map_map; reflexivity).
  rewrite E1. rewrite E2 in ND'. eapply Permutation_NoDup; [apply Permutation_map; apply Permutation_sym; exact HP| exact ND'].
Qed.


Lemma SINV_ctrl X st st1 BL : ctrl_eq st st1 -> SINV X st BL -> SINV X st1 BL.
Proof.
  intros CE S.
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (NC : ncarved st1 = ncarved st) by (unfold ncarved; rewrite (ce_metas _ _ CE); reflexivity).
  assert (AP : apages st1 = apages st).
  { unfold apages, regions_l, frontier. rewrite (ce_regions _ _ CE), (ce_ctx _ _ CE). reflexivity. }
  assert (SCL : forall s, slotcls st1 s = slotcls st s) by (intros s; unfold slotcls, cls; rewrite (ce_slots _ _ CE); destruct (s_slots st !! s) as [[? ?]|]; [rewrite MR1|]; reflexivity).
  assert (STD : forall x, stdg st1 x = stdg st x) by (intros x; unfold stdg, cls; rewrite !MR1; reflexivity).
  destruct S as [qb_cls qb_mis qg_map qg_std qg_small qg_63 qg_host qm_leak qm_pages qm_brk qm_len qm_dist qm_shift].
  constructor; rewrite ?(ce_slots _ _ CE), ?(ce_groups _ _ CE), ?(ce_metas _ _ CE), ?(ce_regions _ _ CE), ?(ce_ctx _ _ CE), ?NC, ?AP; auto.
  - intros k Hk. destruct (qb_cls k Hk) as (m0 & i0 & H0 & H1 & H2). exists m0, i0. rewrite !MR1. auto.
  - intros c'. etransitivity; [| apply (qb_mis c')]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros A1 A2. exact (qg_map _ _ _ Hg A1 A2).
  - intros b m' ai Hg. rewrite STD, !MR1. intros SG. destruct (qg_std _ _ _ Hg SG) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p' & i' & Hs' & E'). exists p', i'. rewrite (MR1 p'). auto.
  - intros c' Hc'. replace (nsc st1 c') with (nsc st c'); [apply qg_small; exact Hc'|].
    unfold nsc, gmetas, groups_l, cls. rewrite (ce_groups _ _ CE). apply zsum_map_ext. intros mb _. rewrite STD, MR1. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros C63. exact (qg_63 _ _ _ Hg C63).
  - intros b m' ai p' i' Hg. rewrite !MR1. intros Z0 Hs'. exact (qg_host _ _ _ _ _ Hg Z0 Hs').
Qed.

Lemma bl_remove_perm k BL : In k BL -> List.NoDup (map bslot BL) ->
  Permutation (map bs BL) (bs k :: map bs (bl_remove (bslot k) BL)).
Proof.
  induction BL as [|k' BL IH]; intros Hin ND; [destruct Hin|]. cbn [map bl_remove].
  inversion ND as [|x l NI ND']; subst.
  destruct (aptr_eqb_spec (bslot k') (bslot k)) as [E|NE].
  - destruct Hin as [->|Hin]; [apply Permutation_refl|].
    exfalso. apply NI. rewrite E. apply in_map_iff. exists k. auto.
  - destruct Hin as [->|Hin]; [congruence|]. cbn [map]. etransitivity; [apply perm_skip; apply IH; assumption| apply perm_swap].
Qed.

Lemma INVL_nodup_slots X st L BL LS : INVL X st L BL LS -> List.NoDup (map bslot BL).
Proof. intros INV. apply NoDup_ListNoDup. exact (is_nodup _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))))). Qed.

Definition GT : PState -> Model -> Prop := fun _ _ => True.
Lemma frame_ok_GT : frame_ok GT.
Proof. intros s s' mo mo' _ _ _ _. exact I. Qed.

Section RAWQ.
Hypothesis MQ : malloc_core_fq_stmt.


Lemma free_simQ st L BL LS P c off n (o : unit) ans o' st' :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> In ((c, off), n) BL ->
  follow (prun pans0 pupd0 o (free st (Some (aadd c (UNIT * off))))) ans = Some (o', st') ->
  SINV x0 st' (bl_remove c BL) /\ AQ st' (bl_remove c BL) P.
Proof using . ltac2:(PinC.pin_clear []).
  intros INV SI HAQ Hk Hf.
  pose proof (free_fq st L BL LS P c off n (PHI P + R63 BL) INV SI HAQ Hk ltac:(unfold PGSZ; lia)) as FQ.
  pose proof (ftree_prun pans0 pupd0 pans0_range _ L _ o (@fqtree_ftree _ _ _ _ _ FQ)) as PT.
  destruct (ptree_follow_lafter _ L _ ans PT Hf) as [_ (LS' & _ & S' & A')]. split; assumption.
Qed.

Theorem raw_free_L X P p n :
  mspecL LBUDGET (QI ((p, n) :: X) P) (raw_free p) (fun _ => QI X P).
Proof using . ltac2:(PinC.pin_clear []).
  unfold raw_free.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB]].
  assert (Hin : In (fst p, n) (map bs BL)) by (eapply Permutation_in; [exact HP| left; reflexivity]).
  apply in_map_iff in Hin as ([[c off] n'] & Ebs & Hk). unfold bs in Ebs. cbn in Ebs.
  assert (Ec : c = fst p) by congruence. assert (En : n' = n) by congruence. subst n'.
  rewrite R63X_cons in HB. pose proof (bigb_nonneg n) as BBn.
  pose proof (R63X_eq _ _ HP) as R63E. rewrite R63X_cons in R63E.
  assert (QT : qtree LBUDGET L (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True)).
  { rewrite <- E, <- Ec.
    eapply (qtree_of_full pans0 pupd0 pans0_range (RR := FREL)).
    - exact (free_fq st L BL LS P c off n LBUDGET INV SI HAQ Hk ltac:(unfold PGSZ; lia)).
    - exact (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)).
    - intros; exact I. }
  eapply mspecL_bind.
  { replace (s_atop (ps_m s1)) with (ld_atop L) by (rewrite <- E, s_atop_strip; exact (proj1 (proj2 (ir_resv _ _ _ (proj1 INV))))).
    eapply mspecL_pre; [apply (membedL LBUDGET (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True) GT L s1 frame_ok_GT QT ltac:(unfold LBUDGET; lia))|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|].
    split; [| exact I]. exact (QI_GB st L BL LS P ((p, n) :: X) INV SI HAQ HP ltac:(rewrite R63X_cons; lia)). }
  intros stc'. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & _ & Hm & Hfa & Hso).
  apply mspecL_upd'. intros s mo [-> ->].
  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2).
  rewrite <- E, <- Ec in Hf, HL2.
  pose proof (strel_follow (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)) ans) as SF.
  rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (free st (Some (aadd c (UNIT * off))))) ans) as [[o' st']|] eqn:FF; [| destruct SF].
  unfold FREL in SF. cbn in SF.
  destruct (free_sim pans0 pupd0 pans0_range st L BL LS c off n tt ans o' st' INV Hk FF) as (_ & _ & LIVE' & LS' & INV').
  destruct (free_simQ st L BL LS P c off n tt ans o' st' INV SI HAQ Hk FF) as [SI' HAQ'].
  rewrite HL2 in INV'.
  split; [| lia].
  exists st', L', (bl_remove c BL), LS'. cbn [ps_m ps_brk set_m].
  split; [exact SF|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
  split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
  pose proof (bl_remove_perm ((c, off), n) BL Hk (INVL_nodup_slots _ _ _ _ _ INV)) as BP. cbn [bs bslot bsize fst snd] in BP.
  apply (Permutation_cons_inv (l:=map xs X) (a:=bs ((c, off), n))). etransitivity; [| exact BP]. etransitivity; [| exact HP]. cbn [map xs fst snd]. unfold bs. cbn [bslot bsize fst snd]. rewrite Ec. apply Permutation_refl.
Qed.


Definition mallocK (n : Z) (x : mstate * option (aptr * Z)) : M (mstate * optr) :=
  let '(st1, r) := x in
  match r with
  | None => ret (st1, @None aptr)
  | Some (g, idx) => enframe_full st1 g idx n (c_mmap_counter (ctx st1)) (fun st2 p => ret (havoc p n st2, Some p))
  end.

Lemma malloc_unfold st n : malloc st n = sbind (malloc_core full_lay (set_tick (N.succ (s_tick st)) st) n) (mallocK n).
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Lemma ctrl_eq_set_tick st t : ctrl_eq st (set_tick t st).
Proof using . ltac2:(PinC.pin_clear []). constructor; reflexivity. Qed.

Lemma malloc_fbnd8 st L BL LS P n B :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
  PHI P + R63 BL + bigb n <= B + 3 * PGSZ -> fbnd8 B L (malloc st n).
Proof using MQ. ltac2:(PinC.pin_clear [@MQ]).
  intros INV SI HAQ Hn HNR HR HB. rewrite malloc_unfold.
  set (st0 := set_tick (N.succ (s_tick st)) st).
  assert (INV0 : INVL x0 st0 L BL LS) by (apply INVL_set_tick; [cbn; lia| exact INV]).
  assert (TF0' : TF0 st0) by (apply TF0_tick_new; [exact (TKS_of _ _ _ _ _ INV)| cbn; lia]).
  assert (SI0 : SINV x0 st0 BL) by (apply (SINV_ctrl x0 st st0); [apply ctrl_eq_set_tick| exact SI]).
  assert (HAQ0 : AQ st0 BL P) by (apply (AQ_ctrl st st0); [apply ctrl_eq_set_tick| exact HAQ]).
  eapply fbnd8_bind; [exact (MQ st0 L BL LS P n B INV0 TF0' SI0 HAQ0 Hn HNR HR HB)|].
  intros L1 [st1 [[g idx]|]] _; cbn [mallocK].
  - apply fbnd8_enframe_full. intros st' p. exact I.
  - exact I.
Qed.

Lemma malloc_simQ st L BL LS P n B (o : unit) ans o' st' r :
  INVL x0 st L BL LS -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
  PHI P + R63 BL + bigb n <= B + 3 * PGSZ ->
  follow (prun pans0 pupd0 o (malloc st n)) ans = Some (o', (st', r)) ->
  let t := cmalloc (strip st) n in
  let L' := lafter L t ans in
  exists rc, follow t ans = Some (strip st', rc) /\
    match r, rc with
    | None, None => (exists LS', INVL x0 st' L' BL LS') /\ SINV x0 st' BL /\ AQ st' BL P
    | Some pf, Some c => exists off LS', pf = aadd c (UNIT * off)
                         /\ INVL x0 st' L' (((c, off), n) :: BL) LS' /\ SINV x0 st' (((c, off), n) :: BL) /\ AQ st' (((c, off), n) :: BL) P
    | _, _ => False
    end.
Proof using MQ. ltac2:(PinC.pin_clear [@MQ]).
  intros INV SI HAQ Hn HNR HR HB Hf. cbn zeta.
  set (st0 := set_tick (N.succ (s_tick st)) st).
  assert (INV0 : INVL x0 st0 L BL LS) by (apply INVL_set_tick; [cbn; lia| exact INV]).
  assert (TF0' : TF0 st0) by (apply TF0_tick_new; [exact (TKS_of _ _ _ _ _ INV)| cbn; lia]).
  assert (SI0 : SINV x0 st0 BL) by (apply (SINV_ctrl x0 st st0); [apply ctrl_eq_set_tick| exact SI]).
  assert (HAQ0 : AQ st0 BL P) by (apply (AQ_ctrl st st0); [apply ctrl_eq_set_tick| exact HAQ]).
  assert (E1 : steq (prun pans0 pupd0 o (malloc st n)) (sbind (prun pans0 pupd0 o (malloc_core full_lay st0 n)) (fun x => prun pans0 pupd0 (fst x) (mallocK n (snd x))))).
  { unfold malloc, prun. apply eruns_sbind. }
  rewrite (steq_follow ans E1) in Hf. rewrite follow_sbind in Hf.
  destruct (followk (prun pans0 pupd0 o (malloc_core full_lay st0 n)) ans) as [[[o1 [st1 rg]] rest]|] eqn:FK; [| discriminate].
  pose proof (ftree_prun pans0 pupd0 pans0_range (malloc_core full_lay st0 n) L _ o (malloc_core_ft st0 L BL LS n INV0 TF0' Hn)) as PTC.
  pose proof (ptree_followk _ L _ ans PTC FK) as CP. cbn [snd fst] in CP.
  pose proof (ftree_prun pans0 pupd0 pans0_range (malloc_core full_lay st0 n) L _ o (@fqtree_ftree _ _ _ _ _ (MQ st0 L BL LS P n B INV0 TF0' SI0 HAQ0 Hn HNR HR HB))) as PTQ.
  pose proof (ptree_followk _ L _ ans PTQ FK) as CQ. unfold CORE_POSTQ in CQ. cbn [snd fst] in CQ.
  set (L1 := lafter L (prun pans0 pupd0 o (malloc_core full_lay st0 n)) ans) in *.
  destruct CP as (LIVE1 & GP1 & CP).
  pose proof (malloc_core_ctrl pans0 pupd0 n o st0 (strip st) ltac:(unfold st0; rewrite strip_set_tick; reflexivity)) as RELC.
  destruct (strel_followk RELC ans FK) as ([cst1 rg'] & FK2 & [CR1 CR2]). cbn in CR1, CR2. subst rg'.
  assert (FT : follow (cmalloc (strip st) n) ans
               = Some (strip cst1, match rg with Some (g, idx) => Some (slot_of cst1 g idx) | None => None end)).
  { unfold cmalloc. rewrite follow_sbind, FK2. reflexivity. }
  assert (LT : lafter L (cmalloc (strip st) n) ans = L1).
  { unfold cmalloc. rewrite (lafter_sbind _ _ L ans FK2). cbn [lafter]. unfold L1. symmetry. apply (strel_lafter RELC). }
  rewrite LT.
  assert (SS1 : strip cst1 = strip st1) by (rewrite <- CR1; apply strip_strip).
  destruct rg as [[g idx]|].
  - destruct CP as (LS1 & bg & Hg & Hidx & INV1 & FIT & TF1 & RES32).
    set (c0 := (fst bg, sstart (MR st1 g) idx)) in *.
    specialize (CQ bg). fold c0 in CQ.
    assert (Ec0 : slot_of cst1 g idx = c0).
    { rewrite <- CR1, slot_of_strip. unfold slot_of. exact (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV1))) _ _ idx Hg). }
    rewrite Ec0 in FT.
    pose proof (enframe_ft (xpend x0 (Some c0)) st1 L1 BL LS1 g bg idx n INV1 Hg Hidx eq_refl Hn FIT TF1 RES32 (c_mmap_counter (ctx st1))
      (fun _ res => exists off, snd res = Some (aadd c0 (UNIT * off))
                      /\ INVL x0 (fst res) L1 (((c0, off), n) :: BL) LS1 /\ strip (fst res) = strip st1 /\ ctrl_eq st1 (fst res))) as EF.
    cbn [fst snd] in EF.
    specialize (EF ltac:(intros off st2 Ho Hf2 INV2 CE TK; exists off; split; [reflexivity|]; split; [exact INV2|];
                         split; [destruct CE as [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10]; unfold strip; rewrite C1, C2, C3, C4, C5, C6, C7, C8, C9, C10; reflexivity| exact CE])).
    pose proof (ftree_prun pans0 pupd0 pans0_range _ L1 _ o1 EF) as PTE.
    cbn [mallocK fst snd] in Hf.
    destruct (ptree_follow_lafter _ L1 _ rest PTE Hf) as [_ (off & Er & INV2 & SS2 & CE2)]. cbn [fst snd] in Er, INV2, SS2, CE2. subst r.
    exists (Some c0). split; [rewrite FT, SS1, SS2; reflexivity|].
    exists off, LS1. split; [reflexivity|]. split; [exact INV2|].
    destruct (CQ off Hg) as [S1 A1].
    split; [exact (SINV_ctrl x0 st1 st' _ CE2 S1)| exact (AQ_ctrl st1 st' _ P CE2 A1)].
  - destruct CP as (LS1 & INV1). cbn [mallocK fst snd] in Hf. rewrite prun_ret in Hf. cbn [follow] in Hf. inversion Hf. subst o' st' r.
    exists None. split; [rewrite FT, SS1; reflexivity|].
    split; [exists LS1; exact INV1|]. exact CQ.
Qed.

Theorem raw_malloc_L X P n : 0 <= n ->
  mspecL LBUDGET (fun s mo => QI X P s mo /\ ROOMX X P n /\ n <= NREQ /\ PHI P + R63X X + bigb n <= LBUDGET) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => QI ((p, n) :: X) P s mo /\ n < 2 ^ 63
                        | None => QI X P s mo
                        end).
Proof using MQ. ltac2:(PinC.pin_clear [@MQ]).
  intros Hn. unfold raw_malloc.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> ([(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB0] & HRX & HNR & HB)].
  pose proof (R63X_eq _ _ HP) as R63E. pose proof (ROOMX_eq X BL P n HP HRX) as HR.
  assert (HBB : PHI P + R63 BL + bigb n <= LBUDGET + 3 * PGSZ) by (unfold PGSZ; lia).
  assert (QT : qtree LBUDGET L (cmalloc (ps_m s1) n) (fun _ _ => True)).
  { rewrite <- E.
    eapply (qtree_of_full8 pans0 pupd0 pans0_range (RR := MREL)).
    - exact (malloc_INVL st L BL LS n INV Hn).
    - exact (malloc_fbnd8 st L BL LS P n LBUDGET INV SI HAQ Hn HNR HR HBB).
    - exact (malloc_control pans0 pupd0 pans0_range st n tt).
    - intros; exact I. }
  eapply mspecL_bind.
  { replace (s_atop (ps_m s1)) with (ld_atop L) by (rewrite <- E, s_atop_strip; exact (proj1 (proj2 (ir_resv _ _ _ (proj1 INV))))).
    eapply mspecL_pre; [apply (membedL LBUDGET (cmalloc (ps_m s1) n) (fun _ _ => True) GT L s1 frame_ok_GT QT ltac:(unfold LBUDGET; lia))|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|].
    split; [| exact I]. exact (QI_GB st L BL LS P X INV SI HAQ HP HB0). }
  intros [stc' rc]. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & _ & Hm & Hfa & Hso).
  eapply mspecL_seq with (R := fun s mo => s = set_m stc' s2 /\ mo = mo2).
  { apply mspecL_upd'. intros s mo [-> ->]. auto. }
  intros _. apply mspecL_ret. intros s mo [-> ->].
  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2). rewrite <- E in Hf, HL2.
  pose proof (strel_follow (malloc_control pans0 pupd0 pans0_range st n tt) ans) as SF. rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (malloc st n)) ans) as [[o' [st' rf]]|] eqn:FF; [| destruct SF].
  destruct (malloc_simQ st L BL LS P n LBUDGET tt ans o' st' rf INV SI HAQ Hn HNR HR HBB FF) as (rc2 & Hf2 & RES).
  rewrite Hf in Hf2. assert (Est : stc' = strip st') by congruence. assert (Erc : rc = rc2) by congruence. subst rc2.
  rewrite HL2 in RES.
  destruct rf as [pf|]; destruct rc as [c|]; try (exfalso; exact RES).
  - destruct RES as (off & LS' & Epf & INV' & SI' & HAQ'). split.
    + split; [| rewrite R63X_cons; lia].
      exists st', L', (((c, off), n) :: BL), LS'. cbn [ps_m ps_brk set_m].
      split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
      split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
      cbn [map xs bs fst snd]. unfold bs at 1. cbn [bslot bsize fst snd]. apply perm_skip. exact HP.
    + destruct (size_overflows n) eqn:Eov.
      * exfalso. rewrite (cmalloc_overflow _ _ Eov) in CP. inversion CP.
      * unfold size_overflows in Eov. apply Z.leb_gt in Eov. lia.
  - destruct RES as (INV' & SI' & HAQ'). split; [| lia].
    destruct INV' as [LS' INV'].
    exists st', L', BL, LS'. cbn [ps_m ps_brk set_m].
    split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
    split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'| exact HP].
Qed.
End RAWQ.
End LB_Raw.

Module LB_Init.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Image.
Import STree Malloc MallocCtrl KInv KStep KLink KEv Prog MI_Tree MI_Inv
  MallocngStepsAndInvariant_AllocMeta.MI_Contracts LB_Tables LB_Inv LB_Sum HeapBoundAndBoundSteps_QM.LB_Kernel
  HeapBoundAndBoundSteps_QM.LB_KCount HeapBoundAndBoundSteps_QM.LB_QM HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw Gap.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma zsum_nonneg' l : (forall x, In x l -> 0 <= x) -> 0 <= zsum l.
Proof. induction l as [|a l IH]; intros H; cbn; [lia|]. pose proof (H a (or_introl eq_refl)). specialize (IH ltac:(intros x Hx; apply H; right; exact Hx)). unfold zsum in IH. lia. Qed.

Lemma CAP_lower P c : (forall c, 0 <= P c) -> 0 <= c -> 14 <= CAP P c.
Proof.
  intros HP Hc.
  assert (0 <= HOSTSTD P c).
  { unfold HOSTSTD. apply zsum_nonneg'. intros x Hx. apply in_map_iff in Hx as (c' & <- & Hc').
    assert (G : 0 <= c' < 48) by (unfold guests in Hc'; cbn in Hc'; lia). cbn beta.
    destruct (bighost c' =? c); [| apply Z.le_refl]. pose proof (tab_basic_ok c' G) as (_ & CM & _).
    apply Z.div_pos; [| lia]. unfold CAP0. pose proof (HP c'). destruct (c' <=? 23); lia. }
  unfold CAP, CAP0. pose proof (HP c). destruct (c <=? 23); lia.
Qed.

Lemma NCAP_lower P : (forall c, 0 <= P c) -> 4 <= NCAP P.
Proof.
  intros HP. unfold NCAP, NG.
  assert (0 <= zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes)).
  { apply zsum_nonneg'. intros x Hx. apply in_map_iff in Hx as (c & <- & Hc). apply In_classes in Hc. cbn beta.
    pose proof (tab_basic_ok c Hc) as (_ & CM & _). pose proof (CAP_lower P c HP ltac:(lia)).
    assert (0 <= (CAP P c + 32) / cmax c) by (apply Z.div_pos; lia). lia. }
  pose proof (HP 63). lia.
Qed.

Lemma SINV_minit secret resv atop : SINV x0 (minit secret resv atop) [].
Proof.
  constructor; cbn -[Z.mul Z.add Z.le Z.lt]; try (intros *; intros HH; rewrite lookup_empty in HH; discriminate).
  - intros k [].
  - intros c. unfold MIS, zcount, zlen. cbn. lia.
  - intros c Hc. unfold nsc, gmetas, groups_l. cbn [s_groups minit]. rewrite map_to_list_empty. cbn. lia.
  - unfold apages, ncarved, regions_l. cbn [s_regions s_metas minit]. rewrite !map_to_list_empty. unfold zlen. cbn. lia.
  - intros H. lia.
Qed.

Lemma gcnt_minit secret resv atop c : gcnt (minit secret resv atop) c = 0.
Proof. unfold gcnt. cbn [s_groups minit]. rewrite map_to_list_empty. reflexivity. Qed.

Lemma AQ_minit P secret resv atop : (forall c, 0 <= P c) -> PQOK P -> AQ (minit secret resv atop) [] P.
Proof.
  intros HP PQ. constructor.
  - intros c Hc. unfold LR, zcount, zlen. cbn. apply HP.
  - intros c Hc. rewrite gcnt_minit. pose proof (CAP_lower P c HP ltac:(lia)). lia.
  - unfold n63, zcount, zlen. cbn. apply HP.
  - unfold ncarved. cbn [s_metas minit]. rewrite map_to_list_empty. pose proof (NCAP_lower P HP). unfold zlen. cbn. lia.
  - exact HP.
  - exact PQ.
Qed.

Lemma reserved_top_ge' : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

(* The start model is with_vdso of init_model (TopLevel's mo0), for any vDSO run v. The image bound and mmap_base_min <=
   mbase are premises that KLink's KL_init and LB_KCount's LNstat need. The KL launch proof is KLink's KL_init, as in
   Spec/ProgramModelAndKernelLedger.ModelInv GI_init. *)
Theorem QI_init : forall P segs brk0 mbase sp lim inp atop v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  (forall c, 0 <= P c) -> PQOK P -> PHI P <= LBUDGET ->
  in_channel_reader inp = true ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> mmap_base_min <= bv_unsigned mbase ->
  QI [] P (ps_init (reservedZ segs) atop) (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
Proof.
  intros P segs brk0 mbase sp lim inp atop v Hvb Hpos Hsp Eatop Hceil Hfloor Hresv Hlim HP PQ HPHI Hrdr Hlow Hmb.
  pose proof Hvb as (Hlo & Hhi & Hal).
  split; [| unfold R63X, zsum; cbn; lia].
  pose proof alloc_ceiling_lo_val as Hclo.
  assert (Hat : 0 < atop <= atop_hi) by (unfold atop_hi, sp_window_lo, sp_window_hi, stack_max_size in *; lia).
  exists (minit 0 (reservedZ segs) atop), (led_init (reservedZ segs) atop), [], (fun _ => []).
  split; [reflexivity|]. split; [apply INVL_init; [lia| exact Hat]|]. split; [apply SINV_minit|]. split; [apply AQ_minit; [exact HP| exact PQ]|].
  assert (Evm : m_vmmaps (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp))
                = mkVmMapsFull (init_reserved (segments_reserved segs) mbase sp (in_kernel inp)) [] [] brk0 brk0 lim mbase sp)
    by reflexivity.
  destruct (KL_resv_init segs brk0 mbase sp lim inp Hvb Hlow Hmb (proj1 Hsp)) as (_ & _ & Hlb).
  assert (Hlb' : live_bytes (init_reserved (segments_reserved segs) mbase sp (in_kernel inp))
                 <= live_bytes (segments_reserved segs) + 0x14000) by exact Hlb.
  split; [| split; [| split; [| apply Permutation_refl]]].
  - apply KL_with_vdso.
    exact (KL_init segs brk0 mbase sp lim inp (reservedZ segs) atop _ eq_refl Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr).
  - unfold LI, gm, BB. rewrite Evm. cbn [vm_maps vm_brk vm_start_brk]. cbn. lia.
  - split; [| split].
    + rewrite Evm. unfold kcnt, lcnt. cbn [vm_maps]. cbn. lia.
    + unfold LNstat. rewrite Evm. cbn [vm_start_brk vm_limit vm_reserved vm_mmap_base]. unfold PGSZ in *.
      do 2 (split; [lia|]). split; [lia| exact Hmb].
    + intros b l H. discriminate.
Qed.
End LB_Init.

Module LB_WMalloc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KInv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KLink
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KEv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Tree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Arith
  MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom
  MallocngInvariant_ListsAndTreesAndMExt.MI_Ext
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Ext2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Shadow
  MallocngInvariant_MGeom.MI_Pres1
  MallocngInvariant_MGeom.MI_Pres2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Pres3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Pres4
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_WFree2
  MallocngStepsAndInvariant_AllocMeta.MI_Ledger
  MallocngStepsAndInvariant_AllocMeta.MI_WAMeta
  MallocngStepsAndInvariant_AllocMeta.MI_WAMeta2
  MallocngStepsAndInvariant_AllocMeta.MI_WTry
  MallocngStepsAndInvariant_AllocMeta.MI_WTry2
  MallocngStepsAndInvariant_AllocMeta.MI_WGroup
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Cnt
  MallocngStepsAndInvariant_AllocMeta.MI_TF2
  MallocngStepsAndInvariant_AllocMeta.MI_WCreate2
  MallocngStepsAndInvariant_AllocMeta.MI_WSlot
  MallocngStepsAndInvariant_AllocMeta.MI_WSlot2
  MallocngStepsAndInvariant_AllocMeta.MI_WSlot3
  MallocngStepsAndInvariant_AllocMeta.MI_WMalloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MI_Bits
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Tables
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Inv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Sum
  HeapBoundAndBoundSteps_QM.LB_Kernel
  HeapBoundAndBoundSteps_QM.LB_KCount
  HeapBoundAndBoundSteps_QM.LB_Embed
  HeapBoundAndBoundSteps_QM.LB_Bound
  HeapBoundAndBoundSteps_QM.LB_Count
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_WNtf
  HeapBoundAndBoundSteps_QM.LB_XferF
  HeapBoundAndBoundSteps_QM.LB_Tree
  HeapBoundAndBoundSteps_QM.LB_QM
  HeapBoundAndBoundSteps_QM.LB_WAMeta
  HeapBoundAndBoundSteps_QM.LB_WTry
  HeapBoundAndBoundSteps_QM.LB_Cnt
  HeapBoundAndBoundSteps_QM.LB_AG
  HeapBoundAndBoundSteps_QM.LB_StmtA
  HeapBoundAndBoundSteps_QM.LB_WFree
  HeapBoundAndBoundSteps_QM.LB_WSlot.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma MIS_le_LS st BL c : MIS st BL c <= LS st BL c.
Proof.
  unfold MIS, LS. induction BL as [|k l IH]; [unfold zcount, zlen; cbn; lia|].
  rewrite !zcount_cons. destruct (slotcls st (bslot k)) as [c'|]; [| lia]. destruct (c' =? c); cbn [andb]; [destruct (size_to_class (bsize k) =? c - 1); lia| lia].
Qed.

Lemma SG_add_block st BL c off n m i :
  SG st BL -> s_slots st !! c = Some (m, i) -> m_sizeclass (MR st m) < 48 -> 0 <= n < MMAP_THRESHOLD ->
  (size_to_class n = m_sizeclass (MR st m) \/ (size_to_class n = m_sizeclass (MR st m) - 1 /\ MIS st BL (m_sizeclass (MR st m)) <= 12)) ->
  SG st (((c, off), n) :: BL).
Proof.
  intros S Hs Hsc Hn CLS. destruct S as [S1 S2 S3 S4 S5 S6 S7]. constructor; auto.
  - intros k [<-|Hk]; [| exact (S1 k Hk)]. exists m, i. cbn [bslot bsize fst snd]. split; [exact Hs|].
    split; [intros _; split; [lia| destruct CLS as [E|[E _]]; [left; exact E| right; exact E]]| intros E63; exfalso; lia].
  - intros c'. unfold MIS. rewrite zcount_cons. fold (MIS st BL c'). cbn [bslot bsize fst snd]. unfold slotcls at 1. rewrite Hs. unfold cls.
    destruct (Z.eqb_spec (m_sizeclass (MR st m)) c') as [<-|NE]; cbn [andb]; [| pose proof (S2 c'); lia].
    destruct (Z.eqb_spec (size_to_class n) (m_sizeclass (MR st m) - 1)) as [E|NE]; [| pose proof (S2 (m_sizeclass (MR st m))); lia].
    destruct CLS as [E'|[_ M]]; [exfalso; lia| lia].
  - intros b x ai Hb H63. right. exact (S6 b x ai Hb H63).
Qed.

Lemma AQ_add_block st BL P c off n :
  AQ st BL P -> 0 <= n -> ROOM BL P n -> AQ st (((c, off), n) :: BL) P.
Proof.
  intros A Hn [R1 R2]. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c' Hc'. unfold LR. rewrite zcount_cons. fold (LR BL c'). cbn [bsize snd]. unfold isbig. cbn [bsize snd].
    destruct (Z.leb_spec MMAP_THRESHOLD n) as [GE|LT]; cbn [negb andb]; [exact (A1 c' Hc')|].
    destruct (Z.eqb_spec (size_to_class n) c') as [<-|NE]; [specialize (R1 LT); lia| exact (A1 c' Hc')].
  - unfold n63. rewrite zcount_cons. fold (n63 BL). unfold isbig. cbn [bsize snd].
    destruct (Z.leb_spec MMAP_THRESHOLD n) as [GE|LT]; [specialize (R2 GE); lia| exact A3].
Qed.

Lemma R63_cons c off n BL : R63 (((c, off), n) :: BL) = bigb n + R63 BL.
Proof. unfold R63, bigb, isbig. cbn [map bsize snd]. rewrite zsum_cons. reflexivity. Qed.

Lemma bigb_small n : n < MMAP_THRESHOLD -> bigb n = 0.
Proof. intros H. unfold bigb. replace (MMAP_THRESHOLD <=? n) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity. Qed.

Lemma bigb_big n : MMAP_THRESHOLD <= n -> bigb n = round_up_pg (n + IB + UNIT).
Proof. intros H. unfold bigb. replace (MMAP_THRESHOLD <=? n) with true by (symmetry; apply Z.leb_le; exact H). reflexivity. Qed.

Lemma mmap_len_rup l : mmap_len l = round_up_pg l.
Proof. unfold mmap_len. symmetry. apply round_up_pg_eq. Qed.


Lemma small_class X st L BL LS n : INVL X st L BL LS -> 0 <= n < MMAP_THRESHOLD ->
  let sc0 := size_to_class n in
  let sc := match active st sc0 with
            | Some _ => sc0
            | None =>
              if (4 <=? sc0) && (sc0 <? 32) && negb (sc0 =? 6) && Z.even sc0 && (usage st sc0 =? 0) then
                let usage1 := usage st (Z.lor sc0 1) in
                let usage1 := match active st (Z.lor sc0 1) with
                              | None => usage1 + 3
                              | Some _ => let ar := get_meta_rec st (default (0%N,-1) (active st (Z.lor sc0 1))) in
                                          if (m_avail ar =? 0) && (m_freed ar =? 0) then usage1 + 3 else usage1
                              end in
                if usage1 <=? 12 then Z.lor sc0 1 else sc0
              else sc0
            end in
  0 <= sc < 48 /\ n + IB <= UNIT * size_class sc /\ (size_to_class n = sc \/ (size_to_class n = sc - 1 /\ gcnt st sc <= 12)).
Proof.
  intros INV Hn. pose proof (size_to_class_ok n ltac:(lia)) as [SC FIT]. cbn zeta.
  set (sc0 := size_to_class n) in *.
  destruct (active st sc0); [auto|].
  destruct ((4 <=? sc0) && (sc0 <? 32) && negb (sc0 =? 6) && Z.even sc0 && (usage st sc0 =? 0)) eqn:E; [| auto].
  apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E EV]. apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  rewrite (lor1_even sc0 ltac:(lia) EV).
  assert (U : usage st (sc0 + 1) = gcnt st (sc0 + 1)) by exact (ia_usage _ (proj1 (proj2 INV)) (sc0 + 1) ltac:(lia)).
  match goal with |- context [if ?c then sc0 + 1 else sc0] => destruct c eqn:LE end; [| auto].
  apply Z.leb_le in LE.
  pose proof (size_class_lt sc0 (sc0 + 1) ltac:(lia) ltac:(lia) ltac:(lia)).
  split; [lia|]. split; [unfold UNIT in *; lia|]. right. split; [lia|].
  rewrite <- U. destruct (active st (sc0 + 1)); [| lia]. destruct (_ && _); lia.
Qed.

Lemma size_to_class_ne62 m : size_to_class m <> 62.
Proof.
  unfold size_to_class.
  set (n' := Z.shiftr (m + IB - 1) 4). destruct (Z.ltb_spec n' 10) as [LT|GE]; [lia|].
  set (i := (28 - clz32 (n' + 1)) * 4 + 8).
  assert (S61 : forall k, 48 <= k -> size_class k = 0).
  { intros k Hk. unfold size_class. rewrite nth_overflow; [reflexivity|]. cbn. lia. }
  destruct (size_class (i + 1) <? n' + 1) eqn:E1.
  - destruct (size_class (i + 2) <? n' + 1) eqn:E2; [lia|]. intros E. replace (i + 2) with 62 in E2 by lia.
    rewrite (S61 62 ltac:(lia)) in E2. apply Z.ltb_ge in E2. lia.
  - destruct (size_class i <? n' + 1) eqn:E2; lia.
Qed.


Section C63Q.
Variables (st3 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Variables (g : aptr) (rid : N) (r : region) (needed n off : Z).
Let X := mkX [g] [] None (Some rid) None.
Let p : aptr := (rid, 0).
Let X' := mkX [] [] (Some (rid, 16)) None None.
Hypothesis INV : INVL X st3 L BL LS.
Hypothesis Hr : s_regions st3 !! rid = Some r.
Hypothesis Kr : r_kind r = RKGroup.
Hypothesis Lr : r_len r = needed.
Hypothesis NS : s_shadow st3 !! rid = None.
Hypothesis Hn : 0 < needed < 2 ^ 63.
Hypothesis TF : TF0 st3.
Hypothesis En : needed = n + IB + UNIT.
Hypothesis Hbig : MMAP_THRESHOLD <= n.
Hypothesis SG3 : SG st3 BL.
Hypothesis Q3 : QM X st3 0.
Hypothesis A3 : AQ st3 BL P.
Hypothesis R63room : n63 BL + 1 <= P 63.
Let ml := (needed + 4095) / 4096.
Let st4 := upd_meta g (F63 rid ml) st3.
Let st5 := put_group p (Some g) (group_active_idx st4 p) (hdr_havoc p st4).
Let st6 := add_slots g p (get_stride (get_meta_rec st5 g)) 1 st5.
Let mr' := mkMeta None None (Some p) 0 0 0 1 63 ml.
Let k0 : blk := (((rid, 16), off), n).

Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma q63_metas : s_metas st6 = <[g := mr']> (s_metas st3).
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @st6; @st4; @ml; @mr'; @p]).
  change (s_metas st6) with (s_metas st4). unfold st4. rewrite s_metas_upd_meta. fold (MR st3 g).
  rewrite (c63_MRg st3 L BL LS g rid INV). unfold ml, mr', p. rewrite (c63_F rid needed Hn). reflexivity.
Qed.

Lemma q63_groups : s_groups st6 = <[p := mkGhdr (Some g) 0]> (s_groups st3).
Proof using st3 L BL LS g rid needed INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @st6;
  @st5; @st4]).
  change (s_groups st6) with (s_groups st5). unfold st5, put_group. cbn [s_groups Malloc.set_groups].
  unfold group_active_idx, get_group. change (s_groups st4) with (s_groups st3). rewrite (c63_nogroup st3 L BL LS g rid INV). reflexivity.
Qed.

Lemma q63_rec5 : get_meta_rec st5 g = mr'.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @st5; @st6]). unfold get_meta_rec. change (s_metas st5) with (s_metas st6). rewrite q63_metas, lookup_insert_eq.
  reflexivity. Qed.

Lemma q63_slots : s_slots st6 = <[(rid, 16) := (g, 0)]> (s_slots st3).
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @st6; @p; @mr']).
  unfold st6, add_slots. rewrite q63_rec5. cbn [Z.iter Pos.iter snd s_slots set_slots].
  replace (aadd p (UNIT + get_stride mr' * 0)) with (rid, 16); [reflexivity|].
  unfold aadd, p. cbn [fst snd]. f_equal. unfold UNIT. lia.
Qed.

Lemma q63_MR x : x <> g -> MR st6 x = MR st3 x.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn]).
  intros NE. unfold MR, get_meta_rec. rewrite q63_metas, lookup_insert_ne by congruence. reflexivity. Qed.

Lemma q63_MRg : MR st6 g = mr'.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn]).
  unfold MR, get_meta_rec. rewrite q63_metas, lookup_insert_eq. reflexivity. Qed.

Lemma q63_old x : (exists b, hosts st3 b x) -> x <> g /\ MR st6 x = MR st3 x.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @IM]).
  intros [b Hb]. assert (NE : x <> g).
  { intros ->. pose proof (hosts_mem _ _ _ IM _ _ Hb) as MM. rewrite (c63_MRg st3 L BL LS g rid INV) in MM. cbn in MM. discriminate. }
  split; [exact NE| exact (q63_MR x NE)].
Qed.

Lemma q63_nogroup_rid b : fst b = rid -> s_groups st3 !! b = None.
Proof using st3 L BL LS g rid INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @INV]). intros Hb. destruct
  (ir_orph _ _ _ (proj1 INV) rid eq_refl) as (r0 & _ & _ & NG). exact (NG b Hb). Qed.

Lemma q63_noslot : s_slots st3 !! (rid, 16) = None.
Proof using st3 L BL LS g rid INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @INV; @IS; @IM]).
  destruct (s_slots st3 !! (rid, 16)) as [[x i]|] eqn:E; [| reflexivity]. exfalso.
  destruct (is_valid _ _ _ IS _ _ _ E) as ([b Hb] & Hi & Es).
  rewrite (slot_start'_eq _ _ _ IM x b i Hb) in Es. assert (Eb : fst b = rid) by (inversion Es; reflexivity).
  destruct Hb as [ai Hb]. rewrite (q63_nogroup_rid b Eb) in Hb. discriminate.
Qed.

Lemma q63_slots_old s v : s_slots st3 !! s = Some v -> s_slots st6 !! s = Some v.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn]).
  intros Hs. rewrite q63_slots, lookup_insert_ne; [exact Hs|]. intros <-. rewrite q63_noslot in Hs. discriminate. Qed.

Lemma q63_slotcls_old s : s_slots st3 !! s <> None -> slotcls st6 s = slotcls st3 s.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @IS]).
  intros Hs. destruct (s_slots st3 !! s) as [[x i]|] eqn:E; [| congruence]. unfold slotcls. rewrite (q63_slots_old _ _ E), E.
  destruct (is_valid _ _ _ IS _ _ _ E) as ([b Hb] & _). destruct (q63_old x (ex_intro _ b Hb)) as [_ MRx]. unfold cls. rewrite MRx. reflexivity.
Qed.

Lemma q63_gmetas : Permutation (gmetas st6) ((g, p) :: gmetas st3).
Proof using st3 L BL LS g rid needed INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @p]).
  unfold gmetas, groups_l. rewrite q63_groups.
  etransitivity; [apply Permutation_flat_map; apply mtl_insert; exact (q63_nogroup_rid p eq_refl)|]. cbn. apply Permutation_refl.
Qed.

Lemma q63_gmetas_hosts x b : In (x, b) (gmetas st3) -> exists b', hosts st3 b' x.
Proof using st3. ltac2:(PinC.pin_clear [@st3]). intros H. apply gmetas_in in H as [aix Hb]. exists b, aix. exact Hb.
  Qed.

Lemma q63_sum (F F' : aptr * aptr -> Z) :
  (forall x b, In (x, b) (gmetas st3) -> F' (x, b) = F (x, b)) ->
  zsum (map F' (gmetas st6)) = F' (g, p) + zsum (map F (gmetas st3)).
Proof using st3 L BL LS g rid needed INV. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV]).
  intros HF. rewrite (zsum_map_perm _ _ _ q63_gmetas). cbn [map]. rewrite zsum_cons. f_equal. apply zsum_map_ext. intros [x b] Hin. apply HF. exact Hin.
Qed.

Lemma q63_gcnt c : c <> 63 -> gcnt st6 c = gcnt st3 c.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @mr']).
  intros NE. rewrite !gcnt_gmetas. rewrite (q63_sum (fun mb => if m_sizeclass (MR st3 (fst mb)) =? c then cnt_of (MR st3 (fst mb)) else 0)).
  - cbn [fst]. rewrite q63_MRg. unfold mr'. cbn [m_sizeclass]. replace (63 =? c) with false by (symmetry; apply Z.eqb_neq; lia). lia.
  - intros x b Hin. cbn [fst]. destruct (q63_old x (q63_gmetas_hosts x b Hin)) as [_ E]. rewrite E. reflexivity.
Qed.

Lemma q63_stdg_g : stdg st6 g = false.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @mr'; @ml; @p]).
  unfold stdg, cls. rewrite q63_MRg. cbn [m_sizeclass]. unfold mr', ml, p. rewrite (c63_stride rid needed Hn).
  pose proof (c63_ml needed Hn) as [M _]. replace (_ =? S_ 63) with false; [apply andb_false_r|].
  symmetry. apply Z.eqb_neq. unfold S_. change (size_class 63) with 0. unfold UNIT. lia.
Qed.

Lemma q63_stdg_old x : (exists b, hosts st3 b x) -> stdg st6 x = stdg st3 x.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn]).
  intros Hx. destruct (q63_old x Hx) as [_ E]. unfold stdg, cls. rewrite E. reflexivity. Qed.

Lemma q63_nsc c : 0 <= c < 48 -> nsc st6 c = nsc st3 c.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @mr']).
  intros Hc. unfold nsc. rewrite (q63_sum (fun mb => if (cls st3 (fst mb) =? c) && negb (stdg st3 (fst mb)) then cnt_of (MR st3 (fst mb)) else 0)).
  - cbn [fst]. unfold cls at 1. rewrite q63_MRg. unfold mr'. cbn [m_sizeclass]. replace (63 =? c) with false by (symmetry; apply Z.eqb_neq; lia). cbn. reflexivity.
  - intros x b Hin. cbn [fst]. pose proof (q63_gmetas_hosts x b Hin) as Hx. rewrite (q63_stdg_old x Hx). destruct (q63_old x Hx) as [_ E]. unfold cls. rewrite E. reflexivity.
Qed.

Lemma q63_ncarved : ncarved st6 = ncarved st3.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @IM; @mr']).
  unfold ncarved. rewrite q63_metas.
  pose proof (proj1 (im_idle _ _ _ IM g ltac:(left; reflexivity))) as Hg.
  change (zlen (map_to_list (<[g:=mr']> (s_metas st3))) = zlen (map_to_list (s_metas st3))).
  unfold zlen. rewrite (Permutation_length (mtl_insert_old (s_metas st3) g mr' _ Hg)), (Permutation_length (mtl_delete (s_metas st3) g _ Hg)). reflexivity.
Qed.

Lemma q63_MIS c : MIS st6 BL c = MIS st3 BL c.
Proof using st3 L BL LS g rid needed INV Hn. ltac2:(PinC.pin_clear [@st3; @L; @BL; @LS; @g; @rid; @needed; @INV; @Hn;
  @IS]).
  unfold MIS. apply zcount_ext. intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). rewrite (q63_slotcls_old (bslot k)); [reflexivity| rewrite Hs; discriminate].
Qed.

Theorem c63_quant : SG st6 (k0 :: BL) /\ QM x0 st6 0 /\ AQ st6 (k0 :: BL) P /\ BLF st3 st6 BL.
Proof using st3 L BL LS P g rid needed n off INV Hn En Hbig SG3 Q3 A3 R63room. ltac2:(PinC.pin_clear [@st3; @L; @BL;
  @LS; @P; @g; @rid; @needed; @n; @off; @INV; @Hn; @En; @Hbig; @SG3; @Q3; @A3; @R63room; @st6; @p; @IS; @k0; @mr'; @ml;
  @IG]).
  pose proof (c63_ml needed Hn) as [M RU].
  assert (GRP' : forall b x aix, s_groups st6 !! b = Some (mkGhdr (Some x) aix) -> (x = g /\ b = p) \/ (x <> g /\ s_groups st3 !! b = Some (mkGhdr (Some x) aix) /\ MR st6 x = MR st3 x)).
  { intros b x aix Hb. rewrite q63_groups in Hb. destruct (aptr_eq_dec b p) as [->|NE].
    - rewrite lookup_insert_eq in Hb. inversion Hb. left. auto.
    - rewrite lookup_insert_ne in Hb by congruence. right. destruct (q63_old x (ex_intro _ b (ex_intro _ aix Hb))) as [NEx MRx]. auto. }
  assert (BF : BLF st3 st6 BL).
  { intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). apply q63_slotcls_old. rewrite Hs. discriminate. }
  split; [| split; [| split; [| exact BF]]].
  - destruct SG3 as [S1 S2 S3 S4 S5 S6 S7]. constructor.
    + intros k [<-|Hk].
      * exists g, 0. unfold k0. cbn [bslot bsize fst snd]. rewrite q63_slots, lookup_insert_eq, q63_MRg. unfold mr'. cbn [m_sizeclass m_maplen].
        split; [reflexivity|]. split; [intros; exfalso; lia|]. intros _. split; [exact Hbig|]. unfold ml in *. rewrite RU, En. reflexivity.
      * destruct (S1 k Hk) as (x & i & Hs & C1 & C2). exists x, i. split; [exact (q63_slots_old _ _ Hs)|].
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & _). destruct (q63_old x (ex_intro _ b Hb)) as [_ MRx]. rewrite MRx. auto.
    + intros c. unfold MIS. rewrite zcount_cons. fold (MIS st6 BL c). rewrite q63_MIS. unfold k0. cbn [bslot bsize fst snd].
      unfold slotcls. rewrite q63_slots, lookup_insert_eq. unfold cls. rewrite q63_MRg. unfold mr'. cbn [m_sizeclass].
      pose proof (S2 c). pose proof (size_to_class_ne62 n).
      destruct (Z.eqb_spec 63 c) as [<-|NE]; cbn [andb]; [| lia]. replace (size_to_class n =? 63 - 1) with false by (symmetry; apply Z.eqb_neq; lia). lia.
    + intros b x aix Hb Hc Hml. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)]; [rewrite q63_MRg in Hc; unfold mr' in Hc; cbn in Hc; lia|].
      rewrite MRx in *. exact (S3 _ _ _ Hb0 Hc Hml).
    + intros b x aix Hb SD. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)]; [rewrite q63_stdg_g in SD; discriminate|].
      rewrite (q63_stdg_old x (ex_intro _ b (ex_intro _ aix Hb0))) in SD. rewrite MRx. destruct (S4 _ _ _ Hb0 SD) as (Q1 & Q2 & Q3').
      split; [exact Q1|]. split; [| exact Q3']. intros Z0. destruct (Q2 Z0) as (g0 & i0 & Hs & Eg). exists g0, i0. split; [exact (q63_slots_old _ _ Hs)|].
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (q63_old g0 (ex_intro _ bg Hbg)) as [_ MRg0]. rewrite MRg0. exact Eg.
    + intros c Hc. rewrite (q63_nsc c Hc). exact (S5 c Hc).
    + intros b x aix Hb H63. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * left. rewrite q63_MRg. unfold k0, slot_start', mr'. cbn -[Z.add Z.mul]. unfold p. cbn [fst snd]. f_equal. rewrite (c63_stride rid needed Hn) || idtac. unfold UNIT. lia.
      * right. rewrite MRx in *. exact (S6 _ _ _ Hb0 H63).
    + intros b x aix g0 i Hb Z0 Hs'. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)]; [rewrite q63_MRg in Z0; unfold mr' in Z0; cbn in Z0; unfold ml in Z0; lia|].
      rewrite MRx in Z0. destruct (g_nest _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb0) Z0) as (g1 & i1 & Hs & _).
      rewrite (q63_slots_old _ _ Hs) in Hs'. assert (g1 = g0 /\ i1 = i) as [-> ->] by (split; congruence).
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (q63_old g0 (ex_intro _ bg Hbg)) as [_ MRg0]. rewrite MRg0. exact (S7 _ _ _ _ _ Hb0 Z0 Hs).
  -
    assert (RG' : s_regions st6 = s_regions st3) by reflexivity.
    assert (CX' : s_ctx st6 = s_ctx st3) by reflexivity.
    assert (AP' : apages st6 = apages st3) by (apply apages_ext; [exact RG'| rewrite CX'; reflexivity]).
    destruct Q3 as [Q1 Q2 Q3' Q4 Q5 Q6]. constructor; rewrite ?RG', ?q63_ncarved, ?AP', ?CX'; auto.
    intros x mr Hx Z0. rewrite q63_metas in Hx. destruct (aptr_eq_dec x g) as [->|NE].
    + rewrite lookup_insert_eq in Hx. inversion Hx. subst mr. cbn in Z0. discriminate.
    + rewrite lookup_insert_ne in Hx by congruence. destruct (Q1 x mr Hx Z0) as [N0|I0]; [left; exact N0|]. cbn in I0. destruct I0 as [I0|[]]. congruence.
  - destruct A3 as [A1 A2 A3' A4 A5]. constructor; auto.
    + intros c Hc. unfold LR. rewrite zcount_cons. fold (LR BL c). unfold isbig, k0. cbn [bsize snd]. replace (MMAP_THRESHOLD <=? n) with true by (symmetry; apply Z.leb_le; exact Hbig). cbn. exact (A1 c Hc).
    + intros c Hc. rewrite (q63_gcnt c ltac:(lia)). exact (A2 c Hc).
    + unfold n63. rewrite zcount_cons. fold (n63 BL). unfold isbig, k0. cbn [bsize snd]. replace (MMAP_THRESHOLD <=? n) with true by (symmetry; apply Z.leb_le; exact Hbig). lia.
    + rewrite q63_ncarved. exact A4.
Qed.
End C63Q.


Section COREQ.
Variables (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z) (n B : Z).
Hypothesis INV : INVL x0 st L BL LS.
Hypothesis TF : TF0 st.
Hypothesis SI : SINV x0 st BL.
Hypothesis HAQ : AQ st BL P.
Hypothesis Hn : 0 <= n.
Hypothesis HR : ROOM BL P n.
Hypothesis HB : PHI P + R63 BL + bigb n <= B + 3 * PGSZ.
Hypothesis HNR : n <= NREQ.

Lemma small_leaf st1 L1 LS1 g bg idx sc X1 :
  INVL X1 st1 L1 BL LS1 -> x_idle X1 = [] -> hosts st1 bg g -> 0 <= idx <= m_last_idx (MR st1 g) ->
  m_sizeclass (MR st1 g) = sc -> 0 <= sc < 48 ->
  (size_to_class n = sc \/ (size_to_class n = sc - 1 /\ gcnt st sc <= 12)) ->
  SINV X1 st1 BL -> AQ st1 BL P -> BLF st st1 BL -> n < MMAP_THRESHOLD ->
  CORE_POSTQ n BL P L1 (st1, Some (g, idx)).
Proof using st L BL LS P n INV Hn HR. ltac2:(PinC.pin_clear [@st; @L; @BL; @LS; @P; @n; @INV; @Hn; @HR; @off; @g]).
  intros INV1 HX Hh Hidx SCg Hsc CLS SI1 A1 BF Hlt. unfold CORE_POSTQ. cbn [fst snd]. intros bg' off Hh'.
  pose proof (hosts_inj _ _ _ (proj1 (proj2 (proj2 INV1))) _ _ _ Hh' Hh) as ->.
  pose proof (is_total _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV1)))))) bg g idx Hh Hidx) as T.
  rewrite (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV1))) g bg idx Hh) in T.
  split.
  - apply (SINV_X X1 x0); [rewrite HX; reflexivity|]. apply SINV_split in SI1 as [G1 Q1]. apply SINV_split. split; [| exact Q1].
    apply (SG_add_block st1 BL _ off n g idx G1 T ltac:(lia) ltac:(lia)). rewrite SCg.
    destruct CLS as [E|[E G12]]; [left; exact E| right]. split; [exact E|].
    rewrite (BLF_MIS st st1 BL sc BF). pose proof (MIS_le_LS st BL sc). pose proof (LS_le_gcnt x0 st L BL LS INV sc). lia.
  - exact (AQ_add_block st1 BL P _ off n A1 Hn HR).
Qed.


Lemma malloc_small_fq : n < MMAP_THRESHOLD ->
  fqtree B L (malloc_small_ctrl full_lay st n (fun st1 r => ret (st1, r)) (ret (st, @None (aptr * Z)))) (CORE_POSTQ n BL P).
Proof using st L BL LS P n B INV TF SI HAQ Hn HR HB. ltac2:(PinC.pin_clear [@st; @L; @BL; @LS; @P; @n; @B; @INV; @TF;
  @SI; @HAQ; @Hn; @HR; @HB; @g; @r; @Hr]).
  intros Hlt. pose proof (small_class x0 st L BL LS n INV ltac:(lia)) as SCF. cbn zeta in SCF.
  pose proof HB as HB0. rewrite (bigb_small n Hlt), Z.add_0_r in HB0.
  pose proof (SINV_QPOST P [] BL st x0 eq_refl SI HAQ) as QP.
  unfold malloc_small_ctrl.
  set (sc0 := size_to_class n) in *.
  set (sc := match active st sc0 with Some _ => sc0 | None => _ end) in *.
  clearbody sc. destruct SCF as (SC' & FIT' & CLS).
  assert (SLOT : fqtree B L (alloc_slot full_lay FUEL st sc n (fun st1 idx =>
             if idx <? 0 then ret (st1, None)
             else match active st1 sc with
                  | Some gp => ret (st1, Some (gp, idx))
                  | None => SVis (EUndef UBadPtr) (fun _ => ret (st, @None (aptr * Z)))
                  end) (ret (st, None))) (CORE_POSTQ n BL P)).
  { apply (alloc_slot_fq (mstate * option (aptr * Z)) P B (CORE_POSTQ n BL P) FUEL sc [] st L BL LS n); try assumption.
    - unfold FUEL. cbn. lia.
    - apply NoDup_nil_2.
    - pose proof (rank_range sc). unfold zlen. cbn. lia.
    - intros st1 idx L1 LS1 (ACT & LIVE & GP1 & RES) QP1 GC1 BF1.
      destruct RES as [(-> & INV1 & TF1)|(g & bg & ai & Hidx & HA1 & Hg & SCg & FIT1 & STR1 & INV1 & TF1)].
      + change (-1 <? 0) with true. cbn iota. apply fqtree_ret. unfold CORE_POSTQ. cbn [fst snd].
        exact (QPOST_SINV P [] BL st1 x0 eq_refl QP1).
      + replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite HA1. apply fqtree_ret.
        destruct (QPOST_SINV P [] BL st1 (xpend (X_as []) (Some (fst bg, sstart (MR st1 g) idx))) eq_refl QP1) as [SI1 A1].
        apply (small_leaf st1 L1 LS1 g bg idx sc _ INV1 eq_refl (ex_intro _ ai Hg) Hidx SCg SC' CLS SI1 A1 BF1 Hlt). }
  destruct (active st sc) as [gp|] eqn:HA; [| exact SLOT].
  destruct (Z.eqb_spec (m_avail (get_meta_rec st gp)) 0) as [AZ|ANZ].
  { rewrite AZ. change (lowbit 0) with 0. cbn [negb Z.eqb]. exact SLOT. }
  destruct (hd_facts x0 st L BL LS sc gp INV HA) as (_ & Esc & bm & ai & Hbm).
  pose proof (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ _ Hbm) as GO.
  pose proof (proj1 (g_masks _ _ _ _ _ _ GO)) as A0. fold (MR st gp) in ANZ |- *.
  destruct (lowbit_idiom (m_avail (MR st gp)) ltac:(lia)) as (k & Hk & LB & CTZ & TB & _).
  assert (LNZ : (lowbit (m_avail (MR st gp)) =? 0) = false) by (apply Z.eqb_neq; rewrite LB; pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk); lia).
  rewrite LNZ. cbn [negb]. apply fqtree_ret.
  pose proof (ta_fin_ok x0 st L BL LS gp bm ai INV eq_refl eq_refl Hbm ltac:(rewrite Esc; exact (hd_head x0 st L BL LS sc gp INV HA)) ANZ) as (INV1 & Hidx & _ & _ & STR).
  set (st1 := upd_meta gp (m_set_avail (m_avail (MR st gp) - lowbit (m_avail (MR st gp)))) st) in *.
  assert (MRg : m_last_idx (MR st1 gp) = m_last_idx (MR st gp) /\ m_sizeclass (MR st1 gp) = m_sizeclass (MR st gp)).
  { unfold st1, MR. rewrite get_meta_rec_upd_same. destruct (get_meta_rec st gp); cbn; split; reflexivity. }
  destruct MRg as [ML MSC].
  assert (F01 : FFR st st1).
  { unfold st1. apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO)| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr]. }
  destruct (SINVx_xfer x0 (xpend x0 (Some (fst bm, sstart (MR st gp) (ctz32 (lowbit (m_avail (MR st gp))))))) st st1 L L BL LS LS P None INV INV1 eq_refl F01 HAQ (SINV_SINVx _ _ _ SI) ltac:(intros; discriminate)) as (SI1 & A1 & _).
  apply (small_leaf st1 L LS gp bm _ sc _ INV1 eq_refl); try assumption.
  - apply (proj2 (hosts_ext st st1 eq_refl bm gp)). exists ai. exact Hbm.
  - rewrite ML. exact Hidx.
  - rewrite MSC. exact Esc.
  - exact (BLF_ffr _ st st1 L BL LS INV1 F01).
Qed.

Lemma malloc_big_fq : MMAP_THRESHOLD <= n -> size_overflows n = false ->
  fqtree B L
    (SVis (EMmap 0 (n + IB + UNIT) PROT_RW (MAP_PRIVATE + MAP_ANON)) (fun r =>
      if negb (mmap_answer_ok (s_atop st) (live_ranges st) (n + IB + UNIT) r) then bad_answer (ret (st, @None (aptr * Z))) else
      if is_err r then ret (st, None) else
      let '(st1, rid) := new_region RKGroup r (n + IB + UNIT) st in
      let st2 := step_seq st1 in
      alloc_meta st2 (fun st3 go =>
        match go with
        | None => SVis (EMunmap r (n + IB + UNIT)) (fun ru => if munmap_answer_ok ru then ret (drop_region rid st3, @None (aptr * Z)) else bad_answer (ret (st, @None (aptr * Z))))
        | Some g =>
          let st4 := upd_meta g (fun mr => m_set_freed 0 (m_set_avail 0 (m_set_maplen ((n + IB + UNIT + 4095) / 4096)
                       (m_set_sizeclass 63 (m_set_freeable 1 (m_set_last_idx 0 (m_set_mem (Some (rid, 0)) mr))))))) st3 in
          let st5 := put_group (rid, 0) (Some g) (group_active_idx st4 (rid, 0)) (lh_hdr full_lay st4 (rid, 0)) in
          let st6 := add_slots g (rid, 0) (get_stride (get_meta_rec st5 g)) 1 st5 in
          let st7 := upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) st6 in
          ret (st7, Some (g, 0))
        end) (ret (st, @None (aptr * Z)))))
    (CORE_POSTQ n BL P).
Proof using st L BL LS P n B INV TF SI HAQ HR HB HNR. ltac2:(PinC.pin_clear [@st; @L; @BL; @LS; @P; @n; @B; @INV; @TF;
  @SI; @HAQ; @HR; @HB; @HNR; @Hbig; @needed; @IM; @IG; @IS; @rid; @st3; @g; @st6; @off; @SG3; @Q3]).
  intros Hbig Hov. unfold size_overflows in Hov. apply Z.leb_gt in Hov.
  set (needed := n + IB + UNIT).
  assert (HN : 131072 <= needed < 2 ^ 63 - 4000) by (unfold needed, IB, UNIT, MMAP_THRESHOLD in *; lia).
  pose proof HB as HB0. rewrite (bigb_big n Hbig) in HB0. fold needed in HB0.
  pose proof (round_up_pg_spec needed) as [[RU1 RU2] _].
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (SINV_QPOST P [] BL st x0 eq_refl SI HAQ) as QP. destruct QP as (SGst & Qst & Ast).
  assert (HQB : QB L (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) B).
  { intros _. split.
    - rewrite mmap_len_rup. unfold RMAX. unfold NREQ in HNR. unfold needed, IB, UNIT in RU2 |- *. lia.
    - pose proof (aq_pq _ _ _ HAQ) as [PQ1 PQ2].
      pose proof (ledger_count x0 st L BL LS P INV SI HAQ eq_refl ltac:(lia)) as LC.
      unfold NMAX. unfold zlen in LC. lia. }
  apply fqtree_vis; [reflexivity| reflexivity| | exact HQB| | |].
  - cbn. left. split; [exact (brk_quiet_of _ _ _ IR)|]. split; [reflexivity|]. split; [reflexivity|]. split; [right; reflexivity|].
    unfold LEN_MAX. clear -HN. lia.
  -
    intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [negb] in Ha.
    change (event_post L (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L) L else KInv.set_groups ((a, needed) :: ld_groups L) L else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    pose proof (state_bytes_B x0 st L BL LS P (B - round_up_pg needed) INV eq_refl eq_refl SI HAQ ltac:(lia)) as SB.
    destruct (is_err a); [lia|]. rewrite gm_add_group, BB_set_groups, mmap_len_rup. lia.
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn iota in Ha.
    change (event_post L (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L) L else KInv.set_groups ((a, needed) :: ld_groups L) L else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    rewrite (mmap_answer_ok_eq _ _ _ IR) in Ha. rewrite Ha. cbn [negb].
    destruct (is_err a) eqn:ER.
    + apply fqtree_ret. unfold CORE_POSTQ. cbn [fst snd]. split; [exact SI| exact HAQ].
    + destruct (new_region RKGroup a needed st) as [st1 rid] eqn:EN.
      assert (Erid : rid = s_next_rid st) by (unfold new_region in EN; inversion EN; reflexivity).
      assert (Est1 : st1 = fst (new_region RKGroup a needed st)) by (rewrite EN; reflexivity).
      pose proof (INVL_new_group_region x0 st L BL LS a needed INV eq_refl Ha ER ltac:(unfold LEN_MAX; clear -HN; lia)) as INV1.
      rewrite <- Est1, <- Erid in INV1.
      set (L1 := KInv.set_groups ((a, needed) :: ld_groups L) L) in *.
      assert (Hr1 : s_regions st1 !! rid = Some (mkRegion RKGroup a needed)) by (rewrite Est1, ng_lookup, Erid, N.eqb_refl; reflexivity).
      assert (FR : s_regions st !! rid = None) by (rewrite Erid; exact (nm_fresh _ _ _ _ _ INV)).
      assert (NS1 : s_shadow st1 !! rid = None).
      { rewrite Est1, Erid. change (s_shadow (fst (new_region RKGroup a needed st))) with (s_shadow st). exact (shadow_next_rid_none _ _ _ _ _ INV). }
      assert (TF1 : TF0 (step_seq st1)).
      { destruct (step_seq_fields st1) as (A' & B' & _). apply (TF0_ctrl st1); [exact A'| exact B'|]. apply (TF0_ctrl st); [rewrite Est1; reflexivity| rewrite Est1; reflexivity| exact TF]. }
      pose proof (INVL_step_seq _ _ _ _ _ INV1) as INV2.
      destruct (step_seq_fields st1) as (SS1 & SS2 & SS3 & SS4 & SS5 & _).
      pose proof (QPOST_new_group_region P [] BL st x0 L LS a needed INV (conj SGst (conj Qst Ast))) as QP1. rewrite <- Est1 in QP1.
      pose proof (QPOST_qsame P [] BL st1 (step_seq st1) _ L1 LS INV1 (qsame_step_seq st1) QP1) as (SG2 & Q2 & A2).
      set (st2 := step_seq st1) in *.
      assert (GB2 : group_bytes st2 = group_bytes st + round_up_pg needed).
      { rewrite (group_bytes_ext st1 st2 SS4). rewrite !group_bytes_msum, Est1. unfold new_region. cbn [fst s_regions set_next_rid set_regions].
        rewrite <- Erid. rewrite (msum_regions_insert_fresh gbF st rid _ FR). unfold gbF at 1. cbn. lia. }
      pose proof (proj2 (SINV_split (xorph x0 (Some rid)) st2 BL) (conj SG2 (QM_X (X_as []) (xorph x0 (Some rid)) st2 0 eq_refl Q2))) as SI2.
      pose proof (ledger_count (xorph x0 (Some rid)) st2 L1 BL LS P INV2 SI2 A2 eq_refl ltac:(pose proof (aq_pq _ _ _ A2) as [PQ1 _]; lia)) as LC2.
      pose proof (aq_pq _ _ _ A2) as [_ PQ2'].
      eapply (alloc_meta_fq (mstate * option (aptr * Z)) BL P B (CORE_POSTQ n BL P) _ _ (xorph x0 (Some rid)) st2 L1 LS INV2 SG2 A2);
        [ | | lia| | | exact INV2| apply amf_refl| apply lf_refl| | reflexivity| reflexivity].
      *
        intros HFH. pose proof (ncarved_le_groups (xorph x0 (Some rid)) st2 L1 BL LS INV2 0 (QM_X (X_as []) (xorph x0 (Some rid)) st2 0 eq_refl Q2) HFH eq_refl) as NC.
        pose proof (ngroups_le (xorph x0 (Some rid)) st2 L1 BL LS P INV2 SG2 A2) as NG0. cbn [x_idle xorph x0] in NC. unfold zlen in NC. cbn [length] in NC. change (Z.of_nat 0) with 0 in NC. unfold NCAP. lia.
      *
        rewrite GB2. pose proof (group_bytes_B x0 st L BL LS P (B - round_up_pg needed) INV eq_refl eq_refl SI HAQ ltac:(lia)). lia.
      *
        intros st3 L3 LS3 INV3 AF LF SI3 A3' GC3 GEO3. cbn beta iota.
        assert (Hr3 : s_regions st3 !! rid = Some (mkRegion RKGroup a needed)) by (apply (amf_regions _ _ AF); [rewrite SS4; exact Hr1| reflexivity]).
        pose proof (proj1 INV3) as IR3.
        assert (GPOS : forall g, In g (ld_groups L3) -> 0 <= snd g).
        { intros g Hg. apply (Permutation_in _ (ir_groups _ _ _ IR3)) in Hg. apply in_map_iff in Hg as ([q rq] & <- & Hin). cbn.
          apply filter_In in Hin as [Hin _]. apply mtl_in in Hin. pose proof (ir_shape _ _ _ IR3 _ _ Hin) as (_ & _ & L0 & _). lia. }
        apply fqtree_vis; [reflexivity| reflexivity| | exact I| | |].
        -- cbn. split; [exact (brk_quiet_of _ _ _ IR3)|]. exists needed. rewrite (lf_groups _ _ LF). split; [left; reflexivity| left; reflexivity].
        -- intros z Hz. etransitivity; [apply lbytes_event_post_munmap; exact GPOS|].
           pose proof (ledger_bound _ st3 L3 BL LS3 INV3) as LB3. pose proof (regions_bound _ st3 L3 BL LS3 P INV3 SI3 A3' eq_refl) as RB3.
           unfold ORPH in RB3. cbn [x_orph xorph x0] in RB3. rewrite Hr3 in RB3. cbn [r_len] in RB3. lia.
        -- intros ru Hru. cbn [answer_ok] in Hru. rewrite Hru. apply fqtree_ret. unfold CORE_POSTQ. cbn [fst snd].
           destruct (SINV_drop_orph _ st3 L3 BL LS3 P rid _ INV3 Hr3 eq_refl SI3 A3') as [S'' A'']. split; [exact (SINV_X (xorph x0 (Some rid)) x0 _ _ eq_refl S'')| exact A''].
        -- intros ru Hru. cbn [answer_ok] in Hru. rewrite Hru. exact I.
      *
        intros st3 L3 LS3 g INV3 NIg AF LF SI3 A3' NC3 GC3 GEO3. cbn beta iota zeta.
        change (lh_hdr full_lay) with (fun s b => hdr_havoc b s). cbn beta.
        assert (Hr3 : s_regions st3 !! rid = Some (mkRegion RKGroup a needed)) by (apply (amf_regions _ _ AF); [rewrite SS4; exact Hr1| reflexivity]).
        assert (NS3 : s_shadow st3 !! rid = None) by (rewrite (amf_shadow _ _ AF), SS1; exact NS1).
        assert (TF3 : TF0 st3) by (apply (TF0_ctrl st2); [exact (amf_shadow _ _ AF)| exact (amf_tick _ _ AF)| exact TF1]).
        cbn [xidle xorph x_idle x_zomb x_pend x_orph x_fresh x0] in INV3, SI3.
        destruct (create63_ok st3 L3 BL LS3 g rid (mkRegion RKGroup a needed) needed INV3 Hr3 eq_refl eq_refl NS3 ltac:(lia) TF3)
          as (INV6 & TF6 & MR6 & GR6 & CTX6 & TK6 & RG6 & STR6 & RU6).
        match goal with |- fqtree _ _ (ret (upd_ctx ?f ?s6, _)) _ => set (st6 := s6) in * end.
        apply fqtree_ret. unfold CORE_POSTQ. cbn [fst snd]. intros bg off Hh.
        pose proof (INVL_mmap_counter _ _ _ _ _ INV6) as INV7.
        set (st7 := upd_ctx _ st6) in *.
        assert (Hh6 : hosts st6 bg g) by exact Hh.
        pose proof (hosts_inj _ _ _ (proj1 (proj2 (proj2 INV6))) _ _ _ Hh6 (ex_intro _ 0 GR6)) as ->.
        assert (MR7 : MR st7 g = MR st6 g) by reflexivity. rewrite MR7, MR6.
        replace (sstart (mkMeta None None (Some (rid, 0)) 0 0 0 1 63 ((needed + 4095) / 4096)) 0) with 16 by (unfold sstart, gbase; cbn -[Z.mul Z.add get_stride]; unfold UNIT; lia).
        change (fst (rid, 0)) with rid.
        apply SINV_split in SI3 as [SG3 Q3].
        destruct (c63_quant st3 L3 BL LS3 P g rid needed n off INV3 ltac:(lia) eq_refl Hbig SG3 Q3 A3' ltac:(exact (proj2 HR Hbig)))
          as (SG6 & Q6 & A6 & _).
        fold st6 in SG6, Q6, A6.
        assert (SV6 : forall s x i, s_slots st6 !! s = Some (x, i) -> exists b, hosts st6 b x).
        { intros s x i Hs. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV6)))))) _ _ _ Hs)). }
        split.
        -- apply SINV_split. split.
           ++ apply (SG_frame st6 st7 _ eq_refl eq_refl ltac:(intros; reflexivity) SV6 SG6).
           ++ destruct Q6 as [Q1' Q2' Q3' Q4' Q5' Q6']. constructor; auto.
        -- apply (AQ_frame st6 st7 _ P eq_refl ltac:(intros; reflexivity)); [| exact A6]. exact (aq_carved _ _ _ A6).
      *
        split; [exact (QM_X (X_as []) (xorph x0 (Some rid)) st2 0 eq_refl Q2)|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn iota in Ha.
    rewrite (mmap_answer_ok_eq _ _ _ IR) in Ha. rewrite Ha. exact I.
Qed.

Theorem malloc_core_fq : fqtree B L (malloc_core full_lay st n) (CORE_POSTQ n BL P).
Proof using st L BL LS P n B INV TF SI HAQ Hn HR HB HNR. ltac2:(PinC.pin_clear [@st; @L; @BL; @LS; @P; @n; @B; @INV;
  @TF; @SI; @HAQ; @Hn; @HR; @HB; @HNR; @Hbig]).
  unfold malloc_core.
  destruct (size_overflows n) eqn:Hov.
  - apply fqtree_ret. unfold CORE_POSTQ. cbn [fst snd]. split; [exact SI| exact HAQ].
  - destruct (Z.leb_spec MMAP_THRESHOLD n) as [Hbig|Hsmall].
    + exact (malloc_big_fq Hbig Hov).
    + exact (malloc_small_fq Hsmall).
Qed.
End COREQ.

Theorem malloc_core_fq_proof : malloc_core_fq_stmt.
Proof. intros st L BL LS P n B INV TF SI HAQ Hn HNR HR HB. exact (malloc_core_fq st L BL LS P n B INV TF SI HAQ Hn HR HB HNR). Qed.

Check (malloc_core_fq_proof : malloc_core_fq_stmt).
End LB_WMalloc.

Module LB_Alloc.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Export LB_Logic LB_Inv HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw LB_Init.
Import Prog LB_WMalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition raw_malloc_LQ := raw_malloc_L malloc_core_fq_proof.
Definition raw_free_LQ := raw_free_L.

Check (raw_malloc_LQ : forall X P n, 0 <= n ->
  mspecL LBUDGET (fun s mo => QI X P s mo /\ ROOMX X P n /\ n <= NREQ /\ PHI P + R63X X + bigb n <= LBUDGET) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => QI ((p, n) :: X) P s mo /\ n < 2 ^ 63
                        | None => QI X P s mo
                        end)).
Check (raw_free_LQ : forall X P p n, mspecL LBUDGET (QI ((p, n) :: X) P) (raw_free p) (fun _ => QI X P)).
End LB_Alloc.

Module LB_PCaps.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import Prelim Malloc MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition stc_lowf (k : Z) : bool := let c := stc_k k in (c =? 0) || (size_class (c - 1) <=? k).
Lemma stc_low_b_true : forallb stc_lowf (zrange 0 8191) = true. Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma size_to_class_low n : 0 <= n < MMAP_THRESHOLD -> 1 <= size_to_class n -> S_ (size_to_class n - 1) - IB < n.
Proof.
  intros Hn Hc. pose proof (size_to_class_ok n Hn) as [R _]. revert Hc. rewrite size_to_class_k in *. rewrite Z.shiftr_div_pow2 in * by lia.
  unfold IB, UNIT, MMAP_THRESHOLD, S_ in *.
  set (k := (n + 4 - 1) / 2 ^ 4) in *.
  assert (Hk : 0 <= k < 8191) by (subst k; change (2 ^ 4) with 16; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hk2 : 16 * k <= n + 3 < 16 * k + 16) by (subst k; change (2 ^ 4) with 16; pose proof (Z.div_mod (n + 4 - 1) 16 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 4 - 1) 16 ltac:(lia)); lia).
  pose proof (forallb_zrange stc_lowf 0 8191 k stc_low_b_true ltac:(lia) ltac:(lia)) as H. unfold stc_lowf in H. cbn zeta in H.
  intros Hc. apply Bool.orb_true_iff in H as [H|H]; [apply Z.eqb_eq in H; lia|]. apply Z.leb_le in H. unfold UNIT. lia.
Qed.

Definition lmin (c : Z) : Z := if c =? 0 then 0 else (S_ (c - 1) - IB) / 4.

Lemma S_mod16 : forall c, 0 <= c < 48 -> S_ c mod 16 = 0.
Proof. intros c Hc. unfold S_, UNIT. rewrite Z.mul_comm. apply Z_mod_mult. Qed.

Lemma kv_class_len : forall len, 0 <= len -> 4 * (len + 1) < MMAP_THRESHOLD ->
  let c := size_to_class (4 * (len + 1)) in 0 <= c < 48 /\ lmin c <= len.
Proof.
  intros len Hlen Hsmall c. pose proof (size_to_class_ok (4 * (len + 1)) ltac:(lia)) as [R _]. fold c in R. split; [exact R|].
  unfold lmin. destruct (Z.eqb_spec c 0) as [E|NE]; [lia|].
  pose proof (size_to_class_low (4 * (len + 1)) ltac:(lia) ltac:(fold c; lia)) as L. fold c in L.
  pose proof (S_mod16 (c - 1) ltac:(lia)) as M. unfold IB in *.
  pose proof (Z.div_mod (S_ (c - 1)) 16 ltac:(lia)) as D. rewrite M, Z.add_0_r in D.
  set (t := S_ (c - 1) / 16) in *. rewrite D. replace (16 * t - 4) with (4 * (4 * t - 1)) by lia.
  rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.

Lemma lmin_pos : forall c, 1 <= c < 48 -> 3 <= lmin c.
Proof.
  intros c Hc. unfold lmin. replace (c =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (proj1 (tab_basic_ok (c - 1) ltac:(lia))). unfold IB. apply Z.div_le_lower_bound; lia.
Qed.


Definition W : Z := 2^24 + 1.
Definition AMBC : Z := 8.
Lemma stc_24 : size_to_class 24 = 1. Proof. reflexivity. Qed.

Definition kvcap (c : Z) : Z := if c =? 0 then 3 * W else W / lmin c.
Definition Pcap (c : Z) : Z :=
  if c =? 63 then W / 32762 + AMBC
  else if (0 <=? c) && (c <? 48) then kvcap c + (if c =? 1 then W else 0) + AMBC
  else 0.

Lemma Pcap_nonneg : forall c, 0 <= Pcap c.
Proof.
  intros c. unfold Pcap, kvcap, AMBC, W.
  destruct (c =? 63). { pose proof (Z.div_pos (2^24+1) 32762 ltac:(lia) ltac:(lia)). lia. }
  destruct (Z.leb_spec 0 c); destruct (Z.ltb_spec c 48); cbn [andb]; try lia.
  destruct (Z.eqb_spec c 0); [destruct (c =? 1); lia|]. pose proof (lmin_pos c ltac:(lia)).
  pose proof (Z.div_pos (2^24+1) (lmin c) ltac:(lia) ltac:(lia)). destruct (c =? 1); lia.
Qed.

Definition RBIG : Z := 3 * (2^26 + 8192) + 5 * W + (24 * 2^24 + 8192).
End LB_PCaps.

Module LB_Hist.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe Malloc KStep
  MI_Inv MI_Cnt PState Prog LB_Tables LB_Inv LB_Sum LB_Logic HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw LB_PCaps.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition bc (n : Z) : Z := if n =? 24 then 1 else n / 4 - 1.
Definition BC (Y : list (bptr * Z)) : Z := zsum (map (fun b => bc (snd b)) Y).
Definition YW (Y : list (bptr * Z)) : Prop := Forall (fun b => snd b = 24 \/ exists l, 0 <= l /\ snd b = 4 * (l + 1)) Y.
Definition N24 (Y : list (bptr * Z)) : Z := zcount (fun b => snd b =? 24) Y.
Definition N4 (Y : list (bptr * Z)) : Z := zcount (fun b => snd b =? 4) Y.

Lemma BC_cons p n Y : BC ((p, n) :: Y) = bc n + BC Y. Proof. reflexivity. Qed.
Lemma BC_app Y1 Y2 : BC (Y1 ++ Y2) = BC Y1 + BC Y2. Proof. unfold BC. rewrite map_app, zsum_app. reflexivity. Qed.
Lemma N24_cons p n Y : N24 ((p, n) :: Y) = (if n =? 24 then 1 else 0) + N24 Y. Proof. unfold N24. rewrite zcount_cons. reflexivity. Qed.
Lemma N4_cons p n Y : N4 ((p, n) :: Y) = (if n =? 4 then 1 else 0) + N4 Y. Proof. unfold N4. rewrite zcount_cons. reflexivity. Qed.
Lemma N24_app Y1 Y2 : N24 (Y1 ++ Y2) = N24 Y1 + N24 Y2. Proof. unfold N24. apply zcount_app. Qed.
Lemma N4_app Y1 Y2 : N4 (Y1 ++ Y2) = N4 Y1 + N4 Y2. Proof. unfold N4. apply zcount_app. Qed.
Lemma LRX_cons p n X c : LRX ((p, n) :: X) c = (if negb (MMAP_THRESHOLD <=? n) && (size_to_class n =? c) then 1 else 0) + LRX X c.
Proof. unfold LRX. rewrite zcount_cons. reflexivity. Qed.
Lemma LRX_app X1 X2 c : LRX (X1 ++ X2) c = LRX X1 c + LRX X2 c. Proof. unfold LRX. apply zcount_app. Qed.
Lemma n63X_cons p n X : n63X ((p, n) :: X) = (if MMAP_THRESHOLD <=? n then 1 else 0) + n63X X.
Proof. unfold n63X. rewrite zcount_cons. reflexivity. Qed.
Lemma n63X_app X1 X2 : n63X (X1 ++ X2) = n63X X1 + n63X X2. Proof. unfold n63X. apply zcount_app. Qed.
Lemma R63X_app X1 X2 : R63X (X1 ++ X2) = R63X X1 + R63X X2. Proof. unfold R63X. rewrite map_app, zsum_app. reflexivity. Qed.
Lemma LRX_nonneg X c : 0 <= LRX X c. Proof. unfold LRX. apply zcount_nonneg. Qed.
Lemma n63X_nonneg X : 0 <= n63X X. Proof. unfold n63X. apply zcount_nonneg. Qed.
Lemma N24_nonneg Y : 0 <= N24 Y. Proof. unfold N24. apply zcount_nonneg. Qed.
Lemma N4_nonneg Y : 0 <= N4 Y. Proof. unfold N4. apply zcount_nonneg. Qed.

Lemma bc_kv l : 0 <= l -> bc (4 * (l + 1)) = (if l =? 5 then 1 else l).
Proof.
  intros Hl. unfold bc. destruct (Z.eqb_spec (4 * (l + 1)) 24); destruct (Z.eqb_spec l 5); lia.
Qed.

Lemma bigb_kv_le l : 0 <= l -> bigb (4 * (l + 1)) <= 5 * (if l =? 5 then 1 else l).
Proof.
  intros Hl. unfold bigb, MMAP_THRESHOLD, IB, UNIT. destruct (Z.leb_spec 131052 (4 * (l + 1))); [|destruct (l =? 5); lia].
  destruct (Z.eqb_spec l 5); [lia|]. rewrite round_up_pg_eq. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (4 * (l + 1) + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (4 * (l + 1) + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). nia.
Qed.

Lemma hist_Y : forall Y, YW Y ->
  0 <= BC Y /\ N24 Y <= BC Y
  /\ LRX Y 0 <= N4 Y + BC Y
  /\ LRX Y 1 <= BC Y
  /\ (forall c, 2 <= c < 48 -> LRX Y c * lmin c <= BC Y)
  /\ n63X Y * 32762 <= BC Y
  /\ R63X Y <= 5 * BC Y.
Proof.
  induction Y as [|[p n] Y IH]; intros HW.
  - unfold BC, N24, N4, LRX, n63X, R63X, zcount, zlen. cbn. splits; intros; lia.
  - apply Forall_cons_iff in HW as [Hn HW]. cbn [snd] in Hn. specialize (IH HW). destruct IH as (I0 & I1 & I2 & I3 & I4 & I5 & I6).
    rewrite BC_cons, N24_cons, N4_cons, !LRX_cons, n63X_cons, R63X_cons.
    destruct Hn as [-> | (l & Hl & ->)].
    + change (bc 24) with 1. change (size_to_class 24) with 1. change (MMAP_THRESHOLD <=? 24) with false.
      change (24 =? 24) with true. change (24 =? 4) with false. change (bigb 24) with 0. change (1 =? 0) with false. change (1 =? 1) with true. cbn [negb andb].
      splits; try lia. intros c Hc. rewrite LRX_cons. change (size_to_class 24) with 1. change (MMAP_THRESHOLD <=? 24) with false. cbn [negb andb].
      replace (1 =? c) with false by (symmetry; apply Z.eqb_neq; lia). specialize (I4 c Hc). lia.
    + rewrite bc_kv by lia. pose proof (bigb_kv_le l Hl) as HB.
      replace (4 * (l + 1) =? 24) with (l =? 5) by (destruct (Z.eqb_spec l 5); destruct (Z.eqb_spec (4*(l+1)) 24); try reflexivity; lia).
      replace (4 * (l + 1) =? 4) with (l =? 0) by (destruct (Z.eqb_spec l 0); destruct (Z.eqb_spec (4*(l+1)) 4); try reflexivity; lia).
      destruct (Z.leb_spec MMAP_THRESHOLD (4 * (l + 1))) as [Hbig|Hsmall]; cbn [negb andb].
      * unfold MMAP_THRESHOLD in Hbig. destruct (Z.eqb_spec l 5); [lia|]. destruct (Z.eqb_spec l 0); [lia|].
        splits; try lia. intros c Hc. rewrite LRX_cons. replace (MMAP_THRESHOLD <=? 4 * (l + 1)) with true by (symmetry; apply Z.leb_le; unfold MMAP_THRESHOLD; lia). cbn [negb andb]. specialize (I4 c Hc). pose proof (lmin_pos c ltac:(lia)). nia.
      * pose proof (kv_class_len l Hl Hsmall) as [Rc Lc]. set (c0 := size_to_class (4 * (l + 1))) in *.
        replace (MMAP_THRESHOLD <=? 4 * (l + 1)) with false in * by (symmetry; apply Z.leb_gt; lia).
        assert (U : 4 * (l + 1) + IB <= UNIT * size_class c0) by (pose proof (size_to_class_ok (4 * (l + 1)) ltac:(lia)) as [_ U]; exact U).
        assert (HBIG : bigb (4 * (l + 1)) = 0). { unfold bigb. replace (MMAP_THRESHOLD <=? 4 * (l + 1)) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
        rewrite HBIG.
        assert (GEN : forall c, 2 <= c < 48 -> LRX ((p, 4 * (l + 1)) :: Y) c * lmin c <= (if l =? 5 then 1 else l) + BC Y).
        { intros c Hc. rewrite LRX_cons. replace (MMAP_THRESHOLD <=? 4 * (l + 1)) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb andb]. fold c0.
          specialize (I4 c Hc). pose proof (lmin_pos c ltac:(lia)). destruct (Z.eqb_spec c0 c) as [<-|NE]; [|destruct (l =? 5); lia].
          destruct (Z.eqb_spec l 5) as [->|N5]; [exfalso; subst c0; change (size_to_class (4 * (5 + 1))) with 1 in Hc; lia| nia]. }
        destruct (Z.eqb_spec l 5) as [E5|N5].
        -- assert (E1 : c0 = 1) by (subst l c0; reflexivity). rewrite E1 in *.
           change (1 =? 0) with false. change (1 =? 1) with true. subst l. change (5 =? 5) with true in *. change (5 =? 0) with false. cbn [negb andb]. splits; try lia. exact GEN.
        -- replace (l =? 5) with false in * by (symmetry; apply Z.eqb_neq; lia).
           destruct (Z.eqb_spec l 0) as [E0|N0].
           ++ assert (Ec : c0 = 0) by (subst l c0; reflexivity). rewrite Ec in *. subst l.
              change (0 =? 0) with true in *. change (0 =? 1) with false. cbn [negb andb]. splits; try lia. exact GEN.
           ++ assert (B1 : (c0 =? 1) = true -> 3 <= l).
              { intros E. apply Z.eqb_eq in E. rewrite E in Lc. change (lmin 1) with 3 in Lc. exact Lc. }
              replace (l =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb]. splits; try lia.
              ** destruct (c0 =? 0); lia.
              ** destruct (c0 =? 1) eqn:E1; [specialize (B1 eq_refl)|]; lia.
              ** exact GEN.
Qed.

Definition AMBZ (Z0 : list (bptr * Z)) : Prop := (length Z0 <= 3)%nat /\ Forall (fun b => 0 <= snd b <= 2^26 + 64) Z0.

Lemma amb_counts : forall Z0, AMBZ Z0 -> (forall c, LRX Z0 c <= 3) /\ n63X Z0 <= 3 /\ R63X Z0 <= 3 * (2^26 + 8192).
Proof.
  intros Z0 [Hl HF]. 
  assert (G : forall Z1, Forall (fun b => 0 <= snd b <= 2^26 + 64) Z1 -> (forall c, LRX Z1 c <= Z.of_nat (length Z1)) /\ n63X Z1 <= Z.of_nat (length Z1) /\ R63X Z1 <= Z.of_nat (length Z1) * (2^26 + 8192)).
  { induction Z1 as [|[p n] Z1 IH]; intros HF1.
    - unfold LRX, n63X, R63X, zcount, zlen. cbn. splits; intros; lia.
    - apply Forall_cons_iff in HF1 as [Hn HF1]. cbn [snd] in Hn. destruct (IH HF1) as (A1 & A2 & A3). cbn [length]. rewrite Nat2Z.inj_succ.
      splits.
      + intros c. rewrite LRX_cons. specialize (A1 c). destruct (_ && _); lia.
      + rewrite n63X_cons. destruct (_ <=? _); lia.
      + rewrite R63X_cons. assert (bigb n <= 2^26 + 8192); [|lia]. unfold bigb. destruct (_ <=? _); [|lia].
        rewrite round_up_pg_eq. unfold page_round_up_Z, page_size, IB, UNIT.
        pose proof (Z.div_mod (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). nia. }
  destruct (G Z0 HF) as (A1 & A2 & A3). splits; [intros c; specialize (A1 c); lia| lia| nia].
Qed.

Lemma AMBZ_cons p n Z0 : AMBZ Z0 -> (length Z0 <= 2)%nat -> 0 <= n <= 2^26 + 64 -> AMBZ ((p, n) :: Z0).
Proof. intros [Hl HF] Hl2 Hn. split; [cbn; lia| constructor; [exact Hn| exact HF]]. Qed.
Lemma AMBZ_nil : AMBZ []. Proof. split; [cbn; lia| constructor]. Qed.
End LB_Hist.

Module LB_Proph.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import KStep.
Import Prelim Malloc MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum HeapBoundAndBoundSteps_QM.LB_Bound
  HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw LB_PCaps LB_Hist.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition validc (c : Z) : bool := ((0 <=? c) && (c <? 48)) || (c =? 63).

Lemma validc_cls n : 0 <= n < MMAP_THRESHOLD -> validc (size_to_class n) = true.
Proof. intros Hn. pose proof (proj1 (size_to_class_ok n Hn)). unfold validc. apply orb_true_intro. left. apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. Qed.
Lemma validc_63 : validc 63 = true. Proof. reflexivity. Qed.


Lemma PHI_mono P P' : (forall c, P c <= P' c) -> PHI P <= PHI P'.
Proof.
  intros HP. unfold PHI.
  assert (A : zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P c + 32) / cmax c)) classes)
              <= zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P' c + 32) / cmax c)) classes)).
  { apply zsum_map_le. intros c Hc. apply In_classes in Hc. pose proof (tab_basic_ok c Hc) as (SS & CM & SL & _).
    destruct (std_nested c); [lia|]. apply Z.mul_le_mono_nonneg_l; [unfold std_span, UNIT in SL; nia|].
    apply Z.div_le_mono; [lia|]. pose proof (CAP_mono P P' c HP). lia. }
  pose proof (NCAP_mono P P' HP) as B.
  assert (C : 5 * NCAP P / 101 <= 5 * NCAP P' / 101) by (apply Z.div_le_mono; lia).
  unfold PGSZ. lia.
Qed.

Definition Pamb (c : Z) : Z := if validc c then AMBC else 0.

Definition Penv : Z -> Z := Pamb.
Lemma Pamb_le_Penv c : Pamb c <= Penv c.
Proof. unfold Penv. lia. Qed.

Lemma Pamb_amb c : validc c = true -> AMBC <= Pamb c.
Proof. intros H. unfold Pamb. rewrite H. lia. Qed.

Lemma Pamb_nonneg c : 0 <= Pamb c.
Proof. unfold Pamb, AMBC. destruct (validc c); lia. Qed.

Lemma Pamb_ok : PQOK Pamb.
Proof. vm_compute. split; discriminate. Qed.

Lemma PHI_Pamb_eq : PHI Pamb = 231057408.
Proof. vm_compute. reflexivity. Qed.

Lemma PHI_Penv : PHI Penv + RBIG <= LBUDGET.
Proof. unfold Penv. rewrite PHI_Pamb_eq. unfold RBIG, W, LBUDGET. cbn. lia. Qed.

Lemma PHI_Pamb : PHI Pamb <= LBUDGET.
Proof. pose proof PHI_Penv. unfold Penv, RBIG, W in *. lia. Qed.
End LB_Proph.

Module LB_PTarget.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe Malloc KStep
  MI_Inv MI_Cnt Stdio ProgramModel.Harness ProgramModel.Adapter Driver PState Prog StepB LB_Tables LB_Inv LB_Sum
  LB_Logic HeapBoundAndBoundSteps_QM.LB_StmtA LB_Raw LB_Alloc LB_PCaps LB_Hist LB_Proph LB_PStdio.
Import ProgDeps.
Import Keeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section TARGETP.
Variable P : Z -> Z.
Hypothesis HPc : forall c, P c <= Penv c.
Hypothesis HP8 : forall c, validc c = true -> AMBC <= P c.

Definition malok (X : list (bptr * Z)) (n : Z) : Prop := ROOMX X P n /\ PHI P + R63X X + bigb n <= LBUDGET /\ n <= NREQ.

Lemma malok_amb0 : forall n A, AMBZ A -> (length A <= 3)%nat -> 0 <= n <= 24 * 2^24 + 12 -> malok A n.
Proof using P HPc HP8. ltac2:(PinC.pin_clear [@P; @HPc; @HP8]).
  intros n A HA HL Hn.
  destruct (amb_counts A HA) as (A1 & A2 & A3). pose proof PHI_Penv as HPh. unfold RBIG in HPh. pose proof (PHI_mono P Penv HPc) as PM.
  assert (Hbb : bigb n <= 24 * 2^24 + 8192).
  { unfold bigb. destruct (_ <=? _); [|pose proof (bigb_nonneg n); lia]. rewrite round_up_pg_eq. unfold page_round_up_Z, page_size, IB, UNIT.
    pose proof (Z.div_mod (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 4 + 16 + 4096 - 1) 4096 ltac:(lia)). nia. }
  split; [| split; [unfold W in *; lia| unfold NREQ; lia]].
  split.
  - intros Hsmall. pose proof (validc_cls n ltac:(lia)) as Vc. specialize (A1 (size_to_class n)). specialize (HP8 _ Vc). unfold AMBC in *. lia.
  - intros Hbig. specialize (HP8 63 validc_63). unfold AMBC in *. lia.
Qed.


Definition Q (X : list (bptr * Z)) : assn PState := QI X P.
Local Notation mspecL := (mspecL LBUDGET).

Lemma Q_minv X s mo : Q X s mo -> minv mo /\ m_halted mo = None. Proof using P. ltac2:(PinC.pin_clear [@P]). apply
  QI_minv. Qed.
Lemma Q_fds X s mo mo' : Q X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> Q X s mo'.
  Proof using P. ltac2:(PinC.pin_clear [@P]). apply QI_fds. Qed.
Lemma Q_live X s mo : Q X s mo -> live mo <= LBUDGET. Proof using P. ltac2:(PinC.pin_clear [@P]). apply QI_live. Qed.
Lemma Q_so X s mo v : Q X s mo -> Q X (set_so_ps v s) mo. Proof using P. ltac2:(PinC.pin_clear [@P]). apply QI_set_so.
  Qed.
Lemma Q_perm X Y s mo : Permutation X Y -> Q X s mo -> Q Y s mo. Proof using P. ltac2:(PinC.pin_clear [@P]). apply
  QI_perm. Qed.

Lemma malloc_Q : forall X n, 0 <= n ->
  mspecL (fun s mo => Q X s mo /\ malok X n) (raw_malloc n)
         (fun r s mo => match r with Some p => Q ((p, n) :: X) s mo /\ n < 2^63 | None => Q X s mo end).
Proof using P. ltac2:(PinC.pin_clear [@P]). intros X n Hn. unfold Q, malok. eapply mspecL_pre; [apply raw_malloc_LQ;
  exact Hn|]. intros s mo [H1 (H2 & H3 & H4)]. auto. Qed.

Lemma free_Q : forall X p n, mspecL (Q ((p, n) :: X)) (raw_free p) (fun _ => Q X).
Proof using P. ltac2:(PinC.pin_clear [@P]). intros X p n. unfold Q. apply raw_free_LQ. Qed.

Lemma emit_Q : forall X v, mspecL (Q X) (io_emit io v) (fun _ => Q X).
Proof using P. ltac2:(PinC.pin_clear [@P]). intros X v. cbn [io io_emit io_S]. apply (s_emit_L LBUDGET (Q X) (Q_live X)
  (Q_so X)). Qed.

Local Ltac ret_Q := apply mspecL_ret; intros ? ? HH; exact HH.


Lemma fuzz_one_Q : forall A data, mspecL (Q A) (Prog.fuzz_one data) (fun _ => Q A).
Proof using P. ltac2:(PinC.pin_clear [@P]). intros A data. unfold Prog.fuzz_one, ProgramModel.Harness.fuzz_one. ret_Q.
  Qed.


Lemma run_calls_Q : forall A n payload rc,
  mspecL (Q A) (run_calls Prog.fuzz_one (io_emit io) n payload rc) (fun _ => Q A).
Proof using P. ltac2:(PinC.pin_clear [@P]).
  intros A n. induction n as [|n IH]; intros payload rc; cbn [run_calls]; [ret_Q|].
  eapply mspecL_seq; [apply fuzz_one_Q|]. intros rc'.
  eapply mspecL_seq; [apply emit_Q|]. intros _. apply IH.
Qed.

Lemma run_QP : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL (Q [(b, cap)]) (run cfg payload) (fun _ => Q [(b, cap)]).
Proof using P HPc HP8. ltac2:(PinC.pin_clear [@P; @HPc; @HP8]).
  intros b cap cfg payload Hcap Hp. unfold run, target_run.
  assert (HA1 : AMBZ [(b, cap)]) by (apply AMBZ_cons; [apply AMBZ_nil| cbn; lia| unfold MAX_INPUT in *; lia]).
  eapply mspecL_bind with (Q1 := fun a s mo => match a with
                                               | None => Q [(b, cap)] s mo
                                               | Some None => Q [(b, cap)] s mo
                                               | Some (Some p) => Q [(p, zlength payload); (b, cap)] s mo
                                               end).
  { apply mspecL_if; intros _; [ret_Q|].
    eapply mspecL_bind.
    - eapply mspecL_pre; [apply malloc_Q; unfold zlength; lia|]. intros s mo HQ. split; [exact HQ|].
      apply (malok_amb0 (zlength payload) [(b, cap)] HA1 ltac:(cbn; lia)). unfold MAX_INPUT, zlength in *. lia.
    - intros [p|]; apply mspecL_ret; cbn; [intros s mo [H _]; exact H| intros s mo H; exact H]. }
  intros [[p|]|]; cbn beta iota.
  - eapply mspecL_seq; [apply run_calls_Q|]. intros rc.
    eapply mspecL_seq; [apply free_Q|]. intros _. ret_Q.
  - eapply mspecL_seq; [apply run_calls_Q|]. intros rc. eapply mspecL_seq; [ret_Q|]. intros _. ret_Q.
  - ret_Q.
Qed.
End TARGETP.


Definition Qamb (X : list (bptr * Z)) : assn PState := QI X Pamb.
Definition Qrun (X : list (bptr * Z)) : assn PState := fun s mo =>
  exists P, (forall c, P c <= Penv c) /\ (forall c, validc c = true -> AMBC <= P c) /\ QI X P s mo.

Lemma Qamb_Qrun X s mo : Qamb X s mo -> Qrun X s mo.
Proof. intros H. exists Pamb. split; [exact Pamb_le_Penv|]. split; [exact Pamb_amb| exact H]. Qed.

Lemma Qamb_minv X s mo : Qamb X s mo -> minv mo /\ m_halted mo = None. Proof. apply QI_minv. Qed.
Lemma Qamb_fds X s mo mo' : Qamb X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> Qamb X s mo'. Proof. apply QI_fds. Qed.
Lemma Qamb_live X s mo : Qamb X s mo -> live mo <= LBUDGET. Proof. apply QI_live. Qed.
Lemma Qamb_so X s mo v : Qamb X s mo -> Qamb X (set_so_ps v s) mo. Proof. apply QI_set_so. Qed.
Lemma Qamb_perm X Y s mo : Permutation X Y -> Qamb X s mo -> Qamb Y s mo. Proof. apply QI_perm. Qed.
Lemma Qrun_minv X s mo : Qrun X s mo -> minv mo /\ m_halted mo = None. Proof. intros (P & _ & _ & H). eapply QI_minv. exact H. Qed.
Lemma Qrun_fds X s mo mo' : Qrun X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> Qrun X s mo'.
Proof. intros (P & H1 & H2 & H) E M N. exists P. split; [exact H1|]. split; [exact H2|]. eapply QI_fds; eauto. Qed.
Lemma Qrun_live X s mo : Qrun X s mo -> live mo <= LBUDGET. Proof. intros (P & _ & _ & H). eapply QI_live. exact H. Qed.
Lemma Qrun_so X s mo v : Qrun X s mo -> Qrun X (set_so_ps v s) mo.
Proof. intros (P & H1 & H2 & H). exists P. split; [exact H1|]. split; [exact H2|]. apply QI_set_so. exact H. Qed.

Definition malokA (X : list (bptr * Z)) (n : Z) : Prop :=
  forall P, (forall c, P c <= Penv c) -> (forall c, validc c = true -> AMBC <= P c) -> malok P X n.

Lemma malokA_amb0 : forall n A, AMBZ A -> (length A <= 3)%nat -> 0 <= n <= 24 * 2^24 + 12 -> malokA A n.
Proof. intros n A HA HL Hn P HPc HP8. apply (malok_amb0 P HPc HP8 n A HA HL Hn). Qed.

Lemma malloc_Qamb : forall X n, 0 <= n ->
  mspecL LBUDGET (fun s mo => Qamb X s mo /\ malokA X n) (raw_malloc n)
         (fun r s mo => match r with Some p => Qamb ((p, n) :: X) s mo /\ n < 2^63 | None => Qamb X s mo end).
Proof. intros X n Hn. eapply mspecL_pre; [apply (malloc_Q Pamb n X Hn) || apply (malloc_Q Pamb X n Hn)|]. intros s mo [HQ HM]. split; [exact HQ|]. apply HM; [exact Pamb_le_Penv| exact Pamb_amb]. Qed.

Lemma free_Qamb : forall X p n, mspecL LBUDGET (Qamb ((p, n) :: X)) (raw_free p) (fun _ => Qamb X).
Proof. intros. unfold Qamb. apply raw_free_LQ. Qed.

Lemma free_Qrun : forall X p n, mspecL LBUDGET (Qrun ((p, n) :: X)) (raw_free p) (fun _ => Qrun X).
Proof.
  intros X p n s mo (P & H1 & H2 & H). eapply etwl_mono; [apply (raw_free_LQ X P p n s mo H)|].
  intros [u s'] mo' HQ. cbn in HQ |- *. exists P. auto.
Qed.

Theorem run_Q : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL LBUDGET (Qamb [(b, cap)]) (run cfg payload) (fun _ => Qrun [(b, cap)]).
Proof.
  intros b cap cfg payload Hcap Hp s mo HQ.
  eapply etwl_mono; [apply (run_QP Pamb Pamb_le_Penv Pamb_amb b cap cfg payload Hcap Hp s mo HQ)|].
  intros [u s'] mo' H. cbn in H |- *. exists Pamb. split; [exact Pamb_le_Penv|]. split; [exact Pamb_amb| exact H].
Qed.
End LB_PTarget.

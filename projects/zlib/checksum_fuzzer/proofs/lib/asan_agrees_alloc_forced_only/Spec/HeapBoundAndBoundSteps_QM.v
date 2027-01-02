(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 30 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 28 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 17 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); the Require of NFKern removed, as another of its Requires already loads it (the Import of
   NFKern kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 7 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 11 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas; the Require of
   LB_Cnt removed, as another of its Requires already loads it (the Import of LB_Cnt kept). *)
(* Modified by Theorem Labs, 2026-12: 16 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 10
   comments are reworded in the modules LB_Kernel (2), NFKern (2), LB_KCount (5), LB_Embed (1); 1 comment is removed in
   the module LB_Kernel; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the
   order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Kernel.v,
   sha256 075e982b5791ba53461f1603bb299bdae02fe4bf4668090fc5ab50f1b6d55c0f;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Bound.v,
   sha256 39858159b8910695f849c9118e3e1531444d622799e342c8e8585ac191173dba;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_XferF.v,
   sha256 e88617d276d57ae1c13ae727b2407ecddb012855fe5750fe85b96945830f1ed1;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_QM.v,
   sha256 24d370b03a46fc7e253e8bd2da324f96da08216be2231a58d52b962d68ce4843;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Cnt.v,
   sha256 a508d903c0aaac397c2e78fb81fae360c49b3a227820c81e35989ca04ef1f972;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_AG.v,
   sha256 5b1ceeb0d31b6891976a3eca86a626685ddb77f8eec2ac15320752bab72f6988;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/NFKern.v,
   sha256 b331df733d4b65bd37c5f6e32f6938d49d6a48c19538787d9bb017189354753b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_KCount.v,
   sha256 bc15102842e43099a49923eb1554109788d7026b0c90154d9543a3bd59b4ebe9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Embed.v,
   sha256 b4e1a6980122ef737e3c8c938d9152f108c906fecd9e4d5335103d828adb70ab;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Tree.v,
   sha256 80899cb0d0ba8ffeca2cd55c2efa28558555c65aac4cd3c61dac2130407ba985;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_StmtA.v,
   sha256 756361ea39fa0ecbb1c184bf72e266dcfd76c4e683bc0a7d8afdfc51c00d6d09;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Count.v,
   sha256 8433bfad42b18a636e8d04cbf1bad5f9c3e15f556c990dcf34db46f5576dcbd6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WAMeta.v,
   sha256 a850094ad4428fbd4b255a51f1e3613f43f0917dd5b2dc3919628dc10d43c403;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WFree.v,
   sha256 63a2ee171ca7fcfc27d3ec428cf0d4b9e222b2b7e9ca404576f728bd13a4f4bc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WTry.v,
   sha256 aa1c99bea5b5cc188d09627f8f44d006a64373c868c3520ef419028018f22d76;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WSlot.v,
   sha256 0be8bda07ddd3e4a5755ad4264c3529a0b1126c906a6ca5db354ec984eb17a1d. *)
(* 16 modules, each named after the file that it was; other files name them HeapBoundAndBoundSteps_QM.<module>. What
   they hold:
   - definitions and lemmas for the bound on the live heap bytes: LB_Kernel, LB_Bound, LB_XferF, LB_QM, LB_Cnt,
     LB_AG, LB_KCount, LB_Embed, LB_Tree, LB_StmtA, LB_Count;
   - that the steps of the mallocng model keep the bound on the live heap bytes: LB_WAMeta, LB_WFree, LB_WTry,
     LB_WSlot;
   - the kernel's memory answers and the ledger that the proofs keep of them: NFKern. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Vectors.FinFun.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.Checks.ExecutableSpecs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode NodesMm04.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad MSafe STree
  Malloc Prog KInv KStep KLink KEv MI_Inv MI_Kit MallocngInvariant_MGeom MI_Cnt MallocngSteps MI_WFree2 LB_Tables
  LB_Inv LB_Sum MallocCtrl MI_Tree MI_Arith MallocngInvariant_ListsAndTreesAndMExt MI_Ext2 MI_Shadow
  MallocngStepsAndInvariant_Free MI_Pres3 MI_Pres4 MI_WNtf2 LB_WNtf MallocngStepsAndInvariant_AllocMeta PState Relim
  StepB EKPlace Gap LB_Logic MI_Bits.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.

Module LB_Kernel.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe STree Malloc
  Prog KInv KStep KLink KEv.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition gm (L : mled) : Z :=
  fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L))
  + fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L)).

Definition BB (L : mled) : Z :=
  match ld_brk L with
  | BPGuard _ => 2 * PGSZ
  | _ => match ld_brkreg L with Some (_, l) => l | None => 0 end
  end.

Definition LI (L : mled) (mo : Model) : Prop := vm_live_bytes (m_vmmaps mo) <= gm L + BB L.

Lemma live_bytes_cons e l : live_bytes (e :: l) = bv_unsigned (snd e) + live_bytes l.
Proof. destruct e; reflexivity. Qed.

Lemma live_bytes_app l1 l2 : live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l1 IH]; cbn; [reflexivity| rewrite IH; lia]. Qed.

Lemma live_bytes_nonneg l : 0 <= live_bytes l.
Proof. induction l as [|[a n] l IH]; cbn; [lia|]. pose proof (bv_unsigned_in_range 64 n). lia. Qed.

Lemma live_bytes_filter_le f l : live_bytes (List.filter f l) <= live_bytes l.
Proof. induction l as [|[a n] l IH]; cbn; [lia|]. pose proof (bv_unsigned_in_range 64 n). destruct (f (a, n)); cbn; lia. Qed.

Lemma live_bytes_remove_notin l aw : (forall e', In e' l -> fst e' <> aw) -> live_bytes (map_remove l aw) = live_bytes l.
Proof.
  unfold map_remove. induction l as [|[a n] l IH]; intros NI; [reflexivity|]. cbn [List.filter fst].
  destruct (bv_eqb a aw) eqn:E; [exfalso; apply bv_eqb_eq in E; exact (NI (a, n) (or_introl eq_refl) E)|]. cbn [negb].
  rewrite !live_bytes_cons. rewrite IH; [reflexivity|]. intros e' He'. apply NI. right. exact He'.
Qed.

Lemma live_bytes_remove maps aw nw : vmwf maps -> In (aw, nw) maps ->
  live_bytes (map_remove maps aw) = live_bytes maps - bv_unsigned nw.
Proof.
  intros [Hne Hpw] Hin. induction maps as [|e l IH]; [destruct Hin|].
  inversion Hpw as [|e0 l0 Hd Hpw']; subst.
  assert (SAME : forall e', In e' l -> fst e' = fst e -> False).
  { intros e' He' E. specialize (Hd e' He'). unfold edisj, elo, ehi in Hd. rewrite E in Hd.
    pose proof (Hne e (or_introl eq_refl)) as N1. pose proof (Hne e' (or_intror He')) as N2. unfold elo, ehi in N1, N2. rewrite E in N2. lia. }
  unfold map_remove. cbn [List.filter]. destruct Hin as [->|Hin].
  - cbn [fst]. rewrite bv_eqb_refl. cbn [negb]. rewrite live_bytes_cons. cbn [snd].
    fold (map_remove l aw). rewrite live_bytes_remove_notin; [lia|]. intros e' He' E. exact (SAME e' He' E).
  - destruct (bv_eqb (fst e) aw) eqn:E.
    + exfalso. apply bv_eqb_eq in E. exact (SAME _ Hin (eq_sym E)).
    + cbn [negb]. rewrite !live_bytes_cons. fold (map_remove l aw). rewrite IH; [lia| intros x Hx; apply Hne; right; exact Hx| exact Hpw'| exact Hin].
Qed.

Lemma live_bytes_iv_subtract a sz lo hi : 0 <= lo -> lo <= hi -> hi < 2^64 ->
  live_bytes (iv_subtract a sz lo hi) <= bv_unsigned sz.
Proof.
  intros Hlo Hlh Hhi. pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs. unfold bv_modulus in *.
  unfold iv_subtract.
  destruct (Z.ltb_spec (bv_unsigned a) lo); destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); cbn;
    rewrite ?unsigned_lit; try lia.
Qed.

Lemma live_bytes_subtract maps lo hi : 0 <= lo -> lo <= hi -> hi < 2^64 -> live_bytes (maps_subtract maps lo hi) <= live_bytes maps.
Proof.
  intros H1 H2 H3. induction maps as [|[a sz] l IH]; cbn; [lia|]. rewrite live_bytes_app. pose proof (live_bytes_iv_subtract a sz lo hi H1 H2 H3). lia.
Qed.


Lemma gm_set_brkph ph L : gm (set_brkph ph L) = gm L. Proof. reflexivity. Qed.
Lemma gm_set_brkreg v L : gm (set_brkreg v L) = gm L. Proof. reflexivity. Qed.
Lemma gm_set_live v L : gm (set_live v L) = gm L. Proof. reflexivity. Qed.
Lemma BB_set_live v L : BB (set_live v L) = BB L. Proof. reflexivity. Qed.
Lemma gm_add_group a len L : gm (set_groups ((a, len) :: ld_groups L) L) = gm L + mmap_len len.
Proof. unfold gm. cbn. lia. Qed.
Lemma gm_add_meta a len L : gm (set_metas ((a, len, 0) :: ld_metas L) L) = gm L + mmap_len len.
Proof. unfold gm. cbn. lia. Qed.
Lemma BB_set_groups v L : BB (set_groups v L) = BB L. Proof. reflexivity. Qed.
Lemma BB_set_metas v L : BB (set_metas v L) = BB L. Proof. reflexivity. Qed.

Lemma sum_map_app {A} (f : A -> Z) l1 l2 : fold_right Z.add 0 (map f (l1 ++ l2)) = fold_right Z.add 0 (map f l1) + fold_right Z.add 0 (map f l2).
Proof. induction l1 as [|x l1 IH]; cbn; [lia| rewrite IH; lia]. Qed.

Lemma gm_remove_group L pbrk mo a l0 : KL L pbrk mo -> In (a, l0) (ld_groups L) ->
  gm (set_groups (g_remove a (ld_groups L)) L) = gm L - mmap_len l0.
Proof.
  intros HK Hin. destruct (g_remove_split a l0 (ld_groups L) _ Hin (kl_distinct _ _ _ HK)) as (g1 & g2 & Eg & Ezz).
  unfold gm. cbn [ld_groups ld_metas set_groups]. rewrite Ezz, Eg, !sum_map_app. cbn. lia.
Qed.

Lemma gm_bump a L : gm (set_metas (map (bump_meta a) (ld_metas L)) L) = gm L.
Proof.
  unfold gm. cbn [ld_groups ld_metas set_metas]. f_equal.
  induction (ld_metas L) as [|[[b l] k] ms IH]; cbn; [reflexivity|]. rewrite IH. unfold bump_meta. destruct (b + (1 + k) * PGSZ =? a); reflexivity.
Qed.

Lemma LI_intro L mo : vm_live_bytes (m_vmmaps mo) <= gm L + BB L -> LI L mo. Proof. intros H. exact H. Qed.
Lemma LI_elim L mo : LI L mo -> vm_live_bytes (m_vmmaps mo) <= gm L + BB L. Proof. intros H. exact H. Qed.

Lemma LI_same_vm L L' mo mo' : LI L mo -> vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo) -> gm L' = gm L -> BB L' = BB L -> LI L' mo'.
Proof. intros H E1 E2 E3. unfold LI, vm_live_bytes in *. rewrite E1, E2, E3. exact H. Qed.


Lemma li_brk0 L pbrk mo rsp mo' evs z : KL L pbrk mo -> LI L mo -> ld_brk L = BPUntried ->
  nstep (NBrk 0) mo rsp mo' evs -> LI (set_brkph (BPQueried z) L) mo'.
Proof.
  intros HK HL Hph Hst. destruct (nstep_brk_inv 0 mo rsp mo' evs Hst) as (r & Hok & -> & _ & _).
  apply brk_r_ok_query in Hok. subst r. destruct (brk_model_next_query (m_vmmaps mo)) as (_ & E2 & _).
  pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as [_ Hreg].
  apply (LI_same_vm L _ mo); [exact HL| rewrite with_brk_next_noshrink by lia; rewrite m_vmmaps_with_vmmaps; exact E2| reflexivity|]. unfold BB. cbn. rewrite Hreg, Hph. reflexivity.
Qed.

Lemma li_brk_grow L pbrk mo rsp mo' evs req a :
  KL L pbrk mo -> LI L mo ->
  ((exists cur, ld_brk L = BPQueried cur /\ req = round_up_pg cur + 2 * PGSZ)
   \/ (exists b l, ld_brk L = BPLive /\ ld_brkreg L = Some (b, l) /\ req = b + l + PGSZ)) ->
  nstep (NBrk req) mo rsp mo' evs -> dec_brk pbrk req rsp = Some a ->
  LI (event_post L (EBrk req) (match a with BrkGrown => req | BrkSame => pbrk end)) mo'.
Proof.
  intros HK HL Hpre Hst Hd. pose proof (KL_atop_lt _ _ _ HK) as Hcl.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). pose proof (kl_phase _ _ _ HK) as P.
  set (h := m_vmmaps mo) in *.
  assert (PH : bv_unsigned (vm_brk h) = pbrk /\ 0 < pbrk /\ pbrk < req < 2^64 /\ req <> 0
               /\ BB (set_brkph BPDead L) = BB L
               /\ gm (if req =? req then match ld_brk L with BPQueried cur => set_brkph (BPGuard cur) L | _ => match ld_brkreg L with Some (b, l) => set_brkreg (Some (b, l + PGSZ)) L | None => L end end else set_brkph BPDead L) = gm L
               /\ BB (if req =? req then match ld_brk L with BPQueried cur => set_brkph (BPGuard cur) L | _ => match ld_brkreg L with Some (b, l) => set_brkreg (Some (b, l + PGSZ)) L | None => L end end else set_brkph BPDead L) = BB L + (req - pbrk)).
  { rewrite Z.eqb_refl. destruct Hpre as [(cur & Hph & ->)|(b & l & Hph & Hreg & ->)]; rewrite Hph in P |- *.
    - destruct P as (Ecur & Ebrk & Epbrk & Hreg). unfold BB. cbn. rewrite !Hph, !Hreg. cbn. rewrite ?Hph, ?Hreg.
      rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2). unfold PGSZ in *. repeat split; try reflexivity; lia.
    - destruct P as (b' & l' & Hreg' & Ebrk & Epbrk). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & R4 & R5 & _). unfold BB. cbn. rewrite !Hph, !Hreg. cbn. rewrite ?Hph, ?Hreg. unfold PGSZ in *. repeat split; try reflexivity; lia. }
  destruct PH as (Ebrk & Hp0 & Hreq & NZ & BBd & GMg & BBg).
  (* [brk_model_next_grown] needs both break endpoints page-aligned (the grant
     ledger is page-granular), so derive the two alignment facts here, out of
     the [PH] block above, where the phase case split is already performed. *)
  assert (HAL : bv_unsigned (vm_brk h) mod 4096 = 0 /\ req mod 4096 = 0).
  { destruct Hpre as [(cur & Hph & Hr)|(b & l & Hph & Hreg & Hr)]; rewrite Hph in P.
    - destruct P as (Ecur & Ebrk' & _ & _). split.
      + rewrite Ebrk', Ecur. exact S2.
      + rewrite Hr. rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2).
        rewrite Ecur. unfold PGSZ in *. rewrite Z.add_mod, S2 by lia. reflexivity.
    - destruct P as (b' & l' & Hreg' & Ebrk' & _). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (_ & R2 & _ & R4 & _ & _). split.
      + rewrite Ebrk'. unfold PGSZ in *. rewrite Z.add_mod, R2, R4 by lia. reflexivity.
      + rewrite Hr. unfold PGSZ in *. rewrite Z.add_mod, (Z.add_mod b l), R2, R4 by lia. reflexivity. }
  destruct HAL as (Hba & Hra).
  destruct (nstep_brk_inv req mo rsp mo' evs Hst) as (r & Hok & Emo' & Ersp & _). fold h in Hok, Emo', Ersp.
  unfold event_post. rewrite (proj2 (Z.eqb_neq _ _) NZ).
  pose proof (dec_brk_Some _ _ _ _ Hd) as (ci & SH).
  destruct a.
  -
    rewrite Ersp in SH. assert (Er : r = Z_to_bv 64 req) by (inversion SH; reflexivity). subst r.
    destruct (brk_model_next_grown h req ltac:(lia) ltac:(lia) Hba Hra) as (_ & Emaps & _ & _ & _).
    unfold LI. rewrite GMg, BBg. rewrite Emo', with_brk_next_noshrink by (rewrite unsigned_lit by lia; fold h; lia). rewrite m_vmmaps_with_vmmaps. unfold vm_live_bytes. fold h.
    rewrite Emaps, live_bytes_cons. cbn [snd]. rewrite unsigned_lit by lia. rewrite Ebrk. apply LI_elim in HL. unfold vm_live_bytes in HL. fold h in HL. lia.
  -
    rewrite Ersp in SH. unfold eff0_ci in SH. assert (Er : r = Z_to_bv 64 pbrk) by (inversion SH; reflexivity).
    assert (Er' : r = vm_brk h) by (rewrite Er, <- Ebrk; apply Z_to_bv_bv_unsigned). clear Er. subst r.
    destruct (brk_model_next_same h (Z_to_bv 64 req)) as (_ & Emaps & _ & _ & _).
    replace (pbrk =? req) with false by (symmetry; apply Z.eqb_neq; lia).
    apply (LI_same_vm L _ mo); [exact HL| rewrite Emo', with_brk_next_noshrink by (fold h; lia); rewrite m_vmmaps_with_vmmaps; exact Emaps| reflexivity| exact BBd].
Qed.

Definition mm_val (x : mmap_ans) : Z := match x with MmErr e => neg_errno e | MmOk a => a end.

Lemma mm_post_eq L len prot z : prot = PROT_NONE \/ prot = PROT_RW ->
  event_post L (EMmap 0 len prot MAPF) z
  = (if is_err z then L else if prot =? PROT_NONE then set_metas ((z, len, 0) :: ld_metas L) L else set_groups ((z, len) :: ld_groups L) L).
Proof. intros _. reflexivity. Qed.

Lemma li_mmap_core L mo mo' len z :
  LI L mo -> 0 < len < LEN_MAX ->
  ((is_err z = true /\ vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo))
   \/ (is_err z = false /\ vm_maps (m_vmmaps mo') = (Z_to_bv 64 z, Z_to_bv 64 (mmap_len len)) :: vm_maps (m_vmmaps mo))) ->
  forall prot, prot = PROT_NONE \/ prot = PROT_RW -> LI (event_post L (EMmap 0 len prot MAPF) z) mo'.
Proof.
  intros HL Hlen CASES prot Hprot. rewrite (mm_post_eq L len prot z Hprot).
  pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  destruct CASES as [[-> E]|[-> E]].
  - apply (LI_same_vm L _ mo); [exact HL| exact E| reflexivity| reflexivity].
  - unfold LI, vm_live_bytes in *. rewrite E, live_bytes_cons. cbn [snd]. rewrite unsigned_lit by lia.
    destruct Hprot as [-> | ->]; cbn [Z.eqb PROT_NONE PROT_RW Pos.eqb].
    + rewrite gm_add_meta, BB_set_metas. lia.
    + rewrite gm_add_group, BB_set_groups. lia.
Qed.

Lemma mmap_ok_not_err atop len avoid a : mmap_addr_ok atop len avoid a = true -> 0 < len -> atop < 2^63 -> is_err a = false /\ 0 <= a < 2^64.
Proof.
  intros H Hlen Hat. unfold mmap_addr_ok in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.ltb_lt in H2. apply Z.leb_le in H3. pose proof (mmap_len_ge len Hlen).
  unfold is_err, TWO64. split; [apply Z.ltb_ge; lia| lia].
Qed.

Lemma li_mmap_rw L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LI L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_RW MAPF) mo rsp mo' evs -> dec_mmap (ld_atop L) len [] rsp = Some x ->
  LI (event_post L (EMmap 0 len PROT_RW MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  destruct (nstep_dec_mmap (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  apply (li_mmap_core L mo mo' len (mm_val x) HL ltac:(unfold LEN_MAX; lia)); [| right; reflexivity].
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. left. split; [apply is_err_neg; unfold ENOMEM; lia| reflexivity].
  - destruct Hx as (Hok & _ & E). right. destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 (KL_atop_lt _ _ _ HK))) as [NE Ha]. split; [exact NE|]. rewrite E. reflexivity.
Qed.

Lemma li_mmap_none L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LI L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_NONE MAPF) mo rsp mo' evs -> dec_mmap_none (ld_atop L) len [] rsp = Some x ->
  LI (event_post L (EMmap 0 len PROT_NONE MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen.
  destruct (nstep_dec_mmap_none (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  apply (li_mmap_core L mo mo' len (mm_val x) HL ltac:(unfold LEN_MAX; lia)); [| left; reflexivity].
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. left. split; [apply is_err_neg; unfold ENOMEM; lia| reflexivity].
  - destruct Hx as (Hok & _ & E). right. destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 (KL_atop_lt _ _ _ HK))) as [NE Ha]. split; [exact NE|]. rewrite E. reflexivity.
Qed.

Lemma li_mmap_fixed L pbrk mo rsp mo' evs cur z :
  KL L pbrk mo -> LI L mo -> ld_brk L = BPGuard cur ->
  nstep (NMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) mo rsp mo' evs ->
  LI (event_post L (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) z) mo'.
Proof.
  intros HK HL Hph Hst. pose proof (KL_atop_lt _ _ _ HK) as Hcl. pose proof (kl_atop _ _ _ HK) as HKtop.
  pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg & Hceil & (e0 & He0 & He0l & He0h) & Dg & Dm).
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
  set (a := round_up_pg cur) in *.
  assert (Ha : a = cur). { subst a. apply round_up_pg_aligned. rewrite Ecur. exact S2. }
  set (h := m_vmmaps mo) in *. set (aw := Z_to_bv 64 a). set (nw := Z_to_bv 64 PGSZ).
  assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia).
  assert (Un : bv_unsigned nw = PGSZ) by (subst nw; apply unsigned_lit; unfold PGSZ; lia).
  assert (Uhi : bv_unsigned (aw + nw)%bv = a + PGSZ).
  { rewrite bv_add_unsigned, Ua, Un. apply bv_wrap_small. unfold bv_modulus, PGSZ in *. lia. }
  assert (Hrf : region_free (vm_reserved h) aw nw = true).
  { (* by kl_resv_top (the vDSO pair sits 4 pages or more above start_brk) the guard page [start_brk, start_brk + PGSZ)
       misses every reserved entry *)
    apply region_free_sep. intros e He. rewrite Ua, Un, Ha, Ecur.
    destruct (kl_resv_top _ _ _ HK e He) as [E|E]; [left; exact E| right; fold h in E; unfold PGSZ in *; lia]. }
  assert (Hmc : map_contains (vm_maps h) aw nw = true).
  { unfold map_contains. apply existsb_exists. exists e0. split; [exact He0|]. rewrite Ua, Un. unfold elo, ehi in *.
    rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; lia). reflexivity. }
  pose proof (nstep_mmap_fixed_inv a mo rsp mo' evs ltac:(lia) ltac:(unfold h; rewrite <- HKtop; lia) ltac:(rewrite Ha, Ecur; exact S2) Hrf Hmc Hst) as (_ & _ & x & Hd & Hx).
  fold h aw nw in Hx.
  assert (POST : event_post L (EMmap a PGSZ PROT_NONE MAPFX) z = set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)) by reflexivity.
  rewrite POST. unfold LI. rewrite gm_set_brkph, gm_set_brkreg.
  assert (E2 : BB (set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)) = 2 * PGSZ) by reflexivity. rewrite E2.
  apply LI_elim in HL. unfold BB in HL. rewrite Hph in HL.
  assert (LE : vm_live_bytes (m_vmmaps mo') <= vm_live_bytes h).
  { unfold vm_live_bytes. destruct x as [e| |e].
    - destruct Hx as [_ ->]. subst h. lia.
    - rewrite Hx. cbn [vm_maps]. lia.
    - destruct Hx as [_ E]. rewrite E. cbn [vm_maps]. apply live_bytes_subtract; unfold PGSZ in *; lia. }
  subst h. lia.
Qed.

Lemma iv_subtract_self (aw nw : word) :
  iv_subtract aw nw (bv_unsigned aw) (bv_unsigned aw + bv_unsigned nw) = [].
Proof.
  unfold iv_subtract. cbv zeta.
  rewrite (proj2 (Z.ltb_ge (bv_unsigned aw) (bv_unsigned aw))) by lia.
  rewrite (proj2 (Z.ltb_ge (bv_unsigned aw + bv_unsigned nw) (bv_unsigned aw + bv_unsigned nw))) by lia.
  reflexivity.
Qed.

Lemma iv_subtract_apart (b s aw nw : word) :
  0 < bv_unsigned s -> edisj (b, s) (aw, nw) ->
  iv_subtract b s (bv_unsigned aw) (bv_unsigned aw + bv_unsigned nw) = [(b, s)].
Proof.
  intros Hs D. unfold edisj, elo, ehi in D. cbn [fst snd] in D.
  pose proof (bv_unsigned_in_range 64 b). pose proof (bv_unsigned_in_range 64 s).
  pose proof (bv_unsigned_in_range 64 aw). pose proof (bv_unsigned_in_range 64 nw).
  unfold iv_subtract. cbv zeta. destruct D as [D|D].
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned b) (bv_unsigned aw))) by lia.
    rewrite (proj2 (Z.ltb_ge (bv_unsigned aw + bv_unsigned nw) (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned b) (bv_unsigned aw))) by lia.
    rewrite (proj2 (Z.ltb_lt (bv_unsigned aw + bv_unsigned nw) (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.max_l by lia.
    replace (bv_unsigned b + bv_unsigned s - bv_unsigned b) with (bv_unsigned s) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma maps_subtract_apart l (aw nw : word) :
  (forall e, In e l -> 0 < bv_unsigned (snd e)) -> (forall e, In e l -> edisj e (aw, nw)) ->
  maps_subtract l (bv_unsigned aw) (bv_unsigned aw + bv_unsigned nw) = l.
Proof.
  induction l as [|[b s] l IH]; intros Hpos Hdis; [reflexivity|].
  cbn [maps_subtract].
  rewrite (iv_subtract_apart b s aw nw (Hpos _ (or_introl eq_refl)) (Hdis _ (or_introl eq_refl))).
  rewrite IH; [reflexivity| intros e He; apply Hpos; right; exact He | intros e He; apply Hdis; right; exact He].
Qed.

Lemma map_remove_cons e l (aw : word) :
  map_remove (e :: l) aw = (if bv_eqb (fst e) aw then [] else [e]) ++ map_remove l aw.
Proof. unfold map_remove. cbn [List.filter]. destruct (bv_eqb (fst e) aw); reflexivity. Qed.

Lemma map_remove_notin_eq l (aw : word) : (forall e', In e' l -> fst e' <> aw) -> map_remove l aw = l.
Proof.
  induction l as [|e l IH]; intros NI; [reflexivity|].
  rewrite map_remove_cons. destruct (bv_eqb (fst e) aw) eqn:E.
  - exfalso. apply bv_eqb_eq in E. exact (NI e (or_introl eq_refl) E).
  - cbn [app]. rewrite IH; [reflexivity| intros e' He'; apply NI; right; exact He'].
Qed.

Lemma maps_subtract_exact maps (aw nw : word) : vmwf maps -> In (aw, nw) maps ->
  maps_subtract maps (bv_unsigned aw) (bv_unsigned aw + bv_unsigned nw) = map_remove maps aw.
Proof.
  intros [Hne Hpw] Hin. induction maps as [|[b s] l IH]; [destruct Hin|].
  inversion Hpw as [|e0 l0 Hd Hpw']; subst.
  pose proof (Hne (b, s) (or_introl eq_refl)) as Nb. unfold elo, ehi in Nb. cbn [fst snd] in Nb.
  assert (SAME : forall e', In e' l -> fst e' = b -> False).
  { intros e' He' E. pose proof (Hd e' He') as D. unfold edisj, elo, ehi in D. cbn [fst snd] in D.
    rewrite E in D. pose proof (Hne e' (or_intror He')) as N2. unfold elo, ehi in N2.
    rewrite E in N2. lia. }
  cbn [maps_subtract]. rewrite map_remove_cons. cbn [fst].
  destruct Hin as [E|Hin].
  - injection E as <- <-.
    rewrite bv_eqb_refl, iv_subtract_self. cbn [app].
    rewrite (map_remove_notin_eq l b) by (intros e' He' E; exact (SAME e' He' E)).
    apply maps_subtract_apart.
    + intros e' He'. pose proof (Hne e' (or_intror He')) as N. unfold elo, ehi in N. lia.
    + intros e' He'. pose proof (Hd e' He') as D. unfold edisj, elo, ehi in D |- *. cbn [fst snd] in D |- *. lia.
  - rewrite (iv_subtract_apart b s aw nw ltac:(lia) (Hd (aw, nw) Hin)).
    assert (Hbne : bv_eqb b aw = false).
    { destruct (bv_eqb b aw) eqn:E; [|reflexivity]. exfalso. apply bv_eqb_eq in E.
      exact (SAME (aw, nw) Hin (eq_sym E)). }
    rewrite Hbne. cbn [app].
    rewrite (IH ltac:(intros x Hx; apply Hne; right; exact Hx) Hpw' Hin). reflexivity.
Qed.

Lemma nstep_munmap_exact a len l0 mo rsp mo' evs :
  let h := m_vmmaps mo in let aw := Z_to_bv 64 a in let nw := Z_to_bv 64 (mmap_len l0) in
  0 < a -> a mod PGSZ = 0 -> 0 < l0 -> a + mmap_len l0 <= alloc_ceiling -> 0 < len < 2^64 -> mmap_len len = mmap_len l0 ->
  vmwf (vm_maps h) ->
  In (aw, nw) (vm_maps h) ->
  nstep (NMunmap a len) mo rsp mo' evs ->
  vm_maps (m_vmmaps mo') = map_remove (vm_maps h) aw.
Proof.
  intros h aw nw Ha Hal Hl0 Hceil Hlen Hmm Hwf Hin Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (mmap_len_ge l0 Hl0) as ML.
  apply -> nstep_munmap_iff in Hst. destruct Hst as [Hst ?Hns_fo]. destruct rsp as [r ws zs us cs ci]. unfold check_munmap in Hst.
  fold h in Hst. rewrite (unsigned_lit a) in Hst by lia. rewrite page_size_eq in Hst. unfold PGSZ in Hal. rewrite Hal in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb] in Hst.
  cbv zeta in Hst. rewrite (unsigned_lit len) in Hst by lia. fold (mmap_len len) in Hst. rewrite Hmm in Hst. fold aw nw in Hst.
  assert (Hhas : map_has (vm_maps h) aw nw = true).
  { unfold map_has. apply existsb_exists. exists (aw, nw). split; [exact Hin|]. cbn [fst snd]. rewrite !bv_eqb_refl. reflexivity. }
  replace (TASK_SIZE <? a + mmap_len l0) with false in Hst by (symmetry; apply Z.ltb_ge; rewrite (proj2 (proj2 (proj2 max_write_lt))); rewrite alloc_ceiling_val in Hceil; lia).
  (* The injected errno arm of linux-process-semantics' munmap answers before the kept arm, so the node's own refusal
     filter (Hns_fo) has to be discharged first. The granting witness is the 0-return exact unmap at the same input and
     model, which is not a refusal. *)
  assert (Hgr : nstep (NMunmap a len) mo (mkEffectU (Z_to_bv 64 0) [] [] [(aw, nw)] [] [])
                  (with_mmap_destroyed aw nw (mmap_fixed_destroyed_next h aw nw) mo) []).
  { apply nstep_munmap_iff. split.
    - unfold check_munmap. fold h. rewrite (unsigned_lit a) by lia. rewrite page_size_eq. rewrite Hal.
      rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb].
      cbv zeta. rewrite (unsigned_lit len) by lia. fold (mmap_len len). rewrite Hmm. fold aw nw.
      replace (TASK_SIZE <? a + mmap_len l0) with false by (symmetry; apply Z.ltb_ge; rewrite (proj2 (proj2 (proj2 max_write_lt))); rewrite alloc_ceiling_val in Hceil; lia).
      rewrite Hhas. rewrite w_is0_lit by lia. cbn [Z.eqb]. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
    - intros (_ & Href & _). revert Href. cbn [eff_ret]. vm_compute. intros Href. discriminate Href. }
  cbn [nstep node_input] in Hgr. destruct Hgr as (_ & Hspec & _).
  assert (Herr : errno_ret_in munmap_errnos r = false).
  { destruct (errno_ret_in munmap_errnos r) eqn:HE; [exfalso| reflexivity].
    apply Hns_fo. unfold spurious_refusal_cfg. split; [reflexivity| split; [exact HE|]].
    exists (mkEffectU (Z_to_bv 64 0) [] [] [(aw, nw)] [] []),
           (with_mmap_destroyed aw nw (mmap_fixed_destroyed_next h aw nw) mo), [].
    split; [exact Hspec| reflexivity]. }
  rewrite Hhas in Hst. destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  rewrite Herr in Hst. cbv iota beta in Hst.
  destruct (w_is0 r && listNN_eqb us [(aw, nw)]); [|discriminate]. injection Hst as <-.
  rewrite m_vmmaps_with_mmap_destroyed. unfold mmap_fixed_destroyed_next. cbn [vm_maps].
  apply maps_subtract_exact; [exact Hwf| exact Hin].
Qed.

Lemma li_munmap L pbrk mo rsp mo' evs a l0 len z :
  KL L pbrk mo -> LI L mo -> In (a, l0) (ld_groups L) -> (len = l0 \/ len = round_up_pg l0) ->
  nstep (NMunmap a len) mo rsp mo' evs ->
  LI (event_post L (EMunmap a len) z) mo'.
Proof.
  intros HK HL Hin Hlen Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_groups _ _ _ HK a l0 Hin) as (A1 & A2 & A3 & A4 & A5 & A6). unfold LEN_MAX in A1.
  pose proof (mmap_len_ge l0 ltac:(lia)) as ML.
  assert (Hnn : mmap_len (mmap_len l0) = mmap_len l0) by (apply mmap_len_of_aligned; [lia| apply mmap_len_aligned]).
  rewrite round_up_pg_eq in Hlen. fold (mmap_len l0) in Hlen.
  assert (Hlen3 : 0 < len < 2^64 /\ mmap_len len = mmap_len l0).
  { destruct Hlen as [-> | ->]; [split; [lia| reflexivity]| split; [lia| exact Hnn]]. }
  destruct Hlen3 as [Hlen1 Hlen2].
  pose proof (nstep_munmap_exact a len l0 mo rsp mo' evs A2 ltac:(unfold PGSZ in A3; exact A3) ltac:(lia) ltac:(lia) Hlen1 Hlen2 (kl_wf _ _ _ HK) A5 Hst) as Emaps.
  unfold went, wz in A5. unfold LI, vm_live_bytes. rewrite Emaps, (live_bytes_remove _ _ _ (kl_wf _ _ _ HK) A5).
  change (event_post L (EMunmap a len) z) with (set_groups (g_remove a (ld_groups L)) L).
  rewrite (gm_remove_group L pbrk mo a l0 HK Hin), BB_set_groups. rewrite unsigned_lit by lia.
  apply LI_elim in HL. unfold vm_live_bytes in HL. lia.
Qed.

Lemma li_mprotect L pbrk mo rsp mo' evs b l k z :
  KL L pbrk mo -> LI L mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  nstep (NMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) mo rsp mo' evs ->
  LI (event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z) mo'.
Proof.
  intros HK HL Hin Hk Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). unfold LEN_MAX in A1.
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  destruct (nstep_dec_mprotect (b + (1 + k) * PGSZ) PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(vm_compute; reflexivity) Hst) as (_ & _ & x & _ & Hx).
  assert (Emaps : vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo)).
  { destruct x as [e|[|]]; [destruct Hx as [_ ->]; reflexivity| destruct Hx as (_ & _ & E); rewrite E; reflexivity| rewrite Hx; reflexivity]. }
  apply (LI_same_vm L _ mo); [exact HL| exact Emaps| |]; unfold event_post; destruct (mprotect_answer_ok z && _) eqn:E || destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); rewrite ?gm_bump; reflexivity.
Qed.
End LB_Kernel.

Module LB_Bound.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree Malloc KInv MI_Inv MI_Kit MallocngInvariant_MGeom.MI_Geom MI_Cnt MallocngInvariant_MGeom.MI_Pres1
  MallocngSteps.MI_WKill MI_WFree2 KStep KLink KEv LB_Tables LB_Inv LB_Sum LB_Kernel.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma zsum_indicator (a : Z) (v : Z) (cs : list Z) : List.NoDup cs -> In a cs ->
  zsum (map (fun c => if a =? c then v else 0) cs) = v.
Proof.
  induction cs as [|c cs IH]; intros ND Hin; [destruct Hin|]. cbn [map]. rewrite zsum_cons.
  apply List.NoDup_cons_iff in ND as [NI ND].
  destruct (Z.eqb_spec a c) as [E|NE].
  - subst c. assert (Z0 : zsum (map (fun c => if a =? c then v else 0) cs) = 0).
    { transitivity (zsum (map (fun _ : Z => 0) cs)); [| rewrite zsum_map_const; lia].
      apply zsum_map_ext. intros c' Hc'. destruct (Z.eqb_spec a c'); [subst; contradiction| reflexivity]. }
    lia.
  - destruct Hin as [->|Hin]; [contradiction|]. rewrite IH; auto.
Qed.

Lemma classes_nodup : List.NoDup classes.
Proof. unfold classes. apply Finite.Injective_map_NoDup; [intros a b; lia| apply seq_NoDup]. Qed.

Lemma zsum_by_class {A} (cf : A -> Z) (F : A -> Z) (l : list A) :
  (forall x, In x l -> 0 <= cf x < 48) ->
  zsum (map F l) = zsum (map (fun c => zsum (map (fun x => if cf x =? c then F x else 0) l)) classes).
Proof.
  induction l as [|x l IH]; intros Hc.
  - cbn [map]. rewrite zsum_nil. symmetry. rewrite zsum_map_const. lia.
  - cbn [map]. rewrite zsum_cons. rewrite IH by (intros y Hy; apply Hc; right; exact Hy).
    transitivity (zsum (map (fun c => (if cf x =? c then F x else 0) + zsum (map (fun x0 => if cf x0 =? c then F x0 else 0) l)) classes)).
    2:{ apply zsum_map_ext. intros c _. rewrite zsum_cons. reflexivity. }
    rewrite zsum_map_add. f_equal. symmetry. apply zsum_indicator; [apply classes_nodup| apply In_classes; apply Hc; left; reflexivity].
Qed.

Lemma zsum_pow2_range s : 0 <= s -> zsum (map (fun j => 2 ^ j) (zrange 1 s)) = 2 ^ (s + 1) - 2.
Proof.
  intros Hs. unfold zrange. rewrite <- (Z2Nat.id s) at 2 by lia. generalize (Z.to_nat s). clear s Hs. intros n.
  induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, map_app, map_app, zsum_app, IH. cbn [map]. rewrite zsum_cons, zsum_nil.
  rewrite Nat2Z.inj_succ. replace (1 + Z.of_nat n) with (Z.succ (Z.of_nat n)) by lia. rewrite !Z.pow_succ_r by lia. lia.
Qed.

Lemma zsum_distinct_pow2 (l : list Z) s : 0 <= s -> List.NoDup l -> (forall j, In j l -> 1 <= j <= s) ->
  zsum (map (fun j => 2 ^ j) l) <= 2 ^ (s + 1) - 2.
Proof.
  intros Hs ND Hr. rewrite <- (zsum_pow2_range s Hs).
  apply (zsum_inj_le Z.eq_dec (fun j => 2 ^ j) (fun j => 2 ^ j) (fun j => j)); [exact ND| | auto|].
  - intros x Hx. split; [apply in_zrange; [lia|]; pose proof (Hr x Hx); lia| lia].
  - intros y Hy. apply in_zrange in Hy; [| lia]. apply Z.pow_nonneg. lia.
Qed.


Lemma find_some_iff {A} (p : A -> bool) l x : find p l = Some x -> In x l /\ p x = true.
Proof. intros H. split; [eapply find_some; exact H| apply find_some in H; tauto]. Qed.

Section QMB.
Variables (X : extras) (st : mstate) (L : mled).
Hypothesis IR : inv_R X st L.
Hypothesis QBRK : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st.
Hypothesis QLEN : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j * PGSZ.
Hypothesis QDIST : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2.
Hypothesis QSHIFT : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= 2 * ncarved st + 101.


Definition isMb (kr : N * region) : bool := match r_kind (snd kr) with RKMeta => true | _ => false end.
Definition isBb (kr : N * region) : bool := match r_kind (snd kr) with RKBrk => true | _ => false end.
Definition j_of (kr : N * region) : Z := Z.log2 (r_len (snd kr) / PGSZ).

Lemma meta_region_jQ rid r : s_regions st !! rid = Some r -> r_kind r = RKMeta ->
  1 <= j_of (rid, r) <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j_of (rid, r) * PGSZ.
Proof using st QLEN. ltac2:(PinC.pin_clear [@st; @QLEN]).
  intros Hr K. destruct (QLEN rid r Hr K) as (j & Hj & E). unfold j_of. cbn.
  rewrite E. unfold PGSZ. rewrite Z.div_mul by lia. rewrite Z.log2_pow2 by lia. split; [exact Hj| reflexivity].
Qed.

Lemma meta_bytes_pow :
  meta_bytes st <= PGSZ * (if c_meta_alloc_shift (s_ctx st) <? 1 then 0 else 2 ^ (c_meta_alloc_shift (s_ctx st) + 1) - 2).
Proof using st QLEN QDIST. ltac2:(PinC.pin_clear [@st; @QLEN; @QDIST]).
  unfold meta_bytes, msum, regions_l.
  transitivity (zsum (map (fun kr => PGSZ * 2 ^ j_of kr) (List.filter isMb (map_to_list (s_regions st))))).
  { rewrite zsum_map_filter. apply zsum_map_le. intros [rid r] Hin. apply mtl_in in Hin. unfold isMb. cbn.
    destruct (r_kind r) eqn:K; try lia. destruct (meta_region_jQ rid r Hin K) as [_ E]. cbn in E |- *. lia. }
  rewrite zsum_map_mul. apply Z.mul_le_mono_nonneg_l; [unfold PGSZ; lia|].
  rewrite <- (map_map j_of (fun j => 2 ^ j)).
  destruct (Z.ltb_spec (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
  -
    replace (List.filter isMb (map_to_list (s_regions st))) with (@nil (N * region)); [cbn; lia|].
    symmetry. destruct (List.filter isMb (map_to_list (s_regions st))) as [|[rid r] l] eqn:E; [reflexivity|]. exfalso.
    assert (Hin : In (rid, r) (List.filter isMb (map_to_list (s_regions st)))) by (rewrite E; left; reflexivity).
    apply filter_In in Hin as [Hin K]. apply mtl_in in Hin. unfold isMb in K. cbn in K.
    destruct (meta_region_jQ rid r Hin ltac:(destruct (r_kind r); try discriminate; reflexivity)) as [J _]. lia.
  - apply zsum_distinct_pow2; [lia| |].
    +
      assert (ND : List.NoDup (List.filter isMb (map_to_list (s_regions st)))) by (apply List.NoDup_filter; apply mtl_nodup).
      assert (INJ : forall a b, In a (List.filter isMb (map_to_list (s_regions st))) -> In b (List.filter isMb (map_to_list (s_regions st))) -> j_of a = j_of b -> a = b).
      { intros [q1 r1] [q2 r2] H1 H2 E. apply filter_In in H1 as [H1 K1]. apply filter_In in H2 as [H2 K2]. apply mtl_in in H1. apply mtl_in in H2.
        unfold isMb in K1, K2. cbn in K1, K2.
        assert (M1 : r_kind r1 = RKMeta) by (destruct (r_kind r1); try discriminate; reflexivity).
        assert (M2 : r_kind r2 = RKMeta) by (destruct (r_kind r2); try discriminate; reflexivity).
        destruct (meta_region_jQ q1 r1 H1 M1) as [_ E1]. destruct (meta_region_jQ q2 r2 H2 M2) as [_ E2].
        destruct (N.eq_dec q1 q2) as [->|NE]; [rewrite H1 in H2; inversion H2; reflexivity|].
        exfalso. apply (QDIST q1 q2 r1 r2 H1 H2 M1 M2 NE). rewrite E1, E2, E. reflexivity. }
      revert ND INJ. generalize (List.filter isMb (map_to_list (s_regions st))). clear. intros l ND INJ.
      induction l as [|a l IH]; cbn; [constructor|]. inversion ND; subst. constructor.
      * intros Hin. apply in_map_iff in Hin as (b & E & Hb). rewrite (INJ a b ltac:(left; reflexivity) ltac:(right; exact Hb) (eq_sym E)) in H1. exact (H1 Hb).
      * apply IH; [assumption|]. intros x y Hx Hy. apply INJ; right; assumption.
    + intros j Hj. apply in_map_iff in Hj as ([rid r] & <- & Hin). apply filter_In in Hin as [Hin K]. apply mtl_in in Hin. unfold isMb in K. cbn in K.
      exact (proj1 (meta_region_jQ rid r Hin ltac:(destruct (r_kind r); try discriminate; reflexivity))).
Qed.

Lemma meta_bytes_boundQ : meta_bytes st <= PGSZ * (2 * ((2 * ncarved st + 101) / 101)).
Proof using st QLEN QDIST QSHIFT. ltac2:(PinC.pin_clear [@st; @QLEN; @QDIST; @QSHIFT]).
  pose proof meta_bytes_pow as MP.
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  destruct (Z.ltb_spec (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
  - assert (0 <= (2 * ncarved st + 101) / 101) by (apply Z.div_pos; lia). unfold PGSZ in *. lia.
  - pose proof (QSHIFT S1) as QS. rewrite Z.pow_add_r in MP by lia. change (2 ^ 1) with 2 in MP.
    assert (2 ^ c_meta_alloc_shift (s_ctx st) - 1 <= (2 * ncarved st + 101) / 101) by (apply Zdiv_le_lower_bound; lia). unfold PGSZ in *. lia.
Qed.

Lemma meta_bytes_bound4 : meta_bytes st <= PGSZ * (4 * (ncarved st / 101) + 4).
Proof using st QLEN QDIST QSHIFT. ltac2:(PinC.pin_clear [@st; @QLEN; @QDIST; @QSHIFT]).
  pose proof meta_bytes_boundQ as MB. assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  set (n := ncarved st) in *. set (q := n / 101) in *.
  pose proof (Z.div_mod n 101 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound n 101 ltac:(lia)) as MB2. fold q in DM.
  assert (A : (2 * n + 101) / 101 < 2 * q + 3) by (apply Z.div_lt_upper_bound; lia). unfold PGSZ in *. lia.
Qed.

Lemma brk_pages_boundQ : PGSZ * brk_pages st <= PGSZ * (ncarved st / 101 + 2).
Proof using X st L IR QBRK. ltac2:(PinC.pin_clear [@X; @st; @L; @IR; @QBRK]).
  apply Z.mul_le_mono_nonneg_l; [unfold PGSZ; lia|].
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  unfold brk_pages, regions_l.
  set (F := fun kr : N * region => match r_kind (snd kr) with RKBrk => r_len (snd kr) / PGSZ | _ => 0 end).
  destruct (find isBb (map_to_list (s_regions st))) as [[rid r]|] eqn:FD.
  - apply find_some_iff in FD as [Hin K]. apply mtl_in in Hin. unfold isBb in K. cbn in K.
    assert (KB : r_kind r = RKBrk) by (destruct (r_kind r); try discriminate; reflexivity).
    change (zsum (map F (map_to_list (s_regions st)))) with (msum F (s_regions st)).
    rewrite (msum_delete F (s_regions st) rid r Hin).
    assert (Z0 : msum F (delete rid (s_regions st)) = 0).
    { unfold msum. transitivity (zsum (map (fun _ : N * region => 0) (map_to_list (delete rid (s_regions st))))); [| rewrite zsum_map_const; lia].
      apply zsum_map_ext. intros [q rq] Hq. apply mtl_in in Hq. rewrite lookup_delete_Some in Hq. destruct Hq as [NE Hq].
      unfold F. cbn. destruct (r_kind rq) eqn:Kq; try reflexivity. exfalso. apply NE. apply (ir_brk1 _ _ _ IR _ _ _ _ Hin Hq KB Kq). }
    rewrite Z0, Z.add_0_r. unfold F. cbn. rewrite KB.
    pose proof (QBRK rid r Hin KB) as QB.
    assert (r_len r / PGSZ - 2 <= ncarved st / 101) by (apply Zdiv_le_lower_bound; lia). lia.
  - transitivity 0; [| apply Z.add_nonneg_nonneg; [apply Z.div_pos; lia| lia]].
    apply Z.eq_le_incl. transitivity (zsum (map (fun _ : N * region => 0) (map_to_list (s_regions st)))); [| rewrite zsum_map_const; lia].
    apply zsum_map_ext. intros [q rq] Hq. pose proof (find_none _ _ FD _ Hq) as N0. unfold isBb in N0. unfold F. cbn in N0 |- *. destruct (r_kind rq); try reflexivity. discriminate.
Qed.

Lemma meta_brk_boundQ : meta_bytes st + PGSZ * brk_pages st <= PGSZ * (5 * ncarved st / 101 + 6).
Proof using X st L IR QBRK QLEN QDIST QSHIFT. ltac2:(PinC.pin_clear [@X; @st; @L; @IR; @QBRK; @QLEN; @QDIST; @QSHIFT]).
  pose proof meta_bytes_boundQ as MB. pose proof brk_pages_boundQ as BB0.
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  set (n := ncarved st) in *. set (q := n / 101) in *.
  pose proof (Z.div_mod n 101 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound n 101 ltac:(lia)) as MB2. fold q in DM.
  assert (A : (2 * n + 101) / 101 < 2 * q + 3) by (apply Z.div_lt_upper_bound; lia).
  assert (B : 5 * q <= 5 * n / 101) by (apply Zdiv_le_lower_bound; lia).
  unfold PGSZ in *. lia.
Qed.

End QMB.


Section BOUND.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SI : SINV X st BL.
Hypothesis HAQ : AQ st BL P.
Let IR := proj1 INV.
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma gmetas_in m b : In (m, b) (gmetas st) <-> exists ai, s_groups st !! b = Some (mkGhdr (Some m) ai).
Proof using st. ltac2:(PinC.pin_clear [@st]).
  unfold gmetas, groups_l. rewrite in_flat_map. split.
  - intros ([b' [gm ai]] & Hin & Hm). cbn in Hm. destruct gm as [m'|]; [| destruct Hm]. destruct Hm as [E|[]]. inversion E; subst.
    exists ai. apply mtl_in. exact Hin.
  - intros [ai H]. exists (b, mkGhdr (Some m) ai). split; [apply mtl_in; exact H| cbn; auto].
Qed.

Lemma gmetas_ok m b : In (m, b) (gmetas st) -> exists ai, s_groups st !! b = Some (mkGhdr (Some m) ai) /\ group_ok X st LS m b ai.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]). intros H. apply gmetas_in in H
  as [ai H]. exists ai. split; [exact H| exact (ig_ok _ _ _ IG _ _ _ H)]. Qed.

Lemma gmetas_nodup : List.NoDup (gmetas st).
Proof using st. ltac2:(PinC.pin_clear [@st]).
  unfold gmetas. pose proof (mtl_nodup_keys (s_groups st)) as ND. unfold groups_l. revert ND.
  induction (map_to_list (s_groups st)) as [|[b h] l IH]; intros ND; cbn; [constructor|].
  cbn in ND. inversion ND; subst. destruct (g_meta h) as [m|]; cbn; [| apply IH; assumption].
  constructor; [| apply IH; assumption]. rewrite in_flat_map. intros ([b' h'] & Hin & Hm). cbn in Hm.
  destruct (g_meta h'); [| destruct Hm]. destruct Hm as [E|[]]. inversion E; subst. apply H1. apply in_map_iff. exists (b, h'). auto.
Qed.

Lemma gmetas_meta_inj m b1 b2 : In (m, b1) (gmetas st) -> In (m, b2) (gmetas st) -> b1 = b2.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  intros H1 H2. apply gmetas_ok in H1 as (ai1 & Hg1 & G1). apply gmetas_ok in H2 as (ai2 & Hg2 & G2).
  pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV))) _ _ Hg1) as (m1 & E1 & M1 & _). cbn in E1. inversion E1; subst m1.
  pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV))) _ _ Hg2) as (m2 & E2 & M2 & _). cbn in E2. inversion E2; subst m2.
  rewrite M1 in M2. inversion M2. reflexivity.
Qed.

Lemma gcnt_gmetas c : gcnt st c = zsum (map (fun mb => if m_sizeclass (MR st (fst mb)) =? c then cnt_of (MR st (fst mb)) else 0) (gmetas st)).
Proof using st. ltac2:(PinC.pin_clear [@st]).
  unfold gcnt, gmetas, groups_l. rewrite zsum_flat_map. f_equal. apply map_ext_in. intros [b h] _. cbn.
  destruct (g_meta h) as [m|]; cbn; [| reflexivity]. lia.
Qed.

Lemma gfacts m b : In (m, b) (gmetas st) ->
  1 <= cnt_of (MR st m) <= 32 /\ 0 <= m_maplen (MR st m)
  /\ ((0 <= m_sizeclass (MR st m) < 48) \/ (m_sizeclass (MR st m) = 63 /\ m_last_idx (MR st m) = 0 /\ m_maplen (MR st m) <> 0)).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  intros H. apply gmetas_ok in H as (ai & Hg & G). pose proof (g_li _ _ _ _ _ _ G). pose proof (g_maplen _ _ _ _ _ _ G).
  unfold cnt_of. split; [lia|]. split; [lia|]. destruct (g_sc _ _ _ _ _ _ G) as [[? ?]|(? & ? & ? & _)]; [left; lia| right; auto].
Qed.


Definition isGb (kr : N * region) : bool := match r_kind (snd kr) with RKGroup => true | _ => false end.
Definition topof (kr : N * region) : aptr * aptr :=
  (match s_groups st !! (fst kr, 0) with Some h => default (0%N, 0) (g_meta h) | None => (0%N, 0) end, (fst kr, 0)).
Definition ORPH : Z :=
  match x_orph X with Some rid => match s_regions st !! rid with Some r => round_up_pg (r_len r) | None => 0 end | None => 0 end.

Lemma dec_pair : forall x y : aptr * aptr, {x = y} + {x <> y}.
Proof using . ltac2:(PinC.pin_clear []). intros x y. apply (decide (x = y)). Qed.

Lemma round_up_pg_nonneg x : 0 <= x -> 0 <= round_up_pg x.
Proof using . ltac2:(PinC.pin_clear []). intros. pose proof (round_up_pg_spec x). lia. Qed.

Lemma group_bytes_le_groups :
  group_bytes st <= zsum (map (fun mb => m_maplen (MR st (fst mb)) * 4096) (gmetas st)) + ORPH.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG; @IR]).
  unfold group_bytes, regions_l.
  set (F := fun kr : N * region => match r_kind (snd kr) with RKGroup => round_up_pg (r_len (snd kr)) | _ => 0 end).
  assert (STEP : forall regs : list (N * region), List.NoDup (map fst regs) ->
            (forall kr, In kr regs -> s_regions st !! fst kr = Some (snd kr)) ->
            (forall kr, In kr regs -> r_kind (snd kr) = RKGroup -> x_orph X <> Some (fst kr)) ->
            zsum (map F regs) <= zsum (map (fun mb => m_maplen (MR st (fst mb)) * 4096) (gmetas st))).
  { intros regs ND Hregs NO.
    rewrite <- (zsum_map_filter isGb (fun kr => round_up_pg (r_len (snd kr))) regs) || idtac.
    transitivity (zsum (map (fun kr => round_up_pg (r_len (snd kr))) (List.filter isGb regs))).
    { rewrite zsum_map_filter. apply Z.eq_le_incl. apply zsum_map_ext. intros [rid r] _. unfold F, isGb. cbn. destruct (r_kind r); reflexivity. }
    apply (zsum_inj_le dec_pair _ _ topof).
    - apply List.NoDup_filter. revert ND. clear. induction regs as [|kr regs IH]; cbn; intros ND; [constructor|]. inversion ND; subst. constructor; [| apply IH; assumption].
      intros Hin. apply H1. apply in_map_iff. exists kr. auto.
    - intros [rid r] Hin. apply filter_In in Hin as [Hin K]. unfold isGb in K. cbn in K. specialize (Hregs _ Hin). cbn in Hregs.
      assert (Kg : r_kind r = RKGroup) by (destruct (r_kind r); try discriminate; reflexivity).
      destruct (ig_top _ _ _ IG rid r Hregs Kg (NO _ Hin Kg)) as (m & [ai Hm] & Hml).
      pose proof (ig_ok _ _ _ IG _ _ _ Hm) as G. destruct (g_top _ _ _ _ _ _ G Hml) as (_ & r' & Hr' & _ & E & _). cbn in Hr'. rewrite Hregs in Hr'. inversion Hr'; subst r'.
      unfold topof. cbn [fst snd]. rewrite Hm. cbn. split; [apply gmetas_in; exists ai; exact Hm| lia].
    - intros [rid1 r1] [rid2 r2] H1 H2 E. unfold topof in E. cbn in E. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
      assert (rid1 = rid2) by (inversion E; reflexivity). subst rid2. pose proof (Hregs _ H1) as A1. pose proof (Hregs _ H2) as A2. cbn in A1, A2. rewrite A1 in A2. inversion A2. reflexivity.
    - intros [m b] Hin. destruct (gfacts m b Hin) as (_ & ML & _). cbn. lia. }
  destruct (x_orph X) as [orid|] eqn:HO.
  - unfold ORPH. rewrite HO. destruct (s_regions st !! orid) as [ro|] eqn:Hro.
    + unfold msum. rewrite (zsum_map_perm F _ _ (mtl_delete (s_regions st) orid ro Hro)). cbn [map]. rewrite zsum_cons.
      assert (F (orid, ro) <= round_up_pg (r_len ro)).
      { unfold F. cbn. pose proof (ir_shape _ _ _ IR _ _ Hro) as (_ & _ & L0 & _). pose proof (round_up_pg_nonneg (r_len ro) ltac:(lia)). destruct (r_kind ro); lia. }
      assert (zsum (map F (map_to_list (delete orid (s_regions st)))) <= zsum (map (fun mb => m_maplen (MR st (fst mb)) * 4096) (gmetas st))); [| lia].
      apply STEP.
      * apply mtl_nodup_keys.
      * intros [q rq] Hin. cbn. apply mtl_in in Hin. rewrite lookup_delete_Some in Hin. tauto.
      * intros [q rq] Hin _ E. cbn in E. inversion E; subst. apply mtl_in in Hin. rewrite lookup_delete_eq in Hin. discriminate.
    + transitivity (zsum (map (fun mb => m_maplen (MR st (fst mb)) * 4096) (gmetas st))); [| lia]. apply STEP.
      * apply mtl_nodup_keys.
      * intros [q rq] Hin. apply mtl_in. exact Hin.
      * intros [q rq] Hin _ E. cbn in E. inversion E; subst. apply mtl_in in Hin. cbn in Hin. rewrite Hro in Hin. discriminate.
  - unfold ORPH. rewrite HO, Z.add_0_r. apply STEP.
    + apply mtl_nodup_keys.
    + intros [q rq] Hin. apply mtl_in. exact Hin.
    + intros kr _ _. discriminate.
Qed.


Definition T63 (mb : aptr * aptr) : Z := if m_sizeclass (MR st (fst mb)) =? 63 then m_maplen (MR st (fst mb)) * 4096 else 0.
Definition TST (mb : aptr * aptr) : Z := if (m_sizeclass (MR st (fst mb)) <? 48) && stdg st (fst mb) then m_maplen (MR st (fst mb)) * 4096 else 0.
Definition TNS (mb : aptr * aptr) : Z := if (m_sizeclass (MR st (fst mb)) <? 48) && negb (stdg st (fst mb)) then m_maplen (MR st (fst mb)) * 4096 else 0.

Lemma split3 : zsum (map (fun mb => m_maplen (MR st (fst mb)) * 4096) (gmetas st))
  = zsum (map T63 (gmetas st)) + zsum (map TST (gmetas st)) + zsum (map TNS (gmetas st)).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  rewrite <- !zsum_map_add. apply zsum_map_ext. intros [m b] Hin. destruct (gfacts m b Hin) as (_ & _ & CL). unfold T63, TST, TNS. cbn [fst].
  destruct CL as [Hc|(Hc & _)].
  - replace (m_sizeclass (MR st m) =? 63) with false by (symmetry; apply Z.eqb_neq; lia). replace (m_sizeclass (MR st m) <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [andb]. destruct (stdg st m); cbn; lia.
  - rewrite Hc. cbn. lia.
Qed.

Definition blk_of (mb : aptr * aptr) : blk :=
  match find (fun k => aptr_eqb (bslot k) (slot_start' (MR st (fst mb)) 0)) BL with Some k => k | None => ((0%N, 0), 0, 0) end.


Lemma aptr_eqb_refl a : aptr_eqb a a = true. Proof using . ltac2:(PinC.pin_clear []). apply aptr_eqb_eq. reflexivity.
  Qed.

Lemma blk63 m b : x_pend X = None -> In (m, b) (gmetas st) -> m_sizeclass (MR st m) = 63 ->
  In (blk_of (m, b)) BL /\ bslot (blk_of (m, b)) = slot_start' (MR st m) 0 /\ isbig (blk_of (m, b)) = true
  /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize (blk_of (m, b)) + IB + UNIT).
Proof using X st L BL LS INV SI. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SI; @IS]).
  intros HP Hin Hc. destruct (gmetas_ok m b Hin) as (ai & Hg & G). pose proof (g_li _ _ _ _ _ _ G) as LI0.
  pose proof (qg_63 _ _ _ SI b m ai Hg Hc) as HB.
  apply in_map_iff in HB as (k & Ek & Hk).
  unfold blk_of. cbn [fst].
  destruct (find (fun k0 => aptr_eqb (bslot k0) (slot_start' (MR st m) 0)) BL) as [k'|] eqn:F.
  2:{ exfalso. pose proof (find_none _ _ F k Hk) as N. cbn in N. rewrite Ek, aptr_eqb_refl in N. discriminate. }
  apply find_some_iff in F as [Hk' E']. apply aptr_eqb_eq in E'.
  destruct (qb_cls _ _ _ SI k' Hk') as (m' & i' & Hs' & _ & B63).
  rewrite E', (is_total _ _ _ IS b m 0 (ex_intro _ ai Hg) ltac:(lia)) in Hs'. inversion Hs'; subst m' i'.
  destruct (B63 Hc) as [BIG EQ]. unfold isbig. split; [exact Hk'|]. split; [exact E'|]. split; [apply Z.leb_le; exact BIG| exact EQ].
Qed.

Lemma T63_bound : x_pend X = None -> zsum (map T63 (gmetas st)) <= R63 BL.
Proof using X st L BL LS INV SI. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SI; @IS]).
  intros HP. unfold R63.
  rewrite <- (zsum_map_filter (fun mb => m_sizeclass (MR st (fst mb)) =? 63) (fun mb => m_maplen (MR st (fst mb)) * 4096)).
  apply (zsum_inj_le (fun x y : blk => decide (x = y)) _ _ blk_of).
  - apply List.NoDup_filter. apply gmetas_nodup.
  - intros [m b] Hin. apply filter_In in Hin as [Hin Hc]. cbn in Hc. apply Z.eqb_eq in Hc.
    destruct (blk63 m b HP Hin Hc) as (Hk & _ & BIG & EQ). split; [exact Hk|]. rewrite BIG. cbn [fst]. lia.
  - intros [m1 b1] [m2 b2] H1 H2 E. apply filter_In in H1 as [H1 C1]. apply filter_In in H2 as [H2 C2]. cbn in C1, C2. apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
    destruct (blk63 m1 b1 HP H1 C1) as (_ & S1 & _). destruct (blk63 m2 b2 HP H2 C2) as (_ & S2 & _). rewrite E in S1. rewrite S1 in S2.
    destruct (gmetas_ok m1 b1 H1) as (ai1 & Hg1 & G1). destruct (gmetas_ok m2 b2 H2) as (ai2 & Hg2 & G2).
    destruct (slot_key_inj _ _ _ IS b1 m1 b2 m2 0 0 (ex_intro _ ai1 Hg1) (ex_intro _ ai2 Hg2) ltac:(pose proof (g_li _ _ _ _ _ _ G1); lia) ltac:(pose proof (g_li _ _ _ _ _ _ G2); lia) S2) as [<- _].
    rewrite (gmetas_meta_inj m1 b1 b2 H1 H2). reflexivity.
  - intros k _. unfold isbig. destruct (Z.leb_spec MMAP_THRESHOLD (bsize k)); [apply round_up_pg_nonneg; unfold IB, UNIT, MMAP_THRESHOLD in *; lia| lia].
Qed.

Definition cf (mb : aptr * aptr) : Z := if m_sizeclass (MR st (fst mb)) <? 48 then m_sizeclass (MR st (fst mb)) else 0.
Lemma cf_range mb : In mb (gmetas st) -> 0 <= cf mb < 48.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]). intros Hin. destruct mb as [m b].
  destruct (gfacts m b Hin) as (_ & _ & CL). unfold cf. cbn. destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48); lia. Qed.

Lemma std_lt48 m b : In (m, b) (gmetas st) -> stdg st m = true -> 0 <= m_sizeclass (MR st m) < 48.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  intros Hin SG. destruct (gfacts m b Hin) as (CNT & _ & [Hc|(Hc & L0 & _)]); [exact Hc|]. exfalso.
  unfold stdg, cls in SG. rewrite Hc in SG. apply andb_prop in SG as [SG _]. apply Z.eqb_eq in SG. unfold cnt_of in SG. rewrite L0 in SG.
  vm_compute in SG. discriminate.
Qed.

Lemma TST_bound : zsum (map TST (gmetas st)) <= zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P c + 32) / cmax c)) classes).
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  rewrite (zsum_by_class cf TST (gmetas st) cf_range). apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (tab_basic_ok c Hc) as (TB1 & TB2 & TB3 & TB4 & TB5).
  assert (PT : forall m b, In (m, b) (gmetas st) -> cf (m, b) = c -> stdg st m = true ->
            (m_maplen (MR st m) = 0 <-> std_nested c = true) /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len c) /\ m_sizeclass (MR st m) = c /\ cnt_of (MR st m) = cmax c).
  { intros m b Hin Ecf SG. destruct (gmetas_ok m b Hin) as (ai & Hg & G).
    pose proof (std_lt48 m b Hin SG) as L48. assert (Ec : m_sizeclass (MR st m) = c) by (unfold cf in Ecf; cbn in Ecf; destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48); [exact Ecf| lia]).
    destruct (qg_std _ _ _ SI b m ai Hg SG) as (Q1 & Q2 & Q3). rewrite Ec in Q1, Q3.
    unfold stdg in SG. apply andb_prop in SG as [SG _]. apply Z.eqb_eq in SG. unfold cls in SG. rewrite Ec in SG. auto. }
  destruct (std_nested c) eqn:NS.
  - apply Z.eq_le_incl. transitivity (zsum (map (fun _ : aptr * aptr => 0) (gmetas st))); [| rewrite zsum_map_const; lia].
    apply zsum_map_ext. intros [m b] Hin. destruct (Z.eqb_spec (cf (m, b)) c) as [E|NE]; [| reflexivity].
    unfold TST. cbn [fst]. destruct (stdg st m) eqn:SG; [| rewrite andb_false_r; reflexivity].
    destruct (PT m b Hin E SG) as (Q1 & _ & Ec & _). rewrite (proj2 Q1 eq_refl). destruct (_ <? 48); reflexivity.
  - set (CNT := zcount (fun mb : aptr * aptr => (m_sizeclass (MR st (fst mb)) =? c) && stdg st (fst mb)) (gmetas st)).
    transitivity (std_len c * CNT).
    + unfold CNT. rewrite zcount_eq_zsum, <- zsum_map_mul. apply zsum_map_le. intros [m b] Hin. unfold TST. cbn [fst].
      destruct (Z.eqb_spec (cf (m, b)) c) as [E|NE].
      * destruct (stdg st m) eqn:SG.
        -- destruct (PT m b Hin E SG) as (Q1 & Q2 & Ec & _). rewrite Ec, Z.eqb_refl. replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia). cbn.
           assert (NZ : m_maplen (MR st m) <> 0) by (intros Z0; apply Q1 in Z0; discriminate). rewrite (Q2 NZ). lia.
        -- rewrite !andb_false_r. lia.
      * assert (SL : 0 <= std_len c) by (unfold std_span, UNIT in TB3; nia). destruct ((m_sizeclass (MR st m) =? c) && stdg st m); nia.
    + apply Z.mul_le_mono_nonneg_l; [unfold std_span, UNIT in TB3; nia|]. apply Zdiv_le_lower_bound; [lia|].
      transitivity (gcnt st c); [| exact (aq_slots _ _ _ HAQ c Hc)].
      rewrite gcnt_gmetas. unfold CNT. rewrite zcount_eq_zsum, Z.mul_comm, <- zsum_map_mul. apply zsum_map_le. intros [m b] Hin. cbn [fst].
      destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [Ec|NE]; cbn [andb]; [| lia].
      destruct (stdg st m) eqn:SG; [| destruct (gfacts m b Hin) as ([? ?] & _); lia].
      destruct (PT m b Hin ltac:(unfold cf; cbn; rewrite Ec; replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity) SG) as (_ & _ & _ & Ecnt). rewrite Ecnt. lia.
Qed.

Lemma TNS_bound : zsum (map TNS (gmetas st)) <= zsum (map (fun c => 160 * (S_ c + 4111)) classes).
Proof using X st L BL LS INV SI. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SI]).
  rewrite (zsum_by_class cf TNS (gmetas st) cf_range). apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (tab_basic_ok c Hc) as (TB1 & _). pose proof (qg_small _ _ _ SI c Hc) as SM.
  assert (NSN : 0 <= nsc st c).
  { unfold nsc. apply zsum_map_nonneg. intros [m b] Hin. destruct (_ && _); [| lia]. destruct (gfacts m b Hin) as ([? ?] & _). cbn. lia. }
  transitivity ((S_ c + 4111) * nsc st c); [| nia].
  unfold nsc. rewrite <- zsum_map_mul. apply zsum_map_le. intros [m b] Hin. unfold TNS, cls. cbn [fst].
  destruct (gfacts m b Hin) as (CNT & ML & _).
  unfold cf. cbn [fst]. destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48) as [LT|GE]; cbn [andb].
  - destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [E|NE]; cbn [andb].
    + destruct (stdg st m); cbn [negb]; [lia|].
      destruct (Z.eq_dec (m_maplen (MR st m)) 0) as [Z0|NZ]; [rewrite Z0; nia|].
      destruct (gmetas_ok m b Hin) as (ai & Hg & G). pose proof (qg_map _ _ _ SI b m ai Hg ltac:(lia) NZ) as QM. rewrite E in QM. nia.
    + replace (0 =? c) with (0 =? c) by reflexivity. destruct (Z.eqb_spec 0 c); [subst c; lia| lia].
  - destruct (0 =? c); destruct ((m_sizeclass (MR st m) =? c) && negb (stdg st m)); nia.
Qed.

Lemma meta_region_j rid r : s_regions st !! rid = Some r -> r_kind r = RKMeta ->
  1 <= j_of (rid, r) <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j_of (rid, r) * PGSZ.
Proof using X st BL SI. ltac2:(PinC.pin_clear [@X; @st; @BL; @SI]). apply (meta_region_jQ st); exact (qm_len _ _ _ SI).
  Qed.
Lemma meta_brk_bound : meta_bytes st + PGSZ * brk_pages st <= PGSZ * (5 * ncarved st / 101 + 8).
Proof using X st L BL LS INV SI. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SI; @IR]).
  pose proof (meta_brk_boundQ X st L IR (qm_brk _ _ _ SI) (qm_len _ _ _ SI) (qm_dist _ _ _ SI) (qm_shift _ _ _ SI)). unfold PGSZ in *. lia.
Qed.


Theorem regions_bound : x_pend X = None ->
  group_bytes st + meta_bytes st + PGSZ * brk_pages st + 3 * PGSZ <= PHI P + R63 BL + ORPH.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  intros HP. unfold PHI.
  pose proof group_bytes_le_groups as G1. rewrite split3 in G1.
  pose proof (T63_bound HP) as G2. pose proof TST_bound as G3. pose proof TNS_bound as G4. pose proof meta_brk_bound as G5.
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  assert (G6 : 5 * ncarved st / 101 <= 5 * NCAP P / 101) by (apply Z.div_le_mono; [lia|]; pose proof (aq_carved _ _ _ HAQ); lia).
  unfold PGSZ in *. lia.
Qed.

Theorem group_bytes_bound : x_pend X = None ->
  group_bytes st + PGSZ * (5 * NCAP P / 101 + 8) + 3 * PGSZ <= PHI P + R63 BL + ORPH.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  intros HP. unfold PHI.
  pose proof group_bytes_le_groups as G1. rewrite split3 in G1.
  pose proof (T63_bound HP) as G2. pose proof TST_bound as G3. pose proof TNS_bound as G4.
  unfold PGSZ in *. lia.
Qed.

Lemma brk_pages_nonneg : 0 <= brk_pages st.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IR]).
  unfold brk_pages, regions_l. apply zsum_map_nonneg. intros [rid r] Hin. cbn. apply mtl_in in Hin.
  pose proof (ir_shape _ _ _ IR _ _ Hin) as (_ & _ & L0 & _). destruct (r_kind r); try lia. apply Z.div_pos; unfold PGSZ; lia.
Qed.

Theorem ledger_bound : gm L + BB L <= group_bytes st + meta_bytes st + PGSZ * brk_pages st.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IR]).
  assert (E1 : zsum (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L)) = group_bytes st).
  { rewrite (zsum_map_perm _ _ _ (ir_groups _ _ _ IR)). rewrite map_map. unfold group_bytes, msum, regions_l. rewrite zsum_map_filter.
    apply zsum_map_ext. intros [rid r] _. cbn. destruct (r_kind r); try reflexivity. unfold mmap_len. rewrite round_up_pg_eq. reflexivity. }
  assert (E2 : zsum (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L)) = meta_bytes st).
  { rewrite (zsum_map_perm _ _ _ (ir_metas _ _ _ IR)). rewrite map_map. unfold meta_bytes, msum, regions_l. rewrite zsum_map_filter.
    apply zsum_map_ext. intros [rid r] Hin. apply mtl_in in Hin. cbn. destruct (r_kind r) eqn:K; try reflexivity.
    pose proof (ir_shape _ _ _ IR _ _ Hin) as (_ & _ & L0 & _ & _ & MK). destruct (MK ltac:(right; exact K)) as [AL _].
    apply mmap_len_of_aligned; [lia| unfold PGSZ in AL; exact AL]. }
  unfold gm. change (fold_right Z.add 0 (map (fun g : Z * Z => mmap_len g.2) (ld_groups L))) with (zsum (map (fun g : Z * Z => mmap_len (snd g)) (ld_groups L))).
  change (fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len m.1.2) (ld_metas L))) with (zsum (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) (ld_metas L))).
  rewrite E1, E2.
  assert (B0 : BB L <= PGSZ * brk_pages st); [| lia].
  pose proof brk_pages_nonneg as BP.
  assert (REG : forall b l, ld_brkreg L = Some (b, l) -> l <= PGSZ * brk_pages st).
  { intros b l H. apply (ir_brkreg _ _ _ IR) in H as (rid & r & Hr & K & _ & El).
    unfold brk_pages, regions_l. change (zsum (map ?f (map_to_list (s_regions st)))) with (msum f (s_regions st)).
    rewrite (msum_delete _ (s_regions st) rid r Hr). cbn. rewrite K, El.
    assert (NN : 0 <= msum (fun kr : N * region => match r_kind kr.2 with RKBrk => r_len kr.2 / PGSZ | _ => 0 end) (delete rid (s_regions st))).
    { apply msum_nonneg. intros q rq Hq. cbn. rewrite lookup_delete_Some in Hq. destruct Hq as [_ Hq].
      pose proof (ir_shape _ _ _ IR _ _ Hq) as (_ & _ & L0 & _). destruct (r_kind rq); try lia. apply Z.div_pos; unfold PGSZ; lia. }
    pose proof (ir_shape _ _ _ IR _ _ Hr) as (_ & _ & L0 & _ & _ & MK). destruct (MK ltac:(left; exact K)) as [AL _].
    pose proof (Z.div_mod l PGSZ ltac:(unfold PGSZ; lia)). rewrite <- El in *. unfold PGSZ in *. nia. }
  unfold BB. pose proof (ir_brk _ _ _ IR) as B. destruct (c_brk (s_ctx st)) as [| |rid off].
  - destruct B as [-> NB]. destruct (ld_brkreg L) as [[b l]|] eqn:E; [| unfold PGSZ; lia]. apply (REG b l eq_refl).
  - rewrite B. destruct (ld_brkreg L) as [[b l]|] eqn:E; [| unfold PGSZ; lia]. apply (REG b l eq_refl).
  - destruct B as [-> _]. destruct (ld_brkreg L) as [[b l]|] eqn:E; [| unfold PGSZ; lia]. apply (REG b l eq_refl).
Qed.

Theorem live_bound pbrk mo : x_pend X = None -> KL L pbrk mo -> LI L mo ->
  vm_live_bytes (m_vmmaps mo) + 3 * PGSZ <= PHI P + R63 BL + ORPH.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  intros HP HK HL. apply LI_elim in HL. pose proof (regions_bound HP). pose proof ledger_bound. lia.
Qed.
End BOUND.
End LB_Bound.

Module LB_XferF.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MI_Shadow
  MallocngStepsAndInvariant_Free.MI_Read MallocngInvariant_MGeom.MI_Pres1 MallocngInvariant_MGeom.MI_Pres2 MI_Pres3
  MI_Pres4 MallocngStepsAndInvariant_Free.MI_WFree MI_WFree2 MallocngSteps.MI_WKill MallocngSteps.MI_WNtf MI_WNtf2
  LB_Tables LB_Inv LB_Sum LB_Bound LB_WNtf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma ncarved_dom st1 st2 : (forall m, s_metas st2 !! m <> None <-> s_metas st1 !! m <> None) -> ncarved st2 = ncarved st1.
Proof.
  intros H. unfold ncarved, zlen. rewrite !length_map_to_list. f_equal. rewrite <- !size_dom. apply set_size_proper.
  apply set_equiv. intros m. rewrite !elem_of_dom, <- !not_eq_None_Some. apply H.
Qed.


Section XFERF.
Variables (X1 X2 : extras) (st1 st2 : mstate) (L1 L2 : mled) (BL : list blk) (LS1 LS2 : lhead -> list aptr) (P : Z -> Z).
Variable ex : option aptr.
Hypothesis INV1 : INVL X1 st1 L1 BL LS1.
Hypothesis INV2 : INVL X2 st2 L2 BL LS2.
Hypothesis IDLE : x_idle X2 = x_idle X1.
Hypothesis F : FFR st1 st2.
Hypothesis HAQ : AQ st1 BL P.
Hypothesis S_cls : forall k, In k BL -> exists m i, s_slots st1 !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st1 m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st1 m) \/ size_to_class (bsize k) = m_sizeclass (MR st1 m) - 1))
      /\ (m_sizeclass (MR st1 m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st1 m) * 4096 = round_up_pg (bsize k + IB + UNIT)).
Hypothesis S_mis : forall c, MIS st1 BL c <= 13.
Hypothesis S_map : forall b m ai, s_groups st1 !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st1 m) < 48 -> m_maplen (MR st1 m) <> 0 ->
      m_maplen (MR st1 m) * 4096 <= cnt_of (MR st1 m) * S_ (m_sizeclass (MR st1 m)) + 4111.
Hypothesis S_std : forall b m ai, s_groups st1 !! b = Some (mkGhdr (Some m) ai) -> stdg st1 m = true ->
      (m_maplen (MR st1 m) = 0 <-> std_nested (m_sizeclass (MR st1 m)) = true)
      /\ (m_maplen (MR st1 m) = 0 -> exists p i, s_slots st1 !! b = Some (p, i) /\ m_sizeclass (MR st1 p) = bighost (m_sizeclass (MR st1 m)))
      /\ (m_maplen (MR st1 m) <> 0 -> m_maplen (MR st1 m) * 4096 = std_len (m_sizeclass (MR st1 m))).
Hypothesis S_small : forall c, 0 <= c < 48 -> nsc st1 c < 160.
Hypothesis S_63 : forall b m ai, s_groups st1 !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st1 m) = 63 -> Some m <> ex ->
      In (slot_start' (MR st1 m) 0) (map bslot BL).
Hypothesis S_host : forall b m ai p i, s_groups st1 !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st1 m) = 0 ->
      s_slots st1 !! b = Some (p, i) -> m_sizeclass (MR st1 p) <= 23.
Hypothesis S_leak : forall m mr, s_metas st1 !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X1).
Hypothesis S_pages : 101 * apages st1 <= ncarved st1 + c_avail_meta_count (s_ctx st1).
Hypothesis S_brk : forall rid r, s_regions st1 !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st1.
Hypothesis S_len : forall rid r, s_regions st1 !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st1) /\ r_len r = 2 ^ j * PGSZ.
Hypothesis S_dist : forall rid1 rid2 r1 r2, s_regions st1 !! rid1 = Some r1 -> s_regions st1 !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2.
Hypothesis S_shift : 1 <= c_meta_alloc_shift (s_ctx st1) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st1) - 1) <= 2 * ncarved st1 + 101.
Hypothesis EXGONE : forall b m ai, ex = Some m -> s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> False.

Let IM2 : inv_M X2 st2 LS2 := proj1 (proj2 (proj2 INV2)).
Let IG2 : inv_G X2 st2 LS2 := proj1 (proj2 (proj2 (proj2 (proj2 INV2)))).
Let IS2 : inv_S X2 st2 BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV2))))).

Lemma x_geom m b : hosts st2 b m -> geom (MR st2 m) = geom (MR st1 m).
Proof using X2 st1 st2 L2 BL LS2 INV2 F. ltac2:(PinC.pin_clear [@X2; @st1; @st2; @L2; @BL; @LS2; @INV2; @F; @IM2]).
  intros Hh. destruct (ffr_meta _ _ F m) as [E|[Z2 _]]; [exact E|]. exfalso.
  rewrite (hosts_mem _ _ _ IM2 _ _ Hh) in Z2. discriminate.
Qed.

Lemma x_MR m b : hosts st2 b m ->
  m_mem (MR st2 m) = m_mem (MR st1 m) /\ m_sizeclass (MR st2 m) = m_sizeclass (MR st1 m) /\ m_last_idx (MR st2 m) = m_last_idx (MR st1 m)
  /\ m_maplen (MR st2 m) = m_maplen (MR st1 m) /\ get_stride (MR st2 m) = get_stride (MR st1 m)
  /\ (forall i, slot_start' (MR st2 m) i = slot_start' (MR st1 m) i) /\ cnt_of (MR st2 m) = cnt_of (MR st1 m).
Proof using X2 st1 st2 L2 BL LS2 INV2 F. ltac2:(PinC.pin_clear [@X2; @st1; @st2; @L2; @BL; @LS2; @INV2; @F]).
  intros Hh. pose proof (x_geom m b Hh) as G. pose proof (geom_stride _ _ G) as S. unfold geom in G. inversion G.
  unfold slot_start', cnt_of. rewrite S, H0, H2. repeat split; auto.
Qed.

Lemma x_group b m ai : s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> exists ai1, s_groups st1 !! b = Some (mkGhdr (Some m) ai1).
Proof using st1 st2 F. ltac2:(PinC.pin_clear [@st1; @st2; @F]).
  intros H. destruct (ffr_groups _ _ F _ _ H) as ([gm gai] & H1 & E). cbn in E. subst gm. exists gai. exact H1.
Qed.

Lemma x_slot s m i : s_slots st2 !! s = Some (m, i) -> s_slots st1 !! s = Some (m, i) /\ exists b, hosts st2 b m.
Proof using X2 st1 st2 L2 BL LS2 INV2 F. ltac2:(PinC.pin_clear [@X2; @st1; @st2; @L2; @BL; @LS2; @INV2; @F; @IS2]).
  intros H. split; [exact (ffr_slots _ _ F _ _ H)|]. destruct (is_valid _ _ _ IS2 _ _ _ H) as ([b Hb] & _). exists b. exact Hb.
Qed.

Lemma x_slotcls k : In k BL -> slotcls st2 (bslot k) = slotcls st1 (bslot k).
Proof using X2 st1 st2 L2 BL LS2 INV2 F. ltac2:(PinC.pin_clear [@X2; @st1; @st2; @L2; @BL; @LS2; @INV2; @F; @IS2]).
  intros Hk. destruct (is_blocks _ _ _ IS2 k Hk) as (m & i & Hs & _). unfold slotcls. rewrite Hs.
  destruct (x_slot _ _ _ Hs) as [Hs1 [b Hb]]. rewrite Hs1. unfold cls. destruct (x_MR m b Hb) as (_ & E & _). rewrite E. reflexivity.
Qed.

Lemma x_gmetas m b : In (m, b) (gmetas st2) -> In (m, b) (gmetas st1) /\ hosts st2 b m.
Proof using st1 st2 F. ltac2:(PinC.pin_clear [@st1; @st2; @F]).
  intros H. apply gmetas_in in H as [ai H]. destruct (x_group _ _ _ H) as [ai1 H1]. split; [apply gmetas_in; exists ai1; exact H1| exists ai; exact H].
Qed.

Lemma dec_pair2 : forall x y : aptr * aptr, {x = y} + {x <> y}.
Proof using . ltac2:(PinC.pin_clear []). intros x y. apply (decide (x = y)). Qed.

Lemma x_sum_le (F1 F2 : aptr * aptr -> Z) :
  (forall m b, In (m, b) (gmetas st2) -> hosts st2 b m -> F2 (m, b) <= F1 (m, b)) ->
  (forall mb, In mb (gmetas st1) -> 0 <= F1 mb) ->
  zsum (map F2 (gmetas st2)) <= zsum (map F1 (gmetas st1)).
Proof using st1 st2 F. ltac2:(PinC.pin_clear [@st1; @st2; @F]).
  intros HF HP. apply (zsum_inj_le dec_pair2 F2 F1 (fun x => x)); [apply gmetas_nodup| | auto| exact HP].
  intros [m b] Hin. destruct (x_gmetas m b Hin) as [H1 Hh]. split; [exact H1| exact (HF m b Hin Hh)].
Qed.

Theorem SINV_xfer : SINV X2 st2 BL /\ AQ st2 BL P /\ (forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c) /\ ncarved st2 = ncarved st1.
Proof using X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex INV1 INV2 IDLE F HAQ S_cls S_mis S_map S_std S_small S_63 S_host S_leak
  S_pages S_brk S_len S_dist S_shift EXGONE. ltac2:(PinC.pin_clear [@X1; @X2; @st1; @st2; @L1; @L2; @BL; @LS1; @LS2; @P;
  @ex; @INV1; @INV2; @IDLE; @F; @HAQ; @S_cls; @S_mis; @S_map; @S_std; @S_small; @S_63; @S_host; @S_leak; @S_pages;
  @S_brk; @S_len; @S_dist; @S_shift; @EXGONE; @IS2; @IG2]).
  pose proof (ncarved_dom st1 st2 (ffr_dom _ _ F)) as NC.
  pose proof INV1 as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  assert (GC : forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c).
  { intros c Hc. rewrite !gcnt_gmetas. apply x_sum_le.
    - intros m b Hin Hh. cbn. destruct (x_MR m b Hh) as (_ & E2 & _ & _ & _ & _ & E7). rewrite E2, E7. lia.
    - intros [m b] Hin. cbn. destruct (gfacts _ _ _ _ _ INV1 m b Hin) as ([? ?] & _). destruct (_ =? _); lia. }
  assert (NS : forall c, nsc st2 c <= nsc st1 c).
  { intros c. unfold nsc. apply x_sum_le.
    - intros m b Hin Hh. cbn. destruct (x_MR m b Hh) as (_ & E2 & _ & _ & E5 & _ & E7). unfold cls, stdg, cls. rewrite E2, E7, E5. lia.
    - intros [m b] Hin. cbn. destruct (gfacts _ _ _ _ _ INV1 m b Hin) as ([? ?] & _). destruct (_ && _); lia. }
  assert (AP : apages st2 = apages st1).
  { unfold apages, regions_l. rewrite (ffr_regions _ _ F). apply zsum_map_ext. intros [rid r] _. cbn.
    unfold frontier. rewrite (ffr_amas _ _ F). reflexivity. }
  split; [| split; [| split; [exact GC| exact NC]]].
  - constructor.
    + intros k Hk. destruct (is_blocks _ _ _ IS2 k Hk) as (m & i & Hs & _). exists m, i. split; [exact Hs|].
      destruct (x_slot _ _ _ Hs) as [Hs1 [b Hb]]. destruct (x_MR m b Hb) as (_ & E2 & _ & E4 & _).
      destruct (S_cls k Hk) as (m1 & i1 & Hs1' & C1 & C2). rewrite Hs1 in Hs1'. assert (m1 = m) by congruence. subst m1.
      rewrite E2, E4. auto.
    + intros c. etransitivity; [| apply (S_mis c)]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k Hk. rewrite (x_slotcls k Hk). reflexivity.
    + intros b m ai Hg Hc Hml. destruct (x_group _ _ _ Hg) as [ai1 Hg1]. destruct (x_MR m b (ex_intro _ ai Hg)) as (_ & E2 & _ & E4 & _ & _ & E7).
      rewrite E2, E4, E7 in *. exact (S_map _ _ _ Hg1 Hc Hml).
    + intros b m ai Hg SG. destruct (x_group _ _ _ Hg) as [ai1 Hg1]. destruct (x_MR m b (ex_intro _ ai Hg)) as (_ & E2 & _ & E4 & E5 & _ & E7).
      assert (SG1 : stdg st1 m = true) by (unfold stdg, cls in SG |- *; rewrite <- E2, <- E5, <- E7; exact SG).
      destruct (S_std _ _ _ Hg1 SG1) as (Q1 & Q2 & Q3). rewrite E2, E4. split; [exact Q1|]. split; [| exact Q3].
      intros Z0. destruct (g_nest _ _ _ _ _ _ (ig_ok _ _ _ IG2 _ _ _ Hg) ltac:(rewrite E4; exact Z0)) as (p & i & Hs & _).
      exists p, i. split; [exact Hs|]. destruct (x_slot _ _ _ Hs) as [Hs1 [bp Hp]]. destruct (Q2 Z0) as (p1 & i1 & Hs1' & Ep).
      rewrite Hs1 in Hs1'. assert (p1 = p) by congruence. subst p1. destruct (x_MR p bp Hp) as (_ & Ep2 & _). rewrite Ep2. exact Ep.
    + intros c Hc. pose proof (NS c). pose proof (S_small c Hc). lia.
    + intros b m ai Hg Hc. destruct (x_group _ _ _ Hg) as [ai1 Hg1]. destruct (x_MR m b (ex_intro _ ai Hg)) as (_ & E2 & _ & _ & _ & E6 & _).
      rewrite (E6 0). apply (S_63 _ _ _ Hg1); [rewrite <- E2; exact Hc|]. intros E. exact (EXGONE _ _ _ (eq_sym E) Hg).
    + intros b m ai p i Hg Z0 Hs. destruct (x_group _ _ _ Hg) as [ai1 Hg1]. destruct (x_MR m b (ex_intro _ ai Hg)) as (_ & _ & _ & E4 & _).
      destruct (x_slot _ _ _ Hs) as [Hs1 [bp Hp]]. destruct (x_MR p bp Hp) as (_ & Ep2 & _). rewrite Ep2.
      apply (S_host b m ai1 p i Hg1); [rewrite <- E4; exact Z0| exact Hs1].
    + intros m mr Hm Z0. destruct (ffr_meta _ _ F m) as [G|[_ N2]]; [| left; unfold MR, get_meta_rec in N2; rewrite Hm in N2; exact N2].
      assert (Hm1 : s_metas st1 !! m <> None) by (apply (ffr_dom _ _ F); rewrite Hm; discriminate).
      destruct (s_metas st1 !! m) as [mr1|] eqn:E1; [| congruence].
      unfold geom, MR, get_meta_rec in G. rewrite Hm, E1 in G. cbn in G.
      assert (Z1 : m_mem mr1 = None) by congruence.
      destruct (S_leak m mr1 E1 Z1) as [N1|I1]; [| right; rewrite IDLE; exact I1].
      destruct (ffr_keepq _ _ F m ltac:(unfold MR, get_meta_rec; rewrite E1; exact Z1) ltac:(unfold MR, get_meta_rec; rewrite E1; exact N1)) as [_ N2].
      left. unfold MR, get_meta_rec in N2. rewrite Hm in N2. exact N2.
    + rewrite AP, NC, (ffr_amc _ _ F). exact S_pages.
    + intros rid r Hr K. rewrite NC. rewrite (ffr_regions _ _ F) in Hr. exact (S_brk rid r Hr K).
    + intros rid r Hr K. rewrite (ffr_shift _ _ F). rewrite (ffr_regions _ _ F) in Hr. exact (S_len rid r Hr K).
    + intros rid1 rid2 r1 r2 H1 H2 K1 K2 NE. rewrite (ffr_regions _ _ F) in H1, H2. exact (S_dist _ _ _ _ H1 H2 K1 K2 NE).
    + rewrite (ffr_shift _ _ F), NC. exact S_shift.
  - constructor.
    + exact (aq_live _ _ _ HAQ).
    + intros c Hc. pose proof (GC c Hc). pose proof (aq_slots _ _ _ HAQ c Hc). lia.
    + exact (aq_big _ _ _ HAQ).
    + rewrite NC. exact (aq_carved _ _ _ HAQ).
    + exact (aq_P _ _ _ HAQ).
    + exact (aq_pq _ _ _ HAQ).
Qed.
End XFERF.
End LB_XferF.

Module LB_QM.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree Malloc KInv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Pres3 MI_Pres4 MI_WFree2
  MallocngStepsAndInvariant_AllocMeta.MI_WAMeta LB_Tables LB_Inv LB_Sum LB_Bound LB_WNtf LB_XferF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Record SG (st : mstate) (BL : list blk) : Prop := mkSG {
  sg_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st m) \/ size_to_class (bsize k) = m_sizeclass (MR st m) - 1))
      /\ (m_sizeclass (MR st m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  sg_mis : forall c, MIS st BL c <= 13;
  sg_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) < 48 -> m_maplen (MR st m) <> 0 ->
      m_maplen (MR st m) * 4096 <= cnt_of (MR st m) * S_ (m_sizeclass (MR st m)) + 4111;
  sg_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> stdg st m = true ->
      (m_maplen (MR st m) = 0 <-> std_nested (m_sizeclass (MR st m)) = true)
      /\ (m_maplen (MR st m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = bighost (m_sizeclass (MR st m)))
      /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len (m_sizeclass (MR st m)));
  sg_small : forall c, 0 <= c < 48 -> nsc st c < 160;
  sg_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) = 63 ->
      In (slot_start' (MR st m) 0) (map bslot BL);
  sg_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (MR st p) <= 23
}.

Record QM (X : extras) (st : mstate) (d : Z) : Prop := mkQM {
  qmm_leak : forall m mr, s_metas st !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X);
  qmm_pages : 101 * apages st <= ncarved st + c_avail_meta_count (s_ctx st) + d;
  qmm_brk : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st;
  qmm_len : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j * PGSZ;
  qmm_dist : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2;
  qmm_shift : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= 2 * ncarved st + 101
}.

Lemma SINV_split X st BL : SINV X st BL <-> SG st BL /\ QM X st 0.
Proof.
  split.
  - intros S. destruct S. split; constructor; auto. lia.
  - intros [G Q]. destruct G, Q. constructor; auto. lia.
Qed.

Lemma QM_X X X' st d : x_idle X' = x_idle X -> QM X st d -> QM X' st d.
Proof. intros E Q. destruct Q. constructor; auto. rewrite E. auto. Qed.

Lemma QM_mono X st d d' : d <= d' -> QM X st d -> QM X st d'.
Proof. intros Hd Q. destruct Q. constructor; auto. lia. Qed.


Lemma SG_frame st st1 BL :
  s_groups st1 = s_groups st -> s_slots st1 = s_slots st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) ->
  (forall s m i, s_slots st !! s = Some (m, i) -> exists b, hosts st b m) ->
  SG st BL -> SG st1 BL.
Proof.
  intros EG ES GEO SV S.
  assert (GM : forall m, (exists b, hosts st b m) ->
     m_sizeclass (MR st1 m) = m_sizeclass (MR st m) /\ m_maplen (MR st1 m) = m_maplen (MR st m)
     /\ get_stride (MR st1 m) = get_stride (MR st m) /\ cnt_of (MR st1 m) = cnt_of (MR st m)
     /\ (forall i, slot_start' (MR st1 m) i = slot_start' (MR st m) i) /\ stdg st1 m = stdg st m).
  { intros m Hm. pose proof (GEO m Hm) as G. pose proof (geom_stride _ _ G) as STR. unfold geom in G. inversion G.
    unfold cnt_of, slot_start', stdg, cls, cnt_of. rewrite STR, H0, H1, H2, H3. repeat split; reflexivity. }
  assert (HG : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> exists b', hosts st b' m) by (intros b m ai H; exists b, ai; exact H).
  assert (SCL : forall s, slotcls st1 s = slotcls st s).
  { intros s. unfold slotcls, cls. rewrite ES. destruct (s_slots st !! s) as [[m i]|] eqn:E; [| reflexivity].
    destruct (GM m (SV _ _ _ E)) as (E1 & _). rewrite E1. reflexivity. }
  destruct S as [S1 S2 S3 S4 S5 S6 S7]. constructor.
  - intros k Hk. destruct (S1 k Hk) as (m & i & Hs & C1 & C2). exists m, i. rewrite ES.
    destruct (GM m (SV _ _ _ Hs)) as (E1 & E2 & _). rewrite E1, E2. auto.
  - intros c. etransitivity; [| apply (S2 c)]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m ai Hb. rewrite EG in Hb. destruct (GM m (HG _ _ _ Hb)) as (E1 & E2 & E3 & E4 & _). rewrite E1, E2, E4. exact (S3 _ _ _ Hb).
  - intros b m ai Hb. rewrite EG in Hb. destruct (GM m (HG _ _ _ Hb)) as (E1 & E2 & E3 & E4 & E5 & E6). rewrite E6, E1, E2, ES.
    intros SD. destruct (S4 _ _ _ Hb SD) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p & i & Hs & Ep). exists p, i. split; [exact Hs|].
    destruct (GM p (SV _ _ _ Hs)) as (Ep1 & _). rewrite Ep1. exact Ep.
  - intros c Hc. replace (nsc st1 c) with (nsc st c); [exact (S5 c Hc)|].
    unfold nsc, gmetas, groups_l. rewrite EG. apply zsum_map_ext. intros mb Hin.
    apply in_flat_map in Hin as ([b h] & Hbh & Hmb). apply mtl_in in Hbh. destruct h as [[m'|] ai]; cbn in Hmb; [| destruct Hmb].
    destruct Hmb as [Hmb|[]]. subst mb. cbn. unfold cls. destruct (GM m' (HG _ _ _ Hbh)) as (E1 & _ & _ & E4 & _ & E6). rewrite E1, E4, E6. reflexivity.
  - intros b m ai Hb. rewrite EG in Hb. destruct (GM m (HG _ _ _ Hb)) as (E1 & _ & _ & _ & E5 & _). rewrite E1, (E5 0). exact (S6 _ _ _ Hb).
  - intros b m ai p i Hb. rewrite EG in Hb. rewrite ES. intros Z0 Hs. destruct (GM m (HG _ _ _ Hb)) as (_ & E2 & _). rewrite E2 in Z0.
    destruct (GM p (SV _ _ _ Hs)) as (Ep1 & _). rewrite Ep1. exact (S7 _ _ _ _ _ Hb Z0 Hs).
Qed.


Lemma group_bytes_ext st st1 : s_regions st1 = s_regions st -> group_bytes st1 = group_bytes st.
Proof. intros E. unfold group_bytes, regions_l. rewrite E. reflexivity. Qed.
Lemma meta_bytes_ext st st1 : s_regions st1 = s_regions st -> meta_bytes st1 = meta_bytes st.
Proof. intros E. unfold meta_bytes, regions_l. rewrite E. reflexivity. Qed.
Lemma brk_pages_ext st st1 : s_regions st1 = s_regions st -> brk_pages st1 = brk_pages st.
Proof. intros E. unfold brk_pages, regions_l. rewrite E. reflexivity. Qed.
Lemma apages_ext st st1 : s_regions st1 = s_regions st -> c_avail_meta_areas (s_ctx st1) = c_avail_meta_areas (s_ctx st) -> apages st1 = apages st.
Proof. intros E C. unfold apages, regions_l, frontier. rewrite E, C. reflexivity. Qed.
Lemma ncarved_ext st st1 : s_metas st1 = s_metas st -> ncarved st1 = ncarved st.
Proof. intros E. unfold ncarved. rewrite E. reflexivity. Qed.

Lemma ncarved_insert_fresh st m v : s_metas st !! m = None -> ncarved (Malloc.set_metas (<[m := v]> (s_metas st)) st) = ncarved st + 1.
Proof.
  intros H. unfold ncarved. cbn. unfold zlen. rewrite (Permutation_length (mtl_insert (s_metas st) m v H)). cbn. lia.
Qed.
Lemma ncarved_insert_old st m v v0 : s_metas st !! m = Some v0 -> ncarved (Malloc.set_metas (<[m := v]> (s_metas st)) st) = ncarved st.
Proof.
  intros H. unfold ncarved. cbn. unfold zlen. rewrite (Permutation_length (mtl_insert_old (s_metas st) m v v0 H)).
  rewrite (Permutation_length (mtl_delete (s_metas st) m v0 H)). reflexivity.
Qed.
Lemma ncarved_upd_meta_old st m f : s_metas st !! m <> None -> ncarved (upd_meta m f st) = ncarved st.
Proof.
  intros H. destruct (s_metas st !! m) as [v0|] eqn:E; [| congruence].
  unfold upd_meta, put_meta. apply (ncarved_insert_old st m _ v0 E).
Qed.
Lemma ncarved_upd_meta_fresh st m f : s_metas st !! m = None -> ncarved (upd_meta m f st) = ncarved st + 1.
Proof. intros H. unfold upd_meta, put_meta. apply (ncarved_insert_fresh st m _ H). Qed.
Lemma ncarved_nonneg st : 0 <= ncarved st.
Proof. unfold ncarved. apply zlen_nonneg. Qed.

Definition apF (st : mstate) (kr : N * region) : Z := if is_metakind_b (snd kr) then frontier st (fst kr) (snd kr) / PGSZ - 1 else 0.
Lemma apages_msum st : apages st = msum (apF st) (s_regions st).
Proof. reflexivity. Qed.
Definition mbF (kr : N * region) : Z := match r_kind (snd kr) with RKMeta => r_len (snd kr) | _ => 0 end.
Lemma meta_bytes_msum st : meta_bytes st = msum mbF (s_regions st).
Proof. reflexivity. Qed.
Definition bpF (kr : N * region) : Z := match r_kind (snd kr) with RKBrk => r_len (snd kr) / PGSZ | _ => 0 end.
Lemma brk_pages_msum st : brk_pages st = msum bpF (s_regions st).
Proof. reflexivity. Qed.
Definition gbF (kr : N * region) : Z := match r_kind (snd kr) with RKGroup => round_up_pg (r_len (snd kr)) | _ => 0 end.
Lemma group_bytes_msum st : group_bytes st = msum gbF (s_regions st).
Proof. reflexivity. Qed.


Lemma apF_nonneg_inv X st L kr : inv_R X st L -> s_regions st !! fst kr = Some (snd kr) -> 0 <= apF st kr.
Proof.
  intros IR H. unfold apF. destruct kr as [rid r]. cbn in H |- *.
  destruct (is_metakind_b r) eqn:K; [| lia].
  assert (FR : PGSZ <= frontier st rid r).
  { unfold is_metakind_b in K. destruct (r_kind r) eqn:Kr; try discriminate.
    - rewrite (ir_brkfront _ _ _ IR _ _ H Kr). pose proof (ir_shape _ _ _ IR _ _ H) as (_ & _ & _ & _ & _ & MK). destruct (MK ltac:(left; exact Kr)). unfold PGSZ in *. lia.
    - exact (proj1 (proj1 (proj2 (ir_metalen _ _ _ IR _ _ H Kr)))). }
  unfold PGSZ in *. apply Z.lt_le_pred || idtac. assert (1 <= frontier st rid r / 4096) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

Lemma apages_adv X st L rid off r :
  inv_R X st L -> c_avail_meta_areas (s_ctx st) = Some (rid, off) -> s_regions st !! rid = Some r -> is_metakind r -> off mod PGSZ = 0 ->
  apages (adv st (rid, off)) = apages st + 1.
Proof.
  intros IR HC Hr MK OM. rewrite !apages_msum.
  change (s_regions (adv st (rid, off))) with (s_regions st).
  rewrite (msum_delete (apF (adv st (rid, off))) (s_regions st) rid r Hr), (msum_delete (apF st) (s_regions st) rid r Hr).
  assert (E : msum (apF (adv st (rid, off))) (delete rid (s_regions st)) = msum (apF st) (delete rid (s_regions st))).
  { apply msum_ext. intros q rq Hq. rewrite lookup_delete_Some in Hq. destruct Hq as [NE _]. unfold apF, frontier, adv. cbn. rewrite HC.
    destruct (N.eqb_spec rid q); [congruence| reflexivity]. }
  rewrite E. unfold apF. cbn [fst snd]. replace (is_metakind_b r) with true.
  2:{ unfold is_metakind_b. destruct MK as [K|K]; rewrite K; reflexivity. }
  unfold frontier, adv. cbn. rewrite HC, N.eqb_refl.
  unfold PGSZ in *. replace ((off + 4096) / 4096) with (off / 4096 + 1); [lia|]. rewrite <- (Z.div_add off 1 4096) by lia. f_equal. all: try lia.
Qed.

Lemma apages_full X st L : inv_R X st L -> c_avail_meta_area_count (s_ctx st) = 0 ->
  apages st = msum (fun kr => if is_metakind_b (snd kr) then r_len (snd kr) / PGSZ - 1 else 0) (s_regions st).
Proof.
  intros IR HC. rewrite apages_msum. apply msum_ext. intros q rq Hq. unfold apF. cbn. rewrite (frontier_full X st L q rq IR HC Hq). reflexivity.
Qed.

Lemma apages_ge_region X st L rid r : inv_R X st L -> s_regions st !! rid = Some r -> is_metakind r ->
  frontier st rid r / PGSZ - 1 <= apages st.
Proof.
  intros IR Hr MK. rewrite apages_msum, (msum_delete (apF st) (s_regions st) rid r Hr).
  assert (NN : 0 <= msum (apF st) (delete rid (s_regions st))).
  { apply msum_nonneg. intros q rq Hq. rewrite lookup_delete_Some in Hq. destruct Hq as [_ Hq]. apply (apF_nonneg_inv X st L (q, rq) IR Hq). }
  unfold apF at 1. cbn [fst snd]. replace (is_metakind_b r) with true; [lia|]. unfold is_metakind_b. destruct MK as [K|K]; rewrite K; reflexivity.
Qed.

Lemma apages_nonneg X st L : inv_R X st L -> 0 <= apages st.
Proof. intros IR. rewrite apages_msum. apply msum_nonneg. intros q rq Hq. apply (apF_nonneg_inv X st L (q, rq) IR Hq). Qed.

Lemma exhausted_shift X st L d : inv_R X st L -> QM X st d ->
  c_avail_meta_area_count (s_ctx st) = 0 -> c_avail_meta_count (s_ctx st) = 0 -> d <= 0 ->
  1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= ncarved st.
Proof.
  intros IR Q HC HK Hd HS.
  destruct (ir_shift _ _ _ IR) as [S0 [SZ|(rid & r & Hr & K & E)]]; [lia|].
  pose proof (apages_ge_region X st L rid r IR Hr ltac:(right; exact K)) as G.
  rewrite (frontier_full X st L rid r IR HC Hr), E in G. unfold PGSZ in G. rewrite Z.div_mul in G by lia.
  pose proof (qmm_pages _ _ _ Q) as QP. rewrite HK in QP. nia.
Qed.

Lemma exhausted_brk X st L d rid r : inv_R X st L -> QM X st d ->
  c_avail_meta_area_count (s_ctx st) = 0 -> c_avail_meta_count (s_ctx st) = 0 -> d <= 0 ->
  s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 1) <= ncarved st.
Proof.
  intros IR Q HC HK Hd Hr K.
  pose proof (apages_ge_region X st L rid r IR Hr ltac:(left; exact K)) as G.
  rewrite (frontier_full X st L rid r IR HC Hr) in G.
  pose proof (qmm_pages _ _ _ Q) as QP. rewrite HK in QP. nia.
Qed.


Lemma MR_of_lookup st x mr : s_metas st !! x = Some mr -> MR st x = mr.
Proof. intros H. unfold MR, get_meta_rec. rewrite H. reflexivity. Qed.

Lemma geom_data' r r' : data_of r' = data_of r -> geom r' = geom r.
Proof. apply geom_data. Qed.

Lemma am_reuse_q X st L BL LS m rest d :
  INVL X st L BL LS -> LS LFree = m :: rest -> QM X st d ->
  let st1 := dequeue LFree m st in
  QM (xidle X (m :: x_idle X)) st1 d /\ ncarved st1 = ncarved st /\ s_regions st1 = s_regions st /\ apages st1 = apages st
  /\ (forall x, data_of (MR st1 x) = data_of (MR st x)).
Proof.
  intros INV HL Q. cbn zeta.
  assert (Hm : In m (LS LFree)) by (rewrite HL; left; reflexivity).
  pose proof (listed_present X st L BL LS INV m LFree Hm) as Pm.
  pose proof (listed_next X st L BL LS INV m LFree Hm) as Nm.
  assert (RG : s_regions (dequeue LFree m st) = s_regions st) by apply s_regions_dequeue.
  assert (AP : apages (dequeue LFree m st) = apages st) by (apply apages_ext; [exact RG| apply c_avail_meta_areas_dequeue]).
  assert (DOM : forall x, s_metas (dequeue LFree m st) !! x <> None <-> s_metas st !! x <> None).
  { intros x. split; [| apply dequeue_keys_mono]. intros H. destruct (dequeue_keys LFree m st x H) as [H'|[->|[Hp|Hn]]]; [exact H'| exact Pm| |].
    - apply (listed_present X st L BL LS INV x LFree). exact (prev_listed X st L BL LS INV LFree m x Hm Hp).
    - apply (listed_present X st L BL LS INV x LFree). exact (next_listed X st L BL LS INV LFree m x Hm Hn). }
  pose proof (ncarved_dom st (dequeue LFree m st) DOM) as NC.
  pose proof (dequeue_data LFree m st) as DD.
  split; [| split; [exact NC| split; [exact RG| split; [exact AP| exact DD]]]].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor.
  - intros x mr Hx Z0. destruct (aptr_eq_dec x m) as [->|NE]; [right; left; reflexivity|].
    assert (Px : s_metas st !! x <> None) by (apply DOM; rewrite Hx; discriminate).
    destruct (s_metas st !! x) as [mr0|] eqn:E0; [| congruence].
    pose proof (DD x) as Dx. rewrite (MR_of_lookup _ _ _ Hx), (MR_of_lookup _ _ _ E0) in Dx. apply data_of_eq in Dx as (Em & _).
    destruct (Q1 x mr0 E0 ltac:(congruence)) as [N0|I0]; [| right; right; exact I0]. left.
    pose proof (dequeue_next LFree m st x) as DN. rewrite (MR_of_lookup _ _ _ Hx), (MR_of_lookup _ _ _ E0) in DN.
    rewrite DN. destruct (aptr_eqb_spec x m) as [E|_]; [congruence|].
    destruct (optr_eqb (m_next (MR st m)) (Some m)); [exact N0|]. destruct (optr_eqb (m_prev (MR st m)) (Some x)); [exact Nm| exact N0].
  - rewrite AP, NC, c_avail_meta_count_dequeue. exact Q2.
  - rewrite RG, NC. exact Q3.
  - rewrite RG, c_meta_alloc_shift_dequeue. exact Q4.
  - rewrite RG. exact Q5.
  - rewrite c_meta_alloc_shift_dequeue, NC. exact Q6.
Qed.

Lemma carve_rest_q s p :
  s_regions (carve_rest s p) = s_regions s /\ s_metas (carve_rest s p) = s_metas s
  /\ c_avail_meta_areas (s_ctx (carve_rest s p)) = c_avail_meta_areas (s_ctx s)
  /\ c_avail_meta_count (s_ctx (carve_rest s p)) = NSLOTS
  /\ c_meta_alloc_shift (s_ctx (carve_rest s p)) = c_meta_alloc_shift (s_ctx s)
  /\ c_avail_meta_area_count (s_ctx (carve_rest s p)) = c_avail_meta_area_count (s_ctx s).
Proof. unfold carve_rest. destruct (c_meta_area_tail (ctx s)); cbn; repeat split; reflexivity. Qed.

Lemma QM_carve_rest X s p d : QM X s d -> c_avail_meta_count (s_ctx s) = 0 -> d <= 101 -> QM X (carve_rest s p) 0.
Proof.
  intros Q HC Hd. destruct (carve_rest_q s p) as (R1 & R2 & R3 & R4 & R5 & R6).
  pose proof (ncarved_ext s (carve_rest s p) R2) as NC. pose proof (apages_ext s (carve_rest s p) R1 R3) as AP.
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?R1, ?R2, ?R4, ?R5, ?NC, ?AP; auto.
  rewrite HC in Q2. unfold NSLOTS. lia.
Qed.

Lemma QM_adv X st L rid off r d : inv_R X st L -> c_avail_meta_areas (s_ctx st) = Some (rid, off) ->
  s_regions st !! rid = Some r -> is_metakind r -> off mod PGSZ = 0 ->
  QM X st d -> QM X (adv st (rid, off)) (d + 101).
Proof.
  intros IR HC Hr MK OM Q. pose proof (apages_adv X st L rid off r IR HC Hr MK OM) as AP.
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; cbn -[adv apages ncarved]; auto.
  change (ncarved (adv st (rid, off))) with (ncarved st). change (c_avail_meta_count (s_ctx (adv st (rid, off)))) with (c_avail_meta_count (s_ctx st)). rewrite AP. lia.
Qed.

Definition take_st (st : mstate) (m : aptr) : mstate :=
  upd_meta m (fun r => m_set_prev None (m_set_next None r))
    (upd_ctx (fun c => set_avail_meta (Some (aadd m META_SIZE)) (set_avail_meta_count (c_avail_meta_count c - 1) c)) st).

Lemma am_take_unfold {T} st m (k : mstate -> optr -> M T) bail :
  c_avail_meta (s_ctx st) = Some m -> am_take st k bail = k (take_st st m) (Some m).
Proof. intros H. unfold am_take, ctx. rewrite H. reflexivity. Qed.

Lemma take_fresh X st L BL LS m : INVL X st L BL LS -> 0 < c_avail_meta_count (s_ctx st) -> c_avail_meta (s_ctx st) = Some m ->
  s_metas st !! m = None.
Proof.
  intros INV HC Hm. destruct (ia_avail _ (proj1 (proj2 INV))) as [A1 A2]. destruct (A2 HC) as (a & _ & Ea & FREE).
  rewrite Hm in Ea. inversion Ea. apply FREE. lia.
Qed.

Lemma QM_take X st m d : s_metas st !! m = None -> QM X st d ->
  QM (xidle X (m :: x_idle X)) (take_st st m) d /\ ncarved (take_st st m) = ncarved st + 1
  /\ s_regions (take_st st m) = s_regions st /\ apages (take_st st m) = apages st
  /\ (forall x, x <> m -> MR (take_st st m) x = MR st x).
Proof.
  intros Hm Q.
  assert (NC : ncarved (take_st st m) = ncarved st + 1).
  { unfold take_st. rewrite ncarved_upd_meta_fresh; [reflexivity|]. rewrite s_metas_upd_ctx. exact Hm. }
  assert (RG : s_regions (take_st st m) = s_regions st) by reflexivity.
  assert (AP : apages (take_st st m) = apages st) by (apply apages_ext; reflexivity).
  assert (MRx : forall x, x <> m -> MR (take_st st m) x = MR st x).
  { intros x NE. unfold take_st, MR. rewrite get_meta_rec_upd. destruct (aptr_eqb_spec x m); [congruence|]. reflexivity. }
  split; [| auto].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?RG, ?NC, ?AP; auto.
  - intros x mr Hx Z0. unfold take_st in Hx. rewrite lookup_metas_upd in Hx. destruct (aptr_eqb_spec x m) as [->|NE].
    + right. left. reflexivity.
    + rewrite s_metas_upd_ctx in Hx. destruct (Q1 x mr Hx Z0) as [N0|I0]; [left; exact N0| right; right; exact I0].
  - unfold take_st. cbn -[apages ncarved take_st]. rewrite <- RG at 1 || idtac. cbn in Q2 |- *. lia.
  - intros rid r Hr K. specialize (Q3 rid r Hr K). lia.
  - intros HS. specialize (Q6 HS). cbn in HS, Q6 |- *. lia.
Qed.

Lemma msum_regions_insert_fresh (F : N * region -> Z) st rid r :
  s_regions st !! rid = None -> msum F (<[rid := r]> (s_regions st)) = F (rid, r) + msum F (s_regions st).
Proof. intros H. apply msum_insert. exact H. Qed.

Section NEWMETA_Q.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (r : Z) (d : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Hypothesis HK : c_avail_meta_count (s_ctx st) = 0.
Hypothesis Q : QM X st d.
Hypothesis Hd : d <= 0.
Let n : Z := Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)).
Let len : Z := n * PGSZ.
Let rid := s_next_rid st.
Let st2 := upd_ctx (fun c => set_meta_alloc_shift (c_meta_alloc_shift c + 1)
                              (set_avail_meta_area_count (n - 1) (set_avail_meta_areas (Some (rid, PGSZ)) c)))
                   (fst (new_region RKMeta r len st)).

Lemma nmq_regions : s_regions st2 = <[rid := mkRegion RKMeta r len]> (s_regions st).
Proof using st r. ltac2:(PinC.pin_clear [@st; @r]). reflexivity. Qed.

Lemma QM_new_meta :
  QM X st2 0 /\ ncarved st2 = ncarved st /\ apages st2 = apages st /\ group_bytes st2 = group_bytes st
  /\ meta_bytes st2 = meta_bytes st + len /\ brk_pages st2 = brk_pages st /\ (forall x, MR st2 x = MR st x)
  /\ c_meta_alloc_shift (s_ctx st2) = c_meta_alloc_shift (s_ctx st) + 1
  /\ (1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= ncarved st).
Proof using X st L BL LS r d INV Hcnt HK Q Hd. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @r; @d; @INV; @Hcnt; @HK;
  @Q; @Hd; @rid; @n; @st2; @len]).
  pose proof (proj1 INV) as IR. pose proof (nm_fresh X st L BL LS INV) as FR. fold rid in FR.
  destruct (nm_n X st L BL LS INV) as [En N2]. fold n in En, N2.
  pose proof (proj1 (ir_shift _ _ _ IR)) as S0.
  assert (NC : ncarved st2 = ncarved st) by reflexivity.
  assert (MRx : forall x, MR st2 x = MR st x) by reflexivity.
  assert (SH : c_meta_alloc_shift (s_ctx st2) = c_meta_alloc_shift (s_ctx st) + 1) by reflexivity.
  assert (EX : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= ncarved st).
  { intros HS. exact (exhausted_shift X st L d IR Q Hcnt HK Hd HS). }
  assert (AP : apages st2 = apages st).
  { rewrite !apages_msum, nmq_regions, (msum_regions_insert_fresh _ st rid _ FR).
    assert (Z0 : apF st2 (rid, mkRegion RKMeta r len) = 0).
    { unfold apF. cbn [fst snd is_metakind_b r_kind]. unfold frontier. cbn. fold rid. rewrite N.eqb_refl. reflexivity. }
    rewrite Z0, Z.add_0_l. apply msum_ext. intros q rq Hq. unfold apF. cbn [fst snd].
    rewrite (frontier_full X st L q rq IR Hcnt Hq). unfold frontier. cbn. fold rid.
    destruct (N.eqb_spec rid q) as [<-|]; [rewrite FR in Hq; discriminate| reflexivity]. }
  assert (GB : group_bytes st2 = group_bytes st).
  { rewrite !group_bytes_msum, nmq_regions, (msum_regions_insert_fresh _ st rid _ FR). unfold gbF at 1. cbn. lia. }
  assert (MB : meta_bytes st2 = meta_bytes st + len).
  { rewrite !meta_bytes_msum, nmq_regions, (msum_regions_insert_fresh _ st rid _ FR). unfold mbF at 1. cbn. lia. }
  assert (BP : brk_pages st2 = brk_pages st).
  { rewrite !brk_pages_msum, nmq_regions, (msum_regions_insert_fresh _ st rid _ FR). unfold bpF at 1. cbn. lia. }
  split; [| repeat split; auto].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor.
  - intros m mr Hm. exact (Q1 m mr Hm).
  - rewrite AP, NC. change (c_avail_meta_count (s_ctx st2)) with (c_avail_meta_count (s_ctx st)). lia.
  - intros q rq Hq K. rewrite NC. rewrite nmq_regions in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn in K. discriminate.
    + rewrite lookup_insert_ne in Hq by congruence. exact (Q3 q rq Hq K).
  - intros q rq Hq K. rewrite SH. rewrite nmq_regions in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn. exists (c_meta_alloc_shift (s_ctx st) + 1). split; [lia|].
      unfold len. rewrite En. reflexivity.
    + rewrite lookup_insert_ne in Hq by congruence. destruct (Q4 q rq Hq K) as (j & Hj & E). exists j. split; [lia| exact E].
  - intros q1 q2 r1 r2 H1 H2 K1 K2 NE. rewrite nmq_regions in H1, H2.
    assert (OLD : forall q rq, s_regions st !! q = Some rq -> r_kind rq = RKMeta -> r_len rq < len).
    { intros q rq Hq K. destruct (Q4 q rq Hq K) as (j & Hj & E). rewrite E. unfold len. rewrite En.
      apply Z.mul_lt_mono_pos_r; [unfold PGSZ; lia|]. apply Z.pow_lt_mono_r; lia. }
    destruct (N.eq_dec q1 rid) as [->|NE1]; destruct (N.eq_dec q2 rid) as [->|NE2]; try congruence.
    + rewrite lookup_insert_eq in H1. inversion H1. subst r1. rewrite lookup_insert_ne in H2 by congruence. cbn. pose proof (OLD _ _ H2 K2). lia.
    + rewrite lookup_insert_eq in H2. inversion H2. subst r2. rewrite lookup_insert_ne in H1 by congruence. cbn. pose proof (OLD _ _ H1 K1). lia.
    + rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne in H2 by congruence. exact (Q5 _ _ _ _ H1 H2 K1 K2 NE).
  - rewrite SH, NC. intros _. pose proof (ncarved_nonneg st) as N0.
    destruct (Z.lt_ge_cases (c_meta_alloc_shift (s_ctx st)) 1) as [LT|GE].
    + assert (E0 : c_meta_alloc_shift (s_ctx st) = 0) by lia. rewrite E0. cbn. lia.
    + specialize (EX GE). rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.
End NEWMETA_Q.

Section BRKGROW_Q.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (rid : N) (off : Z) (d : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hbrk : c_brk (s_ctx st) = BrkLive rid off.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Hypothesis HK : c_avail_meta_count (s_ctx st) = 0.
Hypothesis Q : QM X st d.
Hypothesis Hd : d <= 0.
Let st1 := upd_region rid (fun rg => mkRegion (r_kind rg) (r_base rg) (off + PGSZ)) st.
Let st2 := upd_ctx (fun c => set_avail_meta_area_count 1 (set_avail_meta_areas (Some (rid, off)) (set_brk (BrkLive rid (off + PGSZ)) c))) st1.
Let st3 := adv st2 (rid, off).

Lemma QM_brk_grow :
  QM X st3 101 /\ ncarved st3 = ncarved st /\ apages st3 = apages st + 1 /\ group_bytes st3 = group_bytes st
  /\ meta_bytes st3 = meta_bytes st /\ brk_pages st3 = brk_pages st + 1 /\ (forall x, MR st3 x = MR st x)
  /\ c_avail_meta_count (s_ctx st3) = 0 /\ 101 * (off / PGSZ - 1) <= ncarved st.
Proof using X st L BL LS rid off d INV Hbrk Hcnt HK Q Hd. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @rid; @off; @d;
  @INV; @Hbrk; @Hcnt; @HK; @Q; @Hd; @r; @st1; @st2; @st3]).
  pose proof (proj1 INV) as IR.
  destruct (bg_region X st L BL LS rid off INV Hbrk) as (r & Hr & K & Elen & _ & _ & B0 & BM & OM & O2 & _).
  pose proof (bg_lookup st rid off) as LK. fold st1 st2 st3 in LK.
  assert (RG : s_regions st3 = <[rid := mkRegion RKBrk (r_base r) (off + PGSZ)]> (s_regions st)).
  { apply map_eq. intros q. rewrite LK. destruct (N.eqb_spec q rid) as [->|NE]; [rewrite lookup_insert_eq, Hr; cbn; rewrite K; reflexivity| rewrite lookup_insert_ne by congruence; reflexivity]. }
  assert (MS : s_metas st3 = s_metas st) by (unfold st3, adv, st2; rewrite !s_metas_upd_ctx; unfold st1; apply s_metas_upd_region).
  assert (CX : s_ctx st1 = s_ctx st) by (unfold st1; apply s_ctx_upd_region).
  assert (NC : ncarved st3 = ncarved st) by (unfold ncarved; rewrite MS; reflexivity).
  assert (MRx : forall x, MR st3 x = MR st x) by (intros x; unfold MR, get_meta_rec; rewrite MS; reflexivity).
  assert (EXB : 101 * (off / PGSZ - 1) <= ncarved st).
  { rewrite <- Elen. exact (exhausted_brk X st L d rid r IR Q Hcnt HK Hd Hr K). }
  assert (CUR : c_avail_meta_areas (s_ctx st3) = Some (rid, off + 4096)).
  { unfold st3, adv, st2. rewrite !s_ctx_upd_ctx. reflexivity. }
  assert (FR3 : forall q rq, frontier st3 q rq = if (rid =? q)%N then off + 4096 else r_len rq) by (intros q rq; unfold frontier; rewrite CUR; reflexivity).
  assert (AP : apages st3 = apages st + 1).
  { rewrite !apages_msum, RG, (msum_insert_old _ (s_regions st) rid _ r Hr).
    rewrite (msum_delete (apF st3) (s_regions st) rid r Hr), (msum_delete (apF st) (s_regions st) rid r Hr).
    assert (E2 : msum (apF st3) (delete rid (s_regions st)) = msum (apF st) (delete rid (s_regions st))).
    { apply msum_ext. intros q rq Hq. rewrite lookup_delete_Some in Hq. destruct Hq as [NE Hq]. unfold apF. cbn [fst snd].
      rewrite (frontier_full X st L q rq IR Hcnt Hq), FR3. destruct (N.eqb_spec rid q); [congruence| reflexivity]. }
    rewrite E2. unfold apF. cbn [fst snd]. replace (is_metakind_b r) with true by (unfold is_metakind_b; rewrite K; reflexivity).
    cbn [is_metakind_b r_kind r_len]. rewrite (frontier_full X st L rid r IR Hcnt Hr), Elen, !FR3, N.eqb_refl.
    unfold PGSZ. replace ((off + 4096) / 4096) with (off / 4096 + 1) by (rewrite <- (Z.div_add off 1 4096) by lia; f_equal; lia). lia. }
  assert (GB : group_bytes st3 = group_bytes st).
  { rewrite !group_bytes_msum, RG, (msum_insert_old _ (s_regions st) rid _ r Hr). unfold gbF at 1 3. cbn [fst snd r_kind]. rewrite K. lia. }
  assert (MB : meta_bytes st3 = meta_bytes st).
  { rewrite !meta_bytes_msum, RG, (msum_insert_old _ (s_regions st) rid _ r Hr). unfold mbF at 1 3. cbn [fst snd r_kind]. rewrite K. lia. }
  assert (BP : brk_pages st3 = brk_pages st + 1).
  { rewrite !brk_pages_msum, RG, (msum_insert_old _ (s_regions st) rid _ r Hr). unfold bpF at 1 3. cbn [fst snd r_kind r_len]. rewrite K, Elen.
    unfold PGSZ. replace ((off + 4096) / 4096) with (off / 4096 + 1) by (rewrite <- (Z.div_add off 1 4096) by lia; f_equal; lia). lia. }
  assert (CK : c_avail_meta_count (s_ctx st3) = 0) by (unfold st3, adv, st2; rewrite !s_ctx_upd_ctx; cbn; rewrite CX; exact HK).
  assert (CS : c_meta_alloc_shift (s_ctx st3) = c_meta_alloc_shift (s_ctx st)) by (unfold st3, adv, st2; rewrite !s_ctx_upd_ctx; cbn; rewrite CX; reflexivity).
  split; [| repeat split; auto].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?MS, ?NC, ?AP, ?CK, ?CS.
  - exact Q1.
  - rewrite HK in Q2. lia.
  - intros q rq Hq Kq. rewrite RG in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn [r_len].
      unfold PGSZ in *. replace ((off + 4096) / 4096) with (off / 4096 + 1) by (rewrite <- (Z.div_add off 1 4096) by lia; f_equal; lia). lia.
    + rewrite lookup_insert_ne in Hq by congruence. exact (Q3 q rq Hq Kq).
  - intros q rq Hq Kq. rewrite RG in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn in Kq. discriminate.
    + rewrite lookup_insert_ne in Hq by congruence. exact (Q4 q rq Hq Kq).
  - intros q1 q2 r1 r2 H1 H2 K1 K2 NE. rewrite RG in H1, H2.
    destruct (N.eq_dec q1 rid) as [->|NE1]; [rewrite lookup_insert_eq in H1; inversion H1; subst r1; cbn in K1; discriminate|].
    destruct (N.eq_dec q2 rid) as [->|NE2]; [rewrite lookup_insert_eq in H2; inversion H2; subst r2; cbn in K2; discriminate|].
    rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne in H2 by congruence. exact (Q5 _ _ _ _ H1 H2 K1 K2 NE).
  - exact Q6.
Qed.
End BRKGROW_Q.

Section BRKFIRST_Q.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (cur : Z) (d : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hbrk : c_brk (s_ctx st) = BrkUntried.
Hypothesis Hcnt : c_avail_meta_area_count (s_ctx st) = 0.
Hypothesis HK : c_avail_meta_count (s_ctx st) = 0.
Hypothesis Q : QM X st d.
Hypothesis Hd : d <= 0.
Let base : Z := round_up_pg cur.
Let rid := s_next_rid st.
Let st1 := fst (new_region RKBrk base (2 * PGSZ) st).
Let st2 := upd_ctx (fun c => set_avail_meta_area_count 1 (set_avail_meta_areas (Some (rid, PGSZ)) (set_brk (BrkLive rid (2 * PGSZ)) c))) st1.
Let st3 := adv st2 (rid, PGSZ).

Lemma QM_brk_first :
  QM X st3 101 /\ ncarved st3 = ncarved st /\ apages st3 = apages st + 1 /\ group_bytes st3 = group_bytes st
  /\ meta_bytes st3 = meta_bytes st /\ brk_pages st3 = brk_pages st + 2 /\ (forall x, MR st3 x = MR st x)
  /\ c_avail_meta_count (s_ctx st3) = 0 /\ brk_pages st = 0.
Proof using X st L BL LS cur d INV Hbrk Hcnt HK Q Hd. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @cur; @d; @INV;
  @Hbrk; @Hcnt; @HK; @Q; @Hd; @rid; @st3; @base]).
  pose proof (proj1 INV) as IR.
  pose proof (bf_fresh X st L BL LS cur INV) as FR. fold rid in FR.
  pose proof (bf_nobrk X st L BL LS INV Hbrk) as NB.
  assert (RG : s_regions st3 = <[rid := mkRegion RKBrk base (2 * PGSZ)]> (s_regions st)) by reflexivity.
  assert (NC : ncarved st3 = ncarved st) by reflexivity.
  assert (MRx : forall x, MR st3 x = MR st x) by reflexivity.
  assert (FR3 : forall q rq, frontier st3 q rq = if (rid =? q)%N then PGSZ + 4096 else r_len rq) by (intros; reflexivity).
  assert (AP : apages st3 = apages st + 1).
  { rewrite !apages_msum, RG, (msum_regions_insert_fresh _ st rid _ FR).
    assert (E2 : msum (apF st3) (s_regions st) = msum (apF st) (s_regions st)).
    { apply msum_ext. intros q rq Hq. unfold apF. cbn [fst snd]. rewrite (frontier_full X st L q rq IR Hcnt Hq), FR3.
      destruct (N.eqb_spec rid q) as [<-|]; [rewrite FR in Hq; discriminate| reflexivity]. }
    rewrite E2. unfold apF. cbn [fst snd is_metakind_b r_kind r_len]. rewrite FR3, N.eqb_refl. unfold PGSZ. cbn. lia. }
  assert (GB : group_bytes st3 = group_bytes st).
  { rewrite !group_bytes_msum, RG, (msum_regions_insert_fresh _ st rid _ FR). unfold gbF at 1. cbn. lia. }
  assert (MB : meta_bytes st3 = meta_bytes st).
  { rewrite !meta_bytes_msum, RG, (msum_regions_insert_fresh _ st rid _ FR). unfold mbF at 1. cbn. lia. }
  assert (BP0 : brk_pages st = 0).
  { rewrite brk_pages_msum. unfold msum. transitivity (zsum (map (fun _ : N * region => 0) (map_to_list (s_regions st)))); [| rewrite zsum_map_const; lia].
    apply zsum_map_ext. intros [q rq] Hq. apply mtl_in in Hq. unfold bpF. cbn. destruct (r_kind rq) eqn:Kq; try reflexivity. exfalso. exact (NB q rq Hq Kq). }
  assert (BP : brk_pages st3 = brk_pages st + 2).
  { rewrite !brk_pages_msum, RG, (msum_regions_insert_fresh _ st rid _ FR). unfold bpF at 1. cbn [fst snd r_kind r_len]. unfold PGSZ. rewrite Z.div_mul by lia. lia. }
  assert (CK : c_avail_meta_count (s_ctx st3) = 0) by (cbn; exact HK).
  split; [| repeat split; auto].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?NC, ?AP, ?CK.
  - exact Q1.
  - rewrite HK in Q2. lia.
  - intros q rq Hq Kq. rewrite RG in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn [r_len]. unfold PGSZ. rewrite Z.div_mul by lia. pose proof (ncarved_nonneg st). lia.
    + rewrite lookup_insert_ne in Hq by congruence. exact (Q3 q rq Hq Kq).
  - intros q rq Hq Kq. change (c_meta_alloc_shift (s_ctx st3)) with (c_meta_alloc_shift (s_ctx st)). rewrite RG in Hq. destruct (N.eq_dec q rid) as [->|NE].
    + rewrite lookup_insert_eq in Hq. inversion Hq. subst rq. cbn in Kq. discriminate.
    + rewrite lookup_insert_ne in Hq by congruence. exact (Q4 q rq Hq Kq).
  - intros q1 q2 r1 r2 H1 H2 K1 K2 NE. rewrite RG in H1, H2.
    destruct (N.eq_dec q1 rid) as [->|NE1]; [rewrite lookup_insert_eq in H1; inversion H1; subst r1; cbn in K1; discriminate|].
    destruct (N.eq_dec q2 rid) as [->|NE2]; [rewrite lookup_insert_eq in H2; inversion H2; subst r2; cbn in K2; discriminate|].
    rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne in H2 by congruence. exact (Q5 _ _ _ _ H1 H2 K1 K2 NE).
  - exact Q6.
Qed.
End BRKFIRST_Q.
End LB_QM.

Module LB_Cnt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
Import stdpp.gmap.
Import STree Malloc KInv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Pres3 MI_Pres4 MI_WFree2 MI_Cnt
  LB_Tables LB_Inv LB_Sum LB_Bound LB_WNtf LB_QM.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma zrange_nodup lo n : List.NoDup (zrange lo n).
Proof.
  unfold zrange. apply Finite.Injective_map_NoDup; [| apply seq_NoDup]. intros a b E. lia.
Qed.

Lemma nodup_map_inj' {A B} (f : A -> B) (l : list A) x y : List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|a l IH]; intros ND Hx Hy E; [destruct Hx|]. cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [->|Hx]; destruct Hy as [->|Hy]; [reflexivity| | | apply IH; assumption].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
Qed.

Lemma zlen_zrange lo n : 0 <= n -> zlen (zrange lo n) = n.
Proof. intros Hn. unfold zlen, zrange. rewrite length_map, length_seq. lia. Qed.

Lemma zcount_flat_map {A B} (g : A -> list B) (p : B -> bool) l : zcount p (flat_map g l) = zsum (map (fun x => zcount p (g x)) l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map map]. rewrite zcount_app, zsum_cons, IH. reflexivity. Qed.

Lemma zcount_mapf {A B} (f : A -> B) (p : B -> bool) l : zcount p (map f l) = zcount (fun x => p (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map]. rewrite !zcount_cons, IH. reflexivity. Qed.

Lemma zcount_true {A} (l : list A) : zcount (fun _ => true) l = zlen l.
Proof. induction l as [|a l IH]; [reflexivity|]. rewrite zcount_cons, zlen_cons, IH. reflexivity. Qed.

Lemma zcount_const {A} (b : bool) (l : list A) : zcount (fun _ => b) l = if b then zlen l else 0.
Proof. destruct b; [apply zcount_true| apply zcount_false; auto]. Qed.

Section SLOTS.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL X st L BL LS.
Let IM : inv_M X st LS := proj1 (proj2 (proj2 INV)).
Let IL : inv_L st LS := proj1 (proj2 (proj2 (proj2 INV))).
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Definition slots_of : list (aptr * Z) :=
  flat_map (fun mb => map (fun i => (fst mb, i)) (zrange 0 (cnt_of (MR st (fst mb))))) (gmetas st).

Lemma in_slots_of m i : In (m, i) slots_of <-> (exists b, hosts st b m) /\ 0 <= i <= m_last_idx (MR st m).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  unfold slots_of. rewrite in_flat_map. split.
  - intros ([m' b] & Hin & Hmi). apply in_map_iff in Hmi as (i' & E & Hi). inversion E. subst. cbn in Hi.
    apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)) as LI.
    apply in_zrange in Hi; [| unfold cnt_of; lia]. split; [exists b, ai; exact Hb| unfold cnt_of in Hi; lia].
  - intros ([b [ai Hb]] & Hi). exists (m, b). split; [apply gmetas_in; exists ai; exact Hb|]. cbn.
    apply in_map_iff. exists i. split; [reflexivity|]. apply in_zrange; unfold cnt_of; [pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)); lia| lia].
Qed.

Lemma slots_of_nodup : List.NoDup slots_of.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  unfold slots_of. pose proof (gmetas_nodup st) as ND.
  assert (INJ : forall m b1 b2, In (m, b1) (gmetas st) -> In (m, b2) (gmetas st) -> b1 = b2) by (intros; eapply (gmetas_meta_inj X st L BL LS INV); eauto).
  revert ND INJ. generalize (gmetas st). intros l ND INJ.
  induction l as [|[m b] l IH]; cbn; [constructor|].
  inversion ND as [|? ? NI ND']; subst. apply List.NoDup_app.
  - apply Finite.Injective_map_NoDup; [intros x y E; inversion E; reflexivity| apply zrange_nodup].
  - apply IH; [assumption| intros; eapply INJ; right; eassumption].
  - intros [m' i] Q1 Q2. apply in_map_iff in Q1 as (i' & E & _). inversion E. subst.
    apply in_flat_map in Q2 as ([m2 b2] & Hin2 & Hmi). apply in_map_iff in Hmi as (i2 & E2 & _). inversion E2. subst.
    pose proof (INJ m' b b2 (or_introl eq_refl) (or_intror Hin2)) as <-. exact (NI Hin2).
Qed.

Lemma gcnt_slots c : gcnt st c = zcount (fun mi => m_sizeclass (MR st (fst mi)) =? c) slots_of.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  rewrite gcnt_gmetas. unfold slots_of. rewrite zcount_flat_map. f_equal. apply map_ext_in. intros [m b] Hin. cbn.
  rewrite zcount_mapf. cbn. rewrite zcount_const. destruct (m_sizeclass (MR st m) =? c); [| reflexivity].
  apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
  rewrite zlen_zrange; unfold cnt_of; lia.
Qed.

Lemma nsc_le_gcnt c : nsc st c <= gcnt st c.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  unfold nsc. rewrite gcnt_gmetas. apply zsum_map_le. intros [m b] Hin. cbn. unfold cls.
  apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
  destruct (m_sizeclass (MR st m) =? c); cbn; [destruct (stdg st m); cbn; unfold cnt_of; lia| lia].
Qed.
Lemma nsc_nonneg c : 0 <= nsc st c.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  unfold nsc. apply zsum_map_nonneg. intros [m b] Hin. cbn. apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
  destruct (_ && _); unfold cnt_of; lia.
Qed.

Lemma nstd_le_gcnt c : 0 <= c < 48 -> nstd st c * cmax c <= gcnt st c.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  intros Hc. unfold nstd. rewrite zcount_eq_zsum, gcnt_gmetas.
  transitivity (zsum (map (fun mb => if (cls st (fst mb) =? c) && stdg st (fst mb) then cmax c else 0) (gmetas st))).
  - induction (gmetas st) as [|mb l IH]; [cbn; lia|]. cbn [map]. rewrite !zsum_cons. destruct (_ && _); lia.
  - apply zsum_map_le. intros [m b] Hin. cbn. unfold cls, stdg, cls.
    apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
    destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [E|NE]; cbn; [| lia]. subst c.
    destruct (Z.eqb_spec (cnt_of (MR st m)) (cmax (m_sizeclass (MR st m)))) as [E2|NE2]; cbn; [| unfold cnt_of in *; lia].
    destruct (get_stride (MR st m) =? S_ (m_sizeclass (MR st m))); unfold cnt_of in *; lia.
Qed.
Lemma nstd_nonneg c : 0 <= nstd st c.
Proof using st. ltac2:(PinC.pin_clear [@st]). unfold nstd. apply zcount_nonneg. Qed.

Lemma dec_mi : forall x y : aptr * Z, {x = y} + {x <> y}.
Proof using . ltac2:(PinC.pin_clear []). intros x y. apply (decide (x = y)). Qed.

Definition slot_of_blk (k : blk) : aptr * Z := match s_slots st !! bslot k with Some mi => mi | None => ((0%N, 0), 0) end.

Lemma LS_le_gcnt c : LB_Inv.LS st BL c <= gcnt st c.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IS]).
  rewrite gcnt_slots. unfold LB_Inv.LS.
  apply (zcount_inj_le dec_mi _ _ slot_of_blk).
  - apply (List.NoDup_map_inv bslot). apply NoDup_ListNoDup. exact (is_nodup _ _ _ IS).
  - intros k Hk Hp. unfold slotcls in Hp. unfold slot_of_blk. destruct (s_slots st !! bslot k) as [[m i]|] eqn:Es; rewrite Es in Hp; [| discriminate].
    destruct (is_valid _ _ _ IS _ _ _ Es) as (LG & Hi & E). split; [apply in_slots_of; auto| exact Hp].
  - intros x y Hx Hy Px Py E. unfold slot_of_blk in E. unfold slotcls in Px, Py.
    destruct (s_slots st !! bslot x) as [[mx ix]|] eqn:Ex; rewrite Ex in Px; [| discriminate]. destruct (s_slots st !! bslot y) as [[my iy]|] eqn:Ey; rewrite Ey in Py; [| discriminate].
    inversion E. subst.
    destruct (is_valid _ _ _ IS _ _ _ Ex) as (_ & _ & Ex2). destruct (is_valid _ _ _ IS _ _ _ Ey) as (_ & _ & Ey2).
    assert (EB : bslot x = bslot y) by (rewrite Ex2, Ey2; reflexivity).
    pose proof (is_nodup _ _ _ IS) as ND. apply NoDup_ListNoDup in ND. exact (nodup_map_inj' bslot BL x y ND Hx Hy EB).
Qed.
End SLOTS.

Section INUSE.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis INV : INVL X st L BL LS.
Let IM : inv_M X st LS := proj1 (proj2 (proj2 INV)).
Let IL : inv_L st LS := proj1 (proj2 (proj2 (proj2 INV))).
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Definition addr (mi : aptr * Z) : aptr := slot_start' (MR st (fst mi)) (snd mi).

Lemma addr_slot m i : In (m, i) (slots_of st) -> s_slots st !! addr (m, i) = Some (m, i).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IS]). intros H. apply (in_slots_of X
  st L BL LS INV) in H as [[b Hb] Hi]. exact (is_total _ _ _ IS b m i Hb Hi). Qed.

Lemma addr_inj mi1 mi2 : In mi1 (slots_of st) -> In mi2 (slots_of st) -> addr mi1 = addr mi2 -> mi1 = mi2.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  destruct mi1 as [m1 i1], mi2 as [m2 i2]. intros H1 H2 E.
  pose proof (addr_slot _ _ H1) as S1. pose proof (addr_slot _ _ H2) as S2. rewrite E in S1. rewrite S1 in S2. congruence.
Qed.

Lemma stride_nonneg m b ai : s_groups st !! b = Some (mkGhdr (Some m) ai) -> 0 <= get_stride (MR st m).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG]).
  intros Hb. pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO. pose proof (g_maplen _ _ _ _ _ _ GO) as ML0.
  unfold get_stride.
  destruct (Z.eqb_spec (m_last_idx (MR st m)) 0) as [LZ|LNZ]; destruct (Z.eqb_spec (m_maplen (MR st m)) 0) as [MZ|MNZ]; cbn [andb negb].
  all: try (unfold UNIT; lia).
  all: destruct (g_sc _ _ _ _ _ _ GO) as [[SC _]|(SC & LI0 & ML & _)]; [pose proof (size_class_pos _ SC); unfold UNIT; lia| first [congruence| lia]].
Qed.

Lemma addr_pos m i : In (m, i) (slots_of st) -> 0 < snd (addr (m, i)).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IG; @IM]).
  intros H. apply (in_slots_of X st L BL LS INV) in H as [[b [ai Hb]] Hi]. pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO.
  unfold addr, slot_start', sstart. cbn. pose proof (g_align _ _ _ _ _ _ GO) as [A0 _].
  unfold gbase. rewrite (hosts_mem _ _ _ IM _ _ (ex_intro _ ai Hb)). cbn.
  pose proof (stride_nonneg m b ai Hb). assert (0 <= get_stride (MR st m) * i) by (apply Z.mul_nonneg_nonneg; lia). unfold UNIT. lia.
Qed.

Lemma zcount_cover3 {A} (p q1 q2 q3 : A -> bool) l :
  (forall x, In x l -> p x = true -> q1 x = true \/ q2 x = true \/ q3 x = true) ->
  zcount p l <= zcount q1 l + zcount q2 l + zcount q3 l.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|x l IH]; intros H; [rewrite !zcount_nil; lia|]. rewrite !zcount_cons.
  specialize (IH ltac:(intros y Hy; apply H; right; exact Hy)).
  destruct (p x) eqn:Px; [| destruct (q1 x), (q2 x), (q3 x); lia].
  destruct (H x (or_introl eq_refl) Px) as [-> |[-> | ->]]; destruct (q1 x), (q2 x), (q3 x); lia.
Qed.

Definition isblk (mi : aptr * Z) : bool := existsb (fun k => aptr_eqb (bslot k) (addr mi)) BL.
Definition isgrp (mi : aptr * Z) : bool := match s_groups st !! addr mi with Some _ => true | None => false end.
Definition ispend (mi : aptr * Z) : bool := match x_pend X with Some s => aptr_eqb s (addr mi) | None => false end.

Definition blk_of (mi : aptr * Z) : blk := match find (fun k => aptr_eqb (bslot k) (addr mi)) BL with Some k => k | None => ((0%N, 0), 0, 0) end.
Definition grp_of (mi : aptr * Z) : aptr * aptr :=
  (match s_groups st !! addr mi with Some h => default (0%N, 0) (g_meta h) | None => (0%N, 0) end, addr mi).

Lemma dec_blk : forall x y : blk, {x = y} + {x <> y}. Proof using . ltac2:(PinC.pin_clear []). intros x y. apply (decide
  (x = y)). Qed.
Lemma dec_mb : forall x y : aptr * aptr, {x = y} + {x <> y}. Proof using . ltac2:(PinC.pin_clear []). intros x y. apply
  (decide (x = y)). Qed.
Lemma dec_ap : forall x y : aptr, {x = y} + {x <> y}. Proof using . ltac2:(PinC.pin_clear []). intros x y. apply (decide
  (x = y)). Qed.

Lemma find_some {A} (p : A -> bool) l x : find p l = Some x -> In x l /\ p x = true.
Proof using . ltac2:(PinC.pin_clear []). induction l as [|a l IH]; cbn; [discriminate|]. destruct (p a) eqn:E; [intros
  H; inversion H; subst; auto| intros H; destruct (IH H); auto]. Qed.
Lemma existsb_find {A} (p : A -> bool) l : existsb p l = true -> exists x, find p l = Some x.
Proof using . ltac2:(PinC.pin_clear []). induction l as [|a l IH]; cbn; [discriminate|]. destruct (p a); [intros _;
  eexists; reflexivity| exact IH]. Qed.

Theorem all_in_use c : 0 <= c < 48 -> x_fresh X = None -> active st c = None ->
  gcnt st c <= LB_Inv.LS st BL c + hosted st c + match x_pend X with Some _ => 1 | None => 0 end.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IL; @IG; @IM; @IS]).
  intros Hc HF HA.
  assert (EMP : LS (LActive c) = []).
  { pose proof (il_head _ _ IL (LActive c)) as HH. change (get_head st (LActive c)) with (active st c) in HH. rewrite HA in HH.
    destruct (LS (LActive c)); [reflexivity| cbn in HH; discriminate]. }
  rewrite (gcnt_slots X st L BL LS INV).
  set (Pc := fun mi : aptr * Z => m_sizeclass (MR st (fst mi)) =? c).
  assert (COV : forall mi, In mi (slots_of st) -> Pc mi = true -> isblk mi = true \/ isgrp mi = true \/ ispend mi = true).
  { intros [m i] Hin Hp. unfold Pc in Hp. cbn in Hp. apply Z.eqb_eq in Hp.
    apply (in_slots_of X st L BL LS INV) in Hin as [[b [ai Hb]] Hi]. pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO.
    assert (NL : ~ in_list LS m).
    { intros [h Hh]. destruct h as [sc'|].
      - destruct (il_active _ _ IL sc' m Hh) as (_ & _ & E). rewrite Hp in E. subst sc'. rewrite EMP in Hh. destruct Hh.
      - pose proof (il_free _ _ IL m Hh) as Z0. pose proof (hosts_mem _ _ _ IM _ _ (ex_intro _ ai Hb)) as MM. rewrite Z0 in MM. cbn in MM. discriminate. }
    destruct (g_unlisted _ _ _ _ _ _ GO ltac:(rewrite HF; discriminate) ltac:(lia) NL) as [A0 F0].
    pose proof (is_part _ _ _ IS b m ai i Hb Hi) as P5. cbn zeta in P5. destruct P5 as [CASES _].
    unfold tbit in CASES. rewrite A0, F0, !Z.bits_0 in CASES.
    destruct CASES as [D|[D|[D|[D|D]]]]; try discriminate.
    - left. unfold isblk. apply existsb_exists. apply in_map_iff in D as (k & Ek & Hk). exists k. split; [exact Hk|]. apply aptr_eqb_eq. exact Ek.
    - right. left. unfold isgrp, addr. cbn. destruct (s_groups st !! slot_start' (MR st m) i); [reflexivity| exfalso; exact (D eq_refl)].
    - right. right. unfold ispend, addr. cbn. rewrite D. apply aptr_eqb_eq. reflexivity. }
  etransitivity; [apply (zcount_cover3 Pc (fun mi => Pc mi && isblk mi) (fun mi => Pc mi && isgrp mi) (fun mi => Pc mi && ispend mi))|].
  { intros mi Hin Hp. rewrite Hp. cbn. exact (COV mi Hin Hp). }
  assert (B1 : zcount (fun mi => Pc mi && isblk mi) (slots_of st) <= LB_Inv.LS st BL c).
  { unfold LB_Inv.LS. apply (zcount_inj_le dec_blk _ _ blk_of); [apply (slots_of_nodup X st L BL LS INV)| |].
    - intros mi Hin Hq. apply andb_prop in Hq as [Hp Hb]. unfold blk_of. destruct (existsb_find _ _ Hb) as [k Hk]. rewrite Hk.
      apply find_some in Hk as [Hk Ek]. apply aptr_eqb_eq in Ek. split; [exact Hk|].
      unfold slotcls. rewrite Ek. destruct mi as [m i]. rewrite (addr_slot m i Hin). unfold cls. exact Hp.
    - intros x y Hx Hy Qx Qy E. apply andb_prop in Qx as [_ Bx]. apply andb_prop in Qy as [_ By]. unfold blk_of in E.
      destruct (existsb_find _ _ Bx) as [kx Hkx]. destruct (existsb_find _ _ By) as [ky Hky]. rewrite Hkx, Hky in E. subst ky.
      apply find_some in Hkx as [_ Ex]. apply find_some in Hky as [_ Ey]. apply aptr_eqb_eq in Ex. apply aptr_eqb_eq in Ey.
      apply addr_inj; [exact Hx| exact Hy| congruence]. }
  assert (B2 : zcount (fun mi => Pc mi && isgrp mi) (slots_of st) <= hosted st c).
  { unfold hosted. apply (zcount_inj_le dec_mb _ _ grp_of); [apply (slots_of_nodup X st L BL LS INV)| |].
    - intros [m i] Hin Hq. apply andb_prop in Hq as [Hp Hg]. unfold isgrp in Hg. unfold grp_of.
      destruct (s_groups st !! addr (m, i)) as [h|] eqn:Eg; [| discriminate].
      destruct (im_hdr _ _ _ IM _ _ Eg) as (m' & Em' & MEM & _). rewrite Em'. cbn [default fst snd].
      destruct h as [gm gai]. cbn in Em'. subst gm.
      split; [apply gmetas_in; exists gai; exact Eg|].
      apply andb_true_intro. split.
      + apply Z.eqb_eq. pose proof (ig_ok _ _ _ IG _ _ _ Eg) as GO'.
        destruct (Z.eq_dec (m_maplen (MR st m')) 0) as [|NZ]; [assumption|]. exfalso.
        destruct (g_top _ _ _ _ _ _ GO' NZ) as [Z0 _]. pose proof (addr_pos m i Hin). lia.
      + unfold slotcls. rewrite (addr_slot m i Hin). unfold cls. exact Hp.
    - intros x y Hx Hy _ _ E. unfold grp_of in E. apply addr_inj; [exact Hx| exact Hy| congruence]. }
  assert (B3 : zcount (fun mi => Pc mi && ispend mi) (slots_of st) <= match x_pend X with Some _ => 1 | None => 0 end).
  { destruct (x_pend X) as [s|] eqn:EP.
    - transitivity (zcount (fun _ : aptr => true) [s]); [| rewrite zcount_true, zlen_cons, zlen_nil; lia].
      apply (zcount_inj_le dec_ap _ _ addr); [apply (slots_of_nodup X st L BL LS INV)| |].
      + intros mi Hin Hq. apply andb_prop in Hq as [_ Hq]. unfold ispend in Hq. rewrite EP in Hq. apply aptr_eqb_eq in Hq. split; [left; exact Hq| reflexivity].
      + intros x y Hx Hy _ _ E. exact (addr_inj x y Hx Hy E).
    - rewrite zcount_false; [lia|]. intros mi _. unfold ispend. rewrite EP. apply andb_false_r. }
  lia.
Qed.
End INUSE.


Lemma zcount_cover2 {A} (p q1 q2 : A -> bool) l :
  (forall x, In x l -> p x = true -> q1 x = true \/ q2 x = true) -> zcount p l <= zcount q1 l + zcount q2 l.
Proof.
  intros H. pose proof (zcount_cover3 p q1 q2 (fun _ => false) l ltac:(intros x Hx Hp; destruct (H x Hx Hp); auto)) as C.
  rewrite (zcount_false (fun _ => false)) in C by auto. lia.
Qed.

Lemma zcount_by_class {A} (cf : A -> Z) (p : A -> bool) (l : list A) :
  (forall x, In x l -> p x = true -> 0 <= cf x < 48) ->
  zcount p l = zsum (map (fun c => zcount (fun x => p x && (cf x =? c)) l) classes).
Proof.
  intros H. rewrite zcount_eq_zsum.
  rewrite (zsum_by_class (fun x => if p x then cf x else 0) (fun x => if p x then 1 else 0) l).
  2:{ intros x Hx. destruct (p x) eqn:E; [apply H; assumption| lia]. }
  apply zsum_map_ext. intros c Hc. rewrite zcount_eq_zsum. apply zsum_map_ext. intros x Hx.
  destruct (p x); cbn; [reflexivity|]. destruct c; reflexivity.
Qed.

Lemma classes_zrange : classes = zrange 0 48.
Proof. reflexivity. Qed.

Lemma zsum_lt_indicator (v c : Z) : 0 <= c <= 48 -> zsum (map (fun c' => if c' <? c then v else 0) classes) = v * c.
Proof.
  intros Hc. unfold classes.
  assert (G : forall n, (Z.of_nat n <= 48)%Z -> zsum (map (fun c' => if c' <? c then 1 else 0) (map Z.of_nat (seq 0 n))) = Z.min c (Z.of_nat n)).
  { induction n as [|n IH]; intros Hn; [cbn; lia|]. rewrite seq_S, !map_app, zsum_app, IH by lia. cbn [map Nat.add]. rewrite zsum_cons, zsum_nil.
    destruct (Z.of_nat n <? c) eqn:E; [apply Z.ltb_lt in E| apply Z.ltb_ge in E]; rewrite Nat2Z.inj_succ; lia. }
  transitivity (zsum (map (fun c' => v * (if c' <? c then 1 else 0)) (map Z.of_nat (seq 0 48)))).
  - apply zsum_map_ext. intros c' _. destruct (c' <? c); lia.
  - rewrite zsum_map_mul, G by lia. f_equal. lia.
Qed.


Section CAPS.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SGH : SG st BL.
Hypothesis HAQ : AQ st BL P.
Let IM : inv_M X st LS := proj1 (proj2 (proj2 INV)).
Let IL : inv_L st LS := proj1 (proj2 (proj2 (proj2 INV))).
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma HOSTSTD_guest c' : 0 <= c' <= 6 -> HOSTSTD P c' = 0.
Proof using P. ltac2:(PinC.pin_clear [@P]).
  intros Hc. unfold HOSTSTD. transitivity (zsum (map (fun _ : Z => 0) guests)); [| rewrite zsum_map_const; lia].
  apply zsum_map_ext. intros g Hg. assert (G : 0 <= g <= 6) by (unfold guests in Hg; cbn in Hg; lia).
  destruct (tab_host_small g G) as (_ & BH & _). destruct (Z.eqb_spec (bighost g) c'); [lia| reflexivity].
Qed.

Lemma nstd_cap c' : 0 <= c' <= 6 -> nstd st c' <= (CAP0 P c' + 32) / cmax c'.
Proof using X st L BL LS P INV HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @HAQ]).
  intros Hc. pose proof (nstd_le_gcnt X st L BL LS INV c' ltac:(lia)) as N1. pose proof (aq_slots _ _ _ HAQ c' ltac:(lia)) as A2.
  unfold CAP in A2. rewrite (HOSTSTD_guest c' Hc) in A2. pose proof (tab_basic_ok c' ltac:(lia)) as (_ & CM & _).
  apply Z.div_le_lower_bound; lia.
Qed.

Theorem hosted_le c : 0 <= c < 48 -> hosted st c <= HOSTSTD P c + (if c <=? 23 then 160 * c else 0).
Proof using X st L BL LS P INV SGH HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SGH; @HAQ; @IG]).
  intros Hc. unfold hosted.
  set (H := fun mb : aptr * aptr => (m_maplen (MR st (fst mb)) =? 0) && match slotcls st (snd mb) with Some c' => c' =? c | None => false end).
  assert (HF : forall m b, In (m, b) (gmetas st) -> H (m, b) = true ->
     exists ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) /\ m_maplen (MR st m) = 0 /\ s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = c
       /\ 0 <= m_sizeclass (MR st m) < c /\ c <= 23).
  { intros m b Hin Hh. apply gmetas_in in Hin as [ai Hb]. unfold H in Hh. cbn in Hh. apply andb_prop in Hh as [M0 SC]. apply Z.eqb_eq in M0.
    pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO. destruct (g_nest _ _ _ _ _ _ GO M0) as (p & i & Hs & _ & _ & LT & _).
    unfold slotcls in SC. rewrite Hs in SC. unfold cls in SC. apply Z.eqb_eq in SC.
    exists ai, p, i. pose proof (sg_host _ _ SGH b m ai p i Hb M0 Hs). destruct (g_sc _ _ _ _ _ _ GO) as [[? _]|(_ & _ & ? & _)]; [| congruence].
    repeat split; auto; lia. }
  etransitivity; [apply (zcount_cover2 H (fun mb => H mb && stdg st (fst mb)) (fun mb => H mb && negb (stdg st (fst mb))))|].
  { intros mb _ Hh. rewrite Hh. destruct (stdg st (fst mb)); auto. }
  apply Z.add_le_mono.
  -
    rewrite (zcount_by_class (fun mb => m_sizeclass (MR st (fst mb))) (fun mb => H mb && stdg st (fst mb)) (gmetas st)).
    2:{ intros [m b] Hin Hh. apply andb_prop in Hh as [Hh _]. destruct (HF m b Hin Hh) as (ai & p & i & _ & _ & _ & _ & R & _). cbn. lia. }
    transitivity (zsum (map (fun c' => if (c' <=? 6) && (bighost c' =? c) then (CAP0 P c' + 32) / cmax c' else 0) classes)).
    + apply zsum_map_le. intros c' Hc'. apply In_classes in Hc'.
      destruct (Z.leb_spec c' 6) as [LE|GT]; cbn [andb].
      * destruct (Z.eqb_spec (bighost c') c) as [BH|NBH].
        -- etransitivity; [| apply (nstd_cap c'); lia]. unfold nstd. apply zcount_mono. intros [m b] _ Hh.
           apply andb_prop in Hh as [Hh E]. apply andb_prop in Hh as [Hh SD]. cbn in E, SD |- *. unfold cls. rewrite E, SD. reflexivity.
        -- rewrite zcount_false; [lia|]. intros [m b] Hin. cbn [fst snd]. destruct (H (m, b)) eqn:Hh; [| reflexivity]. destruct (stdg st m) eqn:SD; [| reflexivity]. cbn.
           destruct (Z.eqb_spec (m_sizeclass (MR st m)) c') as [E|]; [| reflexivity]. exfalso. apply NBH.
           destruct (HF m b Hin Hh) as (ai & p & i & Hb & M0 & Hs & Ep & _). destruct (sg_std _ _ SGH b m ai Hb SD) as (_ & Q2 & _).
           destruct (Q2 M0) as (p' & i' & Hs' & Ep'). rewrite Hs in Hs'. assert (p' = p) by congruence. subst p'. rewrite <- E, <- Ep'. exact Ep.
      * rewrite zcount_false; [lia|]. intros [m b] Hin. cbn [fst snd]. destruct (H (m, b)) eqn:Hh; [| reflexivity]. destruct (stdg st m) eqn:SD; [| reflexivity]. cbn.
        destruct (Z.eqb_spec (m_sizeclass (MR st m)) c') as [E|]; [| reflexivity]. exfalso.
        destruct (HF m b Hin Hh) as (ai & p & i & Hb & M0 & Hs & Ep & R & _). destruct (sg_std _ _ SGH b m ai Hb SD) as (Q1 & _ & _).
        apply Q1 in M0. rewrite E in M0. destruct (tab_host_big c' ltac:(lia)) as [F _]. rewrite F in M0. discriminate.
    + apply Z.eq_le_incl. unfold HOSTSTD.
      change classes with (guests ++ map Z.of_nat (seq 7 41)). rewrite map_app, zsum_app.
      assert (Z0 : zsum (map (fun c' => if (c' <=? 6) && (bighost c' =? c) then (CAP0 P c' + 32) / cmax c' else 0) (map Z.of_nat (seq 7 41))) = 0).
      { transitivity (zsum (map (fun _ : Z => 0) (map Z.of_nat (seq 7 41)))); [| rewrite zsum_map_const; lia].
        apply zsum_map_ext. intros c' Hc'. apply in_map_iff in Hc' as (n & <- & Hn). apply in_seq in Hn. destruct (Z.leb_spec (Z.of_nat n) 6); [lia| reflexivity]. }
      rewrite Z0, Z.add_0_r. apply zsum_map_ext. intros c' Hc'. assert (G : 0 <= c' <= 6) by (unfold guests in Hc'; cbn in Hc'; lia).
      replace (c' <=? 6) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  -
    destruct (Z.leb_spec c 23) as [LE|GT].
    + rewrite (zcount_by_class (fun mb => m_sizeclass (MR st (fst mb))) (fun mb => H mb && negb (stdg st (fst mb))) (gmetas st)).
      2:{ intros [m b] Hin Hh. apply andb_prop in Hh as [Hh _]. destruct (HF m b Hin Hh) as (ai & p & i & _ & _ & _ & _ & R & _). cbn. lia. }
      transitivity (zsum (map (fun c' => if c' <? c then 159 else 0) classes)); [| rewrite zsum_lt_indicator; lia].
      apply zsum_map_le. intros c' Hc'. apply In_classes in Hc'. destruct (Z.ltb_spec c' c) as [LT|GE].
      * transitivity (nsc st c'); [| pose proof (sg_small _ _ SGH c' Hc'); lia].
        unfold nsc. rewrite zcount_eq_zsum. apply zsum_map_le. intros [m b] Hin. cbn [fst snd]. unfold cls.
        apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
        destruct (H (m, b)); cbn; [| destruct (_ && _); unfold cnt_of; lia].
        destruct (stdg st m); cbn; [destruct (_ && _); unfold cnt_of; lia|]. destruct (m_sizeclass (MR st m) =? c'); cbn; unfold cnt_of; lia.
      * rewrite zcount_false; [lia|]. intros [m b] Hin. cbn [fst snd]. destruct (H (m, b)) eqn:Hh; [| reflexivity]. cbn.
        destruct (stdg st m); cbn; [reflexivity|]. destruct (Z.eqb_spec (m_sizeclass (MR st m)) c') as [E|]; [| reflexivity]. exfalso.
        destruct (HF m b Hin Hh) as (ai & p & i & _ & _ & _ & _ & R & _). lia.
    + rewrite zcount_false; [lia|]. intros [m b] Hin. cbn [fst snd]. destruct (H (m, b)) eqn:Hh; [| reflexivity]. exfalso.
      destruct (HF m b Hin Hh) as (ai & p & i & _ & _ & _ & _ & _ & C23). lia.
Qed.
End CAPS.

Section CAPS2.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SGH : SG st BL.
Hypothesis HAQ : AQ st BL P.
Let IM : inv_M X st LS := proj1 (proj2 (proj2 INV)).
Let IL : inv_L st LS := proj1 (proj2 (proj2 (proj2 INV))).
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma LS_le_LR_MIS c : 0 <= c < 48 -> LB_Inv.LS st BL c <= LR BL c + MIS st BL c.
Proof using st BL SGH. ltac2:(PinC.pin_clear [@st; @BL; @SGH]).
  intros Hc. unfold LB_Inv.LS, LR, MIS. apply zcount_cover2. intros k Hk Hs.
  destruct (sg_cls _ _ SGH k Hk) as (m & i & Es & C48 & _). unfold slotcls in Hs |- *. rewrite Es in Hs |- *. unfold cls in Hs |- *.
  apply Z.eqb_eq in Hs. destruct (C48 ltac:(lia)) as [SM [E|E]].
  - left. unfold isbig. rewrite E, Hs, Z.eqb_refl. destruct (Z.leb_spec MMAP_THRESHOLD (bsize k)); [lia| reflexivity].
  - right. rewrite Hs, E, Hs, !Z.eqb_refl. reflexivity.
Qed.

Theorem creation_room c : 0 <= c < 48 -> x_fresh X = None -> active st c = None -> gcnt st c <= CAP P c.
Proof using X st L BL LS P INV SGH HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SGH; @HAQ]).
  intros Hc HF HA.
  pose proof (all_in_use X st L BL LS INV c Hc HF HA) as A.
  pose proof (LS_le_LR_MIS c Hc) as B1. pose proof (aq_live _ _ _ HAQ c Hc) as B2. pose proof (sg_mis _ _ SGH c) as B3.
  pose proof (hosted_le X st L BL LS P INV SGH HAQ c Hc) as B4.
  unfold CAP, CAP0. destruct (x_pend X); lia.
Qed.

Definition slot0_blk (mb : aptr * aptr) : blk :=
  match find (fun k => aptr_eqb (bslot k) (slot_start' (MR st (fst mb)) 0)) BL with Some k => k | None => ((0%N, 0), 0, 0) end.

Lemma n63g_le : zcount (fun mb => m_sizeclass (MR st (fst mb)) =? 63) (gmetas st) <= n63 BL.
Proof using X st L BL LS INV SGH. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SGH; @IS; @IG]).
  unfold n63. apply (zcount_inj_le (dec_blk) _ _ slot0_blk); [apply gmetas_nodup| |].
  - intros [m b] Hin H63. apply Z.eqb_eq in H63. apply gmetas_in in Hin as [ai Hb]. cbn in H63.
    pose proof (sg_63 _ _ SGH b m ai Hb H63) as HB. unfold slot0_blk. cbn [fst].
    assert (EX : existsb (fun k => aptr_eqb (bslot k) (slot_start' (MR st m) 0)) BL = true).
    { apply existsb_exists. apply in_map_iff in HB as (k & Ek & Hk). exists k. split; [exact Hk| apply aptr_eqb_eq; exact Ek]. }
    destruct (existsb_find _ _ EX) as [k Hk]. rewrite Hk. apply find_some in Hk as [Hk Ek]. apply aptr_eqb_eq in Ek. split; [exact Hk|].
    destruct (sg_cls _ _ SGH k Hk) as (m' & i' & Es & _ & C63).
    pose proof (is_total _ _ _ IS b m 0 (ex_intro _ ai Hb) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)); lia)) as T.
    rewrite Ek, T in Es. assert (m' = m) by congruence. subst m'. unfold isbig. destruct (C63 H63) as [GE _]. apply Z.leb_le. exact GE.
  - intros [m1 b1] [m2 b2] H1 H2 P1 P2 E. unfold slot0_blk in E. cbn [fst] in E.
    apply Z.eqb_eq in P1. apply Z.eqb_eq in P2. cbn in P1, P2.
    apply gmetas_in in H1 as [ai1 Hb1]. apply gmetas_in in H2 as [ai2 Hb2].
    assert (EX1 : existsb (fun k => aptr_eqb (bslot k) (slot_start' (MR st m1) 0)) BL = true).
    { apply existsb_exists. pose proof (sg_63 _ _ SGH b1 m1 ai1 Hb1 P1) as HB. apply in_map_iff in HB as (k & Ek & Hk). exists k. split; [exact Hk| apply aptr_eqb_eq; exact Ek]. }
    assert (EX2 : existsb (fun k => aptr_eqb (bslot k) (slot_start' (MR st m2) 0)) BL = true).
    { apply existsb_exists. pose proof (sg_63 _ _ SGH b2 m2 ai2 Hb2 P2) as HB. apply in_map_iff in HB as (k & Ek & Hk). exists k. split; [exact Hk| apply aptr_eqb_eq; exact Ek]. }
    destruct (existsb_find _ _ EX1) as [k1 Hk1]. destruct (existsb_find _ _ EX2) as [k2 Hk2]. rewrite Hk1, Hk2 in E. subst k2.
    apply find_some in Hk1 as [_ E1]. apply find_some in Hk2 as [_ E2]. apply aptr_eqb_eq in E1. apply aptr_eqb_eq in E2.
    pose proof (is_total _ _ _ IS b1 m1 0 (ex_intro _ ai1 Hb1) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb1)); lia)) as T1.
    pose proof (is_total _ _ _ IS b2 m2 0 (ex_intro _ ai2 Hb2) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb2)); lia)) as T2.
    rewrite <- E1, E2, T2 in T1. assert (m1 = m2) by congruence. subst m2.
    f_equal. exact (gmetas_meta_inj X st L BL LS INV _ _ _ ltac:(apply gmetas_in; exists ai1; exact Hb1) ltac:(apply gmetas_in; exists ai2; exact Hb2)).
Qed.

Theorem ngroups_le : ngroups st <= NG P.
Proof using X st L BL LS P INV SGH HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SGH; @HAQ; @IG]).
  unfold ngroups, NG. rewrite <- zcount_true.
  etransitivity; [apply (zcount_cover2 (fun _ => true) (fun mb => m_sizeclass (MR st (fst mb)) <? 48) (fun mb => m_sizeclass (MR st (fst mb)) =? 63))|].
  { intros [m b] Hin _. cbn. destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & [[? ?]|[? _]]); [left; apply Z.ltb_lt; lia| right; apply Z.eqb_eq; assumption]. }
  pose proof n63g_le as N63. pose proof (aq_big _ _ _ HAQ) as A63.
  assert (C48 : zcount (fun mb => m_sizeclass (MR st (fst mb)) <? 48) (gmetas st) <= zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes)); [| lia].
  rewrite (zcount_by_class (fun mb => m_sizeclass (MR st (fst mb))) _ (gmetas st)).
  2:{ intros [m b] Hin Hlt. apply Z.ltb_lt in Hlt. cbn in Hlt |- *. destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & [[? ?]|[? _]]); lia. }
  apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  etransitivity; [apply (zcount_cover2 _ (fun mb => (cls st (fst mb) =? c) && stdg st (fst mb)) (fun mb => (cls st (fst mb) =? c) && negb (stdg st (fst mb))))|].
  { intros [m b] _ Hq. apply andb_prop in Hq as [_ E]. unfold cls. cbn in E |- *. rewrite E. destruct (stdg st m); auto. }
  change (zcount (fun mb => (cls st (fst mb) =? c) && stdg st (fst mb)) (gmetas st)) with (nstd st c).
  pose proof (nstd_le_gcnt X st L BL LS INV c Hc) as N1. pose proof (aq_slots _ _ _ HAQ c Hc) as A2. pose proof (tab_basic_ok c Hc) as (_ & CM & _).
  assert (D : nstd st c <= (CAP P c + 32) / cmax c) by (apply Z.div_le_lower_bound; lia).
  assert (NS : zcount (fun mb => (cls st (fst mb) =? c) && negb (stdg st (fst mb))) (gmetas st) <= nsc st c).
  { unfold nsc. rewrite zcount_eq_zsum. apply zsum_map_le. intros [m b] Hin. cbn [fst snd].
    apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)). destruct (_ && _); unfold cnt_of; lia. }
  pose proof (sg_small _ _ SGH c Hc). lia.
Qed.

Theorem ncarved_le_groups d : QM X st d -> c_free_meta_head (ctx st) = None -> x_zomb X = [] ->
  ncarved st <= ngroups st + zlen (x_idle X).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IL; @IM]).
  intros Q HFH HZ. unfold ncarved, ngroups.
  transitivity (zcount (fun _ : aptr => true) (map fst (gmetas st) ++ x_idle X)); [| rewrite zcount_true, zlen_app, zlen_map; lia].
  rewrite <- zcount_true.
  assert (EMP : LS LFree = []).
  { pose proof (il_head _ _ IL LFree) as HH. cbn in HH. rewrite HFH in HH. destruct (LS LFree); [reflexivity| cbn in HH; discriminate]. }
  apply (zcount_inj_le dec_ap _ _ fst); [apply mtl_nodup| |].
  - intros [m mr] Hin _. apply mtl_in in Hin. cbn. split; [| reflexivity]. apply in_app_iff.
    destruct (m_mem mr) as [b|] eqn:MM.
    + left. pose proof (im_group _ _ _ IM m b ltac:(rewrite (MR_of_lookup st m mr Hin); exact MM)) as [Hh|Hz]; [| rewrite HZ in Hz; destruct Hz].
      destruct Hh as [ai Hb]. apply in_map_iff. exists (m, b). split; [reflexivity| apply gmetas_in; exists ai; exact Hb].
    + destruct (qmm_leak _ _ _ Q m mr Hin MM) as [NN|ID]; [| right; exact ID]. exfalso.
      assert (INL : in_list LS m) by (apply (proj1 (il_link _ _ IL m)); rewrite (MR_of_lookup st m mr Hin); exact NN).
      destruct INL as [h Hh]. destruct h as [sc|].
      * destruct (il_active _ _ IL sc m Hh) as (_ & [b Hb] & _). rewrite (hosts_mem _ _ _ IM _ _ Hb) in MM || (pose proof (hosts_mem _ _ _ IM _ _ Hb) as MM2; rewrite (MR_of_lookup st m mr Hin) in MM2; rewrite MM2 in MM; discriminate).
        all: try discriminate.
      * rewrite EMP in Hh. destruct Hh.
  - intros [m1 r1] [m2 r2] H1 H2 _ _ E. cbn in E. subst m2. apply mtl_in in H1. apply mtl_in in H2. rewrite H1 in H2. inversion H2. reflexivity.
Qed.
End CAPS2.
End LB_Cnt.

Module LB_AG.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
Import stdpp.gmap.
Import STree Malloc KInv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Pres3 MI_Pres4 MI_WFree2 MI_Cnt
  MallocngStepsAndInvariant_AllocMeta.MI_WCreate2 MallocngStepsAndInvariant_AllocMeta.MI_WSlot LB_Tables LB_Inv LB_Sum
  LB_Bound LB_WNtf LB_XferF LB_QM LB_Cnt.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition cnt_tab_f (sc : Z) : bool :=
  (if sc <? 9 then (small_cnt sc 0 <=? 32) && (1 <=? small_cnt sc 0) else true) && (med_cnt (Z.land sc 3) <=? 32) && (1 <=? med_cnt (Z.land sc 3)).
Lemma cnt_tab_ok sc : 0 <= sc < 48 -> (sc < 9 -> 1 <= small_cnt sc 0 <= 32) /\ 1 <= med_cnt (Z.land sc 3) <= 32.
Proof.
  intros Hsc. assert (H : forallb cnt_tab_f classes = true) by (vm_compute; reflexivity).
  pose proof (forallb_classes _ H sc Hsc) as T. unfold cnt_tab_f in T.
  apply andb_prop in T as [T T3]. apply andb_prop in T as [T1 T2]. apply Z.leb_le in T2. apply Z.leb_le in T3.
  split; [| lia]. intros H9. replace (sc <? 9) with true in T1 by (symmetry; apply Z.ltb_lt; lia).
  apply andb_prop in T1 as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
Qed.

Lemma cnt0_of_ge128 sc u : 0 <= sc < 48 -> 128 <= u -> cnt0_of sc u = cmax sc.
Proof.
  intros Hsc Hu. destruct (cnt_tab_ok sc Hsc) as [S0 M0]. unfold cnt0_of, cmax, S_.
  destruct (Z.ltb_spec sc 9) as [L9|G9].
  - unfold small_cnt_pick. replace (u <? 4 * small_cnt sc 0) with false by (symmetry; apply Z.ltb_ge; specialize (S0 L9); lia). reflexivity.
  - f_equal. cbn [halve_even]. replace (u <? 4 * med_cnt (Z.land sc 3)) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
Qed.

Lemma bump_big size c : 8 <= c -> bump size c = c.
Proof. intros H. unfold bump. replace (c =? 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

Lemma adj_small sc size c : adj sc size c = c \/ adj sc size c <= 5.
Proof. unfold adj. repeat (destruct (_ && _); [right; lia|]). left. reflexivity. Qed.

Definition nest_host_f (sc : Z) : bool :=
  let size := UNIT * size_class sc in
  forallb (fun cnt0 => let cnt1 := bump size cnt0 in
     (PGSZ / 2 <? size * cnt1 + UNIT)
     || (let j := size_to_class (UNIT + cnt1 * size - IB) in (j =? 15) || (j =? 19) || (j =? 23))) (cnt0_list sc).
Lemma nest_host_all : forallb nest_host_f classes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nest_host sc u : 0 <= sc < 48 ->
  let size := UNIT * size_class sc in let cnt1 := bump size (cnt0_of sc u) in
  size * cnt1 + UNIT <= PGSZ / 2 ->
  let j := size_to_class (UNIT + cnt1 * size - IB) in j = 15 \/ j = 19 \/ j = 23.
Proof.
  intros Hsc. cbn zeta. intros HB. pose proof (forallb_classes _ nest_host_all sc Hsc) as T. unfold nest_host_f in T.
  rewrite forallb_forall in T. specialize (T _ (cnt0_in sc u)). cbn zeta in T.
  apply orb_prop in T as [T|T]; [apply Z.ltb_lt in T; lia|].
  apply orb_prop in T as [T|T]; [apply orb_prop in T as [T|T]|]; apply Z.eqb_eq in T; auto.
Qed.

Definition rank (c : Z) : Z := if c <? 15 then 0 else if c <? 19 then 1 else if c <? 23 then 2 else 3.
Lemma rank_host c j : 0 <= c < j -> (j = 15 \/ j = 19 \/ j = 23) -> rank c + 1 <= rank j <= 3.
Proof. intros Hc Hj. unfold rank. destruct Hj as [->|[->| ->]]; destruct (Z.ltb_spec c 15); destruct (Z.ltb_spec c 19); destruct (Z.ltb_spec c 23); cbn; lia. Qed.
Lemma rank_range c : 0 <= rank c <= 3.
Proof. unfold rank. destruct (c <? 15); [lia|]. destruct (c <? 19); [lia|]. destruct (c <? 23); lia. Qed.


Section AGTQ.
Variables (X X' : extras) (stI st : mstate) (L L' : mled) (BL : list blk) (LS LS' : lhead -> list aptr) (P : Z -> Z).
Variables (sc : Z) (m p : aptr) (cnt ai : Z).
Let st' := agt st sc m p cnt ai.
Hypothesis INV : INVL X stI L BL LS.
Hypothesis INV' : INVL X' st' L' BL LS'.
Hypothesis LKg : s_groups st = s_groups stI.
Hypothesis LKs : s_slots st = s_slots stI.
Hypothesis LKr : s_regions st = s_regions stI.
Hypothesis LKm : forall x, x <> m -> s_metas st !! x = s_metas stI !! x.
Hypothesis LKc : c_avail_meta_count (s_ctx st) = c_avail_meta_count (s_ctx stI) /\ c_avail_meta_areas (s_ctx st) = c_avail_meta_areas (s_ctx stI)
  /\ c_meta_alloc_shift (s_ctx st) = c_meta_alloc_shift (s_ctx stI).
Hypothesis Hm : s_metas st !! m <> None.
Hypothesis HmI : s_metas stI !! m = Some meta0.
Hypothesis Hp : s_groups stI !! p = None.
Hypothesis SGst : SG stI BL.
Hypothesis Q : QM X stI 0.
Hypothesis XI : forall x, In x (x_idle X) -> x = m \/ In x (x_idle X').
Hypothesis HAQ : AQ stI BL P.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis ROOM : gcnt stI sc <= CAP P sc.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis NEWG : m_sizeclass (MR st' m) = sc /\ m_last_idx (MR st' m) = cnt - 1.
Hypothesis QG_map : m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots stI !! p = None.
Hypothesis QG_nest : m_maplen (MR st' m) = 0 -> exists g i, s_slots stI !! p = Some (g, i) /\ m_sizeclass (MR stI g) <= 23
   /\ (stdg st' m = true -> m_sizeclass (MR stI g) = bighost sc).
Hypothesis QG_std : stdg st' m = true -> (m_maplen (MR st' m) = 0 <-> std_nested sc = true) /\ (m_maplen (MR st' m) <> 0 -> m_maplen (MR st' m) * 4096 = std_len sc).
Hypothesis QG_small : stdg st' m = false -> gcnt stI sc < 128.

Lemma MR_st x : x <> m -> MR st x = MR stI x.
Proof using stI st m LKm. ltac2:(PinC.pin_clear [@stI; @st; @m; @LKm]). intros NE. unfold MR, get_meta_rec. rewrite (LKm
  x NE). reflexivity. Qed.

Let IM := proj1 (proj2 (proj2 INV)).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let IM' := proj1 (proj2 (proj2 INV')).
Let IG' := proj1 (proj2 (proj2 (proj2 (proj2 INV')))).
Let IS' := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV'))))).

Lemma aq_old x : (exists b, hosts stI b x) -> x <> m /\ MR st' x = MR stI x.
Proof using X stI st L BL LS sc m p cnt ai INV LKm HmI. ltac2:(PinC.pin_clear [@X; @stI; @st; @L; @BL; @LS; @sc; @m; @p;
  @cnt; @ai; @INV; @LKm; @HmI; @IM; @st']).
  intros [b [aix Hb]]. assert (NE : x <> m).
  { intros ->. pose proof (hosts_mem _ _ _ IM _ _ (ex_intro _ aix Hb)) as MM. rewrite (MR_of_lookup stI m meta0 HmI) in MM. cbn in MM. discriminate. }
  split; [exact NE|]. unfold st'. rewrite agt_MR_other by exact NE. apply MR_st. exact NE.
Qed.

Lemma aq_groups : s_groups st' = <[p := mkGhdr (Some m) (Z.land ai 31)]> (s_groups stI).
Proof using stI st sc m p cnt ai LKg. ltac2:(PinC.pin_clear [@stI; @st; @sc; @m; @p; @cnt; @ai; @LKg; @st']). unfold
  st'. rewrite agt_groups, LKg. reflexivity. Qed.

Lemma aq_hosts_old b x : hosts stI b x -> hosts st' b x.
Proof using X' stI st L' BL LS' sc m p cnt ai INV' LKg Hp NEWG QG_map QG_nest QG_std QG_small. ltac2:(PinC.pin_clear
  [@X'; @stI; @st; @L'; @BL; @LS'; @sc; @m; @p; @cnt; @ai; @INV'; @LKg; @Hp; @NEWG; @QG_map; @QG_nest; @QG_std;
  @QG_small]).
  intros [aix Hb]. exists aix. rewrite aq_groups. rewrite lookup_insert_ne; [exact Hb|]. intros ->. rewrite Hp in Hb. discriminate.
Qed.

Lemma aq_slots_old s v : s_slots stI !! s = Some v -> s_slots st' !! s = Some v.
Proof using X X' stI st L L' BL LS LS' sc m p cnt ai INV INV' LKg LKm HmI Hp NEWG QG_map QG_nest QG_std QG_small.
  ltac2:(PinC.pin_clear [@X; @X'; @stI; @st; @L; @L'; @BL; @LS; @LS'; @sc; @m; @p; @cnt; @ai; @INV; @INV'; @LKg; @LKm;
  @HmI; @Hp; @NEWG; @QG_map; @QG_nest; @QG_std; @QG_small; @IS; @IS']).
  intros Hs. destruct v as [x i]. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hi & Es).
  destruct (aq_old x (ex_intro _ b Hb)) as [NE MRx].
  pose proof (is_total _ _ _ IS' b x i (aq_hosts_old b x Hb) ltac:(rewrite MRx; exact Hi)) as T. rewrite MRx, <- Es in T. exact T.
Qed.

Lemma aq_gmetas : Permutation (gmetas st') ((m, p) :: gmetas stI).
Proof using stI st sc m p cnt ai LKg Hp. ltac2:(PinC.pin_clear [@stI; @st; @sc; @m; @p; @cnt; @ai; @LKg; @Hp]).
  unfold gmetas, groups_l. rewrite aq_groups.
  etransitivity; [apply Permutation_flat_map; apply mtl_insert; exact Hp|]. cbn. apply Permutation_refl.
Qed.

Lemma aq_stdg_old x : (exists b, hosts stI b x) -> stdg st' x = stdg stI x.
Proof using X stI st L BL LS sc m p cnt ai INV LKm HmI. ltac2:(PinC.pin_clear [@X; @stI; @st; @L; @BL; @LS; @sc; @m; @p;
  @cnt; @ai; @INV; @LKm; @HmI]). intros Hx. destruct (aq_old x Hx) as [_ E]. unfold stdg, cls. rewrite E. reflexivity.
  Qed.

Lemma aq_slotcls_old s : s_slots stI !! s <> None -> slotcls st' s = slotcls stI s.
Proof using X X' stI st L L' BL LS LS' sc m p cnt ai INV INV' LKg LKm HmI Hp NEWG QG_map QG_nest QG_std QG_small.
  ltac2:(PinC.pin_clear [@X; @X'; @stI; @st; @L; @L'; @BL; @LS; @LS'; @sc; @m; @p; @cnt; @ai; @INV; @INV'; @LKg; @LKm;
  @HmI; @Hp; @NEWG; @QG_map; @QG_nest; @QG_std; @QG_small; @IS]).
  intros Hs. destruct (s_slots stI !! s) as [[x i]|] eqn:E; [| congruence]. unfold slotcls. rewrite (aq_slots_old _ _ E), E.
  destruct (is_valid _ _ _ IS _ _ _ E) as ([b Hb] & _). destruct (aq_old x (ex_intro _ b Hb)) as [_ MRx]. unfold cls. rewrite MRx. reflexivity.
Qed.

Lemma gmetas_hosts x b : In (x, b) (gmetas stI) -> exists b', hosts stI b' x.
Proof using stI. ltac2:(PinC.pin_clear [@stI]). intros H. apply gmetas_in in H as [aix Hb]. exists b, aix. exact Hb.
  Qed.

Lemma aq_sum (F F' : aptr * aptr -> Z) :
  (forall x b, In (x, b) (gmetas stI) -> F' (x, b) = F (x, b)) ->
  zsum (map F' (gmetas st')) = F' (m, p) + zsum (map F (gmetas stI)).
Proof using stI st sc m p cnt ai LKg Hp. ltac2:(PinC.pin_clear [@stI; @st; @sc; @m; @p; @cnt; @ai; @LKg; @Hp]).
  intros HF. rewrite (zsum_map_perm _ _ _ aq_gmetas). cbn [map]. rewrite zsum_cons. f_equal. apply zsum_map_ext. intros [x b] Hin. apply HF. exact Hin.
Qed.
Lemma aq_count (F F' : aptr * aptr -> bool) :
  (forall x b, In (x, b) (gmetas stI) -> F' (x, b) = F (x, b)) ->
  zcount F' (gmetas st') = (if F' (m, p) then 1 else 0) + zcount F (gmetas stI).
Proof using stI st sc m p cnt ai LKg Hp. ltac2:(PinC.pin_clear [@stI; @st; @sc; @m; @p; @cnt; @ai; @LKg; @Hp]). intros
  HF. rewrite !zcount_eq_zsum. apply (aq_sum (fun x => if F x then 1 else 0)). intros x b Hin. rewrite (HF x b Hin).
  reflexivity. Qed.

Lemma aq_gcnt c : gcnt st' c = (if sc =? c then cnt else 0) + gcnt stI c.
Proof using X stI st L BL LS sc m p cnt ai INV LKg LKm HmI Hp NEWG. ltac2:(PinC.pin_clear [@X; @stI; @st; @L; @BL; @LS;
  @sc; @m; @p; @cnt; @ai; @INV; @LKg; @LKm; @HmI; @Hp; @NEWG]).
  rewrite !gcnt_gmetas. rewrite (aq_sum (fun mb => if m_sizeclass (MR stI (fst mb)) =? c then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cnt_of. rewrite E1, E2. destruct (sc =? c); lia.
  - intros x b Hin. cbn [fst]. destruct (aq_old x (gmetas_hosts x b Hin)) as [_ E]. rewrite E. reflexivity.
Qed.

Lemma aq_nsc c : nsc st' c = (if (sc =? c) && negb (stdg st' m) then cnt else 0) + nsc stI c.
Proof using X stI st L BL LS sc m p cnt ai INV LKg LKm HmI Hp NEWG. ltac2:(PinC.pin_clear [@X; @stI; @st; @L; @BL; @LS;
  @sc; @m; @p; @cnt; @ai; @INV; @LKg; @LKm; @HmI; @Hp; @NEWG]).
  unfold nsc. rewrite (aq_sum (fun mb => if (cls stI (fst mb) =? c) && negb (stdg stI (fst mb)) then cnt_of (MR stI (fst mb)) else 0)).
  - cbn [fst]. destruct NEWG as [E1 E2]. unfold cls, cnt_of. rewrite E1, E2. replace (cnt - 1 + 1) with cnt by lia. reflexivity.
  - intros x b Hin. cbn [fst]. pose proof (gmetas_hosts x b Hin) as Hx. rewrite (aq_stdg_old x Hx). destruct (aq_old x Hx) as [_ E]. unfold cls. rewrite E. reflexivity.
Qed.

Lemma aq_ncarved : ncarved st' = ncarved stI.
Proof using stI st sc m p cnt ai LKm LKc Hm HmI Hsc CNT NEWG. ltac2:(PinC.pin_clear [@stI; @st; @sc; @m; @p; @cnt; @ai;
  @LKm; @LKc; @Hm; @HmI; @Hsc; @CNT; @NEWG; @st']).
  transitivity (ncarved st).
  - destruct (s_metas st !! m) as [r|] eqn:E; [| congruence]. unfold ncarved, st'. rewrite agt_metas. unfold zlen.
    rewrite (Permutation_length (mtl_insert_old (s_metas st) m _ r E)), (Permutation_length (mtl_delete (s_metas st) m r E)). reflexivity.
  - apply ncarved_dom. intros x. destruct (aptr_eq_dec x m) as [->|NE]; [rewrite HmI; split; [congruence| intros _; exact Hm]|]. rewrite (LKm x NE). tauto.
Qed.

Lemma aq_LS c : LB_Inv.LS st' BL c = LB_Inv.LS stI BL c.
Proof using X X' stI st L L' BL LS LS' sc m p cnt ai INV INV' LKg LKm HmI Hp NEWG QG_map QG_nest QG_std QG_small.
  ltac2:(PinC.pin_clear [@X; @X'; @stI; @st; @L; @L'; @BL; @LS; @LS'; @sc; @m; @p; @cnt; @ai; @INV; @INV'; @LKg; @LKm;
  @HmI; @Hp; @NEWG; @QG_map; @QG_nest; @QG_std; @QG_small; @IS]).
  unfold LB_Inv.LS. apply zcount_ext. intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). rewrite (aq_slotcls_old (bslot k)); [reflexivity| rewrite Hs; discriminate].
Qed.
Lemma aq_MIS c : MIS st' BL c = MIS stI BL c.
Proof using X X' stI st L L' BL LS LS' sc m p cnt ai INV INV' LKg LKm HmI Hp NEWG QG_map QG_nest QG_std QG_small.
  ltac2:(PinC.pin_clear [@X; @X'; @stI; @st; @L; @L'; @BL; @LS; @LS'; @sc; @m; @p; @cnt; @ai; @INV; @INV'; @LKg; @LKm;
  @HmI; @Hp; @NEWG; @QG_map; @QG_nest; @QG_std; @QG_small; @IS]).
  unfold MIS. apply zcount_ext. intros k Hk. destruct (is_blocks _ _ _ IS k Hk) as (x & i & Hs & _). rewrite (aq_slotcls_old (bslot k)); [reflexivity| rewrite Hs; discriminate].
Qed.

Theorem agt_quant : SG st' BL /\ QM X' st' 0 /\ AQ st' BL P.
Proof using X X' stI st L L' BL LS LS' P sc m p cnt ai INV INV' LKg LKr LKm LKc Hm HmI Hp SGst Q XI HAQ Hsc ROOM CNT
  NEWG QG_map QG_nest QG_std QG_small. ltac2:(PinC.pin_clear [@X; @X'; @stI; @st; @L; @L'; @BL; @LS; @LS'; @P; @sc; @m;
  @p; @cnt; @ai; @INV; @INV'; @LKg; @LKr; @LKm; @LKc; @Hm; @HmI; @Hp; @SGst; @Q; @XI; @HAQ; @Hsc; @ROOM; @CNT; @NEWG;
  @QG_map; @QG_nest; @QG_std; @QG_small; @st'; @IS; @IG]).
  destruct NEWG as [E1 E2].
  assert (GRP' : forall b x aix, s_groups st' !! b = Some (mkGhdr (Some x) aix) -> (x = m /\ b = p) \/ (x <> m /\ s_groups stI !! b = Some (mkGhdr (Some x) aix) /\ MR st' x = MR stI x)).
  { intros b x aix Hb. rewrite aq_groups in Hb. destruct (aptr_eq_dec b p) as [->|NE].
    - rewrite lookup_insert_eq in Hb. inversion Hb. left. auto.
    - rewrite lookup_insert_ne in Hb by congruence. right. destruct (aq_old x (ex_intro _ b (ex_intro _ aix Hb))) as [NEx MRx]. auto. }
  split; [| split].
  - destruct SGst as [S1 S2 S3 S4 S5 S6 S7]. constructor.
    + intros k Hk. destruct (S1 k Hk) as (x & i & Hs & C1 & C2). exists x, i. split; [exact (aq_slots_old _ _ Hs)|].
      destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & _). destruct (aq_old x (ex_intro _ b Hb)) as [_ MRx]. rewrite MRx. auto.
    + intros c. rewrite aq_MIS. apply S2.
    + intros b x aix Hb Hc Hml. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * rewrite E1, E2 in *. unfold cnt_of. rewrite E2. replace (cnt - 1 + 1) with cnt by lia. exact (proj1 (QG_map Hml)).
      * rewrite MRx in *. exact (S3 _ _ _ Hb0 Hc Hml).
    + intros b x aix Hb SD. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * rewrite E1. destruct (QG_std SD) as [Q1 Q3]. split; [exact Q1|]. split; [| exact Q3].
        intros Z0. destruct (QG_nest Z0) as (g & i & Hs & _ & BH). exists g, i. split; [exact (aq_slots_old _ _ Hs)|].
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact (BH SD).
      * rewrite (aq_stdg_old x (ex_intro _ b (ex_intro _ aix Hb0))) in SD. rewrite MRx. destruct (S4 _ _ _ Hb0 SD) as (Q1 & Q2 & Q3).
        split; [exact Q1|]. split; [| exact Q3]. intros Z0. destruct (Q2 Z0) as (g & i & Hs & Eg). exists g, i. split; [exact (aq_slots_old _ _ Hs)|].
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact Eg.
    + intros c Hc. rewrite aq_nsc. specialize (S5 c Hc). destruct (Z.eqb_spec sc c) as [<-|NE]; cbn [andb]; [| lia].
      destruct (stdg st' m) eqn:SD; cbn [negb]; [lia|]. pose proof (QG_small eq_refl). pose proof (nsc_le_gcnt X stI L BL LS INV sc). lia.
    + intros b x aix Hb H63. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)]; [rewrite E1 in H63; lia|]. rewrite MRx in *. exact (S6 _ _ _ Hb0 H63).
    + intros b x aix g i Hb Z0 Hs'. destruct (GRP' _ _ _ Hb) as [[-> ->]|(NE & Hb0 & MRx)].
      * destruct (QG_nest Z0) as (g0 & i0 & Hs & C23 & _). rewrite (aq_slots_old _ _ Hs) in Hs'. assert (g0 = g) by congruence. subst g0.
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact C23.
      * rewrite MRx in Z0. destruct (g_nest _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb0) Z0) as (g0 & i0 & Hs & _).
        rewrite (aq_slots_old _ _ Hs) in Hs'. assert (g0 = g /\ i0 = i) as [-> ->] by (split; congruence).
        destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bg Hbg] & _). destruct (aq_old g (ex_intro _ bg Hbg)) as [_ MRg]. rewrite MRg. exact (S7 _ _ _ _ _ Hb0 Z0 Hs).
  - destruct LKc as (C1 & C2 & C3).
    assert (RG' : s_regions st' = s_regions stI) by (unfold st'; rewrite agt_regions; exact LKr).
    assert (AP' : apages st' = apages stI) by (apply apages_ext; [exact RG'| unfold st'; rewrite agt_ctx; cbn; exact C2]).
    assert (CK' : c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx stI)) by (unfold st'; rewrite agt_ctx; cbn; exact C1).
    assert (SH' : c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx stI)) by (unfold st'; rewrite agt_ctx; cbn; exact C3).
    destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?RG', ?aq_ncarved, ?AP', ?CK', ?SH'; auto.
    intros x mr Hx Z0. unfold st' in Hx. rewrite agt_metas in Hx. destruct (aptr_eq_dec x m) as [->|NE].
    + rewrite lookup_insert_eq in Hx. inversion Hx. subst mr. exfalso. revert Z0.
      destruct (MR st m). cbn. discriminate.
    + rewrite lookup_insert_ne in Hx by congruence. rewrite (LKm x NE) in Hx.
      destruct (Q1 x mr Hx Z0) as [N0|I0]; [left; exact N0|]. destruct (XI x I0) as [->|I1]; [congruence| right; exact I1].
  - destruct HAQ as [A1 A2 A3 A4 A5]. constructor; auto.
    + intros c Hc. rewrite aq_gcnt. specialize (A2 c Hc). destruct (Z.eqb_spec sc c) as [<-|NE]; lia.
    + rewrite aq_ncarved. exact A4.
Qed.
End AGTQ.
End LB_AG.

Module NFKern.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode NodesMm04.
Import Prelim STree Malloc KInv KStep PState KLink KEv Relim StepB EKPlace Gap.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* The last premise is the window that Lib/NodesMm04's nstep_mmap_rw_err_refusable and nstep_mmap_none_err_refusable
   take. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma nstep_mmap_anon_err_forced : forall len prot mo rsp mo' evs,
  0 < len -> mmap_len len < 2^63 -> (prot = PROT_NONE \/ prot = PROT_RW) ->
  nstep (NMmap 0 len prot MAPF) mo rsp mo' evs ->
  errno_of (eff_ret rsp) <> None ->
  LMm.task_unmapped_base + mmap_len len <= mmap_top (m_vmmaps mo) ->
  (prot = PROT_RW /\ Mmap.mmap_grant_refusable (Z_to_bv 64 MAPF) mo (mmap_len len) = true)
  \/ (prot = PROT_NONE /\ Mmap.mmap_reserve_refusable mo (mmap_len len) = true).
Proof.
  intros len prot mo rsp mo' evs Hlen Hlen2 Hp H He Hwin. pose proof (mmap_len_ge len Hlen) as ML.
  destruct (errno_of (eff_ret rsp)) as [e|] eqn:E; [|congruence].
  destruct Hp as [-> | ->].
  - right. split; [reflexivity|].
    destruct (nstep_mmap_none_err_refusable 0 len PROT_NONE MAPF ltac:(lia) mo rsp mo' evs e eq_refl Hwin H E) as (_ & R & _). exact R.
  - left. split; [reflexivity|].
    destruct (nstep_mmap_rw_err_refusable 0 len PROT_RW MAPF ltac:(lia) mo rsp mo' evs e eq_refl Hwin H E) as (_ & R & _). exact R.
Qed.

Lemma NF_mmap_anon : forall len prot mo,
  0 < len -> mmap_len len < 2^63 -> (prot = PROT_NONE \/ prot = PROT_RW) ->
  m_vm_lazy mo = [] -> m_vm_materialized mo = [] ->
  vm_live_bytes (m_vmmaps mo) + mmap_len len <= vm_limit (m_vmmaps mo) ->
  Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  LMm.task_unmapped_base + mmap_len len <= mmap_top (m_vmmaps mo) ->
  NF (NMmap 0 len prot MAPF) mo.
Proof.
  intros len prot mo Hlen Hlen2 Hp Hlz Hmt Hbud Hgap Hwin rsp mo' evs Hst.
  destruct (errno_of (eff_ret rsp)) eqn:E; [|reflexivity]. exfalso.
  destruct (nstep_mmap_anon_err_forced len prot mo rsp mo' evs Hlen Hlen2 Hp Hst ltac:(rewrite E; discriminate) Hwin) as [[_ R]|[_ R]].
  - rewrite (grant_refusable_false_intro (Z_to_bv 64 MAPF) mo (mmap_len len) eq_refl) in R; [discriminate| | exact Hgap].
    pose proof (backing_le_live mo Hlz Hmt). lia.
  - rewrite (reserve_refusable_false_intro mo (mmap_len len) Hgap) in R. discriminate.
Qed.

Lemma NF_mmap_fixed : forall a mo,
  let h := m_vmmaps mo in
  0 < a -> a + PGSZ <= alloc_top h -> a mod 4096 = 0 ->
  region_free (vm_reserved h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true ->
  map_contains (vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true ->
  NF (NMmap a PGSZ PROT_NONE MAPFX) mo.
Proof.
  intros a mo h Ha Hc Hal Hrf Hmc rsp mo' evs Hst. pose proof (alloc_top_lt h) as HT. unfold two_pow_64 in HT.
  assert (ML : mmap_len PGSZ = PGSZ) by reflexivity.
  destruct (nstep_mmap_fixed_none_no_err a PGSZ PROT_NONE MAPFX ltac:(unfold PGSZ; lia) ltac:(lia) Hal
              ltac:(rewrite ML; lia) mo rsp mo' evs eq_refl Hst) as (E & _ & _).
  exact E.
Qed.

Lemma NF_mprotect : forall a mo,
  let h := m_vmmaps mo in
  0 <= a -> a + PGSZ < 2^64 -> a mod 4096 = 0 ->
  map_contains (vm_noaccess h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true ->
  map_contains (vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true ->
  vm_live_bytes h <= vm_limit h -> minv mo ->
  NF (NMprotect a PGSZ PROT_RW) mo.
Proof.
  intros a mo h Ha Hb Hal Hcn Hcm Hl Hmi rsp mo' evs Hst.
  assert (ML : mmap_len PGSZ = PGSZ) by reflexivity.
  destruct (errno_of (eff_ret rsp)) as [e|] eqn:E; [|reflexivity]. exfalso.
  destruct (nstep_mprotect_err_refusable a PGSZ ltac:(unfold PGSZ; lia) Ha Hal ltac:(rewrite ML; lia) mo rsp mo' evs e Hst E)
    as (_ & _ & _ & _ & _ & R).
  rewrite ML in R. rewrite (mprotect_refusable_false_intro a PGSZ mo) in R; [discriminate|].
  eapply Z.le_trans; [apply backing_le_live| ].
  - unfold mprotect_model_next. rewrite m_vm_lazy_with_vmmaps. apply Hmi.
  - unfold mprotect_model_next. rewrite m_vm_materialized_with_vmmaps. apply Hmi.
  - unfold mprotect_model_next. rewrite m_vmmaps_with_vmmaps. cbn [vm_limit]. unfold vm_live_bytes in *. cbn [vm_maps]. exact Hl.
Qed.

Lemma mmap_answer_ok_of_free : forall L pbrk mo a len,
  KL L pbrk mo -> 0 < len < LEN_MAX ->
  let h := m_vmmaps mo in let n := mmap_len len in
  0 < a -> a mod 4096 = 0 -> a + n <= ld_atop L ->
  region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 n) = true ->
  mmap_answer_ok (ld_atop L) (lranges L) len a = true /\ is_err a = false.
Proof.
  intros L pbrk mo a len HK Hlen h n A2 A1 A3 Hrf. pose proof (KL_atop_lt _ _ _ HK) as Hcl.
  pose proof (mmap_len_ge len ltac:(lia)) as Hn1. pose proof (mmap_len_pos_pg len ltac:(lia)) as Hn2. fold n in Hn1, Hn2.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  pose proof (region_free_app_r _ _ _ _ Hrf) as Hrfm.
  pose proof (fun b0 l0 H => went_In_bounds _ _ _ b0 l0 HK H) as WB.
  assert (Hround : round_up_pg len = n) by (subst n; apply round_up_pg_eq).
  assert (Dgm : forall b0 l0, (In (b0, l0) (ld_groups L) \/ exists k, In (b0, l0, k) (ld_metas L)) ->
                 a + n <= b0 \/ b0 + mmap_len l0 <= a).
  { intros b0 l0 H. pose proof (WB b0 l0 H) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (region_free_disj _ _ _ _ Hrfm B4) as D. rewrite B5, B6, Ua, Un in D. exact D. }
  assert (Dbrk : forall b0 l0, ld_brkreg L = Some (b0, l0) -> a + n <= b0 + PGSZ \/ b0 + l0 <= a).
  { intros b0 l0 E. pose proof (kl_brkreg _ _ _ HK b0 l0 E) as (R1 & R2 & R3 & R4 & R5 & Rcov).
    pose proof (wcov_rf_disj _ _ _ _ _ Rcov Hrfm ltac:(rewrite Un; lia) ltac:(clear -R3; unfold PGSZ in *; lia)) as D. rewrite Ua, Un in D. exact D. }
  split.
  - unfold mmap_answer_ok. apply orb_true_intro. right. rewrite Hround.
    rewrite (proj2 (Z.ltb_lt 0 a)) by lia. unfold PGSZ at 1. rewrite A1, Z.eqb_refl. rewrite (proj2 (Z.leb_le _ _) A3). cbn [andb].
    unfold ranges_free. apply forallb_forall. intros [lo m] Hin. cbn [fst snd]. unfold iv_disjoint.
    enough (a + n <= lo \/ lo + m <= a) as D.
    { destruct D as [D|D]; [rewrite (proj2 (Z.leb_le _ _) D); reflexivity| rewrite (proj2 (Z.leb_le _ _) D); apply orb_true_r]. }
    apply In_lranges in Hin as [H|[(b0 & l0 & H & E)|[(b0 & l0 & k & H & E)|(b0 & l0 & H & E)]]].
    + (* kl_resv is an exists; KEv's KL_resv_in opens it, as in KEv itself. *)
      apply (KL_resv_in _ _ _ _ HK) in H as ([e sz] & E & H). unfold wwZ in E. cbn [fst snd] in E. injection E as <- <-.
      pose proof (region_free_In _ _ _ _ _ Hrf (in_or_app _ _ _ (or_introl H))) as D. rewrite Ua, Un in D. exact D.
    + injection E as -> ->. rewrite round_up_pg_eq. fold (mmap_len l0). apply Dgm. left; exact H.
    + injection E as -> ->. rewrite round_up_pg_eq. fold (mmap_len l0). apply Dgm. right; exists k; exact H.
    + injection E as -> ->. pose proof (kl_brkreg _ _ _ HK b0 l0 H) as (R1 & R2 & R3 & R4 & R5 & _).
      rewrite round_up_pg_aligned by (unfold PGSZ in R4; exact R4). pose proof (Dbrk b0 l0 H). lia.
  - unfold is_err, TWO64. apply Z.ltb_ge. lia.
Qed.
End NFKern.

Module LB_KCount.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe STree Malloc
  Prog KInv KStep KLink KEv Relim StepB Gap NFKern LB_Kernel.
Import ProgDeps.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition abovef (e : word * word) : bool := FLOOR <? ghi e.
Definition kcnt (l : list (word * word)) : Z := Z.of_nat (length (List.filter abovef l)).
Definition gabove (g : Z * Z) : bool := FLOOR <? fst g + mmap_len (snd g).
Definition mabove (m : Z * Z * Z) : bool := FLOOR <? fst (fst m) + mmap_len (snd (fst m)).
Definition lcnt (L : mled) : Z :=
  Z.of_nat (length (List.filter gabove (ld_groups L))) + Z.of_nat (length (List.filter mabove (ld_metas L))).

Lemma kcnt_cons e l : kcnt (e :: l) = (if abovef e then 1 else 0) + kcnt l.
Proof. unfold kcnt. cbn. destruct (abovef e); cbn [length]; lia. Qed.
Lemma kcnt_app l1 l2 : kcnt (l1 ++ l2) = kcnt l1 + kcnt l2.
Proof. unfold kcnt. rewrite filter_app, length_app. lia. Qed.
Lemma kcnt_nonneg l : 0 <= kcnt l.
Proof. unfold kcnt. lia. Qed.

Lemma lcnt_le_len L : lcnt L <= Z.of_nat (length (ld_groups L)) + Z.of_nat (length (ld_metas L)).
Proof. unfold lcnt. pose proof (length_filter_le gabove (ld_groups L)). pose proof (length_filter_le mabove (ld_metas L)). lia. Qed.

Lemma lcnt_set_brkph v L : lcnt (set_brkph v L) = lcnt L. Proof. reflexivity. Qed.
Lemma lcnt_set_brkreg v L : lcnt (set_brkreg v L) = lcnt L. Proof. reflexivity. Qed.
Lemma lcnt_set_live v L : lcnt (set_live v L) = lcnt L. Proof. reflexivity. Qed.
Lemma lcnt_add_group a len L :
  lcnt (set_groups ((a, len) :: ld_groups L) L) = (if gabove (a, len) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (gabove (a, len)); cbn [length]; lia. Qed.
Lemma lcnt_add_meta a len L :
  lcnt (set_metas ((a, len, 0) :: ld_metas L) L) = (if mabove (a, len, 0) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (mabove (a, len, 0)); cbn [length]; lia. Qed.
Lemma lcnt_bump a L : lcnt (set_metas (map (bump_meta a) (ld_metas L)) L) = lcnt L.
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_metas]. f_equal. f_equal.
  induction (ld_metas L) as [|[[b l] k] ms IH]; [reflexivity|]. cbn [map List.filter].
  assert (E : mabove (bump_meta a (b, l, k)) = mabove (b, l, k)).
  { unfold bump_meta. destruct (b + (1 + k) * PGSZ =? a); reflexivity. }
  rewrite E. destruct (mabove (b, l, k)); cbn [length]; rewrite IH; reflexivity.
Qed.

Lemma g_remove_notin a (l : list (Z * Z)) : ~ In a (map fst l) -> g_remove a l = l.
Proof.
  induction l as [|[b n] l IH]; intros NI; [reflexivity|]. cbn. destruct (Z.eqb_spec b a) as [->|NE].
  - exfalso. apply NI. left. reflexivity.
  - rewrite IH; [reflexivity|]. intros Hin. apply NI. right. exact Hin.
Qed.

Lemma lcnt_remove_group L a l0 : List.NoDup (map fst (ld_groups L)) -> In (a, l0) (ld_groups L) ->
  lcnt (set_groups (g_remove a (ld_groups L)) L) = lcnt L - (if gabove (a, l0) then 1 else 0).
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_groups]. intros ND Hin.
  enough (E : Z.of_nat (length (List.filter gabove (g_remove a (ld_groups L)))) =
             Z.of_nat (length (List.filter gabove (ld_groups L))) - (if gabove (a, l0) then 1 else 0)) by lia.
  revert ND Hin. generalize (ld_groups L). intros gs ND Hin.
  induction gs as [|[b n] gs IH]; [destruct Hin|]. cbn in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [g_remove fst]. destruct (Z.eqb_spec b a) as [->|NE].
  - destruct Hin as [E|Hin].
    + injection E as ->. cbn. destruct (gabove (a, l0)); cbn [length]; lia.
    + exfalso. apply NI. apply in_map_iff. exists (a, l0). auto.
  - destruct Hin as [E|Hin]; [injection E; intros; subst; congruence|].
    cbn. specialize (IH ND' Hin). destruct (gabove (b, n)); cbn [length]; lia.
Qed.

Lemma kcnt_map_remove maps aw nw : In (aw, nw) maps ->
  kcnt (map_remove maps aw) <= kcnt maps - (if abovef (aw, nw) then 1 else 0).
Proof.
  intros Hin. unfold map_remove. induction maps as [|e l IH]; [destruct Hin|].
  cbn [List.filter]. destruct Hin as [->|Hin].
  - cbn [fst]. rewrite bv_eqb_refl. cbn [negb]. rewrite kcnt_cons.
    assert (kcnt (List.filter (fun p : word * word => negb (bv_eqb (fst p) aw)) l) <= kcnt l); [|destruct (abovef (aw, nw)); lia].
    clear IH. induction l as [|e' l' IH']; cbn [List.filter]; [lia|]. destruct (negb _); rewrite ?kcnt_cons; destruct (abovef e'); lia.
  - specialize (IH Hin). destruct (negb (bv_eqb (fst e) aw)); rewrite ?kcnt_cons; destruct (abovef e); lia.
Qed.


(* vm_reserved also holds the vDSO pair (at most 2 entries, 0x14000 bytes; KLink kl_resv), so the reserved bound is 2^30
   + 0x14000; and the run's mmap base, which no step changes (vm_only), is at least mmap_base_min: the window premise of
   the NULL-hint grants (NFKern) reads it through mmap_top. *)
Definition LNstat (h : VmMaps) : Prop :=
  bv_unsigned (vm_start_brk h) + 2^34 + 8 * PGSZ <= FLOOR
  /\ 2^31 <= vm_limit h
  /\ live_bytes (vm_reserved h) <= 2^30 + 0x14000
  /\ mmap_base_min <= bv_unsigned (vm_mmap_base h).

Definition LN (L : mled) (mo : Model) : Prop :=
  kcnt (vm_maps (m_vmmaps mo)) <= lcnt L
  /\ LNstat (m_vmmaps mo)
  /\ (forall b l, ld_brkreg L = Some (b, l) -> b = bv_unsigned (vm_start_brk (m_vmmaps mo))).

Lemma LN_intro L mo : kcnt (vm_maps (m_vmmaps mo)) <= lcnt L -> LNstat (m_vmmaps mo) ->
  (forall b l, ld_brkreg L = Some (b, l) -> b = bv_unsigned (vm_start_brk (m_vmmaps mo))) -> LN L mo.
Proof. intros. split; [|split]; assumption. Qed.

Lemma LN_frame L L' mo mo' :
  LN L mo ->
  vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo) -> vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo) ->
  vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo) ->
  lcnt L' = lcnt L -> ld_brkreg L' = ld_brkreg L ->
  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) ->
  LN L' mo'.
Proof.
  intros (C & (S1 & S2 & S3 & S4) & B) E1 E2 E3 E4 E5 E6 E7. split; [|split].
  - rewrite E1, E5. exact C.
  - unfold LNstat. rewrite E2, E3, E4, E7. auto.
  - rewrite E6, E2. exact B.
Qed.


Lemma brk_model_next_limit' : forall h req r, vm_limit (brk_model_next h req r) = vm_limit h.
Proof. reflexivity. Qed.
Lemma brk_model_next_mbase' : forall h req r, vm_mmap_base (brk_model_next h req r) = vm_mmap_base h.
Proof. reflexivity. Qed.

Lemma ln_brk0 L pbrk mo rsp mo' evs z : KL L pbrk mo -> LN L mo -> ld_brk L = BPUntried ->
  nstep (NBrk 0) mo rsp mo' evs -> LN (set_brkph (BPQueried z) L) mo'.
Proof.
  intros HK HL Hph Hst. destruct (nstep_brk_inv 0 mo rsp mo' evs Hst) as (r & Hok & -> & _ & _).
  apply brk_r_ok_query in Hok. subst r. destruct (brk_model_next_query (m_vmmaps mo)) as (E1 & E2 & _ & E4 & _).
  rewrite with_brk_next_noshrink by lia.
  apply (LN_frame L _ mo); [exact HL| | | | | reflexivity| reflexivity| ]; rewrite m_vmmaps_with_vmmaps; [exact E2| exact E4| reflexivity| exact E1| apply brk_model_next_mbase'].
Qed.

Lemma ln_brk_grow L pbrk mo rsp mo' evs req a :
  KL L pbrk mo -> LN L mo -> BB L + PGSZ <= 2^34 ->
  ((exists cur, ld_brk L = BPQueried cur /\ req = round_up_pg cur + 2 * PGSZ)
   \/ (exists b l, ld_brk L = BPLive /\ ld_brkreg L = Some (b, l) /\ req = b + l + PGSZ)) ->
  nstep (NBrk req) mo rsp mo' evs -> dec_brk pbrk req rsp = Some a ->
  LN (event_post L (EBrk req) (match a with BrkGrown => req | BrkSame => pbrk end)) mo'.
Proof.
  intros HK HL HBB Hpre Hst Hd. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_lt _ _ _ HK) as HKat.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). pose proof (kl_phase _ _ _ HK) as P.
  pose proof HL as (C & (T1 & T2 & T3 & T4) & HBR).
  set (h := m_vmmaps mo) in *.
  assert (PH : bv_unsigned (vm_brk h) = pbrk /\ 0 < pbrk /\ pbrk < req /\ req + PGSZ <= FLOOR /\ req <> 0
               /\ (forall v, lcnt (set_brkph v L) = lcnt L)
               /\ ld_brkreg (set_brkph BPDead L) = ld_brkreg L).
  { destruct Hpre as [(cur & Hph & ->)|(b & l & Hph & Hreg & ->)]; rewrite Hph in P.
    - destruct P as (Ecur & Ebrk & Epbrk & Hreg).
      rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2). unfold PGSZ in *. repeat split; try reflexivity; try lia.
    - destruct P as (b' & l' & Hreg' & Ebrk & Epbrk). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & R4 & R5 & _).
      pose proof (HBR b l Hreg) as Eb. unfold BB in HBB. rewrite Hph, Hreg in HBB.
      unfold PGSZ in *. repeat split; try reflexivity; lia. }
  destruct PH as (Ebrk & Hp0 & Hreq & HreqF & NZ & LC & BRd).
  (* KEv brk_model_next_grown needs both break endpoints
     page-aligned; the two alignment facts, derived as LB_Kernel li_brk_grow derives them. *)
  assert (HAL : bv_unsigned (vm_brk h) mod 4096 = 0 /\ req mod 4096 = 0).
  { destruct Hpre as [(cur & Hph & Hr)|(b & l & Hph & Hreg & Hr)]; rewrite Hph in P.
    - destruct P as (Ecur & Ebrk' & _ & _). split.
      + rewrite Ebrk', Ecur. exact S2.
      + rewrite Hr. rewrite (round_up_pg_aligned cur) by (rewrite Ecur; unfold PGSZ in S2; exact S2).
        rewrite Ecur. unfold PGSZ in *. rewrite Z.add_mod, S2 by lia. reflexivity.
    - destruct P as (b' & l' & Hreg' & Ebrk' & _). rewrite Hreg in Hreg'. inversion Hreg'; subst b' l'.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (_ & R2 & _ & R4 & _ & _). split.
      + rewrite Ebrk'. unfold PGSZ in *. rewrite Z.add_mod, R2, R4 by lia. reflexivity.
      + rewrite Hr. unfold PGSZ in *. rewrite Z.add_mod, (Z.add_mod b l), R2, R4 by lia. reflexivity. }
  destruct HAL as (Hba & Hra).
  pose proof FLOOR_val as FV. assert (HPG : PGSZ = 4096) by reflexivity.
  destruct (nstep_brk_inv req mo rsp mo' evs Hst) as (r & Hok & Emo' & Ersp & _). fold h in Hok, Emo', Ersp.
  unfold event_post. rewrite (proj2 (Z.eqb_neq _ _) NZ).
  pose proof (dec_brk_Some _ _ _ _ Hd) as (ci & SH).
  destruct a.
  -
    rewrite Ersp in SH. assert (Er : r = Z_to_bv 64 req) by (inversion SH; reflexivity). subst r.
    destruct (brk_model_next_grown h req ltac:(lia) ltac:(lia) Hba Hra) as (Eres & Emaps & _ & Esb & _).
    rewrite Z.eqb_refl. rewrite Emo', with_brk_next_noshrink by (rewrite unsigned_lit by lia; fold h; lia).
    split; [|split].
    + rewrite m_vmmaps_with_vmmaps, Emaps, kcnt_cons.
      rewrite Ebrk. replace (abovef (vm_brk h, Z_to_bv 64 (req - pbrk))) with false.
      2:{ symmetry. unfold abovef, ghi, glo, gsz. cbn [fst snd]. rewrite unsigned_lit by lia. rewrite Ebrk. apply Z.ltb_ge. lia. }
      assert (LC2 : forall v, lcnt (set_brkreg v L) = lcnt L) by (intros; reflexivity).
      fold h in C.
      destruct (ld_brk L); rewrite ?LC; try lia; destruct (ld_brkreg L) as [[b l]|]; rewrite ?LC2; lia.
    + unfold LNstat. rewrite m_vmmaps_with_vmmaps, Esb, brk_model_next_limit', Eres, brk_model_next_mbase'. fold h. auto.
    + intros b l. rewrite m_vmmaps_with_vmmaps, Esb. fold h.
      destruct (ld_brk L); try (cbn; apply HBR).
      all: destruct (ld_brkreg L) as [[b0 l0]|] eqn:ER; cbn; [| intros E'; exfalso; clear -E' ER; congruence].
      all: intros E; injection E as <- <-; apply (HBR b0 l0); first [exact ER| reflexivity].
  -
    rewrite Ersp in SH. unfold eff0_ci in SH. assert (Er : r = Z_to_bv 64 pbrk) by (inversion SH; reflexivity).
    assert (Er' : r = vm_brk h) by (rewrite Er, <- Ebrk; apply Z_to_bv_bv_unsigned). clear Er. subst r.
    destruct (brk_model_next_same h (Z_to_bv 64 req)) as (Eres & Emaps & _ & Esb & _).
    replace (pbrk =? req) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite Emo', with_brk_next_noshrink by (fold h; lia).
    apply (LN_frame L _ mo); [exact HL| | | | | apply LC| exact BRd| ]; rewrite m_vmmaps_with_vmmaps; fold h;
      [exact Emaps| exact Esb| apply brk_model_next_limit'| exact Eres| apply brk_model_next_mbase'].
Qed.

Lemma abovef_went a len : 0 < a -> 0 < len -> a + mmap_len len <= alloc_ceiling ->
  abovef (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) = gabove (a, len).
Proof.
  intros Ha Hl Hc. pose proof alloc_ceiling_lt. pose proof (mmap_len_ge len Hl).
  unfold abovef, gabove, ghi, glo, gsz. cbn [fst snd]. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Lemma ln_mmap_rw L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_RW MAPF) mo rsp mo' evs -> dec_mmap (ld_atop L) len [] rsp = Some x ->
  LN (event_post L (EMmap 0 len PROT_RW MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen. pose proof alloc_ceiling_lt as Hcl.
  pose proof (KL_atop_range _ _ _ HK) as HKat. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  destruct (nstep_dec_mmap (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  rewrite (mm_post_eq L len PROT_RW (mm_val x)) by (right; reflexivity).
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. rewrite (is_err_neg ENOMEM) by (unfold ENOMEM; lia). exact HL.
  - destruct Hx as (Hok & _ & E). destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 HKlt)) as [NE Ha]. rewrite NE.
    change (PROT_RW =? PROT_NONE) with false. cbv iota.
    apply mmap_addr_ok_true in Hok as [(A1 & A2 & A3) _].
    pose proof HL as (C & ST & HBR). split; [|split].
    + rewrite E. cbn [vm_maps]. rewrite kcnt_cons, lcnt_add_group, (abovef_went a len) by lia. lia.
    + rewrite E. exact ST.
    + rewrite E. cbn. exact HBR.
Qed.

Lemma ln_mmap_none L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_NONE MAPF) mo rsp mo' evs -> dec_mmap_none (ld_atop L) len [] rsp = Some x ->
  LN (event_post L (EMmap 0 len PROT_NONE MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen. pose proof alloc_ceiling_lt as Hcl.
  pose proof (KL_atop_range _ _ _ HK) as HKat. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  destruct (nstep_dec_mmap_none (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  rewrite (mm_post_eq L len PROT_NONE (mm_val x)) by (left; reflexivity).
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. rewrite (is_err_neg ENOMEM) by (unfold ENOMEM; lia). exact HL.
  - destruct Hx as (Hok & _ & E). destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 HKlt)) as [NE Ha]. rewrite NE.
    change (PROT_NONE =? PROT_NONE) with true. cbv iota.
    apply mmap_addr_ok_true in Hok as [(A1 & A2 & A3) _].
    pose proof HL as (C & ST & HBR). split; [|split].
    + rewrite E. cbn [vm_maps]. rewrite kcnt_cons, lcnt_add_meta. replace (mabove (a, len, 0)) with (gabove (a, len)) by reflexivity.
      rewrite (abovef_went a len) by lia. lia.
    + rewrite E. exact ST.
    + rewrite E. cbn. exact HBR.
Qed.

Lemma dec_mmap_fixed_errno : forall addr len rsp x,
  dec_mmap_fixed addr len rsp = Some x -> match x with FxKept e | FxLost e => errno_of (eff_ret rsp) = Some e | FxDone => True end.
Proof.
  intros addr len [r ws zs us cs ci] x H. unfold dec_mmap_fixed in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a n] [|]].
  - destruct cs; [|discriminate]. destruct (errno_of r); [|discriminate]. injection H as <-. reflexivity.
  - destruct cs; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (errno_of r); [injection H as <-; reflexivity|]. destruct (bv_eqb r _); [|discriminate]. injection H as <-. exact I.
  - discriminate.
Qed.

Lemma fixed_gate_facts : forall L cur pbrk mo,
  KL L pbrk mo -> ld_brk L = BPGuard cur ->
  let h := m_vmmaps mo in let a := round_up_pg cur in
  a = cur /\ cur = bv_unsigned (vm_start_brk h)
  /\ 0 < a /\ a + 2 * PGSZ <= ld_atop L /\ a mod 4096 = 0
  /\ region_free (vm_reserved h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true
  /\ map_contains (vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true.
Proof.
  intros L cur pbrk mo HK Hph h a. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg & Hceil & (e0 & He0 & He0l & He0h) & Dg & Dm).
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). fold h in Ecur, Ebrk, He0, S1, S2, S3, S4.
  assert (Ha : a = cur). { subst a. apply round_up_pg_aligned. rewrite Ecur. exact S2. }
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; unfold PGSZ in *; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 PGSZ) = PGSZ) by (apply unsigned_lit; unfold PGSZ; lia).
  split; [exact Ha|]. split; [exact Ecur|]. split; [lia|]. split; [lia|]. split; [rewrite Ha, Ecur; exact S2|]. split.
  - (* kl_resv_top is two-sided (the vDSO pair sits 4 pages or more above start_brk),
       so the guard page [start_brk, start_brk + PGSZ) misses every reserved entry, as in KEv. *)
    apply region_free_sep. intros e He. rewrite Ua, Un, Ha, Ecur.
    destruct (kl_resv_top _ _ _ HK e He) as [E|E]; [left; exact E| right; fold h in E; unfold PGSZ in *; lia].
  - unfold map_contains. apply existsb_exists. exists e0. split; [exact He0|]. rewrite Ua, Un. unfold elo, ehi in He0l, He0h.
    rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; lia). reflexivity.
Qed.

Lemma ln_mmap_fixed L pbrk mo rsp mo' evs cur z :
  KL L pbrk mo -> LN L mo -> ld_brk L = BPGuard cur ->
  nstep (NMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) mo rsp mo' evs ->
  LN (event_post L (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) z) mo'.
Proof.
  intros HK HL Hph Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (kl_atop _ _ _ HK) as HKtop.
  destruct (fixed_gate_facts L cur pbrk mo HK Hph) as (Ea & Ecur & Pa & Ca & Aa & Rf & Mc).
  set (a := round_up_pg cur) in *.
  pose proof (NF_mmap_fixed a mo Pa ltac:(rewrite <- HKtop; unfold PGSZ in *; lia) Aa Rf Mc _ _ _ Hst) as NE.
  pose proof (nstep_mmap_fixed_inv a mo rsp mo' evs Pa ltac:(rewrite <- HKtop; unfold PGSZ in *; lia) Aa Rf Mc Hst) as (_ & _ & x & Hd & Hx).
  pose proof (dec_mmap_fixed_errno _ _ _ _ Hd) as HE.
  destruct x as [e| |e]; [rewrite NE in HE; discriminate| | rewrite NE in HE; discriminate].
  assert (POST : forall z, event_post L (EMmap a PGSZ PROT_NONE MAPFX) z = set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)) by reflexivity.
  rewrite POST. pose proof HL as (C & ST & HBR). split; [|split].
  - rewrite Hx. cbn [vm_maps]. rewrite lcnt_set_brkph, lcnt_set_brkreg. exact C.
  - rewrite Hx. exact ST.
  - rewrite Hx. cbn. intros b l E. injection E as <- <-. rewrite Ea. exact Ecur.
Qed.

Lemma ln_munmap L pbrk mo rsp mo' evs a l0 len z :
  KL L pbrk mo -> LN L mo -> In (a, l0) (ld_groups L) -> (len = l0 \/ len = round_up_pg l0) ->
  nstep (NMunmap a len) mo rsp mo' evs ->
  LN (event_post L (EMunmap a len) z) mo'.
Proof.
  intros HK HL Hin Hlen Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_groups _ _ _ HK a l0 Hin) as (A1 & A2 & A3 & A4 & A5 & A6). unfold LEN_MAX in A1.
  pose proof (mmap_len_ge l0 ltac:(lia)) as ML.
  assert (Hnn : mmap_len (mmap_len l0) = mmap_len l0) by (apply mmap_len_of_aligned; [lia| apply mmap_len_aligned]).
  rewrite round_up_pg_eq in Hlen. fold (mmap_len l0) in Hlen.
  assert (Hlen3 : 0 < len < 2^64 /\ mmap_len len = mmap_len l0).
  { destruct Hlen as [-> | ->]; [split; [lia| reflexivity]| split; [lia| exact Hnn]]. }
  destruct Hlen3 as [Hlen1 Hlen2].
  pose proof (nstep_munmap_exact a len l0 mo rsp mo' evs A2 ltac:(unfold PGSZ in A3; exact A3) ltac:(lia) ltac:(lia)
                Hlen1 Hlen2 (kl_wf _ _ _ HK) A5 Hst) as Emaps. (* its vmwf premise is kl_wf *)
  (* nstep_dec_munmap (Lib/Decode) asks the other entries to be positive and apart from
     the unmapped one; from kl_wf, exactly as Spec/KEv discharges it. *)
  destruct (nstep_dec_munmap a len mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros q Hq9 Hqne;
                    assert (HinA : In (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) (vm_maps (m_vmmaps mo)))
                      by (rewrite Hlen2; exact A5);
                    destruct (pwdisj_In _ _ _ (proj2 (kl_wf _ _ _ HK)) Hq9 HinA) as [Eq|Dq];
                    [exfalso; exact (Hqne Eq)
                    | split; [exact Dq
                             | pose proof (proj1 (kl_wf _ _ _ HK) q Hq9) as Wq; unfold elo, ehi in Wq; lia]])
              Hst) as (_ & _ & x & _ & Hx).
  unfold went, wz in A5.
  assert (NOTSAME : mo' = mo -> False).
  { intros ->. assert (HinR : In (Z_to_bv 64 a, Z_to_bv 64 (mmap_len l0)) (map_remove (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a))) by (rewrite <- Emaps; exact A5).
    unfold map_remove in HinR. apply filter_In in HinR as [_ HinR]. cbn [fst] in HinR. rewrite bv_eqb_refl in HinR. discriminate. }
  destruct x as [e|[|]]; [destruct Hx as [_ E]; destruct (NOTSAME E)| | destruct Hx as [E _]; destruct (NOTSAME E)].
  destruct Hx as [_ E].
  change (event_post L (EMunmap a len) z) with (set_groups (g_remove a (ld_groups L)) L).
  pose proof HL as (C & ST & HBR). split; [|split].
  - rewrite E. cbn [vm_maps].
    pose proof (kcnt_map_remove _ _ _ A5) as K. rewrite (abovef_went a l0) in K by lia.
    pose proof (kl_distinct _ _ _ HK) as ND. apply List.NoDup_app_remove_r in ND.
    rewrite (lcnt_remove_group L a l0 ND Hin). lia.
  - rewrite E. exact ST.
  - rewrite E. cbn. exact HBR.
Qed.

Lemma ln_mprotect L pbrk mo rsp mo' evs b l k z :
  KL L pbrk mo -> LN L mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  nstep (NMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) mo rsp mo' evs ->
  LN (event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z) mo'.
Proof.
  intros HK HL Hin Hk Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). unfold LEN_MAX in A1.
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  destruct (nstep_dec_mprotect (b + (1 + k) * PGSZ) PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(vm_compute; reflexivity) Hst) as (_ & _ & x & _ & Hx).
  assert (LC : forall L', (L' = L \/ L' = set_metas (map (bump_meta (b + (1 + k) * PGSZ)) (ld_metas L)) L) -> lcnt L' = lcnt L /\ ld_brkreg L' = ld_brkreg L).
  { intros L' [-> | ->]; [auto|]. split; [apply lcnt_bump| reflexivity]. }
  assert (POST : event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z = L
                 \/ event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z = set_metas (map (bump_meta (b + (1 + k) * PGSZ)) (ld_metas L)) L).
  { unfold event_post. destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); auto. }
  destruct (LC _ POST) as [E5 E6].
  destruct x as [e|[|]].
  - destruct Hx as [_ ->]. apply (LN_frame L _ mo); auto.
  - destruct Hx as (_ & _ & E). apply (LN_frame L _ mo); try assumption; rewrite E; reflexivity.
  - rewrite Hx. apply (LN_frame L _ mo); auto.
Qed.

Lemma mprotect_gate_facts : forall L pbrk mo b l k, KL L pbrk mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  let n := mmap_len l in let a := b + (1 + k) * PGSZ in
  0 <= a /\ a + PGSZ < 2^64 /\ a mod 4096 = 0
  /\ map_contains (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true
  /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true.
Proof.
  intros L pbrk mo b l k HK Hin Hk n a. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & Ak & Ak1 & A5 & A6 & Ana).
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) n in Hk, A4, Ak1, A5, A6, Ana |- *.
  pose proof (mmap_len_pos_pg l ltac:(lia)) as Hnp. fold n in Hnp.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; unfold PGSZ in *; nia).
  assert (Un : bv_unsigned (Z_to_bv 64 PGSZ) = PGSZ) by (apply unsigned_lit; unfold PGSZ; lia).
  unfold PGSZ in A3. split; [unfold PGSZ in *; nia|]. split; [unfold PGSZ in *; nia|]. split.
  { subst a. unfold PGSZ in *. rewrite Z.add_mod, A3, Z.mod_mul by lia. reflexivity. }
  split.
  - destruct (Ana (1 + k) ltac:(lia) ltac:(lia)) as (e & He & Hel & Heh). unfold map_contains. apply existsb_exists. exists e. split; [exact He|].
    rewrite Ua, Un. unfold elo, ehi in Hel, Heh. subst a. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
  - unfold map_contains. apply existsb_exists. exists (went b n). split; [exact A5|]. rewrite Ua, Un. unfold went, wz. cbn [fst snd].
    rewrite !unsigned_lit by (unfold PGSZ in *; lia). rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; nia). rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; nia). reflexivity.
Qed.


Lemma gm_nonneg L pbrk mo : KL L pbrk mo -> 0 <= gm L.
Proof.
  intros HK. unfold gm.
  assert (G1 : forall l : list (Z * Z), (forall g, In g l -> 0 < snd g) -> 0 <= fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd a) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  assert (G2 : forall l : list (Z * Z * Z), (forall m, In m l -> 0 < snd (fst m)) -> 0 <= fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd (fst a)) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  specialize (G1 (ld_groups L) ltac:(intros [b l] Hin; cbn; pose proof (kl_groups _ _ _ HK b l Hin); lia)).
  specialize (G2 (ld_metas L) ltac:(intros [[b l] k] Hin; cbn; pose proof (kl_metas _ _ _ HK b l k Hin); lia)).
  lia.
Qed.

Definition NMAX : Z := 2^17.
Definition RMAX : Z := 2^29.

Lemma band_arith : (NMAX + 1) * (RMAX + 4095) + 2^35 <= CEIL - FLOOR.
Proof. rewrite CEIL_val, FLOOR_val. unfold NMAX, RMAX. cbn. lia. Qed.
(* the band count with the vDSO pair's 2 (N_band_le). *)
Lemma band_arith2 : (NMAX + 2 + 1) * (RMAX + 4095) + 2^35 <= CEIL - FLOOR.
Proof. rewrite CEIL_val, FLOOR_val. unfold NMAX, RMAX. cbn. lia. Qed.

(* The + 2: vm_reserved = R0 ++ rx (KLink kl_resv); the image part R0 ends below start_brk, so out of the
   band, but the vDSO pair rx (at most 2 entries) sits under min (mmap_base, alloc_top) and can be inside it.
   LB_Embed takes the 2 into its N (band_arith2). *)
Lemma N_band_le L pbrk mo : KL L pbrk mo -> LN L mo ->
  Z.of_nat (length (List.filter in_band_b (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)))) <= lcnt L + 2.
Proof.
  intros HK (C & (S1 & _ & _ & _) & _).
  rewrite filter_app, length_app, Nat2Z.inj_add.
  assert (R0 : (length (List.filter in_band_b (vm_reserved (m_vmmaps mo))) <= 2)%nat).
  { pose proof (kl_resv _ _ _ HK) as (Rl & rx & ER & _ & HR0 & _ & Hrx & _).
    rewrite ER, filter_app, length_app.
    assert (G : forall e, In e Rl -> in_band_b e = false).
    { intros e He. specialize (HR0 e He). unfold in_band_b, ghi, glo, gsz. unfold ehi in HR0.
      rewrite andb_false_iff. right. apply Z.ltb_ge. unfold PGSZ in S1. lia. }
    assert (Z0 : length (List.filter in_band_b Rl) = 0%nat).
    { revert G. clear. induction Rl as [|e r IH]; intros G; [reflexivity|]. cbn. rewrite (G e (or_introl eq_refl)). apply IH.
      intros e' He'. apply G. right. exact He'. }
    pose proof (length_filter_le in_band_b rx). lia. }
  assert (M : (length (List.filter in_band_b (vm_maps (m_vmmaps mo))) <= length (List.filter abovef (vm_maps (m_vmmaps mo))))%nat).
  { clear. induction (vm_maps (m_vmmaps mo)) as [|e r IH]; cbn; [lia|].
    unfold in_band_b at 1. unfold abovef at 1. destruct (glo e <? CEIL); cbn; destruct (FLOOR <? ghi e); cbn; lia. }
  unfold kcnt in C. lia.
Qed.
End LB_KCount.

Module LB_Embed.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prelim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.MSafe
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Malloc
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Prog
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KInv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KStep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KLink
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.KEv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Relim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.StepB
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Gap
  NFKern
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Logic
  LB_Kernel
  LB_KCount.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma vis_flat_L {A} B n (k : resp -> itree node (exc A)) mo (Q : A -> Model -> Prop) (R : A -> Model -> Prop) :
  (forall rsp, match k rsp with Ret _ => True | Vis _ _ => False end) ->
  etwf (Vis n k) mo Q ->
  NF n mo ->
  (forall rsp mo' evs a, nstep n mo rsp mo' evs -> k rsp = Ret (Ok a) -> Q a mo' -> R a mo' /\ live mo' <= B) ->
  etwl B (Vis n k) mo (fun a mo' => Q a mo' /\ R a mo').
Proof.
  intros Hf H HN HR. cbn -[NF] in H |- *. destruct H as [_ Hk]. split; [exact HN|]. intros rsp mo' evs Hst. specialize (Hk rsp mo' evs Hst). specialize (Hf rsp).
  destruct (k rsp) as [[|a]|n' k'] eqn:Ek; cbn in Hk |- *; [destruct Hk| | destruct Hf].
  destruct (HR rsp mo' evs a Hst Ek Hk) as [HRa HB]. auto.
Qed.

Definition QB (L : mled) (e : ev) (B : Z) : Prop :=
  match e with
  | EMmap _ len _ flags => flags = MAPF ->
      mmap_len len <= RMAX /\ Z.of_nat (length (ld_groups L)) + Z.of_nat (length (ld_metas L)) + 1 <= NMAX
  | _ => True
  end.

Definition BOUND (L : mled) (e : ev) (B : Z) : Prop :=
  (forall z, answer_ok L e z = true -> gm (event_post L e z) + BB (event_post L e z) <= B)
  /\ QB L e B.

Lemma BOUND_intro L e B :
  (forall z, answer_ok L e z = true -> gm (event_post L e z) + BB (event_post L e z) <= B) -> QB L e B -> BOUND L e B.
Proof. intros; split; assumption. Qed.

Ltac flat_shape W :=
  unfold mbind, msys, mret, mget, mupd, enode, ebind in W |- *; cbn [ITree.bind fst snd] in W |- *.

Theorem ev_step_L B L e G s0 : frame_ok G -> event_pre L e -> B + 2^26 <= 2^31 ->
  mspecL B (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ LI L mo /\ LN L mo /\ gm L + BB L <= B /\ G s mo /\ BOUND L e B) (ev_step (ld_atop L) e)
          (fun z s mo => ev_step_post L e G s0 z s mo /\ LI (event_post L e z) mo /\ LN (event_post L e z) mo
                         /\ gm (event_post L e z) + BB (event_post L e z) <= B).
Proof.
  intros HG Hpre HB26 s mo (-> & HK & HLI & HLN & HGB & HGs & [HB HQB]).
  pose proof (ev_step_spec L e G s0 HG Hpre s0 mo (conj eq_refl (conj HK HGs))) as W.
  assert (FIN : forall z mo', answer_ok L e z = true -> LI (event_post L e z) mo' -> live mo' <= B).
  { intros z mo' Ha HL'. apply LI_elim in HL'. unfold live. specialize (HB z Ha). lia. }
  pose proof (kl_minv _ _ _ HK) as Hmi. pose proof (kl_atop _ _ _ HK) as HKtop. pose proof (KL_atop_range _ _ _ HK) as HKat.
  destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [event_pre] in Hpre; try contradiction.
  -
    unfold ev_step in W |- *.
    destruct (Z.eqb_spec req 0) as [->|NZ].
    + flat_shape W. eapply vis_flat_L; [| exact W| exact I|].
      { intros rsp. destruct (dec_brk0 rsp); reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      destruct (dec_brk0 rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate]. assert (Ez : z = x) by congruence. subst x.
      destruct Hpre as [[_ Hph]|[(cur & Hph & E)|(b & l & Hph & Hreg & E)]].
      2:{ exfalso. pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as (Ecur & _). pose proof (kl_start _ _ _ HK) as (S1 & _). pose proof (round_up_pg_ge cur). unfold PGSZ in *. lia. }
      2:{ exfalso. pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & _). unfold PGSZ in *. lia. }
      pose proof (li_brk0 L (ps_brk s0) mo rsp mo' evs z HK HLI Hph Hst) as HL'.
      pose proof (ln_brk0 L (ps_brk s0) mo rsp mo' evs z HK HLN Hph Hst) as HN'.
      change (event_post L (EBrk 0) z) with (set_brkph (BPQueried z) L).
      split; [split; [exact HL'| split; [exact HN'| exact (HB z Hans)]]| exact (FIN z mo' Hans HL')].
    + flat_shape W. eapply vis_flat_L; [| exact W| exact I|].
      { intros rsp. destruct (dec_brk (ps_brk s0) req rsp) as [[|]|]; reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      destruct (dec_brk (ps_brk s0) req rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
      assert (Ez : z = match x with BrkGrown => req | BrkSame => ps_brk s0 end) by (destruct x; cbn in Ek; congruence).
      destruct Hpre as [[E _]|Hpre]; [exfalso; exact (NZ E)|].
      pose proof (li_brk_grow L (ps_brk s0) mo rsp mo' evs req x HK HLI Hpre Hst Hd) as HL'. rewrite <- Ez in HL'.
      pose proof (ln_brk_grow L (ps_brk s0) mo rsp mo' evs req x HK HLN ltac:(pose proof (gm_nonneg L _ _ HK); unfold PGSZ; lia) Hpre Hst Hd) as HN'. rewrite <- Ez in HN'.
      split; [split; [exact HL'| split; [exact HN'| exact (HB z Hans)]]| exact (FIN z mo' Hans HL')].
  -
    unfold ev_step in W |- *.
    destruct Hpre as [(Hq & -> & -> & Hprot & Hlen)|(cur & Hph & -> & -> & -> & ->)].
    + change (negb (Z.land MAPF MAP_FIXED_Z =? 0)) with false in *. cbn iota in W |- *.
      destruct (HQB eq_refl) as [Q2 Q3].
      assert (HNF : NF (NMmap 0 len prot MAPF) mo).
      { pose proof HLN as (CNT & (ST1 & ST2 & ST3 & ST4) & _). pose proof (LI_elim _ _ HLI) as HLI'.
        pose proof (mmap_len_ge len ltac:(lia)) as ML. pose proof alloc_ceiling_lt as Hcl.
        assert (HGAP : Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true).
        (* N = NMAX + 2, the vDSO pair's 2 (LB_KCount N_band_le, band_arith2). *)
        { apply (vm_gap_available_intro_N (m_vmmaps mo) (mmap_len len) (NMAX + 2) RMAX (2^35)); [lia| rewrite <- HKtop, CEIL_val; rewrite alloc_ceiling_lo_val in HKat; lia| | | apply band_arith2].
          - pose proof (N_band_le L (ps_brk s0) mo HK HLN). pose proof (lcnt_le_len L). lia.
          - rewrite live_bytes_app. unfold vm_live_bytes in *. lia. }
        destruct (Mmap.vm_gap_available_find _ _ HGAP) as [aw Hfind].
        destruct (Mmap.vm_find_base_sound _ _ _ Hfind) as (W1 & W2 & W4 & W5).
        rewrite <- HKtop in W4.
        destruct (mmap_answer_ok_of_free L (ps_brk s0) mo (bv_unsigned aw) len HK Hlen W2 ltac:(rewrite page_size_eq in W1; exact W1) W4
                    ltac:(rewrite Z_to_bv_bv_unsigned; exact W5)) as [AOK NER].
        assert (PRE : gm L + BB L + mmap_len len <= B).
        { specialize (HB (bv_unsigned aw)). unfold answer_ok in HB. change (Z.land MAPF MAP_FIXED =? 0) with true in HB. cbv iota in HB.
          specialize (HB AOK). rewrite (mm_post_eq L len prot _ Hprot), NER in HB.
          destruct Hprot as [-> | ->]; cbn [Z.eqb PROT_NONE PROT_RW Pos.eqb] in HB;
            [rewrite gm_add_meta, BB_set_metas in HB| rewrite gm_add_group, BB_set_groups in HB]; lia. }
        (* the window of the NULL-hint grants: mmap_top = min (mmap_base, page_round_down alloc_top);
           mmap_base >= mmap_base_min (LB_KCount LNstat), alloc_top = ld_atop L >= alloc_ceiling_lo (KL). *)
        assert (HWIN : LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base + mmap_len len <= mmap_top (m_vmmaps mo)).
        { unfold mmap_top, LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base.
          assert (AT : alloc_ceiling_lo <= alloc_top (m_vmmaps mo)) by (rewrite <- HKtop; lia).
          rewrite alloc_ceiling_lo_val in AT.
          assert (PD : alloc_top (m_vmmaps mo) - 4096 < page_round_down_Z (alloc_top (m_vmmaps mo))).
          { unfold page_round_down_Z, page_size. pose proof (Z.div_mod (alloc_top (m_vmmaps mo)) 4096 ltac:(lia)) as D.
            pose proof (Z.mod_pos_bound (alloc_top (m_vmmaps mo)) 4096 ltac:(lia)) as M. lia. }
          unfold mmap_base_min in ST4. unfold RMAX in Q2. lia. }
        apply NF_mmap_anon; [lia| unfold RMAX in Q2; lia| exact Hprot| apply (minv_nolazy mo Hmi)| apply Hmi| lia| exact HGAP| exact HWIN]. }
      destruct Hprot as [-> | ->].
      * change (PROT_NONE =? 0) with true in *. cbn iota in W |- *. flat_shape W. eapply vis_flat_L; [| exact W| exact HNF|].
        { intros rsp. destruct (dec_mmap_none (ld_atop L) len [] rsp); reflexivity. }
        intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
        destruct (dec_mmap_none (ld_atop L) len [] rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
        assert (Ez : z = mm_val x) by (destruct x; cbn; congruence). subst z.
        pose proof (li_mmap_none L (ps_brk s0) mo rsp mo' evs len x HK HLI Hlen Hst Hd) as HL'.
        pose proof (ln_mmap_none L (ps_brk s0) mo rsp mo' evs len x HK HLN Hlen Hst Hd) as HN'.
        split; [split; [exact HL'| split; [exact HN'| exact (HB _ Hans)]]| exact (FIN _ mo' Hans HL')].
      * change (PROT_RW =? 0) with false in *. cbn iota in W |- *. flat_shape W. eapply vis_flat_L; [| exact W| exact HNF|].
        { intros rsp. destruct (dec_mmap (ld_atop L) len [] rsp); reflexivity. }
        intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
        destruct (dec_mmap (ld_atop L) len [] rsp) as [x|] eqn:Hd; cbn in Ek; [| discriminate].
        assert (Ez : z = mm_val x) by (destruct x; cbn; congruence). subst z.
        pose proof (li_mmap_rw L (ps_brk s0) mo rsp mo' evs len x HK HLI Hlen Hst Hd) as HL'.
        pose proof (ln_mmap_rw L (ps_brk s0) mo rsp mo' evs len x HK HLN Hlen Hst Hd) as HN'.
        split; [split; [exact HL'| split; [exact HN'| exact (HB _ Hans)]]| exact (FIN _ mo' Hans HL')].
    + change (negb (Z.land MAPFX MAP_FIXED_Z =? 0)) with true in *. cbn iota in W |- *. flat_shape W.
      destruct (fixed_gate_facts L cur (ps_brk s0) mo HK Hph) as (Ea & Ecur & Pa & Ca & Aa & Rf & Mc).
      eapply vis_flat_L; [| exact W| apply (NF_mmap_fixed (round_up_pg cur) mo Pa ltac:(unfold PGSZ in *; lia) Aa Rf Mc)|].
      { intros rsp. destruct (dec_mmap_fixed (round_up_pg cur) PGSZ rsp); reflexivity. }
      intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
      pose proof (li_mmap_fixed L (ps_brk s0) mo rsp mo' evs cur z HK HLI Hph Hst) as HL'.
      pose proof (ln_mmap_fixed L (ps_brk s0) mo rsp mo' evs cur z HK HLN Hph Hst) as HN'.
      split; [split; [exact HL'| split; [exact HN'| exact (HB _ Hans)]]| exact (FIN _ mo' Hans HL')].
  -
    unfold ev_step in W |- *. destruct Hpre as (Hq & l0 & Hin & Hlen). flat_shape W. eapply vis_flat_L; [| exact W| exact I|].
    { intros rsp. destruct (dec_munmap addr len rsp); reflexivity. }
    intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
    pose proof (li_munmap L (ps_brk s0) mo rsp mo' evs addr l0 len z HK HLI Hin Hlen Hst) as HL'.
    pose proof (ln_munmap L (ps_brk s0) mo rsp mo' evs addr l0 len z HK HLN Hin Hlen Hst) as HN'.
    split; [split; [exact HL'| split; [exact HN'| exact (HB _ Hans)]]| exact (FIN _ mo' Hans HL')].
  -
    unfold ev_step in W |- *. destruct Hpre as (Hq & -> & -> & b & l & k & Hin & -> & Hk). flat_shape W.
    destruct (mprotect_gate_facts L (ps_brk s0) mo b l k HK Hin Hk) as (F1 & F2 & F3 & F4 & F5).
    eapply vis_flat_L; [| exact W| |].
    2:{ apply (NF_mprotect (b + (1 + k) * PGSZ) mo F1 F2 F3 F4 F5); [| exact Hmi].
        pose proof HLN as (_ & (_ & ST2 & _) & _). apply LI_elim in HLI. lia. }
    { intros rsp. destruct (dec_mprotect_rw (b + (1 + k) * PGSZ) PGSZ rsp); reflexivity. }
    intros rsp mo' evs [z s'] Hst Ek [Hans HP]. cbn [fst snd] in *.
    pose proof (li_mprotect L (ps_brk s0) mo rsp mo' evs b l k z HK HLI Hin Hk Hst) as HL'.
    pose proof (ln_mprotect L (ps_brk s0) mo rsp mo' evs b l k z HK HLN Hin Hk Hst) as HN'.
    split; [split; [exact HL'| split; [exact HN'| exact (HB _ Hans)]]| exact (FIN _ mo' Hans HL')].
Qed.


Fixpoint qtree {R} (B : Z) (L : mled) (t : stree ev Z R) (Post : mled -> R -> Prop) : Prop :=
  match t with
  | SRet r => Post L r
  | SVis e k => event_pre L e /\ BOUND L e B /\ forall z, answer_ok L e z = true -> qtree B (event_post L e z) (k z) Post
  end.

Lemma qtree_mono {R} B L (t : stree ev Z R) (P P' : mled -> R -> Prop) :
  qtree B L t P -> (forall L' r, P L' r -> P' L' r) -> qtree B L t P'.
Proof.
  revert L. induction t as [r|e k IH]; intros L H HP; cbn in *; [apply HP; exact H|].
  destruct H as (He & HB & Hk). split; [exact He|]. split; [exact HB|]. intros z Hz. apply IH; [apply Hk; exact Hz| exact HP].
Qed.

Lemma qtree_ctree_ok {R} B L (t : stree ev Z R) P : qtree B L t P -> ctree_ok L t P.
Proof.
  revert L. induction t as [r|e k IH]; intros L H; cbn in *; [exact H|].
  destruct H as (He & HB & Hk). split; [exact He|]. intros z Hz. apply IH. apply Hk. exact Hz.
Qed.

Theorem membedL {R} B (t : stree ev Z R) : forall (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) L s0,
  frame_ok G -> qtree B L t Post -> B + 2^26 <= 2^31 ->
  mspecL B (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ LI L mo /\ LN L mo /\ gm L + BB L <= B /\ G s mo) (membed (ld_atop L) t)
         (fun r s mo => exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo /\ LI L' mo /\ LN L' mo /\ gm L' + BB L' <= B /\ G s mo
                        /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0).
Proof.
  induction t as [r|e k IH]; intros Post G L s0 HG Hq HB26.
  - cbn [membed]. apply mspecL_ret. intros s mo (-> & HK & HL & HN & HGB & HGs). exists L. split; [constructor|]. cbn in Hq. split; [exact Hq|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|]. split; [exact HGB|]. split; [exact HGs|]. auto.
  - cbn [membed]. cbn in Hq. destruct Hq as (Hpre & HB & Hk).
    eapply mspecL_bind.
    { eapply mspecL_pre; [apply (ev_step_L B L e G s0 HG Hpre HB26)|]. intros s mo (-> & HK & HL & HN & HGB & HGs). split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN|]. split; [exact HGB|]. split; [exact HGs| exact HB]. }
    intros z. apply mspecL_pointwise. intros s1 mo1 ((Hans & HK1 & HG1 & Hm & Hfa & Hso) & HL1 & HN1 & HGB1).
    rewrite <- (event_post_atop L e z).
    eapply mspecL_conseq; [apply (IH z Post G (event_post L e z) s1 HG (Hk z Hans) HB26)| |].
    + intros s mo [-> ->]. split; [reflexivity|]. auto 10.
    + intros r s mo (L' & Hp & HP & HK & HL' & HN' & HGB' & HG' & Hm' & Hfa' & Hso'). exists L'. split; [econstructor; eauto|].
      split; [exact HP|]. split; [exact HK|]. split; [exact HL'|]. split; [exact HN'|]. split; [exact HGB'|]. split; [exact HG'|]. repeat split; congruence.
Qed.
End LB_Embed.

Module LB_Tree.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree Malloc MallocCtrl KInv KStep KLink KEv MI_Tree MallocngStepsAndInvariant_AllocMeta.MI_Sim LB_Logic
  LB_Kernel LB_Embed.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Set Implicit Arguments.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Fixpoint fbnd {R} (B : Z) (L : mled) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis (EPeek _ _ _) k => forall v, fbnd B L (k v)
  | SVis (EUndef _) _ => True
  | SVis e k => BOUND L e B /\ forall a, answer_ok L e a = true -> fbnd B (event_post L e a) (k a)
  end.

Lemma fbnd_ret {R} B L (r : R) : fbnd B L (SRet r).
Proof. exact I. Qed.


Lemma fbnd_strel {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : M R1) (t2 : M R2) B :
  strel RR t1 t2 -> forall L, fbnd B L t1 -> fbnd B L t2.
Proof.
  induction 1 as [r1 r2 Hr|e k1 k2 Hk IH]; intros L H; cbn [fbnd] in *; [exact I|].
  destruct e; try (destruct H as [HB H1]; split; [exact HB|]; intros a Ha; apply IH; apply H1; exact Ha).
  - intros v. apply IH. apply H.
  - exact I.
Qed.

Lemma fbnd_steq {R} (t1 t2 : M R) B : steq t1 t2 -> forall L, fbnd B L t1 -> fbnd B L t2.
Proof.
  induction 1 as [r|e k1 k2 Hk IH]; intros L H; cbn [fbnd] in *; [exact I|].
  destruct e; try (destruct H as [HB H1]; split; [exact HB|]; intros a Ha; apply IH; apply H1; exact Ha).
  - intros v. apply IH. apply H.
  - exact I.
Qed.

Section PRUN.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).

Lemma fbnd_prun {R} B : forall (t : M R) L o, fbnd B L t -> fbnd B L (prun pans pupd o t).
Proof using O pans pupd. ltac2:(PinC.pin_clear [@O; @pans; @pupd]).
  induction t as [r|e k IH]; intros L o H; cbn [fbnd] in *; [exact I|].
  unfold prun. destruct e; cbn [eruns psel]; try (destruct H as [HB Hk]; split; [exact HB|]; intros a Ha; apply IH; apply Hk; exact Ha).
  - apply IH. apply H.
  - exact I.
Qed.
End PRUN.

Lemma qtree_intro {R} B : forall (t : M R) L Post, ctree_ok L t Post -> fbnd B L t -> qtree B L t Post.
Proof.
  induction t as [r|e k IH]; intros L Post HC HB; cbn [ctree_ok fbnd qtree] in *; [exact HC|].
  destruct HC as [He Hk].
  destruct e; try (destruct HB as [HB1 HB2]; split; [exact He|]; split; [exact HB1|]; intros z Hz; apply IH; [apply Hk; exact Hz| apply HB2; exact Hz]);
    cbn in He; destruct He.
Qed.

Lemma qtree_elim {R} B : forall (t : M R) L Post, qtree B L t Post -> ctree_ok L t Post /\ fbnd B L t.
Proof.
  induction t as [r|e k IH]; intros L Post H; cbn [ctree_ok fbnd qtree] in *; [split; [exact H| exact I]|].
  destruct H as (He & HB & Hk).
  destruct e; try (cbn in He; destruct He; fail);
    (split; [split; [exact He|]; intros z Hz; apply (IH z _ Post); apply Hk; exact Hz
           | split; [exact HB|]; intros z Hz; apply (IH z _ Post); apply Hk; exact Hz]).
Qed.

Lemma BOUND_mono L e B B' : BOUND L e B -> B <= B' -> BOUND L e B'.
Proof.
  intros [H HQ] HB. split.
  - intros z Hz. specialize (H z Hz). lia.
  - destruct e; cbn in HQ |- *; auto; intros Hf; destruct (HQ Hf) as [Q2 Q3]; split; lia.
Qed.

Lemma fbnd_mono {R} B B' : B <= B' -> forall (t : M R) L, fbnd B L t -> fbnd B' L t.
Proof.
  intros HB. induction t as [r|e k IH]; intros L H; cbn [fbnd] in *; [exact I|].
  destruct e; try (destruct H as [H1 H2]; split; [exact (BOUND_mono H1 HB)|]; intros a Ha; apply IH; apply H2; exact Ha).
  - intros v. apply IH. apply H.
  - exact I.
Qed.


Fixpoint fqtree {R} (B : Z) (L : mled) (t : M R) (Post : mled -> R -> Prop) {struct t} : Prop :=
  match t with
  | SRet r => Post L r
  | SVis (EPeek _ _ _) k => forall v, 0 <= v < 256 -> fqtree B L (k v) Post
  | SVis (EUndef _) _ => False
  | SVis e k => event_pre L e /\ BOUND L e B /\ forall a, if answer_ok L e a then fqtree B (event_post L e a) (k a) Post else rejects (k a)
  end.

Lemma fqtree_ftree {R} B (t : M R) : forall L Post, fqtree B L t Post -> ftree L t Post.
Proof.
  induction t as [r|e k IH]; intros L Post H; cbn [fqtree ftree] in *; [exact H|].
  destruct e; try (destruct H as (He & HB & Hk); split; [exact He|]; intros a; specialize (Hk a); case_ans; [apply IH; exact Hk| exact Hk]).
  - intros v Hv. apply IH. apply H. exact Hv.
  - exact H.
Qed.

Fixpoint fbnd8 {R} (B : Z) (L : mled) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis (EPeek _ _ _) k => forall v, 0 <= v < 256 -> fbnd8 B L (k v)
  | SVis (EUndef _) _ => True
  | SVis e k => BOUND L e B /\ forall a, answer_ok L e a = true -> fbnd8 B (event_post L e a) (k a)
  end.

Lemma fqtree_fbnd8 {R} B (t : M R) : forall L Post, fqtree B L t Post -> fbnd8 B L t.
Proof.
  induction t as [r|e k IH]; intros L Post H; cbn [fqtree fbnd8] in *; [exact I|].
  destruct e; try (destruct H as (He & HB & Hk); split; [exact HB|]; intros a Ha; specialize (Hk a); rewrite Ha in Hk; apply (IH a _ Post); exact Hk).
  - intros v Hv. apply (IH v _ Post). apply H. exact Hv.
  - exact I.
Qed.

Section PRUN8.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Lemma fbnd8_prun {R} B : forall (t : M R) L o, fbnd8 B L t -> fbnd B L (prun pans pupd o t).
Proof using O pans pupd Hpans. ltac2:(PinC.pin_clear [@O; @pans; @pupd; @Hpans]).
  induction t as [r|e k IH]; intros L o H; cbn [fbnd8 fbnd] in *; [exact I|].
  unfold prun. destruct e; cbn [eruns psel]; try (destruct H as [HB Hk]; split; [exact HB|]; intros a Ha; apply IH; apply Hk; exact Ha).
  - apply IH. apply H. apply Hpans.
  - exact I.
Qed.
End PRUN8.

Lemma fqtree_ret {R} B L (r : R) Post : Post L r -> fqtree B L (SRet r) Post.
Proof. intros H. exact H. Qed.

Lemma fqtree_vis {R} B L e (k : Z -> M R) Post :
  is_peek e = false -> is_undef e = false ->
  event_pre L e -> QB L e B ->
  (forall z, answer_ok L e z = true -> gm (event_post L e z) + BB (event_post L e z) <= B) ->
  (forall a, answer_ok L e a = true -> fqtree B (event_post L e a) (k a) Post) ->
  (forall a, answer_ok L e a = false -> rejects (k a)) ->
  fqtree B L (SVis e k) Post.
Proof.
  intros Hp Hu He HQ HB Hk Hr. assert (HBB : BOUND L e B) by (split; assumption).
  destruct e; cbn in Hp, Hu; try discriminate; cbn [fqtree]; split; auto; split; auto;
  intros a; case_ans; auto.
Qed.

Lemma fqtree_vis_inv {R} B L e (k : Z -> M R) Post :
  fqtree B L (SVis e k) Post -> is_peek e = false ->
  event_pre L e /\ BOUND L e B /\ forall a, answer_ok L e a = true -> fqtree B (event_post L e a) (k a) Post.
Proof.
  intros H Hp. destruct e; cbn in Hp; try discriminate; cbn [fqtree] in H; try (destruct H; fail).
  all: destruct H as (He & HB & Hk); split; [exact He|]; split; [exact HB|]; intros a Ha; specialize (Hk a); rewrite Ha in Hk; exact Hk.
Qed.

Lemma fqtree_peek {R} B L p c h (k : Z -> M R) Post :
  (forall v, 0 <= v < 256 -> fqtree B L (k v) Post) -> fqtree B L (SVis (EPeek p c h) k) Post.
Proof. intros H. exact H. Qed.

Lemma fqtree_mono {R} B (Post Post' : mled -> R -> Prop) :
  (forall L r, Post L r -> Post' L r) -> forall t L, fqtree B L t Post -> fqtree B L t Post'.
Proof.
  intros HP. induction t as [r|e k IH]; intros L H; cbn [fqtree] in *; [auto|].
  destruct e; try (destruct H as (He & HB & Hk); split; [exact He|]; split; [exact HB|]; intros a; specialize (Hk a);
    case_ans; [apply IH; exact Hk| exact Hk]).
  - intros v Hv. apply IH. apply H. exact Hv.
  - exact H.
Qed.

Lemma fqtree_bind {R S} B (t : M R) (f : R -> M S) Post Q L :
  fqtree B L t Post -> (forall L' r, Post L' r -> fqtree B L' (f r) Q) -> fqtree B L (sbind t f) Q.
Proof.
  revert L. induction t as [r|e k IH]; intros L H Hf; cbn [fqtree sbind] in *.
  - apply Hf. exact H.
  - destruct e; try (destruct H as (He & HB & Hk); split; [exact He|]; split; [exact HB|]; intros a; specialize (Hk a);
      case_ans; [apply IH; [exact Hk| exact Hf]|];
      apply rejects_bind; exact Hk).
    + intros v Hv. apply IH; [apply H; exact Hv| exact Hf].
    + destruct H.
Qed.

Lemma fqtree_guard {R} B L tag (c : bool) (k bail : M R) Post :
  c = true -> fqtree B L k Post -> fqtree B L (guard tag c k bail) Post.
Proof. intros -> H. exact H. Qed.

Lemma fqtree_guard_inv {R} B L tag (c : bool) (k bail : M R) Post :
  fqtree B L (guard tag c k bail) Post -> c = true /\ fqtree B L k Post.
Proof. unfold guard. destruct c; cbn; [auto| intros H; destruct H]. Qed.

Lemma fqtree_steq {R} B (t t' : M R) : steq t t' -> forall L P, fqtree B L t P -> fqtree B L t' P.
Proof.
  induction 1 as [r|e k1 k2 Hk IH]; intros L P H; [exact H|].
  destruct e; cbn [fqtree] in H |- *; try exact H.
  5: { intros v Hv. apply IH. apply H. exact Hv. }
  all: destruct H as (He & HB & H3); split; [exact He|]; split; [exact HB|]; intros a; specialize (H3 a); case_ans; [apply IH; exact H3|].
  all: specialize (Hk a); destruct (rejects_inv _ H3) as (w & k' & E); rewrite E in Hk; inversion Hk; subst; exact I.
Qed.

Lemma fqtree_of_ret {R} B L (t : M R) (r : R) Post : t = SRet r -> Post L r -> fqtree B L t Post.
Proof. intros -> H. exact H. Qed.

Lemma fqtree_monoB {R} B B' (t : M R) : B <= B' -> forall L P, fqtree B L t P -> fqtree B' L t P.
Proof.
  intros HB. induction t as [r|e k IH]; intros L P H; cbn [fqtree] in *; [exact H|].
  destruct e; try (destruct H as (He & H1 & H2); split; [exact He|]; split; [exact (BOUND_mono H1 HB)|]; intros a; specialize (H2 a); case_ans; [apply IH; exact H2| exact H2]).
  - intros v Hv. apply IH. apply H. exact Hv.
  - exact H.
Qed.


Section CTRL.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Theorem qtree_of_full {R1 R2} (RR : (O * R1)%type -> R2 -> Prop) B (t : M R1) (tc : M R2) L Post (PostC : mled -> R2 -> Prop) o :
  fqtree B L t Post -> strel RR (prun pans pupd o t) tc ->
  (forall L' x r2, RR x r2 -> Post L' (snd x) -> PostC L' r2) ->
  qtree B L tc PostC.
Proof using O pans pupd Hpans. ltac2:(PinC.pin_clear [@O; @pans; @pupd; @Hpans]).
  intros FQ REL HP. apply qtree_intro.
  - apply ptree_ctree_ok. eapply (ptree_strel REL); [exact HP|].
    exact (ftree_prun pans pupd Hpans t L Post o (@fqtree_ftree _ B t L Post FQ)).
  - eapply (@fbnd_strel _ _ RR _ tc B REL). apply (fbnd8_prun pans pupd Hpans). exact (@fqtree_fbnd8 _ B t L Post FQ).
Qed.
End CTRL.

Lemma lbytes_event_post_munmap L a len z : (forall g, In g (ld_groups L) -> 0 <= snd g) ->
  gm (event_post L (EMunmap a len) z) + BB (event_post L (EMunmap a len) z) <= gm L + BB L.
Proof.
  intros POS. cbn [event_post]. rewrite BB_set_groups.
  assert (H : forall l, (forall g, In g l -> 0 <= snd g) ->
    fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) (g_remove a l)) <= fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) l)).
  { induction l as [|[b l0] l IH]; intros P0; cbn; [lia|]. pose proof (P0 (b, l0) (or_introl eq_refl)) as Hl0. cbn in Hl0.
    destruct (b =? a); cbn.
    - assert (0 <= mmap_len l0) by (unfold mmap_len, page_round_up_Z; rewrite page_size_eq; apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia| lia]).
      lia.
    - specialize (IH ltac:(intros g Hg; apply P0; right; exact Hg)). lia. }
  unfold gm. cbn [ld_groups ld_metas set_groups]. specialize (H (ld_groups L) POS). lia.
Qed.


Lemma fbnd8_ret {R} B L (r : R) : fbnd8 B L (SRet r).
Proof. exact I. Qed.

Lemma fbnd8_bind {R S} B (t : M R) (f : R -> M S) (Post : mled -> R -> Prop) : forall L,
  fqtree B L t Post -> (forall L' r, Post L' r -> fbnd8 B L' (f r)) -> fbnd8 B L (sbind t f).
Proof.
  induction t as [r|e k IH]; intros L FT Hf; cbn [fbnd8 fqtree sbind] in *.
  - apply Hf. exact FT.
  - destruct e; try (destruct FT as (_ & HB & FK); split; [exact HB|]; intros a Ha; specialize (FK a); rewrite Ha in FK;
      apply IH; [exact FK| exact Hf]).
    + intros v Hv. apply IH; [apply FT; exact Hv| exact Hf].
    + destruct FT.
Qed.

Lemma fbnd8_of_fqtree {R} B (t : M R) L Post : fqtree B L t Post -> fbnd8 B L t.
Proof. intros H. exact (@fqtree_fbnd8 _ B t L Post H). Qed.

Lemma fbnd8_rd8 {R} B L st q (k : Z -> M R) : (forall v, fbnd8 B L (k v)) -> fbnd8 B L (rd8 st q k).
Proof.
  intros H. unfold rd8. destruct (cell_read _ _) as [v|h]; [apply H|].
  cbn [fbnd8]. intros v Hv. destruct (peek_answer_ok v); [apply H| exact I].
Qed.

Lemma fbnd8_rd16 {R} B L st q (k : Z -> M R) : (forall v, fbnd8 B L (k v)) -> fbnd8 B L (rd16 st q k).
Proof. intros H. unfold rd16. apply fbnd8_rd8. intros b0. apply fbnd8_rd8. intros b1. apply H. Qed.

Lemma fbnd8_mono {R} B B' : B <= B' -> forall (t : M R) L, fbnd8 B L t -> fbnd8 B' L t.
Proof.
  intros HB. induction t as [r|e k IH]; intros L H; cbn [fbnd8] in *; [exact I|].
  destruct e; try (destruct H as [H1 H2]; split; [exact (BOUND_mono H1 HB)|]; intros a Ha; apply IH; apply H2; exact Ha).
  - intros v Hv. apply IH. apply H. exact Hv.
  - exact I.
Qed.

Lemma fbnd8_steq {R} (t1 t2 : M R) B : steq t1 t2 -> forall L, fbnd8 B L t1 -> fbnd8 B L t2.
Proof.
  induction 1 as [r|e k1 k2 Hk IH]; intros L H; cbn [fbnd8] in *; [exact I|].
  destruct e; try (destruct H as [HB H1]; split; [exact HB|]; intros a Ha; apply IH; apply H1; exact Ha).
  - intros v Hv. apply IH. apply H. exact Hv.
  - exact I.
Qed.

Lemma fbnd8_enframe_full B L st g idx n ctr (k : mstate -> aptr -> M (mstate * optr)) :
  (forall st' p, fbnd8 B L (k st' p)) -> fbnd8 B L (enframe_full st g idx n ctr k).
Proof.
  intros Hk. unfold enframe_full, enframe_read_off. apply fbnd8_rd8. intros b3.
  destruct (negb (b3 =? 0)).
  - apply fbnd8_rd16. intros o16. destruct (enframe_at _ _ _ _ _). apply Hk.
  - destruct (enframe_at _ _ _ _ _). apply Hk.
Qed.

Section CTRL8.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Theorem qtree_of_full8 {R1 R2} (RR : (O * R1)%type -> R2 -> Prop) B (t : M R1) (tc : M R2) L Post (PostC : mled -> R2 -> Prop) o :
  ftree L t Post -> fbnd8 B L t -> strel RR (prun pans pupd o t) tc ->
  (forall L' x r2, RR x r2 -> Post L' (snd x) -> PostC L' r2) ->
  qtree B L tc PostC.
Proof using O pans pupd Hpans. ltac2:(PinC.pin_clear [@O; @pans; @pupd; @Hpans]).
  intros FT FB REL HP. apply qtree_intro.
  - apply ptree_ctree_ok. eapply (ptree_strel REL); [exact HP|]. exact (ftree_prun pans pupd Hpans t L Post o FT).
  - eapply (@fbnd_strel _ _ RR _ tc B REL). apply (fbnd8_prun pans pupd Hpans). exact FB.
Qed.
End CTRL8.
End LB_Tree.

Module LB_StmtA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import stdpp.gmap.
Import STree Malloc KInv MI_Tree MI_Inv MallocngStepsAndInvariant_AllocMeta.MI_TF2 LB_Tables LB_Inv LB_Kernel LB_Embed
  LB_Tree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition bigb (n : Z) : Z := if MMAP_THRESHOLD <=? n then round_up_pg (n + IB + UNIT) else 0.

Definition NREQ : Z := 2^29 - 2^16.

Definition ROOM (BL : list blk) (P : Z -> Z) (n : Z) : Prop :=
  (n < MMAP_THRESHOLD -> LR BL (size_to_class n) + 1 <= P (size_to_class n))
  /\ (MMAP_THRESHOLD <= n -> n63 BL + 1 <= P 63).

Definition CORE_POSTQ (n : Z) (BL : list blk) (P : Z -> Z) (L1 : mled) (r : mstate * option (aptr * Z)) : Prop :=
  match snd r with
  | None => SINV x0 (fst r) BL /\ AQ (fst r) BL P
  | Some (g, idx) => forall bg off, hosts (fst r) bg g ->
      SINV x0 (fst r) ((((fst bg, sstart (MR (fst r) g) idx), off), n) :: BL)
      /\ AQ (fst r) ((((fst bg, sstart (MR (fst r) g) idx), off), n) :: BL) P
  end.

Definition malloc_core_fq_stmt : Prop :=
  forall st L BL LS P n B,
    INVL x0 st L BL LS -> TF0 st -> SINV x0 st BL -> AQ st BL P -> 0 <= n -> n <= NREQ -> ROOM BL P n ->
    PHI P + R63 BL + bigb n <= B + 3 * PGSZ ->
    fqtree B L (malloc_core full_lay st n) (CORE_POSTQ n BL P).
End LB_StmtA.

Module LB_Count.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree Malloc KInv MI_Inv MI_Kit MallocngInvariant_MGeom.MI_Geom MI_Cnt MallocngInvariant_MGeom.MI_Pres1
  MallocngSteps.MI_WKill MI_WFree2 KStep KLink KEv LB_Tables LB_Inv LB_Sum LB_Kernel LB_Bound.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma CAP_monoC P P' c : (forall c, P c <= P' c) -> CAP P c <= CAP P' c.
Proof.
  intros HP. unfold CAP, HOSTSTD.
  assert (zsum (map (fun c' => if bighost c' =? c then (CAP0 P c' + 32) / cmax c' else 0) guests)
          <= zsum (map (fun c' => if bighost c' =? c then (CAP0 P' c' + 32) / cmax c' else 0) guests)); [| assert (C0 : CAP0 P c <= CAP0 P' c) by (unfold CAP0; specialize (HP c); lia); lia].
  apply zsum_map_le. intros c' Hc'. destruct (bighost c' =? c); [| lia].
  assert (G : 0 <= c' < 48) by (unfold guests in Hc'; cbn in Hc'; lia).
  pose proof (tab_basic_ok c' G) as (_ & CM & _). apply Z.div_le_mono; [lia|]. assert (C0 : CAP0 P c' <= CAP0 P' c') by (unfold CAP0; specialize (HP c'); lia). lia.
Qed.

Lemma NGM_mono P P' : (forall c, P c <= P' c) -> NGM P <= NGM P'.
Proof.
  intros HP. unfold NGM. apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (tab_basic_ok c Hc) as (_ & CM & _). destruct (std_nested c); [lia|].
  apply Z.div_le_mono; [lia|]. pose proof (CAP_monoC P P' c HP). lia.
Qed.

Lemma NCNT_mono P P' : (forall c, P c <= P' c) -> NCNT P <= NCNT P'.
Proof. intros HP. unfold NCNT. pose proof (NGM_mono P P' HP). pose proof (HP 63). lia. Qed.

Lemma zlen_zrange' lo n : 0 <= n -> zlen (zrange lo n) = n.
Proof. intros Hn. unfold zlen, zrange. rewrite length_map, length_seq. lia. Qed.

Lemma nodup_range_zlen (l : list Z) s : 0 <= s -> List.NoDup l -> (forall j, In j l -> 1 <= j <= s) -> zlen l <= s.
Proof.
  intros Hs ND Hr. rewrite <- (zlen_zrange' 1 s Hs). unfold zlen. apply inj_le.
  apply (List.NoDup_incl_length ND). intros j Hj. apply in_zrange; [lia|]. pose proof (Hr j Hj). lia.
Qed.

Section COUNT.
Variables (X : extras) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis SI : SINV X st BL.
Hypothesis HAQ : AQ st BL P.
Let IR := proj1 INV.
Let IG : inv_G X st LS := proj1 (proj2 (proj2 (proj2 (proj2 INV)))).
Let IS : inv_S X st BL := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Definition mappedb (mb : aptr * aptr) : bool := negb (m_maplen (MR st (fst mb)) =? 0).


Lemma groups_le_mapped : x_pend X = None ->
  zlen (ld_groups L) <= zcount mappedb (gmetas st) + 1.
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @IR; @IG]).
  intros HP. rewrite (zlen_perm _ _ (ir_groups _ _ _ IR)).
  set (regs := map_to_list (s_regions st)).
  assert (STEP : forall rs : list (N * region), List.NoDup (map fst rs) ->
            (forall kr, In kr rs -> s_regions st !! fst kr = Some (snd kr)) ->
            (forall kr, In kr rs -> r_kind (snd kr) = RKGroup -> x_orph X <> Some (fst kr)) ->
            zlen (List.filter isGb rs) <= zcount mappedb (gmetas st)).
  { intros rs ND Hrs NO. rewrite zcount_eq_zsum. unfold zlen.
    replace (Z.of_nat (length (List.filter isGb rs))) with (zsum (map (fun _ => 1) (List.filter isGb rs))) by (rewrite zsum_map_const; unfold zlen; lia).
    apply (zsum_inj_le (dec_pair) _ _ (topof st)).
    - apply List.NoDup_filter. revert ND. clear. induction rs as [|kr rs IH]; cbn; intros ND; [constructor|]. inversion ND; subst. constructor; [| apply IH; assumption].
      intros Hin. apply H1. apply in_map_iff. exists kr. auto.
    - intros [rid r] Hin. apply filter_In in Hin as [Hin K]. unfold isGb in K. cbn in K. specialize (Hrs _ Hin). cbn in Hrs.
      assert (Kg : r_kind r = RKGroup) by (destruct (r_kind r); try discriminate; reflexivity).
      destruct (ig_top _ _ _ IG rid r Hrs Kg (NO _ Hin Kg)) as (m & [ai Hm] & Hml).
      unfold topof. cbn [fst snd]. rewrite Hm. cbn. split; [apply gmetas_in; exists ai; exact Hm|].
      unfold mappedb. cbn [fst]. destruct (Z.eqb_spec (m_maplen (MR st m)) 0); [contradiction| cbn; lia].
    - intros [rid1 r1] [rid2 r2] H1 H2 E. unfold topof in E. cbn in E. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
      assert (rid1 = rid2) by (inversion E; reflexivity). subst rid2. pose proof (Hrs _ H1) as A1. pose proof (Hrs _ H2) as A2. cbn in A1, A2. rewrite A1 in A2. inversion A2. reflexivity.
    - intros y _. destruct (mappedb y); lia. }
  assert (FL : forall rs : list (N * region),
            zlen (map (fun kr : N * region => (r_base (snd kr), r_len (snd kr))) (List.filter (fun kr => match r_kind (snd kr) with RKGroup => true | _ => false end) rs))
            = zlen (List.filter isGb rs)).
  { intros rs. rewrite zlen_map. reflexivity. }
  rewrite FL.
  destruct (x_orph X) as [orid|] eqn:HO.
  - destruct (s_regions st !! orid) as [ro|] eqn:Hro.
    + subst regs. rewrite (zlen_perm _ _ (Permutation_filter _ _ _ (mtl_delete (s_regions st) orid ro Hro))) || idtac.
      assert (PF : Permutation (List.filter isGb (map_to_list (s_regions st))) (List.filter isGb ((orid, ro) :: map_to_list (delete orid (s_regions st))))).
      { pose proof (mtl_delete (s_regions st) orid ro Hro) as PM. clear -PM. induction PM; cbn; [constructor| | |].
        - destruct (isGb x); [apply perm_skip|]; assumption.
        - destruct (isGb y); destruct (isGb x); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
        - etransitivity; eassumption. }
      rewrite (zlen_perm _ _ PF). cbn [List.filter].
      assert (R : zlen (List.filter isGb (map_to_list (delete orid (s_regions st)))) <= zcount mappedb (gmetas st)).
      { apply STEP.
        - apply mtl_nodup_keys.
        - intros [q rq] Hin. cbn. apply mtl_in in Hin. rewrite lookup_delete_Some in Hin. tauto.
        - intros [q rq] Hin _ E. cbn in E. inversion E; subst. apply mtl_in in Hin. rewrite lookup_delete_eq in Hin. discriminate. }
      destruct (isGb (orid, ro)); [rewrite zlen_cons|]; lia.
    + pose proof (STEP regs (mtl_nodup_keys _) ltac:(intros [q rq] Hin; apply mtl_in; exact Hin)
                   ltac:(intros [q rq] Hin _ E; cbn in E; inversion E; subst; apply mtl_in in Hin; cbn in Hin; rewrite Hro in Hin; discriminate)). lia.
  - pose proof (STEP regs (mtl_nodup_keys _) ltac:(intros [q rq] Hin; apply mtl_in; exact Hin) ltac:(intros kr _ _; discriminate)). lia.
Qed.


Definition is63b (mb : aptr * aptr) : bool := m_sizeclass (MR st (fst mb)) =? 63.
Definition isstdb (mb : aptr * aptr) : bool := (m_sizeclass (MR st (fst mb)) <? 48) && stdg st (fst mb) && mappedb mb.
Definition issmb (mb : aptr * aptr) : bool := (m_sizeclass (MR st (fst mb)) <? 48) && negb (stdg st (fst mb)).

Lemma mapped_split : zcount mappedb (gmetas st) <= zcount is63b (gmetas st) + zcount isstdb (gmetas st) + zcount issmb (gmetas st).
Proof using X st L BL LS INV. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV]).
  rewrite !zcount_eq_zsum, <- !zsum_map_add. apply zsum_map_le. intros [m b] Hin.
  destruct (gfacts X st L BL LS INV m b Hin) as (_ & _ & CL). unfold is63b, isstdb, issmb, mappedb. cbn [fst].
  destruct CL as [Hc|(Hc & _)].
  - replace (m_sizeclass (MR st m) =? 63) with false by (symmetry; apply Z.eqb_neq; lia). replace (m_sizeclass (MR st m) <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [andb]. destruct (stdg st m); cbn; destruct (negb _); lia.
  - rewrite Hc. cbn. destruct (negb _); lia.
Qed.

Lemma count63 : x_pend X = None -> zcount is63b (gmetas st) <= P 63.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ; @IS]).
  intros HP. transitivity (n63 BL); [| exact (aq_big _ _ _ HAQ)]. unfold n63.
  rewrite (zcount_eq_zsum isbig BL). unfold zcount.
  replace (zlen (List.filter is63b (gmetas st))) with (zsum (map (fun _ => 1) (List.filter is63b (gmetas st)))) by (rewrite zsum_map_const; lia).
  apply (zsum_inj_le (fun x y : blk => decide (x = y)) _ _ (blk_of st BL)).
  - apply List.NoDup_filter. apply gmetas_nodup.
  - intros [m b] Hin. apply filter_In in Hin as [Hin Hc]. unfold is63b in Hc. cbn in Hc. apply Z.eqb_eq in Hc.
    destruct (blk63 X st L BL LS INV SI m b HP Hin Hc) as (Hk & _ & BIG & _). split; [exact Hk|]. rewrite BIG. lia.
  - intros [m1 b1] [m2 b2] H1 H2 E. apply filter_In in H1 as [H1 C1]. apply filter_In in H2 as [H2 C2]. unfold is63b in C1, C2. cbn in C1, C2. apply Z.eqb_eq in C1. apply Z.eqb_eq in C2.
    destruct (blk63 X st L BL LS INV SI m1 b1 HP H1 C1) as (_ & S1 & _). destruct (blk63 X st L BL LS INV SI m2 b2 HP H2 C2) as (_ & S2 & _). rewrite E in S1. rewrite S1 in S2.
    destruct (gmetas_ok X st L BL LS INV m1 b1 H1) as (ai1 & Hg1 & G1). destruct (gmetas_ok X st L BL LS INV m2 b2 H2) as (ai2 & Hg2 & G2).
    destruct (slot_key_inj _ _ _ IS b1 m1 b2 m2 0 0 (ex_intro _ ai1 Hg1) (ex_intro _ ai2 Hg2) ltac:(pose proof (g_li _ _ _ _ _ _ G1); lia) ltac:(pose proof (g_li _ _ _ _ _ _ G2); lia) S2) as [<- _].
    rewrite (gmetas_meta_inj X st L BL LS INV m1 b1 b2 H1 H2). reflexivity.
  - intros k _. destruct (isbig k); lia.
Qed.

Lemma countstd : zcount isstdb (gmetas st) <= NGM P.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  unfold NGM. rewrite zcount_eq_zsum.
  rewrite (zsum_by_class (cf st) _ (gmetas st) (cf_range X st L BL LS INV)). apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (tab_basic_ok c Hc) as (TB1 & TB2 & TB3 & TB4 & TB5).
  assert (PT : forall m b, In (m, b) (gmetas st) -> cf st (m, b) = c -> stdg st m = true ->
            (m_maplen (MR st m) = 0 <-> std_nested c = true) /\ m_sizeclass (MR st m) = c /\ cnt_of (MR st m) = cmax c).
  { intros m b Hin Ecf SG. destruct (gmetas_ok X st L BL LS INV m b Hin) as (ai & Hg & G).
    pose proof (std_lt48 X st L BL LS INV m b Hin SG) as L48.
    assert (Ec : m_sizeclass (MR st m) = c) by (unfold cf in Ecf; cbn in Ecf; destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48); [exact Ecf| lia]).
    destruct (qg_std _ _ _ SI b m ai Hg SG) as (Q1 & Q2 & Q3). rewrite Ec in Q1.
    unfold stdg in SG. apply andb_prop in SG as [SG _]. apply Z.eqb_eq in SG. unfold cls in SG. rewrite Ec in SG. auto. }
  destruct (std_nested c) eqn:NS.
  - apply Z.eq_le_incl. transitivity (zsum (map (fun _ : aptr * aptr => 0) (gmetas st))); [| rewrite zsum_map_const; lia].
    apply zsum_map_ext. intros [m b] Hin. destruct (Z.eqb_spec (cf st (m, b)) c) as [E|NE]; [| reflexivity].
    unfold isstdb, mappedb. cbn [fst]. destruct (stdg st m) eqn:SG; [| rewrite andb_false_r; reflexivity].
    destruct (PT m b Hin E SG) as (Q1 & Ec & _). rewrite (proj2 Q1 eq_refl). cbn. rewrite andb_false_r. reflexivity.
  - set (CNT := zcount (fun mb : aptr * aptr => (m_sizeclass (MR st (fst mb)) =? c) && stdg st (fst mb)) (gmetas st)).
    transitivity CNT.
    + unfold CNT. rewrite zcount_eq_zsum. apply zsum_map_le. intros [m b] Hin. unfold isstdb. cbn [fst].
      destruct (Z.eqb_spec (cf st (m, b)) c) as [E|NE].
      * destruct (stdg st m) eqn:SG.
        -- destruct (PT m b Hin E SG) as (Q1 & Ec & _). rewrite Ec, Z.eqb_refl. replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
           cbn [andb]. destruct (mappedb (m, b)); lia.
        -- rewrite !andb_false_r. cbn [andb]. lia.
      * destruct ((m_sizeclass (MR st m) =? c) && stdg st m); lia.
    + apply Zdiv_le_lower_bound; [lia|].
      transitivity (gcnt st c); [| exact (aq_slots _ _ _ HAQ c Hc)].
      rewrite gcnt_gmetas. unfold CNT. rewrite zcount_eq_zsum, Z.mul_comm, <- zsum_map_mul. apply zsum_map_le. intros [m b] Hin. cbn [fst].
      destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [Ec|NE]; cbn [andb]; [| lia].
      destruct (stdg st m) eqn:SG; [| destruct (gfacts X st L BL LS INV m b Hin) as ([? ?] & _); lia].
      destruct (PT m b Hin ltac:(unfold cf; cbn; rewrite Ec; replace (c <? 48) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity) SG) as (_ & _ & Ecnt). rewrite Ecnt. lia.
Qed.

Lemma countsmall : zcount issmb (gmetas st) <= 48 * 159.
Proof using X st L BL LS INV SI. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @INV; @SI]).
  rewrite zcount_eq_zsum.
  rewrite (zsum_by_class (cf st) _ (gmetas st) (cf_range X st L BL LS INV)).
  transitivity (zsum (map (fun _ : Z => 159) classes)); [| rewrite zsum_map_const; replace (zlen classes) with 48 by reflexivity; lia].
  apply zsum_map_le. intros c Hc. apply In_classes in Hc.
  pose proof (qg_small _ _ _ SI c Hc) as SM.
  transitivity (nsc st c); [| lia].
  unfold nsc. apply zsum_map_le. intros [m b] Hin. unfold issmb, cls. cbn [fst].
  destruct (gfacts X st L BL LS INV m b Hin) as (CNT & ML & _).
  unfold cf. cbn [fst]. destruct (Z.ltb_spec (m_sizeclass (MR st m)) 48) as [LT|GE]; cbn [andb].
  - destruct (Z.eqb_spec (m_sizeclass (MR st m)) c) as [E|NE]; cbn [andb].
    + destruct (stdg st m); cbn [negb]; lia.
    + destruct (Z.eqb_spec 0 c); [subst c|]; lia.
  - destruct (0 =? c); destruct ((m_sizeclass (MR st m) =? c) && negb (stdg st m)); lia.
Qed.


Lemma count_metas : NCAP P <= 2^40 -> zlen (ld_metas L) <= 34.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ; @IR]).
  intros HNC. rewrite (zlen_perm _ _ (ir_metas _ _ _ IR)), zlen_map.
  set (ms := List.filter (fun kr : N * region => match r_kind (snd kr) with RKMeta => true | _ => false end) (map_to_list (s_regions st))).
  assert (ND : List.NoDup ms) by (subst ms; apply List.NoDup_filter; apply mtl_nodup).
  assert (MS : forall kr, In kr ms -> s_regions st !! fst kr = Some (snd kr) /\ r_kind (snd kr) = RKMeta).
  { intros [rid r] Hin. subst ms. apply filter_In in Hin as [Hin K]. apply mtl_in in Hin. cbn in K |- *. split; [exact Hin|]. destruct (r_kind r); try discriminate; reflexivity. }
  assert (NC : 0 <= ncarved st) by (unfold ncarved; apply zlen_nonneg).
  pose proof (aq_carved _ _ _ HAQ) as AC.
  destruct (Z.lt_ge_cases (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
  -
    destruct ms as [|[rid r] l] eqn:E; [unfold zlen; cbn [length]; lia|]. exfalso.
    destruct (MS (rid, r) ltac:(left; reflexivity)) as [Hin K]. cbn in Hin, K.
    destruct (meta_region_j X st BL SI rid r Hin K) as [[J1 J2] _]. lia.
  - pose proof (qm_shift _ _ _ SI S1) as QS.
    assert (SH : c_meta_alloc_shift (s_ctx st) <= 34).
    { destruct (Z.le_gt_cases (c_meta_alloc_shift (s_ctx st)) 34) as [|GT]; [assumption|]. exfalso.
      assert (2 ^ 35 <= 2 ^ c_meta_alloc_shift (s_ctx st)) by (apply Z.pow_le_mono_r; lia). lia. }
    rewrite <- (zlen_map j_of). apply nodup_range_zlen; [lia| |].
    +
      assert (INJ : forall a b, In a ms -> In b ms -> j_of a = j_of b -> a = b).
      { intros [q1 r1] [q2 r2] H1 H2 E. destruct (MS _ H1) as [A1 M1]. destruct (MS _ H2) as [A2 M2]. cbn in A1, A2, M1, M2.
        destruct (meta_region_j X st BL SI q1 r1 A1 M1) as [_ E1]. destruct (meta_region_j X st BL SI q2 r2 A2 M2) as [_ E2].
        destruct (N.eq_dec q1 q2) as [->|NE]; [rewrite A1 in A2; inversion A2; reflexivity|].
        exfalso. apply (qm_dist _ _ _ SI q1 q2 r1 r2 A1 A2 M1 M2 NE). rewrite E1, E2, E. reflexivity. }
      revert ND INJ. clear. intros ND INJ.
      induction ms as [|a l IH]; cbn; [constructor|]. inversion ND; subst. constructor.
      * intros Hin. apply in_map_iff in Hin as (b & E & Hb). rewrite (INJ a b ltac:(left; reflexivity) ltac:(right; exact Hb) (eq_sym E)) in H1. exact (H1 Hb).
      * apply IH; [assumption|]. intros x y Hx Hy. apply INJ; right; assumption.
    + intros j Hj. apply in_map_iff in Hj as ([rid r] & <- & Hin). destruct (MS _ Hin) as [A K]. cbn in A, K.
      pose proof (proj1 (meta_region_j X st BL SI rid r A K)). lia.
Qed.


Theorem ledger_count : x_pend X = None -> NCAP P <= 2^40 ->
  zlen (ld_groups L) + zlen (ld_metas L) <= NCNT P.
Proof using X st L BL LS P INV SI HAQ. ltac2:(PinC.pin_clear [@X; @st; @L; @BL; @LS; @P; @INV; @SI; @HAQ]).
  intros HP HNC. unfold NCNT.
  pose proof (groups_le_mapped HP). pose proof mapped_split. pose proof (count63 HP). pose proof countstd. pose proof countsmall. pose proof (count_metas HNC).
  lia.
Qed.
End COUNT.
End LB_Count.

Module LB_WAMeta.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree Malloc MallocCtrl KInv KStep KLink KEv MI_Tree MI_Inv MI_Kit MI_Arith
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MallocngInvariant_MGeom.MI_Geom
  MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MallocngInvariant_MGeom.MI_Pres1
  MallocngInvariant_MGeom.MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree2 MallocngStepsAndInvariant_AllocMeta.MI_Ledger
  MallocngStepsAndInvariant_AllocMeta.MI_WAMeta MallocngStepsAndInvariant_AllocMeta.MI_WAMeta2 MI_Cnt LB_Tables LB_Inv
  LB_Sum LB_Kernel LB_KCount LB_Embed LB_Bound LB_WNtf LB_XferF LB_Tree LB_QM.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma gmetas_ext st st1 : s_groups st1 = s_groups st -> gmetas st1 = gmetas st.
Proof. intros E. unfold gmetas, groups_l. rewrite E. reflexivity. Qed.

Lemma gcnt_frame st st1 c : s_groups st1 = s_groups st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> gcnt st1 c = gcnt st c.
Proof.
  intros EG GEO. rewrite !gcnt_gmetas, (gmetas_ext st st1 EG). apply zsum_map_ext. intros [m b] Hin. cbn.
  apply gmetas_in in Hin as [ai Hb]. pose proof (GEO m (ex_intro _ b (ex_intro _ ai Hb))) as G. unfold geom in G. inversion G.
  unfold cnt_of. rewrite H1, H2. reflexivity.
Qed.

Lemma AQ_frame st st1 BL P : s_groups st1 = s_groups st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> ncarved st1 <= NCAP P ->
  AQ st BL P -> AQ st1 BL P.
Proof.
  intros EG GEO NC A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  intros c Hc. rewrite (gcnt_frame st st1 c EG GEO). exact (A2 c Hc).
Qed.

Lemma am_bytes X st L BL LS d : INVL X st L BL LS -> QM X st d ->
  gm L + BB L <= group_bytes st + PGSZ * (5 * (ncarved st / 101) + 6)
  /\ meta_bytes st <= PGSZ * (if c_meta_alloc_shift (s_ctx st) <? 1 then 0 else 2 ^ (c_meta_alloc_shift (s_ctx st) + 1) - 2)
  /\ PGSZ * brk_pages st <= PGSZ * (ncarved st / 101 + 2)
  /\ gm L + BB L <= group_bytes st + meta_bytes st + PGSZ * brk_pages st.
Proof.
  intros INV Q. pose proof (proj1 INV) as IR. destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6].
  pose proof (ledger_bound X st L BL LS INV) as LB.
  pose proof (meta_bytes_bound4 st Q4 Q5 Q6) as M4. pose proof (meta_bytes_pow st Q4 Q5) as MP.
  pose proof (brk_pages_boundQ X st L IR Q3) as BP. unfold PGSZ in *. lia.
Qed.

Lemma div101_mono n N : 0 <= n <= N -> 5 * (n / 101) <= 5 * N / 101.
Proof. intros H. apply Z.div_le_lower_bound; [lia|]. pose proof (Z.div_mod n 101 ltac:(lia)). pose proof (Z.mod_pos_bound n 101 ltac:(lia)). pose proof (Z.div_le_mono n N 101 ltac:(lia) ltac:(lia)). nia. Qed.


Section AMQ.
Variables (T : Type) (BL : list blk) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) (k : mstate -> optr -> M T) (bail : M T).
Variables (X : extras) (st0 : mstate) (L0 : mled) (LS0 : lhead -> list aptr).
Hypothesis INV0 : INVL X st0 L0 BL LS0.
Hypothesis SG0 : SG st0 BL.
Hypothesis HAQ0 : AQ st0 BL P.
Hypothesis ROOM0 : c_free_meta_head (s_ctx st0) = None -> ncarved st0 + 1 <= NCAP P.
Hypothesis HB : group_bytes st0 + PGSZ * (5 * NCAP P / 101 + 8) <= B.
Hypothesis HCNT0 : zlen (ld_groups L0) + zlen (ld_metas L0) + 3 <= 2^17.
Hypothesis KN : forall st1 L1 LS1, INVL X st1 L1 BL LS1 -> AM_frame st0 st1 -> L_frame L0 L1 ->
  SINV X st1 BL -> AQ st1 BL P -> (forall c, gcnt st1 c = gcnt st0 c) ->
  (forall m, (exists b, hosts st0 b m) -> geom (MR st1 m) = geom (MR st0 m)) -> fqtree B L1 (k st1 None) Post.
Hypothesis KS : forall st1 L1 LS1 m, INVL (xidle X (m :: x_idle X)) st1 L1 BL LS1 -> ~ In m (x_idle X) -> AM_frame st0 st1 -> L_frame L0 L1 ->
  SINV (xidle X (m :: x_idle X)) st1 BL -> AQ st1 BL P -> ncarved st1 <= ncarved st0 + 1 -> (forall c, gcnt st1 c = gcnt st0 c) ->
  (forall x, (exists b, hosts st0 b x) -> geom (MR st1 x) = geom (MR st0 x)) ->
  fqtree B L1 (k st1 (Some m)) Post.

Definition QT (Y : extras) (st : mstate) (d : Z) : Prop :=
  QM Y st d /\ ncarved st = ncarved st0 /\ group_bytes st = group_bytes st0
  /\ (forall m, (exists b, hosts st0 b m) -> geom (MR st m) = geom (MR st0 m)).

Lemma SV0 : forall s m i, s_slots st0 !! s = Some (m, i) -> exists b, hosts st0 b m.
Proof using BL X st0 L0 LS0 INV0. ltac2:(PinC.pin_clear [@BL; @X; @st0; @L0; @LS0; @INV0; @m]). intros s m i H. exact
  (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV0)))))) _ _ _ H)). Qed.

Lemma SG_of st : AM_frame st0 st -> (forall m, (exists b, hosts st0 b m) -> geom (MR st m) = geom (MR st0 m)) -> SG st BL.
Proof using BL X st0 L0 LS0 INV0 SG0. ltac2:(PinC.pin_clear [@BL; @X; @st0; @L0; @LS0; @INV0; @SG0]). intros AF GEO.
  apply (SG_frame st0 st BL (amf_groups _ _ AF) (amf_slots _ _ AF) GEO SV0 SG0). Qed.

Lemma exit_none st L LS : INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L -> QT X st 0 -> fqtree B L (k st None) Post.
Proof using T BL P B Post k X st0 L0 LS0 INV0 SG0 HAQ0 KN. ltac2:(PinC.pin_clear [@T; @BL; @P; @B; @Post; @k; @X; @st0;
  @L0; @LS0; @INV0; @SG0; @HAQ0; @KN]).
  intros INV AF LF (Q & NC & GB & GEO). apply (KN st L LS INV AF LF).
  - apply SINV_split. split; [exact (SG_of st AF GEO)| exact Q].
  - apply (AQ_frame st0 st BL P (amf_groups _ _ AF) GEO); [rewrite NC; exact (aq_carved _ _ _ HAQ0)| exact HAQ0].
  - intros c. exact (gcnt_frame st0 st c (amf_groups _ _ AF) GEO).
  - exact GEO.
Qed.

Lemma bound_of st L LS d extra : INVL X st L BL LS -> QT X st d -> 0 <= extra <= 2 * PGSZ ->
  gm L + BB L + extra <= B.
Proof using BL P B X st0 HAQ0 HB. ltac2:(PinC.pin_clear [@BL; @P; @B; @X; @st0; @HAQ0; @HB]).
  intros INV (Q & NC & GB & GEO) HE. destruct (am_bytes X st L BL LS d INV Q) as (A & _).
  rewrite NC, GB in A. pose proof (div101_mono (ncarved st0) (NCAP P) ltac:(pose proof (ncarved_nonneg st0); pose proof (aq_carved _ _ _ HAQ0); lia)). unfold PGSZ in *. lia.
Qed.

Lemma am_take_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  0 < c_avail_meta_count (s_ctx st) -> QT X st 0 -> fqtree B L (am_take st k bail) Post.
Proof using T BL P B Post k bail X st0 L0 LS0 INV0 SG0 HAQ0 KS. ltac2:(PinC.pin_clear [@T; @BL; @P; @B; @Post; @k;
  @bail; @X; @st0; @L0; @LS0; @INV0; @SG0; @HAQ0; @KS; @m]).
  intros ROOM INV AF LF HC (Q & NC & GB & GEO).
  destruct (ia_avail _ (proj1 (proj2 INV))) as [A1 A2]. destruct (A2 HC) as (a & Ht & Ea & FREE).
  set (m := mslot a (NSLOTS - c_avail_meta_count (s_ctx st))) in *.
  pose proof (take_fresh X st L BL LS m INV HC Ea) as FRm.
  rewrite (am_take_unfold st m k bail Ea).
  destruct (am_take_ok X st L BL LS INV HC (fun s o => ret (s, o)) (ret (st, @None aptr))) as (m' & st2 & E2 & INV2 & AF2 & NI).
  rewrite (am_take_unfold st m _ _ Ea) in E2. assert (Em : m' = m) by (inversion E2; reflexivity). assert (Es : st2 = take_st st m) by (inversion E2; reflexivity). subst m' st2.
  destruct (QM_take X st m 0 FRm Q) as (Q2 & NC2 & RG2 & AP2 & MR2).
  assert (GEO2 : forall x, (exists b, hosts st0 b x) -> geom (MR (take_st st m) x) = geom (MR st0 x)).
  { intros x Hx. rewrite MR2; [exact (GEO x Hx)|]. intros ->.
    destruct Hx as [b [ai Hb]]. pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV0))) _ _ Hb) as (m1 & Em1 & MEM & _). cbn in Em1. assert (m1 = m) by congruence. subst m1.
    pose proof (GEO m (ex_intro _ b (ex_intro _ ai Hb))) as G. assert (Z0 : m_mem (MR st m) = None) by (unfold MR, get_meta_rec; rewrite FRm; reflexivity). unfold geom in G. rewrite Z0, MEM in G. congruence. }
  apply (KS (take_st st m) L LS m INV2 NI (amf_trans _ _ _ AF AF2) LF).
  - apply SINV_split. split; [| exact Q2]. exact (SG_of (take_st st m) (amf_trans _ _ _ AF AF2) GEO2).
  - apply (AQ_frame st0 (take_st st m) BL P (amf_groups _ _ (amf_trans _ _ _ AF AF2)) GEO2); [| exact HAQ0].
    rewrite NC2, NC. exact ROOM.
  - rewrite NC2, NC. lia.
  - intros c. exact (gcnt_frame st0 (take_st st m) c (amf_groups _ _ (amf_trans _ _ _ AF AF2)) GEO2).
  - exact GEO2.
Qed.

Lemma am_carve_fq s p L LS : ncarved st0 + 1 <= NCAP P -> INVL X s L BL LS ->
  c_avail_meta_areas (s_ctx s) = Some (aadd p 4096) -> s_areas s !! p = None -> (forall k, 0 <= k < NSLOTS -> s_metas s !! mslot p k = None) ->
  PGSZ <= snd p -> snd p mod PGSZ = 0 -> c_init_done (s_ctx s) = 1 ->
  AM_frame st0 s -> L_frame L0 L -> QT X s 101 -> c_avail_meta_count (s_ctx s) = 0 ->
  fqtree B L (am_take (carve_rest s p) k bail) Post.
Proof using T BL P B Post k bail X st0 L0 LS0 INV0 SG0 HAQ0 KS. ltac2:(PinC.pin_clear [@T; @BL; @P; @B; @Post; @k;
  @bail; @X; @st0; @L0; @LS0; @INV0; @SG0; @HAQ0; @KS; @m]).
  intros ROOM INV H1 H2 H3 H4 H5 H6 AF LF (Q & NC & GB & GEO) HK.
  destruct (INVL_carve X s L BL LS p INV H1 H2 H3 H4 H5 H6) as (INV' & AF' & HC).
  destruct (carve_rest_q s p) as (R1 & R2 & R3 & R4 & R5 & R6).
  eapply am_take_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| exact LF| exact HC|].
  split; [exact (QM_carve_rest X s p 101 Q HK ltac:(lia))|]. split; [rewrite (ncarved_ext s _ R2); exact NC|].
  split; [rewrite (group_bytes_ext s _ R1); exact GB|]. intros m Hm. rewrite <- (GEO m Hm). unfold MR, get_meta_rec. rewrite R2. reflexivity.
Qed.

Lemma am_finish_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  0 < c_avail_meta_area_count (s_ctx st) -> c_init_done (s_ctx st) = 1 -> QT X st 0 -> c_avail_meta_count (s_ctx st) = 0 ->
  fqtree B L (am_finish st true k bail) Post.
Proof using T BL P B Post k bail X st0 L0 LS0 INV0 SG0 HAQ0 HB KN KS. ltac2:(PinC.pin_clear [@T; @BL; @P; @B; @Post; @k;
  @bail; @X; @st0; @L0; @LS0; @INV0; @SG0; @HAQ0; @HB; @KN; @KS]).
  intros ROOM INV AF LF HC HI QT0 HK. pose proof QT0 as (Q & NC & GB & GEO).
  destruct (ir_cursor _ _ _ (proj1 INV)) as (C1 & C2 & C3).
  destruct (c_avail_meta_areas (ctx st)) as [[rid off]|] eqn:EC; [| exfalso; exact (C2 HC EC)].
  destruct (C3 _ _ EC) as (r & Hr & K & P1 & P2 & P3 & P4).
  unfold am_finish. rewrite EC. cbn [snd]. rewrite (proj2 (Z.eqb_eq _ _) P2). cbn [negb].
  apply fqtree_vis; [reflexivity| reflexivity| exact (ma_event_pre X st L BL LS rid off INV EC HC)| exact I| | |].
  - intros z Hz. unfold event_post. pose proof (bound_of st L LS 0 0 INV QT0 ltac:(unfold PGSZ; lia)) as B0.
    destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); [rewrite gm_bump, BB_set_metas|]; lia.
  - intros a Ha. cbn in Ha. rewrite Ha. cbn [negb].
    change (if (a =? 0) || (a =? TWO64 - ENOSYS) then am_carve st (rid, off) k bail else k st None)
      with (if (a =? 0) || (a =? TWO64 - ENOSYS) then am_carve st (rid, off) k bail else k st None).
    cbn [event_post]. destruct ((a =? 0) || (a =? TWO64 - ENOSYS)).
    + rewrite am_carve_eq.
      destruct (INVL_meta_adv X st L BL LS rid off INV EC HC) as (INV' & F1 & F2 & F3 & F4 & F5 & F6 & AF').
      eapply am_carve_fq; [exact ROOM| exact INV'| exact F1| exact F2| exact F3| exact F4| exact F5| rewrite F6; exact HI| exact (amf_trans _ _ _ AF AF')| | |].
      * destruct LF; constructor; assumption.
      * split; [| split; [exact NC| split; [exact GB| exact GEO]]].
        replace 101 with (0 + 101) by reflexivity. apply (QM_adv X st L rid off r 0 (proj1 INV) EC Hr K P2 Q).
      * exact HK.
    + eapply exit_none; [exact INV| exact AF| exact LF| exact QT0].
  - intros a Ha. cbn in Ha. rewrite Ha. exact I.
Qed.

Lemma am_after_brk_fq st L LS : ncarved st0 + 1 <= NCAP P -> INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L ->
  ld_metas L = ld_metas L0 ->
  c_init_done (s_ctx st) = 1 -> QT X st 0 -> c_avail_meta_count (s_ctx st) = 0 ->
  fqtree B L (am_after_brk st true k bail) Post.
Proof using T BL P B Post k bail X st0 L0 LS0 INV0 SG0 HAQ0 HB HCNT0 KN KS. ltac2:(PinC.pin_clear [@T; @BL; @P; @B;
  @Post; @k; @bail; @X; @st0; @L0; @LS0; @INV0; @SG0; @HAQ0; @HB; @HCNT0; @KN; @KS; @m]).
  intros ROOM INV AF LF EM HI QT0 HK. pose proof QT0 as (Q & NC & GB & GEO). unfold am_after_brk.
  destruct (Z.eqb_spec (c_avail_meta_area_count (ctx st)) 0) as [HC|HC].
  -
    assert (HQB : QB L (EMmap 0 (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ) PROT_NONE (MAP_PRIVATE + MAP_ANON)) B).
    { intros _. split.
      - rewrite (mmap_len_of_aligned (Z.shiftl 2 (c_meta_alloc_shift (ctx st)) * PGSZ)) by
          (first [unfold PGSZ; rewrite Z.shiftl_mul_pow2 by (pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); unfold ctx; lia); lia
                | unfold PGSZ; apply Z_mod_mult]).
        pose proof (proj1 (ir_shift _ _ _ (proj1 INV))) as SH0. unfold ctx.
        rewrite Z.shiftl_mul_pow2 by lia.
        pose proof (aq_pq _ _ _ HAQ0) as [PQ1 _]. pose proof (aq_carved _ _ _ HAQ0) as AC.
        assert (SH : c_meta_alloc_shift (s_ctx st) <= 16).
        { destruct (Z.lt_ge_cases (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1]; [lia|].
          pose proof (qm_shift _ _ _ (proj2 (SINV_split X st BL) (conj (SG_of st AF GEO) Q)) S1) as QS. rewrite NC in QS.
          destruct (Z.le_gt_cases (c_meta_alloc_shift (s_ctx st)) 16) as [|GT]; [assumption|]. exfalso.
          assert (2 ^ 17 <= 2 ^ c_meta_alloc_shift (s_ctx st)) by (apply Z.pow_le_mono_r; lia). lia. }
        unfold RMAX, PGSZ. assert (2 ^ c_meta_alloc_shift (s_ctx st) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). lia.
      - rewrite (lf_groups _ _ LF), EM. unfold NMAX. unfold zlen in HCNT0. lia. }
    apply fqtree_vis; [reflexivity| reflexivity| exact (nm_event_pre X st L BL LS INV)| exact HQB| | |].
    +
      intros z Hz. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_NONE =? PROT_NONE) with true. cbn iota.
      destruct (am_bytes X st L BL LS 0 INV Q) as (A1 & A2 & A3 & A4).
      destruct (nm_n X st L BL LS INV) as [En N2].
      pose proof (div101_mono (ncarved st0) (NCAP P) ltac:(pose proof (ncarved_nonneg st0); pose proof (aq_carved _ _ _ HAQ0); lia)) as DM.
      assert (LEN : mmap_len (Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ) = Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ).
      { apply mmap_len_of_aligned; [unfold PGSZ; lia| unfold PGSZ; apply Z_mod_mult]. }
      assert (MAIN : gm L + BB L + Z.shiftl 2 (c_meta_alloc_shift (s_ctx st)) * PGSZ <= B).
      { rewrite En in *. rewrite Z.pow_add_r in * by (try lia; pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); lia). change (2 ^ 1) with 2 in *.
        rewrite NC, GB in *.
        destruct (Z.ltb_spec (c_meta_alloc_shift (s_ctx st)) 1) as [S0|S1].
        - assert (E0 : c_meta_alloc_shift (s_ctx st) = 0) by (pose proof (proj1 (ir_shift _ _ _ (proj1 INV))); lia). rewrite E0 in *. cbn in *. unfold PGSZ in *. lia.
        - pose proof (exhausted_shift X st L 0 (proj1 INV) Q (ltac:(unfold ctx in HC; exact HC)) HK ltac:(lia) S1) as EX. rewrite NC in EX.
          set (t := 2 ^ c_meta_alloc_shift (s_ctx st)) in *.
          assert (TQ : t - 1 <= ncarved st0 / 101) by (apply Z.div_le_lower_bound; lia).
          unfold PGSZ in *. lia. }
      pose proof (proj2 (nm_n X st L BL LS INV)) as N2'.
      destruct (is_err z); [unfold PGSZ in *; lia|]. rewrite gm_add_meta, BB_set_metas. unfold ctx. rewrite LEN. lia.
    + intros a Ha. unfold answer_ok in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [andb] in Ha.
      rewrite (mmap_answer_ok_eq X st L (proj1 INV)) in Ha. unfold ctx. rewrite Ha. cbn [negb].
      unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_NONE =? PROT_NONE) with true. cbn [andb].
      destruct (is_err a) eqn:NE.
      * eapply exit_none; [exact INV| exact AF| exact LF| exact QT0].
      * destruct (INVL_new_meta X st L BL LS a INV HC Ha NE) as (INV' & HC' & HI' & AF').
        destruct (QM_new_meta X st L BL LS a 0 INV HC HK Q ltac:(lia)) as (Q2 & NC2 & AP2 & GB2 & MB2 & BP2 & MR2 & SH2 & EX2).
        eapply am_finish_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact HC'| rewrite HI'; exact HI| | reflexivity || exact HK].
        split; [exact Q2|]. split; [rewrite NC2; exact NC|]. split; [rewrite GB2; exact GB|]. intros m Hm. rewrite MR2. exact (GEO m Hm).
    + intros a Ha. unfold answer_ok in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [andb] in Ha.
      rewrite (mmap_answer_ok_eq X st L (proj1 INV)) in Ha. unfold ctx. rewrite Ha. exact I.
  - eapply am_finish_fq; [exact ROOM| exact INV| exact AF| exact LF| pose proof (proj1 (ir_cursor _ _ _ (proj1 INV))); unfold ctx in HC; lia| exact HI| exact QT0| exact HK].
Qed.

Lemma QT_am_init Y st d : QT Y st d -> QT Y (am_init st) d.
Proof using st0. ltac2:(PinC.pin_clear [@st0]).
  intros (Q & NC & GB & GEO). unfold am_init. destruct (c_init_done (ctx st) =? 0); [| split; auto].
  split; [| split; [exact NC| split; [exact GB| exact GEO]]].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]; constructor; cbn -[apages ncarved]; auto.
  all: replace (apages (upd_ctx (fun c => set_init_done 1 (set_secret (s_secret st) c)) st)) with (apages st) by (apply apages_ext; reflexivity); exact Q2.
Qed.

Lemma QT_brk_dead Y st d : QT Y st d -> QT Y (upd_ctx (set_brk BrkDead) st) d.
Proof using st0. ltac2:(PinC.pin_clear [@st0]).
  intros (Q & NC & GB & GEO). split; [| split; [exact NC| split; [exact GB| exact GEO]]].
  destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]; constructor; cbn -[apages ncarved]; auto.
  all: replace (apages (upd_ctx (set_brk BrkDead) st)) with (apages st) by (apply apages_ext; reflexivity); exact Q2.
Qed.

Theorem alloc_meta_fq st L LS : INVL X st L BL LS -> AM_frame st0 st -> L_frame L0 L -> QT X st 0 ->
  c_free_meta_head (s_ctx st) = c_free_meta_head (s_ctx st0) ->
  ld_metas L = ld_metas L0 ->
  fqtree B L (alloc_meta st k bail) Post.
Proof using T BL P B Post k bail X st0 L0 LS0 INV0 SG0 HAQ0 ROOM0 HB HCNT0 KN KS. ltac2:(PinC.pin_clear [@T; @BL; @P;
  @B; @Post; @k; @bail; @X; @st0; @L0; @LS0; @INV0; @SG0; @HAQ0; @ROOM0; @HB; @HCNT0; @KN; @KS; @m]).
  intros INV1 AF0 LF QT1 EFH0 EM.
  assert (EFH1 : c_free_meta_head (s_ctx (am_init st)) = c_free_meta_head (s_ctx st0)) by (unfold am_init; destruct (c_init_done (ctx st) =? 0); exact EFH0).
  destruct (INVL_am_init X st L BL LS INV1) as (INV & HI & AFi).
  pose proof (amf_trans _ _ _ AF0 AFi) as AF. pose proof (QT_am_init X st 0 QT1) as QT0. clear AF0 AFi INV1 QT1.
  unfold alloc_meta. fold (am_init st). set (s := am_init st) in *. clearbody s.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH). pose proof QT0 as (Q & NC & GB & GEO).
  destruct (c_free_meta_head (ctx s)) as [m|] eqn:EFH.
  { pose proof (il_head _ _ IL LFree) as HH. cbn in HH. unfold ctx in EFH. rewrite EFH in HH.
    destruct (LS LFree) as [|m' rest] eqn:ELS; [discriminate|]. cbn in HH. inversion HH. subst m'.
    pose proof (INVL_dequeue X (xidle X (m :: x_idle X)) s L BL LS m LFree [] rest INV ltac:(rewrite ELS; reflexivity) ltac:(right; split; reflexivity)) as INV2.
    destruct (dequeue_frame LFree m s) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & FC).
    destruct (am_reuse_q X s L BL LS m rest 0 INV ELS Q) as (Q2 & NC2 & RG2 & AP2 & DD).
    assert (AF2 : AM_frame st0 (dequeue LFree m s)).
    { eapply amf_trans; [exact AF|]. destruct FC. constructor; auto; try congruence.
      all: try (intros sc; change (active (dequeue LFree m s) sc) with (get_head (dequeue LFree m s) (LActive sc)); rewrite dequeue_head;
                destruct (decide (LActive sc = LFree)); [discriminate| reflexivity]).
      all: try (intros sc; unfold usage, ctx; rewrite cb_usage; reflexivity).
      all: try (intros rid r H _; rewrite F1; exact H).
      all: rewrite ?F3; lia. }
    assert (GEO2 : forall x, (exists b, hosts st0 b x) -> geom (MR (dequeue LFree m s) x) = geom (MR st0 x)).
    { intros x Hx. rewrite <- (GEO x Hx). apply geom_data. apply DD. }
    eapply KS; [exact INV2| | exact AF2| exact LF| | | | | exact GEO2].
    - intros Hin. apply (proj2 (im_idle _ _ _ IM m Hin)). exists LFree. rewrite ELS. left. reflexivity.
    - apply SINV_split. split; [exact (SG_of _ AF2 GEO2)| exact Q2].
    - apply (AQ_frame st0 _ BL P (amf_groups _ _ AF2) GEO2); [rewrite NC2, NC; exact (aq_carved _ _ _ HAQ0)| exact HAQ0].
    - rewrite NC2, NC. lia.
    - intros c. exact (gcnt_frame st0 _ c (amf_groups _ _ AF2) GEO2). }
  assert (ROOM : ncarved st0 + 1 <= NCAP P) by (apply ROOM0; rewrite <- EFH1; unfold ctx in EFH; exact EFH).
  destruct (Z.eqb_spec (c_avail_meta_count (ctx s)) 0) as [HAC|HAC]; cbn [negb].
  2:{ eapply am_take_fq; [exact ROOM| exact INV| exact AF| exact LF| pose proof (proj1 (ia_avail _ IA)); unfold ctx in HAC; lia| exact QT0]. }
  destruct (Z.eqb_spec (c_avail_meta_area_count (ctx s)) 0) as [HC|HC]; cbn [andb].
  2:{ eapply am_after_brk_fq; [exact ROOM| exact INV| exact AF| exact LF| exact EM| exact HI| exact QT0| unfold ctx in HAC; exact HAC]. }
  pose proof (ir_brk _ _ _ IR) as IBK. unfold ctx. destruct (c_brk (s_ctx s)) as [| |rid off] eqn:EBRK; cbn [negb].
  -
    destruct IBK as [BP NB].
    assert (BR0 : ld_brkreg L = None).
    { destruct (ld_brkreg L) as [[b l]|] eqn:E; [| reflexivity]. exfalso.
      destruct (proj1 (ir_brkreg _ _ _ IR b l) E) as (q & rq & Hq & Kq & _). exact (NB q rq Hq Kq). }
    assert (BB0 : BB L = 0) by (unfold BB; rewrite BP, BR0; reflexivity).
    pose proof (bound_of s L LS 0 (2 * PGSZ) INV QT0 ltac:(unfold PGSZ; lia)) as BND. rewrite BB0 in BND. unfold PGSZ in BND.
    apply fqtree_vis; [reflexivity| reflexivity| left; auto| exact I| | |].
    { intros cur Hc. cbn [event_post Z.eqb]. rewrite gm_set_brkph. unfold BB. cbn. rewrite BR0. lia. }
    2:{ intros cur Hc. cbn in Hc. rewrite Hc. exact I. }
    intros cur Hc. cbn in Hc. rewrite Hc. cbn [negb]. cbn [event_post Z.eqb].
    set (L1 := KInv.set_brkph (BPQueried cur) L).
    set (base := round_up_pg cur). set (new := base + 2 * PGSZ).
    assert (NZ : (new =? 0) = false).
    { apply Z.eqb_neq. unfold new, base. pose proof (round_up_ge cur). unfold brk0_answer_ok in Hc.
      apply Bool.andb_true_iff in Hc as [Hc _]. apply Bool.andb_true_iff in Hc as [Hc _]. apply Z.ltb_lt in Hc. unfold PGSZ. lia. }
    apply fqtree_vis; [reflexivity| reflexivity| right; left; exists cur; split; reflexivity| exact I| | |].
    { intros z Hz. unfold event_post. rewrite NZ. unfold L1. cbn [KInv.ld_brk KInv.set_brkph].
      destruct (z =? new); unfold BB; cbn; rewrite ?BR0; unfold gm in BND |- *; cbn in BND |- *; unfold PGSZ in *; lia. }
    + intros r Hr. unfold answer_ok in Hr. rewrite NZ in Hr. unfold L1 in Hr. cbn [KInv.ld_brk KInv.set_brkph] in Hr.
      apply Bool.andb_true_iff in Hr as [Hb Hp]. rewrite Hb. cbn [negb].
      unfold event_post. rewrite NZ. unfold L1. cbn [KInv.ld_brk KInv.set_brkph].
      destruct (Z.eqb_spec r new) as [->|NE]; cbn [negb].
      * cbn [negb orb] in Hp.
        rewrite (lbrk_pages_ok_ext (KInv.set_brkph (BPQueried cur) L) L) in Hp by reflexivity.
        rewrite (brk_pages_ok_eq X s L IR) in Hp. fold base in Hp. rewrite Hp. cbn [negb].
        apply fqtree_vis; [reflexivity| reflexivity| right; exists cur; cbn; repeat split; reflexivity| intros HF; cbv in HF; discriminate| | |].
        { intros z Hz. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. cbn [andb].
          unfold BB, gm in BND |- *. cbn in BND |- *. unfold PGSZ in *. lia. }
        -- intros rg Hg. unfold answer_ok in Hg. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false in Hg. cbn [andb] in Hg.
           fold base in Hg. rewrite Hg. cbn [negb]. unfold event_post. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false. cbn [andb].
           set (st1 := new_region RKBrk base (2 * PGSZ) s). destruct st1 as [s1 rid] eqn:ES1.
           assert (Erid : rid = s_next_rid s) by (unfold st1, new_region in ES1; inversion ES1; reflexivity).
           assert (Es1 : s1 = fst (new_region RKBrk base (2 * PGSZ) s)) by (unfold st1 in ES1; rewrite <- ES1 || idtac; unfold new_region in *; inversion ES1; reflexivity).
           subst rid s1.
           unfold am_after_brk, ctx. cbn [c_avail_meta_area_count s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk Z.eqb].
           unfold am_finish, ctx. cbn [c_avail_meta_areas s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk snd].
           change (PGSZ mod PGSZ =? 0) with true. cbn [negb].
           rewrite am_carve_eq.
           destruct (INVL_brk_first X s L BL LS cur INV EBRK HC ltac:(exact Hp) (KInv.set_brkph (BPGuard cur) (KInv.set_brkph (BPQueried cur) L)) ltac:(repeat split; reflexivity))
             as (INV' & G1 & G2 & G3 & G4 & G5 & G6 & AF').
           destruct (QM_brk_first X s L BL LS cur 0 INV EBRK HC HAC Q ltac:(lia)) as (Q3 & NC3 & AP3 & GB3 & MB3 & BP3 & MR3 & CK3 & _).
           eapply am_carve_fq; [exact ROOM| exact INV'| exact G1| exact G2| exact G3| exact G4| exact G5| rewrite G6; exact HI| exact (amf_trans _ _ _ AF AF')| | | exact CK3].
           ++ destruct LF; constructor; assumption.
           ++ split; [exact Q3|]. split; [rewrite NC3; exact NC|]. split; [rewrite GB3; exact GB|]. intros x Hx. rewrite MR3. exact (GEO x Hx).
        -- intros rg Hg. unfold answer_ok in Hg. change (Z.land (MAP_PRIVATE + MAP_ANON + MAP_FIXED) MAP_FIXED =? 0) with false in Hg. cbn [andb] in Hg.
           fold base in Hg. rewrite Hg. exact I.
      * destruct (INVL_brk_dead X s L (KInv.set_brkph BPDead (KInv.set_brkph (BPQueried cur) L)) BL LS INV eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [INV' AF'].
        eapply am_after_brk_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact EM| cbn; exact HI| apply QT_brk_dead; exact QT0| cbn; exact HAC].
    + intros r Hr. unfold answer_ok in Hr. rewrite NZ in Hr. unfold L1 in Hr. cbn [KInv.ld_brk KInv.set_brkph] in Hr.
      apply Bool.andb_false_iff in Hr. destruct Hr as [Hb|Hp].
      * rewrite Hb. exact I.
      * destruct (brk_answer_ok cur new r); [| exact I]. cbn [negb].
        apply Bool.orb_false_iff in Hp as [Hn Hp]. apply Bool.negb_false_iff in Hn. rewrite Hn. cbn [negb].
        rewrite (lbrk_pages_ok_ext (KInv.set_brkph (BPQueried cur) L) L) in Hp by reflexivity.
        rewrite (brk_pages_ok_eq X s L IR) in Hp. fold base in Hp. rewrite Hp. exact I.
  - eapply am_after_brk_fq; [exact ROOM| exact INV| exact AF| exact LF| exact EM| exact HI| exact QT0| exact HAC].
  -
    destruct IBK as [BP (r & Hr & K & Elen)].
    pose proof (bg_event_pre X s L BL LS rid off INV EBRK) as PRE.
    set (old := conc s (rid, off)) in *. set (new := old + PGSZ) in *.
    assert (NZ : (new =? 0) = false).
    { apply Z.eqb_neq. unfold new, old, conc, get_region. rewrite Hr. cbn [fst snd]. pose proof (ir_shape _ _ _ IR _ _ Hr) as (S1 & _ & S3 & _). unfold PGSZ. lia. }
    assert (BR : ld_brkreg L = Some (r_base r, off)).
    { apply (proj2 (ir_brkreg _ _ _ IR (r_base r) off)). exists rid, r. auto. }
    assert (Eold : old = r_base r + off) by (unfold old, conc, get_region; rewrite Hr; cbn [fst snd]; reflexivity).
    pose proof (bound_of s L LS 0 PGSZ INV QT0 ltac:(unfold PGSZ; lia)) as BND.
    apply fqtree_vis; [reflexivity| reflexivity| exact PRE| exact I| | |].
    { intros z Hz. unfold event_post. rewrite NZ, BP, BR.
      assert (BBL : BB L = off) by (unfold BB; rewrite BP, BR; reflexivity). rewrite BBL in BND.
      destruct (z =? new).
      - rewrite gm_set_brkreg. unfold BB. cbn [ld_brk ld_brkreg set_brkreg]. rewrite BP. unfold PGSZ in *. lia.
      - rewrite gm_set_brkph. unfold BB. cbn [ld_brk ld_brkreg set_brkph]. rewrite BR. unfold PGSZ in *. lia. }
    + intros z Hz. unfold answer_ok in Hz. rewrite NZ, BP, BR in Hz. rewrite <- Eold in Hz.
      apply Bool.andb_true_iff in Hz as [Hb Hp]. rewrite Hb. cbn [negb].
      unfold event_post. rewrite NZ, BP, BR.
      destruct (Z.eqb_spec z new) as [->|NE]; cbn [negb].
      * cbn [negb orb] in Hp. rewrite (brk_pages_ok_eq X s L IR) in Hp. rewrite Hp. cbn [negb].
        unfold am_after_brk, ctx. cbn [c_avail_meta_area_count s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk Z.eqb].
        unfold am_finish, ctx. cbn [c_avail_meta_areas s_ctx upd_ctx set_avail_meta_area_count set_avail_meta_areas set_brk snd].
        destruct (bg_region X s L BL LS rid off INV EBRK) as (r' & _ & _ & _ & _ & _ & _ & _ & OM & _).
        rewrite (proj2 (Z.eqb_eq _ _) OM). cbn [negb].
        rewrite am_carve_eq.
        destruct (INVL_brk_grow X s L BL LS rid off INV EBRK HC ltac:(exact Hp)) as (INV' & G1 & G2 & G3 & G4 & G5 & G6 & AF').
        replace (conc s (rid, off) - off) with (r_base r) in INV' by (unfold conc, get_region; rewrite Hr; cbn [fst snd]; lia).
        destruct (QM_brk_grow X s L BL LS rid off 0 INV EBRK HC HAC Q ltac:(lia)) as (Q3 & NC3 & AP3 & GB3 & MB3 & BP3 & MR3 & CK3 & _).
        eapply am_carve_fq; [exact ROOM| exact INV'| exact G1| exact G2| exact G3| exact G4| exact G5| rewrite G6; exact HI| exact (amf_trans _ _ _ AF AF')| | | exact CK3].
        -- destruct LF; constructor; assumption.
        -- split; [exact Q3|]. split; [rewrite NC3; exact NC|]. split; [rewrite GB3; exact GB|]. intros x Hx. rewrite MR3. exact (GEO x Hx).
      * destruct (INVL_brk_dead X s L (KInv.set_brkph BPDead L) BL LS INV eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [INV' AF'].
        eapply am_after_brk_fq; [exact ROOM| exact INV'| exact (amf_trans _ _ _ AF AF')| destruct LF; constructor; assumption| exact EM| cbn; exact HI| apply QT_brk_dead; exact QT0| cbn; exact HAC].
    + intros z Hz. unfold answer_ok in Hz. rewrite NZ, BP, BR in Hz. rewrite <- Eold in Hz.
      apply Bool.andb_false_iff in Hz. destruct Hz as [Hb|Hp].
      * rewrite Hb. exact I.
      * destruct (brk_answer_ok old new z); [| exact I]. cbn [negb].
        apply Bool.orb_false_iff in Hp as [Hn Hp]. apply Bool.negb_false_iff in Hn. rewrite Hn. cbn [negb].
        rewrite (brk_pages_ok_eq X s L IR) in Hp. rewrite Hp. exact I.
Qed.
End AMQ.
End LB_WAMeta.

Module LB_WFree.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Arith MallocngInvariant_ListsAndTreesAndMExt.MI_List
  MallocngInvariant_MGeom.MI_Geom MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MI_Shadow
  MallocngStepsAndInvariant_Free.MI_Read MallocngInvariant_MGeom.MI_Pres1 MallocngInvariant_MGeom.MI_Pres2 MI_Pres3
  MI_Pres4 MallocngStepsAndInvariant_Free.MI_WFree MI_WFree2 MallocngSteps.MI_WKill MallocngSteps.MI_WNtf MI_WNtf2
  MI_Cnt MallocngStepsAndInvariant_AllocMeta.MI_Sim KStep KLink KEv LB_Tables LB_Inv LB_Sum LB_Kernel LB_Embed
  LB_Bound LB_WNtf LB_XferF LB_Tree.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma MIS_sub st BL c c0 : MIS st (bl_remove c0 BL) c <= MIS st BL c.
Proof.
  unfold MIS. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => match slotcls st (bslot k0) with Some c' => (c' =? c) && (size_to_class (bsize k0) =? c - 1) | None => false end) l).
  destruct (match slotcls st (bslot k) with Some c' => (c' =? c) && (size_to_class (bsize k) =? c - 1) | None => false end); lia.
Qed.
Lemma LR_sub BL c c0 : LR (bl_remove c0 BL) c <= LR BL c.
Proof.
  unfold LR. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => negb (isbig k0) && (size_to_class (bsize k0) =? c)) l). destruct (negb (isbig k) && _); lia.
Qed.
Lemma n63_sub BL c0 : n63 (bl_remove c0 BL) <= n63 BL.
Proof.
  unfold n63. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg isbig l). destruct (isbig k); lia.
Qed.
Lemma R63_sub BL c0 : R63 (bl_remove c0 BL) <= R63 BL.
Proof.
  unfold R63. induction BL as [|k l IH]; cbn [bl_remove map]; [unfold zsum; cbn; lia|]. destruct (aptr_eqb (bslot k) c0); cbn [map]; rewrite ?zsum_cons; [| lia].
  assert (0 <= (if isbig k then round_up_pg (bsize k + IB + UNIT) else 0)).
  { unfold isbig. destruct (Z.leb_spec MMAP_THRESHOLD (bsize k)); [pose proof (round_up_pg_spec (bsize k + IB + UNIT)); unfold MMAP_THRESHOLD, IB, UNIT in *; lia| lia]. }
  assert (0 <= zsum (map (fun k0 => if isbig k0 then round_up_pg (bsize k0 + IB + UNIT) else 0) (bl_remove c0 l))).
  { apply zsum_map_nonneg. intros k0 _. unfold isbig. destruct (Z.leb_spec MMAP_THRESHOLD (bsize k0)); [pose proof (round_up_pg_spec (bsize k0 + IB + UNIT)); unfold MMAP_THRESHOLD, IB, UNIT in *; lia| lia]. }
  lia.
Qed.
Lemma In_bl_remove k c0 BL : In k (bl_remove c0 BL) -> In k BL.
Proof. induction BL as [|k' l IH]; cbn; [tauto|]. destruct (aptr_eqb (bslot k') c0); cbn; tauto. Qed.

Lemma SINV_drop_orph X st L BL LS P rid r : INVL X st L BL LS -> s_regions st !! rid = Some r -> r_kind r = RKGroup ->
  SINV X st BL -> AQ st BL P -> SINV X (drop_region rid st) BL /\ AQ (drop_region rid st) BL P.
Proof.
  intros INV Hr K SI HAQ.
  assert (RG : forall q rq, s_regions (drop_region rid st) !! q = Some rq <-> s_regions st !! q = Some rq /\ q <> rid).
  { intros q rq. unfold drop_region. cbn. rewrite lookup_delete_Some. split; intros [A1 A2]; split; auto. }
  assert (NC : ncarved (drop_region rid st) = ncarved st) by reflexivity.
  assert (AP : apages (drop_region rid st) = apages st).
  { unfold apages, regions_l. change (zsum (map ?f (map_to_list (s_regions (drop_region rid st))))) with (msum f (s_regions (drop_region rid st))).
    change (zsum (map ?f (map_to_list (s_regions st)))) with (msum f (s_regions st)).
    unfold drop_region. cbn. rewrite (msum_delete _ (s_regions st) rid r Hr). unfold is_metakind_b at 2. rewrite K. cbn.
    unfold msum. apply zsum_map_ext. intros [q rq] Hq. cbn. unfold frontier. cbn. reflexivity. }
  split.
  - destruct SI. constructor; cbn -[drop_region]; rewrite ?NC, ?AP; auto.
    + intros q rq Hq Kq. apply RG in Hq as [Hq _]. eauto.
    + intros q rq Hq Kq. apply RG in Hq as [Hq _]. eauto.
    + intros q1 q2 r1 r2 H1 H2 K1 K2 NE. apply RG in H1 as [H1 _]. apply RG in H2 as [H2 _]. eauto.
  - destruct HAQ. constructor; cbn -[drop_region]; rewrite ?NC; auto.
Qed.

Lemma SINV_X X X' st BL : x_idle X' = x_idle X -> SINV X st BL -> SINV X' st BL.
Proof. intros E S. destruct S. constructor; auto. rewrite E. auto. Qed.

Lemma AQ_sub st BL P c0 : AQ st BL P -> AQ st (bl_remove c0 BL) P.
Proof.
  intros A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. pose proof (LR_sub BL c c0). specialize (A1 c Hc). lia.
  - pose proof (n63_sub BL c0). lia.
Qed.

Lemma AQ_ctrl st st1 BL P : ctrl_eq st st1 -> AQ st BL P -> AQ st1 BL P.
Proof.
  intros CE A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. unfold gcnt, MR, get_meta_rec. rewrite (ce_groups _ _ CE), (ce_metas _ _ CE). apply A2. exact Hc.
  - unfold ncarved. rewrite (ce_metas _ _ CE). exact A4.
Qed.

Lemma mask_le0_zero x : 0 <= x -> (forall i, 0 <= i -> Z.testbit x i = true -> i <= 0) -> Z.testbit x 0 = false -> x = 0.
Proof.
  intros Hx Hb H0. apply Z.bits_inj_0. intros j.
  destruct (Z_lt_dec j 0) as [Hn|Hn]; [apply Z.testbit_neg_r; lia|].
  destruct (Z.testbit x j) eqn:E; [| reflexivity]. exfalso.
  pose proof (Hb j ltac:(lia) E). assert (j = 0) by lia. subst j. rewrite H0 in E. discriminate.
Qed.

Record SINVx (X : extras) (st : mstate) (BL : list blk) (ex : option aptr) : Prop := mkSINVx {
  sx_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st m) \/ size_to_class (bsize k) = m_sizeclass (MR st m) - 1))
      /\ (m_sizeclass (MR st m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  sx_mis : forall c, MIS st BL c <= 13;
  sx_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) < 48 -> m_maplen (MR st m) <> 0 ->
      m_maplen (MR st m) * 4096 <= cnt_of (MR st m) * S_ (m_sizeclass (MR st m)) + 4111;
  sx_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> stdg st m = true ->
      (m_maplen (MR st m) = 0 <-> std_nested (m_sizeclass (MR st m)) = true)
      /\ (m_maplen (MR st m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = bighost (m_sizeclass (MR st m)))
      /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len (m_sizeclass (MR st m)));
  sx_small : forall c, 0 <= c < 48 -> nsc st c < 160;
  sx_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) = 63 -> Some m <> ex ->
      In (slot_start' (MR st m) 0) (map bslot BL);
  sx_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (MR st p) <= 23;
  sx_leak : forall m mr, s_metas st !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X);
  sx_pages : 101 * apages st <= ncarved st + c_avail_meta_count (s_ctx st);
  sx_brk : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st;
  sx_len : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j * PGSZ;
  sx_dist : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2;
  sx_shift : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= 2 * ncarved st + 101
}.

Lemma SINVx_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex :
  INVL X1 st1 L1 BL LS1 -> INVL X2 st2 L2 BL LS2 -> x_idle X2 = x_idle X1 -> FFR st1 st2 -> AQ st1 BL P -> SINVx X1 st1 BL ex ->
  (forall b m ai, ex = Some m -> s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> False) ->
  SINV X2 st2 BL /\ AQ st2 BL P /\ (forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c) /\ ncarved st2 = ncarved st1.
Proof.
  intros I1 I2 ID F A S EX. destruct S.
  eapply (SINV_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex); eauto.
Qed.

Lemma bl_remove_map' c BL : map bslot (bl_remove c BL) = ap_remove c (map bslot BL).
Proof.
  induction BL as [|k BL IH]; cbn; [reflexivity|]. destruct (aptr_eqb (bslot k) c); [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma SINVx_prefix X X' st st1 L BL LS c m i ex :
  INVL X st L BL LS -> ctrl_eq st st1 -> x_idle X' = x_idle X -> s_slots st !! c = Some (m, i) ->
  (m_sizeclass (MR st m) = 63 -> ex = Some m) ->
  SINV X st BL -> SINVx X' st1 (bl_remove c BL) ex.
Proof.
  intros INV CE ID Hs HEX S.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (NC : ncarved st1 = ncarved st) by (unfold ncarved; rewrite (ce_metas _ _ CE); reflexivity).
  assert (AP : apages st1 = apages st).
  { unfold apages, regions_l, frontier. rewrite (ce_regions _ _ CE), (ce_ctx _ _ CE). reflexivity. }
  assert (SCL : forall s, slotcls st1 s = slotcls st s) by (intros s; unfold slotcls, cls; rewrite (ce_slots _ _ CE); destruct (s_slots st !! s) as [[? ?]|]; [rewrite MR1|]; reflexivity).
  assert (STD : forall x, stdg st1 x = stdg st x) by (intros x; unfold stdg, cls; rewrite !MR1; reflexivity).
  destruct S. constructor; rewrite ?(ce_slots _ _ CE), ?(ce_groups _ _ CE), ?(ce_metas _ _ CE), ?(ce_regions _ _ CE), ?(ce_ctx _ _ CE), ?NC, ?AP, ?ID; auto.
  - intros k Hk. destruct (qb_cls k (In_bl_remove _ c _ Hk)) as (m0 & i0 & H0 & H1 & H2). exists m0, i0. rewrite !MR1. auto.
  - intros c'. etransitivity; [| apply (qb_mis c')]. etransitivity; [| apply (MIS_sub st BL c' c)]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros A1 A2. exact (qg_map _ _ _ Hg A1 A2).
  - intros b m' ai Hg. rewrite STD, !MR1. intros SG. destruct (qg_std _ _ _ Hg SG) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p' & i' & Hs' & E'). exists p', i'. rewrite (MR1 p'). auto.
  - intros c' Hc'. replace (nsc st1 c') with (nsc st c'); [apply qg_small; exact Hc'|].
    unfold nsc, gmetas, groups_l, cls. rewrite (ce_groups _ _ CE). apply zsum_map_ext. intros mb _. rewrite STD, MR1. reflexivity.
  - intros b m' ai Hg C63 NE. rewrite !MR1 in C63 |- *. rewrite bl_remove_map'. apply in_ap_remove; [exact (qg_63 _ _ _ Hg C63)|].
    intros E. pose proof (is_total _ _ _ IS b m' 0 (ex_intro _ ai Hg) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)); lia)) as T.
    rewrite E, Hs in T. assert (m' = m) by congruence. subst m'. apply NE. symmetry. apply HEX. exact C63.
  - intros b m' ai p' i' Hg. rewrite !MR1. intros Z0 Hs'. exact (qg_host _ _ _ _ _ Hg Z0 Hs').
Qed.

Lemma SINV_SINVx X st BL : SINV X st BL -> SINVx X st BL None.
Proof. intros S. destruct S. constructor; auto. intros b m ai Hg H63 _. eauto. Qed.

Section FREEQ.
Variables (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z) (c : cptr) (off n : Z) (B : Z).
Hypothesis INV : INVL x0 st L BL LS.
Hypothesis SI : SINV x0 st BL.
Hypothesis HAQ : AQ st BL P.
Hypothesis Hk : In ((c, off), n) BL.
Hypothesis HB : PHI P + R63 BL <= B + 3 * PGSZ.

Theorem free_fq :
  fqtree B L (free st (Some (aadd c (UNIT * off))))
        (fun L' st' => exists LS', INVL x0 st' L' (bl_remove c BL) LS' /\ SINV x0 st' (bl_remove c BL) /\ AQ st' (bl_remove c BL) P).
Proof using st L BL LS P c off n B INV SI HAQ Hk HB. ltac2:(PinC.pin_clear [@st; @L; @BL; @LS; @P; @c; @off; @n; @B;
  @INV; @SI; @HAQ; @Hk; @HB]).
  pose proof (free_INVL_closed st L BL LS c off n INV Hk) as FT.
  destruct (free_prefix st L BL LS c off n INV Hk) as (m & bm & i & FH & CE1 & STR1 & Hs & INV1 & Hm1 & Hi & Ec & NA & NF & SC & AGREE).
  cbn zeta in FH, INV1, Hm1, Hi, Ec, NA, NF, SC, AGREE.
  set (p := aadd c (UNIT * off)) in *. set (st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st)) in *.
  unfold free in FT |- *. rewrite FH in FT |- *. cbn [sbind] in FT |- *.
  assert (LB0 : gm L + BB L <= B).
  { pose proof (regions_bound x0 st L BL LS P INV SI HAQ eq_refl) as R1. pose proof (ledger_bound x0 st L BL LS INV) as R2.
    unfold ORPH in R1. cbn [x_orph x0] in R1. lia. }
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE1)).
  assert (HAQ1 : AQ st1 (bl_remove c BL) P) by (apply (AQ_ctrl st st1); [exact CE1| apply AQ_sub; exact HAQ]).
  pose proof INV1 as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  destruct Hm1 as [ai Hg1].
  pose proof (ig_ok _ _ _ IG1 _ _ _ Hg1) as GO1.
  assert (GPOS : forall g, In g (ld_groups L) -> 0 <= snd g).
  { intros g Hg. apply (Permutation_in _ (ir_groups _ _ _ IR1)) in Hg. apply in_map_iff in Hg as ([rid r] & <- & Hin). cbn.
    apply filter_In in Hin as [Hin _]. apply mtl_in in Hin. pose proof (ir_shape _ _ _ IR1 _ _ Hin) as (_ & _ & L0 & _). lia. }
  pose proof (g_masks _ _ _ _ _ _ GO1) as (M1 & M2 & M3 & M4 & M5 & M6). pose proof (g_ai _ _ _ _ _ _ GO1) as AI.
  assert (C63 : m_sizeclass (MR st1 m) = 63 ->
            m_freed (MR st1 m) = 0 /\ m_avail (MR st1 m) = 0 /\ m_last_idx (MR st1 m) = 0 /\ i = 0 /\ okay_to_free st1 m = true).
  { intros H63. pose proof (g_sc _ _ _ _ _ _ GO1) as [[R48 _]|(_ & LI0 & ML & NL)]; [lia|].
    assert (Hi0 : i = 0) by lia. unfold tbit in NA, NF. rewrite Hi0 in NA, NF.
    assert (FZ : m_freed (MR st1 m) = 0) by (apply mask_le0_zero; [exact M2| intros j Hj Hb; pose proof (M4 j Hj Hb); lia| exact NF]).
    assert (AZ : m_avail (MR st1 m) = 0) by (apply mask_le0_zero; [exact M1| intros j Hj Hb; pose proof (M3 j Hj Hb); lia| exact NA]).
    split; [exact FZ|]. split; [exact AZ|]. split; [exact LI0|]. split; [exact Hi0|].
    unfold okay_to_free. change (get_meta_rec st1 m) with (MR st1 m). rewrite (g_freeable _ _ _ _ _ _ GO1), H63. reflexivity. }
  unfold free_tail in FT |- *. change (get_meta_rec st1 m) with (MR st1 m) in FT |- *.
  apply ftree_guard_inv in FT as [GC FT]. apply fqtree_guard; [exact GC|].
  destruct (negb ((m_freed (MR st1 m) =? 0) || (Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))))) eqn:BR.
  -
    cbn [fqtree ftree ret] in FT |- *. destruct FT as [LS' INV']. exists LS'. split; [exact INV'|].
    assert (N63 : m_sizeclass (MR st1 m) <> 63).
    { intros H63. destruct (C63 H63) as (FZ & _). apply Bool.negb_true_iff in BR. apply Bool.orb_false_iff in BR as [BR1 _]. apply Z.eqb_neq in BR1. exact (BR1 FZ). }
    assert (F : FFR st1 (upd_meta m (m_set_freed (m_freed (MR st1 m) + bit i)) st1)).
    { apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO1)| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr]. }
    destruct (SINVx_xfer (xpend x0 (Some c)) x0 st1 _ L L (bl_remove c BL) LS LS' P None INV1 INV' eq_refl F HAQ1
               (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i None INV CE1 eq_refl Hs ltac:(intros H63; exfalso; apply N63; rewrite MR1; exact H63) SI)
               ltac:(intros; discriminate)) as (S' & A' & _).
    split; [exact S'| exact A'].
  -
    set (K := fun (st2 : mstate) (mi : mapinfo) => match mi with
          | Some (base, len) => if negb (len =? 0) then SVis (EMunmap (conc st2 base) len) (fun ru : Z => if munmap_answer_ok ru then ret (drop_region (fst base) st2) else bad_answer (ret st1)) else ret st2
          | None => ret st2 end) in FT |- *.
    destruct (ntf_allQ mstate FUEL dec_hdr dec_hdr (dec_hdr_ok mstate) (dec_hdr_ok mstate) (xpend x0 (Some c)) st1 L (bl_remove c BL) LS m bm i K (ret st1)
                INV1 (ex_intro _ ai Hg1) Hi ltac:(cbn; rewrite Ec; reflexivity) eq_refl eq_refl ltac:(unfold FUEL; lia) ltac:(unfold FUEL; lia))
      as (st' & mi & LS' & EQ & _ & [RG SEC] & [F CASE] & POST).
    rewrite EQ in FT |- *.
    set (ex := if m_sizeclass (MR st1 m) =? 63 then Some m else None).
    assert (SX1 : SINVx (xpend x0 (Some c)) st1 (bl_remove c BL) ex).
    { apply (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i ex INV CE1 eq_refl Hs); [| exact SI].
      intros H63. unfold ex. rewrite MR1, H63. reflexivity. }
    assert (EXG : forall st2, FFR st1 st2 -> (forall X2 L2 LS2, INVL X2 st2 L2 (bl_remove c BL) LS2 ->
              (s_groups st2 !! bm = None \/ ((Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))) && okay_to_free st1 m) = false) ->
              forall b m0 ai0, ex = Some m0 -> s_groups st2 !! b = Some (mkGhdr (Some m0) ai0) -> False)).
    { intros st2 F2 X2 L2 LS2 INV2 CASE2 b m0 ai0 Hex Hb. unfold ex in Hex.
      destruct (Z.eqb_spec (m_sizeclass (MR st1 m)) 63) as [H63|]; [| discriminate]. assert (m0 = m) by congruence. subst m0.
      destruct (C63 H63) as (FZ & AZ & LI0 & Hi0 & OK).
      destruct CASE2 as [GONE|CF].
      - pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ Hb) as (m' & Em & MEM & _). cbn in Em. assert (m' = m) by congruence. subst m'.
        destruct (ffr_meta _ _ F2 m) as [G|[Z2 _]]; [| rewrite MEM in Z2; discriminate].
        pose proof (im_hdr _ _ _ IM1 _ _ Hg1) as (m'' & Em'' & MEM1 & _). cbn in Em''. assert (m'' = m) by congruence. subst m''.
        unfold geom in G. rewrite MEM, MEM1 in G. assert (b = bm) by congruence. subst b. rewrite GONE in Hb. discriminate.
      - rewrite FZ, AZ, LI0, Hi0, OK in CF. cbn in CF. discriminate. }
    destruct mi as [[base len]|].
    + destruct POST as (r & Hb0 & Hr & Kr & Elen & Lpos & INV'). cbn [K] in FT |- *.
      replace (negb (len =? 0)) with true in FT |- * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      cbn [ftree] in FT. destruct FT as [PRE FK].
      apply fqtree_vis; [reflexivity| reflexivity| exact PRE| exact I| |  |].
      * intros z Hz. etransitivity; [apply lbytes_event_post_munmap; exact GPOS| exact LB0].
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha in FK |- *.
        cbn [fqtree ftree ret] in FK |- *. destruct FK as [LS'' INV'']. exists LS''. split; [exact INV''|].
        destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 INV' eq_refl F HAQ1 SX1
                   (EXG st' F _ L LS' INV' ltac:(destruct CASE as [G|[? _]]; [left; exact G| discriminate]))) as (S' & A' & _).
        destruct (SINV_drop_orph _ st' L (bl_remove c BL) LS' P (fst base) r INV' Hr Kr S' A') as [S'' A''].
        split; [| exact A'']. exact (SINV_X _ x0 _ _ eq_refl S'') || exact (SINV_X (xorph (xpend (xpend x0 (Some c)) None) (Some (fst base))) x0 _ _ eq_refl S'').
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha. exact I.
    + cbn [K fqtree ftree ret] in FT |- *. destruct FT as [LS'' INV'']. exists LS''. split; [exact INV''|].
      destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 POST eq_refl F HAQ1 SX1
                 (EXG st' F _ L LS' POST ltac:(destruct CASE as [G|(_ & _ & G)]; [left; exact G| right; exact G]))) as (S' & A' & _).
      split; [exact S'| exact A'].
Qed.
End FREEQ.
End LB_WFree.

Module LB_WTry.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Arith MI_Bits
  MallocngInvariant_ListsAndTreesAndMExt.MI_List MallocngInvariant_MGeom.MI_Geom
  MallocngInvariant_ListsAndTreesAndMExt.MI_Ext MI_Ext2 MI_Shadow MallocngStepsAndInvariant_Free.MI_Read
  MallocngInvariant_MGeom.MI_Pres1 MallocngInvariant_MGeom.MI_Pres2 MI_Pres3 MI_Pres4
  MallocngStepsAndInvariant_Free.MI_WFree MI_WFree2 MallocngSteps.MI_WKill MallocngSteps.MI_WNtf MI_WNtf2
  MallocngStepsAndInvariant_AllocMeta.MI_WTry MallocngStepsAndInvariant_AllocMeta.MI_WTry2 LB_Tables LB_Inv LB_Sum
  LB_Bound LB_WNtf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section TRYQ.
Variables (T : Type) (X : extras) (L : mled) (BL : list blk) (sc : Z) (k : mstate -> Z -> M T) (bail : M T).
Hypothesis HP : x_pend X = None.
Hypothesis HF : x_fresh X = None.
Hypothesis Hsc : 0 <= sc < 48.

Lemma fin_okQ st0 st LS m (mask : Z) :
  INVL X st L BL LS -> TA_frame st0 st sc -> FFR st0 st -> active st sc = Some m -> m_avail (MR st m) = mask -> mask <> 0 ->
  exists st1 first LS1, ta_fin st m mask k = k st1 first /\ TA_POST X L BL sc st0 st1 first LS1 /\ FFR st0 st1.
Proof using T X L BL sc k HP HF. ltac2:(PinC.pin_clear [@T; @X; @L; @BL; @sc; @k; @HP; @HF]).
  intros INV TF FF HA AM MNZ. destruct (hd_facts X st L BL LS sc m INV HA) as (_ & Esc & bm & ai & Hbm).
  pose proof (ta_fin_ok X st L BL LS m bm ai INV HP HF Hbm ltac:(rewrite Esc; exact (hd_head X st L BL LS sc m INV HA)) ltac:(rewrite AM; exact MNZ)) as (INV1 & R1 & R2 & R3 & R4).
  rewrite AM in *. unfold ta_fin. eexists _, _, LS. split; [reflexivity|].
  split; [| eapply FFR_trans; [exact FF| apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ _ Hbm))| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr]]].
  split; [eapply taf_trans; [exact TF| apply taf_upd_meta]|].
  right. exists m, bm, ai, (ctz32 (lowbit mask)).
  assert (MRE : forall x, x <> m -> MR (upd_meta m (m_set_avail (mask - lowbit mask)) st) x = MR st x) by (intros; unfold MR; apply get_meta_rec_upd_other; assumption).
  assert (MRm : MR (upd_meta m (m_set_avail (mask - lowbit mask)) st) m = m_set_avail (mask - lowbit mask) (MR st m)) by (unfold MR; apply get_meta_rec_upd_same).
  rewrite MRm. destruct (set_avail_views (mask - lowbit mask) (MR st m)) as (V1 & V2 & V3 & V4). rewrite V1, V2, V3, V4. rewrite Esc in R4 |- *.
  split; [exact R2|]. split; [exact R3|]. split; [reflexivity|]. split; [exact HA|]. split; [exact Hbm|]. split; [exact R1|]. split; [reflexivity|]. split; [exact R4| exact INV1].
Qed.

Theorem try_avail_okQ st LS :
  INVL X st L BL LS ->
  exists st1 first LS1, try_avail sc st k bail = k st1 first /\ TA_POST X L BL sc st st1 first LS1 /\ FFR st st1.
Proof using T X L BL sc k bail HP HF Hsc. ltac2:(PinC.pin_clear [@T; @X; @L; @BL; @sc; @k; @bail; @HP; @HF; @Hsc]).
  intros INV. unfold try_avail.
  destruct (active st sc) as [m|] eqn:HA.
  2:{ eexists _, _, LS. split; [reflexivity|]. split; [split; [apply taf_refl| left; auto]| apply FFR_refl]. }
  fold (MR st m). destruct (Z.eqb_spec (m_avail (MR st m)) 0) as [AZ|ANZ]; cbn [negb].
  2:{ exact (fin_okQ st st LS m _ INV (taf_refl st sc) (FFR_refl st) HA eq_refl ANZ). }
  assert (STEP1 : exists st1 m1 LS1,
    (if m_freed (MR st m) =? 0
     then match active (dequeue (LActive sc) m st) sc with Some m1 => Some (dequeue (LActive sc) m st, m1) | None => None end
     else match m_next (MR st m) with Some m1 => Some (set_active sc (Some m1) st, m1) | None => None end) = Some (st1, m1)
    /\ GOODH X st1 L BL LS1 sc m1 /\ (TA_frame st st1 sc /\ FFR st st1)
    \/ (m_freed (MR st m) = 0 /\ active (dequeue (LActive sc) m st) sc = None /\ exists LS1, INVL X (dequeue (LActive sc) m st) L BL LS1)).
  { pose proof (hd_facts X st L BL LS sc m INV HA) as (_ & _ & bm0 & ai0 & Hbm0).
    pose proof (FFR_dequeue_INV X st L BL LS m bm0 sc INV (ex_intro _ ai0 Hbm0) (hd_in X st L BL LS sc m INV HA)) as FD.
    destruct (Z.eqb_spec (m_freed (MR st m)) 0) as [FZ|FNZ].
    - destruct (dequeue_exhausted_ok X L BL sc HP HF Hsc st LS m INV HA AZ FZ) as (LS1 & rest & INV1 & HL & HA1 & NXT).
      rewrite HA1. destruct rest as [|m1 rest']; cbn.
      + exists st, m, LS. right. split; [exact FZ|]. split; [first [reflexivity| rewrite HA1; reflexivity]| exists LS1; exact INV1].
      + exists (dequeue (LActive sc) m st), m1, LS1. left. split; [reflexivity|]. split; [| split; [apply taf_dequeue| exact FD]].
        destruct (NXT m1 eq_refl) as [A1 F1].
        assert (NE : m1 <> m).
        { intros ->. pose proof (il_nodup _ _ (proj1 (proj2 (proj2 (proj2 INV)))) (LActive sc)) as ND. rewrite HL in ND. apply NoDup_cons in ND as [N _]. apply N. left. }
        pose proof (dequeue_data (LActive sc) m st m1) as D. destruct (data_same _ _ 0 D) as (_ & _ & Ea & Ef & _).
        split; [exact INV1|]. split; [first [reflexivity| rewrite HA1; reflexivity]|]. rewrite Ea, Ef. auto.
    - destruct (hd_next X st L BL LS sc m INV HA) as (mn & Hn & Hin). rewrite Hn.
      destruct (rotate_ok X L BL sc HF st LS m mn (conj INV (conj HA (conj AZ FNZ))) Hn) as [LS1 G1].
      exists (set_active sc (Some mn) st), mn, LS1. left. split; [reflexivity|]. split; [exact G1| split; [apply taf_set_active| apply (FFR_set_head st (LActive sc))]]. }
  destruct STEP1 as (st1 & m1 & LS1 & [(E1 & G1 & [TF1 FF1])|(FZ & HA1 & LS1' & INV1)]).
  2:{ rewrite (proj2 (Z.eqb_eq _ _) FZ), HA1. eexists _, 0, LS1'. split; [reflexivity|]. split; [split; [apply taf_dequeue| left; auto]|].
      pose proof (hd_facts X st L BL LS sc m INV HA) as (_ & _ & bm0 & ai0 & Hbm0).
      exact (FFR_dequeue_INV X st L BL LS m bm0 sc INV (ex_intro _ ai0 Hbm0) (hd_in X st L BL LS sc m INV HA)). }
  rewrite E1. clear E1.
  assert (STEP2 : exists st2 m2 LS2,
    (let mr := get_meta_rec st1 m1 in
     if (m_freed (MR st1 m1) =? mask_upto (m_last_idx mr)) && negb (m_freeable mr =? 0)
     then match m_next mr with Some mn => (set_active sc (Some mn) st1, mn, m_freed (get_meta_rec st1 mn)) | None => (st1, m1, m_freed (MR st1 m1)) end
     else (st1, m1, m_freed (MR st1 m1))) = (st2, m2, m_freed (MR st2 m2))
    /\ GOODH X st2 L BL LS2 sc m2 /\ (TA_frame st st2 sc /\ FFR st st2)).
  { cbn zeta. fold (MR st1 m1). destruct (_ && _).
    - pose proof G1 as (INV1 & HA1 & _). destruct (hd_next X st1 L BL LS1 sc m1 INV1 HA1) as (mn & Hn & _). rewrite Hn.
      destruct (rotate_ok X L BL sc HF st1 LS1 m1 mn G1 Hn) as [LS2 G2].
      exists (set_active sc (Some mn) st1), mn, LS2. split; [reflexivity|]. split; [exact G2| split; [eapply taf_trans; [exact TF1| apply taf_set_active]| eapply FFR_trans; [exact FF1| apply (FFR_set_head st1 (LActive sc))]]].
    - exists st1, m1, LS1. auto. }
  destruct STEP2 as (st2 & m2 & LS2 & E2 & G2 & [TF2 FF2]). cbn zeta in E2. fold (MR st1 m1) in E2 |- *.
  match goal with |- context [let '(p, mask) := ?t in _] => change t with (st2, m2, m_freed (MR st2 m2)) end || rewrite E2.
  cbn iota. fold (MR st2 m2).
  destruct G2 as (INV2 & HA2 & AZ2 & FNZ2).
  destruct (hd_facts X st2 L BL LS2 sc m2 INV2 HA2) as (_ & Esc2 & b2 & ai2 & Hb2).
  pose proof (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV2))))) _ _ _ Hb2) as GO2.
  pose proof (g_masks _ _ _ _ _ _ GO2) as (W1 & W2 & W3 & W4 & W5 & W6). pose proof (g_ai _ _ _ _ _ _ GO2) as AI2. pose proof (g_li _ _ _ _ _ _ GO2) as LI2.
  rewrite (hosts_mem _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ (ex_intro _ ai2 Hb2)). cbn [default].
  assert (GAI : group_active_idx st2 b2 = ai2).
  { unfold group_active_idx, get_group. rewrite Hb2. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 5) with 32. lia. }
  rewrite GAI.
  assert (STEP3 : exists st3 m3 LS3 b3 ai3,
    (if Z.land (m_freed (MR st2 m2)) (mask_upto ai2) =? 0
     then if negb (optr_eqb (m_next (MR st2 m2)) (Some m2))
          then match m_next (MR st2 m2) with Some mn => (set_active sc (Some mn) st2, mn) | None => (st2, m2) end
          else (let cnt := ai2 + 2 in
                let size := size_class (m_sizeclass (MR st2 m2)) * UNIT in
                let span := UNIT + size * cnt in
                let cnt := span_loop 300 cnt span size in
                let cnt := if m_last_idx (MR st2 m2) + 1 <? cnt then m_last_idx (MR st2 m2) + 1 else cnt in
                (set_group_active_idx b2 (cnt - 1) st2, m2))
     else (st2, m2)) = (st3, m3)
    /\ GOODH X st3 L BL LS3 sc m3 /\ (TA_frame st st3 sc /\ FFR st st3)
    /\ s_groups st3 !! b3 = Some (mkGhdr (Some m3) ai3) /\ Z.land (m_freed (MR st3 m3)) (mask_upto ai3) <> 0).
  { destruct (Z.eqb_spec (Z.land (m_freed (MR st2 m2)) (mask_upto ai2)) 0) as [LZ|LNZ].
    -
      pose proof (land_mask_upto_zero_above _ _ W2 (proj1 AI2) LZ) as ABOVE.
      assert (PART : ai2 < m_last_idx (MR st2 m2)).
      { destruct (Z.eq_dec (m_freed (MR st2 m2)) 0) as [|NZ]; [contradiction|].
        destruct (Z.lt_ge_cases ai2 (m_last_idx (MR st2 m2))) as [|GE]; [assumption|]. exfalso. apply NZ.
        apply Z.bits_inj'. intros i Hi. rewrite Z.bits_0. destruct (Z.testbit (m_freed (MR st2 m2)) i) eqn:E; [| reflexivity].
        pose proof (ABOVE i Hi E). pose proof (W4 i Hi E). lia. }
      destruct (hd_next X st2 L BL LS2 sc m2 INV2 HA2) as (mn & Hn & Hin). rewrite Hn.
      destruct (optr_eqb_spec (Some mn) (Some m2)) as [E|NE]; cbn [negb].
      +
        set (cnt0 := span_loop 300 (ai2 + 2) (UNIT + size_class (m_sizeclass (MR st2 m2)) * UNIT * (ai2 + 2)) (size_class (m_sizeclass (MR st2 m2)) * UNIT)).
        set (cnt := if m_last_idx (MR st2 m2) + 1 <? cnt0 then m_last_idx (MR st2 m2) + 1 else cnt0).
        pose proof (span_loop_ge 300 (ai2 + 2) (UNIT + size_class (m_sizeclass (MR st2 m2)) * UNIT * (ai2 + 2)) (size_class (m_sizeclass (MR st2 m2)) * UNIT)) as SL. fold cnt0 in SL.
        assert (CR : ai2 + 1 <= cnt - 1 <= m_last_idx (MR st2 m2)) by (unfold cnt; destruct (Z.ltb_spec (m_last_idx (MR st2 m2) + 1) cnt0); lia).
        unfold set_group_active_idx, get_group. rewrite Hb2. cbn [g_meta].
        replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; change (2 ^ 5) with 32; lia).
        set (st3 := Malloc.set_groups _ st2).
        assert (INV3 : INVL X st3 L BL LS2).
        { apply (INVL_set_ai X st2 L BL LS2 m2 b2 ai2 (cnt - 1) INV2 Hb2); [lia| | intros _; rewrite Esc2; exact (hd_in X st2 L BL LS2 sc m2 INV2 HA2)].
          intros i Hi Hb. unfold tbit in Hb. rewrite AZ2, Z.bits_0 in Hb. discriminate. }
        exists st3, m2, LS2, b2, (cnt - 1). split; [reflexivity|].
        split; [split; [exact INV3| split; [exact HA2| auto]]|].
        split.
        { split; [eapply taf_trans; [exact TF2| constructor; auto; try (intros h _; destruct h; reflexivity)]|].
          eapply FFR_trans; [exact FF2|]. unfold st3. constructor; cbn; auto; try tauto.
          intros bb h' Hbb. destruct (aptr_eq_dec bb b2) as [->|NE]; [rewrite lookup_insert_eq in Hbb; inversion Hbb; subst; eexists; split; [exact Hb2| reflexivity]|].
          rewrite lookup_insert_ne in Hbb by congruence. exists h'. auto. }
        split; [unfold st3; cbn; rewrite lookup_insert_eq; reflexivity|].
        change (MR st3 m2) with (MR st2 m2). intros E0.
        assert (Tb : Z.testbit (Z.land (m_freed (MR st2 m2)) (mask_upto (cnt - 1))) (ai2 + 1) = true).
        { rewrite Z.land_spec, testbit_mask_upto by lia. unfold tbit in W6. rewrite (W6 (ai2 + 1)) by lia. cbn. apply Z.leb_le. lia. }
        rewrite E0, Z.bits_0 in Tb. discriminate.
      +
        destruct (rotate_ok X L BL sc HF st2 LS2 m2 mn (conj INV2 (conj HA2 (conj AZ2 FNZ2))) Hn) as [LS3 G3].
        assert (NEm : mn <> m2) by congruence.
        destruct (il_active _ _ (proj1 (proj2 (proj2 (proj2 INV2)))) sc mn Hin) as (_ & [b3 [ai3 Hb3]] & Esc3).
        pose proof (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV2))))) _ _ _ Hb3) as GO3.
        assert (FULL : ai3 = m_last_idx (MR st2 mn)).
        { pose proof (g_ai _ _ _ _ _ _ GO3) as AI3. destruct (Z.lt_ge_cases ai3 (m_last_idx (MR st2 mn))) as [LT|]; [| lia]. exfalso.
          apply NEm. eapply (ig_onepartial _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV2)))))); [exact Hb3| exact Hb2| exact LT| exact PART| congruence]. }
        exists (set_active sc (Some mn) st2), mn, LS3, b3, ai3. split; [reflexivity|]. split; [exact G3|].
        split; [split; [eapply taf_trans; [exact TF2| apply taf_set_active]| eapply FFR_trans; [exact FF2| apply (FFR_set_head st2 (LActive sc))]]|]. split; [exact Hb3|].
        change (MR (set_active sc (Some mn) st2) mn) with (MR st2 mn).
        pose proof (g_masks _ _ _ _ _ _ GO3) as (V1 & V2 & V3 & V4 & V5 & V6).
        pose proof (g_ai _ _ _ _ _ _ GO3) as AI3.
        rewrite (land_mask_upto_all (m_freed (MR st2 mn)) ai3 V2 ltac:(clear -AI3; lia) ltac:(rewrite FULL; exact V4)).
        destruct G3 as (_ & _ & _ & F3). exact F3.
    - exists st2, m2, LS2, b2, ai2. split; [reflexivity|]. split; [split; [exact INV2| auto]|]. auto. }
  destruct STEP3 as (st3 & m3 & LS3 & b3 & ai3 & E3 & G3 & [TF3 FF3] & Hb3 & ACT).
  match goal with |- context [let '(st4, m4) := ?t in _] => change t with (st3, m3) end || rewrite E3.
  cbn iota. clear E3.
  destruct G3 as (INV3 & HA3 & AZ3 & FNZ3).
  destruct (hd_facts X st3 L BL LS3 sc m3 INV3 HA3) as (_ & Esc3 & _).
  rewrite (activate_group_eq X st3 L BL LS3 m3 b3 ai3 INV3 Hb3 AZ3).
  pose proof (INVL_activate X st3 L BL LS3 m3 b3 ai3 INV3 Hb3 AZ3 ltac:(rewrite Esc3; exact (hd_head X st3 L BL LS3 sc m3 INV3 HA3))) as INV4.
  set (st4 := upd_meta m3 _ st3) in INV4 |- *.
  rewrite (guard_true 40) by (apply Bool.negb_true_iff; apply Z.eqb_neq; exact ACT).
  pose proof (INVL_decay_bounces X st4 L BL LS3 (m_sizeclass (get_meta_rec st4 m3)) INV4) as INV5.
  set (st5 := decay_bounces _ st4) in INV5 |- *.
  assert (MR5 : MR st5 m3 = m_set_avail (Z.land (m_freed (MR st3 m3)) (mask_upto ai3)) (m_set_freed (Z.ldiff (m_freed (MR st3 m3)) (mask_upto ai3)) (MR st3 m3))).
  { transitivity (MR st4 m3); [unfold st5, decay_bounces; destruct (sc_in_seq_range _ && _); reflexivity|]. unfold st4, MR. apply get_meta_rec_upd_same. }
  assert (HA5 : active st5 sc = Some m3) by (unfold st5, decay_bounces; destruct (sc_in_seq_range _ && _); exact HA3).
  destruct (fin_okQ st st5 LS3 m3 (Z.land (m_freed (MR st3 m3)) (mask_upto ai3)) INV5) as (st6 & first & LS6 & E6 & POST).
  - eapply taf_trans; [exact TF3|]. eapply taf_trans; [apply taf_upd_meta| apply taf_decay].
  - eapply FFR_trans; [exact FF3|]. apply (FFR_trans st3 st4 st5).
    + unfold st4. apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV3))))) _ _ _ Hb3))| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr].
    + unfold st5, decay_bounces. destruct (sc_in_seq_range _ && _); [apply FFR_ctx; reflexivity| apply FFR_refl].
  - exact HA5.
  - rewrite MR5. reflexivity.
  - exact ACT.
  - exists st6, first, LS6. split; [exact E6| exact POST].
Qed.
End TRYQ.
End LB_WTry.

Module LB_WSlot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Tables
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Inv
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_Sum
  LB_Kernel
  LB_KCount
  LB_Embed
  LB_Bound
  LB_Count
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.LB_WNtf
  LB_XferF
  LB_Tree
  LB_QM
  LB_WAMeta
  LB_WTry
  LB_Cnt
  LB_AG
  LB_WFree.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition QPOST (P : Z -> Z) (idle : list aptr) (BL : list blk) (st : mstate) : Prop :=
  SG st BL /\ QM (X_as idle) st 0 /\ AQ st BL P.

Lemma QPOST_SINV P idle BL st X : x_idle X = idle -> QPOST P idle BL st -> SINV X st BL /\ AQ st BL P.
Proof. intros E (S & Q & A). split; [| exact A]. apply SINV_split. split; [exact S|]. apply (QM_X (X_as idle)); [rewrite E; reflexivity| exact Q]. Qed.

Lemma SINV_QPOST P idle BL st X : x_idle X = idle -> SINV X st BL -> AQ st BL P -> QPOST P idle BL st.
Proof. intros E S A. apply SINV_split in S as [S Q]. split; [exact S|]. split; [| exact A]. apply (QM_X X); [cbn; symmetry; exact E| exact Q]. Qed.

Record qsame (st st1 : mstate) : Prop := mkQS {
  qs_groups : s_groups st1 = s_groups st;
  qs_slots : s_slots st1 = s_slots st;
  qs_metas : s_metas st1 = s_metas st;
  qs_regions : s_regions st1 = s_regions st;
  qs_amc : c_avail_meta_count (s_ctx st1) = c_avail_meta_count (s_ctx st);
  qs_amas : c_avail_meta_areas (s_ctx st1) = c_avail_meta_areas (s_ctx st);
  qs_shift : c_meta_alloc_shift (s_ctx st1) = c_meta_alloc_shift (s_ctx st) }.

Lemma QPOST_qsame P idle BL st st1 X L LS : INVL X st L BL LS -> qsame st st1 -> QPOST P idle BL st -> QPOST P idle BL st1.
Proof.
  intros INV [EG ES EM ER EC EA EH] (S & Q & A).
  assert (MRx : forall x, MR st1 x = MR st x) by (intros x; unfold MR, get_meta_rec; rewrite EM; reflexivity).
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR st1 x) = geom (MR st x)) by (intros x _; rewrite MRx; reflexivity).
  split; [| split].
  - apply (SG_frame st st1 BL EG ES GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; rewrite ?EM, ?ER, ?EC, ?EH, ?(ncarved_ext st st1 EM), ?(apages_ext st st1 ER EA); auto.
  - apply (AQ_frame st st1 BL P EG GEO); [rewrite (ncarved_ext st st1 EM); exact (aq_carved _ _ _ A)| exact A].
Qed.

Lemma qsame_step_seq st : qsame st (step_seq st).
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); constructor; reflexivity. Qed.
Lemma qsame_account_bounce sc st : qsame st (account_bounce sc st).
Proof. unfold account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; constructor; reflexivity. Qed.
Lemma qsame_trans a b c : qsame a b -> qsame b c -> qsame a c.
Proof. intros [A1 A2 A3 A4 A5 A6 A7] [B1 B2 B3 B4 B5 B6 B7]; constructor; congruence. Qed.

Definition BLF (st0 st1 : mstate) (BL : list blk) : Prop :=
  forall k, In k BL -> slotcls st1 (bslot k) = slotcls st0 (bslot k).
Lemma BLF_refl st BL : BLF st st BL.
Proof. intros k _. reflexivity. Qed.
Lemma BLF_trans a b c BL : BLF a b BL -> BLF b c BL -> BLF a c BL.
Proof. intros H1 H2 k Hk. rewrite (H2 k Hk). exact (H1 k Hk). Qed.
Lemma scl_geo X st st1 L BL LS : INVL X st L BL LS -> s_slots st1 = s_slots st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> forall s, slotcls st1 s = slotcls st s.
Proof.
  intros INV ES GEO s. unfold slotcls, cls. rewrite ES. destruct (s_slots st !! s) as [[m i]|] eqn:E; [| reflexivity].
  pose proof (GEO m (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) _ _ _ E))) as G.
  unfold geom in G. inversion G. reflexivity.
Qed.
Lemma BLF_geo X st st1 L BL LS : INVL X st L BL LS -> s_slots st1 = s_slots st ->
  (forall m, (exists b, hosts st b m) -> geom (MR st1 m) = geom (MR st m)) -> BLF st st1 BL.
Proof. intros INV ES GEO k _. exact (scl_geo X st st1 L BL LS INV ES GEO (bslot k)). Qed.
Lemma BLF_qsame st st1 BL : qsame st st1 -> BLF st st1 BL.
Proof. intros [_ ES EM _ _ _ _] k _. unfold slotcls, cls, MR, get_meta_rec. rewrite ES, EM. reflexivity. Qed.
Lemma BLF_ffr X2 st1 st2 L2 BL LS2 : INVL X2 st2 L2 BL LS2 -> FFR st1 st2 -> BLF st1 st2 BL.
Proof. intros INV F k Hk. exact (x_slotcls X2 st1 st2 L2 BL LS2 INV F k Hk). Qed.
Lemma BLF_old X st0 st1 L BL LS : INVL X st0 L BL LS -> (forall s, s_slots st0 !! s <> None -> slotcls st1 s = slotcls st0 s) -> BLF st0 st1 BL.
Proof.
  intros INV H k Hk. apply H. destruct (is_blocks _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) k Hk) as (x & i & Hs & _). rewrite Hs. discriminate.
Qed.
Lemma BLF_MIS st0 st1 BL c : BLF st0 st1 BL -> MIS st1 BL c = MIS st0 BL c.
Proof. intros H. unfold MIS. apply zcount_ext. intros k Hk. rewrite (H k Hk). reflexivity. Qed.
Lemma BLF_LS st0 st1 BL c : BLF st0 st1 BL -> LS st1 BL c = LS st0 BL c.
Proof. intros H. unfold LS. apply zcount_ext. intros k Hk. rewrite (H k Hk). reflexivity. Qed.
Lemma qsame_upd_ctx st f :
  (forall c, c_avail_meta_count (f c) = c_avail_meta_count c) -> (forall c, c_avail_meta_areas (f c) = c_avail_meta_areas c) ->
  (forall c, c_meta_alloc_shift (f c) = c_meta_alloc_shift c) -> qsame st (upd_ctx f st).
Proof. intros H1 H2 H3. constructor; cbn; auto. Qed.

Lemma free_idle_q idle m st L BL LS P : INVL (X_as (m :: idle)) st L BL LS -> ~ In m idle ->
  QPOST P (m :: idle) BL st -> QPOST P idle BL (fm_st st m).
Proof.
  intros INV NIm (S & Q & A).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof (fi_metas idle m st L BL LS INV) as Hm.
  assert (PUT : put_meta m meta0 st = st) by (apply (fi_put idle m st L BL LS INV)).
  unfold fm_st. rewrite PUT.
  destruct (queue_frame LFree m st) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & FC).
  pose proof (queue_data LFree m st) as DD.
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR (queue_st LFree m st) x) = geom (MR st x)) by (intros x _; apply geom_data; apply DD).
  assert (DOM : forall x, s_metas (queue_st LFree m st) !! x <> None <-> s_metas st !! x <> None).
  { intros x. split; [| apply queue_keys_mono]. intros Hx. destruct (queue_keys LFree m st x Hx) as [H'|[->|[Hh|(a & Hh & Hpv)]]]; [exact H'| rewrite Hm; discriminate| |].
    - apply (listed_present _ _ _ _ _ INV x LFree). exact (head_listed _ _ _ _ _ INV LFree x Hh).
    - apply (listed_present _ _ _ _ _ INV x LFree). exact (prev_listed _ _ _ _ _ INV LFree a x (head_listed _ _ _ _ _ INV LFree a Hh) Hpv). }
  pose proof (ncarved_dom st (queue_st LFree m st) DOM) as NC.
  split; [| split].
  - apply (SG_frame st _ BL F5 F6 GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ IS _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. destruct FC. constructor; rewrite ?F1, ?NC; auto.
    + intros x mr Hx Z0.
      assert (Px : s_metas st !! x <> None) by (apply DOM; rewrite Hx; discriminate).
      destruct (s_metas st !! x) as [mr0|] eqn:E0; [| congruence].
      pose proof (DD x) as Dx. rewrite (MR_of_lookup _ _ _ Hx), (MR_of_lookup _ _ _ E0) in Dx. apply data_of_eq in Dx as (Em & _).
      pose proof (queue_next LFree m st x) as QN. rewrite (MR_of_lookup _ _ _ Hx) in QN.
      destruct (aptr_eq_dec x m) as [->|NE].
      * left. rewrite QN. cbn [get_head]. destruct (c_free_meta_head (ctx st)) as [a|] eqn:HH.
        -- destruct (aptr_eqb_spec m a) as [->|NEa].
           { exfalso. apply (proj2 (im_idle _ _ _ IM a ltac:(left; reflexivity))). exists LFree. exact (head_listed _ _ _ _ _ INV LFree a HH). }
           destruct (optr_eqb _ _); [discriminate|]. rewrite aptr_eqb_refl. discriminate.
        -- rewrite aptr_eqb_refl. discriminate.
      * destruct (Q1 x mr0 E0 ltac:(congruence)) as [N0|I0].
        -- left. rewrite QN. cbn [get_head]. destruct (c_free_meta_head (ctx st)) as [a|].
           ++ destruct (aptr_eqb_spec x a) as [->|NEa].
              ** destruct (optr_eqb _ _); [discriminate|]. destruct (aptr_eqb_spec a m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
              ** destruct (optr_eqb _ _); [discriminate|]. destruct (aptr_eqb_spec x m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
           ++ destruct (aptr_eqb_spec x m); [congruence|]. rewrite (MR_of_lookup _ _ _ E0). exact N0.
        -- destruct I0 as [->|I1]; [congruence| right; exact I1].
    + rewrite (apages_ext st (queue_st LFree m st) F1 cb_amas), cb_amc. exact Q2.
    + rewrite cb_shift. exact Q4.
    + rewrite cb_shift. exact Q6.
  - apply (AQ_frame st _ BL P F5 GEO); [rewrite NC; exact (aq_carved _ _ _ A)| exact A].
Qed.

Lemma BLF_free_idle idle m st L BL LS : INVL (X_as (m :: idle)) st L BL LS -> BLF st (fm_st st m) BL.
Proof.
  intros INV. apply (BLF_geo _ st _ L BL LS INV).
  - unfold fm_st. rewrite (fi_put idle m st L BL LS INV). destruct (queue_frame LFree m st) as (_ & _ & _ & _ & _ & F6 & _). exact F6.
  - intros x _. apply geom_data. unfold fm_st. rewrite (fi_put idle m st L BL LS INV). apply queue_data.
Qed.


Lemma state_bytes_B X st L BL LS P B : INVL X st L BL LS -> x_pend X = None -> x_orph X = None ->
  SINV X st BL -> AQ st BL P -> PHI P + R63 BL <= B + 3 * PGSZ -> gm L + BB L <= B.
Proof.
  intros INV HP HO SI HAQ HB. pose proof (ledger_bound X st L BL LS INV) as L1. pose proof (regions_bound X st L BL LS P INV SI HAQ HP) as R1.
  unfold ORPH in R1. rewrite HO in R1. unfold PGSZ in *. lia.
Qed.

Lemma group_bytes_B X st L BL LS P B : INVL X st L BL LS -> x_pend X = None -> x_orph X = None ->
  SINV X st BL -> AQ st BL P -> PHI P + R63 BL <= B + 3 * PGSZ -> group_bytes st + PGSZ * (5 * NCAP P / 101 + 8) <= B.
Proof.
  intros INV HP HO SI HAQ HB. pose proof (group_bytes_bound X st L BL LS P INV SI HAQ HP) as R1.
  unfold ORPH in R1. rewrite HO in R1. unfold PGSZ in *. lia.
Qed.

Definition AGK (T : Type) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) (idle : list aptr) (sc req : Z) (st0 : mstate) (L0 : mled) (BL : list blk)
  (k : mstate -> optr -> M T) : Prop :=
  forall st2 go L2 LS2, AG_POST idle sc req st0 L0 BL st2 go L2 LS2 -> QPOST P idle BL st2 ->
  (forall c, 0 <= c < sc -> gcnt st2 c <= gcnt st0 c) -> BLF st0 st2 BL -> fqtree B L2 (k st2 go) Post.

Lemma QPOST_new_group_region P idle BL st X L LS a len :
  INVL X st L BL LS -> QPOST P idle BL st -> QPOST P idle BL (fst (new_region RKGroup a len st)).
Proof.
  intros INV (S & Q & A). pose proof (nm_fresh _ _ _ _ _ INV) as FR.
  set (st2 := fst (new_region RKGroup a len st)).
  assert (MRx : forall x, MR st2 x = MR st x) by (intros; reflexivity).
  assert (GEO : forall x, (exists b, hosts st b x) -> geom (MR st2 x) = geom (MR st x)) by (intros; reflexivity).
  assert (RG : s_regions st2 = <[s_next_rid st := mkRegion RKGroup a len]> (s_regions st)) by reflexivity.
  assert (AP : apages st2 = apages st).
  { rewrite !apages_msum, RG, (msum_insert _ _ _ _ FR). unfold apF at 1. cbn [fst snd is_metakind_b r_kind]. rewrite Z.add_0_l.
    apply msum_ext. intros q rq Hq. unfold apF, frontier. cbn. reflexivity. }
  split; [| split].
  - apply (SG_frame st st2 BL eq_refl eq_refl GEO); [| exact S]. intros s x i Hs. exact (proj1 (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV)))))) _ _ _ Hs)).
  - destruct Q as [Q1 Q2 Q3 Q4 Q5 Q6]. constructor; try exact Q1; rewrite ?RG, ?AP; change (ncarved st2) with (ncarved st); change (s_ctx st2) with (s_ctx st); auto.
    + intros q rq Hq K. destruct (N.eq_dec q (s_next_rid st)) as [->|NE]; [rewrite lookup_insert_eq in Hq; inversion Hq; subst; cbn in K; discriminate|].
      rewrite lookup_insert_ne in Hq by congruence. exact (Q3 q rq Hq K).
    + intros q rq Hq K. destruct (N.eq_dec q (s_next_rid st)) as [->|NE]; [rewrite lookup_insert_eq in Hq; inversion Hq; subst; cbn in K; discriminate|].
      rewrite lookup_insert_ne in Hq by congruence. exact (Q4 q rq Hq K).
    + intros q1 q2 r1 r2 H1 H2 K1 K2 NE.
      destruct (N.eq_dec q1 (s_next_rid st)) as [->|NE1]; [rewrite lookup_insert_eq in H1; inversion H1; subst; cbn in K1; discriminate|].
      destruct (N.eq_dec q2 (s_next_rid st)) as [->|NE2]; [rewrite lookup_insert_eq in H2; inversion H2; subst; cbn in K2; discriminate|].
      rewrite lookup_insert_ne in H1 by congruence. rewrite lookup_insert_ne in H2 by congruence. exact (Q5 _ _ _ _ H1 H2 K1 K2 NE).
  - apply (AQ_frame st st2 BL P eq_refl GEO); [change (ncarved st2) with (ncarved st); exact (aq_carved _ _ _ A)| exact A].
Qed.


Section MMAP_BRANCHQ.
Variables (T : Type) (idle : list aptr) (st0 st1 : mstate) (L0 L1 : mled) (BL : list blk) (LS1 : lhead -> list aptr) (P : Z -> Z) (B : Z).
Variables (m : aptr) (sc req cnt needed : Z) (k : mstate -> optr -> M T) (bail : M T) (Post : mled -> T -> Prop).
Hypothesis INV1 : INVL (X_as (m :: idle)) st1 L1 BL LS1.
Hypothesis NIm : ~ In m idle.
Hypothesis TF1 : TF0 st1.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hreq : 0 <= req.
Hypothesis Hfit : req + IB <= UNIT * size_class sc.
Hypothesis HA1 : forall sc', active st1 sc' = active st0 sc'.
Hypothesis HA0 : active st0 sc = None.
Hypothesis HL1 : ld_live L1 = ld_live L0.
Hypothesis HG1 : GP st0 st1.
Hypothesis GRP : grp_ok sc cnt needed = true.
Hypothesis RED : (cnt = 1 /\ needed = round_up_pg (req + IB + UNIT) /\ 28 <= sc) \/ (UNIT * size_class sc * cnt + UNIT <= needed).
Hypothesis QP1 : QPOST P (m :: idle) BL st1.
Hypothesis STD : cnt = cmax sc -> needed = std_len sc /\ std_nested sc = false.
Hypothesis NSTD : cnt <> cmax sc -> gcnt st1 sc < 128.
Hypothesis NUB : needed <= UNIT * size_class sc * cnt + 4111.
Hypothesis GLE1 : forall c, gcnt st1 c = gcnt st0 c.
Hypothesis BF1 : BLF st0 st1 BL.
Hypothesis HBP : PHI P + R63 BL <= B + 3 * PGSZ.
Hypothesis HK : AGK T P B Post idle sc req st0 L0 BL k.
Let st1' := step_seq (account_bounce sc st1).
Let MC := fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c.
Let AI := let ai := (4096 - UNIT) / (UNIT * size_class sc) - 1 in let ai := if cnt - 1 <? ai then cnt - 1 else ai in if ai <? 0 then 0 else ai.

Lemma QP1' : QPOST P (m :: idle) BL st1'.
Proof using idle st1 L1 BL LS1 P m sc INV1 QP1. ltac2:(PinC.pin_clear [@idle; @st1; @L1; @BL; @LS1; @P; @m; @sc; @INV1;
  @QP1; @st1']). apply (QPOST_qsame P (m :: idle) BL st1 st1' _ L1 LS1 INV1); [| exact QP1]. eapply qsame_trans; [apply
  qsame_account_bounce| apply qsame_step_seq]. Qed.

Lemma mmap_final a :
  let st1f := step_seq (account_bounce sc st1) in
  mmap_answer_ok (s_atop st1f) (live_ranges st1f) needed a = true -> is_err a = false ->
  let st2 := fst (new_region RKGroup a needed st1f) in let rid := s_next_rid st1f in
  let stf := agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI in
  let mr' := agG sc (rid, 0) cnt AI (m_set_maplen (Z.shiftr needed 12) meta0) in
  INVL (mkX idle [] None None (Some m)) stf (KInv.set_groups ((a, needed) :: ld_groups L1) L1) BL LS1
  /\ TF0 stf /\ MR stf m = mr' /\ s_groups stf !! (rid, 0) = Some (mkGhdr (Some m) AI)
  /\ (forall sc0, active stf sc0 = active st0 sc0) /\ QPOST P idle BL stf
  /\ s_regions stf = s_regions st2 /\ s_secret st2 = s_secret st1 /\ (forall c, gcnt stf c = (if sc =? c then cnt else 0) + gcnt st1 c)
  /\ BLF st0 stf BL.
Proof using idle st0 st1 L1 BL LS1 P m sc cnt needed INV1 NIm TF1 Hsc HA1 HA0 GRP QP1 STD NSTD NUB BF1.
  ltac2:(PinC.pin_clear [@idle; @st0; @st1; @L1; @BL; @LS1; @P; @m; @sc; @cnt; @needed; @INV1; @NIm; @TF1; @Hsc; @HA1;
  @HA0; @GRP; @QP1; @STD; @NSTD; @NUB; @BF1; @st1'; @AI; @MC]).
  cbn zeta. intros Ha ER.
  destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & SH1 & TK1 & ACT1 & TF1' & RG1 & SS1'). fold st1' in INV1', SH1, TK1, ACT1, TF1', RG1, SS1' |- *.
  pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  set (st2 := fst (new_region RKGroup a needed st1')). set (rid := s_next_rid st1').
  pose proof (INVL_new_group_region (X_as (m :: idle)) st1' L1 BL LS1 a needed INV1' eq_refl Ha ER ltac:(unfold LEN_MAX; lia)) as INV2.
  fold rid st2 in INV2. cbn [xorph X_as x_idle x_zomb x_pend x_fresh] in INV2.
  assert (Hr : s_regions st2 !! rid = Some (mkRegion RKGroup a needed)) by (unfold st2; rewrite ng_lookup; fold rid; rewrite N.eqb_refl; reflexivity).
  assert (NS : s_shadow st2 !! rid = None) by (unfold st2, rid; change (s_shadow (fst (new_region RKGroup a needed st1'))) with (s_shadow st1'); exact (shadow_next_rid_none _ _ _ _ _ INV1')).
  assert (ACT2 : forall sc', active st2 sc' = active st0 sc') by (intros sc'; unfold st2; change (active (fst (new_region RKGroup a needed st1')) sc') with (active st1' sc'); rewrite ACT1; apply HA1).
  assert (EMP : LS1 (LActive sc) = []) by (apply (LS_empty_of _ _ _ _ _ _ INV2); rewrite ACT2; exact HA0).
  assert (TF2' : TF0 st2) by (apply (TF0_ctrl st1'); [reflexivity| reflexivity| exact TF1']).
  pose proof (clamp_ai (UNIT * size_class sc) cnt ltac:(lia)) as HAI. cbn zeta in HAI. fold AI in HAI.
  assert (HAI0 : sc = 0 -> AI = cnt - 1).
  { intros Hsc0. unfold AI. rewrite Hsc0. change (UNIT * size_class 0) with 16. change ((4096 - UNIT) / 16 - 1) with 254.
    replace (cnt - 1 <? 254) with true by (symmetry; apply Z.ltb_lt; lia). replace (cnt - 1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  destruct (ag_top_ok idle st2 (KInv.set_groups ((a, needed) :: ld_groups L1) L1) BL LS1 m rid (mkRegion RKGroup a needed) sc cnt needed AI
              INV2 Hr eq_refl eq_refl NS GRP Hsc HAI HAI0 EMP TF2' NIm) as (INV' & TF' & MR' & GR' & ACT' & HD' & TK').
  change (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) with (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) in *.
  split; [exact INV'|]. split; [exact TF'|]. split; [exact MR'|]. split; [exact GR'|]. split; [intros sc0; rewrite ACT'; apply ACT2|].
  enough (QG : QPOST P idle BL (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI)
              /\ (forall c, gcnt (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) c = (if sc =? c then cnt else 0) + gcnt st1 c)
              /\ BLF st0 (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) BL).
  { destruct QG as (QG1 & QG2 & QG3). split; [exact QG1|]. split; [rewrite agt_regions; reflexivity|]. split; [exact SS1'|]. split; [exact QG2| exact QG3]. }
  pose proof (top_facts rid sc cnt needed AI GRP Hsc) as TFX. cbn zeta in TFX.
  destruct TFX as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & Emr).
  destruct (QPOST_new_group_region P (m :: idle) BL st1' _ L1 LS1 a needed INV1' QP1') as (SG2 & Q2 & A2). fold st2 in SG2, Q2, A2.
  pose proof INV2 as (IR2 & IA2 & IM2 & IL2 & IG2 & IS2 & ISH2).
  assert (FR : s_regions st1' !! rid = None) by (unfold rid; exact (nm_fresh _ _ _ _ _ INV1')).
  assert (HpN : s_groups st2 !! (rid, 0) = None).
  { destruct (s_groups st2 !! (rid, 0)) as [h|] eqn:E; [| reflexivity]. exfalso.
    change (s_groups st2) with (s_groups st1') in E. destruct (ig_region _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1'))))) _ _ E) as (r & Hr' & _). cbn in Hr'. rewrite FR in Hr'. discriminate. }
  assert (HsN : s_slots st2 !! (rid, 0) = None).
  { destruct (s_slots st2 !! (rid, 0)) as [[x i]|] eqn:E; [| reflexivity]. exfalso.
    change (s_slots st2) with (s_slots st1') in E. destruct (is_valid _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV1')))))) _ _ _ E) as ([b [aix Hb]] & _ & Es).
    destruct (ig_region _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1'))))) _ _ Hb) as (r & Hr' & _).
    pose proof (hosts_mem _ _ _ (proj1 (proj2 (proj2 INV1'))) _ _ (ex_intro _ aix Hb)) as MM.
    unfold slot_start', gbase in Es. rewrite MM in Es. cbn in Es. assert (E1 : fst b = rid) by (inversion Es; reflexivity). rewrite E1, FR in Hr'. discriminate. }
  assert (NEEDED : Z.shiftr needed 12 * 4096 = needed) by (rewrite F10; apply round_up_pg_id; exact G2).
  assert (STRIDE : get_stride (agG sc (rid, 0) cnt AI (m_set_maplen (Z.shiftr needed 12) meta0)) = if (cnt - 1 =? 0) then Z.shiftr needed 12 * 4096 - UNIT else UNIT * size_class sc).
  { rewrite Emr. unfold get_stride. cbn -[Z.shiftr Z.mul Z.sub Z.eqb size_class]. replace (Z.shiftr needed 12 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite andb_true_r. reflexivity. }
  pose proof (tab_basic_ok sc Hsc) as (_ & CM & _).
  set (stA := upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) in *.
  assert (LKm : forall x, x <> m -> s_metas stA !! x = s_metas st2 !! x) by (intros x NE; unfold stA; rewrite s_metas_upd_meta, lookup_insert_ne by congruence; reflexivity).
  assert (LKc : c_avail_meta_count (s_ctx stA) = c_avail_meta_count (s_ctx st2) /\ c_avail_meta_areas (s_ctx stA) = c_avail_meta_areas (s_ctx st2)
                /\ c_meta_alloc_shift (s_ctx stA) = c_meta_alloc_shift (s_ctx st2)) by (repeat split; reflexivity).
  assert (HmA : s_metas stA !! m <> None) by (unfold stA; rewrite s_metas_upd_meta, lookup_insert_eq; discriminate).
  assert (HmI : s_metas st2 !! m = Some meta0) by exact (proj1 (im_idle _ _ _ IM2 m ltac:(left; reflexivity))).
  assert (ROOM : gcnt st2 sc <= CAP P sc) by (apply (creation_room _ st2 _ BL LS1 P INV2 SG2 A2 sc Hsc eq_refl); rewrite ACT2; exact HA0).
  assert (NEWG : m_sizeclass (MR (agt stA sc m (rid, 0) cnt AI) m) = sc /\ m_last_idx (MR (agt stA sc m (rid, 0) cnt AI) m) = cnt - 1) by (rewrite MR', Emr; split; reflexivity).
  assert (QGm : m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) <> 0 -> m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots st2 !! (rid, 0) = None).
  { rewrite MR', Emr. cbn [m_maplen]. intros _. split; [| exact HsN]. unfold S_. rewrite NEEDED. lia. }
  assert (QGn : m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) = 0 -> exists g i, s_slots st2 !! (rid, 0) = Some (g, i) /\ m_sizeclass (MR st2 g) <= 23
                /\ (stdg (agt stA sc m (rid, 0) cnt AI) m = true -> m_sizeclass (MR st2 g) = bighost sc)).
  { rewrite MR', Emr. cbn [m_maplen]. intros Z0. exfalso. lia. }
  assert (SDc : stdg (agt stA sc m (rid, 0) cnt AI) m = true -> cnt = cmax sc).
  { unfold stdg, cls, cnt_of. rewrite MR', Emr. cbn -[Z.eqb Z.shiftr Z.mul Z.sub Z.add get_stride cmax S_ size_class agG m_set_maplen meta0].
    intros SD. apply andb_prop in SD as [SD1 _]. apply Z.eqb_eq in SD1. cbn in SD1. clear -SD1. lia. }
  assert (QGs : stdg (agt stA sc m (rid, 0) cnt AI) m = true -> (m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) = 0 <-> std_nested sc = true)
                /\ (m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) <> 0 -> m_maplen (MR (agt stA sc m (rid, 0) cnt AI) m) * 4096 = std_len sc)).
  { intros SD. destruct (STD (SDc SD)) as [EN SNF]. rewrite MR', Emr. cbn [m_maplen].
    split; [rewrite SNF; split; [intros; exfalso; lia| discriminate]| intros _; rewrite NEEDED; exact EN]. }
  assert (MS1 : s_metas st1' = s_metas st1 /\ s_groups st1' = s_groups st1).
  { unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); split; reflexivity. }
  assert (MS12 : s_metas st2 = s_metas st1 /\ s_groups st2 = s_groups st1) by exact MS1.
  assert (G12c : forall c, gcnt st2 c = gcnt st1 c).
  { intros c. destruct MS12 as [MS GS]. apply gcnt_frame; [exact GS|]. intros x _. unfold MR, get_meta_rec. rewrite MS. reflexivity. }
  pose proof (G12c sc) as G12.
  assert (QGsm : stdg (agt stA sc m (rid, 0) cnt AI) m = false -> gcnt st2 sc < 128).
  { intros SD. rewrite G12. apply NSTD. intros EC.
    unfold stdg, cls, cnt_of in SD. rewrite MR', Emr in SD. cbn -[Z.eqb Z.shiftr Z.mul Z.sub Z.add get_stride cmax S_ size_class agG m_set_maplen meta0] in SD.
    rewrite <- Emr, STRIDE in SD. replace (cnt - 1 =? 0) with false in SD by (symmetry; apply Z.eqb_neq; clear -EC CM; lia).
    replace (cnt - 1 + 1 =? cmax sc) with true in SD by (symmetry; apply Z.eqb_eq; clear -EC; lia). unfold S_ in SD. rewrite Z.eqb_refl in SD. discriminate. }
  destruct (agt_quant (xorph (X_as (m :: idle)) (Some rid)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS1 LS1 P sc m (rid, 0) cnt AI
              INV2 INV' eq_refl eq_refl LKm LKc HmA HmI HpN SG2 (QM_X (X_as (m :: idle)) (xorph (X_as (m :: idle)) (Some rid)) st2 0 eq_refl Q2) ltac:(intros x Hx; cbn in Hx |- *; destruct Hx as [Hx|Hx]; [left; symmetry; exact Hx| right; exact Hx]) A2 Hsc ROOM ltac:(lia) NEWG QGm QGn QGs QGsm)
    as (Qa & Qb & Qc).
  split; [split; [exact Qa|]; split; [exact (QM_X (mkX idle [] None None (Some m)) (X_as idle) _ 0 eq_refl Qb)| exact Qc]|].
  split.
  { intros c. rewrite (aq_gcnt (xorph (X_as (m :: idle)) (Some rid)) st2 stA _ BL LS1 sc m (rid, 0) cnt AI INV2 eq_refl LKm HmI HpN NEWG c).
    rewrite <- (G12c c). reflexivity. }
  eapply BLF_trans; [exact BF1|].
  assert (B12 : BLF st1 st2 BL).
  { intros kk _. unfold slotcls, cls, MR, get_meta_rec. rewrite (proj1 MS12). replace (s_slots st2) with (s_slots st1); [reflexivity|].
    unfold st2. change (s_slots (fst (new_region RKGroup a needed st1'))) with (s_slots st1').
    unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); reflexivity. }
  eapply BLF_trans; [exact B12|].
  apply (BLF_old _ st2 _ _ BL LS1 INV2).
  exact (aq_slotcls_old (xorph (X_as (m :: idle)) (Some rid)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS1 LS1 sc m (rid, 0) cnt AI
           INV2 INV' eq_refl LKm HmI HpN NEWG QGm QGn QGs QGsm).
Qed.

Theorem ag_mmap_fq :
  fqtree B L1 (SVis (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) (fun r =>
    if negb (mmap_answer_ok (s_atop st1') (live_ranges st1') needed r) then bad_answer bail
    else if is_err r then free_meta m st1' (fun st2 => k st2 None) bail
    else let '(st2, rid) := new_region RKGroup r needed st1' in
         ag_tail full_lay (upd_ctx MC (upd_meta m (m_set_maplen (Z.shiftr needed 12)) st2)) sc m (rid, 0) cnt AI k)) Post.
Proof using T idle st0 st1 L0 L1 BL LS1 P B m sc req cnt needed k bail Post INV1 NIm TF1 Hsc Hfit HA1 HA0 HL1 HG1 GRP
  RED QP1 STD NSTD NUB GLE1 BF1 HBP HK. ltac2:(PinC.pin_clear [@T; @idle; @st0; @st1; @L0; @L1; @BL; @LS1; @P; @B; @m;
  @sc; @req; @cnt; @needed; @k; @bail; @Post; @INV1; @NIm; @TF1; @Hsc; @Hfit; @HA1; @HA0; @HL1; @HG1; @GRP; @RED; @QP1;
  @STD; @NSTD; @NUB; @GLE1; @BF1; @HBP; @HK; @st1'; @MC; @AI]).
  destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & SH1 & TK1 & ACT1 & TF1' & RG1 & SS1'). fold st1' in INV1', SH1, TK1, ACT1, TF1', RG1, SS1'.
  pose proof (grp_ok_sound sc cnt needed GRP) as G. cbn zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof QP1' as QP. destruct (QPOST_SINV P (m :: idle) BL st1' (X_as (m :: idle)) eq_refl QP) as [SI1' A1'].
  assert (MS1 : s_metas st1' = s_metas st1 /\ s_groups st1' = s_groups st1).
  { unfold st1', step_seq, account_bounce. destruct (sc_in_seq_range sc); [destruct (negb _ && _); [destruct (_ <? 100)|]|]; destruct (c_seq _ =? 255); split; reflexivity. }
  assert (HQB : QB L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) B).
  { intros _. split.
    - rewrite (mmap_len_of_aligned needed) by lia. unfold RMAX. lia.
    - pose proof (aq_pq _ _ _ A1') as [PQ1 PQ2].
      pose proof (ledger_count (X_as (m :: idle)) st1' L1 BL LS1 P INV1' SI1' A1' eq_refl ltac:(lia)) as LC.
      unfold NMAX. unfold zlen in LC. lia. }
  apply fqtree_vis; [reflexivity| reflexivity| | exact HQB| | |].
  - cbn. left. split; [exact (brk_quiet_of _ _ _ (proj1 INV1'))|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; reflexivity|]. unfold LEN_MAX. lia.
  -
    intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [negb] in Ha.
    change (event_post L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L1 else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L1) L1 else KInv.set_groups ((a, needed) :: ld_groups L1) L1 else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L1)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha.
    destruct (is_err a) eqn:ER.
    + exact (state_bytes_B (X_as (m :: idle)) st1' L1 BL LS1 P B INV1' eq_refl eq_refl SI1' A1' HBP).
    + destruct (mmap_final a Ha ER) as (INVf & _ & _ & _ & _ & QPf & _ & _ & _).
      destruct (QPOST_SINV P idle BL _ (mkX idle [] None None (Some m)) eq_refl QPf) as [SIf Af].
      exact (state_bytes_B _ _ _ BL LS1 P B INVf eq_refl eq_refl SIf Af HBP).
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn [negb] in Ha |- *.
    change (event_post L1 (EMmap 0 needed PROT_RW (MAP_PRIVATE + MAP_ANON)) a)
      with (if Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0 then if is_err a then L1 else if PROT_RW =? PROT_NONE then KInv.set_metas ((a, needed, 0) :: ld_metas L1) L1 else KInv.set_groups ((a, needed) :: ld_groups L1) L1 else set_brkph BPLive (set_brkreg (Some (0, 2 * PGSZ)) L1)).
    change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true. change (PROT_RW =? PROT_NONE) with false. cbn iota.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha. rewrite Ha. cbn [negb].
    destruct (is_err a) eqn:ER.
    +
      rewrite free_meta_eq.
      destruct (free_idle_ok idle m st1' L1 BL LS1 INV1' NIm) as (INV2 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
      eapply HK.
      * split; [intros sc' _; rewrite F7, ACT1; apply HA1|]. split; [exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| apply GP_eq; [rewrite F5, RG1; reflexivity|]].
          unfold fm_st. destruct (queue_frame LFree m (put_meta m meta0 st1')) as (_ & _ & _ & _ & _ & _ & _ & Q8 & _). rewrite Q8. cbn. exact SS1'. }
        split; [exact INV2|]. exact (TF0_ctrl st1' _ F1 F2 TF1').
      * exact (free_idle_q idle m st1' L1 BL LS1 P INV1' NIm QP).
      * intros c Hc. rewrite <- GLE1. apply Z.eq_le_incl. apply gcnt_frame; [rewrite F3; exact (proj2 MS1)|].
        intros x _. transitivity (geom (MR st1' x)); [| unfold MR, get_meta_rec; rewrite (proj1 MS1); reflexivity].
        apply geom_data. unfold fm_st. rewrite (fi_put idle m st1' L1 BL LS1 INV1'). apply queue_data.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [| exact (BLF_free_idle idle m st1' L1 BL LS1 INV1')].
        apply BLF_qsame. eapply qsame_trans; [apply qsame_account_bounce| apply qsame_step_seq].
    +
      destruct (new_region RKGroup a needed st1') as [st2 rid] eqn:EN.
      assert (Erid : rid = s_next_rid st1') by (unfold new_region in EN; inversion EN; reflexivity).
      assert (Est2 : st2 = fst (new_region RKGroup a needed st1')) by (rewrite EN; reflexivity).
      destruct (mmap_final a Ha ER) as (INV' & TF' & MR' & GR' & ACT' & QPf & RGf & SSf & GCf & BFf). rewrite <- Est2, <- Erid in *.
      rewrite ag_tail_eq.
      change (upd_ctx MC (upd_meta m (m_set_maplen (Z.shiftr needed 12)) st2)) with (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)).
      pose proof (top_facts rid sc cnt needed AI GRP Hsc) as TFX. cbn zeta in TFX.
      destruct TFX as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & Emr).
      rewrite Emr in MR', F4, F5, F7, F8, F9. rewrite <- MR' in F4, F5, F7, F8, F9.
      eapply HK; [| exact QPf| intros c Hc; rewrite GCf, <- GLE1; destruct (Z.eqb_spec sc c); lia| exact BFf].
      split; [intros sc' _; apply ACT'|]. split; [cbn; exact HL1|].
      split.
      { eapply GP_trans; [exact HG1|]. split.
        - intros q rq Hq Kq. rewrite RGf, Est2. apply (ng_keep _ _ _ _ _ _ _ INV1'). rewrite RG1. exact Hq.
        - transitivity (s_secret st2); [rewrite agt_secret; reflexivity|]. rewrite SSf. reflexivity. }
      exists (rid, 0), AI, (cnt - 1), (Z.shiftr needed 12).
      pose proof (clamp_ai (UNIT * size_class sc) cnt ltac:(lia)) as HAI. cbn zeta in HAI. fold AI in HAI.
      split; [exact GR'|]. split; [exact MR'|]. split; [exact HAI|]. split; [lia|].
      assert (STR : get_stride (MR (agt (upd_meta m (m_set_maplen (Z.shiftr needed 12)) (upd_ctx MC st2)) sc m (rid, 0) cnt AI) m)
                    = if (cnt - 1 =? 0) && negb (Z.shiftr needed 12 =? 0) then Z.shiftr needed 12 * 4096 - UNIT else UNIT * size_class sc).
      { rewrite MR'. unfold get_stride. cbn. reflexivity. }
      assert (NZ : (Z.shiftr needed 12 =? 0) = false) by (apply Z.eqb_neq; lia).
      rewrite NZ in STR. cbn [negb] in STR. rewrite andb_true_r in STR.
      assert (E12 : Z.shiftr needed 12 * 4096 = needed) by (rewrite F10; apply round_up_pg_id; exact G2).
      split; [| split; [| split; [| split; [exact INV'| apply TF0_TF2; exact TF']]]].
      * destruct RED as [(C1 & Nd & S28)|NR].
        -- rewrite STR. replace (cnt - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite E12, Nd.
           pose proof (proj1 (round_up_pg_spec (req + IB + UNIT))). unfold UNIT, IB in *. lia.
        -- rewrite STR. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|C1]; [| lia]. rewrite E12. assert (C1' : cnt = 1) by lia. rewrite C1', Z.mul_1_r in NR. unfold UNIT, IB in *. lia.
      * intros S28. destruct RED as [(C1 & Nd & S28')|NR]; [lia|].
        rewrite STR in F5 |- *. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|]; [| reflexivity].
        destruct F5 as [F5|]; [| lia]. rewrite E12 in F5 |- *. assert (cnt = 1) by lia. subst cnt. lia.
      * intros UNDER. rewrite STR in UNDER. destruct RED as [(C1 & Nd & S28)|NR].
        -- clear - HAI C1. lia.
        -- exfalso. destruct (Z.eqb_spec (cnt - 1) 0) as [C1|]; [| lia]. rewrite E12 in UNDER. assert (cnt = 1) by lia. subst cnt. lia.
  - intros a Ha. cbn [answer_ok] in Ha. change (Z.land (MAP_PRIVATE + MAP_ANON) MAP_FIXED =? 0) with true in Ha. cbn iota in Ha.
    rewrite (mmap_answer_ok_eq _ _ _ (proj1 INV1')) in Ha. rewrite Ha. exact I.
Qed.
End MMAP_BRANCHQ.


Definition REC_OKQ (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T) (sc : Z) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop) : Prop :=
  forall j idle st L BL LS req (k : mstate -> Z -> M T) bail,
  sc < j < 48 ->
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= req -> req + IB <= UNIT * size_class j ->
  QPOST P idle BL st -> zlen idle <= rank j -> PHI P + R63 BL <= B + 3 * PGSZ ->
  (forall st1 idx L1 LS1, SLOT_POST idle j req st L BL st1 idx L1 LS1 -> QPOST P idle BL st1 ->
     (forall c, 0 <= c < j -> gcnt st1 c <= gcnt st c) -> BLF st st1 BL -> fqtree B L1 (k st1 idx) Post) ->
  fqtree B L (rec st j req k bail) Post.

Section NEST_BRANCHQ.
Variables (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T).
Variables (idle : list aptr) (st0 st1 : mstate) (L0 L1 : mled) (BL : list blk) (LS1 : lhead -> list aptr) (P : Z -> Z) (B : Z).
Variables (m : aptr) (sc req cnt : Z) (k : mstate -> optr -> M T) (bail : M T) (Post : mled -> T -> Prop).
Hypothesis REC : REC_OKQ T rec sc P B Post.
Hypothesis INV1 : INVL (X_as (m :: idle)) st1 L1 BL LS1.
Hypothesis NIm : ~ In m idle.
Hypothesis ND : NoDup idle.
Hypothesis TF1 : TF0 st1.
Hypothesis Hsc : 0 <= sc < 48.
Hypothesis Hreq : 0 <= req.
Hypothesis Hfit : req + IB <= UNIT * size_class sc.
Hypothesis HA1 : forall sc', active st1 sc' = active st0 sc'.
Hypothesis HA0 : active st0 sc = None.
Hypothesis HL1 : ld_live L1 = ld_live L0.
Hypothesis HG1 : GP st0 st1.
Hypothesis NEST : nest_ok sc cnt = true.
Hypothesis QP1 : QPOST P (m :: idle) BL st1.
Hypothesis NSTD : cnt <> cmax sc -> gcnt st1 sc < 128.
Hypothesis GLE1 : forall c, gcnt st1 c = gcnt st0 c.
Hypothesis BF1 : BLF st0 st1 BL.
Hypothesis RK : zlen idle + 1 <= rank (size_to_class (UNIT + cnt * (UNIT * size_class sc) - IB)).
Hypothesis HBP : PHI P + R63 BL <= B + 3 * PGSZ.
Hypothesis HK : AGK T P B Post idle sc req st0 L0 BL k.
Let size := UNIT * size_class sc.
Let j := size_to_class (UNIT + cnt * size - IB).

Theorem ag_nest_fq :
  fqtree B L1 (rec st1 j (UNIT + cnt * size - IB) (fun st2 idx =>
     if idx <? 0 then free_meta m st2 (fun st3 => k st3 None) bail
     else match active st2 j with
          | None => SVis (EUndef UBadPtr) (fun _ => bail)
          | Some g => ag_tail full_lay (upd_meta m (m_set_maplen 0) (nest_layout st2 g idx j size cnt)) sc m (slot_of st2 g idx) cnt (cnt - 1) k
          end) bail) Post.
Proof using T rec idle st0 st1 L0 L1 BL LS1 P B m sc req cnt k bail Post REC INV1 NIm ND TF1 Hsc Hfit HA1 HA0 HL1 HG1
  NEST QP1 NSTD GLE1 BF1 RK HBP HK. ltac2:(PinC.pin_clear [@T; @rec; @idle; @st0; @st1; @L0; @L1; @BL; @LS1; @P; @B; @m;
  @sc; @req; @cnt; @k; @bail; @Post; @REC; @INV1; @NIm; @ND; @TF1; @Hsc; @Hfit; @HA1; @HA0; @HL1; @HG1; @NEST; @QP1;
  @NSTD; @GLE1; @BF1; @RK; @HBP; @HK; @size; @j]).
  pose proof (nest_ok_sound sc cnt NEST) as N0. cbn zeta in N0. fold size in N0. fold j in N0. destruct N0 as (N1 & N2 & N3 & N4 & N5 & N6).
  apply (REC j (m :: idle) st1 L1 BL LS1 (UNIT + cnt * size - IB) _ bail ltac:(lia) INV1 TF1).
  - apply NoDup_cons_2; [intros Hin; apply NIm; apply (proj1 (list_elem_of_In _ _)); exact Hin| exact ND].
  - exact N5.
  - lia.
  - exact QP1.
  - rewrite zlen_cons. fold size in RK. fold j in RK. lia.
  - exact HBP.
  - intros st2 idx L2 LS2 (ACT & LIVE & GP2 & RES) QP2 GLE2 BF2.
    destruct RES as [(-> & INV2 & TF2')|(g & bg & aig & Hidx & HAj & Hg & SCg & FIT & STR & INV2 & TF2')].
    +
      change (-1 <? 0) with true. cbn iota. rewrite free_meta_eq.
      destruct (free_idle_ok idle m st2 L2 BL LS2 INV2 NIm) as (INV3 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
      eapply HK.
      * split; [intros sc' Hs; rewrite F7, ACT by lia; apply HA1|]. split; [rewrite LIVE; exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| eapply GP_trans; [exact GP2| apply GP_eq; [exact F5|]]].
          unfold fm_st. destruct (queue_frame LFree m (put_meta m meta0 st2)) as (_ & _ & _ & _ & _ & _ & _ & Q8 & _). rewrite Q8. reflexivity. }
        split; [exact INV3|]. exact (TF0_ctrl st2 _ F1 F2 TF2').
      * exact (free_idle_q idle m st2 L2 BL LS2 P INV2 NIm QP2).
      * intros c Hc. rewrite <- GLE1. etransitivity; [| apply (GLE2 c); lia]. apply Z.eq_le_incl. apply gcnt_frame; [exact F3|].
        intros x _. apply geom_data. unfold fm_st. rewrite (fi_put idle m st2 L2 BL LS2 INV2). apply queue_data.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2| exact (BLF_free_idle idle m st2 L2 BL LS2 INV2)].
    + replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite HAj.
      assert (Hgh : hosts st2 bg g) by (exists aig; exact Hg).
      assert (Ep : slot_of st2 g idx = (fst bg, sstart (MR st2 g) idx)).
      { unfold slot_of. fold (MR st2 g). exact (slot_start'_eq _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ idx Hgh). }
      rewrite Ep. rewrite ag_tail_eq.
      specialize (STR ltac:(lia)).
      assert (EMP : LS2 (LActive sc) = []) by (apply (LS_empty_of _ _ _ _ _ _ INV2); rewrite ACT by lia; rewrite HA1; exact HA0).
      destruct (ag_nested_ok idle st2 L2 BL LS2 m g bg aig idx sc cnt INV2 Hg Hidx SCg STR NEST Hsc EMP TF2' NIm)
        as (INV' & TF' & MR' & GR' & ACT' & HD' & TK').
      pose proof (nst_facts st2 g bg idx sc cnt NEST Hsc) as NF. cbn zeta in NF.
      destruct NF as (_ & _ & _ & _ & _ & _ & _ & Emr & Es).
      fold size in MR', GR', ACT', INV', TF', Emr, Es |- *. fold j in MR', GR', ACT', INV', TF' |- *.
      rewrite Emr in MR'. rewrite Emr in Es.
      set (p := (fst bg, sstart (MR st2 g) idx)) in *.
      set (stA := upd_meta m (m_set_maplen 0) (nest_layout st2 g idx j size cnt)) in *.
      pose proof (strip_nest_layout st2 g idx j size cnt) as SN.
      assert (LKg : s_groups stA = s_groups st2) by (unfold stA; rewrite s_groups_upd_meta || cbn; transitivity (s_groups (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (LKr : s_regions stA = s_regions st2) by (unfold stA; transitivity (s_regions (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (MSn : s_metas (nest_layout st2 g idx j size cnt) = s_metas st2) by (transitivity (s_metas (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (CXn : s_ctx (nest_layout st2 g idx j size cnt) = s_ctx st2) by (transitivity (s_ctx (strip (nest_layout st2 g idx j size cnt))); [reflexivity|]; rewrite SN; reflexivity).
      assert (LKm : forall x, x <> m -> s_metas stA !! x = s_metas st2 !! x) by (intros x NE; unfold stA; rewrite s_metas_upd_meta, lookup_insert_ne by congruence; exact (f_equal (fun t => t !! x) MSn) || (rewrite MSn; reflexivity)).
      assert (LKc : c_avail_meta_count (s_ctx stA) = c_avail_meta_count (s_ctx st2) /\ c_avail_meta_areas (s_ctx stA) = c_avail_meta_areas (s_ctx st2)
                    /\ c_meta_alloc_shift (s_ctx stA) = c_meta_alloc_shift (s_ctx st2)) by (unfold stA; rewrite s_ctx_upd_meta || cbn -[nest_layout]; rewrite CXn; repeat split; reflexivity).
      assert (HmA : s_metas stA !! m <> None) by (unfold stA; rewrite s_metas_upd_meta, lookup_insert_eq; discriminate).
      pose proof INV2 as (IR2 & IA2 & IM2 & IL2 & IG2 & IS2 & ISH2).
      assert (HmI : s_metas st2 !! m = Some meta0) by exact (proj1 (im_idle _ _ _ IM2 m ltac:(left; reflexivity))).
      assert (Ep' : p = slot_start' (MR st2 g) idx) by (unfold p; symmetry; exact (slot_start'_eq _ _ _ IM2 _ _ idx Hgh)).
      assert (HpN : s_groups st2 !! p = None).
      { pose proof (is_part _ _ _ IS2 bg g aig idx Hg Hidx) as P5. cbn zeta in P5. rewrite <- Ep' in P5.
        destruct P5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NDE).
        destruct (s_groups st2 !! p) as [h|] eqn:E; [| reflexivity]. exfalso. apply NDE. split; [rewrite E; discriminate| reflexivity]. }
      assert (HsP : s_slots st2 !! p = Some (g, idx)) by (rewrite Ep'; exact (is_total _ _ _ IS2 bg g idx Hgh Hidx)).
      destruct QP2 as (SG2 & Q2 & A2).
      assert (ROOM : gcnt st2 sc <= CAP P sc) by (apply (creation_room _ st2 _ BL LS2 P INV2 SG2 A2 sc Hsc eq_refl); rewrite ACT by lia; rewrite HA1; exact HA0).
      assert (NEWG : m_sizeclass (MR (agt stA sc m p cnt (cnt - 1)) m) = sc /\ m_last_idx (MR (agt stA sc m p cnt (cnt - 1)) m) = cnt - 1) by (rewrite MR'; split; reflexivity).
      assert (SDc : stdg (agt stA sc m p cnt (cnt - 1)) m = (cnt =? cmax sc)).
      { unfold stdg, cls, cnt_of. rewrite MR'. cbn -[Z.eqb Z.mul Z.sub Z.add get_stride cmax S_ size_class]. rewrite Es. unfold size, S_. rewrite Z.eqb_refl, andb_true_r.
        replace (cnt - 1 + 1) with cnt by lia. reflexivity. }
      assert (BH : cnt = cmax sc -> std_nested sc = true /\ bighost sc = j).
      { intros EC. assert (SN2 : std_nested sc = true).
        { unfold std_nested, std_span, S_. apply Z.leb_le. rewrite <- EC. fold size.
          unfold UNIT, IB, PGSZ in N6 |- *. clear -N6. lia. }
        split; [exact SN2|]. unfold bighost. rewrite SN2. unfold std_span, S_, j. rewrite <- EC. fold size. f_equal. unfold UNIT. lia. }
      assert (QGm : m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) <> 0 -> m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) * 4096 <= cnt * S_ sc + 4111 /\ s_slots st2 !! p = None).
      { rewrite MR'. cbn [m_maplen]. intros Z0. exfalso. exact (Z0 eq_refl). }
      assert (QGn : m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) = 0 -> exists g0 i0, s_slots st2 !! p = Some (g0, i0) /\ m_sizeclass (MR st2 g0) <= 23
                    /\ (stdg (agt stA sc m p cnt (cnt - 1)) m = true -> m_sizeclass (MR st2 g0) = bighost sc)).
      { intros _. exists g, idx. split; [exact HsP|]. rewrite SCg. split; [lia|]. rewrite SDc. intros EC. apply Z.eqb_eq in EC. destruct (BH EC) as [_ E]. symmetry. exact E. }
      assert (QGs : stdg (agt stA sc m p cnt (cnt - 1)) m = true -> (m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) = 0 <-> std_nested sc = true)
                    /\ (m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) <> 0 -> m_maplen (MR (agt stA sc m p cnt (cnt - 1)) m) * 4096 = std_len sc)).
      { rewrite SDc. intros EC. apply Z.eqb_eq in EC. destruct (BH EC) as [SN2 _]. rewrite MR'. cbn [m_maplen]. rewrite SN2. split; [split; intros; reflexivity| intros Z0; exfalso; exact (Z0 eq_refl)]. }
      assert (QGsm : stdg (agt stA sc m p cnt (cnt - 1)) m = false -> gcnt st2 sc < 128).
      { rewrite SDc. intros EC. apply Z.eqb_neq in EC. pose proof (GLE2 sc ltac:(lia)). pose proof (NSTD EC). lia. }
      destruct (agt_quant (xpend (X_as (m :: idle)) (Some p)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS2 LS2 P sc m p cnt (cnt - 1)
                  INV2 INV' LKg LKr LKm LKc HmA HmI HpN SG2 (QM_X (X_as (m :: idle)) (xpend (X_as (m :: idle)) (Some p)) st2 0 eq_refl Q2)
                  ltac:(intros x Hx; cbn in Hx |- *; destruct Hx as [Hx|Hx]; [left; symmetry; exact Hx| right; exact Hx]) A2 Hsc ROOM ltac:(lia) NEWG QGm QGn QGs QGsm)
        as (Qa & Qb & Qc).
      eapply HK.
      * split; [intros sc' Hs; rewrite ACT', ACT by lia; apply HA1|]. split; [rewrite LIVE; exact HL1|].
        split.
        { eapply GP_trans; [exact HG1| eapply GP_trans; [exact GP2| apply GP_eq]].
          - rewrite agt_regions. exact LKr.
          - rewrite agt_secret. change (s_secret (nest_layout st2 g idx j size cnt) = s_secret st2).
            rewrite <- (s_secret_strip (nest_layout st2 g idx j size cnt)), SN. reflexivity. }
        exists p, (cnt - 1), (cnt - 1), 0.
        rewrite Z.sub_diag. split; [exact GR'|]. split; [exact MR'|]. split; [lia|]. split; [lia|].
        rewrite MR', Es. split; [unfold size; lia|]. split; [intros _; reflexivity|]. split; [unfold size; intros; lia|].
        split; [exact INV'| exact TF'].
      * split; [exact Qa|]. split; [exact (QM_X (mkX idle [] None None (Some m)) (X_as idle) _ 0 eq_refl Qb)| exact Qc].
      * intros c Hc. rewrite (aq_gcnt (xpend (X_as (m :: idle)) (Some p)) st2 stA _ BL LS2 sc m p cnt (cnt - 1) INV2 LKg LKm HmI HpN NEWG c).
        replace (sc =? c) with false by (symmetry; apply Z.eqb_neq; lia). rewrite <- GLE1. pose proof (GLE2 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2|].
        apply (BLF_old _ st2 _ _ BL LS2 INV2).
        exact (aq_slotcls_old (xpend (X_as (m :: idle)) (Some p)) (mkX idle [] None None (Some m)) st2 stA _ _ BL LS2 LS2 sc m p cnt (cnt - 1)
                 INV2 INV' LKg LKm HmI HpN NEWG QGm QGn QGs QGsm).
Qed.
End NEST_BRANCHQ.


Lemma ag_cnt1_ge128 sc u0 : 0 <= sc < 48 -> 128 <= u0 -> ag_cnt1 sc u0 = cmax sc.
Proof.
  intros Hsc Hu. unfold ag_cnt1. rewrite (cnt0_of_ge128 sc u0 Hsc Hu). pose proof (tab_basic_ok sc Hsc) as (_ & CM & _).
  replace (cmax sc =? 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma ag_cnt1_nstd sc u0 : 0 <= sc < 48 -> ag_cnt1 sc u0 <> cmax sc -> u0 < 128.
Proof. intros Hsc H. destruct (Z.lt_ge_cases u0 128) as [L|G]; [exact L|]. exfalso. apply H. apply ag_cnt1_ge128; assumption. Qed.

Definition cnt0_range_f (sc : Z) : bool := forallb (fun c => (1 <=? c) && (c <=? 32)) (cnt0_list sc).
Lemma cnt0_range_all : forallb cnt0_range_f classes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cnt0_range sc c : 0 <= sc < 48 -> In c (cnt0_list sc) -> 1 <= c <= 32.
Proof.
  intros Hsc Hc. pose proof (forallb_classes _ cnt0_range_all sc Hsc) as T. unfold cnt0_range_f in T. rewrite forallb_forall in T.
  specialize (T c Hc). apply andb_prop in T as [A B]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
Qed.
Lemma ag_cnt1_range sc u0 : 0 <= sc < 48 -> 1 <= ag_cnt1 sc u0 <= 32.
Proof.
  intros Hsc. unfold ag_cnt1. pose proof (cnt0_range sc _ Hsc (cnt0_in sc u0)) as R.
  destruct (_ && _) eqn:E; [apply andb_prop in E as [E _]; apply Z.eqb_eq in E; lia| exact R].
Qed.

Lemma ag_cnt_facts sc req u0 u1 ns c3 n3 :
  0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc -> u0 <= u1 ->
  PGSZ / 2 < UNIT * size_class sc * ag_cnt1 sc u0 + UNIT ->
  ag_cn3 sc req (ag_cnt2 sc (ag_cnt1 sc u0) u1 ns) u1 ns = (c3, n3) ->
  (c3 = cmax sc -> n3 = std_len sc /\ std_nested sc = false) /\ (c3 <> cmax sc -> u0 < 128) /\ n3 <= UNIT * size_class sc * c3 + 4111.
Proof.
  intros Hsc Hreq Hfit HU HB E. pose proof (tab_basic_ok sc Hsc) as (S16 & CM & _).
  set (c1 := ag_cnt1 sc u0) in *.
  assert (C2 : ag_cnt2 sc c1 u1 ns = c1 \/ (ag_cnt2 sc c1 u1 ns <= 5 /\ u1 < 4 * c1)).
  { unfold ag_cnt2. destruct (Z.ltb_spec u1 (4 * c1)); cbn [andb]; [| left; reflexivity]. destruct ns; cbn; [left; reflexivity|].
    destruct (adj_small sc (UNIT * size_class sc) c1) as [E1|LE]; [left; exact E1| right; split; [exact LE| assumption]]. }
  set (c2 := ag_cnt2 sc c1 u1 ns) in *.
  assert (C1R : c1 = cmax sc \/ u0 < 128) by (destruct (Z.eq_dec c1 (cmax sc)); [left; assumption| right; apply (ag_cnt1_nstd sc u0 Hsc); assumption]).
  assert (C1B : 1 <= c1 <= 32) by (unfold c1; apply ag_cnt1_range; exact Hsc).
  unfold ag_cn3 in E. cbn zeta in E.
  assert (RU : forall x, x <= round_up_pg x <= x + 4095) by (intros x; pose proof (round_up_pg_spec x); lia).
  destruct (negb ns && (c2 <=? 7)) eqn:E7.
  - destruct ((round_up_pg (req + IB + UNIT) <? UNIT * size_class sc + UNIT) || ((4 * PGSZ <=? round_up_pg (req + IB + UNIT)) && (u1 <? 2 * c2))).
    + inversion E; subst c3 n3. split; [intros E1; exfalso; lia|]. split.
      * intros _. apply andb_prop in E7 as [_ E7]. apply Z.leb_le in E7. destruct C2 as [E2|[LE LT]]; [| lia]. destruct C1R as [E1|L]; [| exact L]. exfalso. unfold c2 in E7. lia.
      * pose proof (RU (req + IB + UNIT)). unfold IB, UNIT in *. lia.
    + inversion E; subst c3 n3. apply andb_prop in E7 as [_ E7]. apply Z.leb_le in E7. split; [intros E1; exfalso; lia|]. split.
      * intros _. destruct C2 as [E2|[LE LT]]; [| lia]. destruct C1R as [E1|L]; [| exact L]. exfalso. unfold c2 in E7. lia.
      * pose proof (RU (UNIT * size_class sc * c2 + UNIT)). unfold UNIT in *. lia.
  - inversion E; subst c3 n3. split; [| split].
    + intros E2. assert (E1 : c1 = cmax sc) by (destruct C2 as [E0|[LE LT]]; lia).
      split; [unfold std_len, std_span, S_; rewrite E2; f_equal; lia|].
      unfold std_nested, std_span, S_. apply Z.leb_gt. rewrite <- E1. unfold c1 in HB |- *. lia.
    + intros NE. destruct C2 as [E0|[LE LT]]; [destruct C1R as [E1|L]; [exfalso; apply NE; lia| exact L]| lia].
    + pose proof (RU (UNIT * size_class sc * c2 + UNIT)). unfold UNIT in *. lia.
Qed.

Lemma gcnt_nonneg X st L BL LS c : INVL X st L BL LS -> 0 <= gcnt st c.
Proof.
  intros INV. rewrite gcnt_gmetas. apply zsum_map_nonneg. intros [m b] Hin. cbn. destruct (gfacts X st L BL LS INV m b Hin) as ([? ?] & _).
  destruct (_ =? _); lia.
Qed.


Section AGQ.
Variables (T : Type) (rec : mstate -> Z -> Z -> (mstate -> Z -> M T) -> M T -> M T) (sc : Z) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop).
Hypothesis REC : REC_OKQ T rec sc P B Post.

Theorem alloc_group_fq idle st L BL LS req (k : mstate -> optr -> M T) bail :
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc ->
  active st sc = None -> QPOST P idle BL st -> zlen idle <= rank sc -> PHI P + R63 BL <= B + 3 * PGSZ ->
  AGK T P B Post idle sc req st L BL k ->
  fqtree B L (alloc_group T full_lay rec st sc req k bail) Post.
Proof using T rec sc P B Post REC. ltac2:(PinC.pin_clear [@T; @rec; @sc; @P; @B; @Post; @REC; @ND; @Hsc; @Hreq; @Hfit;
  @RK; @HBP; @HK; @idle; @BL; @bail; @st1; @L1; @LS1; @m; @NIm; @BF1; @HA1; @TF1; @req; @st1'; @k; @GRP; @RED; @STD;
  @NSTD; @NUB; @NEST]).
  intros INV TF ND Hsc Hreq Hfit HA QP RK HBP HK. pose proof QP as (SGst & Qst & Ast). unfold alloc_group.
  destruct (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst _].
  pose proof (rank_range sc) as RR.
  pose proof (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst0 _].
  pose proof (ledger_count (X_as idle) st L BL LS P INV SIst0 Ast eq_refl ltac:(pose proof (aq_pq _ _ _ Ast) as [PQ1 _]; lia)) as LC0.
  pose proof (aq_pq _ _ _ Ast) as [_ PQ2].
  eapply (alloc_meta_fq T BL P B Post _ bail (X_as idle) st L LS INV SGst Ast); [ | | lia| | | exact INV| apply amf_refl| apply lf_refl| | reflexivity| reflexivity].
  -
    intros HFH. pose proof (ncarved_le_groups (X_as idle) st L BL LS INV 0 Qst HFH eq_refl) as NC.
    pose proof (ngroups_le (X_as idle) st L BL LS P INV SGst Ast) as NG0. cbn [x_idle X_as] in NC. unfold NCAP. lia.
  -
    exact (group_bytes_B (X_as idle) st L BL LS P B INV eq_refl eq_refl SIst Ast HBP).
  -
    intros st1 L1 LS1 INV1 AF LF SI1 A1 GC1 GEO1. cbn beta iota. eapply HK.
    + split; [intros sc' _; apply (amf_active _ _ AF)|]. split; [exact (lf_live _ _ LF)|]. split; [exact (GP_amf _ _ AF)|]. split; [exact INV1|].
      exact (TF0_ctrl st st1 (amf_shadow _ _ AF) (amf_tick _ _ AF) TF).
    + exact (SINV_QPOST P idle BL st1 (X_as idle) eq_refl SI1 A1).
    + intros c Hc. rewrite GC1. lia.
    + exact (BLF_geo _ st st1 L BL LS INV (amf_slots _ _ AF) GEO1).
  -
    intros st1 L1 LS1 m INV1 NIm AF LF SI1 A1 NC1 GC1 GEO1. cbn beta iota zeta.
    pose proof (BLF_geo _ st st1 L BL LS INV (amf_slots _ _ AF) GEO1) as BF1. cbn [xidle X_as x_idle x_zomb x_pend x_orph x_fresh] in INV1, NIm, SI1. change (mkX (m :: idle) [] None None None) with (X_as (m :: idle)) in INV1, SI1.
    change (if sc <? 9 then small_cnt_pick sc (usage st1 sc) else halve_big 8 (halve_even 8 (med_cnt (Z.land sc 3)) (usage st1 sc)) (UNIT * size_class sc))
      with (cnt0_of sc (usage st1 sc)).
    change (if (cnt0_of sc (usage st1 sc) =? 1) && (UNIT * size_class sc * cnt0_of sc (usage st1 sc) + UNIT <=? PGSZ / 2) then 2 else cnt0_of sc (usage st1 sc))
      with (ag_cnt1 sc (usage st1 sc)).
    change (lh_nest full_lay) with nest_layout.
    assert (HA1 : forall sc', active st1 sc' = active st sc') by (intros; apply (amf_active _ _ AF)).
    assert (TF1 : TF0 st1) by exact (TF0_ctrl st st1 (amf_shadow _ _ AF) (amf_tick _ _ AF) TF).
    pose proof (SINV_QPOST P (m :: idle) BL st1 (X_as (m :: idle)) eq_refl SI1 A1) as QP1.
    assert (U0 : usage st1 sc = gcnt st1 sc) by exact (ia_usage _ (proj1 (proj2 INV1)) sc Hsc).
    pose proof (ag_arith sc req (usage st1 sc)) as AR.
    set (c1 := ag_cnt1 sc (usage st1 sc)) in *.
    destruct (Z.ltb_spec (PGSZ / 2) (UNIT * size_class sc * c1 + UNIT)) as [HB|HB].
    +
      set (ns := is_bouncing sc st1).
      set (st1' := step_seq (account_bounce sc st1)).
      set (u1 := if Z.even sc && (sc <? 32) then usage st1 sc + usage st1' (sc + 1) else usage st1 sc).
      change (if (u1 <? 4 * c1) && negb ns
              then if (Z.land sc 3 =? 1) && (8 * PGSZ <? UNIT * size_class sc * c1) then 2
                   else if (Z.land sc 3 =? 2) && (4 * PGSZ <? UNIT * size_class sc * c1) then 3
                   else if (Z.land sc 3 =? 0) && (8 * PGSZ <? UNIT * size_class sc * c1) then 3
                   else if (Z.land sc 3 =? 0) && (2 * PGSZ <? UNIT * size_class sc * c1) then 5
                   else c1
              else c1) with (ag_cnt2 sc c1 u1 ns).
      set (c2 := ag_cnt2 sc c1 u1 ns).
      specialize (AR u1 ns).
      assert (HU : usage st1 sc <= u1).
      { unfold u1. destruct (Z.even sc && (sc <? 32)) eqn:E; [| lia].
        apply andb_prop in E as [_ E]. apply Z.ltb_lt in E.
        destruct (st1'_facts idle st1 L1 BL LS1 m sc INV1 TF1) as (INV1' & _). fold st1' in INV1'.
        rewrite (ia_usage _ (proj1 (proj2 INV1')) (sc + 1) ltac:(lia)). pose proof (gcnt_nonneg _ _ _ _ _ (sc + 1) INV1'). lia. }
      assert (GO : forall c3 n3, ag_cn3 sc req c2 u1 ns = (c3, n3) ->
        fqtree B L1 (SVis (EMmap 0 n3 PROT_RW (MAP_PRIVATE + MAP_ANON)) (fun r =>
          if negb (mmap_answer_ok (s_atop st1') (live_ranges st1') n3 r) then bad_answer bail
          else if is_err r then free_meta m st1' (fun st2 => k st2 None) bail
          else let '(st2, rid) := new_region RKGroup r n3 st1' in
               ag_tail full_lay (upd_ctx (fun c => set_mmap_counter (u32 (c_mmap_counter c + 1)) c) (upd_meta m (m_set_maplen (Z.shiftr n3 12)) st2)) sc m (rid, 0) c3
                 (let ai := (4096 - UNIT) / (UNIT * size_class sc) - 1 in let ai := if c3 - 1 <? ai then c3 - 1 else ai in if ai <? 0 then 0 else ai) k)) Post).
      { intros c3 n3 E3. destruct (proj1 (AR c3 n3 Hsc Hreq Hfit) HB E3) as [GRP RED].
        destruct (ag_cnt_facts sc req (usage st1 sc) u1 ns c3 n3 Hsc Hreq Hfit HU HB E3) as (STD & NSTD & NUB).
        apply (ag_mmap_fq T idle st st1 L L1 BL LS1 P B m sc req c3 n3 k bail Post INV1 NIm TF1 Hsc Hfit HA1 HA (lf_live _ _ LF) (GP_amf _ _ AF) GRP RED QP1 STD); [| exact NUB| exact GC1| exact BF1| exact HBP| exact HK].
        intros NE. rewrite <- U0. exact (NSTD NE). }
      unfold ag_cn3 in GO. cbn zeta in GO.
      destruct (negb ns && (c2 <=? 7)).
      * destruct ((round_up_pg (req + IB + UNIT) <? UNIT * size_class sc + UNIT) || ((4 * PGSZ <=? round_up_pg (req + IB + UNIT)) && (u1 <? 2 * c2))).
        -- cbn beta iota. exact (GO _ _ eq_refl).
        -- cbn beta iota. exact (GO _ _ eq_refl).
      * cbn beta iota. exact (GO _ _ eq_refl).
    +
      pose proof (proj2 (AR 0 false 0 0 Hsc Hreq Hfit) HB) as NEST.
      apply (ag_nest_fq T rec idle st st1 L L1 BL LS1 P B m sc req c1 k bail Post REC INV1 NIm ND TF1 Hsc Hfit HA1 HA (lf_live _ _ LF) (GP_amf _ _ AF) NEST QP1); [| exact GC1| exact BF1| | exact HBP| exact HK].
      * intros NE. rewrite <- U0. apply (ag_cnt1_nstd sc); [exact Hsc| exact NE].
      * pose proof (nest_host sc (usage st1 sc) Hsc) as NH. cbn zeta in NH.
        change (bump (UNIT * size_class sc) (cnt0_of sc (usage st1 sc))) with c1 in NH.
        specialize (NH HB).
        pose proof (nest_ok_sound sc c1 NEST) as N0. cbn zeta in N0. destruct N0 as (_ & N2 & _).
        pose proof (rank_host sc (size_to_class (UNIT + c1 * (UNIT * size_class sc) - IB)) ltac:(lia) NH). lia.
  - split; [exact Qst|]. split; [reflexivity|]. split; [reflexivity|]. intros x _. reflexivity.
Qed.
End AGQ.


Section SLOTQ.
Variables (T : Type) (P : Z -> Z) (B : Z) (Post : mled -> T -> Prop).

Theorem alloc_slot_fq (f : nat) : forall sc idle st L BL LS req (k : mstate -> Z -> M T) bail,
  49 - sc <= Z.of_nat f ->
  INVL (X_as idle) st L BL LS -> TF0 st -> NoDup idle -> 0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc ->
  QPOST P idle BL st -> zlen idle <= rank sc -> PHI P + R63 BL <= B + 3 * PGSZ ->
  (forall st1 idx L1 LS1, SLOT_POST idle sc req st L BL st1 idx L1 LS1 -> QPOST P idle BL st1 ->
     (forall c, 0 <= c < sc -> gcnt st1 c <= gcnt st c) -> BLF st st1 BL -> fqtree B L1 (k st1 idx) Post) ->
  fqtree B L (alloc_slot full_lay f st sc req k bail) Post.
Proof using T P B Post. ltac2:(PinC.pin_clear [@T; @P; @B; @Post; @sc; @idle; @BL; @req; @k; @bail; @ND; @Hsc; @Hreq;
  @Hfit; @RK; @HBP; @HK; @st1; @LS1; @TF1; @BF1; @j]).
  induction f as [|f IH]; intros sc idle st L BL LS req k bail Hf INV TF ND Hsc Hreq Hfit QP RK HBP HK.
  { exfalso. cbn in Hf. lia. }
  change (alloc_slot full_lay (S f) st sc req k bail) with
    (try_avail sc st (fun st1 first =>
       if negb (first =? 0) then k st1 (ctz32 first)
       else alloc_group T full_lay (alloc_slot full_lay f) st1 sc req (fun st2 go =>
              match go with
              | None => k st2 (-1)
              | Some g => let st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2 in
                          queue (LActive sc) g st3 (fun st4 => k st4 0) bail
              end) bail) bail).
  destruct (try_avail_okQ T (X_as idle) L BL sc
              (fun st1 first =>
                 if negb (first =? 0) then k st1 (ctz32 first)
                 else alloc_group T full_lay (alloc_slot full_lay f) st1 sc req (fun st2 go =>
                        match go with
                        | None => k st2 (-1)
                        | Some g => let st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2 in
                                    queue (LActive sc) g st3 (fun st4 => k st4 0) bail
                        end) bail) bail eq_refl eq_refl Hsc st LS INV) as (st1 & first & LS1 & E & [TAF RES] & FF).
  rewrite E. cbn beta.
  assert (ACT1 : forall sc', sc' < sc -> active st1 sc' = active st sc').
  { intros sc' Hs. change (active st1 sc') with (get_head st1 (LActive sc')). rewrite (taf_heads _ _ _ TAF) by (intros EQ; inversion EQ; lia). reflexivity. }
  assert (TF1 : TF0 st1) by exact (TF0_ctrl st st1 (taf_shadow _ _ _ TAF) (taf_tick _ _ _ TAF) TF).
  pose proof QP as (SGst & Qst & Ast). destruct (QPOST_SINV P idle BL st (X_as idle) eq_refl QP) as [SIst _].
  assert (XFER : forall X1, x_idle X1 = idle -> INVL X1 st1 L BL LS1 -> QPOST P idle BL st1 /\ (forall c, 0 <= c < 48 -> gcnt st1 c <= gcnt st c) /\ BLF st st1 BL).
  { intros X1 HX INV1.
    destruct (SINVx_xfer (X_as idle) X1 st st1 L L BL LS LS1 P None INV INV1 ltac:(rewrite HX; reflexivity) FF Ast (SINV_SINVx _ _ _ SIst) ltac:(intros; discriminate)) as (SI1 & A1 & GC & _).
    split; [exact (SINV_QPOST P idle BL st1 X1 HX SI1 A1)|]. split; [exact GC| exact (BLF_ffr X1 st st1 L BL LS1 INV1 FF)]. }
  destruct RES as [(-> & HA & INV1)|(g & bg & ai & idx & NZ & POS & Eidx & HA & Hg & Hidx & SC & STR & INV1)].
  -
    change (negb (0 =? 0)) with false. cbn iota.
    destruct (XFER (X_as idle) eq_refl INV1) as (QP1 & GC1 & BF1).
    assert (RECQ : REC_OKQ T (alloc_slot full_lay f) sc P B Post).
    { intros j idle' st' L' BL' LS' req' k' bail' Hj INV' TF' ND' Hreq' Hfit' QP' RK' HBP' HK'.
      apply (IH j idle' st' L' BL' LS' req' k' bail'); try assumption; lia. }
    apply (alloc_group_fq T (alloc_slot full_lay f) sc P B Post RECQ idle st1 L BL LS1 req _ bail INV1 TF1 ND Hsc Hreq Hfit HA QP1 RK HBP).
    intros st2 go L2 LS2 (ACT2 & LIVE2 & GP2 & RES2) QP2 GLE2 BF2. destruct go as [g|].
    + destruct RES2 as (b & ai & last & ml & Hb & Em & Hai & Hl & FIT & STR & UND & INV2 & TF2').
      cbn zeta.
      destruct (slot_finish_ok T idle st2 L2 BL LS2 g b ai last sc ml (fun st4 => k st4 0) bail INV2 Hb Em Hai Hl Hsc
                  ltac:(rewrite ACT2 by lia; exact HA) UND TF2')
        as (LS4 & EQ & INV4 & TF4 & HA4 & ACT4 & G4 & TK4 & SH4 & L4 & SC4 & STR4 & SS4 & RG4 & SE4).
      rewrite EQ.
      set (st3 := upd_meta g (fun r => m_set_avail (m_avail r - 1) r) st2) in *.
      set (st4 := queue_st (LActive sc) g st3) in *.
      assert (F24 : FFR st2 st4).
      { apply (FFR_trans st2 st3 st4).
        - unfold st3. apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV2))))) _ _ _ Hb))| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr].
        - unfold st4. apply FFR_queue_st.
          + unfold st3. rewrite s_metas_upd_meta, lookup_insert_eq. discriminate.
          + unfold st3, MR. rewrite get_meta_rec_upd_same. fold (MR st2 g). rewrite Em. cbn. discriminate.
          + intros a Ha. exfalso. unfold st3 in Ha. rewrite get_head_upd_meta in Ha. cbn in Ha. rewrite ACT2 in Ha by lia. rewrite HA in Ha. discriminate.
          + intros a z Ha. exfalso. unfold st3 in Ha. rewrite get_head_upd_meta in Ha. cbn in Ha. rewrite ACT2 in Ha by lia. rewrite HA in Ha. discriminate. }
      destruct QP2 as (SG2 & Q2 & A2). destruct (QPOST_SINV P idle BL st2 (mkX idle [] None None (Some g)) eq_refl (conj SG2 (conj Q2 A2))) as [SI2 _].
      destruct (SINVx_xfer (mkX idle [] None None (Some g)) _ st2 st4 L2 L2 BL LS2 LS4 P None INV2 INV4 eq_refl F24 A2 (SINV_SINVx _ _ _ SI2) ltac:(intros; discriminate)) as (SI4 & A4 & GC4 & _).
      eapply HK.
      * split; [intros sc' Hs; rewrite ACT4, ACT2 by lia; apply ACT1; exact Hs|]. split; [exact LIVE2|].
        split; [eapply GP_trans; [exact (GP_taf _ _ _ TAF)| eapply GP_trans; [exact GP2| apply GP_eq; [exact RG4| exact SE4]]]|].
        right. exists g, b, ai. rewrite L4, SC4, STR4, G4, SS4.
        split; [lia|]. split; [exact HA4|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact FIT|]. split; [exact STR|].
        split; [exact INV4| exact TF4].
      * exact (SINV_QPOST P idle BL st4 (xpend (X_as idle) (Some (fst b, sstart (MR st2 g) 0))) eq_refl SI4 A4).
      * intros c Hc. pose proof (GC4 c ltac:(lia)). pose proof (GLE2 c Hc). pose proof (GC1 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1|]. eapply BLF_trans; [exact BF2|]. exact (BLF_ffr _ st2 st4 L2 BL LS4 INV4 F24).
    + destruct RES2 as [INV2 TF2']. eapply HK.
      * split; [intros sc' Hs; rewrite ACT2 by lia; apply ACT1; exact Hs|]. split; [exact LIVE2|].
        split; [eapply GP_trans; [exact (GP_taf _ _ _ TAF)| exact GP2]|].
        left. split; [reflexivity|]. split; [exact INV2| exact TF2'].
      * exact QP2.
      * intros c Hc. pose proof (GLE2 c Hc). pose proof (GC1 c ltac:(lia)). lia.
      * eapply BLF_trans; [exact BF1| exact BF2].
  -
    replace (negb (first =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact NZ).
    cbn iota. rewrite Eidx.
    destruct (XFER (xpend (X_as idle) (Some (fst bg, sstart (MR st1 g) idx))) eq_refl INV1) as (QP1 & GC1 & BF1).
    eapply HK.
    + split; [exact ACT1|]. split; [reflexivity|]. split; [exact (GP_taf _ _ _ TAF)|]. right.
      pose proof (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1))))) _ _ _ Hg) as GO.
      pose proof (g_stride _ _ _ _ _ _ GO ltac:(rewrite SC; lia)) as (GS & _ & _). rewrite SC in GS.
      exists g, bg, ai. split; [exact Hidx|]. split; [exact HA|]. split; [exact Hg|]. split; [exact SC|].
      split; [lia|]. split; [intros Hs28; destruct GS; lia|]. split; [exact INV1|]. apply TF0_TF2. exact TF1.
    + exact QP1.
    + intros c Hc. apply GC1. lia.
    + exact BF1.
Qed.
End SLOTQ.
End LB_WSlot.

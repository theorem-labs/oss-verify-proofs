(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_KCount.v, SHA-256
   622094f3543d71a113ee6fa70d2f49f3615e6830181ad75feac98fd570765e8d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WNtf.v, SHA-256
   d47d78b31b70f6eb4df990ad7f99c2224352e9df7f75e9ac0241208203e1273e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_XferF.v, SHA-256
   862007122830b0a0b8db349e71c0b2caf4af6bc2d9ec8b8ac34ebaed51630130 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_QM.v, SHA-256
   41cd938079d5d1ae70eb74cfd84931b6049422b13fba1f15a05ff8eccc711ad0 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Embed.v, SHA-256
   f4c9de0c3e9d19d5a1d56ba5be74637bbf7e90ab5003c843aa1ad43d3be6a40e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Tree.v, SHA-256
   1a2e8a286c8f4aeb1a7c47ee747c181253f60bdf04f5ac58582323bc3eace34a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Cnt.v, SHA-256
   e2877f5c779e3065492f10501e8391c24a96610be0a9f6c082341474969db185 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/KEvP.v, SHA-256
   5024e5b370f2e6337659a0e9f8eeb7331e41123c6c635f426597adece8078512 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelInv.v, SHA-256
   db61152a102391fc01f9eb93b953e720374a0c34ab896b599597b0a795176218; 9 files joined in one, each a module with its old
   name; names of files that are joined now; names follow the joined files; the library's path; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WNtfAnd8More.v, SHA-256
   71628e05aa990d5c40fd992cab311157c345c2255d4237e2366f007e4aea0340; 8 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WNtfAnd7More.v, SHA-256
   641d654272707f0057e2a60b1e14498620e4c4107f509eaff1a977a01f83f434; with the module paths of this target. *)
(* 8 modules, each named after the file that it was; other files name them LB_WNtfAnd7More.<module>: LB_KCount,
   LB_WNtf, LB_XferF, LB_QM, LB_Embed, LB_Tree, LB_Cnt, ModelInv. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Vectors.FinFun
  Strings.String.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.Checks.ExecutableSpecs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode RegsEquivAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree MallocAnd3More Prog KInv KStepAnd2More RSimAnd8More KEv NFKern LB_KernelAndEKPlace MallocCtrl MI_Tree MI_Inv
  MI_KitAnd2More MallocngInvariant_ListsAndTreesAndMExt MallocngInvariant_MGeom MI_WFree2And2More
  MallocngStepsAndInvariant_Free MI_Pres4 MallocngSteps MI_WNtf2 LB_Inv RSimProgAnd5More CRSimAnd7More LB_Bound
  MallocngStepsAndInvariant_AllocMeta MallocngStepsAndInvariant_AllocMeta_facts LB_QM_data MI_CntAnd2More LB_Cnt_data
  ClientAndClientDecide Harness AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general
  MallocngStepsAndInvariant_AllocMeta_general MI_Cnt_general.

Module LB_KCount.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe STree MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog KInv
    KStepAnd2More.KStep
  RSimAnd8More.KLink KEv KStepAnd2More.Relim RSimAnd8More.StepB RSimAnd8More.Gap NFKern LB_KernelAndEKPlace.LB_Kernel.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Definition abovef (e : word * word) : bool := FLOOR <? ghi e.
Definition kcnt (l : list (word * word)) : Z := Z.of_nat (length (List.filter abovef l)).
Definition gabove (g : Z * Z) : bool := FLOOR <? fst g + mmap_len (snd g).
Definition mabove (m : Z * Z * Z) : bool := FLOOR <? fst (fst m) + mmap_len (snd (fst m)).
Definition lcnt (L : mled) : Z :=
  Z.of_nat (length (List.filter gabove (ld_groups L))) + Z.of_nat (length (List.filter mabove (ld_metas L))).

Lemma kcnt_cons e l : kcnt (e :: l) = (if abovef e then 1 else 0) + kcnt l.
Proof. unfold kcnt. cbn. destruct (abovef e); cbn [length]; lia. Qed.

Lemma lcnt_le_len L : lcnt L <= Z.of_nat (length (ld_groups L)) + Z.of_nat (length (ld_metas L)).
Proof. unfold lcnt. pose proof (length_filter_le gabove (ld_groups L)). pose proof (length_filter_le mabove (ld_metas L)). lia. Qed.

Lemma lcnt_set_brkph v L : lcnt (set_brkph v L) = lcnt L. Proof. reflexivity. Qed.
Lemma lcnt_set_brkreg v L : lcnt (set_brkreg v L) = lcnt L. Proof. reflexivity. Qed.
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
   + 0x14000; and the run mmap base, which no step changes (vm_only), is at least mmap_base_min: the window premise of
   the NULL-hint grants (Spec/NFKern) reads it through mmap_top. *)
Definition LNstat (h : VmMaps) : Prop :=
  bv_unsigned (vm_start_brk h) + 2^34 + 8 * PGSZ <= FLOOR
  /\ 2^31 <= vm_limit h
  /\ live_bytes (vm_reserved h) <= 2^30 + 0x14000
  /\ mmap_base_min <= bv_unsigned (vm_mmap_base h).

Definition LN (L : mled) (mo : Model) : Prop :=
  kcnt (vm_maps (m_vmmaps mo)) <= lcnt L
  /\ LNstat (m_vmmaps mo)
  /\ (forall b l, ld_brkreg L = Some (b, l) -> b = bv_unsigned (vm_start_brk (m_vmmaps mo))).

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
  (* KEv brk_model_next_grown needs both break endpoints page-aligned; the two alignment facts, derived as
     Spec/LB_KernelAndEKPlace.LB_Kernel li_brk_grow derives them. *)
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
  pose proof (nstep_munmap_exact a len l0 mo rsp mo' evs A2 ltac:(unfold PGSZ in A3; exact A3) ltac:(lia) ltac:(lia) Hlen1 Hlen2 (kl_wf _ _ _ HK) A5 Hst) as Emaps. (* + kl_wf (LB_Kernel vmwf form) *)
  (* nstep_dec_munmap (Lib/Decode) asks the other entries to be positive and apart from the unmapped one; from kl_wf,
     exactly as Spec/KEv discharges it. *)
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

(* the band count with the vDSO pair's 2 (N_band_le). *)
Lemma band_arith2 : (NMAX + 2 + 1) * (RMAX + 4095) + 2^35 <= CEIL - FLOOR.
Proof. rewrite CEIL_val, FLOOR_val. unfold NMAX, RMAX. cbn. lia. Qed.

(* + 2. At vm_reserved = R0 ++ rx (KLink kl_resv): the
   image part R0 ends below start_brk, so out of the band, but the vDSO pair rx (at most 2 entries) sits under
   min (mmap_base, alloc_top) and can be inside it. LB_Embed takes the 2 into its N (band_arith2). *)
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

Module LB_WNtf.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_WFree2And2More.MI_Ext2 MI_KitAnd2More.MI_Shadow.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_Read.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres2.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_WFree.
Import MI_WFree2And2More.MI_WFree2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WKill.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WNtf.
Import MI_WNtf2 MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition geom (r : meta) : option aptr * Z * Z * Z := (m_mem r, m_sizeclass r, m_last_idx r, m_maplen r).

Lemma geom_stride r r' : geom r' = geom r -> get_stride r' = get_stride r.
Proof. unfold geom, get_stride. intros E. inversion E. rewrite H1, H2, H3. reflexivity. Qed.
Lemma geom_data r r' : data_of r' = data_of r -> geom r' = geom r.
Proof. intros D. apply data_of_eq in D as (E1 & E2 & E3 & E4 & E5 & E6 & E7). unfold geom. congruence. Qed.

Record FFR (st st' : mstate) : Prop := mkFFR {
  ffr_groups : forall b h', s_groups st' !! b = Some h' -> exists h, s_groups st !! b = Some h /\ g_meta h = g_meta h';
  ffr_slots : forall s v, s_slots st' !! s = Some v -> s_slots st !! s = Some v;
  ffr_meta : forall m, geom (MR st' m) = geom (MR st m) \/ (m_mem (MR st' m) = None /\ m_next (MR st' m) <> None);
  ffr_keepq : forall m, m_mem (MR st m) = None -> m_next (MR st m) <> None -> m_mem (MR st' m) = None /\ m_next (MR st' m) <> None;
  ffr_dom : forall m, s_metas st' !! m <> None <-> s_metas st !! m <> None;
  ffr_regions : s_regions st' = s_regions st;
  ffr_areas : s_areas st' = s_areas st;
  ffr_next_rid : s_next_rid st' = s_next_rid st;
  ffr_amc : c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx st);
  ffr_amas : c_avail_meta_areas (s_ctx st') = c_avail_meta_areas (s_ctx st);
  ffr_amac : c_avail_meta_area_count (s_ctx st') = c_avail_meta_area_count (s_ctx st);
  ffr_shift : c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx st);
  ffr_brk : c_brk (s_ctx st') = c_brk (s_ctx st)
}.

Lemma FFR_refl st : FFR st st.
Proof. constructor; auto; try tauto. intros b h' H. exists h'. auto. Qed.

Lemma FFR_trans a b c : FFR a b -> FFR b c -> FFR a c.
Proof.
  intros [G1 S1 M1 K1 D1 R1 A1 N1 C1 C2 C3 C4 C5] [G2 S2 M2 K2 D2 R2 A2 N2 E1 E2 E3 E4 E5]. constructor; try congruence.
  - intros bb h'' H. destruct (G2 _ _ H) as (h' & H' & E'). destruct (G1 _ _ H') as (h & H0 & E0). exists h. split; [exact H0| congruence].
  - intros s v H. apply S1. apply S2. exact H.
  - intros m. destruct (M2 m) as [E|[Z2 N2']].
    + destruct (M1 m) as [E'|[Z1 N1']]; [left; congruence|]. right. apply K2; assumption.
    + right. auto.
  - intros m Z0 N0. destruct (K1 m Z0 N0) as [Z1 N1']. apply K2; assumption.
  - intros m. rewrite D2. apply D1.
Qed.

Lemma FFR_ctx st f :
  (forall c, c_avail_meta_count (f c) = c_avail_meta_count c) -> (forall c, c_avail_meta_areas (f c) = c_avail_meta_areas c) ->
  (forall c, c_avail_meta_area_count (f c) = c_avail_meta_area_count c) -> (forall c, c_meta_alloc_shift (f c) = c_meta_alloc_shift c) ->
  (forall c, c_brk (f c) = c_brk c) ->
  FFR st (upd_ctx f st).
Proof.
  intros H1 H2 H3 H4 H5. constructor; cbn; auto; try tauto. intros b h' H. exists h'. auto.
Qed.

Lemma FFR_record_seq st sc : FFR st (record_seq sc st).
Proof. unfold record_seq. destruct (sc_in_seq_range sc); [apply FFR_ctx; reflexivity| apply FFR_refl]. Qed.
Lemma FFR_step_seq st : FFR st (step_seq st).
Proof. unfold step_seq. destruct (c_seq (ctx st) =? 255); apply FFR_ctx; reflexivity. Qed.
Lemma FFR_set_head st h v : FFR st (set_head h v st).
Proof. destruct h; apply FFR_ctx; reflexivity. Qed.

Lemma FFR_upd_meta st m f : s_metas st !! m <> None ->
  (forall r, geom (f r) = geom r) -> (forall r, m_next r <> None -> m_next (f r) <> None) -> FFR st (upd_meta m f st).
Proof.
  intros Hm Hg Hn. constructor; cbn -[get_meta_rec]; auto; try tauto.
  - intros b h' H. exists h'. auto.
  - intros x. unfold MR. rewrite get_meta_rec_upd. destruct (aptr_eqb_spec x m) as [->|NE]; [left; apply Hg| left; reflexivity].
  - intros x Z0 N0. unfold MR in *. rewrite get_meta_rec_upd. destruct (aptr_eqb_spec x m) as [->|NE]; [| auto].
    split; [pose proof (Hg (get_meta_rec st m)) as E; unfold geom in E; congruence| apply Hn; exact N0].
  - intros x. rewrite lookup_metas_upd. destruct (aptr_eqb_spec x m) as [->|NE]; [| tauto]. split; [auto| intros; discriminate].
Qed.

Lemma FFR_del_group st b : FFR st (del_group b st).
Proof.
  constructor; cbn; auto; try tauto.
  intros bb h' H. rewrite lookup_del_group in H. destruct (aptr_eqb bb b); [discriminate|]. exists h'. auto.
Qed.

Lemma FFR_del_slots st p stride cnt : 0 <= cnt -> 0 < stride -> FFR st (del_slots p stride cnt st).
Proof.
  intros Hc Hs. constructor; cbn -[del_slots s_slots]; rewrite ?s_groups_del_slots, ?s_metas_del_slots, ?s_regions_del_slots, ?s_areas_del_slots, ?s_ctx_del_slots, ?s_next_rid_del_slots; auto; try tauto.
  - intros bb h' H. exists h'. auto.
  - intros s v H. rewrite (lookup_del_slots p stride cnt st s Hc Hs) in H. destruct (_ && _); [discriminate| exact H].
Qed.

Lemma FFR_dequeue st h m : s_metas st !! m <> None -> m_mem (MR st m) <> None -> m_next (MR st m) <> None ->
  (forall n, m_next (MR st m) = Some n -> s_metas st !! n <> None) ->
  (forall p, m_prev (MR st m) = Some p -> s_metas st !! p <> None) ->
  FFR st (dequeue h m st).
Proof.
  intros Hm Hmem Hl Hn Hp. destruct (dequeue_frame h m st) as (R1 & _ & R3 & R4 & R5 & R6 & _ & _ & _ & _ & CB).
  constructor; rewrite ?R1, ?R4, ?R5, ?R6, ?R3; auto; try (destruct CB; congruence).
  - intros b h' H. exists h'. auto.
  - intros x. left. apply geom_data. apply dequeue_data.
  - intros x Z0 N0. pose proof (geom_data _ _ (dequeue_data h m st x)) as G. unfold geom in G.
    split; [congruence|]. rewrite dequeue_next. destruct (aptr_eqb_spec x m) as [->|NE]; [exfalso; apply Hmem; exact Z0|].
    destruct (optr_eqb (m_next (MR st m)) (Some m)); [exact N0|]. destruct (optr_eqb_spec (m_prev (MR st m)) (Some x)) as [E|NE2]; [| exact N0].
    exact Hl.
  - intros x. split; [| apply dequeue_keys_mono]. intros H. apply dequeue_keys in H as [H|[->|[H|H]]]; [exact H| exact Hm| apply Hp; exact H| apply Hn; exact H].
Qed.

Lemma FFR_queue_st st h g : s_metas st !! g <> None -> m_mem (MR st g) <> None ->
  (forall a, get_head st h = Some a -> s_metas st !! a <> None /\ m_next (MR st a) <> None) ->
  (forall a z, get_head st h = Some a -> m_prev (MR st a) = Some z -> s_metas st !! z <> None) ->
  FFR st (queue_st h g st).
Proof.
  intros Hg Hmem Hh Hz. destruct (queue_frame h g st) as (R1 & _ & R3 & R4 & R5 & R6 & _ & _ & _ & _ & CB).
  constructor; rewrite ?R1, ?R4, ?R5, ?R6, ?R3; auto; try (destruct CB; congruence).
  - intros b h' H. exists h'. auto.
  - intros x. left. apply geom_data. apply queue_data.
  - intros x Z0 N0. pose proof (geom_data _ _ (queue_data h g st x)) as G. unfold geom in G.
    split; [congruence|]. rewrite queue_next.
    destruct (get_head st h) as [a|] eqn:Ea.
    + destruct (aptr_eqb_spec x a) as [->|NE].
      * destruct (optr_eqb (m_prev (MR st a)) (Some a)); [discriminate|]. destruct (aptr_eqb a g); [discriminate| exact N0].
      * destruct (optr_eqb (m_prev (MR st a)) (Some x)); [discriminate|]. destruct (aptr_eqb x g); [discriminate| exact N0].
    + destruct (aptr_eqb x g); [discriminate| exact N0].
  - intros x. split; [| apply queue_keys_mono]. intros H. apply queue_keys in H as [H|[->|[H|(a & Ha & Hp)]]]; [exact H| exact Hg| exact (proj1 (Hh _ H))| exact (Hz _ _ Ha Hp)].
Qed.

Lemma FFR_fm_st st g : s_metas st !! g <> None -> m_mem (MR st g) <> None ->
  (forall a, get_head st LFree = Some a -> s_metas st !! a <> None /\ m_next (MR st a) <> None /\ a <> g) ->
  (forall a z, get_head st LFree = Some a -> m_prev (MR st a) = Some z -> s_metas st !! z <> None) ->
  FFR st (fm_st st g).
Proof.
  intros Hg Hmem Hh Hz. unfold fm_st. set (st1 := put_meta g meta0 st).
  destruct (queue_frame LFree g st1) as (R1 & _ & R3 & R4 & R5 & R6 & _ & _ & _ & _ & CB).
  assert (M1 : forall x, MR st1 x = if aptr_eqb x g then meta0 else MR st x) by (intros x; unfold st1, MR; apply get_meta_rec_put).
  assert (H1 : get_head st1 LFree = get_head st LFree) by reflexivity.
  constructor; rewrite ?R1, ?R4, ?R5, ?R6, ?R3; auto; try (destruct CB; cbn in *; congruence).
  - intros b h' H. exists h'. auto.
  - intros x. pose proof (geom_data _ _ (queue_data LFree g st1 x)) as G. rewrite M1 in G.
    destruct (aptr_eqb_spec x g) as [E|NE]; [| left; exact G]. rewrite E in G |- *. rewrite ?aptr_eqb_refl in G.
    right. unfold geom in G. cbn [m_mem meta0] in G. split; [congruence|]. rewrite queue_next, H1.
    destruct (get_head st LFree) as [a|] eqn:Ea.
    + destruct (Hh a eq_refl) as (_ & _ & NE). rewrite (aptr_eqb_neq g a) by congruence.
      destruct (optr_eqb (m_prev (MR st1 a)) (Some g)); [discriminate|]. rewrite aptr_eqb_refl. discriminate.
    + rewrite aptr_eqb_refl. discriminate.
  - intros x Z0 N0. pose proof (geom_data _ _ (queue_data LFree g st1 x)) as G. rewrite M1 in G. unfold geom in G.
    destruct (aptr_eqb_spec x g) as [E|NE]; [rewrite E in Z0; exfalso; exact (Hmem Z0)|].
    split; [congruence|]. rewrite queue_next, H1.
    destruct (get_head st LFree) as [a|] eqn:Ea.
    + rewrite !M1. destruct (Hh a eq_refl) as (_ & Na & NEa). rewrite (aptr_eqb_neq a g) by congruence.
      destruct (aptr_eqb_spec x a) as [->|NEx].
      * destruct (optr_eqb (m_prev (MR st a)) (Some a)); [discriminate|]. exact Na.
      * destruct (optr_eqb (m_prev (MR st a)) (Some x)); [discriminate|]. rewrite (aptr_eqb_neq x g) by congruence. exact N0.
    + rewrite M1, (aptr_eqb_neq x g) by congruence. exact N0.
  - intros x.
    assert (D1 : s_metas st1 !! x <> None <-> s_metas st !! x <> None).
    { unfold st1. rewrite lookup_metas_put. destruct (aptr_eqb_spec x g) as [->|NE]; [split; [auto| intros; discriminate]| tauto]. }
    split.
    + intros H. apply queue_keys in H as [H|[->|[H|(a & Ha & Hp)]]]; [apply D1; exact H| exact Hg| rewrite H1 in H; exact (proj1 (Hh _ H))|].
      rewrite H1 in Ha. rewrite M1 in Hp. destruct (Hh a Ha) as (_ & _ & NEa). rewrite (aptr_eqb_neq a g) in Hp by congruence. exact (Hz _ _ Ha Hp).
    + intros H. apply queue_keys_mono. apply D1. exact H.
Qed.


Lemma FFR_dequeue_INV X st L BL LS g bg sc : INVL X st L BL LS -> hosts st bg g -> In g (LS (LActive sc)) ->
  FFR st (dequeue (LActive sc) g st).
Proof.
  intros INV Hg Hin. pose proof INV as (IR & IA & IM & IL & IG & IS & ISH). destruct Hg as [ai Hg].
  apply FFR_dequeue.
  - exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)).
  - rewrite (hosts_mem _ _ _ IM _ _ (ex_intro _ ai Hg)). discriminate.
  - apply (lists_in_next_some _ _ (old_lists _ _ _ _ _ INV) (LActive sc)). exact Hin.
  - intros n Hn. apply (listed_present _ _ _ _ _ INV n (LActive sc)). exact (next_listed _ _ _ _ _ INV _ _ _ Hin Hn).
  - intros p Hp. apply (listed_present _ _ _ _ _ INV p (LActive sc)). exact (prev_listed _ _ _ _ _ INV _ _ _ Hin Hp).
Qed.

Lemma FFR_queue_INV X st L BL LS g bg h : INVL X st L BL LS -> hosts st bg g -> FFR st (queue_st h g st).
Proof.
  intros INV Hg. pose proof INV as (IR & IA & IM & IL & IG & IS & ISH). destruct Hg as [ai Hg].
  apply FFR_queue_st.
  - exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)).
  - rewrite (hosts_mem _ _ _ IM _ _ (ex_intro _ ai Hg)). discriminate.
  - intros a Ha. pose proof (head_listed _ _ _ _ _ INV h a Ha) as Hin. split; [exact (listed_present _ _ _ _ _ INV a h Hin)| exact (lists_in_next_some _ _ (old_lists _ _ _ _ _ INV) h a Hin)].
  - intros a z Ha Hz. pose proof (head_listed _ _ _ _ _ INV h a Ha) as Hin. apply (listed_present _ _ _ _ _ INV z h). exact (prev_listed _ _ _ _ _ INV _ _ _ Hin Hz).
Qed.

Lemma FFR_fm_st_INV X st L BL LS g : INVL X st L BL LS -> In g (x_zomb X) -> FFR st (fm_st st g).
Proof.
  intros INV Hz. pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  destruct (im_zomb _ _ _ IM g Hz) as (NL & NX & NP & b & Hmem & Hb).
  apply FFR_fm_st.
  - intros E. unfold MR, get_meta_rec in Hmem. rewrite E in Hmem. cbn in Hmem. discriminate.
  - rewrite Hmem. discriminate.
  - intros a Ha. pose proof (head_listed _ _ _ _ _ INV LFree a Ha) as Hin.
    split; [exact (listed_present _ _ _ _ _ INV a LFree Hin)|]. split; [exact (lists_in_next_some _ _ (old_lists _ _ _ _ _ INV) LFree a Hin)|].
    intros ->. apply NL. exists LFree. exact Hin.
  - intros a z Ha Hz'. pose proof (head_listed _ _ _ _ _ INV LFree a Ha) as Hin. apply (listed_present _ _ _ _ _ INV z LFree). exact (prev_listed _ _ _ _ _ INV _ _ _ Hin Hz').
Qed.

Lemma FFR_kill st st1 g p : (exists U, st1 = upd_ctx (fun c => set_usage_map U c) st) -> 0 <= m_last_idx (MR st g) -> 0 < get_stride (MR st g) ->
  FFR st (del_slots p (get_stride (MR st g)) (m_last_idx (MR st g) + 1) (del_group p st1)).
Proof.
  intros [U ->] Hl Hs. eapply FFR_trans; [| apply FFR_del_slots; lia]. eapply FFR_trans; [| apply FFR_del_group]. apply FFR_ctx; reflexivity.
Qed.



Definition NTF_ATQ (T : Type) (f : nat) : Prop :=
  forall (dec1 dec2 : decoder T), DEC_OK T dec1 -> DEC_OK T dec2 ->
  forall X st L BL LS g bg i (k : mstate -> mapinfo -> M T) (bail : M T),
  INVL X st L BL LS -> hosts st bg g -> 0 <= i <= m_last_idx (MR st g) ->
  x_pend X = Some (fst bg, sstart (MR st g) i) -> x_fresh X = None -> x_orph X = None ->
  (1 <= f)%nat -> 49 - m_sizeclass (MR st g) <= Z.of_nat f ->
  exists st' mi LS',
    nontrivial_free dec1 f st g i k bail = k st' mi /\ nontrivial_free dec2 f st g i k bail = k st' mi /\
    (s_regions st' = s_regions st /\ s_secret st' = s_secret st) /\
    (FFR st st' /\
     (s_groups st' !! bg = None
      \/ (mi = None /\ s_groups st' = s_groups st
          /\ ((Z.lor (m_freed (MR st g)) (m_avail (MR st g)) + bit i =? mask_upto (m_last_idx (MR st g))) && okay_to_free st g) = false))) /\
    match mi with
    | None => INVL (xpend X None) st' L BL LS'
    | Some (base, len) =>
        exists r, snd base = 0 /\ s_regions st' !! (fst base) = Some r /\ r_kind r = RKGroup
          /\ len = round_up_pg (r_len r) /\ 0 < len
          /\ INVL (xorph (xpend X None) (Some (fst base))) st' L BL LS'
    end.

Section FG.
Variables (T : Type) (f : nat).
Hypothesis IHf : NTF_ATQ T f.
Variables (dec1 dec2 : decoder T).
Hypothesis D1 : DEC_OK T dec1.
Hypothesis D2 : DEC_OK T dec2.
Variables (idle zomb : list aptr) (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (g bg : aptr) (ai i : Z).
Variables (k : mstate -> mapinfo -> M T) (bail : M T).
Let X := mkX idle zomb (Some (fst bg, sstart (MR st g) i)) None (Some g).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! bg = Some (mkGhdr (Some g) ai).
Hypothesis NL : m_next (MR st g) = None.
Hypothesis Hi : 0 <= i <= m_last_idx (MR st g).
Hypothesis ALL : forall j, 0 <= j <= m_last_idx (MR st g) -> j <> i ->
  tbit (m_avail (MR st g)) j = true \/ tbit (m_freed (MR st g)) j = true.
Hypothesis FUEL : 49 - m_sizeclass (MR st g) <= Z.of_nat (S f).

Theorem free_group_okQ :
  exists st' mi LS', free_group T dec1 (nontrivial_free dec1 f) st g k bail = k st' mi /\
    free_group T dec2 (nontrivial_free dec2 f) st g k bail = k st' mi /\
    (s_regions st' = s_regions st /\ s_secret st' = s_secret st) /\
    (FFR st st' /\ s_groups st' !! bg = None) /\
    match mi with
    | None => INVL (mkX idle zomb None None None) st' L BL LS'
    | Some (base, len) =>
        exists r, snd base = 0 /\ s_regions st' !! (fst base) = Some r /\ r_kind r = RKGroup
          /\ len = round_up_pg (r_len r) /\ 0 < len
          /\ INVL (mkX idle zomb None (Some (fst base)) None) st' L BL LS'
    end.
Proof.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  assert (KSEC : forall U, s_secret (del_slots bg (get_stride (MR st g)) (m_last_idx (MR st g) + 1)
            (del_group bg (upd_ctx (fun c => set_usage_map U c) st))) = s_secret st) by (intros; reflexivity).
  assert (FMSEC : forall s, s_secret (fm_st s g) = s_secret s).
  { intros s0. unfold fm_st. destruct (queue_frame LFree g (put_meta g meta0 s0)) as (_ & _ & _ & _ & _ & _ & _ & Q8 & _). rewrite Q8. reflexivity. }
  assert (Hgh : hosts st bg g) by (exists ai; exact Hg).
  assert (NZ : ~ In g zomb) by (intros Hz; exact (zomb_not_live _ _ _ _ _ INV g Hz (ex_intro _ bg Hgh))).
  assert (NI : ~ In g idle) by (intros Hz; exact (idle_not_live _ _ _ _ _ INV g Hz (ex_intro _ bg Hgh))).
  destruct (fg_st1 X st L BL LS g bg ai INV Hg) as (S1 & U1 & U2). cbn zeta in S1, U1, U2.
  unfold free_group. fold (MR st g).
  set (st1 := if m_sizeclass (MR st g) <? 48 then set_usage (m_sizeclass (MR st g)) (usage st (m_sizeclass (MR st g)) - (m_last_idx (MR st g) + 1)) st else st) in *.
  rewrite (hosts_mem _ _ _ IM _ _ Hgh).
  set (stk := del_slots bg (get_stride (MR st g)) (m_last_idx (MR st g) + 1) (del_group bg st1)).
  pose proof (INVL_kill X st st1 L BL LS g bg ai i INV Hg eq_refl NL eq_refl Hi eq_refl ALL S1 U1 U2) as INVK.
  cbn [x_idle x_zomb X] in INVK. fold stk in INVK.
  pose proof (K_MR st st1 g bg S1 U1 U2) as KMR. fold stk in KMR.
  assert (FK : FFR st stk) by (unfold stk; apply (FFR_kill st st1 g bg S1); [pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)); lia| pose proof (stride_ge _ _ _ IG _ _ Hgh); unfold UNIT in *; lia]).
  assert (GK : s_groups stk !! bg = None) by (unfold stk; rewrite s_groups_del_slots, lookup_del_group, aptr_eqb_refl; reflexivity).
  assert (GONE : forall s2, FFR stk s2 -> s_groups s2 !! bg = None).
  { intros s2 F2. destruct (s_groups s2 !! bg) as [h|] eqn:E; [| reflexivity]. destruct (ffr_groups _ _ F2 _ _ E) as (h0 & H0 & _). rewrite GK in H0. discriminate. }
  assert (GFM : forall s2, s_groups (fm_st s2 g) = s_groups s2).
  { intros s2. unfold fm_st. destruct (queue_frame LFree g (put_meta g meta0 s2)) as (_ & _ & _ & _ & Q5 & _). rewrite Q5. reflexivity. }
  destruct (Z.eqb_spec (m_maplen (MR st g)) 0) as [Hml|Hml]; cbn [negb].
  -
    destruct (dec_hdr_eq X st st1 L BL LS g bg ai i INV Hg Hi S1 U1 U2
                (fun m idx => nontrivial_free dec1 f stk m idx (fun st3 mi => free_meta g st3 (fun st4 => k st4 mi) bail) bail) bail Hml)
      as (pm & ip & bpm & EQ & Hs' & Hpm' & Hf & Hip & Ep & Hsc).
    fold stk in EQ, Hs', Hpm'.
    assert (DQ : decodes T stk bg pm ip).
    { split; [exact Hs'|]. intros k' bail'.
      destruct (dec_hdr_eq X st st1 L BL LS g bg ai i INV Hg Hi S1 U1 U2 k' bail' Hml) as (pm' & ip' & bpm' & EQ' & Hs'' & _).
      fold stk in EQ', Hs''. rewrite Hs' in Hs''. inversion Hs''. subst. exact EQ'. }
    rewrite (D1 stk bg pm ip _ bail DQ), (D2 stk bg pm ip _ bail DQ).
    destruct (IHf dec1 dec2 D1 D2 (mkX idle (g :: zomb) (Some bg) None None) stk L BL LS pm bpm ip
                  (fun st3 mi => free_meta g st3 (fun st4 => k st4 mi) bail) bail INVK Hpm')
      as (st3 & mi & LS3 & EQ3 & EQ3b & REG3 & [FFR3 _] & POST3).
    + rewrite KMR. exact Hip.
    + cbn. rewrite KMR, Ep. reflexivity.
    + reflexivity.
    + reflexivity.
    + lia.
    + rewrite KMR. lia.
    + rewrite EQ3, EQ3b. rewrite !free_meta_eq. exists (fm_st st3 g), mi.
      destruct mi as [[base len]|].
      * destruct POST3 as (r & B0 & Hr & Hk & Hlen & Hpos & INV3). cbn in INV3.
        destruct (INVL_free_zombie idle zomb None (Some (fst base)) st3 L BL LS3 g INV3 NZ NI) as [LS4 INV4].
        exists LS4. split; [reflexivity|]. split; [reflexivity|]. rewrite regions_fm_st, FMSEC.
        split; [destruct REG3 as [R3a R3b]; rewrite R3a, R3b; split; [exact (K_regions st st1 g bg S1 U1 U2)| destruct S1 as [U ->]; apply KSEC]|].
        split; [split; [eapply FFR_trans; [exact FK|]; eapply FFR_trans; [exact FFR3|]; apply (FFR_fm_st_INV _ _ _ _ _ _ INV3); left; reflexivity| rewrite GFM; apply GONE; exact FFR3]|].
        exists r.
        split; [exact B0|]. split; [exact Hr|]. split; [exact Hk|]. split; [exact Hlen|]. split; [exact Hpos| exact INV4].
      * cbn in POST3. destruct (INVL_free_zombie idle zomb None None st3 L BL LS3 g POST3 NZ NI) as [LS4 INV4].
        exists LS4. split; [reflexivity|]. split; [reflexivity|]. rewrite regions_fm_st, FMSEC.
        split; [destruct REG3 as [R3a R3b]; rewrite R3a, R3b; split; [exact (K_regions st st1 g bg S1 U1 U2)| destruct S1 as [U ->]; apply KSEC]|].
        split; [split; [eapply FFR_trans; [exact FK|]; eapply FFR_trans; [exact FFR3|]; apply (FFR_fm_st_INV _ _ _ _ _ _ POST3); left; reflexivity| rewrite GFM; apply GONE; exact FFR3]| exact INV4].
  -
    rewrite !free_meta_eq.
    destruct (kill_top X st st1 L BL LS g bg ai INV Hg S1 U1 U2 Hml) as (r & B0 & Hr & Hk & Hlen & Hpos).
    fold stk in Hr.
    assert (INV2 : INVL (mkX idle (g :: zomb) None (Some (fst bg)) None) (record_seq (m_sizeclass (MR st g)) (step_seq stk)) L BL LS).
    { apply INVL_record_seq. apply INVL_step_seq. unfold stk. cbn [negb] in INVK. exact INVK. }
    destruct (INVL_free_zombie idle zomb None (Some (fst bg)) _ L BL LS g INV2 NZ NI) as [LS4 INV4].
    assert (RS : forall sc s, s_regions (record_seq sc (step_seq s)) = s_regions s).
    { intros sc s. unfold record_seq, step_seq. destruct (sc_in_seq_range sc); destruct (c_seq (ctx s) =? 255); reflexivity. }
    assert (RSS : forall sc s, s_secret (record_seq sc (step_seq s)) = s_secret s).
    { intros sc s. unfold record_seq, step_seq. destruct (sc_in_seq_range sc); destruct (c_seq (ctx s) =? 255); reflexivity. }
    eexists _, _, LS4. split; [reflexivity|]. split; [reflexivity|]. rewrite regions_fm_st, RS, FMSEC, RSS.
    split; [split; [exact (K_regions st st1 g bg S1 U1 U2)| destruct S1 as [U ->]; apply KSEC]|].
    assert (FRS : FFR stk (record_seq (m_sizeclass (MR st g)) (step_seq stk))) by (eapply FFR_trans; [apply FFR_step_seq| apply FFR_record_seq]).
    split; [split; [eapply FFR_trans; [exact FK|]; eapply FFR_trans; [exact FRS|]; apply (FFR_fm_st_INV _ _ _ _ _ _ INV2); left; reflexivity| rewrite GFM; apply GONE; exact FRS]|].
    cbn. exists r. cbn.
    split; [exact B0|]. split; [exact Hr|]. split; [exact Hk|]. split; [exact Hlen|]. split; [exact Hpos| exact INV4].
Qed.
End FG.


Lemma ntf_unfold {T} dec f st g i (k : mstate -> mapinfo -> M T) bail :
  nontrivial_free dec (S f) st g i k bail =
    (if (Z.lor (m_freed (MR st g)) (m_avail (MR st g)) + bit i =? mask_upto (m_last_idx (MR st g))) && okay_to_free st g then
      match m_next (MR st g) with
      | Some _ =>
        guard 50 (m_sizeclass (MR st g) <? 48) (
          match optr_eqb (active st (m_sizeclass (MR st g))) (Some g), active (dequeue (LActive (m_sizeclass (MR st g))) g st) (m_sizeclass (MR st g)) with
          | true, Some a => activate_group a (dequeue (LActive (m_sizeclass (MR st g))) g st)
                              (fun st2 _ => free_group T dec (nontrivial_free dec f) st2 g k bail) bail
          | _, _ => free_group T dec (nontrivial_free dec f) (dequeue (LActive (m_sizeclass (MR st g))) g st) g k bail
          end) bail
      | None => free_group T dec (nontrivial_free dec f) st g k bail
      end
    else if Z.lor (m_freed (MR st g)) (m_avail (MR st g)) =? 0 then
      guard 51 (m_sizeclass (MR st g) <? 48) (
        if negb (optr_eqb (active st (m_sizeclass (MR st g))) (Some g))
        then queue (LActive (m_sizeclass (MR st g))) g st (fun st' => k (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) (bit i)) r) st') None) bail
        else k (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) (bit i)) r) st) None) bail
    else
      k (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) (bit i)) r) st) None).
Proof. reflexivity. Qed.

Lemma data_same r r' i : data_of r' = data_of r ->
  sstart r' i = sstart r i /\ m_last_idx r' = m_last_idx r /\ m_avail r' = m_avail r /\ m_freed r' = m_freed r
  /\ m_sizeclass r' = m_sizeclass r /\ m_maplen r' = m_maplen r /\ m_mem r' = m_mem r.
Proof.
  intros D. pose proof (proj1 (data_of_eq r' r) D) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  unfold sstart, gbase. rewrite (get_stride_data _ _ D), E1. repeat split; auto.
Qed.

Lemma head_of_eq_app (l1 l2 : list aptr) g : NoDup (l1 ++ g :: l2) -> head_of (l1 ++ g :: l2) = Some g -> l1 = [].
Proof.
  intros ND H. destruct l1 as [|a l1']; [reflexivity|]. cbn in H. inversion H. subst a. exfalso.
  cbn in ND. apply NoDup_cons in ND as [N _]. apply N. apply elem_of_list_In || apply list_elem_of_In. apply in_app_iff. right. left. reflexivity.
Qed.

Theorem ntf_allQ T : forall f, NTF_ATQ T f.
Proof.
  induction f as [|f IH]; intros dec1 dec2 D1 D2 X st L BL LS g bg i k bail INV Hgh Hi HP HF HO F1 F2; [lia|].
  destruct X as [idle zomb pend orph fresh]. cbn in HP, HF, HO. subst pend orph fresh.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  pose proof Hgh as [ai Hg].
  pose proof (ig_ok _ _ _ IG _ _ _ Hg) as GO. pose proof (g_masks _ _ _ _ _ _ GO) as (M1 & M2 & M3 & M4 & M5 & M6).
  pose proof (g_li _ _ _ _ _ _ GO) as LI. pose proof (g_ai _ _ _ _ _ _ GO) as AI.
  pose proof (is_part _ _ _ IS _ _ _ i Hg Hi) as Pi. cbn zeta in Pi. rewrite (slot_start'_eq _ _ _ IM _ _ _ Hgh) in Pi. cbn [x_pend] in Pi.
  assert (NA : tbit (m_avail (MR st g)) i = false) by (destruct (tbit (m_avail (MR st g)) i) eqn:E; [exfalso; unfold one5 in Pi; tauto| reflexivity]).
  assert (NB : tbit (m_freed (MR st g)) i = false) by (destruct (tbit (m_freed (MR st g)) i) eqn:E; [exfalso; unfold one5 in Pi; tauto| reflexivity]).
  clear Pi.
  rewrite !ntf_unfold.
  set (mask := Z.lor (m_freed (MR st g)) (m_avail (MR st g))).
  assert (MN : 0 <= mask) by (apply Z.lor_nonneg; auto).
  assert (MI : Z.testbit mask i = false) by (unfold mask; rewrite Z.lor_spec; unfold tbit in NA, NB; rewrite NA, NB; reflexivity).
  assert (MADD : mask + bit i = Z.lor mask (bit i)) by (rewrite bit_eq; apply add_bit_lor; auto; lia).
  assert (NU : okay_to_free st g = false -> m_sizeclass (MR st g) < 48 -> UNIT * size_class (m_sizeclass (MR st g)) <= get_stride (MR st g)).
  { intros OK Hsc. unfold okay_to_free in OK. fold (MR st g) in OK. rewrite (g_freeable _ _ _ _ _ _ GO) in OK. cbn [Z.eqb] in OK.
    destruct (Z.ltb_spec (get_stride (MR st g)) (UNIT * size_class (m_sizeclass (MR st g)))); [| lia].
    rewrite Bool.orb_true_r in OK. discriminate. }
  destruct ((mask + bit i =? mask_upto (m_last_idx (MR st g))) && okay_to_free st g) eqn:C1.
  -
    apply Bool.andb_true_iff in C1 as [CM COK]. apply Z.eqb_eq in CM.
    assert (ALL : forall j, 0 <= j <= m_last_idx (MR st g) -> j <> i -> tbit (m_avail (MR st g)) j = true \/ tbit (m_freed (MR st g)) j = true).
    { intros j Hj NE. assert (T1 : Z.testbit (mask + bit i) j = true) by (rewrite CM, testbit_mask_upto by lia; apply Z.leb_le; lia).
      rewrite MADD, Z.lor_spec, testbit_bit in T1 by lia. destruct (Z.eqb_spec i j); [lia|]. rewrite Bool.orb_false_r in T1.
      unfold mask in T1. rewrite Z.lor_spec in T1. unfold tbit. destruct (Z.testbit (m_freed (MR st g)) j); [right; reflexivity|]. left. exact T1. }
    pose proof (INVL_set_fresh _ st L BL LS (Some g) INV eq_refl) as INVf. cbn in INVf.
    assert (FGT : forall st2 LS2,
      INVL (mkX idle zomb (Some (fst bg, sstart (MR st g) i)) None (Some g)) st2 L BL LS2 ->
      s_groups st2 = s_groups st -> data_of (MR st2 g) = data_of (MR st g) -> m_next (MR st2 g) = None ->
      exists st' mi LS', free_group T dec1 (nontrivial_free dec1 f) st2 g k bail = k st' mi /\
        free_group T dec2 (nontrivial_free dec2 f) st2 g k bail = k st' mi /\
        (s_regions st' = s_regions st2 /\ s_secret st' = s_secret st2) /\
        (FFR st2 st' /\ s_groups st' !! bg = None) /\
        match mi with
        | None => INVL (mkX idle zomb None None None) st' L BL LS'
        | Some (base, len) => exists r, snd base = 0 /\ s_regions st' !! (fst base) = Some r /\ r_kind r = RKGroup
            /\ len = round_up_pg (r_len r) /\ 0 < len /\ INVL (mkX idle zomb None (Some (fst base)) None) st' L BL LS'
        end).
    { intros st2 LS2 INV2 HG2 DD2 NL2. destruct (data_same _ _ i DD2) as (Es & El & Ea & Ef & Esc & Eml & Emem).
      rewrite <- Es in INV2.
      apply (free_group_okQ T f IH dec1 dec2 D1 D2 idle zomb st2 L BL LS2 g bg ai i k bail INV2).
      - rewrite HG2. exact Hg.
      - exact NL2.
      - rewrite El. exact Hi.
      - rewrite El, Ea, Ef. exact ALL.
      - rewrite Esc. exact F2. }
    destruct (m_next (MR st g)) as [nx|] eqn:NX.
    +
      assert (Lg : in_list LS g) by (apply (proj2 (proj1 (il_link _ _ IL g))); rewrite NX; discriminate).
      destruct Lg as [h Hin]. destruct h as [sc|]; [| exfalso; exact (free_not_live _ _ _ _ _ INV g Hin (ex_intro _ bg Hgh))].
      destruct (il_active _ _ IL sc g Hin) as (Hsc & _ & Esc). rewrite Esc.
      rewrite !(guard_true 50) by (apply Z.ltb_lt; lia).
      destruct (in_split _ _ Hin) as (l1 & l2 & HL).
      pose proof (il_nodup _ _ IL (LActive sc)) as ND. rewrite HL in ND.
      assert (INV1 : INVL (mkX idle zomb (Some (fst bg, sstart (MR st g) i)) None (Some g)) (dequeue (LActive sc) g st) L BL (fupd LS (LActive sc) (l1 ++ l2))).
      { apply (INVL_dequeue _ _ st L BL LS g (LActive sc) l1 l2 INV HL). left. exists sc. auto. }
      set (st1 := dequeue (LActive sc) g st) in *. set (LS1 := fupd LS (LActive sc) (l1 ++ l2)) in *.
      destruct (dequeue_frame (LActive sc) g st) as (RG1 & _ & _ & _ & G1 & _ & _ & SE1 & _). fold st1 in G1, RG1, SE1.
      pose proof (dequeue_data (LActive sc) g st) as DG1. fold st1 in DG1.
      assert (NL1 : m_next (MR st1 g) = None) by (unfold st1; rewrite dequeue_next, aptr_eqb_refl; reflexivity).
      assert (HD1 : active st1 sc = head_of (l1 ++ l2)).
      { pose proof (il_head _ _ (proj1 (proj2 (proj2 (proj2 INV1)))) (LActive sc)) as H. unfold LS1 in H. rewrite fupd_eq in H. exact H. }
      destruct (optr_eqb (active st sc) (Some g)) eqn:AN; [destruct (active st1 sc) as [a|] eqn:A1|].
      *
        destruct (optr_eqb_spec (active st sc) (Some g)) as [HD|]; [| discriminate].
        assert (El1 : l1 = []).
        { apply (head_of_eq_app l1 l2 g ND). rewrite <- HL. rewrite <- (il_head _ _ IL (LActive sc)). exact HD. }
        subst l1. cbn in HD1, HL, ND. destruct l2 as [|a' l2']; cbn in HD1; [discriminate|]. inversion HD1. subst a'.
        assert (Hain : In a (LS (LActive sc))) by (rewrite HL; right; left; reflexivity).
        assert (NEa : a <> g) by (intros ->; apply NoDup_cons in ND as [N _]; apply N; apply list_elem_of_In; left; reflexivity).
        destruct (il_active _ _ IL sc a Hain) as (_ & [ba [aia Ha]] & Esca).
        pose proof (g_rest _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Ha) ltac:(discriminate) sc Hain ltac:(rewrite HL; cbn; congruence)) as [AZa FZa].
        pose proof (dequeue_data (LActive sc) g st a) as Da. fold st1 in Da.
        destruct (data_same _ _ 0 Da) as (_ & _ & Eaa & _ & Esa & _).
        assert (Ha1 : s_groups st1 !! ba = Some (mkGhdr (Some a) aia)) by (rewrite G1; exact Ha).
        assert (AV1 : m_avail (MR st1 a) = 0) by (rewrite Eaa; exact AZa).
        assert (HEAD1 : head_of (LS1 (LActive (m_sizeclass (MR st1 a)))) = Some a).
        { rewrite Esa, Esca. unfold LS1. rewrite fupd_eq. reflexivity. }
        rewrite !(activate_group_eq _ st1 L BL LS1 a ba aia INV1 Ha1 AV1).
        pose proof (INVL_activate _ st1 L BL LS1 a ba aia INV1 Ha1 AV1 HEAD1) as INV2.
        set (st2 := upd_meta a _ st1) in INV2 |- *.
        assert (F01 : FFR st st1) by (unfold st1; exact (FFR_dequeue_INV _ st L BL LS g bg sc INV Hgh Hin)).
        assert (F12 : FFR st1 st2).
        { unfold st2. apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV1))))) _ _ _ Ha1))| intros r; reflexivity| intros r N; exact N]. }
        destruct (FGT st2 LS1 INV2) as (st' & mi & LS' & EQ & EQb & REG & [FF GB] & POST).
        -- unfold st2. cbn. exact G1.
        -- unfold st2, MR. rewrite get_meta_rec_upd_other by congruence. exact (DG1 g).
        -- unfold st2, MR. rewrite get_meta_rec_upd_other by congruence. exact NL1.
        -- exists st', mi, LS'. split; [exact EQ|]. split; [exact EQb|].
           split; [destruct REG as [RA RB]; rewrite RA, RB; unfold st2; split; [etransitivity; [| exact RG1]; reflexivity| etransitivity; [| exact SE1]; reflexivity]|].
           split; [split; [eapply FFR_trans; [exact F01|]; eapply FFR_trans; [exact F12| exact FF]| left; exact GB]| exact POST].
      * assert (F01 : FFR st st1) by (unfold st1; exact (FFR_dequeue_INV _ st L BL LS g bg sc INV Hgh Hin)).
        destruct (FGT st1 LS1 INV1 G1 (DG1 g) NL1) as (st' & mi & LS' & EQ & EQb & REG & [FF GB] & POST). exists st', mi, LS'. split; [exact EQ|]. split; [exact EQb|]. split; [destruct REG as [RA RB]; rewrite RA, RB; split; [exact RG1| exact SE1]|]. split; [split; [eapply FFR_trans; [exact F01| exact FF]| left; exact GB]| exact POST].
      * assert (F01 : FFR st st1) by (unfold st1; exact (FFR_dequeue_INV _ st L BL LS g bg sc INV Hgh Hin)).
        destruct (FGT st1 LS1 INV1 G1 (DG1 g) NL1) as (st' & mi & LS' & EQ & EQb & REG & [FF GB] & POST). exists st', mi, LS'. split; [exact EQ|]. split; [exact EQb|]. split; [destruct REG as [RA RB]; rewrite RA, RB; split; [exact RG1| exact SE1]|]. split; [split; [eapply FFR_trans; [exact F01| exact FF]| left; exact GB]| exact POST].
    +
      destruct (FGT st LS INVf eq_refl eq_refl NX) as (st' & mi & LS' & EQ & EQb & REG & [FF GB] & POST). exists st', mi, LS'. split; [exact EQ|]. split; [exact EQb|]. split; [exact REG|]. split; [split; [exact FF| left; exact GB]| exact POST].
  -
    assert (OKF : m_last_idx (MR st g) = 0 -> okay_to_free st g = false).
    { intros L0. rewrite L0 in C1. assert (i = 0) by lia. subst i.
      assert (mask = 0).
      { apply Z.bits_inj'. intros j Hj. rewrite Z.bits_0. unfold mask. rewrite Z.lor_spec.
        destruct (Z.eq_dec j 0) as [->|NE]; [unfold tbit in NA, NB; rewrite NA, NB; reflexivity|].
        destruct (Z.testbit (m_freed (MR st g)) j) eqn:EF; [pose proof (M4 j Hj EF); lia|].
        destruct (Z.testbit (m_avail (MR st g)) j) eqn:EA; [pose proof (M3 j Hj EA); lia|]. reflexivity. }
      rewrite H in C1. cbn in C1. exact C1. }
    assert (C3 : m_sizeclass (MR st g) < 48 -> UNIT * size_class (m_sizeclass (MR st g)) <= get_stride (MR st g)).
    { intros Hsc. destruct (Z.eq_dec (m_last_idx (MR st g)) 0) as [L0|L0]; [exact (NU (OKF L0) Hsc)|].
      unfold get_stride. destruct (Z.eqb_spec (m_last_idx (MR st g)) 0); [lia|]. cbn. lia. }
    destruct (Z.eqb_spec mask 0) as [MZ|MNZ].
    +
      assert (AZ : m_avail (MR st g) = 0) by (unfold mask in MZ; apply Z.lor_eq_0_iff in MZ; tauto).
      assert (FZ : m_freed (MR st g) = 0) by (unfold mask in MZ; apply Z.lor_eq_0_iff in MZ; tauto).
      assert (Hsc : 0 <= m_sizeclass (MR st g) < 48).
      { destruct (g_sc _ _ _ _ _ _ GO) as [[H _]|(E63 & L0 & _)]; [exact H|]. exfalso.
        rewrite (OKF L0) in NU. unfold okay_to_free in OKF. fold (MR st g) in OKF. rewrite (g_freeable _ _ _ _ _ _ GO), E63 in OKF.
        cbn in OKF. discriminate (OKF L0). }
      rewrite !(guard_true 51) by (apply Z.ltb_lt; lia).
      destruct (optr_eqb_spec (active st (m_sizeclass (MR st g))) (Some g)) as [HD|NHD]; cbn [negb].
      *
        eexists _, None, LS. split; [reflexivity|]. split; [reflexivity|]. split; [split; reflexivity|].
        split. { split; [apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO)| intros r; reflexivity| intros r N; exact N]|]. right. split; [reflexivity|]. split; [reflexivity| first [reflexivity| exact C1]]. }
        cbn.
        apply (INVL_aor _ st L BL LS g bg ai i INV Hg Hi eq_refl).
        -- intros _ sc _ _. exact AZ.
        -- intros _ _. exists (LActive (m_sizeclass (MR st g))). apply (head_listed _ _ _ _ _ INV). exact HD.
        -- exact C3.
      *
        assert (NL : m_next (MR st g) = None).
        { destruct (m_next (MR st g)) as [nx|] eqn:NX; [| reflexivity]. exfalso.
          assert (Lg : in_list LS g) by (apply (proj1 (proj1 (il_link _ _ IL g))) || apply (proj2 (proj1 (il_link _ _ IL g))); rewrite NX; discriminate).
          destruct Lg as [h Hin]. destruct h as [sc|]; [| exact (free_not_live _ _ _ _ _ INV g Hin (ex_intro _ bg Hgh))].
          destruct (il_active _ _ IL sc g Hin) as (_ & _ & Esc). subst sc.
          apply NHD. rewrite <- Esc at 1 || idtac.
          destruct (g_rest _ _ _ _ _ _ GO ltac:(discriminate) _ Hin) as [_ FNZ]; [| exact (FNZ FZ) || congruence].
          rewrite <- (il_head _ _ IL (LActive (m_sizeclass (MR st g)))). intros E. apply NHD. exact (eq_sym E) || (symmetry; exact E). }
        assert (NP : m_prev (MR st g) = None) by (exact (proj2 (il_link _ _ IL g) NL)).
        rewrite !(queue_eq (LActive (m_sizeclass (MR st g))) g st _ bail NL NP).
        pose proof (INVL_set_fresh _ st L BL LS (Some g) INV eq_refl) as INVf. cbn in INVf.
        pose proof (INVL_queue _ st L BL LS g (LActive (m_sizeclass (MR st g))) INVf NL (g_present _ _ _ _ _ _ GO)) as INVq.
        cbn [x_fresh x_idle x_zomb] in INVq. specialize (INVq ltac:(repeat split; auto; lia; fail)) || specialize (INVq (conj Hsc (conj (ex_intro _ bg Hgh) (conj eq_refl eq_refl)))).
        set (stq := queue_st (LActive (m_sizeclass (MR st g))) g st) in *.
        set (LSq := fupd LS (LActive (m_sizeclass (MR st g))) (LS (LActive (m_sizeclass (MR st g))) ++ [g])) in *.
        destruct (queue_frame (LActive (m_sizeclass (MR st g))) g st) as (RGq & _ & _ & _ & Gq & _ & _ & SEq & _). fold stq in Gq, RGq, SEq.
        pose proof (queue_data (LActive (m_sizeclass (MR st g))) g st g) as Dq. fold stq in Dq.
        destruct (data_same _ _ i Dq) as (Es & El & Ea & Ef & Esc & Eml & Emem).
        assert (INVa : INVL (mkX idle zomb None None (Some g)) (upd_meta g (fun r => m_set_freed (Z.lor (m_freed r) (bit i)) r) stq) L BL LSq).
        { apply (INVL_aor (mkX idle zomb (Some (fst bg, sstart (MR st g) i)) None (Some g)) stq L BL LSq g bg ai i INVq).
          - rewrite Gq. exact Hg.
          - rewrite El. exact Hi.
          - cbn. rewrite Es. reflexivity.
          - cbn. intros NF. exfalso. apply NF. reflexivity.
          - cbn. intros NF. exfalso. apply NF. reflexivity.
          - rewrite Esc. unfold stq, MR. rewrite (get_stride_data _ _ Dq). exact C3. }
        eexists _, None, LSq. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite RGq, SEq; split; reflexivity|].
        split. { split; [| right; split; [reflexivity|]; split; [cbn; exact Gq| first [reflexivity| exact C1]]].
          eapply FFR_trans. 2:{ apply FFR_upd_meta; [unfold stq; apply queue_key_g| intros r; reflexivity| intros r N; exact N]. }
          unfold stq. exact (FFR_queue_INV _ st L BL LS g bg _ INV Hgh). }
        cbn.
        apply (INVL_clear_fresh _ _ L BL LSq g INVa eq_refl).
        intros b ai' Hb. unfold MR. rewrite get_meta_rec_upd_same. cbn [m_last_idx m_sizeclass m_avail m_freed m_set_freed]. fold (MR stq g). rewrite El, Esc, Ea, Ef.
        assert (ING : In g (LSq (LActive (m_sizeclass (MR st g))))) by (unfold LSq; rewrite fupd_eq; apply in_app_iff; right; left; reflexivity).
        split; [intros _; exact ING|]. split; [intros _ NI; exfalso; apply NI; eexists; exact ING|].
        split; [intros sc _ _; split; [exact AZ|]; rewrite FZ, Z.lor_0_l; unfold bit; pose proof (Z.pow_pos_nonneg 2 i); lia|].
        intros Hsc' LT. exfalso. pose proof (C3 Hsc') as GE.
        replace (get_stride (m_set_freed (Z.lor (m_freed (MR st g)) (bit i)) (MR stq g))) with (get_stride (MR stq g)) in LT by (destruct (MR stq g); reflexivity).
        rewrite (get_stride_data _ _ Dq) in LT. lia.
    +
      eexists _, None, LS. split; [reflexivity|]. split; [reflexivity|]. split; [split; reflexivity|].
      split. { split; [apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO)| intros r; reflexivity| intros r N; exact N]|]. right. split; [reflexivity|]. split; [reflexivity| first [reflexivity| exact C1]]. }
      cbn.
      apply (INVL_aor _ st L BL LS g bg ai i INV Hg Hi eq_refl).
      * intros _ sc Hin Hnh. exact (proj1 (g_rest _ _ _ _ _ _ GO ltac:(discriminate) sc Hin Hnh)).
      * intros _ Hsc. destruct (m_next (MR st g)) as [nx|] eqn:NX.
        -- apply (proj2 (proj1 (il_link _ _ IL g))). rewrite NX. discriminate.
        -- exfalso. destruct (g_unlisted _ _ _ _ _ _ GO ltac:(discriminate) Hsc (fun H => lists_notin st LS (old_lists _ _ _ _ _ INV) g NX _ (proj2 (In_nth _ _ g H) ))) || idtac.
           assert (NIL : ~ in_list LS g) by (intros [h Hin]; exact (lists_notin st LS (old_lists _ _ _ _ _ INV) g NX h Hin)).
           destruct (g_unlisted _ _ _ _ _ _ GO ltac:(discriminate) Hsc NIL) as [A0 F0]. apply MNZ. unfold mask. rewrite A0, F0. reflexivity.
      * exact C3.
Qed.
End LB_WNtf.

Module LB_XferF.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc MallocCtrl KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_WFree2And2More.MI_Ext2 MI_KitAnd2More.MI_Shadow.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_Read.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres1.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Pres2.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_Free.MI_WFree.
Import MI_WFree2And2More.MI_WFree2.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WKill.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngSteps.MI_WNtf.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import MI_WNtf2 MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_Bound LB_WNtf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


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
Proof.
  intros Hh. destruct (ffr_meta _ _ F m) as [E|[Z2 _]]; [exact E|]. exfalso.
  rewrite (hosts_mem _ _ _ IM2 _ _ Hh) in Z2. discriminate.
Qed.

Lemma x_MR m b : hosts st2 b m ->
  m_mem (MR st2 m) = m_mem (MR st1 m) /\ m_sizeclass (MR st2 m) = m_sizeclass (MR st1 m) /\ m_last_idx (MR st2 m) = m_last_idx (MR st1 m)
  /\ m_maplen (MR st2 m) = m_maplen (MR st1 m) /\ get_stride (MR st2 m) = get_stride (MR st1 m)
  /\ (forall i, slot_start' (MR st2 m) i = slot_start' (MR st1 m) i) /\ cnt_of (MR st2 m) = cnt_of (MR st1 m).
Proof.
  intros Hh. pose proof (x_geom m b Hh) as G. pose proof (geom_stride _ _ G) as S. unfold geom in G. inversion G.
  unfold slot_start', cnt_of. rewrite S, H0, H2. repeat split; auto.
Qed.

Lemma x_group b m ai : s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> exists ai1, s_groups st1 !! b = Some (mkGhdr (Some m) ai1).
Proof.
  intros H. destruct (ffr_groups _ _ F _ _ H) as ([gm gai] & H1 & E). cbn in E. subst gm. exists gai. exact H1.
Qed.

Lemma x_slot s m i : s_slots st2 !! s = Some (m, i) -> s_slots st1 !! s = Some (m, i) /\ exists b, hosts st2 b m.
Proof.
  intros H. split; [exact (ffr_slots _ _ F _ _ H)|]. destruct (is_valid _ _ _ IS2 _ _ _ H) as ([b Hb] & _). exists b. exact Hb.
Qed.

Lemma x_slotcls k : In k BL -> slotcls st2 (bslot k) = slotcls st1 (bslot k).
Proof.
  intros Hk. destruct (is_blocks _ _ _ IS2 k Hk) as (m & i & Hs & _). unfold slotcls. rewrite Hs.
  destruct (x_slot _ _ _ Hs) as [Hs1 [b Hb]]. rewrite Hs1. unfold cls. destruct (x_MR m b Hb) as (_ & E & _). rewrite E. reflexivity.
Qed.

Lemma x_gmetas m b : In (m, b) (gmetas st2) -> In (m, b) (gmetas st1) /\ hosts st2 b m.
Proof.
  intros H. apply gmetas_in in H as [ai H]. destruct (x_group _ _ _ H) as [ai1 H1]. split; [apply gmetas_in; exists ai1; exact H1| exists ai; exact H].
Qed.

Lemma dec_pair2 : forall x y : aptr * aptr, {x = y} + {x <> y}.
Proof. intros x y. apply (decide (x = y)). Qed.

Lemma x_sum_le (F1 F2 : aptr * aptr -> Z) :
  (forall m b, In (m, b) (gmetas st2) -> hosts st2 b m -> F2 (m, b) <= F1 (m, b)) ->
  (forall mb, In mb (gmetas st1) -> 0 <= F1 mb) ->
  zsum (map F2 (gmetas st2)) <= zsum (map F1 (gmetas st1)).
Proof.
  intros HF HP. apply (zsum_inj_le dec_pair2 F2 F1 (fun x => x)); [apply gmetas_nodup| | auto| exact HP].
  intros [m b] Hin. destruct (x_gmetas m b Hin) as [H1 Hh]. split; [exact H1| exact (HF m b Hin Hh)].
Qed.

Theorem SINV_xfer : SINV X2 st2 BL /\ AQ st2 BL P /\ (forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c) /\ ncarved st2 = ncarved st1.
Proof.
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
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4 MI_WFree2And2More.MI_WFree2.

Import MallocngStepsAndInvariant_AllocMeta_facts.MI_WAMeta
  MallocngStepsAndInvariant_AllocMeta_general.MI_WAMeta
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_WAMeta.
Import CRSimAnd7More.LB_Inv_data.LB_Inv.
Import MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_Bound LB_WNtf LB_XferF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import LB_QM_data.LB_QM.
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
Lemma apages_ext st st1 : s_regions st1 = s_regions st -> c_avail_meta_areas (s_ctx st1) = c_avail_meta_areas (s_ctx st) -> apages st1 = apages st.
Proof. intros E C. unfold apages, regions_l, frontier. rewrite E, C. reflexivity. Qed.
Lemma ncarved_ext st st1 : s_metas st1 = s_metas st -> ncarved st1 = ncarved st.
Proof. intros E. unfold ncarved. rewrite E. reflexivity. Qed.

Lemma ncarved_insert_fresh st m v : s_metas st !! m = None -> ncarved (MallocAnd3More.Malloc.set_metas (<[m := v]>
  (s_metas st)) st) = ncarved st + 1.
Proof.
  intros H. unfold ncarved. cbn. unfold zlen. rewrite (Permutation_length (mtl_insert (s_metas st) m v H)). cbn. lia.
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

Lemma apages_ge_region X st L rid r : inv_R X st L -> s_regions st !! rid = Some r -> is_metakind r ->
  frontier st rid r / PGSZ - 1 <= apages st.
Proof.
  intros IR Hr MK. rewrite apages_msum, (msum_delete (apF st) (s_regions st) rid r Hr).
  assert (NN : 0 <= msum (apF st) (delete rid (s_regions st))).
  { apply msum_nonneg. intros q rq Hq. rewrite lookup_delete_Some in Hq. destruct Hq as [_ Hq]. apply (apF_nonneg_inv X st L (q, rq) IR Hq). }
  unfold apF at 1. cbn [fst snd]. replace (is_metakind_b r) with true; [lia|]. unfold is_metakind_b. destruct MK as [K|K]; rewrite K; reflexivity.
Qed.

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
Proof. reflexivity. Qed.

Lemma QM_new_meta :
  QM X st2 0 /\ ncarved st2 = ncarved st /\ apages st2 = apages st /\ group_bytes st2 = group_bytes st
  /\ meta_bytes st2 = meta_bytes st + len /\ brk_pages st2 = brk_pages st /\ (forall x, MR st2 x = MR st x)
  /\ c_meta_alloc_shift (s_ctx st2) = c_meta_alloc_shift (s_ctx st) + 1
  /\ (1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= ncarved st).
Proof.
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
Proof.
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
Proof.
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

Module LB_Embed.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe STree MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog KInv
    KStepAnd2More.KStep
  RSimAnd8More.KLink KEv KStepAnd2More.Relim RSimAnd8More.StepB RSimAnd8More.Gap NFKern RSimAnd8More.LB_Logic
  LB_KernelAndEKPlace.LB_Kernel LB_KCount.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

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
        assert (HGAP : MmapAndMprotect.Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true).
        (* N = NMAX + 2, the vDSO pair's 2 (LB_KCount N_band_le, band_arith2). *)
        { apply (vm_gap_available_intro_N (m_vmmaps mo) (mmap_len len) (NMAX + 2) RMAX (2^35)); [lia| rewrite <- HKtop, CEIL_val; rewrite alloc_ceiling_lo_val in HKat; lia| | | apply band_arith2].
          - pose proof (N_band_le L (ps_brk s0) mo HK HLN). pose proof (lcnt_le_len L). lia.
          - rewrite live_bytes_app. unfold vm_live_bytes in *. lia. }
        destruct (MmapAndMprotect.Mmap.vm_gap_available_find _ _ HGAP) as [aw Hfind].
        destruct (MmapAndMprotect.Mmap.vm_find_base_sound _ _ _ Hfind) as (W1 & W2 & W4 & W5).
        rewrite <- HKtop in W4.
        destruct (mmap_answer_ok_of_free L (ps_brk s0) mo (bv_unsigned aw) len HK Hlen W2 ltac:(rewrite page_size_eq in W1; exact W1) W4
                    ltac:(rewrite Z_to_bv_bv_unsigned; exact W5)) as [AOK NER].
        assert (PRE : gm L + BB L + mmap_len len <= B).
        { specialize (HB (bv_unsigned aw)). unfold answer_ok in HB. change (Z.land MAPF MAP_FIXED =? 0) with true in HB. cbv iota in HB.
          specialize (HB AOK). rewrite (mm_post_eq L len prot _ Hprot), NER in HB.
          destruct Hprot as [-> | ->]; cbn [Z.eqb PROT_NONE PROT_RW Pos.eqb] in HB;
            [rewrite gm_add_meta, BB_set_metas in HB| rewrite gm_add_group, BB_set_groups in HB]; lia. }
        (* the mmap window: mmap_top = min (mmap_base, page_round_down alloc_top); mmap_base >= mmap_base_min (LB_KCount
           LNstat), alloc_top = ld_atop L >= alloc_ceiling_lo (KL). *)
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
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree MallocAnd3More.Malloc MallocCtrl KInv KStepAnd2More.KStep RSimAnd8More.KLink KEv MI_Tree.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngStepsAndInvariant_AllocMeta.MI_Sim.
Import RSimAnd8More.LB_Logic LB_KernelAndEKPlace.LB_Kernel LB_Embed.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Set Implicit Arguments.


Fixpoint fbnd {R} (B : Z) (L : mled) (t : M R) {struct t} : Prop :=
  match t with
  | SRet _ => True
  | SVis (EPeek _ _ _) k => forall v, fbnd B L (k v)
  | SVis (EUndef _) _ => True
  | SVis e k => BOUND L e B /\ forall a, answer_ok L e a = true -> fbnd B (event_post L e a) (k a)
  end.

Lemma fbnd_strel {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : M R1) (t2 : M R2) B :
  strel RR t1 t2 -> forall L, fbnd B L t1 -> fbnd B L t2.
Proof.
  induction 1 as [r1 r2 Hr|e k1 k2 Hk IH]; intros L H; cbn [fbnd] in *; [exact I|].
  destruct e; try (destruct H as [HB H1]; split; [exact HB|]; intros a Ha; apply IH; apply H1; exact Ha).
  - intros v. apply IH. apply H.
  - exact I.
Qed.

Lemma qtree_intro {R} B : forall (t : M R) L Post, ctree_ok L t Post -> fbnd B L t -> qtree B L t Post.
Proof.
  induction t as [r|e k IH]; intros L Post HC HB; cbn [ctree_ok fbnd qtree] in *; [exact HC|].
  destruct HC as [He Hk].
  destruct e; try (destruct HB as [HB1 HB2]; split; [exact He|]; split; [exact HB1|]; intros z Hz; apply IH; [apply Hk; exact Hz| apply HB2; exact Hz]);
    cbn in He; destruct He.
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
Proof.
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

Lemma fqtree_guard {R} B L tag (c : bool) (k bail : M R) Post :
  c = true -> fqtree B L k Post -> fqtree B L (guard tag c k bail) Post.
Proof. intros -> H. exact H. Qed.

Section CTRL.
Context {O : Type} (pans : O -> aptr -> Z -> Z -> Z) (pupd : O -> ev -> Z -> O).
Hypothesis Hpans : forall o p c h, 0 <= pans o p c h < 256.

Theorem qtree_of_full {R1 R2} (RR : (O * R1)%type -> R2 -> Prop) B (t : M R1) (tc : M R2) L Post (PostC : mled -> R2 -> Prop) o :
  fqtree B L t Post -> strel RR (prun pans pupd o t) tc ->
  (forall L' x r2, RR x r2 -> Post L' (snd x) -> PostC L' r2) ->
  qtree B L tc PostC.
Proof.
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

Lemma fbnd8_rd8 {R} B L st q (k : Z -> M R) : (forall v, fbnd8 B L (k v)) -> fbnd8 B L (rd8 st q k).
Proof.
  intros H. unfold rd8. destruct (cell_read _ _) as [v|h]; [apply H|].
  cbn [fbnd8]. intros v Hv. destruct (peek_answer_ok v); [apply H| exact I].
Qed.

Lemma fbnd8_rd16 {R} B L st q (k : Z -> M R) : (forall v, fbnd8 B L (k v)) -> fbnd8 B L (rd16 st q k).
Proof. intros H. unfold rd16. apply fbnd8_rd8. intros b0. apply fbnd8_rd8. intros b1. apply H. Qed.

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
Proof.
  intros FT FB REL HP. apply qtree_intro.
  - apply ptree_ctree_ok. eapply (ptree_strel REL); [exact HP|]. exact (ftree_prun pans pupd Hpans t L Post o FT).
  - eapply (@fbnd_strel _ _ RR _ tc B REL). apply (fbnd8_prun pans pupd Hpans). exact FB.
Qed.
End CTRL8.
End LB_Tree.

Module LB_Cnt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun.
Import stdpp.gmap.
Import MI_Inv_general.MI_Inv.
Import STree MallocAnd3More.Malloc KInv MI_Tree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_KitAnd2More.MI_Kit
  MallocAnd3More.MI_Arith.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_List.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_MGeom.MI_Geom.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocngInvariant_ListsAndTreesAndMExt.MI_Ext.
Import MI_Cnt_general.MI_Cnt.
Import MI_CntAnd2More.LB_Tables_data.LB_Tables.
Import LB_QM_data.LB_QM.
Import MI_WFree2And2More.MI_Pres3 MI_Pres4 MI_WFree2And2More.MI_WFree2 MI_CntAnd2More.MI_Cnt MallocAnd3More.LB_Tables
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  LB_Bound LB_WNtf LB_WNtfAnd7More.LB_QM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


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

Import LB_Cnt_data.LB_Cnt.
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
Proof.
  unfold slots_of. rewrite in_flat_map. split.
  - intros ([m' b] & Hin & Hmi). apply in_map_iff in Hmi as (i' & E & Hi). inversion E. subst. cbn in Hi.
    apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)) as LI.
    apply in_zrange in Hi; [| unfold cnt_of; lia]. split; [exists b, ai; exact Hb| unfold cnt_of in Hi; lia].
  - intros ([b [ai Hb]] & Hi). exists (m, b). split; [apply gmetas_in; exists ai; exact Hb|]. cbn.
    apply in_map_iff. exists i. split; [reflexivity|]. apply in_zrange; unfold cnt_of; [pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)); lia| lia].
Qed.

Lemma slots_of_nodup : List.NoDup slots_of.
Proof.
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
Proof.
  rewrite gcnt_gmetas. unfold slots_of. rewrite zcount_flat_map. f_equal. apply map_ext_in. intros [m b] Hin. cbn.
  rewrite zcount_mapf. cbn. rewrite zcount_const. destruct (m_sizeclass (MR st m) =? c); [| reflexivity].
  apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
  rewrite zlen_zrange; unfold cnt_of; lia.
Qed.

Lemma nsc_le_gcnt c : nsc st c <= gcnt st c.
Proof.
  unfold nsc. rewrite gcnt_gmetas. apply zsum_map_le. intros [m b] Hin. cbn. unfold cls.
  apply gmetas_in in Hin as [ai Hb]. pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hb)).
  destruct (m_sizeclass (MR st m) =? c); cbn; [destruct (stdg st m); cbn; unfold cnt_of; lia| lia].
Qed.

Lemma dec_mi : forall x y : aptr * Z, {x = y} + {x <> y}.
Proof. intros x y. apply (decide (x = y)). Qed.

Definition slot_of_blk (k : blk) : aptr * Z := match s_slots st !! bslot k with Some mi => mi | None => ((0%N, 0), 0) end.

Lemma LS_le_gcnt c : LB_Inv.LS st BL c <= gcnt st c.
Proof.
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
Proof. intros H. apply (in_slots_of X st L BL LS INV) in H as [[b Hb] Hi]. exact (is_total _ _ _ IS b m i Hb Hi). Qed.

Lemma addr_inj mi1 mi2 : In mi1 (slots_of st) -> In mi2 (slots_of st) -> addr mi1 = addr mi2 -> mi1 = mi2.
Proof.
  destruct mi1 as [m1 i1], mi2 as [m2 i2]. intros H1 H2 E.
  pose proof (addr_slot _ _ H1) as S1. pose proof (addr_slot _ _ H2) as S2. rewrite E in S1. rewrite S1 in S2. congruence.
Qed.

Lemma stride_nonneg m b ai : s_groups st !! b = Some (mkGhdr (Some m) ai) -> 0 <= get_stride (MR st m).
Proof.
  intros Hb. pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO. pose proof (g_maplen _ _ _ _ _ _ GO) as ML0.
  unfold get_stride.
  destruct (Z.eqb_spec (m_last_idx (MR st m)) 0) as [LZ|LNZ]; destruct (Z.eqb_spec (m_maplen (MR st m)) 0) as [MZ|MNZ]; cbn [andb negb].
  all: try (unfold UNIT; lia).
  all: destruct (g_sc _ _ _ _ _ _ GO) as [[SC _]|(SC & LI0 & ML & _)]; [pose proof (size_class_pos _ SC); unfold UNIT; lia| first [congruence| lia]].
Qed.

Lemma addr_pos m i : In (m, i) (slots_of st) -> 0 < snd (addr (m, i)).
Proof.
  intros H. apply (in_slots_of X st L BL LS INV) in H as [[b [ai Hb]] Hi]. pose proof (ig_ok _ _ _ IG _ _ _ Hb) as GO.
  unfold addr, slot_start', sstart. cbn. pose proof (g_align _ _ _ _ _ _ GO) as [A0 _].
  unfold gbase. rewrite (hosts_mem _ _ _ IM _ _ (ex_intro _ ai Hb)). cbn.
  pose proof (stride_nonneg m b ai Hb). assert (0 <= get_stride (MR st m) * i) by (apply Z.mul_nonneg_nonneg; lia). unfold UNIT. lia.
Qed.

Lemma zcount_cover3 {A} (p q1 q2 q3 : A -> bool) l :
  (forall x, In x l -> p x = true -> q1 x = true \/ q2 x = true \/ q3 x = true) ->
  zcount p l <= zcount q1 l + zcount q2 l + zcount q3 l.
Proof.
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

Lemma dec_blk : forall x y : blk, {x = y} + {x <> y}. Proof. intros x y. apply (decide (x = y)). Qed.
Lemma dec_mb : forall x y : aptr * aptr, {x = y} + {x <> y}. Proof. intros x y. apply (decide (x = y)). Qed.
Lemma dec_ap : forall x y : aptr, {x = y} + {x <> y}. Proof. intros x y. apply (decide (x = y)). Qed.

Lemma find_some {A} (p : A -> bool) l x : find p l = Some x -> In x l /\ p x = true.
Proof. induction l as [|a l IH]; cbn; [discriminate|]. destruct (p a) eqn:E; [intros H; inversion H; subst; auto| intros H; destruct (IH H); auto]. Qed.
Lemma existsb_find {A} (p : A -> bool) l : existsb p l = true -> exists x, find p l = Some x.
Proof. induction l as [|a l IH]; cbn; [discriminate|]. destruct (p a); [intros _; eexists; reflexivity| exact IH]. Qed.

Theorem all_in_use c : 0 <= c < 48 -> x_fresh X = None -> active st c = None ->
  gcnt st c <= LB_Inv.LS st BL c + hosted st c + match x_pend X with Some _ => 1 | None => 0 end.
Proof.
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

Local Abbreviation nstd_cap := (LB_Cnt_data.LB_Cnt_2.nstd_cap X st L BL LS P INV HAQ).
Theorem hosted_le c : 0 <= c < 48 -> hosted st c <= HOSTSTD P c + (if c <=? 23 then 160 * c else 0).
Proof.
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
Proof.
  intros Hc. unfold LB_Inv.LS, LR, MIS. apply zcount_cover2. intros k Hk Hs.
  destruct (sg_cls _ _ SGH k Hk) as (m & i & Es & C48 & _). unfold slotcls in Hs |- *. rewrite Es in Hs |- *. unfold cls in Hs |- *.
  apply Z.eqb_eq in Hs. destruct (C48 ltac:(lia)) as [SM [E|E]].
  - left. unfold isbig. rewrite E, Hs, Z.eqb_refl. destruct (Z.leb_spec MMAP_THRESHOLD (bsize k)); [lia| reflexivity].
  - right. rewrite Hs, E, Hs, !Z.eqb_refl. reflexivity.
Qed.

Theorem creation_room c : 0 <= c < 48 -> x_fresh X = None -> active st c = None -> gcnt st c <= CAP P c.
Proof.
  intros Hc HF HA.
  pose proof (all_in_use X st L BL LS INV c Hc HF HA) as A.
  pose proof (LS_le_LR_MIS c Hc) as B1. pose proof (aq_live _ _ _ HAQ c Hc) as B2. pose proof (sg_mis _ _ SGH c) as B3.
  pose proof (hosted_le X st L BL LS P INV SGH HAQ c Hc) as B4.
  unfold CAP, CAP0. destruct (x_pend X); lia.
Qed.

Definition slot0_blk (mb : aptr * aptr) : blk :=
  match find (fun k => aptr_eqb (bslot k) (slot_start' (MR st (fst mb)) 0)) BL with Some k => k | None => ((0%N, 0), 0, 0) end.

Lemma n63g_le : zcount (fun mb => m_sizeclass (MR st (fst mb)) =? 63) (gmetas st) <= n63 BL.
Proof.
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
Proof.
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
Proof.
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

Module ModelInv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe RSimAnd8More.MSafeP STree MallocAnd3More.Malloc
  StdioAnd5More.Stdio KStepAnd2More.PState ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog KInv
    RSimAnd8More.KLink
  KEv.
Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).


Section DriverSpec.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> StdioAnd5More.Monad.M St (option ptr).
Variable drv_free : ptr -> StdioAnd5More.Monad.M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> StdioAnd5More.Monad.M St unit.
Variable run : Z -> list Z -> StdioAnd5More.Monad.M St Z.
Variable alloc_count : StdioAnd5More.Monad.M St Z.
Variable own : list ptr -> assn St.

Definition ARG_MAX_LEN : Z := 131071.
Definition diag_ok (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a <= ARG_MAX_LEN
  | _ => True
  end.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec (own X) (drv_malloc n) (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p, mspec (own (p :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, diag_ok d -> mspec (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspec (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspec (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspec (own X) alloc_count (fun _ => own X).
Hypothesis Hrun : forall X cfg payload, zlength payload <= MAX_INPUT -> mspecP (own X) (run cfg payload) (fun _ => own X).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> own X s mo'.

Lemma own_after_node : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> own X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply Hown_fds; eauto.
Qed.

Definition rd_inv (X : list ptr) (st : rd_st) : assn St := fun s mo =>
  own (rd_buf st :: X) s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Definition rd_meas (st : @rd_st ptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

Lemma pow2_le_1024 : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof.
  intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
Qed.

Lemma read_loop_body_spec : forall X fd path st,
  zlength path <= ARG_MAX_LEN -> 0 <= fd ->
  mspec (rd_inv X st) (read_loop_body io drv_malloc drv_free read_stage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_inv X st' s mo /\ (rd_meas st' < rd_meas st)%nat
                       | inr RdExit => exists X', own X' s mo
                       | inr (RdDone buf content) => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros X fd path st Hpath Hfd. unfold read_loop_body.
  eapply mspec_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own X' s mo
                         | Some st1 => rd_inv X st1 s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspec_if_pre.
    - apply mspec_if_pre.
      + eapply mspec_seq; [eapply mspec_pre; [apply Hdiag; exact I|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact Ho.
      + apply mspec_pointwise. intros s0 mo0 [[(Ho0 & Hlen & k & Hk & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (pow2_le_1024 k Hk) as Hp.
        eapply mspec_bind. { eapply mspec_pre; [apply Hdm; lia|]. intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota.
        * apply mspec_pure. intros _. eapply mspec_seq.
          { eapply mspec_pre; [apply (Hdf (nb :: X) (rd_buf st))|].
            intros s mo Ho. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _. apply mspec_ret. intros s mo Ho. cbn. unfold rd_inv. cbn. splits; auto; try lia.
          exists (S k). split; [unfold MAX_INPUT in Hlt; assert (k <> 10)%nat by (intros ->; cbn in Hcap; lia); lia|].
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspec_seq; [apply Hdiag; exact I|]. intros _. apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact Ho.
    - apply mspec_ret. intros s mo [[Ho [Hlen Hk]] Hne]. apply Z.eqb_neq in Hne. split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspec_ret. intros s mo H. exact H. }
  apply mspec_pointwise. intros s1 mo1 ((Ho & Hlen & k & Hk & Hcap) & Hct & Hlt).
  pose proof (pow2_le_1024 k Hk) as Hp.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 < want <= want0 /\ want <= 65536).
  { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  apply mspec_bind with (Q1 := fun a s mo => s = s1 /\ own (rd_buf st1 :: X) s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= want end).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ want mo1 rsp mo' evs ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
    { destruct a as [e|bs]; [destruct Ha as [-> _]; reflexivity|].
      destruct Ha as (p & off & data & _ & _ & _ & ->). reflexivity. }
    split; [eapply own_after_node; eauto|].
    destruct a as [e|bs]; [exact I|]. destruct Ha as (p & off & data & _ & _ & -> & _).
    unfold zlength. pose proof (length_file_read_le_count data off want ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspec_seq. { eapply mspec_pre; [apply Hdiag; exact Hpath|]. intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspec_ret. intros s mo Ho'. exists (rd_buf st1 :: X). exact Ho'.
  - apply mspec_if; intros C.
    + apply mspec_ret. intros s mo (-> & Ho' & _). split; [exact Ho'|]. rewrite Hct. unfold MAX_INPUT in *. lia.
    + apply mspec_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. split; [exact Ho'|]. rewrite zlength_app, zlength_u8s, Hct. split; [lia|]. exists k. auto.
      * unfold rd_meas. cbn. rewrite zlength_app, zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

Lemma m_vmmaps_with_fds : forall f mo, m_vmmaps (with_fds f mo) = m_vmmaps mo.
Proof. reflexivity. Qed.

Lemma read_all_spec : forall X path, zlength path <= ARG_MAX_LEN ->
  mspec (own X) (read_all io drv_malloc drv_free read_stage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own X' s mo
                       | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT
                       end).
Proof.
  intros X path Hpath. unfold read_all.
  apply mspec_bind with (Q1 := fun r s mo => own X s mo /\ match r with SVal fd => 0 <= fd | SErr _ => True end).
  { apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { destruct a as [e|fd]; [destruct Ha as [-> _]; reflexivity|]. destruct Ha as (_ & _ & _ & ent & _ & ->). reflexivity. }
    split; [eapply own_after_node; eauto|]. destruct a as [e|fd]; [exact I|]. lia. }
  intros [e|fd]; cbn beta iota.
  - apply mspec_pure. intros _. eapply mspec_seq; [apply Hdiag; exact Hpath|]. intros _. apply mspec_ret. intros s mo Ho. exists X. exact Ho.
  - apply mspec_pure. intros Hfd. eapply mspec_bind; [apply Hdm; lia|]. intros [buf|]; cbn beta iota.
    2:{ eapply mspec_seq; [apply Hdiag; exact I|]. intros _. apply mspec_ret. intros s mo Ho. exists X. exact Ho. }
    apply mspec_pure. intros _.
    eapply mspec_bind.
    + eapply mspec_pre.
      * apply (mspec_loop (read_loop_body io drv_malloc drv_free read_stage fd path) (rd_inv X)
                 (fun r s mo => match r with RdExit => exists X', own X' s mo
                                | RdDone buf content => own (buf :: X) s mo /\ zlength content <= MAX_INPUT end)
                 rd_meas).
        { intros st. eapply mspec_post; [apply read_loop_body_spec; [exact Hpath| exact Hfd]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. split; [exact Ho|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspec_ret; intros s mo H; exact H|].
      apply mspec_pointwise. intros s1 mo1 [Ho1 Hlen].
      eapply mspec_bind with (Q1 := fun _ s mo => own (buf' :: X) s mo).
      * apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        assert (Hvm : m_vmmaps mo' = m_vmmaps mo1).
        { destruct a as [e|v]; [destruct Ha as (_ & -> & _); reflexivity|]. destruct Ha as (_ & _ & ->). reflexivity. }
        eapply own_after_node; eauto.
      * intros _. apply mspec_ret. intros s mo Ho. split; [exact Ho| exact Hlen].
Qed.

Lemma zlength_skipn_le : forall {A} n (l : list A), zlength (skipn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite length_skipn. lia. Qed.

Lemma exit_model_spec : forall code,
  mspecP (fun s mo => exists X, own X s mo) (exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model. eapply mspecP_seq with (R := fun s mo => exists X, own X s mo).
  - apply mspecP_exI. intros X. eapply mspecP_post; [apply mspec_mspecP; apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspecP_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverSpec.


Definition so_ok (so : stdout_st) : Prop := zlength (so_buf so) <= STDOUT_BUFSIZ.
Definition Gso : PState -> Model -> Prop := fun s _ => so_ok (ps_so s).

Lemma frame_ok_Gso : frame_ok Gso.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gso in *. rewrite Hso. exact H. Qed.

Definition GI (X : list bptr) : assn PState := OWN X Gso.

Lemma KL_fds : forall L pbrk mo mo',
  KL L pbrk mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hvm Hmi Hh. destruct K. constructor; try (rewrite Hvm); auto.
Qed.

Lemma GI_minv : forall X s mo, GI X s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo [(L & _ & K & _) _]. split; [exact (kl_minv _ _ _ K)| exact (kl_halt _ _ _ K)]. Qed.

Lemma GI_fds : forall X s mo mo', GI X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> GI X s mo'.
Proof.
  intros X s mo mo' [(L & Hc & K & Hi) [Hnd HG]] Hvm Hmi Hh. split; [|split; [exact Hnd| exact HG]].
  exists L. split; [exact Hc|]. split; [eapply KL_fds; eauto| exact Hi].
Qed.

Lemma GI_perm : forall X Y s mo, Permutation X Y -> GI X s mo -> GI Y s mo.
Proof. intros. eapply OWN_perm; eauto. Qed.

Lemma GI_after_node : forall X s mo n rsp mo' evs,
  GI X s mo -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo -> GI X s mo'.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hvm. destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hst) as [Hh' Hmi']. eapply GI_fds; eauto.
Qed.

Lemma GI_set_so : forall X s mo v, GI X s mo -> so_ok v -> GI X (set_so_ps v s) mo.
Proof. intros X s mo v H Hv. eapply OWN_other; [exact H|reflexivity|reflexivity| exact Hv]. Qed.

Lemma raw_malloc_GI : forall X n, 0 <= n ->
  mspec (GI X) (raw_malloc n) (fun r s mo => match r with Some p => GI (p :: X) s mo /\ n < 2^63 | None => GI X s mo end).
Proof. intros. apply raw_malloc_spec; [apply frame_ok_Gso| assumption]. Qed.
Lemma raw_free_GI : forall X p, mspec (GI (p :: X)) (raw_free p) (fun _ => GI X).
Proof. intros. apply raw_free_spec. apply frame_ok_Gso. Qed.

Lemma alloc_init_GI : forall X bm, mspec (GI X) (alloc_init bm) (fun _ => GI X).
Proof. intros X bm. unfold alloc_init, AsanProgDepsAnd2More.Adapter.target_alloc_init. apply mspec_ret. intros s mo H;
  exact H. Qed.
Lemma alloc_count_GI : forall X, mspec (GI X) alloc_count (fun _ => GI X).
Proof. intros X. unfold alloc_count, AsanProgDepsAnd2More.Adapter.target_alloc_count. apply mspec_ret. intros s mo H;
  exact H. Qed.

Lemma startup_GI : forall X, mspec (GI X) startup (fun _ => GI X).
Proof.
  intros X. unfold startup. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (GI_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. eapply GI_after_node; [exact Ho| exact Hst|].
  destruct Hmo as [[_ ->]|[_ ->]]; reflexivity.
Qed.


Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Lemma length_concat_to_bytes : forall iov, length (concat (map to_bytes iov)) = length (concat iov).
Proof. induction iov as [|a iov IH]; cbn; [reflexivity|]. rewrite !length_app, length_to_bytes, IH. reflexivity. Qed.

Lemma iov_total_eq : forall iov, iov_total iov = Z.of_nat (length (concat iov)).
Proof. intros. reflexivity. Qed.

Lemma iov_advance_shrinks : forall iov cnt, 1 <= cnt -> (0 < length (concat iov))%nat ->
  (length (concat (iov_advance iov cnt)) < length (concat iov))%nat.
Proof.
  intros iov cnt Hc Hpos. assert (1 <= Z.to_nat cnt)%nat by lia.
  destruct iov as [|a [|b rest]]; cbn in *.
  - lia.
  - rewrite !app_nil_r in *. rewrite length_skipn. lia.
  - rewrite !length_app in Hpos. destruct (Z.ltb_spec (zlength a) cnt); cbn; rewrite ?app_nil_r, ?length_app, ?length_skipn; unfold zlength in *.
    + assert (1 <= Z.to_nat (cnt - Z.of_nat (length a)))%nat by lia. lia.
    + lia.
Qed.

Lemma stdio_write_loop_GI : forall X fd fuel iov,
  (length (concat iov) < fuel)%nat -> Z.of_nat (length (concat iov)) < 2^63 ->
  mspec (GI X) (stdio_write_loop fuel fd iov) (fun _ => GI X).
Proof.
  intros X fd fuel. induction fuel as [|fuel IH]; intros iov Hf Hb; [lia|].
  cbn [stdio_write_loop].
  eapply mspec_bind with (Q1 := fun cnt s mo => GI X s mo /\
     ((length (concat iov) = 0%nat /\ cnt = 0) \/ 1 <= cnt <= Z.of_nat (length (concat iov)))).
  - apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_writev fd (map to_bytes iov) mo rsp mo' evs ltac:(rewrite length_concat_to_bytes; lia) Hst) as (k & Hdec & Hk & -> & _).
    rewrite length_concat_to_bytes in Hdec, Hk. exists k. rewrite iov_total_eq. split; [exact Hdec|]. split; [exact Ho| exact Hk].
  - intros cnt. apply mspec_if_pre.
    + apply mspec_ret. intros s mo [[H _] _]. exact H.
    + apply mspec_pointwise. intros s0 mo0 [[Ho Hk] Hne]. rewrite iov_total_eq in Hne. apply Z.eqb_neq in Hne.
      assert (1 <= cnt /\ (0 < length (concat iov))%nat) as [H1 H2] by (destruct Hk as [[? ?]|?]; lia).
      pose proof (iov_advance_shrinks iov cnt H1 H2).
      eapply mspec_pre; [apply IH; lia|]. intros s mo [-> ->]. exact Ho.
Qed.

Lemma stdio_write_GI : forall X fd buf s, zlength buf + zlength s <= WRITE_MAX ->
  mspec (GI X) (stdio_write fd buf s) (fun _ => GI X).
Proof.
  intros X fd buf s Hlen. unfold stdio_write.
  destruct (Z.ltb_spec WRITE_MAX (zlength buf + zlength s)); [lia|].
  assert (E : length (concat (match buf with [] => [s] | _ :: _ => [buf; s] end)) = (length buf + length s)%nat).
  { destruct buf; cbn; rewrite ?app_nil_r, ?length_app; cbn; lia. }
  apply stdio_write_loop_GI; rewrite E; unfold zlength, WRITE_MAX in *; lia.
Qed.

Lemma upd_so_GI : forall X f,
  mspec (fun s mo => GI X s mo /\ so_ok (f (ps_so s))) (upd_so ps_so set_so_ps f)
        (fun _ s mo => GI X s mo /\ exists so0, ps_so s = f so0).
Proof.
  intros X f. unfold upd_so. apply mspec_upd'. intros s mo [Ho Hok]. split; [apply GI_set_so; [exact Ho| exact Hok]|]. cbn. eauto.
Qed.

Lemma rd_so_GI : forall (X : list bptr) (P : assn PState), mspec P (rd_so ps_so) (fun so s mo => P s mo /\ so = ps_so s).
Proof.
  intros X P. unfold rd_so. eapply mspec_bind; [apply mspec_get|]. intros s0. apply mspec_ret.
  intros s mo [-> Ho]. split; [exact Ho| reflexivity].
Qed.

Lemma GI_so_ok : forall X s mo, GI X s mo -> so_ok (ps_so s).
Proof. intros X s mo H. exact (OWN_G _ _ _ _ H). Qed.

Definition PIECE_MAX : Z := 1048576.

Lemma stdout_stdio_write_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_stdio_write ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_stdio_write. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  eapply mspec_seq. { eapply mspec_pre; [apply stdio_write_GI; unfold PIECE_MAX, WRITE_MAX in *; lia|]. intros s' mo' [-> ->]; exact Ho. }
  intros _. eapply mspec_conseq; [apply upd_so_GI| |].
  - intros s' mo' Ho'. split; [exact Ho'|]. unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s' mo' [Ho' [so0 ->]]. split; [exact Ho'| reflexivity].
Qed.

Lemma stdout_writefn_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_writefn ps_so set_so_ps s) (fun _ s mo => GI X s mo /\ so_buf (ps_so s) = []).
Proof.
  intros X s Hs. unfold stdout_writefn. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->].
  eapply mspec_seq with (R := GI X).
  - destruct (so_first (ps_so s1)).
    + eapply mspec_seq.
      { eapply mspec_conseq; [apply upd_so_GI| |]; [intros s' mo' [-> ->]; split; [exact Ho| exact (GI_so_ok _ _ _ Ho)]| intros [] s' mo' [H _]; exact H]. }
      intros _. eapply mspec_bind with (Q1 := fun r s mo => GI X s mo /\ match r with SErr _ => True | SVal _ => False end).
      * apply mspec_sys. intros s' mo' Ho'. split; [exact I|]. intros rsp mo'' evs Hst.
        pose proof (nstep_dec_ioctl 1 TIOCGWINSZ mo' rsp mo'' evs Hst) as (Hdec & -> & _).
        eexists. split; [exact Hdec|]. split; [exact Ho'| exact I].
      * intros [e|v]; [| intros s' mo' [_ []]].
        eapply mspec_conseq; [apply upd_so_GI| |]; [intros s' mo' [H _]; split; [exact H| exact (GI_so_ok _ _ _ H)]| intros [] s' mo' [H _]; exact H].
    + apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
  - intros _. apply stdout_stdio_write_GI. exact Hs.
Qed.

Lemma zlength_firstn_le' : forall {A} n (l : list A), zlength (firstn n l) <= zlength l.
Proof. intros. unfold zlength. rewrite firstn_length. lia. Qed.

Lemma stdout_towrite_GI : forall X, mspec (GI X) (stdout_towrite ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_towrite. eapply mspec_conseq; [apply upd_so_GI| |].
  - intros s mo Ho. split; [exact Ho|]. pose proof (GI_so_ok _ _ _ Ho) as Hok. destruct (so_active (ps_so s)); [exact Hok|].
    unfold so_ok, zlength, STDOUT_BUFSIZ; cbn; lia.
  - intros [] s mo [H _]; exact H.
Qed.

Lemma stdout_fwritex_GI : forall X s, zlength s <= PIECE_MAX ->
  mspec (GI X) (stdout_fwritex ps_so set_so_ps s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stdout_fwritex.
  eapply mspec_seq; [apply stdout_towrite_GI|]. intros _.
  eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. pose proof (GI_so_ok _ _ _ Ho) as Hok. unfold so_ok, STDOUT_BUFSIZ in Hok.
  apply mspec_if; intros C1.
  { eapply mspec_conseq; [apply stdout_writefn_GI; exact Hs| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H]. }
  apply Z.ltb_ge in C1.
  destruct (so_lbf_nl (ps_so s1)).
  - set (i := after_last_nl s).
    eapply mspec_seq with (R := fun s' mo => GI X s' mo /\ zlength (so_buf (ps_so s')) + zlength (skipn (Z.to_nat i) s) <= STDOUT_BUFSIZ).
    + destruct (0 <? i).
      * eapply mspec_conseq; [apply stdout_writefn_GI; pose proof (zlength_firstn_le' (Z.to_nat i) s); lia| intros s' mo' [-> ->]; exact Ho|].
        intros [] s' mo' [H Hb]. split; [exact H|]. rewrite Hb. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold zlength, STDOUT_BUFSIZ in *; cbn; lia.
      * apply mspec_ret. intros s' mo' [-> ->]. split; [exact Ho|]. pose proof (zlength_skipn_le (Z.to_nat i) s). unfold STDOUT_BUFSIZ in *; lia.
    + intros _. eapply mspec_conseq; [apply upd_so_GI| |]; [| intros [] s' mo' [H _]; exact H].
      intros s' mo' [H Hb]. split; [exact H|]. unfold so_ok. cbn. rewrite zlength_app. exact Hb.
  - eapply mspec_conseq; [apply upd_so_GI| |]; [| intros [] s' mo' [H _]; exact H].
    intros s' mo' [-> ->]. split; [exact Ho|]. unfold so_ok. cbn. rewrite zlength_app. unfold STDOUT_BUFSIZ in *; lia.
Qed.

Lemma out_pieces_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (out_pieces ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. induction Hps as [|p ps Hp Hps IH]; cbn [out_pieces].
  - apply mspec_ret. intros s mo H; exact H.
  - eapply mspec_seq; [apply stdout_fwritex_GI; exact Hp|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stdout_vprintf ps_so set_so_ps ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stdout_vprintf. eapply mspec_seq; [apply stdout_towrite_GI|]. intros _. apply out_pieces_GI. exact Hps.
Qed.

Lemma stdout_exit_flush_GI : forall X, mspec (GI X) (stdout_exit_flush ps_so set_so_ps) (fun _ => GI X).
Proof.
  intros X. unfold stdout_exit_flush. eapply mspec_bind; [apply (rd_so_GI X)|]. intros so.
  apply mspec_pointwise. intros s1 mo1 [Ho ->]. destruct (0 <? _).
  - eapply mspec_conseq; [apply stdout_writefn_GI; unfold zlength, PIECE_MAX; cbn; lia| intros s' mo' [-> ->]; exact Ho| intros [] s' mo' [H _]; exact H].
  - apply mspec_ret. intros s' mo' [-> ->]; exact Ho.
Qed.

Lemma stderr_pieces_GI : forall X ps buf, zlength buf <= INTERNAL_BUFSIZ -> Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stderr_pieces buf ps) (fun buf' s mo => GI X s mo /\ zlength buf' <= INTERNAL_BUFSIZ).
Proof.
  intros X ps. induction ps as [|p ps IH]; intros buf Hbuf Hps; cbn [stderr_pieces].
  - apply mspec_ret. intros s mo H. auto.
  - inversion Hps; subst. unfold INTERNAL_BUFSIZ, PIECE_MAX in *. apply mspec_if; intros C.
    + eapply mspec_seq; [apply stdio_write_GI; unfold zlength, WRITE_MAX in *; lia|]. intros _. apply IH; [unfold zlength; cbn; lia| assumption].
    + apply Z.ltb_ge in C. apply IH; [rewrite zlength_app; lia| assumption].
Qed.

Lemma stderr_fprintf_GI : forall X ps, Forall (fun p => zlength p <= PIECE_MAX) ps ->
  mspec (GI X) (stderr_fprintf ps) (fun _ => GI X).
Proof.
  intros X ps Hps. unfold stderr_fprintf. eapply mspec_bind; [apply stderr_pieces_GI; [unfold zlength, INTERNAL_BUFSIZ; cbn; lia| exact Hps]|].
  intros buf. apply mspec_pointwise. intros s1 mo1 [Ho Hb]. unfold INTERNAL_BUFSIZ in Hb.
  eapply mspec_pre; [apply stdio_write_GI; unfold zlength, WRITE_MAX in *; cbn; lia|]. intros s mo [-> ->]; exact Ho.
Qed.

Lemma stderr_fwrite_GI : forall X s, zlength s <= PIECE_MAX -> mspec (GI X) (stderr_fwrite s) (fun _ => GI X).
Proof.
  intros X s Hs. unfold stderr_fwrite. apply mspec_if; intros _; [|apply mspec_ret; intros s0 mo H; exact H].
  apply stdio_write_GI. unfold zlength, PIECE_MAX, WRITE_MAX in *; cbn; lia.
Qed.

Lemma s_diag_GI : forall X d, diag_ok d -> mspec (GI X) (s_diag d) (fun _ => GI X).
Proof.
  intros X d Hd. unfold s_diag. destruct d; cbn in Hd; unfold ARG_MAX_LEN in *.
  all: try (apply stderr_fprintf_GI; repeat constructor; unfold zlength, PIECE_MAX in *; cbn; lia).
  all: apply stderr_fwrite_GI; unfold zlength, PIECE_MAX; cbn; lia.
Qed.

Lemma fmt_u_length : forall fuel n acc, (length (digits_aux fuel n acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|fuel IH]; intros n acc; cbn [digits_aux]; [lia|].
  destruct (n =? 0); [cbn; lia|]. etransitivity; [apply IH|]. cbn. lia.
Qed.

Lemma pieces_pct_d_short : forall v, Forall (fun p => zlength p <= PIECE_MAX) (pieces_pct_d v).
Proof.
  intros v. unfold pieces_pct_d, fmt_u.
  pose proof (fmt_u_length 20 v []) as L1. pose proof (fmt_u_length 20 (- v) []) as L2. cbn [length] in L1, L2.
  destruct (v =? 0); [|destruct (v <? 0)]; repeat constructor; unfold zlength, PIECE_MAX; cbn [length]; lia.
Qed.

Lemma s_emit_GI : forall X v, mspec (GI X) (s_emit ps_so set_so_ps v) (fun _ => GI X).
Proof. intros X v. unfold s_emit. apply stdout_vprintf_GI. apply pieces_pct_d_short. Qed.

(* the start model is with_vdso of init_model (TopLevel mo0), for any vDSO run v; + the image bound, mmap_base_min <=
   mbase and the channel reader (the facts KLink KL_init takes, as LB_Init QI_init). The KL launch proof is KLink
   KL_init. *)
Lemma GI_init : forall segs brk0 mbase sp lim inp atop v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  in_channel_reader inp = true ->
  GI [] (ps_init (reservedZ segs) atop) (with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
Proof.
  intros segs brk0 mbase sp lim inp atop v Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr. unfold GI, OWN.
  pose proof alloc_ceiling_lo_val as Hclo.
  assert (Hat : 0 < atop <= atop_hi) by (unfold atop_hi, sp_window_lo, sp_window_hi, stack_max_size in *; lia).
  split; [|split; [apply List.NoDup_nil| unfold Gso, so_ok; cbn [ps_so ps_init so_buf stdout_init]; unfold zlength, STDOUT_BUFSIZ; cbn; lia]].
  exists (led_init (reservedZ segs) atop). split; [apply creach_init; exact Hat|]. split; [|intros c []].
  apply KL_with_vdso.
  exact (KL_init segs brk0 mbase sp lim inp (reservedZ segs) atop _ eq_refl Hvb Hpos Hsp Eatop Hceil Hlow Hmb Hrdr).
Qed.


Lemma argv_Z_short : forall argv, valid_argv argv -> Forall (fun a => zlength a <= ARG_MAX_LEN) (argv_Z argv).
Proof.
  intros argv (_ & _ & HF & _). unfold argv_Z. apply Forall_map. eapply Forall_impl; [|exact HF].
  intros a Ha. unfold zlength, ARG_MAX_LEN in *. rewrite length_map. lia.
Qed.
End ModelInv.

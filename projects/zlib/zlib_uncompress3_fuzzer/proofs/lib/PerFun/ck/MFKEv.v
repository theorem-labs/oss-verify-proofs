(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/KEv.v (lines 256-270, 397-452, 513-547,
   606-691, 694-787, 911-973, 984-1108, 1132-1252, 1276-1430, 1436-1455, 1464-1481, 1547-1605) at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: the allocator's kernel events and malloc and free over the may-fail node
   relation, each name with the suffix _mf; nstep_mmap_fixed_inv_mf proves the MAP_FIXED guard's ENOMEM arm and
   ev_munmap_ok_mf admits munmap's ENOMEM, with their proofs changed to match; its comments reworded; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); the Require of MFNodes
   removed, as another of its Requires already loads it (the Import of MFNodes kept). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   7 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/MFKEv.v, SHA-256
   7d5e4872575e8ad7bc1b4a9d2ae014d55323d778c714a48a345cf65d18d21f47; the target's name and the library's path; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/MFKEv.v, SHA-256
   a2b58b4d1622fa5d3f07a0bf5adf9954cdf0649f6595cd21258160285fb93aa7; with the module paths of this target. *)
(** * ck/MFKEv: [Spec/KEv]'s kernel events over [MFNodes.nstep_mf]

    The mallocng proofs (the modules [MI_*] of [Spec/], [KInv], [KLink]) are over the
    abstract event tree and do not name the node relation.  [Spec/KEv]
    links each event to its node; this file is that link over [nstep_mf]
    and [MFSafe.mspec_mf], so every answer the may-fail setting allows is
    covered.  Each lemma is [Spec/KEv]'s with the same proof, except:
    - [nstep_mmap_fixed_inv_mf]: the guard page's MAP_FIXED mmap may answer
      ENOMEM with its range kept ([FxKept]) or lost ([FxLost]); [Spec/KEv]
      rules the arm out through the forced filter.
      [ev_mmap_fixed_ok_mf] keeps the ledger in both cases.
    - [ev_munmap_ok_mf]: munmap may answer ENOMEM as well as EINVAL.

    [raw_malloc_spec_mf] and [raw_free_spec_mf] are what the driver reads.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree MallocAnd3More KInv KStepAnd2More RSimAnd8More KEv.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe STree MallocAnd3More.Malloc KInv KStepAnd2More.KStep
  KStepAnd2More.PState RSimAnd8More.KLink KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require
  MallocngStepsAndInvariant_AllocMeta.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require MayFailSetting.
Import MayFailSetting.MFNodes MayFailSetting.MFSafe
  MayFailSetting.MFDecode.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma nstep_brk_inv_mf : forall req mo rsp mo' evs,
  nstep_mf (NBrk req) mo rsp mo' evs ->
  let h := m_vmmaps mo in
  exists r, brk_r_ok mo (Z_to_bv 64 req) r = true
    /\ mo' = with_brk_next mo (Z_to_bv 64 req) r
    /\ rsp = mkEffectU r [] (brk_zeros (Z_to_bv 64 req) r (vm_brk h)) (brk_unmaps r (vm_brk h)) [] []
    /\ evs = [].
Proof.
  intros req mo rsp mo' evs H. apply -> nstep_brk_iff_mf in H. destruct rsp as [r ws zs us cs ci]. unfold check_brk in H.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (brk_r_ok mo (Z_to_bv 64 req) r) eqn:E1; [|discriminate].
  destruct (listNN_eqb zs _) eqn:E2; [|discriminate]. destruct (listNN_eqb us _) eqn:E3; [|discriminate].
  cbn [andb] in H. inversion H; subst. apply listNN_eqb_eq in E2. apply listNN_eqb_eq in E3. subst.
  exists r. split; [exact E1|]. repeat split; reflexivity.
Qed.

Lemma nstep_mmap_fixed_inv_mf : forall a mo rsp mo' evs,
  let h := m_vmmaps mo in
  let aw := Z_to_bv 64 a in let n := Z_to_bv 64 PGSZ in
  0 < a -> a + PGSZ <= alloc_top h -> a mod 4096 = 0 ->
  region_free (vm_reserved h) aw n = true -> map_contains (vm_maps h) aw n = true ->
  nstep_mf (NMmap a PGSZ PROT_NONE MAPFX) mo rsp mo' evs ->
  evs = [] /\ vm_only mo mo' /\
  exists x, dec_mmap_fixed a PGSZ rsp = Some x /\
  match x with
  | FxKept e => e = ENOMEM /\ mo' = mo
  | FxDone => m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (vm_maps h)
                                         ((aw, n) :: maps_subtract (vm_noaccess h) a (a + PGSZ))
                                         (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  | FxLost e => e = ENOMEM /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved h)
                                           (maps_subtract (vm_maps h) a (a + PGSZ))
                                           (maps_subtract (vm_noaccess h) a (a + PGSZ))
                                           (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h)
  end.
Proof.
  intros a mo rsp mo' evs h aw n Ha Hc Hal Hrf Hmc H.
  pose proof (alloc_top_lt64 h) as Hcl.
  pose proof (nstep_mm_vm_only_mf (NMmap a PGSZ PROT_NONE MAPFX) mo rsp mo' evs I H) as [Hv ->]. split; [reflexivity|]. split; [exact Hv|].
  apply -> nstep_mmap_iff_mf in H. destruct H as [_ H]. destruct rsp as [r ws zs us cs ci]. unfold check_mmap in H.
  rewrite w_is0_lit in H by (unfold PGSZ; lia). change (PGSZ =? 0) with false in H.
  change (mmap_off_aligned_b (Z_to_bv 64 0)) with true in H. change (mmap_anon_b (Z_to_bv 64 MAPFX)) with true in H. cbn [negb] in H.
  change (mmap_modeled_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false in H.
  change (mmap_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false in H.
  change (mmap_fixed_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with true in H.
  cbv iota beta in H. fold aw h in H. rewrite (unsigned_lit PGSZ) in H by (unfold PGSZ; lia).
  change (page_round_up_Z PGSZ) with PGSZ in H. fold n in H.
  assert (Haw : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia). rewrite Haw in H.
  replace (two_pow_64 <=? a + PGSZ) with false in H by (symmetry; apply Z.leb_gt; unfold two_pow_64, PGSZ in *; lia).
  replace (a + PGSZ <=? alloc_top h) with true in H by (symmetry; apply Z.leb_le; lia). cbn [negb] in H.
  rewrite page_size_eq, Hal in H. cbn [Z.eqb negb] in H.
  replace (0 <? a) with true in H by (symmetry; apply Z.ltb_lt; lia). cbn [negb] in H.
  cbv zeta in H. fold n in H. rewrite Hrf, Hmc in H. cbn [andb] in H.
  assert (Hn : bv_unsigned n = PGSZ) by (subst n; apply unsigned_lit; unfold PGSZ; lia). rewrite Hn in H.
  change (mmap_len PGSZ) with PGSZ. fold n.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|destruct us; discriminate]. destruct ci; [|destruct us; discriminate].
  case_errno_in_eqn H Herr.
  { (* the may-fail setting admits the injected ENOMEM, with the range kept or lost *)
    errno_enomem Herr. try subst r.
    destruct us as [|u us].
    - injection H as <-. exists (FxKept ENOMEM). split; [|split; reflexivity].
      unfold dec_mmap_fixed. rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
    - destruct (listNN_eqb (u :: us) [(aw, n)]) eqn:E; [|discriminate]. apply listNN_eqb_eq in E. rewrite E in *.
      injection H as <-.
      exists (FxLost ENOMEM). split.
      + unfold dec_mmap_fixed. change (mmap_len PGSZ) with PGSZ. fold aw n. rewrite !bv_eqb_refl. cbn [andb].
        rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
      + split; [reflexivity|]. rewrite m_vmmaps_with_mmap_destroyed. unfold mmap_fixed_destroyed_next.
        rewrite Haw, Hn. reflexivity. }
  clear Haw Hn.
  cbn [andb] in H.
  - destruct (bv_eqb r aw && listNN_eqb us [(aw, n)]) eqn:E; [|discriminate]. inversion H; subst.
    apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply listNN_eqb_eq in E2. subst r us.
    exists FxDone. split; [|reflexivity].
    unfold dec_mmap_fixed. subst aw n. rewrite !bv_eqb_refl. cbn [andb].
    change (mmap_len PGSZ) with PGSZ. rewrite ?bv_eqb_refl. cbn [andb].
    rewrite errno_of_lit by (unfold PGSZ in *; lia). reflexivity.
Qed.

(* The last two fields of KL (Spec/RSimAnd8More.KLink) are about the reserved list: kl_mres (every mapping is free of
   it) and kl_vin (the vDSO pair is in it). *)

Lemma ev_brk0_ok_mf : forall L G s0, frame_ok G -> ld_brk L = BPUntried ->
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (r <- msys (NBrk 0) dec_brk0 ;; mupd (set_brk_ps r) ;;; mret r)
        (ev_step_post L (EBrk 0) G s0).
Proof.
  intros L G s0 HG Hph.
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NBrk 0) dec_brk0 _ (fun r s mo => s = s0 /\ G s mo /\ brk0_answer_ok r = true /\ KL (set_brkph (BPQueried r) L) r mo)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    pose proof (nstep_dec_brk0_mf _ _ _ _ Hst) as (_ & Hdec & Hvo & Hbrk).
    pose proof (nstep_brk_inv_mf _ _ _ _ _ Hst) as (r & Hr & Emo' & _ & _).
    apply brk_r_ok_query in Hr. subst r. rewrite with_brk_next_noshrink in Emo' by lia.
    pose proof (brk_model_next_query (m_vmmaps mo)) as (E1 & E2 & E3 & E4 & E5).
    exists (bv_unsigned (vm_brk (m_vmmaps mo))). split; [exact Hdec|].
    assert (HK' : KL L (ps_brk s0) mo').
    { eapply KL_vm_eq; [exact HK| exact Hmi'| exact Hh'| | | | | | exact (vm_only_init_sp _ _ Hvo)| exact Hvo]; rewrite Emo', m_vmmaps_with_vmmaps; assumption. }
    pose proof (kl_phase _ _ _ HK') as Kph. rewrite Hph in Kph. destruct Kph as [Ebrk Ereg].
    pose proof (kl_start _ _ _ HK') as (S1 & S2 & S3 & S4).
    splits.
    - reflexivity.
    - eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs].
    - unfold brk0_answer_ok. rewrite <- Hbrk, Ebrk. pose proof (bv_unsigned_in_range 64 (vm_start_brk (m_vmmaps mo'))) as R. unfold bv_modulus in R.
      unfold TWO64. rewrite (proj2 (Z.ltb_lt 0 _)) by lia. rewrite S2, Z.eqb_refl. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
    - eapply KL_rephase; [exact HK'|]. cbn [phase_inv]. rewrite <- Hbrk, Ebrk. splits; auto. }
  intros r. cbn beta. eapply mspec_bind_mf.
  { apply mspec_upd_mf. }
  intros []. apply mspec_ret_mf. intros s mo (s1 & -> & -> & HGs & Hans & HK). unfold ev_step_post. cbn [ps_brk set_brk_ps ps_m ps_fa ps_so answer_ok event_post Z.eqb].
  splits; auto. eapply (HG s0); [reflexivity|reflexivity| apply vm_only_refl| exact HGs].
Qed.

Lemma mspec_get_bind_eq_mf {St A} (s0 : St) (P : assn St) (f : St -> StdioAnd5More.Monad.M St A) Q :
  mspec_mf (fun s mo => s = s0 /\ P s mo) (f s0) Q -> mspec_mf (fun s mo => s = s0 /\ P s mo) (x <- mget ;; f x) Q.
Proof. intros H s mo [-> HP]. unfold mbind, mget. cbn. apply H. auto. Qed.

Lemma ev_brk_grow1_ok_mf : forall L G s0 cur, frame_ok G -> ld_brk L = BPQueried cur ->
  let req := round_up_pg cur + 2 * PGSZ in
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (s <- mget ;; a <- msys (NBrk req) (dec_brk (ps_brk s) req) ;;
         match a with BrkGrown => mupd (set_brk_ps req) ;;; mret req | BrkSame => mret (ps_brk s) end)
        (ev_step_post L (EBrk req) G s0).
Proof.
  intros L G s0 cur HG Hph req. pose proof alloc_ceiling_lt as Hcl.
  apply mspec_get_bind_eq_mf.
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NBrk req) (dec_brk (ps_brk s0) req) _
             (fun a s mo => s = s0 /\ G s mo /\ (req <> cur /\ 0 < req) /\ ps_brk s0 = cur /\
                match a with
                | BrkGrown => KL (set_brkph (BPGuard cur) L) req mo /\ lbrk_pages_ok L (round_up_pg cur) (2 * PGSZ) = true
                | BrkSame => KL (set_brkph BPDead L) cur mo
                end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg).
    pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
    assert (Hreq : req = cur + 2 * PGSZ). { subst req. rewrite round_up_pg_aligned; [reflexivity|]. rewrite Ecur. exact S2. }
    pose proof (nstep_brk_inv_mf _ _ _ _ _ Hst) as (r & Hr & Emo' & _ & _).
    pose proof (nstep_dec_brk_mf req mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(unfold PGSZ in *; lia) Hst) as (_ & Hvo & a & Hdec & Ha).
    set (h := m_vmmaps mo) in *.
    rewrite Ebrk in Hdec. rewrite Epbrk. exists a. split; [exact Hdec|].
    split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    split; [unfold PGSZ in *; lia|]. split; [reflexivity|].
    apply brk_r_ok_grow in Hr; [| fold h; lia| fold h; unfold PGSZ in *; lia].
    pose proof (brk_model_next_same h (Z_to_bv 64 req)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (brk_model_next_grown h req ltac:(lia) ltac:(unfold PGSZ in *; lia)
                  ltac:(rewrite Ebrk, Ecur; exact S2)
                  ltac:(rewrite Hreq, Ecur; unfold PGSZ in *; rewrite Z.add_mod, S2 by lia; reflexivity))
      as (P1 & P2 & P3 & P4 & P5).
    destruct a.
    -
      destruct Hr as [-> | [-> Hgo]]; rewrite with_brk_next_noshrink in Emo' by (fold h; rewrite ?unsigned_lit by (unfold PGSZ in *; lia); lia).
      { exfalso. rewrite Emo' in Ha. rewrite m_vmmaps_with_vmmaps in Ha. rewrite Q5 in Ha.
        apply (f_equal bv_unsigned) in Ha. rewrite unsigned_lit in Ha by (unfold PGSZ in *; lia). lia. }
      apply brk_grow_ok_facts in Hgo; [| fold h; lia| fold h; unfold PGSZ in *; lia| fold h; rewrite Ebrk, Ecur; exact S2| rewrite Hreq, Ecur; unfold PGSZ in *; rewrite Z.add_mod, S2 by lia; reflexivity].
      destruct Hgo as [Hceil Hrf].
      assert (HPG : lbrk_pages_ok L (round_up_pg cur) (2 * PGSZ) = true).
      { rewrite round_up_pg_aligned by (rewrite Ecur; unfold PGSZ in S2; exact S2).
        apply (KL_lbrk_pages_ok L (ps_brk s0) mo cur (2 * PGSZ) HK); [lia| unfold PGSZ; lia| lia| | intros b l Hb; rewrite Ereg in Hb; discriminate].
        replace cur with (bv_unsigned (vm_brk h)) at 1 by exact Ebrk. replace (Z_to_bv 64 (2 * PGSZ)) with (Z_to_bv 64 (req - bv_unsigned (vm_brk h))) by (f_equal; lia). exact Hrf. }
      rewrite Z_to_bv_bv_unsigned in Hrf.
      assert (Hn : bv_unsigned (Z_to_bv 64 (req - bv_unsigned (vm_brk h))) = 2 * PGSZ) by (rewrite unsigned_lit; unfold PGSZ in *; lia).
      split; [|exact HPG].
      (* kl_mres is proved at the end of this branch; the automatic steps below prove kl_vin *)
      kl_open HK. constructor; rewrite ?Emo', ?m_vmmaps_with_vmmaps; cbn [set_brkph ld_resv ld_groups ld_metas ld_brkreg ld_brk ld_live ld_atop];
        rewrite ?P1, ?P2, ?P3, ?P4, ?P5; auto.
      all: try (katop Katop).
      all: try (rewrite (vm_only_kernel _ _ Hvo); exact Kvin).  (* kl_vin where auto left it *)
      + apply vmwf_cons; [exact Kwf| rewrite Hn; unfold PGSZ in *; lia| eapply region_free_app_r; exact Hrf].
      + rewrite unsigned_lit by (unfold PGSZ in *; lia). splits; try lia; auto.
      + intros b l Hin. specialize (Kgr b l Hin). unfold brk_disj in *. cbn. intuition auto with datatypes.
      + intros b l k Hin. specialize (Kme b l k Hin). unfold brk_disj in *. cbn. intuition auto with datatypes.
      + intros b l Hb. rewrite Ereg in Hb. discriminate.
      + rewrite unsigned_lit by (unfold PGSZ in *; lia). splits; auto; try lia.
        * exists (vm_brk h, Z_to_bv 64 (req - bv_unsigned (vm_brk h))). split; [left; reflexivity|]. rewrite elo_pair, ehi_pair, Hn. lia.
        * intros b l Hin. pose proof (went_In_bounds _ _ _ b l (mkKL _ _ _ Kminv Khalt Kwf Kresv Krt Kstart Kgr Kme Kdis Kreg Kph Katop Kmres Kvin) (or_introl Hin)) as (B1 & B2 & B3 & B4 & B5 & B6).
          pose proof (region_free_disj _ _ _ _ (region_free_app_r _ _ _ _ Hrf) B4) as D. rewrite B5, B6, Hn in D. fold h in D. lia.
        * intros b l k Hin. pose proof (went_In_bounds _ _ _ b l (mkKL _ _ _ Kminv Khalt Kwf Kresv Krt Kstart Kgr Kme Kdis Kreg Kph Katop Kmres Kvin) (or_intror (ex_intro _ k Hin))) as (B1 & B2 & B3 & B4 & B5 & B6).
          pose proof (region_free_disj _ _ _ _ (region_free_app_r _ _ _ _ Hrf) B4) as D. rewrite B5, B6, Hn in D. fold h in D. lia.
      + (* kl_mres: the new brk pages are free of the reserved list (Hrf); the old maps keep Kmres *)
        intros e He. destruct He as [<-|He]; [cbn [fst snd]; eapply region_free_app_l; exact Hrf| exact (Kmres e He)].
        (* kl_vin is closed by auto above: brk changes neither the kernel build nor vdso_top *)
    -
      destruct Hr as [-> | [-> Hgo]]; rewrite with_brk_next_noshrink in Emo' by (fold h; rewrite ?unsigned_lit by (unfold PGSZ in *; lia); lia).
      2:{ exfalso. rewrite Emo' in Ha. rewrite m_vmmaps_with_vmmaps in Ha. rewrite P5 in Ha.
          apply (f_equal bv_unsigned) in Ha. rewrite unsigned_lit in Ha by (unfold PGSZ in *; lia). lia. }
      apply KL_dead with (pbrk := ps_brk s0). eapply KL_vm_eq; [exact HK| exact Hmi'| exact Hh'| | | | | | exact (vm_only_init_sp _ _ Hvo)| exact Hvo]; rewrite Emo', m_vmmaps_with_vmmaps; assumption. }
  intros a. cbn beta. destruct a.
  - eapply mspec_bind_mf; [apply mspec_upd_mf|]. intros []. apply mspec_ret_mf.
    intros s mo (s1 & -> & -> & HGs & [Hne Hpos] & Ecur & [HK HPG]). unfold ev_step_post.
    cbn [ps_brk set_brk_ps ps_m ps_fa ps_so answer_ok event_post].
    replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Hph, Z.eqb_refl.
    splits; auto.
    + unfold brk_answer_ok. rewrite Z.eqb_refl, HPG. reflexivity.
    + eapply (HG s0); [reflexivity|reflexivity| apply vm_only_refl| exact HGs].
  - apply mspec_ret_mf. intros s mo (-> & HGs & [Hne Hpos] & Ecur & HK). unfold ev_step_post.
    cbn [answer_ok event_post].
    replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Hph, Ecur.
    replace (cur =? req) with false by (symmetry; apply Z.eqb_neq; lia).
    splits; auto. unfold brk_answer_ok. rewrite Z.eqb_refl, orb_true_r. reflexivity.
Qed.

Lemma ev_brk_grow2_ok_mf : forall L G s0 b l, frame_ok G -> ld_brk L = BPLive -> ld_brkreg L = Some (b, l) ->
  let req := b + l + PGSZ in
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (s <- mget ;; a <- msys (NBrk req) (dec_brk (ps_brk s) req) ;;
         match a with BrkGrown => mupd (set_brk_ps req) ;;; mret req | BrkSame => mret (ps_brk s) end)
        (ev_step_post L (EBrk req) G s0).
Proof.
  intros L G s0 b l HG Hph Ereg req. pose proof alloc_ceiling_lt as Hcl.
  apply mspec_get_bind_eq_mf.
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NBrk req) (dec_brk (ps_brk s0) req) _
             (fun a s mo => s = s0 /\ G s mo /\ (req <> b + l /\ 0 < req) /\ ps_brk s0 = b + l /\
                match a with
                | BrkGrown => KL (set_brkreg (Some (b, l + PGSZ)) L) req mo /\ lbrk_pages_ok L (b + l) PGSZ = true
                | BrkSame => KL (set_brkph BPDead L) (b + l) mo
                end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (b' & l' & Ereg' & Ebrk & Epbrk).
    rewrite Ereg in Ereg'. injection Ereg' as <- <-.
    pose proof (kl_brkreg _ _ _ HK b l Ereg) as (R1 & R2 & R3 & R4 & R5 & Rcov).
    pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
    pose proof (nstep_brk_inv_mf _ _ _ _ _ Hst) as (r & Hr & Emo' & _ & _).
    pose proof (nstep_dec_brk_mf req mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(unfold PGSZ in *; lia) Hst) as (_ & Hvo & a & Hdec & Ha).
    set (h := m_vmmaps mo) in *.
    rewrite Ebrk in Hdec. rewrite Epbrk. exists a. split; [exact Hdec|].
    split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    split; [unfold PGSZ in *; lia|]. split; [reflexivity|].
    apply brk_r_ok_grow in Hr; [| fold h; lia| fold h; unfold PGSZ in *; lia].
    pose proof (brk_model_next_same h (Z_to_bv 64 req)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (brk_model_next_grown h req ltac:(lia) ltac:(unfold PGSZ in *; lia)
                  ltac:(rewrite Ebrk; unfold PGSZ in *; rewrite Z.add_mod, R2, R4 by lia; reflexivity)
                  ltac:(subst req; unfold PGSZ in *; rewrite Z.add_mod, (Z.add_mod b l), R2, R4 by lia; reflexivity))
      as (P1 & P2 & P3 & P4 & P5).
    destruct a.
    -
      destruct Hr as [-> | [-> Hgo]]; rewrite with_brk_next_noshrink in Emo' by (fold h; rewrite ?unsigned_lit by (unfold PGSZ in *; lia); lia).
      { exfalso. rewrite Emo' in Ha. rewrite m_vmmaps_with_vmmaps in Ha. rewrite Q5 in Ha.
        apply (f_equal bv_unsigned) in Ha. rewrite unsigned_lit in Ha by (unfold PGSZ in *; lia). lia. }
      apply brk_grow_ok_facts in Hgo; [| fold h; lia| fold h; unfold PGSZ in *; lia| fold h; rewrite Ebrk; unfold PGSZ in *; rewrite Z.add_mod, R2, R4 by lia; reflexivity| subst req; unfold PGSZ in *; rewrite Z.add_mod, (Z.add_mod b l), R2, R4 by lia; reflexivity].
      destruct Hgo as [Hceil Hrf].
      assert (HPG : lbrk_pages_ok L (b + l) PGSZ = true).
      { apply (KL_lbrk_pages_ok L (ps_brk s0) mo (b + l) PGSZ HK); [lia| unfold PGSZ; lia| fold h in Hceil; subst req; lia| |].
        - replace (b + l) with (bv_unsigned (vm_brk h)) at 1 by exact Ebrk. replace (Z_to_bv 64 PGSZ) with (Z_to_bv 64 (req - bv_unsigned (vm_brk h))) by (f_equal; lia). exact Hrf.
        - intros b1 l1 E. rewrite Ereg in E. injection E as <- <-. split; [exact R4| left; lia]. }
      rewrite Z_to_bv_bv_unsigned in Hrf.
      assert (Hn : bv_unsigned (Z_to_bv 64 (req - bv_unsigned (vm_brk h))) = PGSZ) by (rewrite unsigned_lit; unfold PGSZ in *; lia).
      pose proof (fun b0 l0 H => went_In_bounds _ _ _ b0 l0 HK H) as WB.
      split; [|exact HPG].
      kl_open HK. constructor; rewrite ?Emo', ?m_vmmaps_with_vmmaps; cbn [set_brkreg ld_resv ld_groups ld_metas ld_brkreg ld_brk ld_live ld_atop];
        rewrite ?P1, ?P2, ?P3, ?P4, ?P5; auto.
      all: try (katop Katop).
      all: try (rewrite (vm_only_kernel _ _ Hvo); exact Kvin).  (* kl_vin where auto left it *)
      + apply vmwf_cons; [exact Kwf| rewrite Hn; unfold PGSZ in *; lia| eapply region_free_app_r; exact Hrf].
      + rewrite unsigned_lit by (unfold PGSZ in *; lia). splits; try lia; auto.
      + intros b0 l0 Hin. pose proof (WB b0 l0 (or_introl Hin)) as (B1 & B2 & B3 & B4 & B5 & B6).
        pose proof (region_free_disj _ _ _ _ (region_free_app_r _ _ _ _ Hrf) B4) as D. rewrite B5, B6, Hn in D. fold h in D.
        specialize (Kgr b0 l0 Hin). destruct Kgr as ([G0 G1] & G2 & G3 & G4 & G5 & G6). splits; try assumption; try (right; assumption).
        unfold brk_disj in *. cbn. intros b1 l1 E. injection E as <- <-. specialize (G6 b l Ereg). clear -G6 D Ebrk B2. lia.
      + intros b0 l0 k Hin. pose proof (WB b0 l0 (or_intror (ex_intro _ k Hin))) as (B1 & B2 & B3 & B4 & B5 & B6).
        pose proof (region_free_disj _ _ _ _ (region_free_app_r _ _ _ _ Hrf) B4) as D. rewrite B5, B6, Hn in D. fold h in D.
        specialize (Kme b0 l0 k Hin). destruct Kme as ([G0 G1] & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9). splits; try assumption; try (right; assumption).
        unfold brk_disj in *. cbn. intros b1 l1 E. injection E as <- <-. specialize (G8 b l Ereg). clear -G8 D Ebrk B2. lia.
      + intros b1 l1 E. injection E as <- <-. splits; auto.
        * clear -R3. unfold PGSZ in *; lia.
        * unfold PGSZ in *. rewrite Z.add_mod, R4 by lia. reflexivity.
        * clear -Hceil Katop. unfold alloc_top in *. cbn [vm_init_sp brk_model_next] in *. subst req. lia.
        * intros x Hx. destruct (Z_lt_le_dec x (b + l)) as [Hlt|Hge].
          -- destruct (Rcov x ltac:(lia)) as (e & He & Hr'). exists e. split; [right; exact He| exact Hr'].
          -- exists (vm_brk h, Z_to_bv 64 (req - bv_unsigned (vm_brk h))). split; [left; reflexivity|]. rewrite elo_pair, ehi_pair, Hn. lia.
      + rewrite Hph. exists b, (l + PGSZ). rewrite unsigned_lit by (unfold PGSZ in *; lia). splits; auto; lia.
      + (* kl_mres for the grown model (the new brk page is free of the reserved list) *)
        intros e He. destruct He as [<-|He]; [cbn [fst snd]; eapply region_free_app_l; exact Hrf| exact (Kmres e He)].
    -
      destruct Hr as [-> | [-> Hgo]]; rewrite with_brk_next_noshrink in Emo' by (fold h; rewrite ?unsigned_lit by (unfold PGSZ in *; lia); lia).
      2:{ exfalso. rewrite Emo' in Ha. rewrite m_vmmaps_with_vmmaps in Ha. rewrite P5 in Ha.
          apply (f_equal bv_unsigned) in Ha. rewrite unsigned_lit in Ha by (unfold PGSZ in *; lia). lia. }
      apply KL_dead with (pbrk := ps_brk s0). eapply KL_vm_eq; [exact HK| exact Hmi'| exact Hh'| | | | | | exact (vm_only_init_sp _ _ Hvo)| exact Hvo]; rewrite Emo', m_vmmaps_with_vmmaps; assumption. }
  intros a. cbn beta. destruct a.
  - eapply mspec_bind_mf; [apply mspec_upd_mf|]. intros []. apply mspec_ret_mf.
    intros s mo (s1 & -> & -> & HGs & [Hne Hpos] & Ecur & HK). unfold ev_step_post.
    cbn [ps_brk set_brk_ps ps_m ps_fa ps_so answer_ok event_post].
    replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Hph, Ereg, Z.eqb_refl.
    destruct HK as [HK HPG].
    splits; auto.
    + unfold brk_answer_ok. rewrite Z.eqb_refl, HPG. reflexivity.
    + eapply (HG s0); [reflexivity|reflexivity| apply vm_only_refl| exact HGs].
  - apply mspec_ret_mf. intros s mo (-> & HGs & [Hne Hpos] & Ecur & HK). unfold ev_step_post.
    cbn [answer_ok event_post].
    replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Hph, Ereg, Ecur.
    replace (b + l =? req) with false by (symmetry; apply Z.eqb_neq; lia).
    splits; auto. unfold brk_answer_ok. rewrite Z.eqb_refl, orb_true_r. reflexivity.
Qed.

Lemma ev_mmap_core_mf : forall L G s0 len (isnone : bool), frame_ok G -> brk_quiet L -> 0 < len < LEN_MAX ->
  let prot := if isnone then PROT_NONE else PROT_RW in
  let dec := if isnone then dec_mmap_none (ld_atop L) len [] else dec_mmap (ld_atop L) len [] in
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (a <- msys (NMmap 0 len prot MAPF) dec ;; mret match a with MmErr e => neg_errno e | MmOk x => x end)
        (ev_step_post L (EMmap 0 len prot MAPF) G s0).
Proof.
  intros L G s0 len isnone HG Hq Hlen prot dec.
  pose proof (mmap_len_ge len ltac:(lia)) as Hn1.
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NMmap 0 len prot MAPF) dec _
             (fun x s mo => s = s0 /\ G s mo /\
                match x with
                | MmErr e => e = ENOMEM /\ KL L (ps_brk s0) mo
                | MmOk a => KL (if isnone then set_metas ((a, len, 0) :: ld_metas L) L else set_groups ((a, len) :: ld_groups L) L) (ps_brk s0) mo
                            /\ mmap_answer_ok (ld_atop L) (lranges L) len a = true /\ is_err a = false
                end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop. split.
    { (* nsafe_mmap_* take the decline premise (Lib/Nodes); the NULL hint discharges it *)
      subst prot. destruct isnone; [apply nsafe_mmap_none| apply nsafe_mmap_rw];
        first [apply place_declined_b_null | unfold LEN_MAX in *; lia]. }
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    assert (Hcase : vm_only mo mo' /\ exists x, dec rsp = Some x /\
              match x with
              | MmErr e => e = ENOMEM /\ mo' = mo
              | MmOk a => mmap_addr_ok (ld_atop L) len [] a = true
                  /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true
                  /\ m_vmmaps mo' = mkVmMapsFull (vm_reserved (m_vmmaps mo)) ((Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_maps (m_vmmaps mo))
                       (if isnone then (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) :: vm_noaccess (m_vmmaps mo) else vm_noaccess (m_vmmaps mo))
                       (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))
              end).
    { subst prot dec. destruct isnone.
      - pose proof (nstep_dec_mmap_none_mf (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(unfold LEN_MAX in *; lia) (Forall_nil _) ltac:(rewrite HKtop; lia) Hst) as (_ & Hvo & x & Hd & Hx).
        split; [exact Hvo|]. exists x. split; [exact Hd|]. exact Hx.
      - pose proof (nstep_dec_mmap_mf (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(unfold LEN_MAX in *; lia) (Forall_nil _) ltac:(rewrite HKtop; lia) Hst) as (_ & Hvo & x & Hd & Hx).
        split; [exact Hvo|]. exists x. split; [exact Hd|]. exact Hx. }
    destruct Hcase as (Hvo & x & Hd & Hx). exists x. split; [exact Hd|].
    split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    destruct x as [e|a].
    - destruct Hx as [-> ->]. split; [reflexivity| exact HK].
    - destruct Hx as (Hok & Hrf & Evm). apply (KL_mmap_new L (ps_brk s0) mo mo' a len isnone HK Hq Hlen Hok Hrf Hmi' Hh' Evm (vm_only_kernel _ _ Hvo)). }
  intros x. cbn beta. apply mspec_ret_mf. intros s mo (-> & HGs & Hx). unfold ev_step_post.
  cbn [answer_ok event_post]. change (Z.land MAPF MAP_FIXED =? 0) with true. cbv iota.
  destruct x as [e|a].
  - destruct Hx as [-> HK]. rewrite is_err_neg by (unfold ENOMEM; lia).
    unfold mmap_answer_ok. rewrite is_errno_form_neg by (unfold ENOMEM; lia). splits; auto.
  - destruct Hx as (HK & Hans & Herr). rewrite Herr. subst prot. destruct isnone.
    + change (PROT_NONE =? PROT_NONE) with true. cbv iota. splits; auto.
    + change (PROT_RW =? PROT_NONE) with false. cbv iota. splits; auto.
Qed.

Lemma ev_mmap_ok_mf : forall L G s0 len prot, frame_ok G -> brk_quiet L -> (prot = PROT_NONE \/ prot = PROT_RW) -> 0 < len < LEN_MAX ->
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (ev_step (ld_atop L) (EMmap 0 len prot MAPF))
        (ev_step_post L (EMmap 0 len prot MAPF) G s0).
Proof.
  intros L G s0 len prot HG Hq Hprot Hlen. unfold ev_step.
  change (Z.land MAPF MAP_FIXED_Z =? 0) with true. cbn [negb].
  destruct Hprot as [-> | ->].
  - change (PROT_NONE =? 0) with true. cbv iota. apply (ev_mmap_core_mf L G s0 len true HG Hq Hlen).
  - change (PROT_RW =? 0) with false. cbv iota. apply (ev_mmap_core_mf L G s0 len false HG Hq Hlen).
Qed.

Lemma ev_mmap_fixed_ok_mf : forall L G s0 cur, frame_ok G -> ld_brk L = BPGuard cur ->
  let a := round_up_pg cur in
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (ev_step (ld_atop L) (EMmap a PGSZ PROT_NONE MAPFX))
        (ev_step_post L (EMmap a PGSZ PROT_NONE MAPFX) G s0).
Proof.
  intros L G s0 cur HG Hph a. pose proof alloc_ceiling_lt as Hcl. unfold ev_step.
  change (Z.land MAPFX MAP_FIXED_Z =? 0) with false. cbn [negb].
  set (L' := set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)).
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NMmap a PGSZ PROT_NONE MAPFX) (dec_mmap_fixed a PGSZ) _
             (fun x s mo => s = s0 /\ G s mo /\ KL L' (ps_brk s0) mo /\ match x with FxKept e => e = ENOMEM | FxDone => True | FxLost e => e = ENOMEM end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop.
    pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg & Hceil & (e0 & He0 & He0l & He0h) & Dg & Dm).
    pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
    assert (Ha : a = cur). { subst a. apply round_up_pg_aligned. rewrite Ecur. exact S2. }
    set (h := m_vmmaps mo) in *. set (aw := Z_to_bv 64 a). set (nw := Z_to_bv 64 PGSZ).
    assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia).
    assert (Un : bv_unsigned nw = PGSZ) by (subst nw; apply unsigned_lit; unfold PGSZ; lia).
    assert (Uhi : bv_unsigned (aw + nw)%bv = a + PGSZ).
    { rewrite bv_add_unsigned, Ua, Un. apply bv_wrap_small. unfold bv_modulus, PGSZ in *. lia. }
    assert (Hrf : region_free (vm_reserved h) aw nw = true).
    { (* by kl_resv_top (the vDSO pair sits 4 pages or more above start_brk) the guard page [start_brk, start_brk +
         PGSZ) misses every reserved entry *)
      apply region_free_sep. intros e He. rewrite Ua, Un, Ha, Ecur.
      destruct (kl_resv_top _ _ _ HK e He) as [E|E]; [left; exact E| right; fold h in E; unfold PGSZ in *; lia]. }
    assert (Hmc : map_contains (vm_maps h) aw nw = true).
    { unfold map_contains. apply existsb_exists. exists e0. split; [exact He0|]. rewrite Ua, Un. unfold elo, ehi in *.
      rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; lia). reflexivity. }
    assert (Htop : a + PGSZ <= alloc_top h). { unfold h. rewrite <- HKtop. lia. }
    assert (GATE : mmap_fixed_gate_b aw PGSZ h = true).
    { unfold mmap_fixed_gate_b. cbv zeta. rewrite Ua.
      replace (two_pow_64 <=? a + PGSZ) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64, PGSZ in *; lia).
      replace (a + PGSZ <=? alloc_top h) with true by (symmetry; apply Z.leb_le; exact Htop). cbn [negb].
      rewrite page_size_eq. replace (a mod 4096 =? 0) with true by (symmetry; apply Z.eqb_eq; rewrite Ha, Ecur; exact S2). cbn [negb].
      replace (0 <? a) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb].
      change (Z_to_bv 64 PGSZ) with nw. rewrite Hrf, Hmc. reflexivity. }
    split.
    { unfold nsafe. split.
      - unfold mmap_safe_b. fold aw nw h. rewrite Un. change (page_round_up_Z PGSZ) with PGSZ. rewrite GATE.
        change (mmap_off_aligned_b (Z_to_bv 64 0)) with true. change (mmap_anon_b (Z_to_bv 64 MAPFX)) with true.
        change (mmap_modeled_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false.
        change (mmap_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false.
        change (mmap_fixed_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with true.
        change (w_is0 nw) with false. cbn [orb andb]. reflexivity.
      - (* the decline premise is ARM-SPECIFIC (modeled / noaccess arms); MAP_FIXED is neither *)
        change (mmap_modeled_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false.
        change (mmap_noaccess_b (Z_to_bv 64 PROT_NONE) (Z_to_bv 64 MAPFX) (Z_to_bv 64 0)) with false.
        intros [M|M]; discriminate M. }
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    pose proof (nstep_mmap_fixed_inv_mf a mo rsp mo' evs ltac:(lia) Htop ltac:(rewrite Ha, Ecur; exact S2) Hrf Hmc Hst) as (_ & Hvo & x & Hd & Hx).
    fold h aw nw in Hx.
    exists x. split; [exact Hd|]. split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    pose proof (fun b0 l0 H => went_In_bounds _ _ _ b0 l0 HK H) as WB.
    assert (Dgm : forall b0 l0, (In (b0, l0) (ld_groups L) \/ exists k, In (b0, l0, k) (ld_metas L)) ->
                   b0 + mmap_len l0 <= a \/ a + 2 * PGSZ <= b0).
    { intros b0 l0 [H|[k H]]; rewrite Ha; [apply (Dg _ _ H)| apply (Dm _ _ _ H)]. }
    assert (KLnew : forall maps' noacc',
              vmwf maps' ->
              (forall e, In e (vm_maps h) -> (ehi e <= a \/ a + PGSZ <= elo e) -> In e maps') ->
              (forall e, In e maps' -> In e (vm_maps h) \/ In e (maps_subtract (vm_maps h) a (a + PGSZ))) ->
              (forall e x y, In e (vm_noaccess h) -> elo e <= x -> x < y -> y <= ehi e -> (y <= a \/ a + PGSZ <= x) ->
                  exists e', In e' noacc' /\ elo e' <= x /\ y <= ehi e') ->
              (exists e', In e' maps' /\ elo e' <= a + PGSZ /\ a + 2 * PGSZ <= ehi e') ->
              m_vmmaps mo' = mkVmMapsFull (vm_reserved h) maps' noacc' (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) ->
              KL L' (ps_brk s0) mo').
    { intros maps' noacc' Hwf' Hkeep Hback Hna Hcov' Evm. subst L'.
      kl_open HK. constructor; rewrite ?Evm; cbn [vm_reserved vm_maps vm_noaccess vm_start_brk vm_brk set_brkph set_brkreg ld_resv ld_groups ld_metas ld_brkreg ld_brk ld_live ld_atop]; auto.
      all: try (katop Katop).
      all: try (rewrite (vm_only_kernel _ _ Hvo); exact Kvin).  (* kl_vin where auto left it *)
      - intros b0 l0 Hin. pose proof (WB b0 l0 (or_introl Hin)) as (B1 & B2 & B3 & B4 & B5 & B6). pose proof (Dgm b0 l0 (or_introl Hin)) as D.
        specialize (Kgr b0 l0 Hin). destruct Kgr as ([G0 G1] & G2 & G3 & G4 & G5 & G6). splits; try assumption.
        + apply Hkeep; [exact B4|]. rewrite B5, B6. clear -D. unfold PGSZ in *. lia.
        + unfold brk_disj; cbn. intros b1 l1 E. injection E as <- <-. clear -D. unfold PGSZ in *. lia.
      - intros b0 l0 k Hin. pose proof (WB b0 l0 (or_intror (ex_intro _ k Hin))) as (B1 & B2 & B3 & B4 & B5 & B6). pose proof (Dgm b0 l0 (or_intror (ex_intro _ k Hin))) as D.
        specialize (Kme b0 l0 k Hin). destruct Kme as ([G0 G1] & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9). splits; try assumption.
        + apply Hkeep; [exact B4|]. rewrite B5, B6. clear -D. unfold PGSZ in *. lia.
        + unfold brk_disj; cbn. intros b1 l1 E. injection E as <- <-. clear -D. unfold PGSZ in *. lia.
        + intros q Hq1 Hq2. destruct (G9 q Hq1 Hq2) as (e & He & Hel & Heh).
          apply (Hna e (b0 + q * PGSZ) (b0 + q * PGSZ + PGSZ) He Hel ltac:(unfold PGSZ; lia) Heh). clear -D Hq1 Hq2 G5. unfold PGSZ in *. nia.
      - intros b1 l1 E. injection E as <- <-. splits.
        + lia.
        + rewrite Ha, Ecur. exact S2.
        + lia.
        + reflexivity.
        + lia.
        + intros z Hz. destruct Hcov' as (e' & He' & H1 & H2). exists e'. split; [exact He'|]. lia.
      - exists a, (2 * PGSZ). splits; [reflexivity| lia| lia].
      - (* kl_mres; maps' keeps old maps or pieces of them (maps_subtract) *)
        intros e He. destruct (Hback e He) as [Ho|Hs]; [exact (Kmres e Ho)|].
        destruct (maps_subtract_sub (vm_maps h) a (a + PGSZ) e Kwf ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ in *; lia) Hs) as (e9 & He9 & L1 & L2).
        exact (region_free_subrange _ e9 e (Kmres e9 He9) L1 L2). }
    assert (Hlohi : a < a + PGSZ) by (unfold PGSZ; lia).
    assert (Hhi64 : a + PGSZ < 2^64) by lia.
    destruct x as [e| |e].
    - destruct Hx as [-> ->]. split; [|reflexivity].
      apply (KLnew (vm_maps h) (vm_noaccess h)); auto.
      + exact (kl_wf _ _ _ HK).
      + intros e x y He H1 H2 H3 H4. exists e. auto.
      + exists e0. split; [exact He0|]. unfold PGSZ in *; lia.
      + subst h. destruct (m_vmmaps mo); reflexivity.
    - split; [|exact I].
      apply (KLnew (vm_maps h) ((aw, nw) :: maps_subtract (vm_noaccess h) a (a + PGSZ))); auto.
      + exact (kl_wf _ _ _ HK).
      + intros e x y He H1 H2 H3 H4.
        destruct (iv_subtract_contains (fst e) (snd e) a (a + PGSZ) x y ltac:(lia) Hlohi Hhi64 H1 H2 H3 H4) as (e' & He' & Hr).
        exists e'. split; [right; eapply maps_subtract_In_intro; eauto| exact Hr].
      + exists e0. split; [exact He0|]. unfold PGSZ in *; lia.
    - destruct Hx as [-> Evm]. split; [|reflexivity].
      apply (KLnew (maps_subtract (vm_maps h) a (a + PGSZ)) (maps_subtract (vm_noaccess h) a (a + PGSZ))); auto.
      + apply vmwf_subtract; [lia| exact Hlohi| exact Hhi64| exact (kl_wf _ _ _ HK)].
      + intros e He Hde. apply maps_subtract_keep; [exact (kl_wf _ _ _ HK)| exact Hlohi| exact He| exact Hde].
      + intros e x y He H1 H2 H3 H4.
        destruct (iv_subtract_contains (fst e) (snd e) a (a + PGSZ) x y ltac:(lia) Hlohi Hhi64 H1 H2 H3 H4) as (e' & He' & Hr).
        exists e'. split; [eapply maps_subtract_In_intro; eauto| exact Hr].
      + destruct (iv_subtract_contains (fst e0) (snd e0) a (a + PGSZ) (a + PGSZ) (a + 2 * PGSZ) ltac:(lia) Hlohi Hhi64 ltac:(unfold elo in He0l; lia) ltac:(unfold PGSZ; lia) ltac:(unfold ehi in He0h; lia) ltac:(right; lia)) as (e' & He' & Hr).
        exists e'. split; [eapply maps_subtract_In_intro; eauto| exact Hr]. }
  intros x. cbn beta. apply mspec_ret_mf. intros s mo (-> & HGs & HK & Hx). unfold ev_step_post.
  cbn [answer_ok event_post]. change (Z.land MAPFX MAP_FIXED =? 0) with false. cbv iota. fold L'.
  splits; auto. unfold mmap_fixed_answer_ok. destruct x as [e| |e]; try subst e.
  - rewrite is_errno_form_neg by (unfold ENOMEM; lia). reflexivity.
  - rewrite Z.eqb_refl. apply orb_true_r.
  - rewrite is_errno_form_neg by (unfold ENOMEM; lia). reflexivity.
Qed.

Lemma ev_munmap_ok_mf : forall L G s0 a l0 len, frame_ok G -> brk_quiet L -> In (a, l0) (ld_groups L) ->
  (len = l0 \/ len = round_up_pg l0) ->
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (ev_step (ld_atop L) (EMunmap a len))
        (ev_step_post L (EMunmap a len) G s0).
Proof.
  intros L G s0 a l0 len HG Hq Hin Hlen. pose proof alloc_ceiling_lt as Hcl. unfold ev_step.
  rewrite round_up_pg_eq in Hlen. fold (mmap_len l0) in Hlen.
  set (L' := set_groups (g_remove a (ld_groups L)) L).
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NMunmap a len) (dec_munmap a len) _
             (fun x s mo => s = s0 /\ G s mo /\ KL L' (ps_brk s0) mo /\ match x with RgErr e => e = EINVAL \/ e = ENOMEM | RgDone _ => True end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop.
    pose proof (kl_groups _ _ _ HK a l0 Hin) as (A1 & A2 & A3 & A4 & A5 & A6).
    pose proof (went_In_bounds _ _ _ a l0 HK (or_introl Hin)) as (_ & B2 & _ & _ & B5 & B6).
    set (n := mmap_len l0) in *. set (h := m_vmmaps mo) in *. set (aw := Z_to_bv 64 a) in *. set (nw := Z_to_bv 64 n) in *.
    assert (Hnn : mmap_len n = n) by (subst n; apply mmap_len_of_aligned; [lia| apply mmap_len_aligned]).
    assert (Hlen3 : 0 < len < 2^64 /\ mmap_len len = n).
    { destruct Hlen as [-> | ->]; [unfold LEN_MAX in A1; split; [lia| reflexivity]| split; [lia| exact Hnn]]. }
    destruct Hlen3 as [Hlen1 Hlen2].
    assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; lia).
    assert (Un : bv_unsigned nw = n) by (subst nw; apply unsigned_lit; lia).
    assert (Uhi : bv_unsigned (aw + nw)%bv = a + n).
    { rewrite bv_add_unsigned, Ua, Un. apply bv_wrap_small. unfold bv_modulus. lia. }
    assert (Hhas : map_has (vm_maps h) aw nw = true).
    { unfold map_has. apply existsb_exists. exists (went a n). split; [exact A5|]. unfold went, wz. fold aw nw. cbn [fst snd]. rewrite !bv_eqb_refl. reflexivity. }
    split.
    { unfold nsafe, munmap_safe_b. fold h aw. rewrite Ua, page_size_eq. unfold PGSZ in A3. rewrite A3. rewrite w_is0_lit by lia.
      replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb]. cbv zeta.
      rewrite (unsigned_lit len) by lia. fold (mmap_len len). rewrite Hlen2. change (Z_to_bv 64 n) with nw.
      destruct (TASK_SIZE <? a + n); [reflexivity|]. rewrite Hhas. reflexivity. }
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    (* [nstep_dec_munmap_mf] asks for the entries other than the unmapped one to be positive and apart from it;
       [Lib.Decode] cannot name [vmwf], so the ledger invariant is unfolded here. *)
    pose proof (nstep_dec_munmap_mf a len mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(rewrite Hlen2; lia)
                  ltac:(intros q Hq9 Hqne;
                        assert (HinA : In (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) (vm_maps (m_vmmaps mo)))
                          by (rewrite Hlen2; exact A5);
                        destruct (pwdisj_In _ _ _ (proj2 (kl_wf _ _ _ HK)) Hq9 HinA) as [Eq|Dq];
                        [exfalso; exact (Hqne Eq)
                        | split; [exact Dq
                                 | pose proof (proj1 (kl_wf _ _ _ HK) q Hq9) as Wq; unfold elo, ehi in Wq; lia]])
                  Hst) as (_ & Hvo & x & Hd & Hx).
    rewrite Hlen2 in Hx. fold h aw nw in Hx.
    exists x. split; [exact Hd|]. split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    pose proof (kl_distinct _ _ _ HK) as Kd.
    destruct (g_remove_split a l0 (ld_groups L) _ Hin Kd) as (g1 & g2 & Eg & Ezz).
    rewrite Eg, map_app in Kd. cbn [map fst] in Kd. rewrite <- app_assoc in Kd. cbn [app] in Kd.
    pose proof (List.NoDup_remove_1 _ _ _ Kd) as Kd1. pose proof (List.NoDup_remove_2 _ _ _ Kd) as Kd2.
    assert (Hg' : forall b l, In (b, l) (g_remove a (ld_groups L)) -> In (b, l) (ld_groups L) /\ b <> a).
    { intros b l H. rewrite Ezz in H. rewrite Eg. split; [apply in_app_or in H as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]|].
      intros ->. apply Kd2. rewrite app_assoc, <- map_app. apply in_or_app. left. apply in_map_iff. exists (a, l). split; [reflexivity| exact H]. }
    assert (Hm' : forall b l k, In (b, l, k) (ld_metas L) -> b <> a).
    { intros b l k H ->. apply Kd2. apply in_or_app. right. apply in_or_app. right. apply in_map_iff. exists (a, l, k). split; [reflexivity| exact H]. }
    assert (Dother : forall b l, (In (b, l) (ld_groups L) \/ exists k, In (b, l, k) (ld_metas L)) -> b <> a ->
                     b + mmap_len l <= a \/ a + n <= b).
    { intros b l H Hne. pose proof (went_In_bounds _ _ _ b l HK H) as (C1 & C2 & C3 & C4 & C5 & C6).
      destruct (pwdisj_In _ _ _ (proj2 (kl_wf _ _ _ HK)) C4 A5) as [E|D].
      - exfalso. apply Hne. apply (f_equal elo) in E. rewrite C5, B5 in E. exact E.
      - unfold edisj in D. rewrite C5, C6, B5, B6 in D. lia. }
    assert (KLnew : forall maps' noacc',
              vmwf maps' ->
              (forall e, In e (vm_maps h) -> fst e <> aw -> In e maps') ->
              (forall e x y, In e (vm_noaccess h) -> elo e <= x -> x < y -> y <= ehi e -> (y <= a \/ a + n <= x) ->
                  exists e', In e' noacc' /\ elo e' <= x /\ y <= ehi e') ->
              m_vmmaps mo' = mkVmMapsFull (vm_reserved h) maps' noacc' (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) ->
              (forall e, In e maps' -> In e (vm_maps h)) ->
              KL L' (ps_brk s0) mo').
    { (* maps' within the old maps (for kl_mres); the unmap only removes entries *)
      intros maps' noacc' Hwf' Hkeep Hna Evm Hsub.
      assert (Hph' : phase_inv (ld_brk L') L' (ps_brk s0) mo') by (eapply phase_quiet; [exact HK| exact Hq| reflexivity| reflexivity| rewrite Evm; reflexivity| rewrite Evm; reflexivity]).
      assert (Kfst : forall b l, b <> a -> 0 < b < 2^64 -> fst (went b (mmap_len l)) <> aw).
      { intros b l Hne Hb E. apply Hne. apply (f_equal bv_unsigned) in E. cbn [fst went] in E. rewrite unsigned_wz, Ua in E by lia. exact E. }
      subst L'. kl_open HK. constructor; try exact Hph'; rewrite ?Evm; cbn [vm_reserved vm_maps vm_noaccess vm_start_brk vm_brk set_groups ld_resv ld_groups ld_metas ld_brkreg ld_brk ld_live ld_atop]; auto.
      all: try (katop Katop).
      all: try (rewrite (vm_only_kernel _ _ Hvo); exact Kvin).  (* kl_vin where auto left it *)
      - intros b0 l1 Hin0. destruct (Hg' b0 l1 Hin0) as [Hin1 Hne]. specialize (Kgr b0 l1 Hin1). destruct Kgr as ([G0 G1] & G2 & G3 & G4 & G5 & G6). splits; try assumption.
        apply Hkeep; [exact G5|]. apply Kfst; auto. pose proof (mmap_len_ge l1 G0). lia.
      - intros b0 l1 k Hin0. pose proof (Hm' b0 l1 k Hin0) as Hne. specialize (Kme b0 l1 k Hin0). destruct Kme as ([G0 G1] & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9). splits; try assumption.
        + apply Hkeep; [exact G7|]. apply Kfst; auto. pose proof (mmap_len_ge l1 G0). lia.
        + intros q Hq1 Hq2. destruct (G9 q Hq1 Hq2) as (e & He & Hel & Heh).
          pose proof (Dother b0 l1 (or_intror (ex_intro _ k Hin0)) Hne) as D.
          apply (Hna e (b0 + q * PGSZ) (b0 + q * PGSZ + PGSZ) He Hel ltac:(unfold PGSZ; lia) Heh). clear -D Hq1 Hq2 G5. unfold PGSZ in *. nia.
      - rewrite Ezz, map_app, <- app_assoc. exact Kd1.
      - intros b0 l1 E. specialize (Kreg b0 l1 E). destruct Kreg as (R1 & R2 & R3 & R4 & R5 & Rcov). splits; auto.
        intros z Hz. destruct (Rcov z Hz) as (e & He & Hr). exists e. split; [|exact Hr]. apply Hkeep; [exact He|].
        intros Efst. unfold brk_disj in A6. specialize (A6 b0 l1 E).
        destruct (pwdisj_In _ _ _ (proj2 Kwf) He A5) as [->|D].
        + rewrite B5, B6 in Hr. clear -Hr A6 Hz R3. unfold PGSZ in *. lia.
        + pose proof (proj1 Kwf e He) as W. unfold edisj, elo, ehi in D, W. rewrite Efst in D, W. cbn [fst snd went] in D. unfold wz in D. fold aw nw in D. rewrite Un in D. lia.
      (* kl_mres is closed by auto above from Hsub and Kmres (the kept maps are old maps) *) }
    assert (Hlohi : a < a + n) by lia.
    assert (Hhi64 : a + n < 2^64) by lia.
    destruct x as [e9|[|]].
    - destruct Hx as [Hee ->]. split; [|exact Hee]. apply (KLnew (vm_maps h) (vm_noaccess h)).
      + exact (kl_wf _ _ _ HK).
      + auto.
      + intros e x y He H1 H2 H3 H4. exists e. auto.
      + subst h. destruct (m_vmmaps mo); reflexivity.
      + intros e He. exact He.
    - destruct Hx as [_ Evm]. rewrite Ua, Un in Evm. split; [|exact I]. apply (KLnew (map_remove (vm_maps h) aw) (maps_subtract (vm_noaccess h) a (a + n))).
      + apply vmwf_remove. exact (kl_wf _ _ _ HK).
      + intros e He Hne. unfold map_remove. apply filter_In. split; [exact He|]. destruct (bv_eqb (fst e) aw) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. contradiction.
      + intros e x y He H1 H2 H3 H4. destruct (iv_subtract_contains (fst e) (snd e) a (a + n) x y ltac:(lia) Hlohi Hhi64 H1 H2 H3 H4) as (e' & He' & Hr).
        exists e'. split; [eapply maps_subtract_In_intro; eauto| exact Hr].
      + exact Evm.
      + intros e He. unfold map_remove in He. apply filter_In in He as [He _]. exact He.
    - destruct Hx as [-> _]. split; [|exact I]. apply (KLnew (vm_maps h) (vm_noaccess h)).
      + exact (kl_wf _ _ _ HK).
      + auto.
      + intros e x y He H1 H2 H3 H4. exists e. auto.
      + subst h. destruct (m_vmmaps mo); reflexivity.
      + intros e He. exact He. }
  intros x. cbn beta. apply mspec_ret_mf. intros s mo (-> & HGs & HK & Hx). unfold ev_step_post.
  cbn [answer_ok event_post]. fold L'.
  splits; auto. unfold munmap_answer_ok. destruct x as [e|b].
  - rewrite is_errno_form_neg by (destruct Hx as [-> | ->]; unfold EINVAL, ENOMEM; lia). apply orb_true_r.
  - reflexivity.
Qed.

Lemma nstep_mprotect_rgfalse_mf : forall addr len mo rsp mo' evs,
  let h := m_vmmaps mo in
  let a := Z_to_bv 64 addr in let n := Z_to_bv 64 (mmap_len len) in
  (0 <= addr < 2^64)%Z -> (0 < len)%Z -> (mmap_len len < 2^64)%Z ->
  map_contains (vm_noaccess h) a n = true ->
  nstep_mf (NMprotect addr len (PROT_READ + PROT_WRITE)) mo rsp mo' evs ->
  dec_mprotect addr len rsp = Some (RgDone false) -> False.
Proof.
  intros addr len mo rsp mo' evs h a n Ha Hlen Hlen2 Hcn H Hd.
  pose proof (mmap_len_bound len Hlen) as Hb.
  assert (Hrf : region_free (vm_noaccess h) a n = false).
  { destruct (region_free (vm_noaccess h) a n) eqn:E; [|reflexivity]. exfalso.
    eapply map_contains_not_free; [| exact Hcn | exact E]. unfold n. rewrite unsigned_lit by lia. lia. }
  apply -> nstep_mprotect_iff_mf in H. unfold check_mprotect in H.
  fold a h in H. rewrite (unsigned_lit len) in H by lia. fold (mmap_len len) in H. fold n in H.
  change (mprotect_grows_conflict_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with false in H.
  change (mprotect_modeled_b (Z_to_bv 64 (PROT_READ + PROT_WRITE))) with true in H. cbn [negb] in H. cbv iota in H.
  destruct (negb (bv_unsigned a mod page_size =? 0)%Z).
  { apply check_ret_only_ok_iff in H as (-> & -> & _).
    unfold dec_mprotect in Hd. cbn in Hd. rewrite errno_of_errno_ret in Hd by (unfold EINVAL; lia). discriminate. }
  rewrite w_is0_lit in H by lia. replace (len =? 0)%Z with false in H by (symmetry; apply Z.eqb_neq; lia).
  destruct (two_pow_64 <=? _)%Z.
  { apply check_ret_only_ok_iff in H as (-> & -> & _).
    unfold dec_mprotect in Hd. cbn in Hd. rewrite errno_of_errno_ret in Hd by (unfold ENOMEM; lia). discriminate. }
  cbv zeta in H.
  (* check_mprotect declines (unmodeled) a range meeting the vDSO pair first (Checks/Sys/Mm/Mprotect.v); an Ok
     answer is past that test. *)
  match type of H with (if negb ?c then CheckUnmodeled else _) = _ => destruct c; cbn [negb] in H; [|discriminate] end.
  rewrite Hcn, Hrf in H. cbn [andb] in H. rewrite andb_false_r in H.
  destruct (map_contains (vm_maps h) a n) eqn:Hcm; [|discriminate].
  destruct rsp as [r ws zs us cs ci].
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  case_errno_in_eqn H Herr.
  + destruct zs; [|discriminate]. inversion H; subst.
    errno_enomem Herr.
    unfold dec_mprotect in Hd.
    rewrite errno_of_errno_ret in Hd by (unfold ENOMEM; lia). discriminate.
  + destruct (mprotect_budget_ok mo a n && w_is0 r && listNN_eqb zs [(a, n)]) eqn:E; [|discriminate].
    apply andb_prop in E as [E E2]. apply andb_prop in E as [_ E1]. apply listNN_eqb_eq in E2. subst zs.
    unfold dec_mprotect in Hd.
    destruct ((bv_unsigned r =? 0) && bv_eqb a (Z_to_bv 64 addr) && bv_eqb n (Z_to_bv 64 (mmap_len len))); discriminate.
Qed.

Lemma ev_mprotect_ok_mf : forall L G s0 b l k, frame_ok G -> brk_quiet L -> In (b, l, k) (ld_metas L) ->
  (2 + k) * PGSZ <= round_up_pg l ->
  let a := b + (1 + k) * PGSZ in
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo)
        (ev_step (ld_atop L) (EMprotect a PGSZ PROT_RW))
        (ev_step_post L (EMprotect a PGSZ PROT_RW) G s0).
Proof.
  intros L G s0 b l k HG Hq Hin Hk2 a. pose proof alloc_ceiling_lt as Hcl. unfold ev_step.
  rewrite round_up_pg_eq in Hk2. fold (mmap_len l) in Hk2.
  set (L' := set_metas (map (bump_meta a) (ld_metas L)) L).
  eapply mspec_bind_mf.
  { apply (mspec_sys_mf (NMprotect a PGSZ PROT_RW) (dec_mprotect_rw a PGSZ) _
             (fun x s mo => s = s0 /\ G s mo /\ match x with RgErr e => (e = EINVAL \/ e = ENOMEM) /\ KL L (ps_brk s0) mo | RgDone _ => KL L' (ps_brk s0) mo end)).
    intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop.
    pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & Ak & Ak1 & A5 & A6 & Ana).
    pose proof (went_In_bounds _ _ _ b l HK (or_intror (ex_intro _ k Hin))) as (_ & B2 & _ & _ & B5 & B6).
    set (nb := mmap_len l) in *. set (h := m_vmmaps mo) in *. set (aw := Z_to_bv 64 a) in *. set (nw := Z_to_bv 64 PGSZ) in *.
    assert (Hab : b + PGSZ <= a /\ a + PGSZ <= b + nb) by (subst a; unfold PGSZ in *; nia).
    assert (Ua : bv_unsigned aw = a) by (subst aw; apply unsigned_lit; unfold PGSZ in *; lia).
    assert (Un : bv_unsigned nw = PGSZ) by (subst nw; apply unsigned_lit; unfold PGSZ; lia).
    assert (Uhi : bv_unsigned (aw + nw)%bv = a + PGSZ).
    { rewrite bv_add_unsigned, Ua, Un. apply bv_wrap_small. unfold bv_modulus, PGSZ in *. lia. }
    assert (Hamod : a mod 4096 = 0). { subst a. unfold PGSZ in *. rewrite Z.add_mod, A3, Z.mod_mul by lia. reflexivity. }
    assert (Hcn : map_contains (vm_noaccess h) aw nw = true).
    { destruct (Ana (1 + k) ltac:(lia) ltac:(lia)) as (e & He & Hel & Heh). unfold map_contains. apply existsb_exists. exists e. split; [exact He|].
      rewrite Ua, Un. unfold elo, ehi in Hel, Heh. subst a. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
    assert (Hcm : map_contains (vm_maps h) aw nw = true).
    { unfold map_contains. apply existsb_exists. exists (went b nb). split; [exact A5|]. rewrite Ua, Un. unfold elo, ehi in B5, B6. rewrite B5.
      replace (bv_unsigned (fst (went b nb)) + bv_unsigned (snd (went b nb))) with (b + nb) by (symmetry; exact B6).
      rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. }
    split.
    { unfold nsafe. split.
      - unfold mprotect_safe_b. fold h aw nw.
        change (mprotect_grows_conflict_b (Z_to_bv 64 PROT_RW)) with false. change (mprotect_modeled_b (Z_to_bv 64 PROT_RW)) with true.
        rewrite Ua, page_size_eq, Hamod. change (w_is0 nw) with false. cbv iota. cbn [Z.eqb negb]. rewrite Un. change (page_round_up_Z PGSZ) with PGSZ.
        replace (two_pow_64 <=? a + PGSZ) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64, PGSZ in *; lia). cbv zeta. fold nw. rewrite Hcn, Hcm. reflexivity.
      - (* nsafe NMprotect's vDSO premise (Lib/Nodes). The page lies inside the meta group's
           mapping, which is free of the reserved list (kl_mres), and the vDSO pair is in that list (kl_vin). *)
        pose proof (region_free_subrange _ (went b nb) (aw, nw) (kl_mres _ _ _ HK _ A5)) as Hres.
        cbn [fst snd] in Hres.
        assert (Hres' : region_free (vm_reserved h) aw nw = true).
        { apply Hres.
          - rewrite B5. unfold elo. cbn [fst]. rewrite Ua. lia.
          - rewrite B6. unfold ehi. cbn [fst snd]. rewrite Ua, Un. lia. }
        rewrite Un. change (page_round_up_Z PGSZ) with PGSZ. fold nw.
        apply region_free_sep. intros e He. pose proof (region_free_disj _ _ _ _ Hres' (kl_vin _ _ _ HK e He)) as D.
        destruct D as [D|D]; [right; exact D| left; exact D]. }
    intros rsp mo' evs Hst.
    pose proof (minv_preserved_mf _ _ _ _ _ (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as [Hh' Hmi'].
    pose proof (nstep_dec_mprotect_mf a PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(change (mmap_len PGSZ) with PGSZ; unfold PGSZ; lia) Hst) as (_ & Hvo & x & Hd & Hx).
    change (mmap_len PGSZ) with PGSZ in Hx. fold h aw nw in Hx.
    assert (HdRW : dec_mprotect_rw a PGSZ rsp = Some x).
    { destruct x as [e|[|]].
      - destruct Hx as [He _]. unfold dec_mprotect_rw. rewrite Hd.
        replace (e =? ENOSYS) with false by (symmetry; apply Z.eqb_neq; destruct He as [-> | ->]; unfold EINVAL, ENOMEM, ENOSYS; lia). reflexivity.
      - unfold dec_mprotect_rw. rewrite Hd. reflexivity.
      - exfalso. apply (nstep_mprotect_rgfalse_mf a PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(change (mmap_len PGSZ) with PGSZ; unfold PGSZ; lia)); [| exact Hst | exact Hd].
        change (mmap_len PGSZ) with PGSZ. exact Hcn. }
    exists x. split; [exact HdRW|]. split; [reflexivity|]. split; [eapply HG; [reflexivity|reflexivity| exact Hvo| exact HGs]|].
    pose proof (kl_distinct _ _ _ HK) as Kd. pose proof (List.NoDup_app_remove_l _ _ Kd) as Kdm.
    assert (Dother : forall b0 l0, (In (b0, l0) (ld_groups L) \/ exists k0, In (b0, l0, k0) (ld_metas L)) -> b0 <> b ->
                     b0 + mmap_len l0 <= b \/ b + nb <= b0).
    { intros b0 l0 H Hne. pose proof (went_In_bounds _ _ _ b0 l0 HK H) as (C1 & C2 & C3 & C4 & C5 & C6).
      destruct (pwdisj_In _ _ _ (proj2 (kl_wf _ _ _ HK)) C4 A5) as [E|D].
      - exfalso. apply Hne. apply (f_equal elo) in E. rewrite C5, B5 in E. exact E.
      - unfold edisj in D. rewrite C5, C6, B5, B6 in D. lia. }
    assert (KLnew : forall noacc',
              (forall e x y, In e (vm_noaccess h) -> elo e <= x -> x < y -> y <= ehi e -> (y <= a \/ a + PGSZ <= x) ->
                  exists e', In e' noacc' /\ elo e' <= x /\ y <= ehi e') ->
              m_vmmaps mo' = mkVmMapsFull (vm_reserved h) (vm_maps h) noacc' (vm_start_brk h) (vm_brk h) (vm_limit h) (vm_mmap_base h) (vm_init_sp h) ->
              KL L' (ps_brk s0) mo').
    { intros noacc' Hna Evm.
      assert (Hph' : phase_inv (ld_brk L') L' (ps_brk s0) mo') by (eapply phase_quiet; [exact HK| exact Hq| reflexivity| reflexivity| rewrite Evm; reflexivity| rewrite Evm; reflexivity]).
      subst L'. kl_open HK. constructor; try exact Hph'; rewrite ?Evm; cbn [vm_reserved vm_maps vm_noaccess vm_start_brk vm_brk set_metas ld_resv ld_groups ld_metas ld_brkreg ld_brk ld_live ld_atop]; auto.
      all: try (katop Katop).
      all: try (rewrite (vm_only_kernel _ _ Hvo); exact Kvin).  (* kl_vin where auto left it *)
      - intros b0 l0 k0' Hin0. apply in_map_iff in Hin0 as ([[b1 l1] k0] & Eb & Hin1).
        specialize (Kme b1 l1 k0 Hin1). destruct Kme as ([G0 G1] & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
        unfold bump_meta in Eb. destruct (Z.eqb_spec (b1 + (1 + k0) * PGSZ) a) as [Ea|Na]; injection Eb as -> -> <-.
        +
          assert (Eb0 : b0 = b).
          { destruct (Z.eq_dec b0 b) as [E|Hne]; [exact E|]. exfalso.
            pose proof (Dother b0 l0 (or_intror (ex_intro _ k0 Hin1)) Hne) as D. pose proof (mmap_len_ge l0 G0). clear -D Ea Hab G5 G6 H. unfold PGSZ in *. nia. }
          subst b0. pose proof (nodup_map_inj _ _ _ _ Kdm Hin1 Hin (eq_refl b)) as E. injection E as -> ->.
          splits; try assumption; try lia.
          intros q Hq1 Hq2. destruct (G9 q ltac:(lia) Hq2) as (e & He & Hel & Heh).
          apply (Hna e (b + q * PGSZ) (b + q * PGSZ + PGSZ) He Hel ltac:(unfold PGSZ; lia) Heh). right. subst a. clear -Hq1. unfold PGSZ in *. nia.
        + splits; try assumption.
          intros q Hq1 Hq2. destruct (G9 q Hq1 Hq2) as (e & He & Hel & Heh).
          apply (Hna e (b0 + q * PGSZ) (b0 + q * PGSZ + PGSZ) He Hel ltac:(unfold PGSZ; lia) Heh).
          destruct (Z.eq_dec b0 b) as [->|Hne].
          { pose proof (nodup_map_inj _ _ _ _ Kdm Hin1 Hin (eq_refl b)) as E. injection E as -> ->. exfalso. apply Na. reflexivity. }
          pose proof (Dother b0 l0 (or_intror (ex_intro _ k0 Hin1)) Hne) as D. clear -D Hab Hq1 Hq2 G5. unfold PGSZ in *. nia.
      - rewrite map_base_bump. exact Kd. }
    destruct x as [e|[|]].
    - destruct Hx as [He ->]. split; [exact He| exact HK].
    - destruct Hx as (_ & _ & Evm). rewrite Ua, Un in Evm. apply (KLnew (maps_subtract (vm_noaccess h) a (a + PGSZ))); [|exact Evm].
      intros e x y He H1 H2 H3 H4. destruct (iv_subtract_contains (fst e) (snd e) a (a + PGSZ) x y ltac:(lia) ltac:(unfold PGSZ; lia) ltac:(lia) H1 H2 H3 H4) as (e' & He' & Hr).
      exists e'. split; [eapply maps_subtract_In_intro; eauto| exact Hr].
    - subst mo'. apply (KLnew (vm_noaccess h)).
      + intros e x y He H1 H2 H3 H4. exists e. auto.
      + subst h. destruct (m_vmmaps mo); reflexivity. }
  intros x. cbn beta. apply mspec_ret_mf. intros s mo (-> & HGs & Hx). unfold ev_step_post.
  cbn [answer_ok event_post]. fold L'. unfold mprotect_answer_ok.
  destruct x as [e|bb].
  - destruct Hx as [He HK]. rewrite is_errno_form_neg by (destruct He as [-> | ->]; unfold EINVAL, ENOMEM; lia).
    replace (neg_errno e =? 0) with false by (symmetry; apply Z.eqb_neq; unfold neg_errno; destruct He as [-> | ->]; unfold EINVAL, ENOMEM; lia).
    replace (neg_errno e =? TWO64 - ENOSYS) with false by (symmetry; apply Z.eqb_neq; unfold neg_errno, TWO64, ENOSYS; destruct He as [-> | ->]; unfold EINVAL, ENOMEM; lia).
    cbn [orb]. splits; auto.
  - cbn [Z.eqb orb]. splits; auto.
Qed.

Lemma ev_step_spec_mf : forall L e (G : PState -> Model -> Prop) s0,
  frame_ok G -> event_pre L e ->
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo) (ev_step (ld_atop L) e) (ev_step_post L e G s0).
Proof.
  intros L e G s0 HG Hpre. destruct e as [req|addr len prot flags|addr len|addr len prot|? ? ?|?]; cbn [event_pre] in Hpre; try contradiction.
  - destruct Hpre as [[-> Hph]|[(cur & Hph & ->)|(b & l & Hph & Hreg & ->)]].
    + unfold ev_step. cbn [Z.eqb]. apply ev_brk0_ok_mf; assumption.
    + destruct (Z.eqb_spec (round_up_pg cur + 2 * PGSZ) 0) as [E|NE].
      * intros s mo (-> & HK & _). exfalso. pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & _).
        pose proof (kl_start _ _ _ HK) as (S1 & _). pose proof (round_up_pg_ge cur). unfold PGSZ in *. lia.
      * unfold ev_step. rewrite (proj2 (Z.eqb_neq _ _) NE). apply ev_brk_grow1_ok_mf; assumption.
    + destruct (Z.eqb_spec (b + l + PGSZ) 0) as [E|NE].
      * intros s mo (-> & HK & _). exfalso. pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & _). unfold PGSZ in *. lia.
      * unfold ev_step. rewrite (proj2 (Z.eqb_neq _ _) NE). apply ev_brk_grow2_ok_mf; assumption.
  - destruct Hpre as [(Hq & -> & -> & Hprot & Hlen)|(cur & Hph & -> & -> & -> & ->)].
    + apply ev_mmap_ok_mf; assumption.
    + apply ev_mmap_fixed_ok_mf; assumption.
  - destruct Hpre as (Hq & l0 & Hin & Hlen). apply (ev_munmap_ok_mf L G s0 addr l0 len); assumption.
  - destruct Hpre as (Hq & -> & -> & b & l & k & Hin & -> & Hk). apply (ev_mprotect_ok_mf L G s0 b l k); assumption.
Qed.

Lemma membed_spec_mf {R} : forall (t : stree ev Z R) (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) L s0,
  frame_ok G -> ctree_ok L t Post ->
  mspec_mf (fun s mo => s = s0 /\ KL L (ps_brk s) mo /\ G s mo) (membed (ld_atop L) t)
        (fun r s mo => exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo /\ G s mo
                       /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0).
Proof.
  intros t. induction t as [r|e k IH]; intros Post G L s0 HG Hok.
  - cbn [membed]. apply mspec_ret_mf. intros s mo (-> & HK & HGs). pose proof (KL_atop_lt _ _ _ HK) as HKat. pose proof (kl_atop _ _ _ HK) as HKtop. exists L.
    split; [constructor|]. cbn in Hok. splits; auto.
  - cbn [membed]. cbn in Hok. destruct Hok as [Hpre Hk].
    eapply mspec_bind_mf; [apply (ev_step_spec_mf L e G s0 HG Hpre)|].
    intros z. unfold ev_step_post. apply mspec_pointwise_mf. intros s1 mo1 (Hans & HK1 & HG1 & Hm & Hfa & Hso).
    rewrite <- (event_post_atop L e z).
    eapply mspec_conseq_mf; [apply (IH z Post G (event_post L e z) s1 HG (Hk z Hans))| |].
    + intros s mo [-> ->]. auto.
    + intros r s mo (L' & Hp & HP & HK & HG' & Hm' & Hfa' & Hso'). exists L'. split; [econstructor; eauto|].
      splits; auto; congruence.
Qed.

Lemma raw_malloc_spec_mf : forall X G n, frame_ok G -> 0 <= n ->
  mspec_mf (OWN X G) (raw_malloc n)
        (fun r s mo => match r with
                       | Some p => OWN (p :: X) G s mo /\ n < 2^63
                       | None => OWN X G s mo
                       end).
Proof.
  intros X G n HG Hn. unfold raw_malloc.
  eapply mspec_bind_mf; [apply mspec_get_mf|]. intros s0.
  apply mspec_pointwise_mf. intros s1 mo1 [-> [(L & Hc & HK & Hi) [Hnd HGs]]].
  eapply mspec_bind_mf.
  { rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hc).
    eapply mspec_pre_mf; [apply (membed_spec_mf (cmalloc (ps_m s1) n) _ G L s1 HG
      (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cmalloc_contract_proof _ _ _ Hc Hn))|].
    intros s mo [-> ->]. auto. }
  intros [st' p]. cbn beta iota.
  apply mspec_pointwise_mf. intros s2 mo2 (L' & Hp & HPost & HK' & HG' & Hm & Hfa & Hso).
  pose proof (cpath_live _ _ _ _ Hp) as Hlive. cbn [snd] in HPost.
  eapply mspec_seq_mf with (R := fun s mo => s = set_m st' s2 /\ mo = mo2).
  { apply mspec_upd_mf'. intros s mo [-> ->]. auto. }
  intros _. apply mspec_ret_mf. intros s mo [-> ->].
  assert (Hcr : creach st' (match p with Some c => set_live (c :: ld_live L') L' | None => L' end)).
  { exact (creach_malloc _ _ _ _ _ _ Hc Hn Hp). }
  assert (HG2 : G (set_m st' s2) mo2). { apply (HG s2 _ mo2 _); [reflexivity|reflexivity|apply vm_only_refl| exact HG']. }
  destruct p as [c|].
  - split.
    + split; [|split; [|exact HG2]].
      * exists (set_live (c :: ld_live L') L'). split; [exact Hcr|]. split; [apply KL_set_live; exact HK'|].
        cbn. intros x [<-|Hx]; [left; reflexivity| right]. rewrite Hlive. apply Hi. exact Hx.
      * cbn. constructor; [|exact Hnd]. intros Hin. apply HPost. rewrite Hlive. apply Hi. exact Hin.
    + destruct (size_overflows n) eqn:E.
      * exfalso. rewrite (cmalloc_overflow _ _ E) in Hp. inversion Hp.
      * unfold size_overflows in E. apply Z.leb_gt in E. lia.
  - split; [|split; [exact Hnd| exact HG2]].
    exists L'. split; [exact Hcr|]. split; [exact HK'|]. rewrite Hlive. exact Hi.
Qed.

Lemma raw_free_spec_mf : forall X G p, frame_ok G ->
  mspec_mf (OWN (p :: X) G) (raw_free p) (fun _ => OWN X G).
Proof.
  intros X G p HG. unfold raw_free.
  eapply mspec_bind_mf; [apply mspec_get_mf|]. intros s0.
  apply mspec_pointwise_mf. intros s1 mo1 [-> [(L & Hc & HK & Hi) [Hnd HGs]]].
  assert (Hin : In (fst p) (ld_live L)) by (apply Hi; left; reflexivity).
  eapply mspec_bind_mf.
  { rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hc).
    eapply mspec_pre_mf; [apply (membed_spec_mf (cfree (ps_m s1) (Some (fst p))) _ G L s1 HG
      (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cfree_contract_proof _ _ _ Hc Hin))|].
    intros s mo [-> ->]. auto. }
  intros st'. cbn beta iota.
  apply mspec_pointwise_mf. intros s2 mo2 (L' & Hp & _ & HK' & HG' & Hm & Hfa & Hso).
  pose proof (cpath_live _ _ _ _ Hp) as Hlive.
  apply mspec_upd_mf'. intros s mo [-> ->].
  assert (Hcr : creach st' (set_live (ap_remove (fst p) (ld_live L')) L')).
  { exact (creach_free _ _ _ _ _ Hc Hin Hp). }
  split; [|split; [inversion Hnd; assumption| apply (HG s2 _ mo2 _); [reflexivity|reflexivity|apply vm_only_refl| exact HG']]].
  exists (set_live (ap_remove (fst p) (ld_live L')) L'). split; [exact Hcr|]. split; [apply KL_set_live; exact HK'|].
  cbn. intros x Hx. rewrite Hlive. apply in_ap_remove.
  - apply Hi. right. exact Hx.
  - inversion Hnd; subst. intros ->. apply H1. exact Hx.
Qed.

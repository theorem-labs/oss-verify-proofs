(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EKSim.v, SHA-256
   7307a6e2fca416fd37e989a9d598619369e01116ff508c5551f8dbd5ebfb3ed8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/PTotal.v, SHA-256
   7aa65e55d0082a6ccfc77496e96b5b8db4214287b55027fa149a2d54b619a7bc and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v, SHA-256
   3343b939e33d9ef3258edee5b8eff1a298ef1d5c1bd800ee9a82b6fda916fda3; 3 files joined in one, each a module with its old
   name; names of files that are joined now; names follow the joined files; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPAAnd2More.v, SHA-256
   3bf50a3b59a349ecbc4cd13a6b42b2622b46799d9ca7b938a9cf534f0a2c6881; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them EquivPAAnd2More.<module>: EKSim, PTotal,
   EquivPA. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run
  LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Checks.Progress LinuxProcessSem.Checks.Sys.DispatchCompute
  EquivalenceDefinition.Equivalence.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode RegsEquivAnd2More InitMem CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree MallocAnd3More KInv KStepAnd2More RSimAnd8More KEv EquivK_iface LB_KernelAndEKPlace MallocCtrl Prog
  LB_WNtfAnd7More ClientAndClientDecide Harness AsanProgDepsAnd2More ImgFacts RSimProgAnd5More LB_WSlotAnd7More
  LB_MainAndModelOKC CRSimAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require UImg.

Module EKSim.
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
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.Sim StdioAnd5More.MPaths STree
  MallocAnd3More.Malloc KInv KStepAnd2More.KStep KStepAnd2More.PState RSimAnd8More.KLink KEv KStepAnd2More.Relim
  RSimAnd8More.StepB EquivK_iface LB_KernelAndEKPlace.EKPlace.
Import ProgDeps.
Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.


Lemma dec_mmap_err_errno : forall atop len avoid rsp e,
  dec_mmap atop len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) = Some e.
Proof.
  intros atop len avoid [r ws zs us cs ci] e H. unfold dec_mmap in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|]].
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (errno_of r); congruence.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (_ && _); discriminate.
  - discriminate.
Qed.

Lemma dec_mmap_none_err_errno : forall atop len avoid rsp e,
  dec_mmap_none atop len avoid rsp = Some (MmErr e) -> errno_of (eff_ret rsp) = Some e.
Proof.
  intros atop len avoid [r ws zs us cs ci] e H. unfold dec_mmap_none in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a n] [|]].
  - destruct cs; [|discriminate]. destruct (errno_of r); congruence.
  - destruct cs; [|discriminate]. destruct (_ && _); discriminate.
  - discriminate.
Qed.

Lemma dec_mprotect_err_errno : forall addr len rsp e,
  dec_mprotect addr len rsp = Some (RgErr e) -> errno_of (eff_ret rsp) = Some e.
Proof.
  intros addr len [r ws zs us cs ci] e H. unfold dec_mprotect in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs as [|[a n] [|]].
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (errno_of r); [congruence|]. destruct (_ =? _); discriminate.
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (_ && _); discriminate.
  - discriminate.
Qed.
End EKSim.

Module PTotal.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs
  LinuxProcessSemantics.LinuxProcessSem.Checks.Progress.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.DispatchCompute.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.MPaths STree MallocAnd3More.Malloc MallocCtrl KInv
  KStepAnd2More.KStep RSimAnd8More.KLink KEv KStepAnd2More.Relim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog RSimAnd8More.StepB
  RSimAnd8More.RSim EKSim LB_WNtfAnd7More.ModelInv.
Import ProgDeps.
Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation M := StdioAnd5More.Monad.M.


Definition PhiP (n : node) (mo : Model) : Prop :=
  minv mo /\ m_halted mo = None /\ nsafe n mo /\ NF n mo.

Lemma nstep_progress_brk : forall req mo, exists rsp mo' evs, nstep (NBrk req) mo rsp mo' evs.
Proof.
  intros req mo. pose proof (receptive (pure_input 214 [Z_to_bv 64 req]) mo) as Hr.
  destruct (syscall_spec_witness (pure_input 214 [Z_to_bv 64 req]) mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_brk_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_brk (pure_input 214 [Z_to_bv 64 req])) by reflexivity.
    apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_brk (pure_input 214 [Z_to_bv 64 req])) in Hr by reflexivity. cbn [in_arg in_args nth pure_input] in Hr.
    revert Hr. destruct (eff0 (Z_to_bv 64 0)) as [r ws zs us cs ci] eqn:Ee. unfold check_brk.
    destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate]. destruct (_ && _); discriminate.
Qed.

Lemma nstep_progress_mmap : forall addr len prot flags mo,
  nsafe (NMmap addr len prot flags) mo -> mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  exists rsp mo' evs, nstep (NMmap addr len prot flags) mo rsp mo' evs.
Proof.
  intros addr len prot flags mo Hsafe Hnr.
  set (i := pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_mmap_iff. split; [split; [exact Hnr|] | exact Hns2].
    rewrite <- (check_syscall_mmap i) by reflexivity.
    apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_mmap i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    (* nsafe NMmap is safe_b /\ the decline guard (Lib/Nodes) *)
    exact (mmap_safe_no_unmodeled _ _ _ _ _ _ _ _ (proj2 Hsafe) (proj1 Hsafe) Hr).
Qed.

Lemma nstep_progress_munmap : forall addr len mo,
  nsafe (NMunmap addr len) mo -> exists rsp mo' evs, nstep (NMunmap addr len) mo rsp mo' evs.
Proof.
  intros addr len mo Hsafe. set (i := pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_munmap_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_munmap i) by reflexivity. apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_munmap i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    exact (munmap_safe_no_unmodeled _ _ _ _ Hsafe Hr).
Qed.

Lemma nstep_progress_mprotect : forall addr len prot mo,
  nsafe (NMprotect addr len prot) mo -> exists rsp mo' evs, nstep (NMprotect addr len prot) mo rsp mo' evs.
Proof.
  intros addr len prot mo Hsafe. set (i := pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]).
  pose proof (receptive i mo) as Hr.
  destruct (syscall_spec_witness i mo) as [eff mo' evs|] eqn:E.
  - destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hr2 & Hns2).
    exists eff2, mo2, evs2. apply nstep_mprotect_iff. split; [| exact Hns2].
    rewrite <- (check_syscall_mprotect i) by reflexivity. apply check_syscall_ok_iff. exact Hr2.
  - exfalso. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hr.
    rewrite (check_syscall_mprotect i) in Hr by reflexivity. cbn [in_arg in_args nth pure_input i] in Hr.
    (* nsafe NMprotect is safe_b /\ the vDSO region-free conjunct *)
    exact (mprotect_safe_no_unmodeled _ _ _ _ _ (proj1 Hsafe) (proj2 Hsafe) Hr).
Qed.

Lemma nstep_progress_settid : forall mo, exists rsp mo' evs, nstep NSetTid mo rsp mo' evs.
Proof.
  intros mo. cbn [nstep]. destruct (m_tid mo) as [t0|] eqn:E.
  - exists (eff0 t0), mo, []. split; [reflexivity|]. exists t0. auto.
  - exists (eff0 (Z_to_bv 64 1)), (with_tid (Z_to_bv 64 1) mo), []. split; [reflexivity|]. exists (Z_to_bv 64 1). split; [reflexivity|].
    rewrite unsigned_lit by lia. unfold Fork.PID_MAX_ENVELOPE. split; [lia| reflexivity].
Qed.

Lemma tglob_PhiP_intro : forall {R} (t : itree node R) mo,
  minv mo -> m_halted mo = None -> tsafe nstep nsafe t mo -> tnf t mo -> tglob nstep PhiP t mo.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo Hmi Hh Hs Hn; cbn -[NF]; [exact I|].
  cbn -[NF] in Hs, Hn. destruct Hs as [Hsafe Hs]. destruct Hn as [HNF Hn].
  split; [split; [exact Hmi|]; split; [exact Hh|]; split; [exact Hsafe| exact HNF]|].
  intros rsp mo' evs Hst. pose proof (minv_preserved _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi'].
  apply IH; [exact Hmi'| exact Hh'| exact (Hs _ _ _ Hst)| exact (Hn _ _ _ Hst)].
Qed.

Definition good_ans (e : MallocAnd3More.Malloc.ev) (z : Z) : Prop :=
  match e with
  | EMmap a len prot flags => Z.land flags MAP_FIXED_Z =? 0 = true -> MallocAnd3More.Malloc.is_err z = false
  | EMprotect _ _ _ => z = 0
  | _ => True
  end.

Fixpoint sgood {R} (P : R -> Prop) (t : stree MallocAnd3More.Malloc.ev Z R) : Prop :=
  match t with
  | SRet r => P r
  | SVis (EUndef _) _ => True
  | SVis (EPeek _ _ _) _ => True
  | SVis e k => forall z, good_ans e z -> sgood P (k z)
  end.

Lemma sgood_vis {R} (P : R -> Prop) e k : (forall z, good_ans e z -> sgood P (k z)) -> sgood P (SVis e k).
Proof. intros H. destruct e; cbn; auto. Qed.

Lemma sgood_bind {A B} (P1 : A -> Prop) (P : B -> Prop) (t : stree MallocAnd3More.Malloc.ev Z A) (f : A -> stree
  MallocAnd3More.Malloc.ev Z B) :
  sgood P1 t -> (forall a, P1 a -> sgood P (f a)) -> sgood P (sbind t f).
Proof.
  induction t as [r|e k IH]; intros Ht Hf; cbn [sbind].
  - apply Hf. exact Ht.
  - destruct e; cbn in Ht |- *; auto.
Qed.

Section Walk.
Context {R : Type}.
Variable P : R -> Prop.
Local Notation sgood := (sgood P).

Lemma guard_sg tag c (k bail : MallocAnd3More.Malloc.M R) : sgood k -> sgood (guard tag c k bail).
Proof. intros Hk. unfold guard. destruct c; [exact Hk| exact I]. Qed.

Lemma queue_sg h m st (k : mstate -> MallocAnd3More.Malloc.M R) bail : (forall st', sgood (k st')) -> sgood (queue h m
  st k bail).
Proof. intros Hk. unfold queue. apply guard_sg. apply guard_sg. destruct (get_head st h); apply Hk. Qed.

Lemma activate_group_sg m st (k : mstate -> Z -> MallocAnd3More.Malloc.M R) bail : (forall st' z, sgood (k st' z)) ->
  sgood (activate_group m st k bail).
Proof. intros Hk. unfold activate_group. apply guard_sg. apply Hk. Qed.

Lemma am_take_sg st (k : mstate -> optr -> MallocAnd3More.Malloc.M R) bail : (forall st' m, sgood (k st' (Some m))) ->
  sgood (am_take st k bail).
Proof. intros Hk. unfold am_take. destruct (c_avail_meta (ctx st)); [apply Hk| exact I]. Qed.

Lemma am_carve_sg st p (k : mstate -> optr -> MallocAnd3More.Malloc.M R) bail : (forall st' m, sgood (k st' (Some m)))
  -> sgood (am_carve st p k bail).
Proof. intros Hk. unfold am_carve. apply am_take_sg. exact Hk. Qed.

Lemma am_finish_sg st nu (k : mstate -> optr -> MallocAnd3More.Malloc.M R) bail : (forall st' m, sgood (k st' (Some m)))
  -> sgood (am_finish st nu k bail).
Proof.
  intros Hk. unfold am_finish. destruct (c_avail_meta_areas (ctx st)) as [p|]; [|exact I].
  destruct (if negb (snd p mod PGSZ =? 0) then false else nu); [|apply am_carve_sg; exact Hk].
  cbn -[am_carve]. intros z ->. cbn -[am_carve]. apply am_carve_sg. exact Hk.
Qed.

Lemma am_after_brk_sg st nu (k : mstate -> optr -> MallocAnd3More.Malloc.M R) bail : (forall st' m, sgood (k st' (Some
  m))) -> sgood (am_after_brk st nu k bail).
Proof.
  intros Hk. unfold am_after_brk. destruct (c_avail_meta_area_count (ctx st) =? 0); [|apply am_finish_sg; exact Hk].
  cbn -[am_finish new_region MallocAnd3More.Malloc.mmap_answer_ok MallocAnd3More.Malloc.is_err]. intros z Hz. destruct
    (negb (MallocAnd3More.Malloc.mmap_answer_ok _ _ _ z)); [exact I|].
  rewrite (Hz eq_refl). destruct (new_region RKMeta z _ st) as [st1 rid]. apply am_finish_sg. exact Hk.
Qed.

Ltac sgauto Hk :=
  repeat first
    [ exact I
    | apply Hk
    | apply am_after_brk_sg; [exact Hk]
    | apply am_finish_sg; [exact Hk]
    | apply am_take_sg; [exact Hk]
    | apply guard_sg
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (SVis _ _) => apply sgood_vis; intros ? ?
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      end ].

Lemma alloc_meta_sg st (k : mstate -> optr -> MallocAnd3More.Malloc.M R) bail : (forall st' m, sgood (k st' (Some m)))
  -> sgood (alloc_meta st k bail).
Proof.
  intros Hk. unfold alloc_meta.
  generalize (if c_init_done (ctx st) =? 0 then upd_ctx (fun c : mctx => set_init_done 1 (set_secret (s_secret st) c)) st else st). intros st0.
  sgauto Hk.
Qed.

Lemma ta_fin_sg st m mask (k : mstate -> Z -> MallocAnd3More.Malloc.M R) : (forall st' z, sgood (k st' z)) -> sgood
  (ta_fin st m mask k).
Proof. intros Hk. unfold ta_fin. apply Hk. Qed.

Lemma try_avail_sg sc st (k : mstate -> Z -> MallocAnd3More.Malloc.M R) bail : (forall st' z, sgood (k st' z)) -> sgood
  (try_avail sc st k bail).
Proof.
  intros Hk. unfold try_avail.
  repeat first
    [ exact I
    | apply Hk
    | apply ta_fin_sg; [exact Hk]
    | apply guard_sg
    | apply activate_group_sg; intros ? ?
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      end ].
Qed.

Lemma ag_tail_sg lay st sc m p cnt ai (k : mstate -> optr -> MallocAnd3More.Malloc.M R) : (forall st' g, sgood (k st'
  (Some g))) -> sgood (ag_tail lay st sc m p cnt ai k).
Proof. intros Hk. unfold ag_tail. apply Hk. Qed.

Lemma alloc_group_sg lay (aslot : mstate -> Z -> Z -> (mstate -> Z -> MallocAnd3More.Malloc.M R) ->
  MallocAnd3More.Malloc.M R -> MallocAnd3More.Malloc.M R) st sc req (k : mstate -> optr -> MallocAnd3More.Malloc.M R)
  bail :
  (forall st' g, sgood (k st' (Some g))) ->
  (forall st' sc' req' k', (forall st'' idx, 0 <= idx -> sgood (k' st'' idx)) -> sgood (aslot st' sc' req' k' bail)) ->
  sgood (alloc_group R lay aslot st sc req k bail).
Proof.
  intros Hk Has. unfold alloc_group. apply alloc_meta_sg. intros st1 m.
  repeat first
    [ exact I
    | apply ag_tail_sg; [exact Hk]
    | progress (cbv zeta)
    | lazymatch goal with
      | |- sgood (SVis _ _) => apply sgood_vis; intros ? HANS
      | |- sgood (if MallocAnd3More.Malloc.is_err ?r then _ else _) => rewrite (HANS eq_refl)
      | |- sgood (if ?c then _ else _) => destruct c
      | |- sgood (match ?x with _ => _ end) => destruct x
      | |- sgood (aslot _ _ _ _ _) => apply Has; intros ? idx Hidx; replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia)
      end ].
Qed.

Lemma ctz32_nonneg m : 0 <= ctz32 m.
Proof. unfold ctz32. apply Z.log2_nonneg. Qed.

Lemma alloc_slot_sg lay : forall fuel st sc req (k : mstate -> Z -> MallocAnd3More.Malloc.M R) bail,
  (forall st' idx, 0 <= idx -> sgood (k st' idx)) -> sgood (alloc_slot lay fuel st sc req k bail).
Proof.
  induction fuel as [|f IH]; intros st sc req k bail Hk; cbn [alloc_slot]; [exact I|].
  apply try_avail_sg. intros st1 first. destruct (negb (first =? 0)); [apply Hk; apply ctz32_nonneg|].
  apply alloc_group_sg.
  - intros st2 g. cbn. apply queue_sg. intros st4. apply Hk. lia.
  - intros st' sc' req' k' Hk'. apply IH. exact Hk'.
Qed.

Lemma malloc_small_ctrl_sg lay st n (k : mstate -> option (aptr * Z) -> MallocAnd3More.Malloc.M R) bail :
  (forall st' g i, sgood (k st' (Some (g, i)))) -> sgood (malloc_small_ctrl lay st n k bail).
Proof.
  intros Hk. unfold malloc_small_ctrl. cbn beta iota zeta.
  match goal with |- sgood (match ?g with _ => _ end) => destruct g as [gp|] end;
    [match goal with |- sgood (if ?c then _ else _) => destruct c end; [apply Hk|] |];
    (apply alloc_slot_sg; intros st1 idx Hidx; replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
     destruct (active st1 _) as [gp'|]; [apply Hk| exact I]).
Qed.
End Walk.

Lemma malloc_core_sg lay st n : size_overflows n = false ->
  sgood (fun r : mstate * option (aptr * Z) => snd r <> None) (malloc_core lay st n).
Proof.
  intros Hov. unfold malloc_core. rewrite Hov.
  destruct (MMAP_THRESHOLD <=? n).
  - repeat first
      [ exact I
      | progress (cbv zeta)
      | lazymatch goal with
        | |- sgood _ (SRet _) => cbn; discriminate
        | |- sgood _ (MallocAnd3More.Malloc.ret _) => cbn; discriminate
        | |- sgood _ (SVis _ _) => apply sgood_vis; intros ? HANS
        | |- sgood _ (if MallocAnd3More.Malloc.is_err ?r then _ else _) => rewrite (HANS eq_refl)
        | |- sgood _ (if ?c then _ else _) => destruct c
        | |- sgood _ (match ?x with _ => _ end) => destruct x
        | |- sgood _ (alloc_meta _ _ _) => apply alloc_meta_sg; intros ? ?
        end ].
  - apply malloc_small_ctrl_sg. intros st' g i. cbn. discriminate.
Qed.

Lemma cmalloc_sg cs n : size_overflows n = false ->
  sgood (fun r : mstate * option cptr => snd r <> None) (cmalloc cs n).
Proof.
  intros Hov. unfold cmalloc. eapply sgood_bind; [apply malloc_core_sg; exact Hov|].
  intros [st1 [[g idx]|]] H; cbn in H |- *; [discriminate| exfalso; apply H; reflexivity].
Qed.


Lemma is_err_of_addr_ok : forall atop len avoid a, 0 < len -> atop < 2^63 -> mmap_addr_ok atop len avoid a = true ->
  MallocAnd3More.Malloc.is_err a = false.
Proof.
  intros atop len avoid a Hlen Hat H. apply mmap_addr_ok_true in H as [(_ & Ha & Hc) _].
  pose proof (mmap_len_ge len Hlen). unfold MallocAnd3More.Malloc.is_err, MallocAnd3More.Malloc.TWO64. apply Z.ltb_ge.
    lia.
Qed.

Lemma tpath_sys_then {St A B} (n : node) (dec : resp -> option A) (k : A -> M St B) (s : St) mo tr x mo' :
  tpath nstep (mbind (msys n dec) k s) mo tr x mo' ->
  exists rsp mo1 evs, nstep n mo rsp mo1 evs /\
    ((x = Unr /\ tr = evs /\ dec rsp = None) \/ (exists a tr2, dec rsp = Some a /\ tpath nstep (k a s) mo1 tr2 x mo' /\ tr = evs ++ tr2)).
Proof.
  intros Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
  - apply tpath_msys_any in Hp as (rsp & Hst & E). exists rsp, mo', tr. split; [exact Hst|]. left.
    destruct (dec rsp); [discriminate|]. auto.
  - apply tpath_msys_ok in Hp1 as (rsp & Hst & Hd & ->). exists rsp, mo1, tr1. split; [exact Hst|]. right. exists a, tr2. auto.
Qed.

Ltac pure_tail H :=
  repeat first
    [ apply tpath_mret in H as (? & ? & ?)
    | apply tpath_mupd in H as (? & ? & ?)
    | apply tpath_mbind_any in H as [[H ?]|(? & ? & ? & ? & ? & ? & H & ?)]
    | match type of H with tpath _ (match ?a with _ => _ end _) _ _ _ _ => destruct a end ];
  subst.

Lemma ev_step_silent : forall atop e s mo tr x mo', tpath nstep (ev_step atop e s) mo tr x mo' -> tr = [].
Proof.
  intros atop e s mo tr x mo' Hp. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step] in Hp.
  - destruct (req =? 0).
    + apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NBrk 0) _ _ _ _ I Hst) as [_ ->].
      destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
    + unfold mbind at 1 in Hp. unfold mget in Hp. cbn [ebind ITree.bind fst snd] in Hp.
      apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NBrk req) _ _ _ _ I Hst) as [_ ->].
      destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
      (apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC); pose proof (nstep_mm_vm_only (NMmap addr len prot flags) _ _ _ _ I Hst) as [_ ->];
       destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]; pure_tail Hp; reflexivity).
  - apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NMunmap addr len) _ _ _ _ I Hst) as [_ ->].
    destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). pose proof (nstep_mm_vm_only (NMprotect addr len prot) _ _ _ _ I Hst) as [_ ->].
    destruct HC as [(-> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [reflexivity|]. pure_tail Hp; reflexivity.
  - cbn in Hp. destruct Hp as (_ & _ & ->). reflexivity.
  - cbn in Hp. destruct Hp as (_ & _ & ->). reflexivity.
Qed.

Lemma ev_step_noexit : forall atop e s mo tr, ~ texit nstep nexit (ev_step atop e s) mo tr.
Proof.
  intros atop e s mo tr Hx. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step] in Hx.
  - destruct (req =? 0).
    + apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)|].
      apply texit_mbind in Hx as [Hx|(? & ? & ? & ? & ? & ? & Hx & ?)]; [exact (texit_mupd _ _ _ _ Hx)| exact (texit_mret _ _ _ _ Hx)].
    + unfold mbind at 1 in Hx. unfold mget in Hx. cbn [ebind ITree.bind fst snd] in Hx.
      apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)|].
      destruct a; [apply texit_mbind in Hx as [Hx|(? & ? & ? & ? & ? & ? & Hx & ?)]; [exact (texit_mupd _ _ _ _ Hx)| exact (texit_mret _ _ _ _ Hx)]| exact (texit_mret _ _ _ _ Hx)].
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
      (apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)]).
  - apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)].
  - apply texit_mbind in Hx as [Hx|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hx & ->)]; [(eapply texit_msys_nonexit; [| exact Hx]; exact I)| exact (texit_mret _ _ _ _ Hx)].
  - exact Hx.
  - exact Hx.
Qed.

Lemma ev_step_good : forall atop e s mo tr z s' mo',
  atop < 2^63 ->
  match e with EMmap _ len _ _ => 0 < len | _ => True end ->
  tglob nstep PhiP (ev_step atop e s) mo -> tpath nstep (ev_step atop e s) mo tr (Ok (z, s')) mo' -> good_ans e z.
Proof.
  intros atop e s mo tr z s' mo' Hat Hlen HG Hp. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [good_ans]; auto.
  - cbn [ev_step] in HG, Hp. intros EF. rewrite EF in HG, Hp. cbn [negb] in HG, Hp.
    assert (HNF : NF (NMmap addr len prot flags) mo).
    { destruct (prot =? 0); cbn -[NF PhiP] in HG; (destruct HG as [HP _]; destruct HP as (_ & _ & _ & HNF); exact HNF). }
    destruct (prot =? 0);
      (apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC); destruct HC as [(E & _)|(a & tr2 & Hd & Hp & _)]; [discriminate|];
       apply (proj1 (tpath_mret _ _ _ _ _ _)) in Hp as (E & _ & _)).
    + destruct a as [e|x]; [exfalso; pose proof (dec_mmap_none_err_errno _ _ _ _ _ Hd) as He; rewrite (HNF _ _ _ Hst) in He; discriminate|].
      injection E as -> _. destruct (dec_mmap_none_Some _ _ _ _ _ Hd) as (ci & _ & Hok). eapply is_err_of_addr_ok; [exact Hlen| exact Hat| exact Hok].
    + destruct a as [e|x]; [exfalso; pose proof (dec_mmap_err_errno _ _ _ _ _ Hd) as He; rewrite (HNF _ _ _ Hst) in He; discriminate|].
      injection E as -> _. destruct (dec_mmap_Some _ _ _ _ _ Hd) as (ci & _ & Hok). eapply is_err_of_addr_ok; [exact Hlen| exact Hat| exact Hok].
  - cbn [ev_step] in HG, Hp.
    assert (HNF : NF (NMprotect addr len prot) mo).
    { cbn -[NF PhiP] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & _ & HNF). exact HNF. }
    apply tpath_sys_then in Hp as (rsp & mo1 & evs & Hst & HC). destruct HC as [(E & _)|(a & tr2 & Hd & Hp & _)]; [discriminate|].
    apply (proj1 (tpath_mret _ _ _ _ _ _)) in Hp as (E & _ & _). injection E as -> _.
    destruct a as [e|b]; [|reflexivity]. exfalso.
    unfold dec_mprotect_rw in Hd. destruct (dec_mprotect addr len rsp) as [[e'|[|]]|] eqn:Hd'; try discriminate.
    pose proof (dec_mprotect_err_errno _ _ _ _ Hd') as He. rewrite (HNF _ _ _ Hst) in He. discriminate.
Qed.

Lemma ev_step_exists : forall atop e s mo,
  match e with
  | EBrk req => True
  | EMmap addr len prot flags => nsafe (NMmap addr len prot flags) mo /\ mmap_noreserve_b (Z_to_bv 64 flags) = false
  | EMunmap addr len => nsafe (NMunmap addr len) mo
  | EMprotect addr len prot => nsafe (NMprotect addr len prot) mo
  | _ => True
  end ->
  exists tr r mo', tpath nstep (ev_step atop e s) mo tr r mo'.
Proof.
  intros atop e s mo He.
  assert (SYS : forall A B (n : node) (dec : resp -> option A) (k : A -> M PState B) rsp mo1 evs,
            nstep n mo rsp mo1 evs ->
            (forall a, exists tr r mo', tpath nstep (k a s) mo1 tr r mo') ->
            exists tr r mo', tpath nstep (mbind (msys n dec) k s) mo tr r mo').
  { intros A B n dec k rsp mo1 evs Hst Hk. destruct (dec rsp) as [a|] eqn:Hd.
    - destruct (Hk a) as (tr & r & mo' & Hp). exists (evs ++ tr), r, mo'. unfold mbind. apply tpath_ebind. right.
      exists evs, (a, s), mo1, tr. split; [| auto]. unfold msys. apply tpath_enode. exists rsp. rewrite Hd. auto.
    - exists evs, Unr, mo1. unfold mbind. apply tpath_ebind. left. split; [| reflexivity]. unfold msys. apply tpath_enode. exists rsp. rewrite Hd. auto. }
  assert (RET : forall A (a : A) (s1 : PState) mo1, exists tr r mo', tpath nstep (mret a s1) mo1 tr r mo').
  { intros A a s1 mo1. exists [], (Ok (a, s1)), mo1. cbn. auto. }
  assert (UPD : forall (f : PState -> PState) (s1 : PState) mo1 B (k : unit -> M PState B),
            (forall s2, exists tr r mo', tpath nstep (k tt s2) mo1 tr r mo') -> exists tr r mo', tpath nstep (mbind (mupd f) k s1) mo1 tr r mo').
  { intros f s1 mo1 B k Hk. destruct (Hk (f s1)) as (tr & r & mo' & Hp). exists tr, r, mo'. unfold mbind, mupd. cbn [ebind ITree.bind fst snd]. exact Hp. }
  destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step].
  - destruct (req =? 0).
    + destruct (nstep_progress_brk 0 mo) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros a. apply UPD. intros s2. apply RET.
    + unfold mbind at 1. unfold mget. cbn [ebind ITree.bind fst snd].
      destruct (nstep_progress_brk req mo) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros [|]; [apply UPD; intros; apply RET| apply RET].
  - destruct He as [Hsafe Hnr]. destruct (nstep_progress_mmap addr len prot flags mo Hsafe Hnr) as (rsp & mo1 & evs & Hst).
    destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)]; (eapply SYS; [exact Hst|]; intros; apply RET).
  - destruct (nstep_progress_munmap addr len mo He) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros; apply RET.
  - destruct (nstep_progress_mprotect addr len prot mo He) as (rsp & mo1 & evs & Hst). eapply SYS; [exact Hst|]. intros; apply RET.
  - exists [], Unr, mo. cbn. auto.
  - exists [], Unr, mo. cbn. auto.
Qed.

Lemma membed_silent {R} atop (t : stree MallocAnd3More.Malloc.ev Z R) : forall s mo tr x mo', tpath nstep (membed atop t
  s) mo tr x mo' -> tr = [].
Proof.
  induction t as [r|e k IH]; intros s mo tr x mo' Hp; cbn [membed] in Hp.
  - apply tpath_mret in Hp as (_ & _ & ->). reflexivity.
  - apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & z & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + eapply ev_step_silent. exact Hp.
    + rewrite (ev_step_silent _ _ _ _ _ _ _ Hp1), (IH _ _ _ _ _ _ Hp2). reflexivity.
Qed.

Lemma membed_noexit {R} atop (t : stree MallocAnd3More.Malloc.ev Z R) : forall s mo tr, ~ texit nstep nexit (membed atop
  t s) mo tr.
Proof.
  induction t as [r|e k IH]; intros s mo tr Hx; cbn [membed] in Hx.
  - exact (texit_mret _ _ _ _ Hx).
  - apply texit_mbind in Hx as [Hx|(tr1 & z & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (ev_step_noexit _ _ _ _ _ Hx)| exact (IH _ _ _ _ Hx)].
Qed.

Lemma ev_step_nsafe : forall atop e s mo, tglob nstep PhiP (ev_step atop e s) mo ->
  match e with
  | EMmap addr len prot flags => nsafe (NMmap addr len prot flags) mo
  | EMunmap addr len => nsafe (NMunmap addr len) mo
  | EMprotect addr len prot => nsafe (NMprotect addr len prot) mo
  | _ => True
  end.
Proof.
  intros atop e s mo HG. destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; auto; cbn [ev_step] in HG.
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)]; cbn -[NF PhiP nsafe] in HG; destruct HG as [HP _]; destruct HP as (_ & _ & HS & _); exact HS.
  - cbn -[NF PhiP nsafe] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & HS & _). exact HS.
  - cbn -[NF PhiP nsafe] in HG. destruct HG as [HP _]. destruct HP as (_ & _ & HS & _). exact HS.
Qed.

Lemma noreserve_MAPF : mmap_noreserve_b (Z_to_bv 64 MAPF) = false. Proof. vm_compute. reflexivity. Qed.
Lemma noreserve_MAPFX : mmap_noreserve_b (Z_to_bv 64 MAPFX) = false. Proof. vm_compute. reflexivity. Qed.

Lemma membed_stot {R} (t : stree MallocAnd3More.Malloc.ev Z R) : forall Post (G : PState -> Model -> Prop) L s mo (P : R
  -> Prop),
  frame_ok G -> ctree_ok L t Post -> KL L (ps_brk s) mo -> G s mo -> sgood P t -> tglob nstep PhiP (membed (ld_atop L) t s) mo ->
  (forall tr x mo', tpath nstep (membed (ld_atop L) t s) mo tr x mo' -> match x with Unr => True | Ok (r, _) => P r end)
  /\ (exists x mo', tpath nstep (membed (ld_atop L) t s) mo [] x mo').
Proof.
  induction t as [r|e k IH]; intros Post G L s mo P HG Hok HK HGs Hsg HT; cbn [membed] in HT |- *.
  - split.
    + intros tr x mo' Hp. apply tpath_mret in Hp as (-> & _ & _). exact Hsg.
    + exists (Ok (r, s)), mo. cbn. auto.
  - cbn [ctree_ok] in Hok. destruct Hok as [Hpre Hk].
    assert (NOTUP : match e with EUndef _ | EPeek _ _ _ => False | _ => True end) by (destruct e; cbn in Hpre; auto).
    assert (Hsgk : forall z, good_ans e z -> sgood P (k z)) by (destruct e; cbn in Hsg; auto; destruct NOTUP).
    assert (Hlen : match e with EMmap _ len _ _ => 0 < len | _ => True end).
    { destruct e; auto. cbn in Hpre. destruct Hpre as [(_ & _ & _ & _ & Hl)|(cur & _ & _ & -> & _)]; [lia| unfold PGSZ; lia]. }
    pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTe.
    pose proof (KL_atop_lt _ _ _ HK) as HKat.
    assert (STEP : forall tr1 z s1 mo1, tpath nstep (ev_step (ld_atop L) e s) mo tr1 (Ok (z, s1)) mo1 ->
              tr1 = [] /\ answer_ok L e z = true /\ KL (event_post L e z) (ps_brk s1) mo1 /\ G s1 mo1 /\ good_ans e z
              /\ tglob nstep PhiP (membed (ld_atop L) (k z) s1) mo1).
    { intros tr1 z s1 mo1 Hp1.
      pose proof (ev_step_spec L e G s HG Hpre s mo (conj eq_refl (conj HK HGs))) as W.
      pose proof (twf_tpath _ _ _ _ _ _ W Hp1) as HQ. cbn [fst snd] in HQ. destruct HQ as (Hans & HK1 & HG1 & _).
      split; [exact (ev_step_silent _ _ _ _ _ _ _ Hp1)|]. split; [exact Hans|]. split; [exact HK1|]. split; [exact HG1|].
      split; [exact (ev_step_good _ _ _ _ _ _ _ _ (proj2 HKat) Hlen HTe Hp1)|].
      exact (tglob_ebind_r nstep PhiP _ _ _ _ _ _ HT Hp1). }
    split.
    + intros tr x mo' Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & z & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [exact I|].
      destruct (STEP _ _ _ _ Hp1) as (-> & Hans & HK1 & HG1 & Hgood & HT1).
      rewrite <- (event_post_atop L e z) in HT1, Hp2.
      exact (proj1 (IH z Post G (event_post L e z) s1 mo1 P HG (Hk z Hans) HK1 HG1 (Hsgk z Hgood) HT1) _ _ _ Hp2).
    + assert (HEX : exists tr x mo', tpath nstep (ev_step (ld_atop L) e s) mo tr x mo').
      { apply ev_step_exists. pose proof (ev_step_nsafe (ld_atop L) e s mo HTe) as HS. destruct e; auto.
        split; [exact HS|]. cbn in Hpre. destruct Hpre as [(_ & _ & -> & _)|(cur & _ & _ & _ & _ & ->)]; [apply noreserve_MAPF| apply noreserve_MAPFX]. }
      destruct HEX as (tr0 & x0 & mo0 & Hp0). pose proof (ev_step_silent _ _ _ _ _ _ _ Hp0) as ->.
      destruct x0 as [|[z s1]].
      * exists Unr, mo0. unfold mbind. apply tpath_ebind. left. auto.
      * destruct (STEP _ _ _ _ Hp0) as (_ & Hans & HK1 & HG1 & Hgood & HT1).
        rewrite <- (event_post_atop L e z) in HT1.
        destruct (proj2 (IH z Post G (event_post L e z) s1 mo0 P HG (Hk z Hans) HK1 HG1 (Hsgk z Hgood) HT1)) as (x & mo' & Hp2).
        rewrite (event_post_atop L e z) in Hp2.
        exists x, mo'. unfold mbind. apply tpath_ebind. destruct x as [|[r s2]].
        -- right. exists [], (z, s1), mo0, []. auto.
        -- right. exists [], (z, s1), mo0, []. auto.
Qed.


Local Notation STOTP := (STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

Lemma vm_only_tables : forall mo mo', vm_only mo mo' -> m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo.
Proof. intros mo mo' (Hfd & _ & Hfs & _). unfold m_fds, m_fs. rewrite Hfd, Hfs. auto. Qed.

Definition FRZ (G : PState -> Model -> Prop) (s0 : PState) (mo0 : Model) : PState -> Model -> Prop :=
  fun s mo => G s mo /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ m_fds mo = m_fds mo0 /\ m_fs mo = m_fs mo0.

Lemma frame_ok_FRZ G s0 mo0 : frame_ok G -> frame_ok (FRZ G s0 mo0).
Proof.
  intros HG s s' mo mo' Hfa Hso Hv (HGs & E1 & E2 & E3 & E4). destruct (vm_only_tables _ _ Hv) as [E5 E6].
  split; [eapply HG; eauto|]. repeat split; congruence.
Qed.

Theorem raw_malloc_STOT : forall X (G : PState -> Model -> Prop) n s mo,
  frame_ok G -> OWN X G s mo -> 0 <= n -> size_overflows n = false ->
  tglob nstep PhiP (raw_malloc n s) mo ->
  STOTP (raw_malloc n s) mo
        (fun r s' mo' => exists p, r = Some p /\ OWN (p :: X) G s' mo' /\ n < 2^63
                         /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  intros X G n s mo HG HO Hn Hov HT.
  pose proof (raw_malloc_spec X (FRZ G s mo) n (frame_ok_FRZ G s mo HG) Hn s mo ltac:(eapply OWN_weakG; [exact HO|]; intros; repeat split; auto)) as W.
  destruct HO as [(L & Hcr & HK & Hi) [Hnd HGs]].
  pose proof (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cmalloc_contract_proof _ _ _ Hcr Hn) as Hok.
  unfold raw_malloc in HT, W |- *. unfold mbind at 1 in HT. unfold mbind at 1 in W. unfold mbind at 1. unfold mget in HT, W |- *. cbn [ebind ITree.bind fst snd] in HT, W |- *.
  rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hcr) in HT, W |- *.
  pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTm.
  destruct (membed_stot (cmalloc (ps_m s) n) _ (FRZ G s mo) L s mo (fun r => snd r <> None) (frame_ok_FRZ G s mo HG) Hok HK
              ltac:(repeat split; auto) (cmalloc_sg _ _ Hov) HTm) as [SOUND (x0 & mo0 & EX)].
  split; [| split].
  - intros tr x mo' Hp. pose proof (twf_tpath _ _ _ _ _ _ W Hp) as HQ. cbn [fst snd] in HQ.
    apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & [st' p] & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [destruct HQ|].
    pose proof (SOUND _ _ _ Hp1) as HS. cbn [snd] in HS. rewrite (membed_silent _ _ _ _ _ _ _ Hp1).
    unfold mbind, mupd in Hp2. cbn [ebind ITree.bind fst snd] in Hp2. apply tpath_mret in Hp2 as (-> & -> & ->). split; [reflexivity|].
    destruct p as [c|]; [| exfalso; apply HS; reflexivity]. cbn [fst snd] in HQ. destruct HQ as [HO' Hn63].
    pose proof (OWN_G _ _ _ _ HO') as (HGs' & Hso & Hfa & Hfds & Hfs).
    eexists _, _. split; [reflexivity|]. exists (c, fresh_off st' c n). split; [reflexivity|]. split; [eapply OWN_weakG; [exact HO'|]; intros [? _]; assumption|]. auto.
  - intros tr Hx. apply texit_mbind in Hx as [Hx|(tr1 & sp & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (membed_noexit _ _ _ _ _ Hx)|].
    destruct sp as [st' p]. unfold mbind, mupd in Hx. cbn [ebind ITree.bind fst snd] in Hx. exact Hx.
  - destruct x0 as [|[[st' p] s1]].
    +
      exfalso. assert (Hp : tpath nstep (mbind (membed (ld_atop L) (cmalloc (ps_m s) n)) (fun x => let '(st', p) := x in mupd (set_m st') ;;; mret match p with Some slot => Some (slot, fresh_off st' slot n) | None => None end) s) mo [] Unr mo0).
      { unfold mbind at 1. apply tpath_ebind. left. auto. }
      exact (twf_tpath _ _ _ _ _ _ W Hp).
    + eexists _, _. unfold mbind at 1. apply tpath_ebind. right. exists [], (st', p, s1), mo0, []. split; [exact EX|]. split; [| reflexivity].
      cbn. auto.
Qed.

Theorem raw_free_STOT : forall X (G : PState -> Model -> Prop) p s mo,
  frame_ok G -> OWN (p :: X) G s mo ->
  tglob nstep PhiP (raw_free p s) mo ->
  STOTP (raw_free p s) mo
        (fun _ s' mo' => OWN X G s' mo' /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  intros X G p s mo HG HO HT.
  pose proof (raw_free_spec X (FRZ G s mo) p (frame_ok_FRZ G s mo HG) s mo ltac:(eapply OWN_weakG; [exact HO|]; intros; repeat split; auto)) as W.
  destruct HO as [(L & Hcr & HK & Hi) [Hnd HGs]].
  assert (Hin : In (fst p) (ld_live L)) by (apply Hi; left; reflexivity).
  pose proof (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.cfree_contract_proof _ _ _ Hcr Hin) as Hok.
  unfold raw_free in HT, W |- *. unfold mbind at 1 in HT. unfold mbind at 1 in W. unfold mbind at 1. unfold mget in HT, W |- *. cbn [ebind ITree.bind fst snd] in HT, W |- *.
  rewrite (MallocngStepsAndInvariant_AllocMeta.MI_Contracts.creach_atop _ _ Hcr) in HT, W |- *.
  pose proof (tglob_ebind_l nstep PhiP _ _ _ HT) as HTm.
  destruct (membed_stot (cfree (ps_m s) (Some (fst p))) _ (FRZ G s mo) L s mo (fun _ => True) (frame_ok_FRZ G s mo HG) Hok HK
              ltac:(repeat split; auto) ltac:(clear; induction (cfree (ps_m s) (Some (fst p))) as [|e k IH]; cbn; [exact I| destruct e; auto]) HTm) as [_ (x0 & mo0 & EX)].
  split; [| split].
  - intros tr x mo' Hp. pose proof (twf_tpath _ _ _ _ _ _ W Hp) as HQ. cbn [fst snd] in HQ.
    apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & st' & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)]; [destruct HQ|].
    rewrite (membed_silent _ _ _ _ _ _ _ Hp1). apply tpath_mupd in Hp2 as (-> & -> & ->). split; [reflexivity|].
    rename HQ into HO'. pose proof (OWN_G _ _ _ _ HO') as (HGs' & Hso & Hfa & Hfds & Hfs).
    eexists _, _. split; [reflexivity|]. split; [eapply OWN_weakG; [exact HO'|]; intros [? _]; assumption|]. auto.
  - intros tr Hx. apply texit_mbind in Hx as [Hx|(tr1 & sp & s1 & mo1 & tr2 & _ & Hx & ->)]; [exact (membed_noexit _ _ _ _ _ Hx)| exact (texit_mupd _ _ _ _ Hx)].
  - destruct x0 as [|[st' s1]].
    + exfalso. assert (Hp : tpath nstep (mbind (membed (ld_atop L) (cfree (ps_m s) (Some (fst p)))) (fun st' => mupd (set_m st')) s) mo [] Unr mo0).
      { unfold mbind. apply tpath_ebind. left. auto. }
      exact (twf_tpath _ _ _ _ _ _ W Hp).
    + eexists _, _. unfold mbind. apply tpath_ebind. right. exists [], (st', s1), mo0, []. split; [exact EX|]. split; [| reflexivity]. cbn. auto.
Qed.

Theorem startup_STOT : forall s mo, minv mo -> m_halted mo = None ->
  STOTP (startup s) mo (fun _ s' mo' => s' = s /\ m_vmmaps mo' = m_vmmaps mo /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ minv mo' /\ m_halted mo' = None).
Proof.
  intros s mo Hmi Hh. unfold startup.
  eapply STOT_bind; [| intros a s' mo' H; exact (STOT_mono _ _ _ _ _ _ (STOT_ret _ _ tt s' mo') ltac:(intros ? ? ? (-> & -> & ->); exact H))].
  apply STOT_sys.
  - intros rsp mo' evs Hst. pose proof (minv_preserved _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi'].
    pose proof (nstep_dec_set_tid mo _ _ _ Hmi Hst) as (-> & t & Hd & _ & _). split; [reflexivity|]. exists t. split; [exact Hd|].
    cbn [nstep] in Hst. destruct Hst as (_ & t' & -> & Ht). split; [reflexivity|].
    destruct (m_tid mo); [destruct Ht as [_ ->]; auto 6| destruct Ht as [_ ->]]. rewrite m_vmmaps_with_tid, m_fds_with_tid, m_fs_with_tid. auto 6.
  - intros code mo' Hx. exact Hx.
  - apply nstep_progress_settid.
Qed.
End PTotal.

Module EquivPA.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.MPaths STree MallocAnd3More.Malloc
  StdioAnd5More.Stdio ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver KStepAnd2More.PState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog RSimAnd8More.StepB
  RSimAnd8More.KLink KEv LB_WNtfAnd7More.ModelInv ImgFacts RSimProgAnd5More.EquivShared RSimProgAnd5More.EquivProg
  RSimAnd8More.RSim RSimProgAnd5More.RSimProg RSimProgAnd5More.SizeHist PTotal AsanProgDepsAnd2More.ProgA
  LB_WSlotAnd7More.LB_StmtA LB_MainAndModelOKC.LB_Main EquivK_iface.
Import ProgDeps.
Import CTree.
Import RSimAnd8More.CMonad CRSimAnd7More.CRSim CRSimAnd7More.ProgC CRSimAnd7More.ProgAC LB_MainAndModelOKC.ModelOKC.
Import TopLevel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := StdioAnd5More.Monad.M.
Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Definition init_fds : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1)); (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

Lemma m_fds_mo0 : forall segs lim en inp, m_fds (mo0 segs lim en inp) = init_fds.
Proof. intros segs lim [? ? ?] inp. reflexivity. Qed.
Lemma m_fs_mo0 : forall segs lim en inp, m_fs (mo0 segs lim en inp) = in_fs inp.
Proof. intros segs lim [? ? ?] inp. reflexivity. Qed.


Definition CRUNX (q : Z) : Z := RUNX q ClientAndClientDecide.Client.CLIENT_MAX_REQS
  ClientAndClientDecide.Client.CLIENT_REQ_MAX.
Lemma CRUNX_eq q : CRUNX q = 4 * (2 * (32768 + q)).
Proof. unfold CRUNX, RUNX, FC, ClientAndClientDecide.Client.CLIENT_MAX_REQS,
  ClientAndClientDecide.Client.CLIENT_REQ_MAX. reflexivity. Qed.
Lemma client_nreq : (ClientAndClientDecide.Client.CLIENT_MAX_REQS <= 2)%nat. Proof. unfold
  ClientAndClientDecide.Client.CLIENT_MAX_REQS. lia. Qed.
Lemma client_rmax : 0 <= ClientAndClientDecide.Client.CLIENT_REQ_MAX <= REQMAX. Proof. unfold
  ClientAndClientDecide.Client.CLIENT_REQ_MAX, REQMAX. lia. Qed.

Section ASide.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable MI2 : Model -> Prop.
Variables (rsP rsA : Z).

Local Notation STOT2 := (STOT (St:=ASt A) step2 (fun R0 => texit (R:=R0) step2 nexit)).

Record AAllocOK : Type := mkAAllocOK {
  ok_sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e;
  ok_same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e;
  ok_io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e;
  ok_MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n -> MI2 mo -> m_halted mo = None -> MI2 mo' /\ m_halted mo' = None;
  ok_get_set : forall v s, a_so A (a_set_so A v s) = v;
  ok_set_set : forall v w s, a_set_so A v (a_set_so A w s) = a_set_so A v s;
  ok_set_get : forall s, a_set_so A (a_so A s) s = s;
  ok_addr_so : forall v s p, aptr_addr A (a_set_so A v s) p = aptr_addr A s p;
  AI : list (aptr A * Z) -> ASt A -> Model -> Prop;
  ok_AI_perm : forall Y Y' s mo, Permutation Y Y' -> AI Y s mo -> AI Y' s mo;
  ok_AI_so : forall Y s mo v, AI Y s mo -> AI Y (a_set_so A v s) mo;
  ok_AI_model : forall Y s mo, AI Y s mo -> MI2 mo /\ m_halted mo = None;
  ok_AI_fds : forall Y s mo f, AI Y s mo -> MI2 (with_fds f mo) -> m_halted (with_fds f mo) = None -> AI Y s (with_fds f mo);
  ok_QOV : Z;
  ok_CMAX : Z;
  ok_QOV0 : 0 <= ok_QOV;
  ok_room : CDONE ok_QOV + MAX_INPUT + ok_QOV + CRUNX ok_QOV <= ok_CMAX;
  ok_cost : ASt A -> Z;
  ok_cost_so : forall v s, ok_cost (a_set_so A v s) = ok_cost s;
  ok_malloc : forall Y n s mo, AI Y s mo -> 0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
      ok_cost s + n + ok_QOV <= ok_CMAX ->
      tglob step2 Phi2 (amalloc A n s) mo ->
      STOT2 (amalloc A n s) mo
            (fun r s' mo' => exists q, r = Some q /\ AI ((q, n) :: Y) s' mo' /\ n < 2^63
                             /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                             /\ ok_cost s' <= ok_cost s + n + ok_QOV);
  ok_free : forall Y q n s mo, AI ((q, n) :: Y) s mo -> ok_cost s <= ok_CMAX ->
      tglob step2 Phi2 (afree A q s) mo ->
      STOT2 (afree A q s) mo
            (fun _ s' mo' => AI Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                             /\ ok_cost s' <= ok_cost s);
  ok_annot : forall Y q cap old new s mo, AI Y s mo -> In (q, cap) Y -> 0 <= old <= cap -> 0 <= new <= cap ->
      (old = 0 \/ new = 0) ->
      tglob step2 Phi2 (aannot A q cap old new s) mo ->
      STOT2 (aannot A q cap old new s) mo
            (fun _ s' mo' => AI Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                             /\ ok_cost s' <= ok_cost s)
}.

Variable K : AAllocOK.

Variable lim : Z.
Hypothesis Hlim : 2^31 <= lim.


Local Notation rel := (rel PState (ASt A)).
Local Notation rsim := (rsim nstep step2 nexit nexit PhiP Phi2).
Local Notation triple := (bptr * aptr A * Z)%type.

Definition pX (X : list triple) : list bptr := map (fun b => fst (fst b)) X.
Definition aX (X : list triple) : list (aptr A * Z) := map (fun b => (snd (fst b), snd b)) X.
Definition GT : PState -> Model -> Prop := fun _ _ => True.
Lemma frame_ok_GT : frame_ok GT. Proof. intros ? ? ? ? _ _ _ _; exact I. Qed.

Definition RX (C : Z) (X : list triple) : rel := fun s1 mo1 s2 mo2 =>
  OWN (pX X) GT s1 mo1 /\ AI K (aX X) s2 mo2 /\ ps_so s1 = a_so A s2 /\ m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2
  /\ ok_cost K s2 <= C /\ ok_cost K s2 <= ok_CMAX K.

Lemma sizes_aX X : map snd (aX X) = map snd X. Proof. unfold aX. rewrite map_map. reflexivity. Qed.

Lemma OWN_minv X s mo : OWN X GT s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(L & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.

Lemma OWN_fds X s mo f : OWN X GT s mo -> minv (with_fds f mo) -> m_halted (with_fds f mo) = None -> OWN X GT s (with_fds f mo).
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| apply m_vmmaps_with_fds| exact Hmi| exact Hh].
Qed.

Lemma RX_perm : forall C X Y s1 mo1 s2 mo2, Permutation X Y -> RX C X s1 mo1 s2 mo2 -> RX C Y s1 mo1 s2 mo2.
Proof.
  intros C X Y s1 mo1 s2 mo2 HP (HO & HA & Hso & Hfd & Hfs). split; [| split; [| auto]].
  - eapply OWN_perm; [| exact HO]. unfold pX. apply Permutation_map. exact HP.
  - eapply (ok_AI_perm K); [| exact HA]. unfold aX. apply Permutation_map. exact HP.
Qed.

Lemma RX_mono : forall C C' X s1 mo1 s2 mo2, C <= C' -> RX C X s1 mo1 s2 mo2 -> RX C' X s1 mo1 s2 mo2.
Proof. intros C C' X s1 mo1 s2 mo2 HC (HO & HA & Hso & Hfd & Hfs & Hc & Hm). unfold RX. splits; auto. lia. Qed.

Lemma RX_get : forall C X s1 mo1 s2 mo2, RX C X s1 mo1 s2 mo2 -> ps_so s1 = a_so A s2.
Proof. intros C X s1 mo1 s2 mo2 (_ & _ & H & _). exact H. Qed.

Lemma RX_set : forall C X s1 mo1 s2 mo2 v, RX C X s1 mo1 s2 mo2 -> RX C X (set_so_ps v s1) mo1 (a_set_so A v s2) mo2.
Proof.
  intros C X s1 mo1 s2 mo2 v (HO & HA & Hso & Hfd & Hfs & Hc & Hm). split; [| split; [| split; [| split; [exact Hfd| split; [exact Hfs|]]]]].
  - eapply OWN_other; [exact HO| reflexivity| reflexivity| exact I].
  - apply (ok_AI_so K). exact HA.
  - rewrite (ok_get_set K). destruct s1; reflexivity.
  - rewrite (ok_cost_so K). split; assumption.
Qed.

Lemma RX_models : forall C X s1 mo1 s2 mo2, RX C X s1 mo1 s2 mo2 ->
  minv mo1 /\ MI2 mo2 /\ m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Proof.
  intros C X s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & _). destruct (OWN_minv _ _ _ HO) as [M1 H1]. destruct (ok_AI_model K _ _ _ HA) as [M2 H2]. splits; auto.
Qed.

Lemma RX_tables : forall C X s1 mo1 s2 mo2 f, RX C X s1 mo1 s2 mo2 ->
  minv (with_fds f mo1) -> MI2 (with_fds f mo2) -> m_halted (with_fds f mo1) = None -> m_halted (with_fds f mo2) = None ->
  RX C X s1 (with_fds f mo1) s2 (with_fds f mo2).
Proof.
  intros C X s1 mo1 s2 mo2 f (HO & HA & Hso & Hfd & Hfs & Hc) M1 M2 H1 H2. split; [| split; [| split; [exact Hso| split; [reflexivity| split; [| exact Hc]]]]].
  - apply OWN_fds; auto.
  - apply (ok_AI_fds K); auto.
  - rewrite !m_fs_with_fds. exact Hfs.
Qed.


Lemma size_overflows_REQMAX n : 0 <= n <= REQMAX -> size_overflows n = false.
Proof. intros Hn. unfold size_overflows, REQMAX in *. apply Z.leb_gt. lia. Qed.

Lemma malloc_pair : forall C X n, 0 <= n <= REQMAX -> HISTOK (n :: map snd X) -> C + n + ok_QOV K <= ok_CMAX K ->
  rsim (RX C X) (raw_malloc n) (amalloc A n) (Qm RX (ok_QOV K) C X n).
Proof.
  intros C X n Hn HH HC. apply rsim_silent. intros s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & Hc & Hm) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_malloc_STOT (pX X) GT n s1 mo1 frame_ok_GT HO ltac:(lia) (size_overflows_REQMAX n Hn) G1).
  - apply (ok_malloc K (aX X) n s2 mo2 HA Hn ltac:(rewrite sizes_aX; exact HH) ltac:(lia) G2).
  - intros a s1' mo1' b s2' mo2' (p & -> & HO' & Hn63 & Hso1 & Hfa1 & Hfd1 & Hfs1) (q & -> & HA' & _ & Hso2 & Hfd2 & Hfs2 & Hc2). cbn [Qm].
    split; [| exact Hn63]. split; [exact HO'|]. split; [exact HA'|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.

Lemma free_pair : forall C X p q n, rsim (RX C ((p, q, n) :: X)) (raw_free p) (afree A q) (fun _ _ => RX C X).
Proof.
  intros C X p q n. apply rsim_silent. intros s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & Hc & Hm) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_free_STOT (pX X) GT p s1 mo1 frame_ok_GT HO G1).
  - apply (ok_free K (aX X) q n s2 mo2 HA Hm G2).
  - intros a s1' mo1' b s2' mo2' (HO' & Hso1 & Hfa1 & Hfd1 & Hfs1) (HA' & Hso2 & Hfd2 & Hfs2 & Hc2).
    split; [exact HO'|]. split; [exact HA'|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.



Lemma sub1 : forall n mo r mo' e, ~ nf_node n -> nstep n mo r mo' e -> nstep n mo r mo' e. Proof. auto. Qed.
Lemma same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> nstep n mo r mo e. Proof. auto. Qed.
Lemma io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> nstep n mo r mo' e. Proof. auto. Qed.
Lemma MI1_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n -> minv mo -> m_halted mo = None -> minv mo' /\ m_halted mo' = None.
Proof. intros n mo rsp mo' evs Hst _ Hmi Hh. pose proof (minv_preserved _ _ _ _ _ Hmi Hh Hst) as [Hh' Hmi']. auto. Qed.

Local Notation rsimeq := (rsimeq nstep step2 PhiP Phi2).

Lemma diag_pair : forall C X d, diag_short d -> rsimeq (RX C X) (io_diag io d) (io_diag (ioA A) d) (fun _ => RX C X).
Proof. intros C X d _. cbn [io ioA io_diag io_S]. apply (s_diag_sim nstep step2 PhiP Phi2 sub1 same1 (ok_sub2 K) (ok_same2 K)). Qed.

Lemma emit_pair : forall C X v, rsimeq (RX C X) (io_emit io v) (io_emit (ioA A) v) (fun _ => RX C X).
Proof.
  intros C X v. cbn [io ioA io_emit io_S].
  apply (s_emit_sim nstep step2 PhiP Phi2 sub1 same1 io1 (ok_sub2 K) (ok_same2 K) (ok_io2 K) ps_so set_so_ps (a_so A) (a_set_so A) (RX C X) (RX_get C X) (RX_set C X)).
Qed.

Lemma ioexit_pair : forall C X, rsimeq (RX C X) (io_exit io) (io_exit (ioA A)) (fun _ => RX C X).
Proof.
  intros C X. cbn [io ioA io_exit io_S].
  apply (stdout_exit_flush_sim nstep step2 PhiP Phi2 sub1 same1 io1 (ok_sub2 K) (ok_same2 K) (ok_io2 K) ps_so set_so_ps (a_so A) (a_set_so A) (RX C X) (RX_get C X) (RX_set C X)).
Qed.

Lemma exitnode_pair : forall C X c (Q : Empty_set -> Empty_set -> rel), rsim (RX C X) (msys (NExit c) dec_exit) (msys (NExit c) dec_exit) Q.
Proof. intros C X c Q. apply (exit_node_sim nstep step2 PhiP Phi2 sub1 (ok_sub2 K) minv MI2 (RX C X) (RX_models C X)). Qed.


Lemma open_pair : forall C X path, rsimeq (RX C X) (msys (NOpen path) dec_open) (msys (NOpen path) dec_open) (fun _ => RX C X).
Proof. intros C X path. apply (open_sim nstep step2 PhiP Phi2 sub1 io1 (ok_sub2 K) (ok_io2 K) minv MI2 MI1_pres (ok_MI2 K) (RX C X) (RX_models C X) (RX_tables C X)). Qed.
Lemma close_pair : forall C X fd, rsimeq (RX C X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => RX C X).
Proof. intros C X fd. apply (close_sim nstep step2 PhiP Phi2 sub1 io1 (ok_sub2 K) (ok_io2 K) minv MI2 MI1_pres (ok_MI2 K) (RX C X) (RX_models C X) (RX_tables C X)). Qed.
Lemma read_pair : forall C X fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
  rsimeq (RX C X) (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
         (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => RX C X s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => RX C X end).
Proof. intros C X fd buf1 buf2 cnt Hcnt. apply (read_sim nstep step2 PhiP Phi2 sub1 io1 (ok_sub2 K) (ok_io2 K) minv MI2 MI1_pres (ok_MI2 K) (RX C X) (RX_models C X) (RX_tables C X)). exact Hcnt. Qed.

Lemma CRUNX_nonneg : 0 <= CRUNX (ok_QOV K).
Proof. rewrite CRUNX_eq. pose proof (ok_QOV0 K). lia. Qed.

Local Notation crsim := (crsim nstep step2 nexit nexit PhiP Phi2).
Local Notation crsimeq := (crsimeq nstep step2 PhiP Phi2).
Local Notation gstotP := (gstot (St:=PState) nstep nexit PhiP).
Local Notation gstotA := (gstot (St:=ASt A) step2 nexit Phi2).

Lemma allocP_gstot : forall ns acc Xp s mo, Forall (fun n => 0 <= n <= REQMAX) ns -> OWN (acc ++ Xp) GT s mo ->
  gstotP (alloc_all raw_malloc ns acc) s mo
         (fun ps s' mo' => OWN (ps ++ Xp) GT s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  induction ns as [|n ns IH]; intros acc Xp s mo Hns HO; cbn [alloc_all].
  - apply gstot_ret. auto.
  - inversion Hns as [|n' ns' Hn Hns' E]; subst.
    eapply gstot_bind.
    + intros G. apply (raw_malloc_STOT (acc ++ Xp) GT n s mo frame_ok_GT HO ltac:(lia) (size_overflows_REQMAX n Hn) G).
    + intros r s' mo' (p & -> & HO' & _ & Hso & _ & Hfd & Hfs). cbn beta iota.
      eapply gstot_mono; [apply (IH (p :: acc) Xp s' mo' Hns' HO')|].
      intros ps s'' mo'' (HO'' & Hso' & Hfd' & Hfs'). split; [exact HO''|]. split; [congruence|]. split; congruence.
Qed.

Lemma freeP_gstot : forall ps Xp s mo, OWN (ps ++ Xp) GT s mo ->
  gstotP (free_all raw_free ps) s mo
         (fun _ s' mo' => OWN Xp GT s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo).
Proof.
  induction ps as [|p ps IH]; intros Xp s mo HO; cbn [free_all app] in *.
  - apply gstot_ret. auto.
  - eapply gstot_bind.
    + intros G. apply (raw_free_STOT (ps ++ Xp) GT p s mo frame_ok_GT HO G).
    + intros [] s' mo' (HO' & Hso & _ & Hfd & Hfs). cbn beta.
      eapply gstot_mono; [apply (IH Xp s' mo' HO')|].
      intros u s'' mo'' (HO'' & Hso' & Hfd' & Hfs'). split; [exact HO''|]. split; [congruence|]. split; congruence.
Qed.

Definition PostP (Xp : list bptr) (s : PState) (mo : Model) : Z -> PState -> Model -> Prop :=
  fun r s' mo' => r = 0 /\ OWN Xp GT s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo.

Lemma fuzz_withoutP_gstot : forall ps Xp s mo, OWN (ps ++ Xp) GT s mo -> gstotP (CRSimAnd7More.HarnessC.fuzz_without
  raw_free ps) s mo (PostP Xp s mo).
Proof.
  intros ps Xp s mo HO. unfold CRSimAnd7More.HarnessC.fuzz_without. eapply gstot_bind; [apply (freeP_gstot ps Xp s mo
    HO)|].
  intros [] s' mo' (HO' & Hso & Hfd & Hfs). apply gstot_ret. unfold PostP. auto.
Qed.

Lemma fuzz_withP_gstot : forall opt ps Xp s mo, Forall (fun n => 0 <= n <= REQMAX) opt -> OWN (ps ++ Xp) GT s mo ->
  gstotP (CRSimAnd7More.HarnessC.fuzz_with raw_malloc raw_free opt ps) s mo (PostP Xp s mo).
Proof.
  intros opt ps Xp s mo Hopt HO. unfold CRSimAnd7More.HarnessC.fuzz_with. eapply gstot_bind; [apply (allocP_gstot opt ps
    Xp s mo Hopt HO)|].
  intros ps' s' mo' (HO' & Hso & Hfd & Hfs). cbn beta.
  eapply gstot_bind; [apply (freeP_gstot ps' Xp s' mo' HO')|].
  intros [] s'' mo'' (HO'' & Hso' & Hfd' & Hfs'). apply gstot_ret. unfold PostP. split; [reflexivity|]. split; [exact HO''|]. split; [congruence|]. split; congruence.
Qed.

Lemma client_pre_req : Forall (fun n => 0 <= n <= REQMAX) ClientAndClientDecide.Client.CLIENT_PRE.
Proof. unfold ClientAndClientDecide.Client.CLIENT_PRE, ClientAndClientDecide.Client.STATE_SIZE, REQMAX. repeat
  constructor; lia. Qed.
Lemma client_opt_req : Forall (fun n => 0 <= n <= REQMAX) ClientAndClientDecide.Client.CLIENT_OPT.
Proof. unfold ClientAndClientDecide.Client.CLIENT_OPT, ClientAndClientDecide.Client.WINDOW_SIZE, REQMAX. repeat
  constructor; lia. Qed.

Lemma fuzz_oneC_cgstotP : forall Xp s mo data, OWN Xp GT s mo ->
  cgstot nstep nexit PhiP (CRSimAnd7More.ProgC.fuzz_oneC data) s mo (PostP Xp s mo).
Proof.
  intros Xp s mo data HO. unfold CRSimAnd7More.ProgC.fuzz_oneC, CRSimAnd7More.HarnessC.fuzz_one.
  eapply cgstot_bind; [apply cgstot_lift; apply (allocP_gstot ClientAndClientDecide.Client.CLIENT_PRE [] Xp s mo
    client_pre_req HO)|].
  intros ps s' mo' (HO' & Hso & Hfd & Hfs). cbn beta.
  assert (W : gstotP (CRSimAnd7More.HarnessC.fuzz_without raw_free ps) s' mo' (PostP Xp s mo)).
  { eapply gstot_mono; [apply (fuzz_withoutP_gstot ps Xp s' mo' HO')|]. unfold PostP. intros r s'' mo'' (-> & H1 & H2 & H3 & H4).
    split; [reflexivity|]. split; [exact H1|]. split; [congruence|]. split; congruence. }
  destruct (length ps <? length ClientAndClientDecide.Client.CLIENT_PRE)%nat.
  - apply cgstot_lift. exact W.
  - apply cgstot_choice; apply cgstot_lift; [| exact W].
    eapply gstot_mono; [apply (fuzz_withP_gstot ClientAndClientDecide.Client.CLIENT_OPT ps Xp s' mo' client_opt_req
      HO')|]. unfold PostP.
    intros r s'' mo'' (-> & H1 & H2 & H3 & H4). split; [reflexivity|]. split; [exact H1|]. split; [congruence|]. split; congruence.
Qed.

Local Notation anames := (map (@fst (aptr A) Z)).

Lemma allocA_gstot : forall ns T Y s mo, Forall (fun n => 0 <= n <= ClientAndClientDecide.Client.CLIENT_REQ_MAX) ns ->
  (length T + length Y + length ns <= 4)%nat -> AI K (T ++ Y) s mo ->
  ok_cost K s + Z.of_nat (length ns) * (ClientAndClientDecide.Client.CLIENT_REQ_MAX + ok_QOV K) <= ok_CMAX K ->
  gstotA (alloc_all (amalloc A) ns (anames T)) s mo
         (fun ps s' mo' => exists T', ps = anames T' /\ (length T' <= length T + length ns)%nat /\ AI K (T' ++ Y) s' mo'
                           /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                           /\ ok_cost K s' <= ok_cost K s + Z.of_nat (length ns) *
                             (ClientAndClientDecide.Client.CLIENT_REQ_MAX + ok_QOV K)).
Proof.
  pose proof (ok_QOV0 K) as HQ0.
  induction ns as [|n ns IH]; intros T Y s mo Hns HL HA HCM; cbn [alloc_all].
  - apply gstot_ret. exists T. cbn [length]. split; [reflexivity|]. split; [lia|]. repeat (split; [reflexivity || exact HA|]). lia.
  - inversion Hns as [|n' ns' Hn Hns' E]; subst. cbn [length] in HL, HCM |- *.
    assert (HK : 0 <= Z.of_nat (length ns) * (ClientAndClientDecide.Client.CLIENT_REQ_MAX + ok_QOV K)) by (unfold
      ClientAndClientDecide.Client.CLIENT_REQ_MAX in *; nia).
    eapply gstot_bind.
    + intros G. apply (ok_malloc K (T ++ Y) n s mo HA); [unfold ClientAndClientDecide.Client.CLIENT_REQ_MAX, REQMAX in
      *; lia| | unfold ClientAndClientDecide.Client.CLIENT_REQ_MAX in *; nia| exact G].
      apply HISTOK_amb0. rewrite length_map, length_app. lia.
    + intros r s' mo' (q & -> & HA' & _ & Hso & Hfd & Hfs & Hc). cbn beta iota.
      eapply gstot_mono; [apply (IH ((q, n) :: T) Y s' mo' Hns'); [cbn [length]; lia| exact HA'| unfold
        ClientAndClientDecide.Client.CLIENT_REQ_MAX in *; nia]|].
      intros ps s'' mo'' (T' & -> & HLT & HA'' & Hso' & Hfd' & Hfs' & Hc'). exists T'. split; [reflexivity|].
      split; [cbn [length] in HLT; lia|]. split; [exact HA''|].
      split; [congruence|]. split; [congruence|]. split; [congruence|]. unfold
        ClientAndClientDecide.Client.CLIENT_REQ_MAX in *. nia.
Qed.

Lemma freeA_gstot : forall T Y s mo, AI K (T ++ Y) s mo -> ok_cost K s <= ok_CMAX K ->
  gstotA (free_all (afree A) (anames T)) s mo
         (fun _ s' mo' => AI K Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ ok_cost K s' <= ok_cost K s).
Proof.
  induction T as [|[q n] T IH]; intros Y s mo HA HC; cbn [free_all map fst app] in *.
  - apply gstot_ret. repeat (split; [reflexivity || exact HA|]). lia.
  - eapply gstot_bind.
    + intros G. apply (ok_free K (T ++ Y) q n s mo HA HC G).
    + intros [] s' mo' (HA' & Hso & Hfd & Hfs & Hc). cbn beta.
      eapply gstot_mono; [apply (IH Y s' mo' HA'); lia|].
      intros u s'' mo'' (HA'' & Hso' & Hfd' & Hfs' & Hc'). split; [exact HA''|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia].
Qed.

Definition FCK : Z := FC (ok_QOV K) ClientAndClientDecide.Client.CLIENT_MAX_REQS
  ClientAndClientDecide.Client.CLIENT_REQ_MAX.
Lemma FCK_eq : FCK = 2 * (32768 + ok_QOV K).
Proof. unfold FCK, FC, ClientAndClientDecide.Client.CLIENT_MAX_REQS, ClientAndClientDecide.Client.CLIENT_REQ_MAX.
  reflexivity. Qed.

Definition PostA (Y : list (aptr A * Z)) (s : ASt A) (mo : Model) : Z -> ASt A -> Model -> Prop :=
  fun r s' mo' => r = 0 /\ AI K Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                  /\ ok_cost K s' <= ok_cost K s + FCK.

Lemma fuzz_oneAC_cgstotA : forall Y s mo data, (length Y <= 2)%nat -> AI K Y s mo -> ok_cost K s + FCK <= ok_CMAX K ->
  cgstot step2 nexit Phi2 (CRSimAnd7More.ProgAC.fuzz_oneAC A data) s mo (PostA Y s mo).
Proof.
  intros Y s mo data HLY HA HC. unfold CRSimAnd7More.ProgAC.fuzz_oneAC, CRSimAnd7More.HarnessC.fuzz_one. pose proof
    (ok_QOV0 K) as HQ0. rewrite FCK_eq in *.
  pose proof ClientAndClientDecide.Client.client_ok as [CL CS]. rewrite length_app in CL. apply Forall_app in CS.
    destruct CS as [CSp CSo].
  unfold ClientAndClientDecide.Client.CLIENT_MAX_REQS in CL.
  assert (Lp : (length ClientAndClientDecide.Client.CLIENT_PRE = 1)%nat) by reflexivity. assert (Lo : (length
    ClientAndClientDecide.Client.CLIENT_OPT = 1)%nat) by reflexivity.
  eapply cgstot_bind; [apply cgstot_lift; apply (allocA_gstot ClientAndClientDecide.Client.CLIENT_PRE [] Y s mo CSp);
    [cbn [length]; lia| exact HA| rewrite Lp; unfold ClientAndClientDecide.Client.CLIENT_REQ_MAX in *; lia]|].
  intros ps s' mo' (T' & -> & LT' & HA' & Hso & Hfd & Hfs & Hc). cbn beta. rewrite Lp in Hc, LT'. cbn [length] in LT'.
    unfold ClientAndClientDecide.Client.CLIENT_REQ_MAX in Hc.
  assert (W : forall s1 mo1 T1, AI K (T1 ++ Y) s1 mo1 -> a_so A s1 = a_so A s -> m_fds mo1 = m_fds mo -> m_fs mo1 = m_fs mo ->
               ok_cost K s1 <= ok_cost K s + 2 * (32768 + ok_QOV K) ->
               gstotA (CRSimAnd7More.HarnessC.fuzz_without (afree A) (anames T1)) s1 mo1 (PostA Y s mo)).
  { intros s1 mo1 T1 HA1 E1 E2 E3 Hc1. unfold CRSimAnd7More.HarnessC.fuzz_without. eapply gstot_bind; [apply
    (freeA_gstot T1 Y s1 mo1 HA1); lia|].
    intros [] s2 mo2 (HA2 & F1 & F2 & F3 & Hc2). apply gstot_ret. unfold PostA. rewrite FCK_eq.
    split; [reflexivity|]. split; [exact HA2|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia]. }
  destruct (length (anames T') <? length ClientAndClientDecide.Client.CLIENT_PRE)%nat eqn:EL.
  - apply cgstot_lift. apply (W s' mo' T' HA' Hso Hfd Hfs). lia.
  - apply Nat.ltb_ge in EL. rewrite length_map, Lp in EL.
    apply cgstot_choice; apply cgstot_lift; [| apply (W s' mo' T' HA' Hso Hfd Hfs); lia].
    unfold CRSimAnd7More.HarnessC.fuzz_with.
    eapply gstot_bind; [apply (allocA_gstot ClientAndClientDecide.Client.CLIENT_OPT T' Y s' mo' CSo); [lia| exact HA'|
      rewrite Lo; unfold ClientAndClientDecide.Client.CLIENT_REQ_MAX in *; lia]|].
    intros ps2 s2 mo2 (T2 & -> & _ & HA2 & G1 & G2 & G3 & Hc2). cbn beta. rewrite Lo in Hc2. unfold
      ClientAndClientDecide.Client.CLIENT_REQ_MAX in Hc2.
    apply (W s2 mo2 T2 HA2); [congruence| congruence| congruence| lia].
Qed.

Lemma fuzz_pairC : forall C X data, (length X <= 2)%nat -> C + FCK <= ok_CMAX K ->
  crsimeq (RX C X) (CRSimAnd7More.ProgC.fuzz_oneC data) (CRSimAnd7More.ProgAC.fuzz_oneAC A data) (fun _ => RX (C + FCK)
    X).
Proof.
  intros C X data HLX HC. unfold RSimProgAnd5More.RSimProg.crsimeq. apply crsim_silent.
  intros s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & Hc & Hm).
  exists (PostP (pX X) s1 mo1), (PostA (aX X) s2 mo2).
  split; [apply fuzz_oneC_cgstotP; exact HO|].
  split; [apply fuzz_oneAC_cgstotA; [unfold aX; rewrite length_map; exact HLX| exact HA| lia]|].
  unfold PostP, PostA. intros a s1' mo1' b s2' mo2' (-> & HO' & Hso1 & Hfd1 & Hfs1) (-> & HA' & Hso2 & Hfd2 & Hfs2 & Hc2).
  split; [reflexivity|]. split; [exact HO'|]. split; [exact HA'|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; lia.
Qed.

Lemma run_pairC : forall C X cfg payload, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> C + zlength payload + ok_QOV K + CRUNX (ok_QOV K) <= ok_CMAX K ->
  crsimeq (RX C X) (CRSimAnd7More.ProgC.runC cfg payload) (CRSimAnd7More.ProgAC.runAC A cfg payload) (fun _ => RX (C +
    zlength payload + ok_QOV K + CRUNX (ok_QOV K)) X).
Proof.
  intros C X cfg payload HL Hp HC. unfold CRSimAnd7More.ProgC.runC, CRSimAnd7More.ProgAC.runAC.
  apply (target_runC_sim nstep step2 PhiP Phi2 RX (ok_QOV K) (ok_CMAX K) raw_malloc (amalloc A) raw_free (afree A)
           (io_emit io) (io_emit (ioA A)) malloc_pair free_pair emit_pair RX_mono
           ClientAndClientDecide.Client.CLIENT_MAX_REQS ClientAndClientDecide.Client.CLIENT_REQ_MAX client_nreq
             client_rmax (ok_QOV0 K) CRSimAnd7More.ProgC.fuzz_oneC (CRSimAnd7More.ProgAC.fuzz_oneAC A) fuzz_pairC C X
             cfg payload HL Hp HC).
Qed.

Lemma main_exit_pairC : forall argv (Q : Empty_set -> Empty_set -> rel), Forall (fun a => zlength a <= PIECE_MAX) argv ->
  crsim (RX 0 []) (cmbind (CRSimAnd7More.DriverC.main_model io raw_malloc raw_free rsP alloc_init
    CRSimAnd7More.ProgC.runC alloc_count argv) (fun code => CRSimAnd7More.DriverC.exit_model io code))
                  (CRSimAnd7More.ProgAC.progA_mainC A rsA argv) Q.
Proof.
  intros argv Q Hargv. unfold CRSimAnd7More.ProgAC.progA_mainC.
  apply (main_exitC_sim nstep step2 PhiP Phi2 io (ioA A) raw_malloc (amalloc A) raw_free (afree A) rsP rsA
           alloc_init (alloc_initA A) alloc_count (alloc_countA A) RX (ok_QOV K) (ok_CMAX K) (CRUNX (ok_QOV K)));
    first [ exact CRUNX_nonneg | exact (ok_QOV0 K) | exact (ok_room K) | exact malloc_pair | exact free_pair | exact RX_perm | exact RX_mono
          | exact diag_pair | exact run_pairC | exact open_pair | exact close_pair | exact read_pair | exact ioexit_pair | exact exitnode_pair | exact Hargv
          | (intros C X bm; apply rsimeq_ret; intros ? ? ? ? H; exact H) | (intros C X; apply rsimeq_ret; intros ? ? ? ? H; exact H) ].
Qed.

Lemma OWN_vm X s mo mo' : OWN X GT s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> OWN X GT s mo'.
Proof.
  intros [(L & Hc & HK & Hi) [Hnd _]] Hvm Hmi Hh. split; [|split; [exact Hnd| exact I]].
  exists L. split; [exact Hc|]. split; [| exact Hi]. eapply KL_fds; [exact HK| exact Hvm| exact Hmi| exact Hh].
Qed.

Section Pre.
Variable pre : StdioAnd5More.Monad.M (ASt A) unit.
Hypothesis pre_pair : forall C X, rsim (RX C X) startup pre (fun _ _ => RX C X).


Lemma RX_init : forall en inp sA0 moA0,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  AI K [] sA0 moA0 -> a_so A sA0 = stdout_init -> m_fds moA0 = init_fds -> m_fs moA0 = in_fs inp -> ok_cost K sA0 <= 0 ->
  RX 0 [] (ps_init (reservedZ psegs) (entry_atop en)) (mo0 psegs lim en inp) sA0 moA0.
Proof.
  intros [sp brk0 mbase rnd] inp sA0 moA0 Hve Hvi HA Hso Hfd Hfs Hc0.
  (* the launch facts Spec/LB_WNtfAnd7More.ModelInv GI_init takes. *)
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hvi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hvi) in Hve. destruct Hve as ((Hsp1 & Hsp2 & _) & Hbrk & (Hmb & _) & _).
  split; [| split; [exact HA| split; [cbn; symmetry; exact Hso| split; [rewrite m_fds_mo0; symmetry; exact Hfd| split; [rewrite m_fs_mo0; symmetry; exact Hfs|]]]]].
  2:{ split; [exact Hc0|]. pose proof (ok_room K) as HR. pose proof (ok_QOV0 K) as HQ. pose proof (CDONE_nonneg (ok_QOV K) HQ) as HD. pose proof CRUNX_nonneg as HX. unfold MAX_INPUT in HR. lia. }
  unfold mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
  eapply OWN_weakG; [apply (GI_init psegs brk0 mbase sp lim inp _ _ Hbrk ltac:(rewrite reserved_top_plain; lia) ltac:(split; [exact Hsp1| exact Hsp2]) eq_refl ceil_plain low_plain Hmb Hrd)|]. intros _; exact I.
Qed.

Lemma argv_Z_pieces' : forall argv, valid_argv argv -> Forall (fun a => zlength a <= PIECE_MAX) (argv_Z argv).
Proof.
  intros argv Hv. eapply Forall_impl; [|apply (argv_Z_short argv Hv)]. intros a Ha. unfold ARG_MAX_LEN, PIECE_MAX in *. lia.
Qed.


Lemma ttrace_after_empty {S} (step : node -> Model -> resp -> Model -> list event -> Prop)
      (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo tr :
  ttrace step nexit (ebind t f) mo tr <-> ttrace step nexit t mo tr.
Proof.
  rewrite !ttrace_split, texit_ebind. split.
  - intros [[Hx|(tr1 & [[] ?] & _)]|(r & mo' & Hp)]; [left; exact Hx|].
    apply tpath_ebind in Hp as [[Hp ->]|(tr1 & [[] ?] & _)]. right. exists Unr, mo'. exact Hp.
  - intros [Hx|(r & mo' & Hp)]; [left; left; exact Hx|]. right. destruct r as [|[[] ?]]. exists Unr, mo'. apply tpath_ebind. left. auto.
Qed.

Lemma tpath_after_empty {S} (step : node -> Model -> resp -> Model -> list event -> Prop)
      (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo tr r mo' :
  tpath step (ebind t f) mo tr r mo' -> exists r', tpath step t mo tr r' mo'.
Proof. intros Hp. apply tpath_ebind in Hp as [[Hp ->]|(tr1 & [[] ?] & _)]. exists Unr. exact Hp. Qed.

Lemma tglob_after_empty {S} (step : node -> Model -> resp -> Model -> list event -> Prop) Phi
      (t : itree node (exc (Empty_set * S))) (f : Empty_set * S -> itree node (exc unit)) mo :
  tglob step Phi (ebind t f) mo <-> tglob step Phi t mo.
Proof.
  split; [apply tglob_ebind_l|]. intros H. apply tglob_ebind; [exact H|]. intros tr [[] ?] mo' _.
Qed.

Definition treeAD (D : hist -> bool) (sA0 : ASt A) (argv : list (list Z)) : itree node (exc unit) :=
  ebind (RES D [] (cmbind (clift pre) (fun _ => CRSimAnd7More.ProgAC.progA_mainC A rsA argv)) sA0) (fun p => match fst p
    : Empty_set with end).

Lemma prog_pairC : forall argv (Q : Empty_set -> Empty_set -> rel), Forall (fun a => zlength a <= PIECE_MAX) argv ->
  crsim (RX 0 []) (prog_withC rsP argv) (cmbind (clift pre) (fun _ => CRSimAnd7More.ProgAC.progA_mainC A rsA argv)) Q.
Proof.
  intros argv Q Hargv. unfold prog_withC. eapply crsim_bind; [apply crsim_lift; apply pre_pair|]. intros [] []. apply main_exit_pairC. exact Hargv.
Qed.

Lemma tglob_progD : forall D en inp,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  tglob nstep PhiP (progD D psegs rsP inp en) (mo0 psegs lim en inp).
Proof.
  intros D en inp He Hi. apply tglob_PhiP_intro.
  - (* the launch's model is [with_vdso .. (init_model ..)] and its [minv] takes the channel
       reader: TopLevel's [mo0_minv] proves it from the entry, Sv48 and the reader. *)
    assert (Hrd : in_channel_reader inp = true)
      by (destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
    exact (mo0_minv _ _ _ _ en inp He (valid_input_either_va_size _ Hi) Hrd).
  - destruct en; reflexivity.
  - exact (proj2 (prog_model_ok_plain_DL lim D rsP en inp Hlim He Hi)).
  - exact (never_forced_p_DL lim D rsP en inp Hlim He Hi).
Qed.

Theorem equiv_core_preD : forall D1 D2 en inp sA0 moA0,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  AI K [] sA0 moA0 -> a_so A sA0 = stdout_init -> m_fds moA0 = init_fds -> m_fs moA0 = in_fs inp -> ok_cost K sA0 <= 0 ->
  tglob step2 Phi2 (treeAD D2 sA0 (argv_Z (in_argv inp))) moA0 ->
  (forall tr, ttrace nstep nexit (progD D1 psegs rsP inp en) (mo0 psegs lim en inp) tr
              <-> ttrace step2 nexit (treeAD D2 sA0 (argv_Z (in_argv inp))) moA0 tr)
  /\ (forall tr r mo', ~ tpath step2 (treeAD D2 sA0 (argv_Z (in_argv inp))) moA0 tr r mo').
Proof.
  intros D1 D2 en inp sA0 moA0 He Hi HA Hso Hfd Hfs Hc0 GA. pose proof Hi as (Hargv & _).
  pose proof (prog_model_ok_plain_DL lim D1 rsP en inp Hlim He Hi) as [NL _].
  destruct (rsim_ttrace nstep step2 nexit nexit PhiP Phi2 (RX 0 [])
              (RES D1 [] (prog_withC rsP (argv_Z (in_argv inp))))
              (RES D2 [] (cmbind (clift pre) (fun _ => CRSimAnd7More.ProgAC.progA_mainC A rsA (argv_Z (in_argv inp)))))
              (fun _ _ _ _ _ _ => False) (ps_init (reservedZ psegs) (entry_atop en)) (mo0 psegs lim en inp) sA0 moA0
              (crsim_RES nstep step2 nexit nexit PhiP Phi2 _ _ _ _ (prog_pairC _ _ (argv_Z_pieces' _ Hargv)) D1 [] D2 [])
              (RX_init en inp sA0 moA0 He Hi HA Hso Hfd Hfs Hc0)) as [EQ NL2].
  - apply (tglob_after_empty nstep PhiP _ (fun p => match fst p : Empty_set with end)). exact (tglob_progD D1 en inp He Hi).
  - apply (tglob_after_empty step2 Phi2 _ (fun p => match fst p : Empty_set with end)). exact GA.
  - intros tr r mo' Hp. destruct r as [|[[] ?]]. apply (NL tr Unr mo'). unfold progD, progD_itree, prog_withD. apply tpath_ebind. left. auto.
  - split.
    + intros tr. unfold progD, progD_itree, prog_withD, treeAD. rewrite !ttrace_after_empty. apply EQ.
    + intros tr r mo' Hp. unfold treeAD in Hp. apply tpath_after_empty in Hp as [r' Hp]. exact (NL2 tr r' mo' Hp).
Qed.
End Pre.

Lemma startup_pair : forall C X, rsim (RX C X) startup (mret tt) (fun _ _ => RX C X).
Proof.
  intros C X. apply rsim_silent. intros s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & Hc) G1 G2.
  destruct (OWN_minv _ _ _ HO) as [Hmi Hh].
  eexists _, _. split; [apply (startup_STOT s1 mo1 Hmi Hh)| split; [apply STOT_ret|]].
  intros [] s1' mo1' [] s2' mo2' (-> & Hvm & Hfd1 & Hfs1 & Hmi' & Hh') (_ & -> & ->).
  split; [exact (OWN_vm _ _ _ _ HO Hvm Hmi' Hh')|]. split; [exact HA|]. split; [exact Hso|]. split; [congruence|]. split; [congruence| exact Hc].
Qed.

Definition AHAND_D (D : hist -> bool) (inp : ProcInput) (sA0 : ASt A) (moA0 : Model) : Prop :=
  AI K [] sA0 moA0 /\ a_so A sA0 = stdout_init /\ m_fds moA0 = init_fds /\ m_fs moA0 = in_fs inp
  /\ ok_cost K sA0 <= 0
  /\ tglob step2 Phi2 (CRSimAnd7More.ProgAC.progA_treeD A D sA0 rsA (argv_Z (in_argv inp))) moA0.

Theorem equiv_coreD : forall D1 D2 en inp sA0 moA0,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp -> AHAND_D D2 inp sA0 moA0 ->
  (forall tr, ttrace nstep nexit (progD D1 psegs rsP inp en) (mo0 psegs lim en inp) tr
              <-> ttrace step2 nexit (CRSimAnd7More.ProgAC.progA_treeD A D2 sA0 rsA (argv_Z (in_argv inp))) moA0 tr)
  /\ (forall tr r mo', ~ tpath step2 (CRSimAnd7More.ProgAC.progA_treeD A D2 sA0 rsA (argv_Z (in_argv inp))) moA0 tr r
    mo').
Proof.
  intros D1 D2 en inp sA0 moA0 He Hi (HA & Hso & Hfd & Hfs & Hc0 & GA).
  change (CRSimAnd7More.ProgAC.progA_treeD A D2 sA0 rsA (argv_Z (in_argv inp))) with (treeAD (mret tt) D2 sA0 (argv_Z
    (in_argv inp))) in GA |- *.
  exact (equiv_core_preD (mret tt) startup_pair D1 D2 en inp sA0 moA0 He Hi HA Hso Hfd Hfs Hc0 GA).
Qed.

End ASide.


Definition toP (en : ExecEntry) : ExecEntry :=
  mkEntry (en_sp en) (Z_to_bv 64 (reserved_top (segments_reserved psegs))) (en_mmap_base en) (en_draw en).

Lemma toP_valid : forall segsX pcX phX en inp,
  valid_entry (mkImage segsX pcX phX) en inp -> valid_entry (mkImage psegs p_init_pc p_phdrs) (toP en) inp.
Proof.
  intros segsX pcX phX [sp brk0 mbase] inp H. cbn [valid_entry valid_entry_va toP en_sp en_mmap_base] in H |- *. destruct H as (Hsp & _ & Hmb & Hst).
  split; [exact Hsp|]. split; [| split; [exact Hmb| exact Hst]].
  unfold valid_brk. rewrite reserved_top_plain. rewrite unsigned_lit by lia. unfold brk_aslr_max, page_size. split; [lia|]. split; [lia| reflexivity].
Qed.

Definition PasA : AAlloc := mkAAlloc PState bptr raw_malloc raw_free (fun _ _ _ _ => mret tt) ptr_addr ps_so set_so_ps.
Definition AIP (Y : list (bptr * Z)) (s : PState) (mo : Model) : Prop := OWN (map fst Y) GT s mo.

Lemma p_get_set : forall v s, ps_so (set_so_ps v s) = v. Proof. intros v [? ? ? ?]; reflexivity. Qed.
Lemma p_set_set : forall v w s, set_so_ps v (set_so_ps w s) = set_so_ps v s. Proof. intros v w [? ? ? ?]; reflexivity. Qed.
Lemma p_set_get : forall s, set_so_ps (ps_so s) s = s. Proof. intros [? ? ? ?]; reflexivity. Qed.
Lemma p_addr_so : forall v s p, ptr_addr (set_so_ps v s) p = ptr_addr s p. Proof. intros v [? ? ? ?] p; reflexivity. Qed.

Lemma AIP_perm : forall Y Y' s mo, Permutation Y Y' -> AIP Y s mo -> AIP Y' s mo.
Proof. intros Y Y' s mo HP H. unfold AIP in *. eapply OWN_perm; [apply Permutation_map; exact HP| exact H]. Qed.
Lemma AIP_so : forall Y s mo v, AIP Y s mo -> AIP Y (set_so_ps v s) mo.
Proof. intros Y s mo v H. unfold AIP in *. eapply OWN_other; [exact H| reflexivity| reflexivity| exact I]. Qed.
Lemma AIP_model : forall Y s mo, AIP Y s mo -> minv mo /\ m_halted mo = None.
Proof. intros Y s mo H. exact (OWN_minv _ _ _ H). Qed.
Lemma AIP_fds : forall Y s mo f, AIP Y s mo -> minv (with_fds f mo) -> m_halted (with_fds f mo) = None -> AIP Y s (with_fds f mo).
Proof. intros Y s mo f H M Hh. exact (OWN_fds _ _ _ _ H M Hh). Qed.

Local Notation STOTP := (STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

Definition PCMAX : Z := CDONE 0 + MAX_INPUT + 0 + CRUNX 0.
Lemma PCMAX_room : CDONE 0 + MAX_INPUT + 0 + CRUNX 0 <= PCMAX. Proof. apply Z.le_refl. Qed.

Lemma P_malloc : forall Y n s mo, AIP Y s mo -> 0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
  tglob nstep PhiP (raw_malloc n s) mo ->
  STOTP (raw_malloc n s) mo
        (fun r s' mo' => exists q, r = Some q /\ AIP ((q, n) :: Y) s' mo' /\ n < 2^63
                         /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ 0 <= 0 + n + 0).
Proof.
  intros Y n s mo HA Hn _ G. eapply STOT_mono; [apply (raw_malloc_STOT (map fst Y) GT n s mo frame_ok_GT HA ltac:(lia) (size_overflows_REQMAX n Hn) G)|].
  intros r s' mo' (p & -> & HO & H63 & Hso & _ & Hfd & Hfs). exists p. unfold AIP. cbn [map fst]. splits; auto. lia.
Qed.

Lemma P_free : forall Y q n s mo, AIP ((q, n) :: Y) s mo -> 0 <= PCMAX -> tglob nstep PhiP (raw_free q s) mo ->
  STOTP (raw_free q s) mo (fun _ s' mo' => AIP Y s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ 0 <= 0).
Proof.
  intros Y q n s mo HA _ G. eapply STOT_mono; [apply (raw_free_STOT (map fst Y) GT q s mo frame_ok_GT HA G)|].
  intros [] s' mo' (HO & Hso & _ & Hfd & Hfs). unfold AIP. splits; auto. lia.
Qed.

Lemma P_annot : forall Y (q : bptr) (cap old new : Z) s mo, AIP Y s mo -> In (q, cap) Y -> 0 <= old <= cap -> 0 <= new <= cap ->
  (old = 0 \/ new = 0) ->
  tglob nstep PhiP (mret tt s) mo ->
  STOTP (mret tt s) mo (fun _ s' mo' => AIP Y s' mo' /\ ps_so s' = ps_so s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ 0 <= 0).
Proof.
  intros Y q cap old new s mo HA _ _ _ _ _. eapply STOT_mono; [apply STOT_ret|]. intros [] s' mo' (_ & -> & ->). splits; auto. lia.
Qed.

Definition KP : AAllocOK PasA nstep PhiP minv :=
  mkAAllocOK PasA nstep PhiP minv sub1 same1 io1 MI1_pres p_get_set p_set_set p_set_get p_addr_so
             AIP AIP_perm AIP_so AIP_model AIP_fds
             0 PCMAX (Z.le_refl 0) PCMAX_room (fun _ => 0) (fun _ _ => eq_refl)
             (fun Y n s mo HA Hn HH _ => P_malloc Y n s mo HA Hn HH) P_free P_annot.

Local Notation RXP := (RX PasA nstep PhiP minv KP).

Lemma startup_startup : forall C X, rsim nstep nstep nexit nexit PhiP PhiP (RXP C X) startup startup (fun _ _ => RXP C X).
Proof.
  intros C X. apply rsim_silent. intros s1 mo1 s2 mo2 (HO & HA & Hso & Hfd & Hfs & Hc) G1 G2.
  destruct (OWN_minv _ _ _ HO) as [Hmi1 Hh1]. destruct (OWN_minv _ _ _ HA) as [Hmi2 Hh2].
  eexists _, _. split; [apply (startup_STOT s1 mo1 Hmi1 Hh1)| split; [apply (startup_STOT s2 mo2 Hmi2 Hh2)|]].
  intros [] s1' mo1' [] s2' mo2' (-> & Hvm1 & Hfd1 & Hfs1 & Hmi1' & Hh1') (-> & Hvm2 & Hfd2 & Hfs2 & Hmi2' & Hh2').
  split; [exact (OWN_vm _ _ _ _ HO Hvm1 Hmi1' Hh1')|]. split; [exact (OWN_vm _ _ _ _ HA Hvm2 Hmi2' Hh2')|]. split; [exact Hso|]. split; [congruence|]. split; [congruence| exact Hc].
Qed.


Theorem equiv_PA_D (A : AAlloc) (step2 : node -> Model -> resp -> Model -> list event -> Prop) (Phi2 : node -> Model -> Prop) (MI2 : Model -> Prop)
        (rsP rsA : Z) (K : AAllocOK A step2 Phi2 MI2) :
  forall lim, 2^31 <= lim -> forall D1 D2 enP inp sA0 moA0,
    valid_entry (mkImage psegs p_init_pc p_phdrs) enP inp -> valid_input_either inp -> AHAND_D A step2 Phi2 MI2 rsA K D2 inp sA0 moA0 ->
    trace_equiv (tree_traces (progD D1 psegs rsP inp enP) (mo0 psegs lim enP inp))
                (ITreeA.ptraces step2 nexit (CRSimAnd7More.ProgAC.progA_treeD A D2 sA0 rsA (argv_Z (in_argv inp))) moA0)
    /\ (forall tr r mo', ~ tpath step2 (CRSimAnd7More.ProgAC.progA_treeD A D2 sA0 rsA (argv_Z (in_argv inp))) moA0 tr r
      mo').
Proof.
  intros lim Hlim D1 D2 enP inp sA0 moA0 HeP Hi HH.
  destruct (equiv_coreD A step2 Phi2 MI2 rsP rsA K lim Hlim D1 D2 enP inp sA0 moA0 HeP Hi HH) as [EQ NL2].
  split; [| exact NL2]. intros tr. unfold tree_traces, ITreeA.ptraces. split; intros (full & Hf & Hp); exists full; split; auto; apply EQ; exact Hf.
Qed.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.UImg.
Lemma tglob_progD_u : forall D rs en inp,
  valid_entry (mkImage usegs u_init_pc u_phdrs) en inp -> valid_input_either inp ->
  tglob nstep PhiP (progD D usegs rs inp en) (mo0 usegs target_alloc_limit en inp).
Proof.
  intros D rs en inp He Hi. apply tglob_PhiP_intro.
  - (* the launch's model is [with_vdso .. (init_model ..)] and its [minv] takes the channel
       reader: TopLevel's [mo0_minv] proves it from the entry, Sv48 and the reader. *)
    assert (Hrd : in_channel_reader inp = true)
      by (destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
    exact (mo0_minv _ _ _ _ en inp He (valid_input_either_va_size _ Hi) Hrd).
  - destruct en; reflexivity.
  - exact (proj2 (prog_model_ok_ubsan_D D rs en inp He Hi)).
  - exact (never_forced_u_D D rs en inp He Hi).
Qed.

Theorem equiv_PP_D : forall lim, 2^31 <= lim -> forall D1 D2 rs rs' en en' inp,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_entry (mkImage psegs p_init_pc p_phdrs) en' inp -> valid_input_either inp ->
  trace_equiv (tree_traces (progD D1 psegs rs inp en) (mo0 psegs lim en inp))
              (tree_traces (progD D2 psegs rs' inp en') (mo0 psegs lim en' inp)).
Proof.
  intros lim Hlim D1 D2 rs rs' en en' inp He He' Hi. apply trees_equiv_of_ttrace.
  change (progD D2 psegs rs' inp en') with (treeAD PasA rs' startup D2 (ps_init (reservedZ psegs) (entry_atop en')) (argv_Z (in_argv inp))).
  apply (equiv_core_preD PasA nstep PhiP minv rs rs' KP lim Hlim startup startup_startup D1 D2 en inp _ _ He Hi).
  - (* the launch facts Spec/LB_WNtfAnd7More.ModelInv GI_init takes. *)
    assert (Hrd : in_channel_reader inp = true)
      by (destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
    destruct en' as [sp brk0 mbase rnd]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He'. destruct He' as ((Hsp1 & Hsp2 & _) & Hbrk & (Hmb & _) & _). unfold mo0, entry_atop. cbn [en_brk en_mmap_base en_sp AI KP]. unfold AIP. cbn [map].
    eapply OWN_weakG; [apply (GI_init psegs brk0 mbase sp lim inp _ _ Hbrk ltac:(rewrite reserved_top_plain; lia) ltac:(split; [exact Hsp1| exact Hsp2]) eq_refl ceil_plain low_plain Hmb Hrd)|]. intros _; exact I.
  - reflexivity.
  - apply m_fds_mo0.
  - apply m_fs_mo0.
  - apply Z.le_refl.
  - change (treeAD PasA rs' startup D2 (ps_init (reservedZ psegs) (entry_atop en')) (argv_Z (in_argv inp))) with (progD D2 psegs rs' inp en'). apply (tglob_progD rs' lim Hlim D2); assumption.
Qed.

Theorem equiv_PU_D : forall D1 D2 rs rs' en en' inp,
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_entry (mkImage usegs u_init_pc u_phdrs) en' inp -> valid_input_either inp ->
  trace_equiv (tree_traces (progD D1 psegs rs inp en) (mo0 psegs source_alloc_limit en inp))
              (tree_traces (progD D2 usegs rs' inp en') (mo0 usegs target_alloc_limit en' inp)).
Proof.
  intros D1 D2 rs rs' en en' inp He He' Hi. apply trees_equiv_of_ttrace.
  change (progD D2 usegs rs' inp en') with (treeAD PasA rs' startup D2 (ps_init (reservedZ usegs) (entry_atop en')) (argv_Z (in_argv inp))).
  apply (equiv_core_preD PasA nstep PhiP minv rs rs' KP source_alloc_limit ImgFacts.lim_p startup startup_startup D1 D2 en inp _ _ He Hi).
  - (* the launch facts Spec/LB_WNtfAnd7More.ModelInv GI_init takes. *)
    assert (Hrd : in_channel_reader inp = true)
      by (destruct Hi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
    destruct en' as [sp brk0 mbase rnd]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in He'. destruct He' as ((Hsp1 & Hsp2 & _) & Hbrk & (Hmb & _) & _). unfold mo0, entry_atop. cbn [en_brk en_mmap_base en_sp AI KP]. unfold AIP. cbn [map].
    eapply OWN_weakG; [apply (GI_init usegs brk0 mbase sp target_alloc_limit inp _ _ Hbrk ltac:(rewrite reserved_top_ubsan; lia) ltac:(split; [exact Hsp1| exact Hsp2]) eq_refl ImgFacts.ceil_ubsan ImgFacts.low_ubsan Hmb Hrd)|]. intros _; exact I.
  - reflexivity.
  - apply m_fds_mo0.
  - apply m_fs_mo0.
  - apply Z.le_refl.
  - change (treeAD PasA rs' startup D2 (ps_init (reservedZ usegs) (entry_atop en')) (argv_Z (in_argv inp))) with (progD D2 usegs rs' inp en'). apply tglob_progD_u; assumption.
Qed.
End EquivPA.

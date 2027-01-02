(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeCore.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/RSimProg ->
   ck/PTProgItems (a Require sentence that then names two folders is split by folder); the rest word for word; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 43 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeAlloc.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanTotalCore
   -> ck/AsanTotalCore; Spec/AsanNodeSem -> ck/AsanNodeSem; Spec/AsanTotal -> ck/AsanTotal; AsanW/ATsafeCore ->
   ck/PTsafeCore; AsanW/ATsafeEv -> ck/PTsafeEv (a Require sentence that then names two folders is split by folder); its
   comment at lines 863-864 reworded; the rest word for word; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 56 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeOps.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanTotalCore
   -> ck/AsanTotalCore; Spec/AsanNodeSem -> ck/AsanNodeSem; Spec/AsanTotal -> ck/AsanTotal; Spec/AsanFree ->
   ck/AsanFree; Spec/RSim -> ck/PATot; Spec/RSimProg -> ck/PTProgItems; Spec/AsanOK -> ck/PAAsan and ck/PTCostItems;
   Spec/AsanVolOK -> ck/PTCostItems; AsanW/ATsafeCore -> ck/PTsafeCore; AsanW/ATsafeEv -> ck/PTsafeEv; AsanW/ATsafeAlloc
   -> ck/PTsafeAlloc (a Require sentence that then names two folders is split by folder); the qualified name
   ATsafeAlloc.KI made PTsafeAlloc.KI (1 place); the rest word for word; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 18 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeProg.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/EquivShared ->
   left out (the file uses none of its names); Spec/EquivProg -> ck/PTProgItems; Spec/RSim -> ck/PATot; Spec/RSimProg ->
   ck/PTProgItems; AsanW/ATsafeCore -> ck/PTsafeCore (a Require sentence that then names two folders is split by
   folder); Spec/TargetSafe -> left out (Spec/TargetSafe.v is deleted); the rest word for word; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 46 section lemmas; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Spec/KStep.v); it now imports asan_agrees_alloc_forced_only/Spec/KStep.v (for splits),
   which holds the kept copy. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ATsafeMainGen.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanTotal ->
   ck/AsanTotal; Spec/AsanOK -> ck/PAAsan and ck/PTCostItems; Spec/RSimProg -> ck/PTProgItems; AsanW/ATsafeCore ->
   ck/PTsafeCore; AsanW/ATsafeEv -> ck/PTsafeEv; AsanW/ATsafeAlloc -> ck/PTsafeAlloc; AsanW/ATsafeOps -> ck/PTsafeOps;
   AsanW/ATsafeProg -> ck/PTsafeProg (a Require sentence that then names two folders is split by folder); the rest word
   for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 19 section lemmas; the Require of
   PTsafeAlloc removed, as another of its Requires already loads it (the Import of PTsafeAlloc kept). *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 1 comment is reworded in the module PTsafeAlloc; a new comment says what the modules hold; the
   proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTsafeCore.v,
   sha256 88cf13f7447fb97959e9523379fc1bc8aed7cfc9e5de1bd910eaccf1fe2a0760;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTsafeAlloc.v,
   sha256 99e5e0f364759d482e39db30c1943d1ab5200457c32460e51ca347f7bdd9cdb6;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTsafeOps.v,
   sha256 9458a3fab349b22167baf0af5b899954bd86a34a85a25e6ee844de7cb845cbfc;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTsafeProg.v,
   sha256 c057a35329c46e0f960e69220dc1c236fcb626c19225765655bda15f37dd122c;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PTsafeMainGen.v,
   sha256 95ab8468fd8fe12d3e47069d9288bf5de93c35cf1b46072e1177d069adde66d1. *)
(* 5 modules, each named after the file that it was; other files name them ModelSafety.<module>. What they hold:
   - definitions and lemmas for the safety of the program model over the ASan allocator: PTsafeCore, PTsafeAlloc,
     PTsafeOps, PTsafeProg, PTsafeMainGen. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run LinuxProcessSem.Sys.Mm.Mmap.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore ExecF ITreeA
  AsanMachineSteps_MmapAnswers NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad STree AsanCtrl
  AsanCtrlProps AsanEmbed AsanInv Prelim Stdio SizeHist AsanProgDeps AsanModel KStep MSafe MPaths ProgramModel Driver
  StepB MI_Inv LB_Inv LB_Sum ProgA Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PTProgItems AsanTotalCore ModelSafety_Progress PTsafeEv
  PATot PAAsan PTCostItems.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw Keeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.

Module PTsafeCore.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import PTProgItems.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section Core.
Variable NMAX : nat.

Definition postT (R : Type) : Type := R -> footprint -> alw -> Model -> Prop.

Fixpoint TS {R} (RNG : footprint) (A : alw) (t : itree node R) (mo : Model) (Q : postT R) {struct t} : Prop :=
  acct_ok NMAX RNG A mo /\
  match t with
  | Ret r => Q r RNG A mo
  | Vis n k => nsafeA NMAX n mo /\
      forall rsp mo' evs, nstepA n mo rsp mo' evs ->
        exists RNG' A', fstepS n rsp RNG RNG' /\ alw_le A A' /\ TS RNG' A' (k rsp) mo' Q
  end.

Lemma TS_acct : forall {R} RNG A (t : itree node R) mo Q, TS RNG A t mo Q -> acct_ok NMAX RNG A mo.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros R RNG A [r|n k] mo Q H; exact (proj1 H). Qed.

Lemma TS_unfold_vis : forall {R} RNG A n (k : resp -> itree node R) mo Q,
  TS RNG A (Vis n k) mo Q <->
  (acct_ok NMAX RNG A mo /\ nsafeA NMAX n mo /\
   forall rsp mo' evs, nstepA n mo rsp mo' evs ->
     exists RNG' A', fstepS n rsp RNG RNG' /\ alw_le A A' /\ TS RNG' A' (k rsp) mo' Q).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. cbn. tauto. Qed.

Lemma TS_tsafeA : forall {R} (t : itree node R) RNG A mo Q,
  TS RNG A t mo Q -> tsafeA nstepA (nsafeA NMAX) fstepS NMAX RNG A t mo.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros R t. induction t as [r|n k IH]; intros RNG A mo Q H; cbn in H |- *.
  - split; [exact (proj1 H)| exact I].
  - destruct H as (HA & HS & HK). split; [exact HA|]. split; [exact HS|].
    intros rsp mo' evs Hst. destruct (HK rsp mo' evs Hst) as (RNG' & A' & HF & HL & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HL|]. eapply IH. exact HT.
Qed.

Lemma TS_mono : forall {R} (t : itree node R) RNG A mo (Q Q' : postT R),
  TS RNG A t mo Q -> (forall r RNG' A' mo', acct_ok NMAX RNG' A' mo' -> Q r RNG' A' mo' -> Q' r RNG' A' mo') -> TS RNG A t mo Q'.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros R t. induction t as [r|n k IH]; intros RNG A mo Q Q' H HQ; cbn in H |- *.
  - destruct H as [HA HQ1]. split; [exact HA| apply HQ; assumption].
  - destruct H as (HA & HS & HK). split; [exact HA|]. split; [exact HS|].
    intros rsp mo' evs Hst. destruct (HK rsp mo' evs Hst) as (RNG' & A' & HF & HL & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HL|]. eapply IH; [exact HT| exact HQ].
Qed.

Lemma TS_ret : forall {R} (r : R) RNG A mo (Q : postT R),
  acct_ok NMAX RNG A mo -> Q r RNG A mo -> TS RNG A (Ret r) mo Q.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. cbn. split; assumption. Qed.

Lemma TS_bind : forall {X Y} (t : itree node X) (k : X -> itree node Y) RNG A mo (Q1 : postT X) (Q : postT Y),
  TS RNG A t mo Q1 ->
  (forall r RNG' A' mo', acct_ok NMAX RNG' A' mo' -> Q1 r RNG' A' mo' -> TS RNG' A' (k r) mo' Q) ->
  TS RNG A (bind node t k) mo Q.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros X Y t. induction t as [r|n k0 IH]; intros k RNG A mo Q1 Q H HK; cbn in H.
  - destruct H as [HA H1]. cbn. apply HK; assumption.
  - destruct H as (HA & HS & HC). cbn. split; [exact HA|]. split; [exact HS|].
    intros rsp mo' evs Hst. destruct (HC rsp mo' evs Hst) as (RNG' & A' & HF & HL & HT).
    exists RNG', A'. split; [exact HF|]. split; [exact HL|]. eapply IH; [exact HT| exact HK].
Qed.

Definition EQ {X} (Q : postT X) : postT (exc X) :=
  fun r RNG A mo => match r with Unr => True | Ok x => Q x RNG A mo end.

Lemma TS_ebind : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) RNG A mo (Q1 : postT X) (Q : postT Y),
  TS RNG A t mo (EQ Q1) ->
  (forall x RNG' A' mo', acct_ok NMAX RNG' A' mo' -> Q1 x RNG' A' mo' -> TS RNG' A' (f x) mo' (EQ Q)) ->
  TS RNG A (ebind t f) mo (EQ Q).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros X Y t f RNG A mo Q1 Q H HK. unfold ebind. eapply TS_bind; [exact H|].
  intros [|x] RNG' A' mo' HA H1; cbn in H1.
  - apply TS_ret; [exact HA| exact I].
  - apply HK; assumption.
Qed.

Lemma TS_ret_ok : forall {X} (x : X) RNG A mo (Q : postT X),
  acct_ok NMAX RNG A mo -> Q x RNG A mo -> TS RNG A (Ret (Ok x)) mo (EQ Q).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. apply TS_ret; assumption. Qed.

Lemma TS_ret_unr : forall {X} RNG A mo (Q : postT X), acct_ok NMAX RNG A mo -> TS RNG A (Ret Unr) mo (EQ Q).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. apply TS_ret; [assumption| exact I]. Qed.

Lemma TS_EQ_mono : forall {X} (t : itree node (exc X)) RNG A mo (Q Q' : postT X),
  TS RNG A t mo (EQ Q) -> (forall x RNG' A' mo', acct_ok NMAX RNG' A' mo' -> Q x RNG' A' mo' -> Q' x RNG' A' mo') ->
  TS RNG A t mo (EQ Q').
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros X t RNG A mo Q Q' H HQ. eapply TS_mono; [exact H|]. intros [|x]
  RNG' A' mo' HA H1; cbn in *; [exact I| apply HQ; assumption]. Qed.


Lemma acct_ok_vm : forall RNG A mo mo',
  m_vmmaps mo' = m_vmmaps mo -> m_vm_lazy mo' = m_vm_lazy mo -> m_vm_materialized mo' = m_vm_materialized mo ->
  acct_ok NMAX RNG A mo -> acct_ok NMAX RNG A mo'.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros RNG A mo mo' E1 E2 E3 (F & L & R). unfold acct_ok. rewrite E2, E1.
  split; [exact F|]. split; [exact L|]. unfold nonlazy_bytes in *. rewrite E1, E2. exact R.
Qed.

Lemma acct_ok_with_fds : forall RNG A f mo, acct_ok NMAX RNG A mo -> acct_ok NMAX RNG A (with_fds f mo).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. eapply acct_ok_vm; [ | | | eassumption]; reflexivity. Qed.
Lemma acct_ok_with_tid : forall RNG A t mo, acct_ok NMAX RNG A mo -> acct_ok NMAX RNG A (with_tid t mo).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]). intros. eapply acct_ok_vm; [ | | | eassumption]; reflexivity. Qed.

Lemma nstep_io_shape : forall n mo eff mo' evs,
  io_node n -> nstep n mo eff mo' evs -> mo' = mo \/ (exists f, mo' = with_fds f mo) \/ (exists t, mo' = with_tid t mo).
Proof using . ltac2:(PinC.pin_clear []).
  intros n mo eff mo' evs Hio H. destruct n; cbn in Hio; try contradiction; cbn [nstep] in H.
  - destruct H as (k & _ & _ & -> & _). left; reflexivity.
  - destruct H as [-> _]. left; reflexivity.
  - destruct H as [_ H]. destruct (Nat.leb path_max (length path)); [destruct H as [_ ->]; left; reflexivity|].
    assert (OR : forall ent, open_result mo ent eff mo' -> mo' = mo \/ (exists f, mo' = with_fds f mo) \/ (exists t, mo' = with_tid t mo)).
    { intros ent [(e & _ & _ & ->)|(_ & _ & ->)]; [left; reflexivity| right; left; eexists; reflexivity]. }
    destruct path; [destruct H as [_ ->]; left; reflexivity|].
    match type of H with (if ?c then _ else _) => destruct c; [apply (OR _ H)|] end.
    destruct (fs_lookup _ _); [apply (OR _ H)| destruct H as [_ ->]; left; reflexivity].
  - destruct H as [_ H]. destruct (fd_lookup _ _) as [[ch|p off|p1 off1|p2 off2|p3 off3| |sk|pid pw|dnr dnw| |sid sd st|ctx|fam|aid af]|]; try contradiction;
      try (destruct H as [_ ->]; left; reflexivity).
    destruct (fs_lookup _ _); [|contradiction]. destruct H as [_ ->]. right; left; eexists; reflexivity.
  - destruct H as (_ & _ & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [right; left; eexists; reflexivity| left; reflexivity].
  - destruct H as (_ & _ & ->). left; reflexivity.
  - destruct H as (_ & t & _ & H). destruct (m_tid mo); destruct H as [_ ->]; [left; reflexivity| right; right; eexists; reflexivity].
Qed.

Lemma acct_ok_io : forall n mo eff mo' evs RNG A,
  io_node n -> nstep n mo eff mo' evs -> acct_ok NMAX RNG A mo -> acct_ok NMAX RNG A mo'.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros n mo eff mo' evs RNG A Hio Hst HA.
  destruct (nstep_io_shape n mo eff mo' evs Hio Hst) as [-> | [(f & ->) | (t & ->)]];
    [exact HA| apply acct_ok_with_fds; exact HA| apply acct_ok_with_tid; exact HA].
Qed.

Lemma TS_io : forall {R} n (k : resp -> itree node R) RNG A mo (Q : postT R),
  io_node n -> acct_ok NMAX RNG A mo ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> acct_ok NMAX RNG A mo' -> TS RNG A (k rsp) mo' Q) ->
  TS RNG A (Vis n k) mo Q.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros R n k RNG A mo Q Hio HA HK. cbn. split; [exact HA|]. split.
  { split; [destruct n; cbn in Hio |- *; try contradiction; exact I | destruct n; cbn in Hio |- *; try contradiction; exact I]. }
  intros rsp mo' evs Hst.
  assert (Hst' : nstep n mo rsp mo' evs) by (destruct n; cbn in Hio; try contradiction; exact Hst).
  exists RNG, A. split; [apply fstepS_id; destruct n; cbn in Hio |- *; try contradiction; exact I|].
  split; [apply alw_le_refl|]. apply (HK rsp mo' evs); [exact Hst'| eapply (acct_ok_io n mo rsp mo' evs); eauto].
Qed.

Section Triples.
Context {St : Type}.

Definition preT : Type := footprint -> alw -> St -> Model -> Prop.
Definition postM (X : Type) : Type := X -> footprint -> alw -> St -> Model -> Prop.

Definition MQ {X} (Q : postM X) : postT (exc (X * St)) := EQ (fun p RNG A mo => Q (fst p) RNG A (snd p) mo).

Definition TSM {X} (P : preT) (m : M St X) (Q : postM X) : Prop :=
  forall RNG A s mo, P RNG A s mo -> TS RNG A (m s) mo (MQ Q).

Lemma TSM_conseq : forall {X} (P P' : preT) (m : M St X) (Q Q' : postM X),
  TSM P m Q -> (forall RNG A s mo, P' RNG A s mo -> P RNG A s mo) ->
  (forall x RNG A s mo, acct_ok NMAX RNG A mo -> Q x RNG A s mo -> Q' x RNG A s mo) -> TSM P' m Q'.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]).
  intros X P P' m Q Q' H HP HQ RNG A s mo Hp. eapply TS_EQ_mono; [apply H; apply HP; exact Hp|].
  intros [x s'] RNG' A' mo' HA H1. cbn in *. apply HQ; assumption.
Qed.
Lemma TSM_pre : forall {X} (P P' : preT) (m : M St X) (Q : postM X),
  TSM P m Q -> (forall RNG A s mo, P' RNG A s mo -> P RNG A s mo) -> TSM P' m Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros. eapply TSM_conseq; eauto. Qed.
Lemma TSM_post : forall {X} (P : preT) (m : M St X) (Q Q' : postM X),
  TSM P m Q -> (forall x RNG A s mo, acct_ok NMAX RNG A mo -> Q x RNG A s mo -> Q' x RNG A s mo) -> TSM P m Q'.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros. eapply TSM_conseq; eauto. Qed.

Lemma TSM_ret : forall {X} (x : X) (P : preT) (Q : postM X),
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo /\ Q x RNG A s mo) -> TSM P (mret x) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros X x P Q H RNG A s mo Hp. destruct (H _ _ _ _ Hp) as [HA
  HQ]. apply TS_ret_ok; [exact HA| exact HQ]. Qed.

Lemma TSM_munr : forall {X} (P : preT) (Q : postM X),
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) -> TSM P (munr (A:=X)) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros X P Q H RNG A s mo Hp. apply TS_ret_unr. apply (H _ _ _
  _ Hp). Qed.

Lemma TSM_bind : forall {X Y} (P : preT) (m : M St X) (f : X -> M St Y) (Q1 : postM X) (Q : postM Y),
  TSM P m Q1 -> (forall x, TSM (fun RNG A s mo => acct_ok NMAX RNG A mo /\ Q1 x RNG A s mo) (f x) Q) -> TSM P (mbind m f) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]).
  intros X Y P m f Q1 Q Hm Hf RNG A s mo Hp. unfold mbind. eapply TS_ebind; [apply Hm; exact Hp|].
  intros [x s'] RNG' A' mo' HA H1. cbn in H1. apply Hf. split; assumption.
Qed.

Lemma TSM_get : forall (P : preT),
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) ->
  TSM P mget (fun s' RNG A s mo => s' = s /\ P RNG A s mo).
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros P H RNG A s mo Hp. apply TS_ret_ok; [apply (H _ _ _ _
  Hp)|]. cbn. auto. Qed.

Lemma TSM_upd : forall (f : St -> St) (P : preT),
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) ->
  TSM P (mupd f) (fun _ RNG A s' mo => exists s, s' = f s /\ P RNG A s mo).
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros f P H RNG A s mo Hp. apply TS_ret_ok; [apply (H _ _ _ _
  Hp)|]. cbn. eauto. Qed.

Lemma TSM_bind_get : forall {X} (P : preT) (k : St -> M St X) (Q : postM X),
  (forall s0, TSM (fun RNG A s mo => s = s0 /\ P RNG A s mo) (k s0) Q) ->
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) ->
  TSM P (mbind mget k) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]).
  intros X P k Q Hk HA RNG A s mo Hp. unfold mbind, mget. cbn. apply Hk. auto.
Qed.

Lemma TSM_if : forall {X} (b : bool) (P : preT) (m1 m2 : M St X) (Q : postM X),
  (b = true -> TSM P m1 Q) -> (b = false -> TSM P m2 Q) -> TSM P (if b then m1 else m2) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros X [|] P m1 m2 Q H1 H2; [apply H1| apply H2];
  reflexivity. Qed.

Lemma TSM_pure : forall {X} (P : preT) (phi : Prop) (m : M St X) (Q : postM X),
  (forall RNG A s mo, P RNG A s mo -> phi) -> (phi -> TSM P m Q) -> TSM P m Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros X P phi m Q Hphi H RNG A s mo Hp. apply (H (Hphi _ _ _
  _ Hp)). exact Hp. Qed.

Lemma TSM_exI : forall {X T} (P : T -> preT) (m : M St X) (Q : postM X),
  (forall x, TSM (P x) m Q) -> TSM (fun RNG A s mo => exists x, P x RNG A s mo) m Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]). intros X T P m Q H RNG A s mo (x & Hp). apply (H x). exact Hp.
  Qed.

Lemma TSM_loop : forall {X R} (I : X -> preT) (Q : postM R) (body : X -> M St (X + R)),
  (forall x, TSM (I x) (body x) (fun r RNG A s mo => match r with inl x' => I x' RNG A s mo | inr r => Q r RNG A s mo end)) ->
  (forall x RNG A s mo, I x RNG A s mo -> acct_ok NMAX RNG A mo) ->
  forall fuel x, TSM (I x) (mloop fuel body x) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]).
  intros X R I Q body HB HA fuel. induction fuel as [|fuel IH]; intros x.
  - cbn. apply TSM_munr. apply HA.
  - cbn [mloop]. eapply TSM_bind; [apply HB|]. intros [x'|r].
    + eapply TSM_pre; [apply IH|]. cbv beta. intros RNG A s mo [_ H]; exact H.
    + apply TSM_ret. cbv beta. intros RNG A s mo [H1 H2]. auto.
Qed.

Lemma TSM_msys_io : forall {X} n (dec : resp -> option X) (P : preT) (Q : postM X),
  io_node n ->
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) ->
  (forall RNG A s mo rsp mo' evs x, P RNG A s mo -> nstep n mo rsp mo' evs -> dec rsp = Some x -> Q x RNG A s mo') ->
  TSM P (msys n dec) Q.
Proof using NMAX St. ltac2:(PinC.pin_clear [@NMAX; @St]).
  intros X n dec P Q Hio HA HQ RNG A s mo Hp. unfold msys, enode.
  apply TS_io; [exact Hio| apply (HA _ _ _ _ Hp)|].
  intros rsp mo' evs Hst HA'. destruct (dec rsp) as [x|] eqn:E.
  - apply TS_ret_ok; [exact HA'|]. cbn. eapply HQ; eauto.
  - apply TS_ret_unr. exact HA'.
Qed.
End Triples.
End Core.

End CANSEC1.
Arguments TS NMAX {R} RNG A t mo Q.
Arguments TSM NMAX {St X} P m Q.
Arguments MQ {St X} Q.
Arguments EQ {X} Q.


Section CANSEC2. Context {rc : runConstT}.
Definition abud (A : alw) (k : Z) : Prop :=
  exists L : list word, List.NoDup L /\ Z.of_nat (length L) <= k /\ forall p, A p -> In p L.

Lemma abud_mono : forall A k k', abud A k -> k <= k' -> abud A k'.
Proof using . ltac2:(PinC.pin_clear []). intros A k k' (L & N & Hl & HL) Hk. exists L. split; [exact N|]. split; [lia|
  exact HL]. Qed.

Lemma abud_le : forall (A B : alw) k, abud B k -> alw_le A B -> abud A k.
Proof using . ltac2:(PinC.pin_clear []). intros A B k (L & N & Hl & HL) HAB. exists L. split; [exact N|]. split; [exact
  Hl|]. intros p Hp. apply HL, HAB, Hp. Qed.

Definition aunion (A : alw) (ps : list word) : alw := fun p => A p \/ In p ps.

Lemma aunion_le : forall A ps, alw_le A (aunion A ps).
Proof using . ltac2:(PinC.pin_clear []). intros A ps p H. left; exact H. Qed.
Lemma aunion_in : forall A ps p, In p ps -> aunion A ps p.
Proof using . ltac2:(PinC.pin_clear []). intros A ps p H. right; exact H. Qed.

Lemma nodup_extend : forall (L ps : list word), List.NoDup L ->
  exists L', List.NoDup L' /\ (length L' <= length L + length ps)%nat /\ (forall p, In p L \/ In p ps -> In p L').
Proof using . ltac2:(PinC.pin_clear []).
  intros L ps N. induction ps as [|q ps IH].
  - exists L. split; [exact N|]. split; [cbn; lia|]. intros p [H|[]]; exact H.
  - destruct IH as (L' & N' & Hlen & HL').
    destruct (in_dec (fun x y => bv_eq_dec _ x y) q L') as [Hin|Hnin].
    + exists L'. split; [exact N'|]. split; [cbn; lia|].
      intros p [H|[<-|H]]; [apply HL'; left; exact H| exact Hin| apply HL'; right; exact H].
    + exists (q :: L'). split; [constructor; [exact Hnin| exact N']|]. split; [cbn; lia|].
      intros p [H|[<-|H]]; [right; apply HL'; left; exact H| left; reflexivity| right; apply HL'; right; exact H].
Qed.

Lemma abud_union : forall A k ps, abud A k -> abud (aunion A ps) (k + Z.of_nat (length ps)).
Proof using . ltac2:(PinC.pin_clear []).
  intros A k ps (L & N & Hl & HL). destruct (nodup_extend L ps N) as (L' & N' & Hlen & HL').
  exists L'. split; [exact N'|]. split; [lia|]. intros p [H|H]; apply HL'; [left; apply HL; exact H| right; exact H].
Qed.

Fixpoint pages_from (p0 : Z) (n : nat) : list word :=
  match n with O => [] | S n' => Z_to_bv 64 p0 :: pages_from (p0 + 4096) n' end.

Lemma pages_from_length : forall p0 n, length (pages_from p0 n) = n.
Proof using . ltac2:(PinC.pin_clear []). intros p0 n. revert p0. induction n; intros; cbn; [reflexivity|]. rewrite IHn.
  reflexivity. Qed.

Lemma pages_from_in : forall p0 n (i : nat), (i < n)%nat -> In (Z_to_bv 64 (p0 + 4096 * Z.of_nat i)) (pages_from p0 n).
Proof using . ltac2:(PinC.pin_clear []).
  intros p0 n. revert p0. induction n as [|n IH]; intros p0 i Hi; [lia|]. cbn. destruct i as [|i].
  - left. f_equal. lia.
  - right. replace (p0 + 4096 * Z.of_nat (S i)) with (p0 + 4096 + 4096 * Z.of_nat i) by lia. apply IH. lia.
Qed.

Definition range_pages (lo len : Z) : list word :=
  pages_from (lo / 4096 * 4096) (Z.to_nat ((lo + len - 1) / 4096 - lo / 4096 + 1)).

Lemma range_pages_length : forall lo len, 0 <= lo -> 0 < len ->
  Z.of_nat (length (range_pages lo len)) <= len / 4096 + 2.
Proof using . ltac2:(PinC.pin_clear []).
  intros lo len Hlo Hlen. unfold range_pages. rewrite pages_from_length.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  pose proof (Z.div_mod len 4096 ltac:(lia)). pose proof (Z.mod_pos_bound len 4096 ltac:(lia)). lia.
Qed.

Lemma range_pages_spec : forall lo len z, 0 <= lo -> lo <= z < lo + len ->
  In (page_base_of z) (range_pages lo len).
Proof using . ltac2:(PinC.pin_clear []).
  intros lo len z Hlo Hz. unfold range_pages, page_base_of, page_size.
  pose proof (Z.div_mod lo 4096 ltac:(lia)). pose proof (Z.mod_pos_bound lo 4096 ltac:(lia)).
  pose proof (Z.div_mod z 4096 ltac:(lia)). pose proof (Z.mod_pos_bound z 4096 ltac:(lia)).
  pose proof (Z.div_mod (lo + len - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (lo + len - 1) 4096 ltac:(lia)).
  assert (D1 : lo / 4096 <= z / 4096) by (apply Z.div_le_mono; lia).
  assert (D2 : z / 4096 <= (lo + len - 1) / 4096) by (apply Z.div_le_mono; lia).
  replace (z / 4096 * 4096) with (lo / 4096 * 4096 + 4096 * Z.of_nat (Z.to_nat (z / 4096 - lo / 4096))) by lia.
  apply pages_from_in. lia.
Qed.

Lemma rng_fp_ok_union : forall lz A lo len ps,
  0 <= lo -> lo + len <= 2^64 -> (forall z, lo <= z < lo + len -> In (page_base_of z) ps) ->
  rng (fp_ok lz (aunion A ps)) lo len.
Proof using . ltac2:(PinC.pin_clear []).
  intros lz A lo len ps Hlo Hhi H. apply rng_fp_ok; [exact Hlo| exact Hhi|]. intros z Hz. right. right. apply H. exact Hz.
Qed.

Lemma rng_fp_ok_range : forall lz A lo len, 0 <= lo -> lo + len <= 2^64 ->
  rng (fp_ok lz (aunion A (range_pages lo len))) lo len.
Proof using . ltac2:(PinC.pin_clear []). intros. apply rng_fp_ok_union; auto. intros z Hz. apply range_pages_spec; lia.
  Qed.

Lemma rng_fp_ok_allowed : forall lz (A : alw) lo len,
  0 <= lo -> lo + len <= 2^64 -> (forall z, lo <= z < lo + len -> A (page_base_of z)) -> rng (fp_ok lz A) lo len.
Proof using . ltac2:(PinC.pin_clear []). intros lz A lo len Hlo Hhi H. apply rng_fp_ok; auto. intros z Hz. right. apply
  H. exact Hz. Qed.
End CANSEC2.
End PTsafeCore.

Module PTsafeAlloc.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
Import BackingAlgebra.
Import STree AsanCtrl AsanCtrlProps AsanEmbed AsanInv.
Import AsanTotalCore ModelSafety_Progress.AsanNodeSem ModelSafety_Progress.AsanTotal.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto.
Import PTsafeCore PTsafeEv.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition MOK (mo : Model) : Prop :=
  m_vm_materialized mo = []
  /\ HLIMIT <= vm_limit (m_vmmaps mo)
  /\ model_ivs_wf mo
  /\ seps (vm_maps (m_vmmaps mo))
  /\ Forall (entry_ok ATOP) (vm_maps (m_vmmaps mo))
  /\ alloc_top (m_vmmaps mo) = ATOP.

Lemma MOK_nonlazy : forall mo, MOK mo -> nonlazy_bytes mo = vm_backing_used mo.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros mo (M1 & _). symmetry. apply vm_backing_used_canon. exact M1. Qed.

Lemma map_contains_true : forall l (a n : word),
  map_contains l a n = true -> exists e, In e l /\ B e <= bv_unsigned a /\ bv_unsigned a + bv_unsigned n <= B e + S e.
Proof using . ltac2:(PinC.pin_clear []).
  intros l a n H. unfold map_contains in H. apply existsb_exists in H as (e & Hin & He).
  apply andb_true_iff in He as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  exists e. unfold B, S. auto.
Qed.

Lemma map_has_true : forall l (a n : word), map_has l a n = true -> In (a, n) l.
Proof using . ltac2:(PinC.pin_clear []).
  intros l a n H. unfold map_has in H. apply existsb_exists in H as ([b s] & Hin & He). cbn in He.
  apply andb_true_iff in He as [H1 H2]. apply bv_eqb_eq in H1. apply bv_eqb_eq in H2. subst. exact Hin.
Qed.

Lemma in_iv_subtract : forall a sz lo hi q,
  iv_wf (a, sz) -> lo <= hi -> In q (iv_subtract a sz lo hi) ->
  B (a, sz) <= B q /\ B q + S q <= B (a, sz) + S (a, sz) /\ (B q + S q <= lo \/ hi <= B q).
Proof using . ltac2:(PinC.pin_clear []).
  intros a sz lo hi q Hwf Hlh Hin. unfold iv_wf, B, S in *. cbn [fst snd] in *.
  pose proof (bv_unsigned_in_range 64 a) as Ha. pose proof (bv_unsigned_in_range 64 sz) as Hs. unfold bv_modulus in Ha, Hs.
  unfold iv_subtract in Hin. cbv zeta in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - destruct (Z.ltb_spec (bv_unsigned a) lo); [|destruct Hin]. destruct Hin as [<-|[]]. cbn [fst snd].
    rewrite unsigned_lit by lia. lia.
  - destruct (Z.ltb_spec hi (bv_unsigned a + bv_unsigned sz)); [|destruct Hin]. destruct Hin as [<-|[]]. cbn [fst snd].
    rewrite !unsigned_lit by lia. lia.
Qed.

Lemma in_maps_subtract : forall l lo hi q,
  ivs_wf l -> lo <= hi -> In q (maps_subtract l lo hi) ->
  exists e, In e l /\ B e <= B q /\ B q + S q <= B e + S e /\ (B q + S q <= lo \/ hi <= B q).
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|[a sz] l IH]; intros lo hi q Hwf Hlh Hin; [destruct Hin|].
  apply ivs_wf_cons_inv in Hwf as [Ha Hl]. cbn [maps_subtract] in Hin. apply in_app_iff in Hin as [Hin|Hin].
  - exists (a, sz). split; [left; reflexivity|]. apply in_iv_subtract; assumption.
  - destruct (IH lo hi q Hl Hlh Hin) as (e & He & H). exists e. split; [right; exact He| exact H].
Qed.

Lemma page_in_maps_subtract : forall l lo hi p,
  ivs_wf l -> lo <= hi ->
  page_in_ranges p (maps_subtract l lo hi) = true ->
  page_in_ranges p l = true /\ (bv_unsigned p + page_size <= lo \/ hi <= bv_unsigned p).
Proof using . ltac2:(PinC.pin_clear []).
  intros l lo hi p Hwf Hlh H.
  unfold page_in_ranges in *. apply existsb_exists in H as (q & Hin & Hp). cbv zeta in Hp.
  apply andb_true_iff in Hp as [P1 P2]. apply Z.leb_le in P1. apply Z.leb_le in P2.
  destruct (in_maps_subtract l lo hi q Hwf Hlh Hin) as (e & He & E1 & E2 & E3). unfold B, S in *.
  pose proof (bv_unsigned_in_range 64 p). assert (PS : 0 < page_size) by (unfold page_size; lia).
  split; [| lia].
  apply existsb_exists. exists e. split; [exact He|]. cbv zeta. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma page_in_lazy_interior : forall (a n p : word),
  bv_unsigned a mod page_size = 0 -> bv_unsigned n mod page_size = 0 -> 0 < bv_unsigned n -> bv_unsigned a + bv_unsigned n <= 2^64 ->
  page_in_ranges p (lazy_interior a n) = true ->
  bv_unsigned a <= bv_unsigned p /\ bv_unsigned p + page_size <= bv_unsigned a + bv_unsigned n.
Proof using . ltac2:(PinC.pin_clear []).
  intros a n p Hal Hnl Hn Hhi H. rewrite (lazy_interior_aligned a n Hal Hnl Hn Hhi) in H.
  unfold page_in_ranges in H. cbn [existsb fst snd] in H. rewrite Bool.orb_false_r in H.
  apply andb_true_iff in H as [P1 P2]. apply Z.leb_le in P1. apply Z.leb_le in P2. lia.
Qed.

Lemma MOK_grant : forall mo z nZ,
  MOK mo -> z mod 4096 = 0 -> 0 < z -> z + nZ <= ATOP -> nZ mod 4096 = 0 -> 0 < nZ ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 nZ) = true ->
  MOK (grant_model mo z nZ)
  /\ nonlazy_bytes (grant_model mo z nZ) <= nonlazy_bytes mo + nZ
  /\ m_vm_lazy (grant_model mo z nZ) = m_vm_lazy mo
  /\ vm_maps (m_vmmaps (grant_model mo z nZ)) = (Z_to_bv 64 z, Z_to_bv 64 nZ) :: vm_maps (m_vmmaps mo)
  /\ vm_limit (m_vmmaps (grant_model mo z nZ)) = vm_limit (m_vmmaps mo).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo z nZ (M1 & M2 & M3 & M4 & M5 & M6) Hal Hz Hce Hnl Hn Hrf.
  atop_facts. pose proof M3 as (Wm & Wn & Wl & Wsp).
  assert (WF' : model_ivs_wf (grant_model mo z nZ)).
  { unfold model_ivs_wf, grant_model. model_proj. cbn [vm_maps vm_noaccess]. split; [| split; [exact Wn| split; [exact Wl| exact Wsp]]].
    apply ivs_wf_cons; [| exact Wm]. apply iv_wf_intro. cbn [fst snd]. rewrite !unsigned_lit by lia. lia. }
  assert (MOK' : MOK (grant_model mo z nZ)).
  { unfold MOK, grant_model. model_proj. cbn [vm_maps vm_limit]. split; [exact M1|]. split; [exact M2|]. split; [exact WF'|]. split; [| split; [| exact M6]].
    - constructor; [| exact M4]. rewrite region_free_app in Hrf. apply andb_true_iff in Hrf as [_ Hrf]. apply region_free_wsep. exact Hrf.
    - constructor; [| exact M5]. unfold entry_ok. cbn [fst snd]. rewrite !unsigned_lit by lia. atop_facts. repeat split; lia. }
  split; [exact MOK'|]. split; [| split; [reflexivity| split; reflexivity]].
  rewrite <- (vm_backing_used_canon _ M1). rewrite <- (vm_backing_used_canon (grant_model mo z nZ)) by (unfold grant_model; model_proj; exact M1).
  rewrite (vm_backing_used_sem _ WF'), (vm_backing_used_sem _ M3). unfold grant_model. model_proj. cbn [vm_maps vm_noaccess].
  rewrite sum_count_cons. pose proof (iv_count_le_S (fun x => negb (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x)) (Z_to_bv 64 z, Z_to_bv 64 nZ)) as IC.
  unfold S in IC. cbn [snd] in IC. rewrite unsigned_lit in IC by lia. lia.
Qed.

Lemma MOK_commit : forall mo a n,
  MOK mo -> 0 <= a -> 0 < n -> a + n < 2^64 ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 n) = true ->
  MOK (fixed_model mo F_FIXED a n)
  /\ nonlazy_bytes (fixed_model mo F_FIXED a n) <= nonlazy_bytes mo + n
  /\ m_vm_lazy (fixed_model mo F_FIXED a n) = maps_subtract (m_vm_lazy mo) a (a + n)
  /\ vm_maps (m_vmmaps (fixed_model mo F_FIXED a n)) = vm_maps (m_vmmaps mo)
  /\ vm_limit (m_vmmaps (fixed_model mo F_FIXED a n)) = vm_limit (m_vmmaps mo).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo a n (M1 & M2 & M3 & M4 & M5 & M6) Ha Hn Hhi Hmc. pose proof M3 as (Wm & Wn & Wl & Wsp).
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  destruct (map_contains_true _ _ _ Hmc) as (E & HinE & HE1 & HE2). rewrite ?Ua, ?Un in HE1. rewrite ?Ua, ?Un in HE2.
  unfold fixed_model, with_mmap_replacement, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_FIXED)) with false. cbv iota.
  rewrite !Ua, !Un.
  assert (WF' : model_ivs_wf (vm_forget_range a (a + n) (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) mo))).
  { unfold model_ivs_wf, mmap_fixed_rw_next. model_proj. cbn [vm_maps vm_noaccess]. rewrite ?Ua, ?Un.
    split; [exact Wm|]. split; [|split]; [apply maps_subtract_wf; [assumption| lia] | apply maps_subtract_wf; [assumption| lia] | exact Wsp]. }
  split; [| split; [| split; [| split]]].
  - unfold MOK, mmap_fixed_rw_next. model_proj. cbn [vm_maps vm_limit]. rewrite M1. cbn [List.filter].
    split; [reflexivity|]. split; [exact M2|]. split; [exact WF'|]. split; [exact M4| split; [exact M5| exact M6]].
  - rewrite <- (vm_backing_used_canon _ M1).
    rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
    eapply Z.le_trans. { apply backing_forget_commit_le; [exact M3| lia| reflexivity|]. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite ?Ua, ?Un. reflexivity. }
    pose proof (overlap_sum_contained (vm_maps (m_vmmaps mo)) E a (a + n) M4 HinE HE1 HE2 ltac:(lia)). lia.
  - model_proj. reflexivity.
  - model_proj. reflexivity.
  - model_proj. reflexivity.
Qed.

Lemma MOK_recommit : forall mo a n,
  MOK mo -> 0 <= a -> 0 < n -> a + n < 2^64 -> a mod 4096 = 0 -> n mod 4096 = 0 ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 n) = true ->
  MOK (fixed_model mo F_FIXNORES a n)
  /\ nonlazy_bytes (fixed_model mo F_FIXNORES a n) <= nonlazy_bytes mo
  /\ m_vm_lazy (fixed_model mo F_FIXNORES a n) = lazy_interior (Z_to_bv 64 a) (Z_to_bv 64 n) ++ maps_subtract (m_vm_lazy mo) a (a + n)
  /\ vm_maps (m_vmmaps (fixed_model mo F_FIXNORES a n)) = vm_maps (m_vmmaps mo)
  /\ vm_limit (m_vmmaps (fixed_model mo F_FIXNORES a n)) = vm_limit (m_vmmaps mo).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo a n (M1 & M2 & M3 & M4 & M5 & M6) Ha Hn Hhi Hal Hnl Hmc. pose proof M3 as (Wm & Wn & Wl & Wsp).
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold fixed_model, with_mmap_replacement, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_FIXNORES)) with true. cbv iota.
  rewrite !Ua, !Un.
  pose proof (lazy_interior_aligned (Z_to_bv 64 a) (Z_to_bv 64 n)) as HLI. rewrite !Ua, !Un in HLI.
  specialize (HLI ltac:(unfold page_size; lia) ltac:(unfold page_size; lia) Hn ltac:(lia)).
  assert (WF' : model_ivs_wf (vm_add_lazy (Z_to_bv 64 a) (Z_to_bv 64 n) (vm_forget_range a (a + n) (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) mo)))).
  { unfold model_ivs_wf, mmap_fixed_rw_next. model_proj. cbn [vm_maps vm_noaccess]. rewrite ?Ua, ?Un. rewrite HLI.
    split; [exact Wm|]. split; [apply maps_subtract_wf; [assumption| lia]|]. split; [| exact Wsp].
    apply ivs_wf_cons; [apply iv_wf_intro; rewrite Ua, Un; lia| apply maps_subtract_wf; [assumption| lia]]. }
  split; [| split; [| split; [| split]]].
  - unfold MOK, mmap_fixed_rw_next. model_proj. cbn [vm_maps vm_limit]. rewrite M1. cbn [List.filter].
    split; [reflexivity|]. split; [exact M2|]. split; [exact WF'|]. split; [exact M4| split; [exact M5| exact M6]].
  - rewrite <- (vm_backing_used_canon _ M1).
    rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
    pose proof (backing_recommit_lazy_le mo (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) (Z_to_bv 64 a) (Z_to_bv 64 n)) as BR.
    rewrite !Ua, !Un in BR. apply BR; auto; try (unfold page_size; lia); try lia.
    unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite ?Ua, ?Un. reflexivity.
  - model_proj. reflexivity.
  - model_proj. reflexivity.
  - model_proj. reflexivity.
Qed.

Lemma seps_filter' : forall f l, seps l -> seps (List.filter f l).
Proof using . ltac2:(PinC.pin_clear []). intros. apply seps_filter. assumption. Qed.

Lemma MOK_munmap : forall mo a n,
  MOK mo -> 0 <= a -> 0 < n -> a + n < 2^64 ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 n) = true ->
  MOK (munmap_model mo a n)
  /\ nonlazy_bytes (munmap_model mo a n) <= nonlazy_bytes mo
  /\ m_vm_lazy (munmap_model mo a n) = maps_subtract (m_vm_lazy mo) a (a + n)
  /\ (forall e, In e (vm_maps (m_vmmaps (munmap_model mo a n))) -> In e (vm_maps (m_vmmaps mo)))
  /\ vm_limit (m_vmmaps (munmap_model mo a n)) = vm_limit (m_vmmaps mo).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo a n (M1 & M2 & M3 & M4 & M5 & M6) Ha Hn Hhi Hmh. pose proof M3 as (Wm & Wn & Wl & Wsp).
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  apply map_has_true in Hmh.
  destruct (in_split _ _ Hmh) as (l1 & l2 & EL).
  assert (HP : Permutation (vm_maps (m_vmmaps mo)) ((Z_to_bv 64 a, Z_to_bv 64 n) :: (l1 ++ l2))).
  { rewrite EL. apply Permutation_sym. apply Permutation_middle. }
  assert (HF2 : Forall (fun e : word * word => 0 < bv_unsigned (snd e)) (l1 ++ l2)).
  { assert (HF : Forall (fun e : word * word => 0 < bv_unsigned (snd e)) (vm_maps (m_vmmaps mo))).
    { eapply Forall_impl; [|exact M5]. intros e (He & _). exact He. }
    pose proof (Permutation_Forall HP HF) as X. apply Forall_cons_iff in X as [_ X]. exact X. }
  pose proof (map_remove_perm _ _ _ _ HP M4 ltac:(rewrite Un; lia) HF2) as HR.
  pose proof (seps_perm _ _ HP M4) as Hs2. apply seps_cons_inv in Hs2 as [Hfar Hs12].
  unfold munmap_model, with_mmap_destroyed. rewrite !Ua, !Un.
  set (h' := mkVmMapsFull _ _ _ _ _ _ _ _).
  assert (WF' : model_ivs_wf (vm_forget_range a (a + n) (with_vmmaps h' mo))).
  { unfold model_ivs_wf, h'. model_proj. cbn [vm_maps vm_noaccess].
    split; [unfold map_remove; apply ivs_wf_filter; exact Wm|]. split; [|split]; [apply maps_subtract_wf; [assumption| lia] | apply maps_subtract_wf; [assumption| lia] | exact Wsp]. }
  split; [| split; [| split; [| split]]].
  - unfold MOK, h'. model_proj. cbn [vm_maps vm_limit]. rewrite M1. cbn [List.filter].
    split; [reflexivity|]. split; [exact M2|]. split; [exact WF'|]. split; [| split; [| exact M6]].
    + unfold map_remove. apply seps_filter'. exact M4.
    + unfold map_remove. rewrite Forall_forall in *. intros e He. apply M5. apply (incl_filter _ _ _ He).
  - rewrite <- (vm_backing_used_canon _ M1).
    rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
    rewrite (vm_backing_used_sem _ WF'), (vm_backing_used_sem _ M3). unfold h'. model_proj. cbn [vm_maps vm_noaccess]. rewrite M1. cbn [List.filter length Z.of_nat Z.mul].
    destruct (maps_subtract_sem _ a (a + n) Wn ltac:(lia)) as (_ & _ & Cn).
    destruct (maps_subtract_sem _ a (a + n) Wl ltac:(lia)) as (_ & _ & Cl).
    rewrite (sum_count_perm _ _ _ HR). rewrite (sum_count_perm _ _ _ HP). rewrite sum_count_cons.
    pose proof (sum_count_nonneg (fun x => negb (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x)) [(Z_to_bv 64 a, Z_to_bv 64 n)]) as NN.
    rewrite sum_count_cons in NN. cbn [sum_count] in NN.
    rewrite (sum_count_ext_on _ (fun x => negb (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x)) (l1 ++ l2)); [lia|].
    intros e x He Hx. rewrite !covered_app, Cn, Cl.
    pose proof (proj1 (Forall_forall _ _) Hfar e He) as Hw. unfold wsep, B, S in Hw. cbn [fst snd] in Hw. rewrite Ua, Un in Hw.
    replace (in_rng a (a + n) x) with false.
    2:{ symmetry. unfold in_rng. apply andb_false_iff. unfold B, S in Hx. destruct Hw; [right; apply Z.ltb_ge| left; apply Z.leb_gt]; lia. }
    destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x); reflexivity.
  - model_proj. reflexivity.
  - unfold h'. model_proj. cbn [vm_maps]. intros e He. unfold map_remove in He. apply (incl_filter _ _ _ He).
  - unfold h'. model_proj. reflexivity.
Qed.


Lemma iv_count_nonneg : forall P e, 0 <= iv_count P e.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold iv_count. apply zcount_nonneg. Qed.

Lemma iv_count_rng_split : forall e lo m hi, lo <= m <= hi ->
  iv_count (in_rng lo hi) e = iv_count (in_rng lo m) e + iv_count (in_rng m hi) e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e lo m hi Hm. unfold iv_count. rewrite (zcount_and_split (in_rng lo hi) (in_rng lo m)).
  f_equal.
  - apply zcount_ext. intros x _. unfold in_rng.
    destruct (Z.leb_spec lo x), (Z.ltb_spec x hi), (Z.ltb_spec x m); cbn; try reflexivity; lia.
  - apply zcount_ext. intros x _. unfold in_rng.
    destruct (Z.leb_spec lo x), (Z.ltb_spec x hi), (Z.ltb_spec x m), (Z.leb_spec m x); cbn; try reflexivity; lia.
Qed.

Lemma overlap_sum_split : forall l lo m hi, lo <= m <= hi ->
  overlap_sum l lo hi = overlap_sum l lo m + overlap_sum l m hi.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|e l IH]; intros lo m hi Hm; [rewrite !overlap_sum_nil; lia|].
  rewrite !overlap_sum_cons, (IH lo m hi Hm), (iv_count_rng_split e lo m hi Hm). lia.
Qed.

Lemma overlap_sum_nonneg : forall l lo hi, 0 <= overlap_sum l lo hi.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold overlap_sum. apply sum_count_nonneg. Qed.

Lemma iv_count_in_rng_le0 : forall p lo hi, lo <= hi -> 0 <= iv_count (in_rng lo hi) p <= hi - lo.
Proof using . ltac2:(PinC.pin_clear []). intros. split; [apply iv_count_nonneg| apply iv_count_in_rng_le; assumption].
  Qed.

Lemma overlap_sum_seps : forall l lo hi, seps l -> lo <= hi -> overlap_sum l lo hi <= hi - lo.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|e l IH]; intros lo hi Hs Hlh; [rewrite overlap_sum_nil; lia|].
  apply seps_cons_inv in Hs as [Hf Hs]. rewrite overlap_sum_cons.
  set (a := B e). set (s := S e).
  pose proof (B_range e) as Ha. pose proof (S_range e) as Hsz. fold a in Ha. fold s in Hsz.
  set (m1 := Z.max lo (Z.min hi a)). set (m2 := Z.min hi (Z.max lo (a + s))).
  assert (Hm : lo <= m1 /\ m1 <= m2 /\ m2 <= hi) by lia.
  rewrite (overlap_sum_split l lo m1 hi) by lia. rewrite (overlap_sum_split l m1 m2 hi) by lia.
  rewrite (iv_count_rng_split e lo m1 hi) by lia. rewrite (iv_count_rng_split e m1 m2 hi) by lia.
  assert (MID : overlap_sum l m1 m2 = 0).
  { destruct (Z.eq_dec m1 m2) as [E|NE].
    - pose proof (overlap_sum_nonneg l m1 m2). unfold overlap_sum in *.
      pose proof (sum_count_mono (in_rng m1 m2) (fun _ => false) l ltac:(intros x Hx; exfalso; unfold in_rng in Hx; destruct (Z.leb_spec m1 x), (Z.ltb_spec x m2); cbn in Hx; try discriminate; lia)).
      assert (Z0 : sum_count (fun _ : Z => false) l = 0).
      { clear. induction l as [|q l IH2]; [reflexivity|]. rewrite sum_count_cons, IH2. unfold iv_count. rewrite zcount_const_false. lia. }
      lia.
    - unfold overlap_sum. clear IH Hs. induction l as [|q l IH2]; [reflexivity|].
      apply Forall_cons_iff in Hf as [Hq Hf]. rewrite sum_count_cons, (IH2 Hf).
      rewrite iv_count_in_rng_disjoint; [lia|]. unfold wsep in Hq. unfold B, S in *. lia. }
  assert (E1 : iv_count (in_rng lo m1) e = 0).
  { destruct (Z.eq_dec lo m1) as [E|NE].
    - pose proof (iv_count_in_rng_le0 e lo m1 ltac:(lia)). lia.
    - apply iv_count_in_rng_disjoint. fold a s. lia. }
  assert (E3 : iv_count (in_rng m2 hi) e = 0).
  { destruct (Z.eq_dec m2 hi) as [E|NE].
    - pose proof (iv_count_in_rng_le0 e m2 hi ltac:(lia)). lia.
    - apply iv_count_in_rng_disjoint. fold a s. lia. }
  pose proof (iv_count_in_rng_le e m1 m2 ltac:(lia)).
  pose proof (IH lo m1 Hs ltac:(lia)). pose proof (IH m2 hi Hs ltac:(lia)). lia.
Qed.

Lemma nonlazy_fixed_repl_le : forall mo flags a n,
  MOK mo -> mmap_noreserve_b (Z_to_bv 64 flags) = false -> 0 <= a -> 0 <= n -> a + n < 2^64 ->
  nonlazy_bytes (fixed_model mo flags a n) <= nonlazy_bytes mo + n.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo flags a n (M1 & M2 & M3 & M4 & M5 & M6) Hnr Ha Hn Hhi.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold fixed_model, with_mmap_replacement, with_mmap_backing. rewrite Hnr. rewrite !Ua, !Un.
  rewrite <- (vm_backing_used_canon _ M1).
  rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
  eapply Z.le_trans.
  { apply backing_forget_commit_le; [exact M3| lia| reflexivity|]. unfold mmap_fixed_rw_next. cbn [vm_noaccess]. rewrite ?Ua, ?Un. reflexivity. }
  pose proof (overlap_sum_seps (vm_maps (m_vmmaps mo)) a (a + n) M4 ltac:(lia)). lia.
Qed.

Lemma backing_forget_span_le : forall m h' lo hi e,
  model_ivs_wf m -> lo <= hi -> hi <= 2^64 ->
  B e = lo -> S e = hi - lo ->
  vm_maps h' = e :: maps_subtract (vm_maps (m_vmmaps m)) lo hi ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) lo hi ->
  vm_backing_used (vm_forget_range lo hi (with_vmmaps h' m))
  <= vm_backing_used m + (hi - lo).
Proof using . ltac2:(PinC.pin_clear []).
  intros m h' lo hi e Hwf Hlh Hhi HB HS Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  destruct (maps_subtract_sem _ lo hi Wm Hlh) as (Wm' & Smm & _).
  assert (He : iv_wf e) by (unfold iv_wf; lia).
  assert (Hwf' : ivs_wf (vm_maps (m_vmmaps (vm_forget_range lo hi (with_vmmaps h' m))))).
  { model_proj. rewrite Hmaps. apply ivs_wf_cons; [exact He | exact Wm']. }
  rewrite (vm_backing_used_sem_maps _ Hwf'), (vm_backing_used_sem _ Hwf).
  model_proj. rewrite Hmaps, Hna.
  destruct (maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  destruct (maps_subtract_sem _ lo hi Wl Hlh) as (_ & _ & Cl).
  pose proof (filter_length_le (page_outside_range lo hi) (m_vm_materialized m)).
  rewrite sum_count_cons, Smm.
  lazymatch goal with |- iv_count ?P e + _ + _ <= _ =>
    assert (E1 : iv_count P e <= hi - lo)
      by (unfold iv_count; rewrite HS; eapply Z.le_trans; [apply zcount_le_len|]; rewrite Z2Nat.id by lia; lia);
    assert (E2 : sum_count (fun x => P x && negb (in_rng lo hi x)) (vm_maps (m_vmmaps m))
                 <= sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m)))
      by (apply sum_count_mono; intros x; rewrite !covered_app, Cn, Cl;
          destruct (covered (vm_noaccess (m_vmmaps m)) x), (covered (m_vm_lazy m) x), (in_rng lo hi x); cbn; congruence)
  end.
  unfold page_size in *. nia.
Qed.

Lemma backing_recommit_span_lazy_le : forall m h' (a n : word),
  model_ivs_wf m ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned n mod page_size = 0 ->
  0 < bv_unsigned n -> bv_unsigned a + bv_unsigned n <= 2 ^ 64 ->
  vm_maps h' = (a, n) :: maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ->
  vm_backing_used (vm_add_lazy a n (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) (with_vmmaps h' m)))
  <= vm_backing_used m.
Proof using . ltac2:(PinC.pin_clear []).
  intros m h' a n Hwf Hal Hnl Hpos Hend Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  set (lo := bv_unsigned a) in *. set (hi := (lo + bv_unsigned n)%Z) in *.
  assert (Hlh : lo <= hi) by (pose proof (bv_unsigned_in_range 64 n); lia).
  pose proof (lazy_interior_aligned a n Hal Hnl Hpos Hend) as Hli.
  destruct (maps_subtract_sem _ lo hi Wm Hlh) as (Wm' & Smm & _).
  assert (He : iv_wf (a, n)) by (unfold iv_wf, B, S; cbn [fst snd]; lia).
  assert (Hwf' : ivs_wf (vm_maps (m_vmmaps (vm_add_lazy a n (vm_forget_range lo hi (with_vmmaps h' m)))))).
  { model_proj. rewrite Hmaps. apply ivs_wf_cons; [exact He | exact Wm']. }
  rewrite (vm_backing_used_sem_maps _ Hwf'), (vm_backing_used_sem _ Hwf).
  model_proj. rewrite Hmaps, Hna, Hli.
  destruct (maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  destruct (maps_subtract_sem _ lo hi Wl Hlh) as (_ & _ & Cl).
  pose proof (filter_length_le (page_outside_range lo hi) (m_vm_materialized m)).
  rewrite sum_count_cons, Smm.
  lazymatch goal with |- iv_count ?P (a, n) + _ + _ <= _ =>
    assert (E1 : iv_count P (a, n) = 0)
      by (unfold iv_count; apply zcount_false; intros x Hx; unfold B, S in Hx; cbn [fst snd] in Hx;
          pose proof (bv_unsigned_in_range 64 n); rewrite Z2Nat.id in Hx by lia;
          rewrite !covered_app; unfold covered at 2; cbn [existsb]; unfold in_iv, B, S; cbn [fst snd]; unfold in_rng;
          replace (bv_unsigned a <=? x) with true by (symmetry; apply Z.leb_le; lia);
          replace (x <? bv_unsigned a + bv_unsigned n) with true by (symmetry; apply Z.ltb_lt; lia);
          cbn; rewrite ?Bool.orb_true_r; reflexivity);
    assert (E2 : sum_count (fun x => P x && negb (in_rng lo hi x)) (vm_maps (m_vmmaps m))
                 <= sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m)))
      by (apply sum_count_mono; intros x; rewrite !covered_app; unfold covered at 2; cbn [existsb]; fold (covered (maps_subtract (m_vm_lazy m) lo hi) x);
          rewrite Cn, Cl; destruct (in_iv (a, n) x), (covered (vm_noaccess (m_vmmaps m)) x), (covered (m_vm_lazy m) x), (in_rng lo hi x); cbn; congruence)
  end.
  unfold page_size in *. nia.
Qed.

Lemma nonlazy_fixed_span_repl_le : forall mo flags a n,
  MOK mo -> mmap_noreserve_b (Z_to_bv 64 flags) = false -> 0 <= a -> 0 <= n -> a + n < 2^64 ->
  nonlazy_bytes (mmap_fixed_span_repl (Z_to_bv 64 flags) (Z_to_bv 64 a) (Z_to_bv 64 n) mo) <= nonlazy_bytes mo + n.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo flags a n (M1 & M2 & M3 & M4 & M5 & M6) Hnr Ha Hn Hhi.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold mmap_fixed_span_repl, with_mmap_replacement, with_mmap_backing. rewrite Hnr. rewrite !Ua, !Un.
  rewrite <- (vm_backing_used_canon _ M1).
  rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
  eapply Z.le_trans.
  { apply (backing_forget_span_le mo _ a (a + n) (Z_to_bv 64 a, Z_to_bv 64 n));
      [exact M3| lia| lia| unfold B; cbn [fst]; exact Ua| unfold S; cbn [snd]; rewrite Un; lia| |];
      unfold mmap_fixed_rw_span_next; cbn [vm_maps vm_noaccess]; rewrite ?Ua, ?Un; reflexivity. }
  lia.
Qed.

Lemma nonlazy_fixed_span_repl_lazy_le : forall mo a n,
  MOK mo -> 0 <= a -> 0 < n -> a + n < 2^64 -> a mod 4096 = 0 -> n mod 4096 = 0 ->
  nonlazy_bytes (mmap_fixed_span_repl (Z_to_bv 64 F_FIXNORES) (Z_to_bv 64 a) (Z_to_bv 64 n) mo) <= nonlazy_bytes mo.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros mo a n (M1 & M2 & M3 & M4 & M5 & M6) Ha Hn Hhi Hal Hnl.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold mmap_fixed_span_repl, with_mmap_replacement, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_FIXNORES)) with true. cbv iota.
  rewrite !Ua, !Un.
  rewrite <- (vm_backing_used_canon _ M1).
  rewrite <- vm_backing_used_canon by (model_proj; rewrite M1; reflexivity).
  pose proof (backing_recommit_span_lazy_le mo (mmap_fixed_rw_span_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 n)) (Z_to_bv 64 a) (Z_to_bv 64 n)) as BR.
  rewrite !Ua, !Un in BR. apply BR; auto; try (unfold page_size; lia); try lia.
  - unfold mmap_fixed_rw_span_next. cbn [vm_maps]. rewrite ?Ua, ?Un. reflexivity.
  - unfold mmap_fixed_rw_span_next. cbn [vm_noaccess]. rewrite ?Ua, ?Un. reflexivity.
Qed.

Lemma fp_ok_mono2 : forall lz lz' (A A' : alw),
  (forall p, page_in_ranges p lz' = true -> page_in_ranges p lz = true \/ A' p) ->
  alw_le A A' ->
  fp_le (fp_ok lz A) (fp_ok lz' A').
Proof using . ltac2:(PinC.pin_clear []).
  intros lz lz' A A' SUB LE b j H k Hk Hb.
  destruct (H k Hk Hb) as [NL | AL].
  - destruct (page_in_ranges (page_base_of (b + Z.of_nat k)) lz') eqn:E; [|left; exact E]. destruct (SUB _ E) as [E'|HA]; [congruence| right; exact HA].
  - right. apply LE, AL.
Qed.

Lemma page_in_ranges_app : forall p l1 l2, page_in_ranges p (l1 ++ l2) = page_in_ranges p l1 || page_in_ranges p l2.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold page_in_ranges. apply existsb_app. Qed.


Definition pcost (len : Z) : Z := len / 4096 + len / 32768 + 4.
Fixpoint gcost (ga : list Z) : Z := match ga with [] => 0 | l :: ga' => pcost l + gcost ga' end.
Lemma pcost_nonneg : forall l, 0 <= l -> 0 <= pcost l.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold pcost. pose proof (Z.div_pos l 4096). pose proof (Z.div_pos l
  32768). lia. Qed.

Definition GA (G : list (Z * Z)) (A : alw) : Prop :=
  forall g, In g G ->
    0 <= fst g /\ 0 <= snd g /\ fst g + snd g <= ATOP
    /\ (forall z, fst g <= z < fst g + snd g -> A (page_base_of z))
    /\ (forall z', shad (fst g) <= z' < shad (fst g + snd g) -> A (page_base_of z')).

Lemma GA_nil : forall A, GA [] A. Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros A g []. Qed.
Lemma GA_le : forall G A A', GA G A -> alw_le A A' -> GA G A'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros G A A' H LE g Hg. destruct (H g Hg) as (H1 & H2 & H3 & H4 & H5).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; intros; apply LE; auto.
Qed.

Section Ops.
Variable NMAX : nat.
Variables SB PA : Z.
Variable Abase : alw.
Variable NLK : Z.
Let NMAXZ : Z := Z.of_nat NMAX.
Hypothesis HLIM : NLK + NMAXZ * 4096 <= HLIMIT.
Hypothesis HNLK : 0 <= NLK.
Hypothesis ABASE_SH : forall z',
  ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
   \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
   \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> Abase (page_base_of z').
Hypothesis HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.
Hypothesis HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.

Definition KI (b : Z) (G : list (Z * Z)) (A : alw) (k : Z) (mo : Model) : Prop :=
  MOK mo /\ 0 <= b /\ nonlazy_bytes mo + b <= NLK /\ alw_le Abase A /\ GA G A /\ abud A k /\ 0 <= k.

Lemma KI_acct_ok : forall b G A k mo, KI b G A k mo -> k <= NMAXZ -> acct_ok NMAX (fp_ok (m_vm_lazy mo) A) A mo.
Proof using rc NMAX Abase NLK HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK; @HLIM; @NMAXZ]).
  intros b G A k mo (M & Hb & HN & _ & _ & (L & ND & HL & HAL) & Hk) Hkc. pose proof M as (_ & M2 & _).
  split; [apply footprint_ok_fp_ok|]. split.
  - exists L. split; [exact ND|]. split; [| exact HAL]. subst NMAXZ. lia.
  - unfold page_size. subst NMAXZ. lia.
Qed.

Lemma adec_mmap_ret : forall len rsp z, adec_mmap ATOP len PROT_RW rsp = Some z -> bv_unsigned (eff_ret rsp) = z.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros len rsp z H. unfold adec_mmap in H. change (PROT_RW =? 0) with false in H. cbv iota in H.
  unfold dec_mmap in H. destruct rsp as [r ws zs us cs ci].
  destruct ws; [|discriminate]. destruct zs as [|[a n] zs].
  - destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct (errno_of r); discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    match type of H with (match (if ?c then _ else _) with _ => _ end) = _ => destruct c; [|discriminate] end. cbn [eff_ret]. injection H as <-. reflexivity.
Qed.

Lemma mmap_len_lit : forall len, 0 < len < 2^63 -> len mod 4096 = 0 -> page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = len.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros len H1 H2. rewrite mmap_len_eq by lia. apply
  mmap_len_id; lia. Qed.

Lemma shad_div8 : forall a, shad a = 2147450880 + a / 8.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
  reflexivity. Qed.
Lemma shlen_div8 : forall l, shlen l = l / 8.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia.
  reflexivity. Qed.
Lemma shad_bounds : forall a, 0 <= a <= 2^47 -> 2147450880 <= shad a <= 2147450880 + 2^44.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros a Ha. rewrite shad_div8. pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_le_mono a (2^47) 8 ltac:(lia) ltac:(lia)). change (2^47/8) with (2^44) in H0. lia.
Qed.
Lemma shlen_bounds : forall l, 0 <= l -> 0 <= shlen l <= l.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros l Hl. rewrite shlen_div8. pose proof (Z.div_pos l 8
  ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound l 8 l ltac:(lia) ltac:(lia)). lia. Qed.
Lemma shad_le_mono : forall a b, a <= b -> shad a <= shad b.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros. unfold shad. rewrite !Z.shiftr_div_pow2 by lia. apply
  Z.add_le_mono_l. apply Z.div_le_mono; lia. Qed.
Lemma shad_plus : forall a n, a mod 8 = 0 -> shad (a + n) = shad a + Z.shiftr n 3.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros a n Ha. unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  pose proof (Z.div_mod a 8 ltac:(lia)). rewrite Ha, Z.add_0_r in H.
  rewrite H at 1. rewrite Z.mul_comm, Z.div_add_l by lia. lia.
Qed.

Lemma robust_le : forall x lim, HLIMIT <= lim -> x <= NLK -> robust NMAX x lim.
Proof using rc NMAX NLK HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @NLK; @HLIM; @NMAXZ]). intros x lim Hl Hx. left. unfold
  page_size. subst NMAXZ. lia. Qed.

Lemma nsafeA_grant : forall b G A k mo len,
  KI b G A k mo -> 0 < len < 2^41 -> len mod 4096 = 0 -> len <= b ->
  nsafeA NMAX (NMmap 0 len PROT_RW F_ANON) mo.
Proof using rc NMAX Abase NLK HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK; @HLIM]).
  intros b G A k mo len HK Hlen Hal Hlb. pose proof HK as (M & Hb & HN & _). pose proof M as (M1 & M2 & _).
  split.
  - cbn [nsafeA0]. unfold mmap_safeA_b.
    pose proof (nsafe_mmap_rw 0 len mo ltac:(lia) (place_declined_b_null _ _ _)) as X. cbn [nsafe] in X.
    change PROT_RW with (PROT_READ + PROT_WRITE). change F_ANON with (MAP_PRIVATE + MAP_ANONYMOUS). exact X.
  - cbn [nslack]. rewrite (mmap_len_lit len) by lia. cbv zeta. split.
    + right. apply robust_le; [exact M2|]. lia.
    + split.
      * change (mmap_fixed_repl (Z_to_bv 64 F_ANON) (Z_to_bv 64 0) (Z_to_bv 64 len) mo) with (fixed_model mo F_ANON 0 len).
        apply robust_le; [exact M2|]. pose proof (nonlazy_fixed_repl_le mo F_ANON 0 len M eq_refl ltac:(lia) ltac:(lia) ltac:(lia)). lia.
      *
        apply robust_le; [exact M2|]. pose proof (nonlazy_fixed_span_repl_le mo F_ANON 0 len M eq_refl ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma NSAFEA_FIXED : forall a len flags mo,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len -> len mod 4096 = 0 -> 0 < a -> a mod 4096 = 0 -> a + len <= ATOP ->
  alloc_top (m_vmmaps mo) = ATOP ->
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  nslack NMAX (NMmap a len PROT_RW flags) mo ->
  nsafeA NMAX (NMmap a len PROT_RW flags) mo.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros a len flags mo Hfl Hlen Hal Ha Haal Hce Htop Hrf Hmc Hsl. split; [| exact Hsl].
  atop_facts.
  assert (Hlen2 : len < 2^47) by lia.
  pose proof (nsafeA0_mmap_fixed_rw a len flags mo) as X. cbv zeta in X. rewrite (mmap_len_lit len) in X by lia.
  change PROT_RW with (PROT_READ + PROT_WRITE). apply X.
  - destruct Hfl as [E | E]; rewrite E; vm_compute; reflexivity.
  - rewrite w_is0_lit by lia. apply Z.eqb_neq. lia.
  - exact Ha.
  - unfold page_size. exact Haal.
  - rewrite Htop. lia.
  - left. split; [exact Hrf | exact Hmc].
Qed.

Lemma nsafeA_fixed : forall b G A k mo a len flags,
  KI b G A k mo -> (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len < 2^41 -> len mod 4096 = 0 ->
  0 < a -> a mod 4096 = 0 -> a + len <= ATOP ->
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  (flags = F_FIXED -> len <= b) ->
  nsafeA NMAX (NMmap a len PROT_RW flags) mo.
Proof using rc NMAX Abase NLK HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK; @HLIM]).
  intros b G A k mo a len flags HK Hfl Hlen Hal Ha Haal Hce Hrf Hmc Hlb. pose proof HK as (M & Hb & HN & _). pose proof M as (M1 & M2 & _ & _ & _ & M6).
  apply NSAFEA_FIXED; auto; try lia.
  cbn [nslack]. rewrite (mmap_len_lit len) by lia. cbv zeta.
  change (mmap_fixed_repl (Z_to_bv 64 flags) (Z_to_bv 64 a) (Z_to_bv 64 len) mo) with (fixed_model mo flags a len).
  atop_facts. destruct Hfl as [-> | ->].
  - specialize (Hlb eq_refl). split; [| split].
    + right. apply robust_le; [exact M2|]. lia.
    + apply robust_le; [exact M2|]. pose proof (nonlazy_fixed_repl_le mo F_FIXED a len M eq_refl ltac:(lia) ltac:(lia) ltac:(lia)). lia.
    + apply robust_le; [exact M2|]. pose proof (nonlazy_fixed_span_repl_le mo F_FIXED a len M eq_refl ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - split; [| split].
    + left. reflexivity.
    + apply robust_le; [exact M2|]. destruct (MOK_recommit mo a len M ltac:(lia) ltac:(lia) ltac:(lia) Haal Hal Hmc) as (_ & X & _). lia.
    + apply robust_le; [exact M2|]. pose proof (nonlazy_fixed_span_repl_lazy_le mo a len M ltac:(lia) ltac:(lia) ltac:(lia) Haal Hal). lia.
Qed.

Lemma nsafeA_munmap : forall mo a len,
  0 < len <= 2^40 -> 0 <= a -> a mod 4096 = 0 -> a + mmap_len len <= ATOP ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true ->
  nsafeA NMAX (NMunmap a len) mo.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros mo a len Hlen Ha Haal Hce Hmh. atop_facts. pose proof (mmap_len_bounds len ltac:(lia)) as ML. split; [| exact I].
  cbn [nsafeA0 nsafe]. unfold munmap_safe_b. rewrite (unsigned_lit a) by lia. unfold page_size. rewrite Haal.
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb].
  rewrite mmap_len_eq by lia.
  rewrite Hmh. destruct (TASK_SIZE <? a + mmap_len len); reflexivity.
Qed.

Lemma page_base_of_aligned : forall y, bv_unsigned (page_base_of y) mod 4096 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros y. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  rewrite Z.mod_mod_divide by (exists 4503599627370496; reflexivity). apply Z_mod_mult.
Qed.

Lemma page_base_of_self : forall p : word, bv_unsigned p mod 4096 = 0 -> page_base_of (bv_unsigned p) = p.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros p Hp. unfold page_base_of, page_size.
  replace (bv_unsigned p / 4096 * 4096) with (bv_unsigned p) by (pose proof (Z.div_mod (bv_unsigned p) 4096 ltac:(lia)); lia).
  apply Z_to_bv_bv_unsigned.
Qed.

Lemma page_base_of_page : forall y, page_base_of (bv_unsigned (page_base_of y)) = page_base_of y.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). intros. apply page_base_of_self. apply page_base_of_aligned.
  Qed.

Lemma fp_ok_mono3 : forall lz lz' (A A' : alw),
  (forall y, page_in_ranges (page_base_of y) lz' = true -> page_in_ranges (page_base_of y) lz = true \/ A' (page_base_of y)) ->
  alw_le A A' ->
  fp_le (fp_ok lz A) (fp_ok lz' A').
Proof using . ltac2:(PinC.pin_clear []).
  intros lz lz' A A' SUB LE b j H k Hk Hb.
  destruct (H k Hk Hb) as [NL | AL].
  - destruct (page_in_ranges (page_base_of (b + Z.of_nat k)) lz') eqn:E; [|left; exact E]. destruct (SUB _ E) as [E'|HA]; [congruence| right; exact HA].
  - right. apply LE, AL.
Qed.

Lemma page_notin_subtract : forall l lo len z,
  ivs_wf l -> 0 <= len -> lo <= z < lo + len -> 0 <= lo -> lo + len <= 2^64 ->
  page_in_ranges (page_base_of z) (maps_subtract l lo (lo + len)) = false.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros l lo len z Hwf Hlen Hz Hlo Hhi.
  destruct (page_in_ranges (page_base_of z) (maps_subtract l lo (lo + len))) eqn:E; [|reflexivity]. exfalso.
  apply page_in_maps_subtract in E as [_ E]; [| exact Hwf| lia].
  pose proof (page_base_of_range z ltac:(lia)). unfold page_size in *. lia.
Qed.

Lemma step_grant : forall b G A k mo len z rsp,
  KI b G A k mo -> 0 < len < 2^41 -> len mod 4096 = 0 -> len <= b ->
  z mod 4096 = 0 -> 0 < z -> z + len <= ATOP ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 len) = true ->
  adec_mmap ATOP len PROT_RW rsp = Some z ->
  let A' := aunion A (range_pages z len ++ range_pages (shad z) (shlen len)) in
  let mo' := grant_model mo z len in
  fstepS (NMmap 0 len PROT_RW F_ANON) rsp (fp_ok (m_vm_lazy mo) A) (fp_ok (m_vm_lazy mo') A')
  /\ alw_le A A'
  /\ KI (b - len) ((z, len) :: G) A' (k + pcost len) mo'.
Proof using rc NMAX Abase NLK. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK]).
  intros b G A k mo len z rsp HK Hlen Hlal Hlb Hzal Hz Hce Hrf Hdec A' mo'. subst mo'.
  pose proof HK as (M & Hb & HN & HAB & HGA & HBU & Hk). atop_facts.
  destruct (MOK_grant mo z len M Hzal Hz ltac:(atop_facts; lia) Hlal ltac:(lia) Hrf) as (M' & NL' & LZ' & _ & _).
  pose proof (adec_mmap_ret _ _ _ Hdec) as RET.
  assert (LE : alw_le A A') by apply aunion_le.
  assert (SH8 : shad (z + len) = shad z + shlen len).
  { unfold shlen. apply shad_plus. replace z with (z / 4096 * 512 * 8); [apply Z_mod_mult|]. pose proof (Z.div_mod z 4096 ltac:(lia)). lia. }
  pose proof (shad_bounds z ltac:(lia)) as SZ0. pose proof (shlen_bounds len ltac:(lia)) as SL.
  assert (SHI : shad z + shlen len <= 2^64).
  { rewrite <- SH8. pose proof (shad_bounds (z + len) ltac:(lia)). lia. }
  split; [| split; [exact LE|]].
  -
    unfold grant_model in LZ' |- *. rewrite LZ'. split; [split|split].
    + apply fp_ok_mono; [auto| exact LE].
    + intros _ _. rewrite RET. rewrite (mmap_len_lit len) by lia. apply rng_fp_ok_union; [lia| lia|].
      intros y Hy. apply in_app_iff. left. apply range_pages_spec; lia.
    + intros _ _ _. rewrite RET. rewrite (mmap_len_lit len) by lia. apply rng_fp_ok_union; [lia| lia|].
      intros y Hy. apply in_app_iff. right. apply range_pages_spec; lia.
    + apply fp_ok_bw.
  -
    split; [exact M'|]. split; [lia|]. split; [lia|]. split; [eapply alw_le_trans; [exact HAB| exact LE]|]. split; [|split].
    + intros g [<-|Hg].
      * cbn [fst snd]. split; [lia|]. split; [lia|]. split; [atop_facts; lia|]. split.
        -- intros y Hy. apply aunion_in. apply in_app_iff. left. apply range_pages_spec; lia.
        -- intros y Hy. rewrite SH8 in Hy. apply aunion_in. apply in_app_iff. right. apply range_pages_spec; lia.
      * apply (GA_le G A A' HGA LE g Hg).
    + eapply abud_mono; [apply abud_union; exact HBU|].
      rewrite length_app, Nat2Z.inj_add.
      pose proof (range_pages_length z len ltac:(lia) ltac:(lia)).
      assert (Z.of_nat (length (range_pages (shad z) (shlen len))) <= len / 32768 + 2).
      { destruct (Z.eq_dec (shlen len) 0) as [E0|NE].
        - rewrite E0. unfold range_pages. rewrite pages_from_length.
          replace ((shad z + 0 - 1) / 4096 - shad z / 4096 + 1) with ((shad z - 1) / 4096 - shad z / 4096 + 1) by (f_equal; f_equal; f_equal; lia).
          pose proof (Z.div_pos len 32768). 
          assert ((shad z - 1) / 4096 <= shad z / 4096) by (apply Z.div_le_mono; lia). lia.
        - pose proof (range_pages_length (shad z) (shlen len) ltac:(lia) ltac:(lia)) as RPL.
          unfold shlen in RPL |- *. rewrite Z.shiftr_div_pow2 in * by lia. change (2^3) with 8 in *.
          rewrite Z.div_div in RPL by lia. change (8 * 4096) with 32768 in RPL. lia. }
      unfold pcost. lia.
    + pose proof (pcost_nonneg len ltac:(lia)). lia.
Qed.

Lemma shad8 : forall a len, a mod 4096 = 0 -> shad (a + len) = shad a + shlen len.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros a len Ha. unfold shlen. apply shad_plus. replace a with (a / 4096 * 512 * 8); [apply Z_mod_mult|].
  pose proof (Z.div_mod a 4096 ltac:(lia)). lia.
Qed.

Lemma step_commit : forall b G A k mo a len rsp,
  KI b G A k mo -> 0 < len < 2^41 -> len mod 4096 = 0 -> len <= b ->
  0 < a -> a mod 4096 = 0 -> a + len <= ATOP -> inAP SB PA a len ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  adec_mmap ATOP len PROT_RW rsp = Some a ->
  let mo' := fixed_model mo F_FIXED a len in
  fstepS (NMmap a len PROT_RW F_FIXED) rsp (fp_ok (m_vm_lazy mo) A) (fp_ok (m_vm_lazy mo') A)
  /\ KI (b - len) G A k mo'.
Proof using rc NMAX SB PA Abase NLK ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @NLK; @ABASE_SH]).
  intros b G A k mo a len rsp HK Hlen Hlal Hlb Ha Haal Hce HAP Hmc Hdec mo'. subst mo'.
  pose proof HK as (M & Hb & HN & HAB & HGA & HBU & Hk). atop_facts. pose proof M as (_ & _ & (_ & _ & Wl & _) & _).
  destruct (MOK_commit mo a len M ltac:(lia) ltac:(lia) ltac:(lia) Hmc) as (M' & NL' & LZ' & _ & _).
  pose proof (adec_mmap_ret _ _ _ Hdec) as RET.
  pose proof (shad8 a len Haal) as SH8.
  pose proof (shad_bounds a ltac:(lia)) as SZ0. pose proof (shlen_bounds len ltac:(lia)) as SL.
  pose proof (shad_bounds (a + len) ltac:(lia)) as SZ1.
  split.
  - rewrite LZ'. split; [split|split].
    + apply fp_ok_mono; [| apply alw_le_refl]. intros p Hp. apply page_in_maps_subtract in Hp as [Hp _]; [exact Hp| exact Wl| lia].
    + intros _ _. rewrite RET. rewrite (mmap_len_lit len) by lia. apply rng_fp_ok; [lia| lia|].
      intros y Hy. left. apply page_notin_subtract; auto; lia.
    + intros _ _ _. rewrite RET. rewrite (mmap_len_lit len) by lia. apply rng_fp_ok; [lia| lia|].
      intros y Hy. right. apply HAB. apply ABASE_SH. rewrite SH8 in SZ1.
      destruct HAP as [(c & Hc & P1 & P2)|[(c & Hc & P1 & P2)|[P1 P2]]].
      * left. exists c. split; [exact Hc|]. pose proof (shad_le_mono (SB + c * K_REGION) a P1). pose proof (shad_le_mono (a + len) (SB + c * K_REGION + UWIN) P2). lia.
      * right; left. exists c. split; [exact Hc|]. pose proof (shad_le_mono (SB + c * K_REGION + K_FREEARR_OFF) a P1). pose proof (shad_le_mono (a + len) (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX) P2). lia.
      * right; right. pose proof (shad_le_mono PA a P1). pose proof (shad_le_mono (a + len) (PA + K_PTRARR_RESERVE) P2). lia.
    + apply fp_ok_bw.
  - split; [exact M'|]. split; [lia|]. split; [lia|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU| exact Hk].
Qed.

Lemma step_recommit : forall b G A k mo a len rsp,
  KI b G A k mo -> 0 < len < 2^41 -> len mod 4096 = 0 ->
  0 < a -> a mod 4096 = 0 -> a + len <= ATOP -> covG G a len ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 len) = true ->
  adec_mmap ATOP len PROT_RW rsp = Some a ->
  let mo' := fixed_model mo F_FIXNORES a len in
  fstepS (NMmap a len PROT_RW F_FIXNORES) rsp (fp_ok (m_vm_lazy mo) A) (fp_ok (m_vm_lazy mo') A)
  /\ KI b G A k mo'.
Proof using rc NMAX Abase NLK. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK]).
  intros b G A k mo a len rsp HK Hlen Hlal Ha Haal Hce HCG Hmc Hdec mo'. subst mo'.
  pose proof HK as (M & Hb & HN & HAB & HGA & HBU & Hk). atop_facts. pose proof M as (_ & _ & (_ & _ & Wl & _) & _).
  destruct (MOK_recommit mo a len M ltac:(lia) ltac:(lia) ltac:(lia) Haal Hlal Hmc) as (M' & NL' & LZ' & _ & _).
  pose proof (adec_mmap_ret _ _ _ Hdec) as RET.
  destruct HCG as (g & Hg & Hg0 & Hg1 & Hg2). destruct (HGA g Hg) as (G1 & G2 & G3 & G4 & G5).
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
  assert (INA : forall y, a <= y < a + len -> A (page_base_of y)).
  { intros y Hy. apply G5. lia. }
  split.
  - rewrite LZ'. split; [split|split].
    + apply fp_ok_mono3; [| apply alw_le_refl]. intros y Hy. rewrite page_in_ranges_app in Hy. apply Bool.orb_true_iff in Hy as [Hy|Hy].
      * right. apply page_in_lazy_interior in Hy; rewrite ?Ua, ?Un in *; try (unfold page_size; lia).
        rewrite <- page_base_of_page. apply INA. unfold page_size in Hy. lia.
      * left. apply page_in_maps_subtract in Hy as [Hy _]; [exact Hy| exact Wl| lia].
    + intros _ _. rewrite RET. rewrite (mmap_len_lit len) by lia. apply rng_fp_ok; [lia| lia|].
      intros y Hy. right. apply INA. exact Hy.
    + intros HNR. exfalso. vm_compute in HNR. discriminate.
    + apply fp_ok_bw.
  - split; [exact M'|]. split; [lia|]. split; [lia|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU| exact Hk].
Qed.

Lemma step_munmap : forall b G A k mo a len rsp,
  KI b G A k mo -> 0 < len <= 2^40 -> 0 <= a -> a + mmap_len len <= ATOP ->
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true ->
  let mo' := munmap_model mo a (mmap_len len) in
  fstepS (NMunmap a len) rsp (fp_ok (m_vm_lazy mo) A) (fp_ok (m_vm_lazy mo') A)
  /\ KI b G A k mo'.
Proof using rc NMAX Abase NLK. ltac2:(PinC.pin_clear [@rc; @NMAX; @Abase; @NLK]).
  intros b G A k mo a len rsp HK Hlen Ha Hce Hmh mo'. subst mo'. pose proof (mmap_len_bounds len ltac:(lia)) as ML.
  pose proof HK as (M & Hb & HN & HAB & HGA & HBU & Hk). atop_facts. pose proof M as (_ & _ & (_ & _ & Wl & _) & _).
  destruct (MOK_munmap mo a (mmap_len len) M ltac:(lia) ltac:(lia) ltac:(lia) Hmh) as (M' & NL' & LZ' & _ & _).
  split.
  - assert (LE : fp_le (fp_ok (m_vm_lazy mo) A) (fp_ok (m_vm_lazy (munmap_model mo a (mmap_len len))) A)).
    { apply fp_ok_mono; [| apply alw_le_refl].
      rewrite LZ'. intros p Hp. apply page_in_maps_subtract in Hp as [Hp _]; [exact Hp| exact Wl| lia]. }
    split; [| exact LE]. cbn [fstepA]. intros b0 j Hb0 _. exact (LE _ _ Hb0).
  - split; [exact M'|]. split; [lia|]. split; [lia|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU| exact Hk].
Qed.

Lemma TS_event : forall {R} n (d : resp -> option Z) (f : Z -> itree node (exc R)) RNG A mo Q,
  acct_ok NMAX RNG A mo -> nsafeA NMAX n mo ->
  (forall rsp mo' evs, nstepA n mo rsp mo' evs ->
     exists z RNG' A', d rsp = Some z /\ fstepS n rsp RNG RNG' /\ alw_le A A' /\ TS NMAX RNG' A' (f z) mo' Q) ->
  TS NMAX RNG A (ebind (enode n d) f) mo Q.
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX]).
  intros R n d f RNG A mo Q HA HS HK. unfold ebind, enode. cbn [bind]. apply TS_unfold_vis.
  split; [exact HA|]. split; [exact HS|].
  intros rsp mo' evs Hst. destruct (HK rsp mo' evs Hst) as (z & RNG' & A' & Hd & HF & HL & HT).
  exists RNG', A'. rewrite Hd. cbn [bind]. split; [exact HF|]. split; [exact HL| exact HT].
Qed.

Lemma gcost_nonneg : forall ga, Forall (fun l => 0 <= l) ga -> 0 <= gcost ga.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]). induction ga as [|l ga IH]; intros H; cbn; [lia|]. apply
  Forall_cons_iff in H as [H1 H2]. pose proof (pcost_nonneg l H1). specialize (IH H2). lia. Qed.

Definition KPOST {R} (RP : list (Z * Z) -> R -> Prop) (Post : R -> Model -> Prop) (G : list (Z * Z)) (KCAP : Z) : postT (exc R) :=
  EQ (fun r RNG' A' mo' => exists G' b' k', RP G' r /\ Post r mo' /\ KI b' G' A' k' mo' /\ k' <= KCAP /\ incl G G' /\ RNG' = fp_ok (m_vm_lazy mo') A').

Lemma KPOST_mono_G : forall {R} RP Post (G G1 : list (Z * Z)) KCAP (r : exc R) RNG A mo,
  incl G G1 -> KPOST RP Post G1 KCAP r RNG A mo -> KPOST (R:=R) RP Post G KCAP r RNG A mo.
Proof using rc Abase NLK. ltac2:(PinC.pin_clear [@rc; @Abase; @NLK]).
  intros R RP Post G G1 KCAP [|r] RNG A mo HI H; cbn in *; [exact I|].
  destruct H as (G' & b' & k' & H1 & H2 & H3 & H4 & H5 & H6). exists G', b', k'. repeat (split; [assumption|]).
  split; [eapply incl_tran; eauto| exact H6].
Qed.

Theorem TS_aembed : forall {R} (t : AM R) (RP : list (Z * Z) -> R -> Prop) Post ga G b A k KCAP mo,
  atotal (aok ATOP) (apost ATOP) t mo Post -> evq SB PA RP ga G b t -> KI b G A k mo ->
  Forall (fun l => 0 <= l) ga -> k + gcost ga <= KCAP -> KCAP <= NMAXZ ->
  TS NMAX (fp_ok (m_vm_lazy mo) A) A (aembed ATOP t) mo (KPOST RP Post G KCAP).
Proof using rc NMAX SB PA Abase NLK HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @NLK; @HLIM;
  @ABASE_SH]).
  intros R t. induction t as [r | e k0 IH]; intros RP Post ga G b A k KCAP mo HT HE HK Hga Hk HKC.
  - rewrite aembed_ret. pose proof (gcost_nonneg ga Hga). apply TS_ret_ok.
    + eapply KI_acct_ok; [exact HK| lia].
    + cbn in HT, HE. exists G, b, k. split; [exact HE|]. split; [exact HT|]. split; [exact HK|]. split; [lia|]. split; [apply incl_refl| reflexivity].
  - cbn [atotal] in HT. destruct HT as [Hok HT]. pose proof (gcost_nonneg ga Hga) as GC0.
    assert (HAT : atop_ok ATOP) by (unfold atop_ok, AsanInv.ACEIL, AsanInv.ATOP_MAX; atop_facts; lia).
    pose proof (asan_node_sound ATOP HAT e mo Hok) as (n & d & En & Hans & _ & _).
    pose proof HK as (M & Hb & HN & HAB & HGA & HBU & Hk0).
    destruct e as [t0|b0|a len prot flags|a len|a l p|w]; cbn [aok] in Hok; try contradiction.
    +
      destruct Hok as (-> & Hlen & Htop & Hc). cbn [aev_node] in En. injection En as <- <-.
      cbn [evq] in HE. destruct HE as (_ & _ & Hlal & HE).
      rewrite aembed_vis. cbn [aev_tree].
      assert (ML : mmap_len len = len) by (apply mmap_len_id; lia).
      destruct HE as [(-> & -> & HE)|[(-> & HAP & Hlb & HE)|(-> & HCG & HE)]].
      *
        rewrite Z.eqb_refl in Hc. destruct Hc as (_ & Hbud & Hgap).
        destruct ga as [|l0 ga']; [destruct HE|]. destruct HE as (<- & Hlb & HE). cbn [gcost] in Hk. apply Forall_cons_iff in Hga as [_ Hga].
        pose proof (pcost_nonneg len ltac:(lia)). pose proof (gcost_nonneg ga' Hga).
        apply TS_event.
        -- eapply KI_acct_ok; [exact HK| lia].
        -- eapply nsafeA_grant; [exact HK| lia| exact Hlal| exact Hlb].
        -- intros rsp mo' evs Hst. destruct (Hans rsp mo' evs Hst) as (_ & z & Hd & Hpost).
           pose proof Hpost as Hpost'. cbn [apost] in Hpost. rewrite Z.eqb_refl in Hpost. rewrite ML in Hpost.
           destruct Hpost as (Z1 & Z2 & Z3 & Z4 & ->).
           destruct (step_grant b G A k mo len z rsp HK ltac:(lia) Hlal Hlb Z1 Z2 Z3 Z4 Hd) as (HF & HL & HK').
           eexists z, _, _. split; [exact Hd|]. split; [exact HF|]. split; [exact HL|].
           eapply TS_EQ_mono.
           ++ eapply (IH z RP Post ga' ((z, len) :: G) (b - len) _ (k + pcost len) KCAP).
              ** apply HT. exact Hpost'.
              ** specialize (HE z). rewrite is_err_small in HE by (unfold TWO64; atop_facts; lia). exact HE.
              ** exact HK'.
              ** exact Hga.
              ** lia.
              ** exact HKC.
           ++ intros x RNG' A'' mo'' _ HP. apply (KPOST_mono_G RP Post G ((z, len) :: G) KCAP (Ok x)); [| exact HP]. intros g Hg. right; exact Hg.
      *
        destruct (Z.eqb_spec a 0) as [->|Hnz]. { destruct Hc as (Hc & _). exfalso. revert Hc. cbv. discriminate. }
        destruct Hc as (_ & Ha & Haal & Hce & Hrf & Hmc & _). rewrite ML in Hce, Hrf, Hmc.
        apply TS_event.
        -- eapply KI_acct_ok; [exact HK| lia].
        -- eapply nsafeA_fixed; [exact HK| left; reflexivity| lia| exact Hlal| exact Ha| exact Haal| exact Hce| exact Hrf| exact Hmc| intros _; exact Hlb].
        -- intros rsp mo' evs Hst. destruct (Hans rsp mo' evs Hst) as (_ & z & Hd & Hpost).
           pose proof Hpost as Hpost'. cbn [apost] in Hpost. replace (a =? 0) with false in Hpost by (symmetry; apply Z.eqb_neq; exact Hnz).
           rewrite ML in Hpost. destruct Hpost as (-> & ->).
           destruct (step_commit b G A k mo a len rsp HK ltac:(lia) Hlal Hlb Ha Haal ltac:(exact Hce) HAP Hmc Hd) as (HF & HK').
           eexists a, _, A. split; [exact Hd|]. split; [exact HF|]. split; [apply alw_le_refl|].
           eapply (IH a RP Post ga G (b - len) A k KCAP).
           ++ apply HT. exact Hpost'.
           ++ specialize (HE a). rewrite is_err_small in HE by (unfold TWO64; atop_facts; lia). exact HE.
           ++ exact HK'.
           ++ exact Hga.
           ++ exact Hk.
           ++ exact HKC.
      *
        destruct (Z.eqb_spec a 0) as [->|Hnz]. { destruct Hc as (Hc & _). exfalso. revert Hc. cbv. discriminate. }
        destruct Hc as (_ & Ha & Haal & Hce & Hrf & Hmc & _). rewrite ML in Hce, Hrf, Hmc.
        apply TS_event.
        -- eapply KI_acct_ok; [exact HK| lia].
        -- eapply nsafeA_fixed; [exact HK| right; reflexivity| lia| exact Hlal| exact Ha| exact Haal| exact Hce| exact Hrf| exact Hmc| intros X; discriminate].
        -- intros rsp mo' evs Hst. destruct (Hans rsp mo' evs Hst) as (_ & z & Hd & Hpost).
           pose proof Hpost as Hpost'. cbn [apost] in Hpost. replace (a =? 0) with false in Hpost by (symmetry; apply Z.eqb_neq; exact Hnz).
           rewrite ML in Hpost. destruct Hpost as (-> & ->).
           destruct (step_recommit b G A k mo a len rsp HK ltac:(lia) Hlal Ha Haal ltac:(exact Hce) HCG Hmc Hd) as (HF & HK').
           eexists a, _, A. split; [exact Hd|]. split; [exact HF|]. split; [apply alw_le_refl|].
           eapply (IH a RP Post ga G b A k KCAP).
           ++ apply HT. exact Hpost'.
           ++ exact (HE a).
           ++ exact HK'.
           ++ exact Hga.
           ++ exact Hk.
           ++ exact HKC.
    +
      (* aok's AMunmap arm carries AMI's seps and entry_ok (linux-process-semantics' maps_subtract munmap,
         ck/ModelSafety_Progress.AsanNodeSem); nothing here reads them *)
      destruct Hok as (Hlen & Ha & Haal & Hce & Hmh & _ & _). cbn [aev_node] in En. injection En as <- <-.
      cbn [evq] in HE.
      rewrite aembed_vis. cbn [aev_tree]. apply TS_event.
      * eapply KI_acct_ok; [exact HK| lia].
      * eapply nsafeA_munmap; eauto.
      * intros rsp mo' evs Hst. destruct (Hans rsp mo' evs Hst) as (_ & z & Hd & Hpost).
        pose proof Hpost as Hpost'. cbn [apost] in Hpost. destruct Hpost as (-> & ->).
        destruct (step_munmap b G A k mo a len rsp HK Hlen Ha Hce Hmh) as (HF & HK').
        eexists 0, _, A. split; [exact Hd|]. split; [exact HF|]. split; [apply alw_le_refl|].
        eapply (IH 0 RP Post ga G b A k KCAP).
        -- apply HT. exact Hpost'.
        -- exact (HE 0).
        -- exact HK'.
        -- exact Hga.
        -- exact Hk.
        -- exact HKC.
Qed.
End Ops.
End CANSEC1.
End PTsafeAlloc.

Module PTsafeOps.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
Import BackingAlgebra.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio AsanCtrl
  AsanCtrlProps SizeHist AsanEmbed AsanProgDeps AsanInv AsanModel.AsanBudget.
Import AsanTotalCore ModelSafety_Progress.AsanNodeSem ModelSafety_Progress.AsanTotal ModelSafety_Progress.AsanFree
  PATot PTProgItems PAAsan PTCostItems.
Import AsanModel.AsanVol.
Import PTCostItems.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto.
Import PTsafeCore PTsafeEv PTsafeAlloc.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Notation atot := (atotal aok apost).

Section CANSEC1. Context {rc : runConstT}.
Definition NLK0 : Z := EAGER0 + VOLCAP + OPB + 2^30.
Lemma NLK0_val : NLK0 = 3791650816. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.

Section OpsM.
Variable NMAX : nat.
Variables SB PA : Z.
Variable Abase : alw.
Local Notation NMAXZ := (Z.of_nat NMAX).
Hypothesis HLIM : NLK0 + NMAXZ * 4096 <= HLIMIT.
Hypothesis ABASE_SH : forall z',
  ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
   \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
   \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> Abase (page_base_of z').
Hypothesis HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.
Hypothesis HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.
Local Notation KI := (PTsafeAlloc.KI Abase NLK0).
Local Notation TSM := (TSM NMAX (St:=APS)).
Local Notation TS := (TS NMAX).

Definition JJ (Y : list (AsanCtrl.aptr * Z)) (v : Z) : preT (St:=APS) :=
  fun RNG A s mo =>
    AI Y s mo /\ aps_atop s = ATOP
    /\ RNG = fp_ok (m_vm_lazy mo) A /\ a_space_beg (aps_m s) = SB /\ a_ptr_array (aps_m s) = PA
    /\ (0 <= v /\ acost (aps_m s) + v <= Q_MAX)
    /\ exists G k, QOK G (aps_m s) /\ alw_le Abase A /\ GA G A /\ abud A k /\ 0 <= k /\ k + v / 1024 <= NMAXZ.

Lemma MOK_of_AMI : forall RESV ch st mo, AMI RESV ATOP ch st mo -> MOK mo.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros RESV ch st mo HM. pose proof (AMI_ivs_wf _ _ _ HM) as W. destruct HM as (M1 & M2 & _ & _ & _ & M6 & _ & _ & M9 & [_ M10] & _).
  split; [exact M1|]. split; [exact M2|]. split; [exact W|]. split; [exact M9| split; [exact M6| exact M10]].
Qed.

Lemma LW_of_AINV : forall st, AINV ATOP [] [] st -> LW (a_space_beg st) (a_ptr_array st) st.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros st HA. pose proof HA as (HC & _ & _ & _ & _ & _ & Hres & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [unfold K_CHUNKS_BLOCK in Hres; lia|]. split; [unfold K_CHUNKS_BLOCK, K_PTRARR_RESERVE in *; lia|].
  intros c Hc. pose proof (HC c Hc) as X. unfold cls_inv in X. cbv zeta in X. unfold cls_lw. lia.
Qed.

Lemma KI_entry : forall Y v RNG A s mo extra,
  JJ Y v RNG A s mo -> 0 <= extra <= 2^30 ->
  exists G k, KI (OPB + extra) G A k mo /\ QOK G (aps_m s) /\ k + v / 1024 <= NMAXZ /\ LW SB PA (aps_m s) /\ next_fresh (aps_m s).
Proof using rc NMAX SB PA Abase. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase]).
  intros Y v RNG A s mo extra HJ Hex. pose proof HJ as (HAI & HAT & _ & HSB' & HPA' & Hv & G & k & HQ & HAB & HGA & HBU & Hk & Hkv).
  pose proof HAI as ((HA & HM) & _). rewrite HAT in HA, HM. exists G, k.
  assert (HL : LW SB PA (aps_m s)) by (rewrite <- HSB', <- HPA'; apply LW_of_AINV; exact HA).
  split; [| split; [exact HQ| split; [exact Hkv| split; [exact HL| destruct HA as (_ & _ & _ & _ & _ & _ & _ & NF & _); exact NF]]]].
  pose proof (AMI_nonlazy_bound _ _ _ HM (CH_wf _ _ _ HA)) as HNB. pose proof (VOL_cost _ _ _ _ (conj HA HM) ltac:(lia)) as HVOL.
  split; [eapply MOK_of_AMI; exact HM|]. split; [rewrite OPB_val; lia|]. split; [rewrite NLK0_val, OPB_val; unfold EAGER0, VOLCAP in *; change (2 ^ 25) with 33554432 in *; change (2 ^ 30) with 1073741824 in *; lia|].
  split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU| exact Hk].
Qed.

Lemma JJ_acct : forall Y v RNG A s mo, JJ Y v RNG A s mo -> acct_ok NMAX RNG A mo.
Proof using rc NMAX SB PA Abase HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @HLIM]).
  intros Y v RNG A s mo HJ. destruct (KI_entry Y v RNG A s mo 0 HJ ltac:(lia)) as (G & k & HK & _ & Hkv & _).
  pose proof HJ as (_ & _ & -> & _ & _ & Hv & _). pose proof (Z.div_pos v 1024).
  eapply KI_acct_ok; [exact HLIM| exact HK| lia].
Qed.

Lemma div_add_le : forall a b m, 0 < m -> a / m + b / m <= (a + b) / m.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros a b m Hm. apply Z.div_le_lower_bound; [lia|].
  pose proof (Z.mul_div_le a m ltac:(lia)). pose proof (Z.mul_div_le b m ltac:(lia)). lia.
Qed.

Lemma pcost_sec : forall n, 64512 < n <= 2^40 -> pcost (sec_map_size n) <= n / 1024.
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros n Hn. pose proof (sec_map_size_bounds n Hn) as SBn. unfold pcost.
  set (s := sec_map_size n) in *.
  pose proof (Z.div_le_mono s (n + 12296) 4096 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_le_mono s (n + 12296) 32768 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod (n + 12296) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 12296) 4096 ltac:(lia)).
  pose proof (Z.div_mod (n + 12296) 32768 ltac:(lia)). pose proof (Z.mod_pos_bound (n + 12296) 32768 ltac:(lia)).
  pose proof (Z.div_mod n 1024 ltac:(lia)). pose proof (Z.mod_pos_bound n 1024 ltac:(lia)).
  lia.
Qed.

Lemma TS_alift : forall {R X} (t : AM R) (s : APS) RNG A mo (Q1 : postT R) (Q : postM (St:=APS) X) (f : R -> X * APS),
  TS RNG A (aembed ATOP t) mo (EQ Q1) ->
  (forall r RNG' A' mo', acct_ok NMAX RNG' A' mo' -> Q1 r RNG' A' mo' -> Q (fst (f r)) RNG' A' (snd (f r)) mo') ->
  TS RNG A (ebind (aembed ATOP t) (fun r => Ret (Ok (f r)))) mo (MQ Q).
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros R X t s RNG A mo Q1 Q f H HQ. eapply TS_ebind; [exact H|].
  intros r RNG' A' mo' HA H1. apply TS_ret_ok; [exact HA|]. cbn. apply HQ; assumption.
Qed.


Lemma HLB_of_HISTOK : forall RESV Y st mo n, INV RESV ATOP [] [] st mo -> Permutation Y (live_pairs st) -> 0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
  forall mb ms, live_budget_list (mkch n mb ms :: live_chunks st).
Proof using rc NMAX. ltac2:(PinC.pin_clear [@rc; @NMAX]).
  intros RESV Y st mo n HI HPY Hn HH mb ms.
  set (dummy := mkch n 70368744177664 (sec_map_size n)).
  assert (Hwf : chunk_wf ATOP dummy).
  { unfold dummy, mkch. destruct (is_primary n) eqn:Hp.
    - cbn. split; [|reflexivity]. split; [lia|]. destruct (Z_lt_dec 64512 n) as [Hlt|]; [rewrite (large_not_primary n Hlt) in Hp; discriminate| lia].
    - cbn. pose proof (not_primary_large n ltac:(lia) Hp). pose proof (sec_map_size_bounds n ltac:(unfold REQMAX in Hn; lia)).
      unfold KHIGH. unfold REQMAX in Hn. atop_facts. repeat split; try lia. }
  apply (live_budget_list_sig dummy). { unfold dummy, mkch. destruct (is_primary n); reflexivity. }
  apply (live_budget_of_HISTOK (ATOP:=ATOP)).
  + constructor; [exact Hwf|]. destruct HI as [HA _]. destruct HA as (_ & HW & _). unfold all_chunks in HW. cbn [app] in HW.
    apply Forall_app in HW as [HWl _]. exact HWl.
  + unfold sizes. cbn [map]. replace (chunk_size dummy) with n by (unfold dummy, mkch; destruct (is_primary n); reflexivity).
    fold (sizes (live_chunks st)). rewrite <- sizes_live_pairs. eapply HISTOK_perm; [|exact HH]. apply perm_skip. apply Permutation_map. exact HPY.
Qed.

Lemma U_malloc : forall Y v n,
  0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
  TSM (fun RNG A s mo => JJ Y v RNG A s mo /\ n + Q_BATCH_BYTES <= v) (amalloc_M n)
      (fun r RNG A s mo => exists q, r = Some q /\ JJ ((q, n) :: Y) (v - n - Q_BATCH_BYTES) RNG A s mo /\ n < 2^63).
Proof using rc NMAX SB PA Abase HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @HLIM; @ABASE_SH]).
  intros Y v n Hn HH. unfold amalloc_M.
  apply TSM_bind_get; [| intros RNG A s mo [HJ _]; eapply JJ_acct; exact HJ].
  intros s0.
  set (pc := if is_primary n then 0 else pcost (sec_map_size n)).
  eapply TSM_bind with (Q1 := fun x RNG A s mo => s = s0 /\ aps_atop s0 = ATOP /\
     Permutation Y (live_pairs (aps_m s0)) /\ a_qloc_bytes (aps_m s0) <= Q_CACHE /\ a_qglob_bytes (aps_m s0) <= Q_MAX
     /\ (n + Q_BATCH_BYTES <= v /\ acost (aps_m s0) + v <= Q_MAX) /\
     exists G' b' k', RPm SB PA G' x /\ malloc_post (RESV:=aps_resv s0) (ATOP:=ATOP) (aps_m s0) n x mo /\ minv (strip mo) /\ m_halted mo = None
                        /\ KI b' G' A k' mo /\ k' + (v - n - Q_BATCH_BYTES) / 1024 <= NMAXZ /\ RNG = fp_ok (m_vm_lazy mo) A).
  -
    intros RNG A s mo (-> & HJ & Hnv). destruct s0 as [st so RESV atp].
    pose proof HJ as (HAI & HAT & -> & HSB' & HPA' & Hv & _). cbn [aps_m] in HSB', HPA'. cbn [aps_atop] in HAT. subst atp. unfold alift. cbn [aps_m aps_resv aps_atop].
    pose proof HAI as (HI & HPY & Hq1 & Hq2 & Hmi & Hh). cbn [aps_m aps_resv aps_atop] in HI, HPY, Hq1, Hq2.
    assert (Hex : 0 <= (if is_primary n then 0 else sec_map_size n) <= 2^30).
    { destruct (is_primary n) eqn:EP; [lia|]. pose proof (not_primary_large n ltac:(lia) EP).
      pose proof (sec_map_size_bounds n ltac:(unfold REQMAX in Hn; lia)). unfold REQMAX in Hn. lia. }
    destruct (KI_entry Y v _ A _ mo _ HJ Hex) as (G & k & HK & HQ & Hkv & HL & HNF). cbn [aps_m] in HK, HQ, HL, HNF.
    assert (PC : 0 <= pc <= n / 1024).
    { subst pc. destruct (is_primary n) eqn:EP; [pose proof (Z.div_pos n 1024); lia|].
      pose proof (not_primary_large n ltac:(lia) EP). unfold REQMAX in Hn.
      pose proof (pcost_sec n ltac:(lia)). pose proof (pcost_nonneg (sec_map_size n) ltac:(pose proof (sec_map_size_bounds n ltac:(lia)); lia)). lia. }
    eapply (TS_alift (amalloc ATOP RESV st n) (mkAPS st so RESV ATOP) _ A mo _ _ (fun r => (r, mkAPS st so RESV ATOP))).
    + eapply (TS_aembed NMAX SB PA Abase NLK0 HLIM ABASE_SH (amalloc ATOP RESV st n) (RPm SB PA)
                (fun r mo' => malloc_post st n r mo' /\ FR mo mo') _ G _ A k (k + pc) mo).
      * apply atotal_FR. apply (amalloc_core st mo n HI Hq1 Hq2 ltac:(unfold REQMAX in Hn; lia)); [eapply HLB_of_HISTOK; eauto| |].
        -- pose proof (W_cost _ _ _ _ HI) as HWC. cbn [aps_m] in Hv, Hnv. unfold AsanModel.AsanVol.WCAP, Q_MAX,
          Q_BATCH_BYTES, REQMAX in *. change (2 ^ 33) with 8589934592. lia.
        -- cbn [aps_m] in Hv, Hnv. eapply vroom_cost; [exact HI| unfold Q_BATCH_BYTES in Hnv; lia].
      * apply evq_amalloc; [exact HL| exact HQ| exact HNF| lia].
      * exact HK.
      * destruct (is_primary n); constructor; [lia| constructor].
      * subst pc. destruct (is_primary n); cbn; lia.
      * pose proof (Z.div_le_mono n v 1024 ltac:(lia) ltac:(unfold Q_BATCH_BYTES in Hnv; lia)). lia.
    + intros r RNG' A' mo' HA HP. cbn [fst snd aps_m aps_atop]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact HPY|]. split; [exact Hq1|]. split; [exact Hq2|]. split; [split; [exact Hnv| exact (proj2 Hv)]|].
      destruct HP as (G' & b' & k' & H1 & [H2 HF] & H3 & H4 & H5 & H6).
      exists G', b', k'. split; [exact H1|]. split; [exact H2|].
      destruct HF as (F1 & _ & _ & F4). split; [apply F1; exact Hmi|]. split; [rewrite F4; exact Hh|].
      split; [exact H3|]. split; [| exact H6].
      pose proof (div_add_le n (v - n) 1024 ltac:(lia)). replace (n + (v - n)) with v in H by lia.
      pose proof (Z.div_le_mono (v - n - Q_BATCH_BYTES) (v - n) 1024 ltac:(lia) ltac:(unfold Q_BATCH_BYTES; lia)). lia.
  -
    intros x. eapply TSM_bind; [apply TSM_upd; intros RNG A s mo [HA _]; exact HA|].
    intros []. apply TSM_ret. intros RNG A s mo (HA & s1 & -> & _ & -> & HAT0 & HP). split; [exact HA|].
    destruct HP as (HPY & Hq1 & Hq2 & Hnv & G' & b' & k' & HRP & HMP & Hmi & Hh & HK & Hkv & ->).
    destruct s0 as [st so RESV atp]. cbn [aps_atop] in HAT0. subst atp. cbn [aps_m] in HMP.
    destruct x as [st' op]. destruct HMP as (ch & Hop & HI2 & Hlive & Hnone & Hsz & Eq1 & Eq2 & Eq3 & Eq4). cbn [fst snd] in *.
    subst op. exists (a_next st). split; [reflexivity|]. split; [| unfold REQMAX in Hn; lia].
    destruct HRP as [HL' HQ']. pose proof HK as (_ & _ & _ & HAB & HGA & HBU & Hk0).
    split; [| split; [reflexivity| split; [reflexivity| split; [exact (proj1 HL')| split; [exact (proj1 (proj2 HL'))| split]]]]].
    2:{ pose proof (acost_malloc st st' n ch Hlive Hnone Hsz Eq1 Eq2) as HC. cbn [aps_m aset_m] in Hnv |- *. unfold Q_BATCH_BYTES in *. lia. }
    +
      unfold AI. cbn [aps_m aset_m aps_so aps_resv aps_atop]. split; [exact HI2|]. split.
      * unfold live_pairs. rewrite Hlive.
        eapply Permutation_trans; [| apply Permutation_map; apply Permutation_sym; apply map_to_list_insert; exact Hnone].
        cbn [map fst snd]. rewrite Hsz. apply perm_skip. exact HPY.
      * rewrite Eq1, Eq2. split; [exact Hq1|]. split; [exact Hq2|]. split; [exact Hmi| exact Hh].
    + exists G', k'. split; [exact HQ'|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU|]. split; [exact Hk0| exact Hkv].
Qed.

Lemma U_free : forall Y v q n,
  TSM (JJ ((q, n) :: Y) v) (afree_M q) (fun _ RNG A s mo => JJ Y v RNG A s mo).
Proof using rc NMAX SB PA Abase HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @HLIM; @ABASE_SH]).
  intros Y v q n. unfold afree_M.
  apply TSM_bind_get; [| intros RNG A s mo HJ; eapply JJ_acct; exact HJ].
  intros s0.
  eapply TSM_bind with (Q1 := fun st' RNG A s mo => s = s0 /\ aps_atop s0 = ATOP /\
     exists G' b' k', RPst SB PA G' st' /\ free_post (RESV:=aps_resv s0) (ATOP:=ATOP) (aps_m s0) q st' mo /\ minv (strip mo) /\ m_halted mo = None
                      /\ KI b' G' A k' mo /\ k' + v / 1024 <= NMAXZ /\ RNG = fp_ok (m_vm_lazy mo) A /\ (0 <= v /\ acost (aps_m s0) + v <= Q_MAX)
                      /\ Permutation ((q, n) :: Y) (live_pairs (aps_m s0))).
  - intros RNG A s mo (-> & HJ). destruct s0 as [st so RESV atp].
    pose proof HJ as (HAI & HAT & -> & HSB' & HPA' & Hv & _). cbn [aps_m] in HSB', HPA'. cbn [aps_atop] in HAT. subst atp. unfold alift. cbn [aps_m aps_resv aps_atop].
    pose proof HAI as (HI & HPY & Hq1 & Hq2 & Hmi & Hh). cbn [aps_m aps_resv aps_atop] in HI, HPY, Hq1, Hq2.
    assert (Hin' : In (q, n) (live_pairs st)) by (eapply Permutation_in; [exact HPY| left; reflexivity]).
    destruct (live_pairs_In _ _ _ Hin') as (ch & Hl & Hsz).
    destruct (KI_entry _ v _ A _ mo 0 HJ ltac:(lia)) as (G & k & HK & HQ & Hkv & HL & HNF). cbn [aps_m] in HK, HQ, HL, HNF.
    eapply (TS_alift (afree st (Some q)) (mkAPS st so RESV ATOP) _ A mo _ _ (fun r => (r, mkAPS st so RESV ATOP))).
    + eapply (TS_aembed NMAX SB PA Abase NLK0 HLIM ABASE_SH (afree st (Some q)) (RPst SB PA)
                (fun st' mo' => free_post (RESV:=RESV) (ATOP:=ATOP) st q st' mo' /\ FR mo mo') [] G (OPB + 0) A k k mo).
      * apply atotal_FR. cbn [aps_m] in Hv.
        assert (HROOM : a_qloc_bytes st + a_qglob_bytes st + chunk_size ch + Q_BATCH_BYTES <= Q_MAX) by (eapply acost_room; [exact HI| exact Hl| lia]).
        assert (HVR : AsanModel.AsanVol.vroom [] [] st) by (eapply vroom_cost; [exact HI| lia]).
        eapply (afree_core (ATOP:=ATOP)); eauto.
      * apply evq_afree; [exact HL| exact HQ].
      * exact HK.
      * constructor.
      * cbn. lia.
      * pose proof (Z.div_pos v 1024). lia.
    + intros r RNG' A' mo' HA HP. cbn [fst snd aps_m aps_atop]. split; [reflexivity|]. split; [reflexivity|].
      destruct HP as (G' & b' & k' & H1 & [H2 HF] & H3 & H4 & H5 & H6).
      exists G', b', k'. split; [exact H1|]. split; [exact H2|].
      destruct HF as (F1 & _ & _ & F4). split; [apply F1; exact Hmi|]. split; [rewrite F4; exact Hh|].
      split; [exact H3|]. split; [lia|]. split; [exact H6|]. split; [exact Hv| exact HPY].
  - intros st'. eapply TSM_post; [apply TSM_upd; intros RNG A s mo [HA _]; exact HA|]. cbv beta.
    intros [] RNG A s mo HA (s1 & -> & _ & -> & HAT0 & HP).
      destruct HP as (G' & b' & k' & [HL' HQ'] & HFP & Hmi & Hh & HK & Hkv & -> & Hv & HPY).
      destruct s0 as [st so RESV atp]. cbn [aps_atop] in HAT0. subst atp. cbn [aps_m aps_resv aps_atop] in HFP, HPY.
      destruct HFP as (HI2 & Hlive & Hnext & Hq1' & Hq2' & HG & HNQ).
      pose proof HK as (_ & _ & _ & HAB & HGA & HBU & Hk0).
      assert (Hin' : In (q, n) (live_pairs st)) by (eapply Permutation_in; [exact HPY| left; reflexivity]).
      destruct (live_pairs_In _ _ _ Hin') as (ch & Hl & Hsz).
      split; [| split; [reflexivity| split; [reflexivity| split; [exact (proj1 HL')| split; [exact (proj1 (proj2 HL'))| split]]]]].
      2:{ pose proof (acost_free st q ch st' Hl Hlive (HG ch Hl) HNQ) as HC. cbn [aps_m aset_m] in Hv |- *. lia. }
      * unfold AI. cbn [aps_m aset_m aps_so aps_resv aps_atop]. split; [exact HI2|]. split.
        -- unfold live_pairs. rewrite Hlive. eapply (Permutation_cons_inv (a := (q, n))).
           eapply Permutation_trans; [exact HPY|]. unfold live_pairs. rewrite <- Hsz.
           change ((q, chunk_size ch) :: map (fun kc => (fst kc, chunk_size (snd kc))) (map_to_list (delete q (a_live st))))
             with (map (fun kc : AsanCtrl.aptr * achunk => (fst kc, chunk_size (snd kc))) ((q, ch) :: map_to_list (delete q (a_live st)))).
           apply Permutation_map. apply Permutation_sym. apply map_to_list_delete. exact Hl.
        -- split; [exact Hq1'|]. split; [exact Hq2'|]. split; [exact Hmi| exact Hh].
      * exists G', k'. split; [exact HQ'|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU|]. split; [exact Hk0| exact Hkv].
Qed.

Lemma U_annot : forall Y v q cap old new,
  In (q, cap) Y -> 0 <= old <= cap -> 0 <= new <= cap -> (old = 0 \/ new = 0) ->
  TSM (JJ Y v) (aannot_M q cap old new) (fun _ RNG A s mo => JJ Y v RNG A s mo).
Proof using rc NMAX SB PA Abase HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @HLIM; @ABASE_SH]).
  intros Y v q cap old new Hin Hold Hnew Hmin. unfold aannot_M.
  apply TSM_bind_get; [| intros RNG A s mo HJ; eapply JJ_acct; exact HJ].
  intros s0.
  eapply TSM_bind with (Q1 := fun st' RNG A s mo => s = s0 /\ aps_atop s0 = ATOP /\
     exists G' b' k', RPst SB PA G' st' /\ (st' = aps_m s0 /\ INV (aps_resv s0) (aps_atop s0) [] [] (aps_m s0) mo) /\ minv (strip mo) /\ m_halted mo = None
                      /\ KI b' G' A k' mo /\ k' + v / 1024 <= NMAXZ /\ RNG = fp_ok (m_vm_lazy mo) A /\ (0 <= v /\ acost (aps_m s0) + v <= Q_MAX)
                      /\ Permutation Y (live_pairs (aps_m s0)) /\ a_qloc_bytes (aps_m s0) <= Q_CACHE /\ a_qglob_bytes (aps_m s0) <= Q_MAX).
  - intros RNG A s mo (-> & HJ). destruct s0 as [st so RESV atp].
    pose proof HJ as (HAI & HAT & -> & HSB' & HPA' & Hv & _). cbn [aps_m] in HSB', HPA'. cbn [aps_atop] in HAT. subst atp. unfold alift. cbn [aps_m aps_resv aps_atop].
    pose proof HAI as (HI & HPY & Hq1 & Hq2 & Hmi & Hh). cbn [aps_m aps_resv aps_atop] in HI, HPY, Hq1, Hq2.
    assert (Hin' : In (q, cap) (live_pairs st)) by (eapply Permutation_in; [exact HPY| exact Hin]).
    destruct (live_pairs_In _ _ _ Hin') as (ch & Hl & Hsz).
    destruct (KI_entry _ v _ A _ mo 0 HJ ltac:(lia)) as (G & k & HK & HQ & Hkv & HL & HNF). cbn [aps_m] in HK, HQ, HL, HNF.
    eapply (TS_alift (aannotate st q cap old new) (mkAPS st so RESV ATOP) _ A mo _ _ (fun r => (r, mkAPS st so RESV ATOP))).
    + eapply (TS_aembed NMAX SB PA Abase NLK0 HLIM ABASE_SH (aannotate st q cap old new) (RPst SB PA)
                (fun st' mo' => (st' = st /\ INV RESV ATOP [] [] st mo') /\ FR mo mo') [] G (OPB + 0) A k k mo).
      * apply atotal_FR. eapply (aannotate_core RESV ATOP); eauto.
      * eapply evq_aannotate; [exact HL| exact HQ| exact Hl| lia].
      * exact HK.
      * constructor.
      * cbn. lia.
      * pose proof (Z.div_pos v 1024). lia.
    + intros r RNG' A' mo' HA HP. cbn [fst snd aps_m aps_atop]. split; [reflexivity|]. split; [reflexivity|].
      destruct HP as (G' & b' & k' & H1 & [H2 HF] & H3 & H4 & H5 & H6).
      exists G', b', k'. split; [exact H1|]. split; [exact H2|].
      destruct HF as (F1 & _ & _ & F4). split; [apply F1; exact Hmi|]. split; [rewrite F4; exact Hh|].
      split; [exact H3|]. split; [lia|]. split; [exact H6|]. split; [exact Hv|]. split; [exact HPY|]. split; [exact Hq1| exact Hq2].
  - intros st'. eapply TSM_post; [apply TSM_upd; intros RNG A s mo [HA _]; exact HA|]. cbv beta.
    intros [] RNG A s mo HA (s1 & -> & _ & -> & HAT0 & HP).
      destruct HP as (G' & b' & k' & [HL' HQ'] & [-> HI2] & Hmi & Hh & HK & Hkv & -> & Hv & HPY & Hq1 & Hq2).
      destruct s0 as [st so RESV atp]. cbn [aps_atop] in HAT0. subst atp. cbn [aps_m aps_resv aps_atop] in HI2, HPY, Hq1, Hq2, HL', HQ'.
      pose proof HK as (_ & _ & _ & HAB & HGA & HBU & Hk0).
      split; [| split; [reflexivity| split; [reflexivity| split; [exact (proj1 HL')| split; [exact (proj1 (proj2 HL'))| split; [exact Hv|]]]]]].
      * unfold AI. cbn [aps_m aset_m aps_so aps_resv aps_atop]. split; [exact HI2|]. split; [exact HPY|].
        split; [exact Hq1|]. split; [exact Hq2|]. split; [exact Hmi| exact Hh].
      * exists G', k'. split; [exact HQ'|]. split; [exact HAB|]. split; [exact HGA|]. split; [exact HBU|]. split; [exact Hk0| exact Hkv].
Qed.


Lemma JJ_perm : forall Y Y' v RNG A s mo, Permutation Y Y' -> JJ Y v RNG A s mo -> JJ Y' v RNG A s mo.
Proof using rc NMAX SB PA Abase. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase]). intros Y Y' v RNG A s mo HP (HAI
  & H). split; [eapply AI_perm; [exact HP| exact HAI]| exact H]. Qed.

Lemma JJ_so : forall Y v RNG A s mo w, JJ Y v RNG A s mo -> JJ Y v RNG A (aset_so w s) mo.
Proof using rc NMAX SB PA Abase. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase]). intros Y v RNG A [st so RESV
  atp] mo w (HAI & H). split; [apply AI_so; exact HAI| exact H]. Qed.

Lemma JJ_credit : forall Y v v' RNG A s mo, 0 <= v' <= v -> JJ Y v RNG A s mo -> JJ Y v' RNG A s mo.
Proof using rc NMAX SB PA Abase. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase]).
  intros Y v v' RNG A s mo Hv (HAI & HAT & HR & HSB' & HPA' & [_ Hvq] & G & k & HQ & HAB & HGA & HBU & Hk & Hkv).
  split; [exact HAI|]. split; [exact HAT|]. split; [exact HR|]. split; [exact HSB'|]. split; [exact HPA'|]. split; [split; lia|].
  exists G, k. pose proof (Z.div_le_mono v' v 1024 ltac:(lia) ltac:(lia)). repeat (split; [assumption|]). lia.
Qed.

Lemma AMI_with_tid : forall RESV atop ch st t mo, AMI RESV atop ch st (with_tid t mo) <-> AMI RESV atop ch st mo.
Proof using rc SB PA HSB HPA. ltac2:(PinC.pin_clear [@rc; @SB; @PA; @HSB; @HPA]). intros. unfold AMI, Pm. cbn. tauto.
  Qed.

Lemma JJ_model : forall Y v RNG A s mo, JJ Y v RNG A s mo -> minvA mo /\ m_halted mo = None.
Proof using rc NMAX SB PA Abase. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase]). intros Y v RNG A s mo (HAI & _).
  exact (AI_model _ _ _ HAI). Qed.

Lemma JJ_io : forall n Y v RNG A s mo rsp mo' evs,
  io_node n -> nstep n mo rsp mo' evs -> JJ Y v RNG A s mo -> JJ Y v RNG A s mo'.
Proof using rc NMAX SB PA Abase HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @Abase; @HSB; @HPA]).
  intros n Y v RNG A s mo rsp mo' evs Hio Hst HJ.
  pose proof HJ as (HAI & HAT & HR & Hrest). pose proof (AI_model _ _ _ HAI) as [HMA Hh].
  destruct (asan_ok_MI2 n mo rsp mo' evs Hst Hio HMA Hh) as [HMA' Hh']. pose proof (proj1 HMA') as Hmi'.
  destruct (nstep_io_shape n mo rsp mo' evs Hio Hst) as [-> | [(f & ->) | (t & ->)]].
  - exact HJ.
  - split; [apply AI_fds; [exact HAI| exact HMA'| exact Hh']|]. split; [exact HAT|]. split; [exact HR| exact Hrest].
  - split; [| split; [exact HAT| split; [exact HR| exact Hrest]]].
    destruct s as [st so RESV atp]. destruct HAI as ([HA HM] & HP & Hq1 & Hq2 & _). unfold AI. cbn [aps_m aps_resv aps_atop] in *.
    split; [split; [exact HA| apply AMI_with_tid; exact HM]|]. split; [exact HP|]. split; [exact Hq1|]. split; [exact Hq2|].
    split; [exact Hmi'| exact Hh'].
Qed.
End OpsM.
End CANSEC1.
End PTsafeOps.

Module PTsafeProg.
Import Stdlib.Strings.String.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import KStep.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe MPaths STree
  Stdio ProgramModel.Harness ProgramModel.Adapter Driver StepB.
Import PTProgItems PATot.
Import MI_Inv LB_Inv LB_Sum SizeHist.
Import PTProgItems.
Import Keeps.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto.
Import PTsafeCore.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Notation M := Monad.M.

Section CANSEC1. Context {rc : runConstT}.
Section Prog.
Context {St : Type}.
Variable NMAX : nat.
Local Notation TSM := (TSM NMAX (St:=St)).
Local Notation preT := (preT (St:=St)).
Local Notation postM := (postM (St:=St)).


Lemma TSM_bind' {X Y} (P : preT) (m : M St X) (f : X -> M St Y) (Q1 : postM X) (Q : postM Y) :
  TSM P m Q1 -> (forall x, TSM (Q1 x) (f x) Q) -> TSM P (mbind m f) Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros Hm Hf. eapply TSM_bind; [exact Hm|]. intros x. eapply
  TSM_pre; [apply Hf|]. intros RNG A s mo [_ H]; exact H. Qed.

Lemma TSM_seq {X Y} (P P1 : preT) (m : M St X) (f : X -> M St Y) (Q : postM Y) :
  TSM P m (fun _ => P1) -> (forall x, TSM P1 (f x) Q) -> TSM P (mbind m f) Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros Hm Hf. eapply TSM_bind'; [exact Hm| exact Hf]. Qed.

Lemma TSM_ret' {X} (x : X) (P : preT) :
  (forall RNG A s mo, P RNG A s mo -> acct_ok NMAX RNG A mo) -> TSM P (mret x) (fun _ => P).
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros HA. apply TSM_ret. intros RNG A s mo Hp. split; [apply
  (HA _ _ _ _ Hp)| exact Hp]. Qed.

Lemma TSM_false {X} (m : M St X) (Q : postM X) : TSM (fun _ _ _ _ => False) m Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros RNG A s mo []. Qed.

Lemma TSM_pointwise {X} (P : preT) (m : M St X) (Q : postM X) :
  (forall RNG0 A0 s0 mo0, P RNG0 A0 s0 mo0 -> TSM (fun RNG A s mo => RNG = RNG0 /\ A = A0 /\ s = s0 /\ mo = mo0) m Q) -> TSM P m Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros H RNG A s mo Hp. apply (H _ _ _ _ Hp). repeat split;
  reflexivity. Qed.

Lemma TSM_pure' {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  (phi -> TSM Pr m Q) -> TSM (fun RNG A s mo => phi /\ Pr RNG A s mo) m Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros H RNG A s mo [Hphi Hp]. apply (H Hphi). exact Hp. Qed.

Lemma TSM_pure_r0 {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  TSM Pr m Q -> TSM (fun RNG A s mo => Pr RNG A s mo /\ phi) m Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros H RNG A s mo [Hp _]. apply H. exact Hp. Qed.
Lemma TSM_pure_r {X} (phi : Prop) (Pr : preT) (m : M St X) (Q : postM X) :
  (phi -> TSM Pr m Q) -> TSM (fun RNG A s mo => Pr RNG A s mo /\ phi) m Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros H RNG A s mo [Hp Hphi]. apply (H Hphi). exact Hp. Qed.

Lemma TSM_if' {X} (b : bool) (Pr : preT) (m1 m2 : M St X) (Q : postM X) :
  (b = true -> TSM Pr m1 Q) -> (b = false -> TSM Pr m2 Q) -> TSM Pr (if b then m1 else m2) Q.
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]). intros H1 H2. destruct b; [apply H1| apply H2]; reflexivity.
  Qed.

Context {P : Type}.
Variable JX : list (P * Z) -> Z -> preT.
Hypothesis JX_acct : forall Y v RNG A s mo, JX Y v RNG A s mo -> acct_ok NMAX RNG A mo.
Hypothesis JX_perm : forall Y Y' v RNG A s mo, Permutation Y Y' -> JX Y v RNG A s mo -> JX Y' v RNG A s mo.
Hypothesis JX_credit : forall Y v v' RNG A s mo, 0 <= v' <= v -> JX Y v RNG A s mo -> JX Y v' RNG A s mo.
Hypothesis JX_nonneg : forall Y v RNG A s mo, JX Y v RNG A s mo -> 0 <= v.
Hypothesis JX_io : forall n Y v RNG A s mo rsp mo' evs, io_node n -> nstep n mo rsp mo' evs -> JX Y v RNG A s mo -> JX Y v RNG A s mo'.
Variable QOV : Z.
Hypothesis HQOV : 0 <= QOV.

Local Notation sizes := (map (@snd P Z)).
Local Notation names := (map (@fst P Z)).

Definition TSJ {X} (Y : list (P * Z)) (v : Z) (m : M St X) : Prop := TSM (JX Y v) m (fun _ => JX Y v).

Lemma TSJ_ret {X} Y v (x : X) : TSJ Y v (mret x).
Proof using St NMAX P JX JX_acct. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct]). apply TSM_ret'. apply JX_acct.
  Qed.

Lemma TSJ_munr {X} Y v : TSJ Y v (munr (A:=X)).
Proof using St NMAX P JX JX_acct. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct]). unfold TSJ. apply TSM_munr.
  apply JX_acct. Qed.

Lemma TSJ_bind {X Y0} Y v (m : M St X) (f : X -> M St Y0) : TSJ Y v m -> (forall x, TSJ Y v (f x)) -> TSJ Y v (mbind m f).
Proof using St NMAX P JX. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX]). intros Hm Hf. unfold TSJ. eapply TSM_seq; [exact
  Hm| exact Hf]. Qed.

Lemma TSJ_if {X} (b : bool) Y v (m1 m2 : M St X) : TSJ Y v m1 -> TSJ Y v m2 -> TSJ Y v (if b then m1 else m2).
Proof using St NMAX P JX. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX]). intros H1 H2. destruct b; assumption. Qed.

Lemma TSJ_msys_io {X} Y v n (dec : resp -> option X) : io_node n -> TSJ Y v (msys n dec).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]).
  intros Hio. unfold TSJ. apply TSM_msys_io; [exact Hio| apply JX_acct|].
  intros RNG A s mo rsp mo' evs x HJ Hst _. eapply JX_io; eauto.
Qed.

Section Stdio.
Variables (get : St -> stdout_st) (set : stdout_st -> St -> St).
Hypothesis JX_so : forall Y v RNG A s mo w, JX Y v RNG A s mo -> JX Y v RNG A (set w s) mo.

Lemma rd_so_ok : forall Y v, TSJ Y v (rd_so get).
Proof using St NMAX P JX JX_acct get. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @get]).
  intros Y v. unfold rd_so, TSJ. eapply TSM_bind'; [apply TSM_get; apply JX_acct|]. intros so.
  apply TSM_ret. intros RNG A s mo [_ H]. split; [eapply JX_acct; exact H| exact H].
Qed.

Lemma upd_so_ok : forall Y v f, TSJ Y v (upd_so get set f).
Proof using St NMAX P JX JX_acct get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @get; @set;
  @JX_so]).
  intros Y v f. unfold upd_so, TSJ. eapply TSM_post; [apply TSM_upd; apply JX_acct|].
  cbv beta. intros [] RNG A s mo _ (s0 & -> & H). apply JX_so. exact H.
Qed.

Lemma stdio_write_loop_ok : forall Y v fuel fd iov, TSJ Y v (stdio_write_loop fuel fd iov).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]).
  intros Y v fuel. induction fuel as [|fuel IH]; intros fd iov; cbn [stdio_write_loop].
  - apply TSJ_munr.
  - eapply TSJ_bind; [apply TSJ_msys_io; exact I|]. intros cnt. apply TSJ_if; [apply TSJ_ret| apply IH].
Qed.

Lemma stdio_write_ok : forall Y v fd buf s, TSJ Y v (stdio_write fd buf s).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros. unfold
  stdio_write. apply TSJ_if; [apply TSJ_munr| apply stdio_write_loop_ok]. Qed.

Lemma stdout_stdio_write_ok : forall Y v s, TSJ Y v (stdout_stdio_write get set s).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]).
  intros. unfold stdout_stdio_write. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  eapply TSJ_bind; [apply stdio_write_ok|]. intros _. apply upd_so_ok.
Qed.

Lemma stdout_writefn_ok : forall Y v s, TSJ Y v (stdout_writefn get set s).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]).
  intros. unfold stdout_writefn. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  eapply TSJ_bind; [| intros _; apply stdout_stdio_write_ok].
  apply TSJ_if; [| apply TSJ_ret].
  eapply TSJ_bind; [apply upd_so_ok|]. intros _.
  eapply TSJ_bind; [apply TSJ_msys_io; exact I|]. intros [e|w]; [apply upd_so_ok| apply TSJ_munr].
Qed.

Lemma stdout_towrite_ok : forall Y v, TSJ Y v (stdout_towrite get set).
Proof using St NMAX P JX JX_acct get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @get; @set;
  @JX_so]). intros. unfold stdout_towrite. apply upd_so_ok. Qed.

Lemma stdout_fwritex_ok : forall Y v s, TSJ Y v (stdout_fwritex get set s).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]).
  intros. unfold stdout_fwritex. eapply TSJ_bind; [apply stdout_towrite_ok|]. intros _.
  eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  apply TSJ_if; [apply stdout_writefn_ok|]. apply TSJ_if; [| apply upd_so_ok].
  eapply TSJ_bind; [apply TSJ_if; [apply stdout_writefn_ok| apply TSJ_ret]|]. intros _. apply upd_so_ok.
Qed.

Lemma out_pieces_ok : forall Y v ps, TSJ Y v (out_pieces get set ps).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]).
  intros Y v ps. induction ps as [|p ps IH]; cbn [out_pieces]; [apply TSJ_ret|].
  eapply TSJ_bind; [apply stdout_fwritex_ok|]. intros _. exact IH.
Qed.

Lemma stdout_vprintf_ok : forall Y v ps, TSJ Y v (stdout_vprintf get set ps).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]). intros. unfold stdout_vprintf. eapply TSJ_bind; [apply stdout_towrite_ok|]. intros _. apply
  out_pieces_ok. Qed.

Lemma stdout_exit_flush_ok : forall Y v, TSJ Y v (stdout_exit_flush get set).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]).
  intros. unfold stdout_exit_flush. eapply TSJ_bind; [apply rd_so_ok|]. intros so.
  apply TSJ_if; [apply stdout_writefn_ok| apply TSJ_ret].
Qed.

Lemma stderr_pieces_ok : forall Y v ps buf, TSJ Y v (stderr_pieces (St:=St) buf ps).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]).
  intros Y v ps. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply TSJ_ret|].
  apply TSJ_if; [| apply IH]. eapply TSJ_bind; [apply stdio_write_ok|]. intros _. apply IH.
Qed.

Lemma stderr_fprintf_ok : forall Y v ps, TSJ Y v (stderr_fprintf (St:=St) ps).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros. unfold
  stderr_fprintf. eapply TSJ_bind; [apply stderr_pieces_ok|]. intros buf. apply stdio_write_ok. Qed.

Lemma stderr_fwrite_ok : forall Y v s, TSJ Y v (stderr_fwrite (St:=St) s).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros. unfold
  stderr_fwrite. apply TSJ_if; [apply stdio_write_ok| apply TSJ_ret]. Qed.

Lemma s_diag_ok : forall Y v d, TSJ Y v (s_diag d).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros Y v d.
  destruct d; cbn [s_diag]; first [apply stderr_fprintf_ok | apply stderr_fwrite_ok]. Qed.

Lemma s_emit_ok : forall Y v z, TSJ Y v (s_emit get set z).
Proof using St NMAX P JX JX_acct JX_io get set JX_so. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io;
  @get; @set; @JX_so]). intros. unfold s_emit. apply stdout_vprintf_ok. Qed.
End Stdio.

Lemma open_ok : forall Y v path, TSJ Y v (msys (NOpen path) dec_open).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros. apply
  TSJ_msys_io. exact I. Qed.

Lemma close_ok : forall Y v fd, TSJ Y v (msys (NClose fd) dec_close).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]). intros. apply
  TSJ_msys_io. exact I. Qed.

Lemma read_ok : forall Y v fd buf cnt, 0 <= cnt < 2^64 ->
  TSM (JX Y v) (msys (NRead fd buf cnt) (dec_read buf cnt))
      (fun a RNG A s mo => JX Y v RNG A s mo /\ match a with RdData bs => zlength bs <= cnt | RdErr _ => True end).
Proof using St NMAX P JX JX_acct JX_io. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_io]).
  intros Y v fd buf cnt Hcnt. apply TSM_msys_io; [exact I| apply JX_acct|].
  intros RNG A s mo rsp mo' evs x HJ Hst Hdec. split; [eapply (JX_io (NRead fd buf cnt)); eauto; exact I|].
  destruct (dec_read_Some buf cnt rsp x ltac:(lia) Hdec) as [ci Hx]. destruct x as [e|bs]; [exact I|].
  unfold zlength. lia.
Qed.

Lemma exit_node_ok : forall Y v c (Q : postM Empty_set), TSM (JX Y v) (msys (NExit c) dec_exit) Q.
Proof using St NMAX P JX JX_acct. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct]).
  intros Y v c Q RNG A s mo HJ. unfold msys, enode.
  apply TS_io; [exact I| eapply JX_acct; exact HJ|].
  intros rsp mo' evs Hst _. cbn [nstep] in Hst. destruct Hst.
Qed.

Lemma TS_tall : forall {X} (t : itree node (exc X)) RNG A mo (Q : postT X) (Pl : X -> Prop),
  TS NMAX RNG A t mo (EQ Q) -> tall Pl t -> TS NMAX RNG A t mo (EQ (fun x RNG A mo => Q x RNG A mo /\ Pl x)).
Proof using NMAX. ltac2:(PinC.pin_clear [@NMAX; @n]).
  intros X t. induction t as [[|x]|n k IH]; intros RNG A mo Q Pl HT HP; cbn in HT, HP |- *.
  - exact HT.
  - destruct HT as [HA HQ]. split; [exact HA|]. split; [exact HQ| exact HP].
  - destruct HT as (HA & HS & HK). split; [exact HA|]. split; [exact HS|].
    intros rsp mo' evs Hst. destruct (HK rsp mo' evs Hst) as (RNG' & A' & HF & HL & HT').
    exists RNG', A'. split; [exact HF|]. split; [exact HL|]. apply IH; [exact HT'| apply HP].
Qed.

Lemma TSM_tall {X} (Pr : preT) (m : M St X) (Q : postM X) (Pl : X * St -> Prop) :
  TSM Pr m Q -> (forall s, tall Pl (m s)) -> TSM Pr m (fun x RNG A s mo => Q x RNG A s mo /\ Pl (x, s)).
Proof using St NMAX. ltac2:(PinC.pin_clear [@St; @NMAX]).
  intros H HP RNG A s mo Hp. unfold MQ.
  eapply TS_mono; [eapply TS_tall; [apply (H _ _ _ _ Hp)| apply HP]|].
  intros [|[x s']] RNG' A' mo' _ HQ; cbn in HQ |- *; [exact I| exact HQ].
Qed.

Section Target.
Variables (malloc : Z -> M St (option P)) (free : P -> M St unit) (emit : Z -> M St unit).

Hypothesis Um : forall Y v n, 0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (malloc n)
      (fun r RNG A s mo => exists q, r = Some q /\ JX ((q, n) :: Y) (v - n - QOV) RNG A s mo /\ n < 2^63).
Hypothesis Uf : forall Y v p n, TSM (JX ((p, n) :: Y) v) (free p) (fun _ => JX Y v).
Hypothesis Uemit : forall Y v z, TSJ Y v (emit z).

Lemma malloc_seq {X} Y v n (k : option P -> M St X) (Q : postM X) :
  0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  (forall q, n < 2^63 -> TSM (JX ((q, n) :: Y) (v - n - QOV)) (k (Some q)) Q) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (mbind (malloc n) k) Q.
Proof using St NMAX P JX QOV malloc Um. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @QOV; @malloc; @Um; @n]).
  intros Hn HH Hk. eapply TSM_bind'; [apply Um; [exact Hn| exact HH]|].
  intros [q|]; cbv beta.
  - apply (TSM_pure _ _ (n < 2^63)); [intros RNG A s mo (q' & _ & _ & Hlt); exact Hlt|]. intros Hlt.
    eapply TSM_pre; [apply Hk; exact Hlt|]. intros RNG A s mo (q' & E & HJ & _). injection E as ->. exact HJ.
  - eapply TSM_pre; [apply TSM_false|]. intros RNG A s mo (q' & E & _). discriminate E.
Qed.

Lemma free_seq {X} Y v p n (k : unit -> M St X) (Q : postM X) :
  TSM (JX Y v) (k tt) Q -> TSM (JX ((p, n) :: Y) v) (mbind (free p) k) Q.
Proof using St NMAX P JX free Uf. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @free; @Uf]). intros Hk. eapply TSM_seq;
  [apply Uf|]. intros []. exact Hk. Qed.

Definition olist (sb : option (P * Z)) : list (P * Z) := match sb with Some b => [b] | None => [] end.

Local Notation fuzz1 := (ProgramModel.Harness.fuzz_one (St:=St)).

Lemma fuzz_one_ok : forall X v data, TSJ X v (fuzz1 data).
Proof using St NMAX P JX JX_acct. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct]). intros X v data. unfold
  ProgramModel.Harness.fuzz_one. apply TSJ_ret. Qed.


Lemma run_calls_ok : forall X n payload rcd v, TSJ X v (run_calls fuzz1 emit n payload rcd).
Proof using St NMAX P JX JX_acct emit Uemit. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @emit; @Uemit; @n]).
  intros X n. induction n as [|n IH]; intros payload rcd v; cbn [run_calls].
  - apply TSJ_ret.
  - apply TSJ_bind; [apply fuzz_one_ok|]. intros rcd'. apply TSJ_bind; [apply Uemit|]. intros _. apply IH.
Qed.

Definition RUN_COST : Z := MAX_INPUT + QOV.

Theorem target_run_ok : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST <= v ->
  TSM (JX X v) (target_run malloc free fuzz1 emit cfg payload) (fun _ => JX X (v - RUN_COST)).
Proof using St NMAX P JX JX_acct JX_credit QOV HQOV malloc free emit Um Uf Uemit. ltac2:(PinC.pin_clear [@St; @NMAX; @P;
  @JX; @JX_acct; @JX_credit; @QOV; @HQOV; @malloc; @free; @emit; @Um; @Uf; @Uemit; @n]).
  intros X cfg payload v HLX Hp Hv. unfold target_run.
  assert (Hpl : 0 <= zlength payload) by (unfold zlength; lia).
  eapply TSM_bind' with (Q1 := fun a RNG A s mo => exists ob w, a = Some (option_map fst ob) /\ v - RUN_COST <= w
                                                /\ JX (olist ob ++ X) w RNG A s mo).
  { apply TSM_if'; intros C.
    - apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists None, v. cbn. split; [reflexivity|]. split; [unfold RUN_COST, MAX_INPUT; lia| exact HJ].
    - apply Z.eqb_neq in C. eapply TSM_pre; [apply (malloc_seq X v (zlength payload))|].
      + unfold REQMAX, MAX_INPUT in *; lia.
      + apply HISTOK_amb0. rewrite length_map. lia.
      + intros p _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists (Some (p, zlength payload)), (v - zlength payload - QOV). cbn.
        split; [reflexivity|]. split; [unfold RUN_COST; lia| exact HJ].
      + intros RNG A s mo HJ. split; [exact HJ| unfold RUN_COST in Hv; lia]. }
  intros a. apply TSM_exI. intros ob. apply TSM_exI. intros w. apply TSM_pure'. intros ->. apply TSM_pure'. intros Hw.
  cbn [option_map].
  eapply TSM_bind'; [apply run_calls_ok|]. intros rcd.
  eapply TSM_seq with (P1 := JX X w).
  { destruct ob as [[p n]|]; cbn [olist app option_map fst]; [apply Uf| apply TSM_ret'; apply JX_acct]. }
  intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. eapply JX_credit; [| exact HJ].
  unfold RUN_COST, MAX_INPUT in *. lia.
Qed.
End Target.

Section Driver.
Variable io_ : IOStyle St.
Variables (malloc : Z -> M St (option P)) (free : P -> M St unit) (read_stage : Z).
Variables (alloc_init : Z -> M St unit) (run : Z -> list Z -> M St Z) (alloc_count : M St Z).

Hypothesis Um : forall Y v n, 0 <= n <= REQMAX -> HISTOK (n :: sizes Y) ->
  TSM (fun RNG A s mo => JX Y v RNG A s mo /\ n + QOV <= v) (malloc n)
      (fun r RNG A s mo => exists q, r = Some q /\ JX ((q, n) :: Y) (v - n - QOV) RNG A s mo /\ n < 2^63).
Hypothesis Uf : forall Y v p n, TSM (JX ((p, n) :: Y) v) (free p) (fun _ => JX Y v).
Hypothesis Udiag : forall Y v d, TSJ Y v (io_diag io_ d).
Hypothesis Uinit : forall Y v bm, TSJ Y v (alloc_init bm).
Hypothesis Ucount : forall Y v, TSJ Y v alloc_count.
Hypothesis Urun : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST <= v ->
  TSM (JX X v) (run cfg payload) (fun _ => JX X (v - RUN_COST)).
Hypothesis Uioexit : forall Y v, TSJ Y v (io_exit io_).

Definition rd_pot (cap : Z) : Z := 2^27 - 2 * cap.
Definition READ_COST : Z := 2^27 + QOV * 11.
Definition MAIN_COST : Z := READ_COST + RUN_COST.

Definition rd_rel (vb : Z) (st : @rd_st P) : preT := fun RNG A s mo =>
  exists v, JX [(rd_buf st, rd_cap st)] v RNG A s mo /\ zlength (rd_content st) <= rd_cap st
            /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ Z.of_nat k /\ vb + rd_pot (rd_cap st) + QOV * (10 - Z.of_nat k) <= v).

Definition QR (vb : Z) (r : @rd_result P) : preT :=
  match r with
  | RdExit => fun RNG A s mo => exists X' v', JX X' v' RNG A s mo
  | RdDone b c => fun RNG A s mo => (exists cap, JX [(b, cap)] vb RNG A s mo) /\ zlength c <= MAX_INPUT
  end.

Lemma read_loop_body_ok : forall fd path vb st, 0 <= vb ->
  TSM (rd_rel vb st) (read_loop_body io_ malloc free read_stage fd path st)
      (fun r => match r with inl st' => rd_rel vb st' | inr res => QR vb res end).
Proof using St NMAX P JX JX_acct JX_perm JX_credit JX_io QOV HQOV io_ malloc free read_stage Um Uf Udiag.
  ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_perm; @JX_credit; @JX_io; @QOV; @HQOV; @io_; @malloc; @free;
  @read_stage; @Um; @Uf; @Udiag; @set]).
  intros fd path vb st Hvb. unfold read_loop_body.
  apply TSM_exI. intros v. apply TSM_pointwise. intros RNG0 A0 s0 mo0 (Ho0 & Hlen & (k & Hk & Hcap & Hpot)).
  pose proof (pow2_le_1024' k Hk) as Hp2. unfold rd_pot in Hpot.
  eapply TSM_bind' with
    (Q1 := fun g => match g with
                    | None => fun RNG A s mo => exists X' v', JX X' v' RNG A s mo
                    | Some st1 => fun RNG A s mo => rd_rel vb st1 RNG A s mo /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                    end).
  { destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Heq|Hne].
    - destruct (Z.leb_spec MAX_INPUT (rd_cap st)) as [Hbig|Hsmall].
      + eapply TSM_seq; [eapply TSM_pre; [apply (Udiag [(rd_buf st, rd_cap st)] v)| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]|].
        intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [(rd_buf st, rd_cap st)], v. exact HJ.
      + assert (Hk9 : (k <= 9)%nat).
        { destruct (Nat.le_gt_cases k 9) as [|Hgt]; [assumption|]. exfalso. assert (k = 10%nat) as -> by lia. unfold MAX_INPUT in Hsmall. cbn in Hcap. lia. }
        assert (Hp9 : 2 ^ Z.of_nat k <= 512) by (change 512 with (2^9); apply Z.pow_le_mono_r; lia).
        eapply TSM_pre; [apply (malloc_seq malloc Um [(rd_buf st, rd_cap st)] v (rd_cap st * 2))|].
        { unfold REQMAX, MAX_INPUT in *; lia. }
        { apply HISTOK_amb0. cbn; lia. }
        2:{ intros ? ? ? ? (-> & -> & -> & ->). split; [exact Ho0| nia]. }
        intros nb _. cbn beta iota.
        eapply TSM_seq.
        { eapply TSM_pre; [apply (Uf [(nb, rd_cap st * 2)] (v - rd_cap st * 2 - QOV) (rd_buf st) (rd_cap st))|]. intros ? ? ? ? Ho. eapply JX_perm; [apply perm_swap| exact Ho]. }
        intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. cbn. unfold rd_rel. cbn.
        split; [| split; [reflexivity| lia]].
        exists (v - rd_cap st * 2 - QOV). splits; auto; try lia.
        exists (S k). split; [lia|]. split; [rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia|]. unfold rd_pot. rewrite Nat2Z.inj_succ. lia.
    - apply TSM_ret. intros ? ? ? ? (-> & -> & -> & ->). split; [eapply JX_acct; exact Ho0|]. unfold rd_rel. splits; auto; try lia.
      exists v. splits; auto; try (unfold rd_pot; lia). exists k. unfold rd_pot. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply TSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H]. }
  apply TSM_pure_r. intros [Hct Hlt]. rewrite Hct.
  apply TSM_pointwise. intros RNG1 A1 s1' mo1 (w & Ho & Hlen' & (k' & Hk' & Hcap' & Hpot')).
  pose proof (pow2_le_1024' k' Hk') as Hp2'.
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 <= want <= want0 /\ want < 2^64). { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); lia. }
  eapply TSM_bind'.
  { eapply TSM_pre; [apply (read_ok [(rd_buf st1, rd_cap st1)] w fd _ want); lia|].
    intros ? ? ? ? (-> & -> & -> & ->). exact Ho. }
  intros [e|bs]; cbn beta iota.
  - apply TSM_pure_r0. eapply TSM_seq; [apply Udiag|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [(rd_buf st1, rd_cap st1)], w. exact HJ.
  - destruct (length bs =? 0)%nat eqn:C.
    + apply TSM_ret. intros RNG A s mo [Ho' _]. split; [eapply JX_acct; exact Ho'|]. cbn. split; [exists (rd_cap st1); eapply JX_credit; [| exact Ho']; unfold rd_pot in Hpot'; nia|].
      unfold MAX_INPUT in *. lia.
    + apply TSM_ret. intros RNG A s mo [Ho' Hbs]. split; [eapply JX_acct; exact Ho'|]. unfold rd_rel. cbn. exists w. rewrite zlength_app', zlength_u8s', ?Hct. splits; auto; [lia| exists k'; auto].
Qed.

Lemma read_all_ok : forall path v, READ_COST <= v ->
  TSM (JX [] v) (read_all io_ malloc free read_stage path) (QR (v - READ_COST)).
Proof using St NMAX P JX JX_acct JX_perm JX_credit JX_io QOV HQOV io_ malloc free read_stage Um Uf Udiag.
  ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_perm; @JX_credit; @JX_io; @QOV; @HQOV; @io_; @malloc; @free;
  @read_stage; @Um; @Uf; @Udiag]).
  intros path v Hv. unfold read_all.
  assert (Hvb : 0 <= v - READ_COST).
  { unfold READ_COST in *. lia. }
  eapply TSM_bind'; [apply open_ok|]. intros [e|fd]; cbn beta iota.
  - eapply TSM_seq; [apply Udiag|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists [], v. exact HJ.
  - eapply TSM_pre; [apply (malloc_seq malloc Um [] v 65536)|].
    { unfold REQMAX; lia. } { apply HISTOK_amb0; cbn; lia. }
    2:{ intros RNG A s mo HJ. split; [exact HJ| unfold READ_COST in Hv; lia]. }
    intros buf _. cbn beta iota.
    eapply TSM_bind'.
    + eapply TSM_pre.
      * apply (TSM_loop _ (rd_rel (v - READ_COST)) (QR (v - READ_COST))).
        -- intros st. eapply TSM_post; [apply read_loop_body_ok; exact Hvb|]. intros [st'|r] RNG A s mo _ H; exact H.
        -- intros st RNG A s mo (w & HJ & _). eapply JX_acct; exact HJ.
      * intros RNG A s mo HJ. unfold rd_rel. cbn. exists (v - 65536 - QOV). split; [exact HJ|]. split; [unfold zlength; cbn; lia|].
        exists 0%nat. split; [lia|]. split; [reflexivity|]. unfold rd_pot, READ_COST. cbn. lia.
    + intros [|buf' c]; cbn beta iota.
      * apply TSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H].
      * apply TSM_pure_r. intros Hlen. apply TSM_exI. intros cap.
        eapply TSM_seq; [apply close_ok|]. intros _. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. cbn. split; [exists cap; exact HJ| exact Hlen].
Qed.

Lemma main_model_ok : forall argv v, MAIN_COST <= v ->
  TSM (JX [] v) (main_model io_ malloc free read_stage alloc_init run alloc_count argv)
      (fun _ RNG A s mo => exists X' v', JX X' v' RNG A s mo).
Proof using St NMAX P JX JX_acct JX_perm JX_credit JX_io QOV HQOV io_ malloc free read_stage alloc_init run alloc_count
  Um Uf Udiag Uinit Ucount Urun. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_perm; @JX_credit; @JX_io;
  @QOV; @HQOV; @io_; @malloc; @free; @read_stage; @alloc_init; @run; @alloc_count; @Um; @Uf; @Udiag; @Uinit; @Ucount;
  @Urun; @n]).
  intros argv v Hv. unfold main_model.
  assert (DONE : forall Y w (z : Z), TSM (JX Y w) (mret z) (fun _ RNG A s mo => exists X' v', JX X' v' RNG A s mo)).
  { intros Y w z. apply TSM_ret. intros RNG A s mo HJ. split; [eapply JX_acct; exact HJ|]. exists Y, w. exact HJ. }
  apply TSM_if'; intros C.
  { eapply TSM_seq; [apply Udiag|]. intros _. apply DONE. }
  eapply TSM_bind'; [apply read_all_ok; unfold MAIN_COST, RUN_COST, MAX_INPUT, READ_COST in *; lia|]. intros [|buf c]; cbn beta iota.
  { apply TSM_ret. intros RNG A s mo H. split; [destruct H as (X' & v' & HJ); eapply JX_acct; exact HJ| exact H]. }
  apply TSM_pure_r. intros Hlen. apply TSM_exI. intros cap.
  apply TSM_if'; intros C1.
  { eapply TSM_seq; [apply Udiag|]. intros _. eapply TSM_seq; [apply Uf|]. intros _. apply DONE. }
  apply TSM_if'; intros C2.
  { eapply TSM_seq; [apply Udiag|]. intros _. eapply TSM_seq; [apply Uf|]. intros _. apply DONE. }
  eapply TSM_seq; [apply Uinit|]. intros _.
  eapply TSM_bind'; [apply (Urun [(buf, cap)]); [cbn; lia| | unfold MAIN_COST in Hv; lia]|].
  { etransitivity; [| exact Hlen]. unfold zlength. rewrite length_skipn. lia. }
  intros status.
  eapply TSM_bind' with (Q1 := fun _ => JX [(buf, cap)] (v - READ_COST - RUN_COST)).
  { destruct (Z.testbit _ 15).
    - eapply TSM_seq; [apply Ucount|]. intros n. apply TSM_ret'. apply JX_acct.
    - apply TSM_ret'. apply JX_acct. }
  intros status'. eapply TSM_seq; [apply Uf|]. intros _. apply DONE.
Qed.

Lemma exit_model_ok : forall code (Q : postM Empty_set),
  TSM (fun RNG A s mo => exists X v, JX X v RNG A s mo) (exit_model io_ code) Q.
Proof using St NMAX P JX JX_acct io_ Uioexit. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @io_; @Uioexit]).
  intros code Q. unfold exit_model. apply TSM_exI. intros X. apply TSM_exI. intros v.
  eapply TSM_seq; [apply Uioexit|]. intros _. apply exit_node_ok.
Qed.

Theorem main_exit_ok : forall argv v (Q : postM Empty_set), MAIN_COST <= v ->
  TSM (JX [] v) (code <- main_model io_ malloc free read_stage alloc_init run alloc_count argv ;; exit_model io_ code) Q.
Proof using St NMAX P JX JX_acct JX_perm JX_credit JX_io QOV HQOV io_ malloc free read_stage alloc_init run alloc_count
  Um Uf Udiag Uinit Ucount Urun Uioexit. ltac2:(PinC.pin_clear [@St; @NMAX; @P; @JX; @JX_acct; @JX_perm; @JX_credit;
  @JX_io; @QOV; @HQOV; @io_; @malloc; @free; @read_stage; @alloc_init; @run; @alloc_count; @Um; @Uf; @Udiag; @Uinit;
  @Ucount; @Urun; @Uioexit]).
  intros argv v Q Hv. eapply TSM_bind'; [apply main_model_ok; exact Hv|]. intros c. apply exit_model_ok.
Qed.
End Driver.
End Prog.
End CANSEC1.
End PTsafeProg.

Module PTsafeMainGen.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
Import BackingAlgebra.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA AsanCtrl AsanCtrlProps SizeHist AsanEmbed AsanProgDeps
  AsanInv.
Import ModelSafety_Progress.AsanTotal PAAsan PTCostItems PTProgItems.
Import Prog.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto.
Import PTsafeCore OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTsafeEv
  PTsafeAlloc PTsafeOps
  PTsafeProg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Import ListNotations.
Import ITree.Exc.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.

Definition VMAX : Z := MAIN_COST Q_BATCH_BYTES.

Lemma VMAX_val : VMAX = 201424896. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma VMAX_room : 0 <= VMAX <= Q_MAX. Proof using . ltac2:(PinC.pin_clear []). rewrite VMAX_val. unfold Q_MAX. lia. Qed.

Section Gen.
  Variable NMAX : nat.
  Variables SB PA : Z.
  Variable A0 : alw.
  Variable K0 : Z.
  Hypothesis HLIM : NLK0 + Z.of_nat NMAX * 4096 <= HLIMIT.
  Hypothesis ABASE_SH : forall z',
    ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
     \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
     \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> A0 (page_base_of z').
  Hypothesis HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.
  Hypothesis HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.
  Hypothesis HK0 : 0 <= K0 /\ K0 + VMAX / 1024 <= Z.of_nat NMAX.
  Hypothesis HA0 : abud A0 K0.

  Definition J : list (AsanCtrl.aptr * Z) -> Z -> preT (St:=APS) := JJ NMAX SB PA A0.

  Lemma J_acct : forall Y v RNG A s mo, J Y v RNG A s mo -> acct_ok NMAX RNG A mo.
  Proof using rc NMAX SB PA A0 HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM]). exact (JJ_acct NMAX SB
    PA A0 HLIM). Qed.
  Lemma J_perm : forall Y Y' v RNG A s mo, Permutation Y Y' -> J Y v RNG A s mo -> J Y' v RNG A s mo.
  Proof using rc NMAX SB PA A0. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0]). exact (JJ_perm NMAX SB PA A0). Qed.
  Lemma J_credit : forall Y v v' RNG A s mo, 0 <= v' <= v -> J Y v RNG A s mo -> J Y v' RNG A s mo.
  Proof using rc NMAX SB PA A0. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0]). exact (JJ_credit NMAX SB PA A0).
    Qed.
  Lemma J_io : forall n Y v RNG A s mo rsp mo' evs, io_node n -> nstep n mo rsp mo' evs -> J Y v RNG A s mo -> J Y v RNG A s mo'.
  Proof using rc NMAX SB PA A0 HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HSB; @HPA]). exact (JJ_io
    NMAX SB PA A0 HSB HPA). Qed.
  Lemma J_so : forall Y v RNG A s mo w, J Y v RNG A s mo -> J Y v RNG A (aset_so w s) mo.
  Proof using rc NMAX SB PA A0. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0]). exact (JJ_so NMAX SB PA A0). Qed.

  Local Notation TSM := (TSM NMAX (St:=APS)).

  Lemma Jm : forall Y v n, 0 <= n <= REQMAX -> HISTOK (n :: map snd Y) ->
    TSM (fun RNG A s mo => J Y v RNG A s mo /\ n + Q_BATCH_BYTES <= v) (amalloc_M n)
        (fun r RNG A s mo => exists q, r = Some q /\ J ((q, n) :: Y) (v - n - Q_BATCH_BYTES) RNG A s mo /\ n < 2^63).
  Proof using rc NMAX SB PA A0 HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM; @ABASE_SH]).
    exact (U_malloc NMAX SB PA A0 HLIM ABASE_SH). Qed.
  Lemma Jf : forall Y v p n, TSM (J ((p, n) :: Y) v) (afree_M p) (fun _ => J Y v).
  Proof using rc NMAX SB PA A0 HLIM ABASE_SH. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM; @ABASE_SH]).
    exact (U_free NMAX SB PA A0 HLIM ABASE_SH). Qed.

  Ltac jx := first [ exact J_acct | exact J_perm | exact J_credit | exact J_io | exact J_so | exact Jm | exact Jf | exact asan_qov0 ].

  Lemma Jemit : forall Y v z, TSJ NMAX J Y v (io_emit (ioA AAllocAsan) z).
  Proof using rc NMAX SB PA A0 HLIM HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM; @HSB; @HPA]).
    intros Y v z. cbn [io_emit ioA io_S]. eapply s_emit_ok; jx. Qed.

  Lemma Jrun : forall X cfg payload v, (length X <= 1)%nat -> zlength payload <= MAX_INPUT -> RUN_COST Q_BATCH_BYTES <= v ->
    TSM (J X v) (runA AAllocAsan cfg payload) (fun _ => J X (v - RUN_COST Q_BATCH_BYTES)).
  Proof using rc NMAX SB PA A0 HLIM ABASE_SH HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM;
    @ABASE_SH; @HSB; @HPA]).
    intros X cfg payload v HX Hp Hv. unfold runA, fuzz_oneA. cbn [amalloc afree AAllocAsan].
    eapply target_run_ok; try jx; first [apply Jemit| exact HX| exact Hp| exact Hv].
  Qed.

  Lemma Jdiag : forall Y v d, TSJ NMAX J Y v (io_diag (ioA AAllocAsan) d).
  Proof using rc NMAX SB PA A0 HLIM HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM; @HSB; @HPA]).
    intros. cbn [io_diag ioA io_S]. eapply s_diag_ok; jx. Qed.
  Lemma Jioexit : forall Y v, TSJ NMAX J Y v (io_exit (ioA AAllocAsan)).
  Proof using rc NMAX SB PA A0 HLIM HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM; @HSB; @HPA]).
    intros. cbn [io_exit ioA io_S]. eapply stdout_exit_flush_ok; jx. Qed.
  Lemma Jinit : forall Y v bm, TSJ NMAX J Y v (alloc_initA AAllocAsan bm).
  Proof using rc NMAX SB PA A0 HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM]). intros. unfold
    alloc_initA, target_alloc_init. eapply TSJ_ret; jx. Qed.
  Lemma Jcount : forall Y v, TSJ NMAX J Y v (alloc_countA AAllocAsan).
  Proof using rc NMAX SB PA A0 HLIM. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM]). intros. unfold
    alloc_countA, target_alloc_count. eapply TSJ_ret; jx. Qed.

  Lemma progA_main_ok : forall rs argv v (Q : postM (St:=APS) Empty_set), MAIN_COST Q_BATCH_BYTES <= v ->
    TSM (J [] v) (progA_main AAllocAsan rs argv) Q.
  Proof using rc NMAX SB PA A0 HLIM ABASE_SH HSB HPA. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @HLIM;
    @ABASE_SH; @HSB; @HPA]).
    intros rs argv v Q Hv. unfold progA_main. cbn [amalloc afree aptr_addr AAllocAsan].
    eapply main_exit_ok; try jx; first [apply Jdiag| apply Jinit| apply Jcount| apply Jrun| apply Jioexit| exact Hv].
  Qed.

  Lemma J_init : forall s0 mo0,
    AI [] s0 mo0 -> aps_atop s0 = ATOP -> a_space_beg (aps_m s0) = SB -> a_ptr_array (aps_m s0) = PA ->
    QOK [] (aps_m s0) -> acost (aps_m s0) <= 0 ->
    J [] VMAX (fp_ok (m_vm_lazy mo0) A0) A0 s0 mo0.
  Proof using rc NMAX SB PA A0 K0 HK0 HA0. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @K0; @HK0; @HA0]).
    intros s0 mo0 HAI HAT ESB EPA HQ HC. pose proof VMAX_room as VR.
    unfold J, JJ. split; [exact HAI|]. split; [exact HAT|]. split; [reflexivity|]. split; [exact ESB|]. split; [exact EPA|].
    split; [split; lia|].
    exists [], K0. split; [exact HQ|]. split; [apply alw_le_refl|]. split; [apply GA_nil|]. split; [exact HA0|]. exact HK0.
  Qed.

  Theorem progA_tsafe_gen : forall rs argv s0 mo0,
    AI [] s0 mo0 -> aps_atop s0 = ATOP -> a_space_beg (aps_m s0) = SB -> a_ptr_array (aps_m s0) = PA ->
    QOK [] (aps_m s0) -> acost (aps_m s0) <= 0 ->
    tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy mo0) A0) A0 (progA_tree AAllocAsan s0 rs argv) mo0.
  Proof using rc NMAX SB PA A0 K0 HLIM ABASE_SH HSB HPA HK0 HA0. ltac2:(PinC.pin_clear [@rc; @NMAX; @SB; @PA; @A0; @K0;
    @HLIM; @ABASE_SH; @HSB; @HPA; @HK0; @HA0]).
    intros rs argv s0 mo0 HAI HAT ESB EPA HQ HC.
    apply (TS_tsafeA NMAX _ _ _ _ (EQ (fun (_ : unit) _ _ _ => True))).
    unfold progA_tree. eapply TS_ebind.
    - exact (progA_main_ok rs argv VMAX (fun _ _ _ _ _ => True) ltac:(unfold VMAX; lia) _ _ _ _ (J_init s0 mo0 HAI HAT ESB EPA HQ HC)).
    - intros [[] s] RNG' A' mo' _ _.
  Qed.
End Gen.

Lemma acost_ainit : forall sb pa, acost (ainit sb pa) = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. apply acost_ainit0. Qed.
End CANSEC1.
End PTsafeMainGen.

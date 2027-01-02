(* SPDX-License-Identifier: MIT *)
(* 4 modules, each named after the file that it was; other files name them SymPlainAnd3More.<module>: SymCall,
   SymTab, SymData, SymPlain. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Cells RegsEquivAnd2More MemAnd3More ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module SymCall.
(* module SymCall (shared walk): a call from a shared walk into another function with a shared walk.
   A shared lemma states its entry pc as [Z_to_bv 64 (a + 0x0)], since each code address in it is base + offset.  A
   caller's walk reaches the callee at [Z_to_bv 64 a], or, after a jalr through a pointer cell (PoisonShadow's call
   of REAL(memset)), at [ret_pc (Z_to_bv 64 a)]; the callee's code hypothesis gives that [a] is even and in range.
   [call_entry CA] turns either form into the lemma's. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineSteps_MStateAndPropExec.MState.
Import StepFAndExecF.StepF.
Import OffsetPairAnd3More.CodeAt.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma evtF_pc0 : forall segs RNG (Q : machine_state -> Prop) R F t fc rv m ro,
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + 0)) fc rv m ro) -> evtF segs RNG Q (MS R F (Z_to_bv 64 t) fc rv m ro).
Proof. intros segs RNG Q R F t fc rv m ro H. rewrite Z.add_0_r in H. exact H. Qed.

Lemma evtF_call_entry : forall segs RNG (Q : machine_state -> Prop) R F t bs fc rv m ro,
  code_at segs t bs ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + 0)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (ret_pc (Z_to_bv 64 t)) fc rv m ro).
Proof.
  intros segs RNG Q R F t bs fc rv m ro C H. destruct C as (C0 & C1 & C2 & _).
  rewrite ret_pc_even by (pose proof (Zle_0_nat (length bs)); lia).
  rewrite Z.add_0_r in H. exact H.
Qed.

Ltac call_entry CA := first [ eapply evtF_call_entry; [exact CA |] | apply evtF_pc0 ].
End SymCall.

Module SymTab.
(* module SymTab (shared walk): a read-only byte table that a shared walk indexes.
   RZSize2Log's count of trailing zeros reads a 64-byte de Bruijn table at the address its code computes with auipc
   ([d_60] of its items, a free parameter); a walk of one build reads the byte from the concrete image by computation.
   The shared walk takes the table's image fact [ro_bytes_b segs d bs = true] (the link proves it by vm_compute, the
   same bytes in both builds) and a range fact for [d]; before a step that fails, [sym_rob] puts in the context the
   cells [ro_cells segs m d [C1 b0; C1 b1; ..]] for the goal's memory, one byte cell each, so that the library's load
   solver reads a literal byte, and [rng R d n].  [unf] unfolds the table's name in the cells (cbv delta [map <name>]):
   one CB cell of the bytes leaves the read byte as [firstn 1 (skipn k <name>)], and the walk's branches on it do not
   compute. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import Cells RegsEquivAnd2More.Image.
Import StepFAndExecF.StepF.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma cells_bytes_map_C1 : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma cells_wf_map_C1 : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I | split; [exact I | exact IH]]. Qed.

Lemma sym_rob_image : forall segs m A bs, mem_inv segs m -> ro_bytes_b segs A bs = true -> 0 <= A ->
  A + Z.of_nat (length bs) <= 2^64 -> ro_cells segs m A (map C1 bs).
Proof.
  intros segs m A bs MI B L H. pose proof (ro_cells_image segs m A bs MI B L H) as C.
  unfold ro_cells, cells_at in *. destruct C as [_ BA]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  split; [apply cells_wf_map_C1 | rewrite cells_bytes_map_C1; exact BA].
Qed.

(** A walk with per-build names adds a literal to a name's value ([add a0, a0, tp] with a0 = 0x10 and tp the
    thread pointer ATP): the stepper writes [Z_to_bv 64 (16 + ATP)], and the load solver, which splits an address as
    [base + literal], does not match it to the cell at [ATP + 0x10].  [zswap] puts the literal last; the steps try
    it when a step fails. *)
Ltac zswap :=
  progress repeat match goal with
  | |- context [Z_to_bv 64 (?c + ?x)] =>
      lazymatch c with Zpos _ => idtac | Zneg _ => idtac end;
      lazymatch x with Zpos _ => fail | Zneg _ => fail | Z0 => fail | _ => idtac end;
      rewrite (Z.add_comm c x)
  end.

Ltac sym_rob d n bs RO unf :=
  lazymatch goal with |- evtF ?segs ?R _ (MS _ _ _ _ _ ?m _) =>
    lazymatch goal with
    | _ : ro_cells segs m d _ |- _ => idtac
    | MI : mem_inv segs m |- _ =>
        let H := fresh "ZROT" in
        assert (H : ro_cells segs m d (map C1 bs))
          by (refine (sym_rob_image segs m d bs MI RO _ _); [lia | change (length bs) with n; lia]);
        unf H
    | _ => idtac
    end;
    lazymatch goal with
    | _ : rng R d (Z.of_nat n) |- _ => idtac
    | _ => let H := fresh "ZRNG" in
           try (assert (H : rng R d (Z.of_nat n)) by
                  (match goal with HR : rng R _ _ |- _ => eapply rng_sub'; [exact HR | lia] end))
    end
  end.
End SymTab.

Module SymData.
(* module SymData (shared walk): read-only data that a shared walk loads.
   A function's items name each address its code computes with auipc as a parameter [d_<offset>]. A walk of one build
   reads a constant there from the concrete image by computation; a shared walk has [d] symbolic, so it takes per
   constant the image fact [ro_bytes_b segs d (cbytes (C8 v)) = true] (the link proves it by vm_compute) and a range
   fact for [d], and before each step [sym_ro] puts in the context what the symbolic load (SymLd, through
   SymStep2.sstep8) reads: the cell [ro_cells segs m d [C8 v]] for the goal's memory [m], when [mem_inv segs m] is a
   hypothesis, and [rng R d 8] from a hypothesis [rng R lo len] that covers it. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import RegsEquivAnd2More.Image.
Import StepFAndExecF.StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sym_ro_c8_of_cb : forall segs m A v,
  ro_cells segs m A [CB (length (cbytes (C8 v))) (cbytes (C8 v))] -> ro_cells segs m A [C8 v].
Proof. intros segs m A v [_ H]. split; [split; exact I | exact H]. Qed.

Lemma sym_ro_c8_image : forall segs m A v, mem_inv segs m ->
  ro_bytes_b segs A (cbytes (C8 v)) = true -> 0 <= A -> A + 8 <= 2^64 -> ro_cells segs m A [C8 v].
Proof.
  intros segs m A v MI B L H. apply sym_ro_c8_of_cb.
  apply ro_cells_image; [exact MI | exact B | exact L | cbn; lia].
Qed.

Ltac sym_ro d v RO :=
  lazymatch goal with |- evtF ?segs ?R _ (MS _ _ _ _ _ ?m _) =>
    lazymatch goal with
    | _ : ro_cells segs m d _ |- _ => idtac
    | MI : mem_inv segs m |- _ =>
        let H := fresh "ZROC" in
        assert (H : ro_cells segs m d [C8 (Z_to_bv 64 v)]) by (apply sym_ro_c8_image; [exact MI | exact RO | lia | lia])
    | _ => idtac
    end;
    lazymatch goal with
    | _ : rng R d 8 |- _ => idtac
    | _ => let H := fresh "ZRNG" in
           try (assert (H : rng R d 8) by
                  (match goal with HR : rng R _ _ |- _ => eapply rng_sub'; [exact HR | lia] end))
    end
  end.
End SymData.

Module SymPlain.
(* module SymPlain: what a walk of a plain or UBSan function needs to step with the shared walks' stepper.
   The shared stepper (SymStep2.sstep8, the fast stepper of SharedWalkSteps.SymFast's module StepH and their hooks)
   proves goals [evtF segs RNG Q ms]: each step also lists the memory accesses it makes, and each must lie in the
   footprint [RNG].  A plain or UBSan contract states [evt segs Q ms], or [impl segs at_node t Q ms] where the function
   makes syscalls.  These builds have no footprint to keep, so their walks take [allF], which holds every access:
   - each access side goal holds by [I] (the hook [acc_allF], for a walk's Local [acc_hint]);
   - [evtF_evt] (module ExecF of StepFAndExecF.v) takes a finished walk back to [evt];
   - [evt_evtF_allF] takes a plain callee's [evt] contract into the walk's form ([pcall] calls one);
   - for syscall trees, [implF] with [atnP at_node] (the plain node condition) and [fstP] (the footprint stays
     [allF]); [implF_impl] and [implF_impl_e] take a walk back to [impl], and [impl_implF] and [impl_implF_e] a
     callee's [impl] contract into the walk's form; [impl_implF_eq_e] also states the footprint [allF] at the
     callee's leaves, so that the walk goes on over [allF] after the call ([picallk] calls one);
   - [implA_impl] and [implA_impl_e] take an ASan walk of the same code whose tree makes syscalls ([implF] over
     NodesA's [at_nodeA] and [fstepA]), at [allF], to the plain contract over [Nodes.at_node], when no node of the
     tree is an mmap ([nomap]; [nomap_enode] for one node).
   A walk file keeps its hooks Local, as the ASan walks do; the lines a plain walk with calls and stores uses:
     Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ apply rng_allF; lia | assumption ].
     Local Ltac StepF.solve_rng ::= first [ apply rng_allF; lia | solve_rng_sym ].
     Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
     Local Ltac acc_hint ::= acc_allF.
   with the section's [zstep], [StepF.step] and [StrwF.cur_mem_addr] lines over [ZCA] and [ZOK] as in the ASan
   walks.  An [evt] contract enters the walk by [apply (evtF_evt segs allF)] and leaves it by [evtF_done]. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MemAnd3More.Exec ITree.
Import StepFAndExecF.ExecF ITreeA StepFAndExecF.StepF.
Import ListNotations.
Import ITree.Exc.

(** The footprint of every access. *)
Definition allF : footprint := fun _ _ => True.

Lemma rng_allF : forall lo len, (0 <= lo)%Z -> (lo + len <= 2 ^ 64)%Z -> rng allF lo len.
Proof. intros lo len H1 H2. split; [exact H1|]. split; [exact H2|]. intros b j _ _. exact I. Qed.

(** A plain step is a step whose accesses lie in [allF]: the accesses come from [step_accesses], whose result
    without them is [step] ([RiscvSemantics.drop_step_accesses]). *)
Lemma mstep_mstepF_allF : forall segs ms ms', mstep segs ms ms' -> mstepF segs allF ms ms'.
Proof.
  intros segs ms ms' [Hs Hst]. split; [exact Hs|].
  rewrite <- RiscvSemantics.drop_step_accesses in Hst.
  destruct (RiscvSemantics.step_accesses segs ms) as [[v accs]| |]; cbn in Hst; try discriminate.
  injection Hst as <-. exists accs. split; [reflexivity|]. apply Forall_forall. intros a _. exact I.
Qed.

Lemma msteps_mstepsF_allF : forall segs ms ms', msteps segs ms ms' -> mstepsF segs allF ms ms'.
Proof.
  intros segs ms ms' H. induction H as [ms|ms ms1 ms2 H1 _ IH].
  - apply mstepsF_refl.
  - eapply mstepsF_cons; [apply mstep_mstepF_allF; exact H1|exact IH].
Qed.

Lemma evt_evtF_allF : forall segs (Q : machine_state -> Prop) ms, evt segs Q ms -> evtF segs allF Q ms.
Proof. intros segs Q ms (ms' & H & HQ). exists ms'. split; [apply msteps_mstepsF_allF; exact H|exact HQ]. Qed.

(** Syscall trees.  The plain node condition, with the footprint argument ignored, and a footprint that stays
    [allF] across each syscall. *)
Definition atnP {node : Type} (atn : node -> machine_state -> Prop) : node -> footprint -> machine_state -> Prop :=
  fun n _ ms => atn n ms.
Definition fstP {node : Type} : node -> resp -> footprint -> footprint -> Prop := fun _ _ _ R' => R' = allF.

Lemma implF_impl : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  implF segs (atnP atn) fstP allF t (fun r _ ms' => Q r ms') ms -> impl segs atn t Q ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - eapply evtF_evt. exact H.
  - eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. apply IH. apply (Hk rsp allF). reflexivity.
Qed.

Lemma impl_implF : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  impl segs atn t Q ms -> implF segs (atnP atn) fstP allF t (fun r _ ms' => Q r ms') ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - apply evt_evtF_allF. exact H.
  - apply evt_evtF_allF in H. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' E. unfold fstP in E. subst RNG'. apply IH. apply Hk.
Qed.

(** The same for the trees with an exception result ([epost] and [epostF]), as the start-up contracts state. *)
Lemma implF_impl_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  implF segs (atnP atn) fstP allF t (epostF (fun a _ ms' => Q a ms')) ms -> impl segs atn t (epost Q) ms.
Proof.
  intros node segs atn A t Q ms H. apply implF_impl. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' HQ; exact HQ.
Qed.

Lemma impl_implF_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  impl segs atn t (epost Q) ms -> implF segs (atnP atn) fstP allF t (epostF (fun a _ ms' => Q a ms')) ms.
Proof.
  intros node segs atn A t Q ms H. apply impl_implF in H. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' HQ; exact HQ.
Qed.

(** A callee's [impl] contract whose leaves also state the footprint ([RNG' = allF]), so that the walk goes on
    over [allF] after the call ([picallk]; SysStepF's [ipost] substitutes it). *)
Lemma impl_implF_eq : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  impl segs atn t Q ms -> implF segs (atnP atn) fstP allF t (fun r R' ms' => R' = allF /\ Q r ms') ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - apply evt_evtF_allF. eapply evt_mono; [exact H|]. intros ms' HQ. split; [reflexivity|exact HQ].
  - apply evt_evtF_allF in H. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' E. unfold fstP in E. subst RNG'. apply IH. apply Hk.
Qed.

Lemma impl_implF_eq_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  impl segs atn t (epost Q) ms -> implF segs (atnP atn) fstP allF t (epostF (fun a R' ms' => R' = allF /\ Q a ms')) ms.
Proof.
  intros node segs atn A t Q ms H. apply impl_implF_eq in H. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' [E HQ]; [exact I|]. split; [exact E|exact HQ].
Qed.

(** An ASan walk whose tree makes syscalls ([implF] over LibA's [at_nodeA] and [fstepA]) gives the plain
    contract over [at_node] when no node of its tree is an mmap: for every other node [at_nodeA] holds [at_node]
    ([NodesA.at_nodeA_at_node]) and [fstepA] keeps the footprint as it is. *)
Definition nomap_node (n : Nodes.node) : Prop := match n with Nodes.NMmap _ _ _ _ => False | _ => True end.

Fixpoint nomap {R} (t : itree Nodes.node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => nomap_node n /\ forall rsp, nomap (k rsp)
  end.

Lemma fstepA_keep : forall n rsp R, nomap_node n -> NodesAAndSysStepF.NodesA.fstepA n rsp R R.
Proof.
  intros n rsp R H. destruct n; cbn in H |- *; try destruct H;
    first [ reflexivity | intros b j Hb _; exact Hb | exact (fp_le_refl R) ].
Qed.

Lemma implA_impl : forall segs {R} (t : itree Nodes.node R) RNG (Q : R -> footprint -> machine_state -> Prop) ms,
  nomap t ->
  implF segs (NodesAAndSysStepF.NodesA.at_nodeA segs) NodesAAndSysStepF.NodesA.fstepA RNG t Q ms ->
  impl segs (Nodes.at_node segs) t (fun r ms' => exists R', Q r R' ms') ms.
Proof.
  intros segs R t; induction t as [r|n k IH]; intros RNG Q ms NM H; cbn [implF impl nomap] in *.
  - eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms' HQ. exists RNG. exact HQ.
  - destruct NM as [Nn NMk]. eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split.
    + exact (NodesAAndSysStepF.NodesA.at_nodeA_at_node segs n RNG ms1 Nn Hat).
    + intros rsp. eapply IH; [exact (NMk rsp)|]. apply Hk. apply fstepA_keep. exact Nn.
Qed.

Lemma implA_impl_e : forall segs {A} (t : itree Nodes.node (exc A)) RNG
    (Q : A -> footprint -> machine_state -> Prop) ms,
  nomap t ->
  implF segs (NodesAAndSysStepF.NodesA.at_nodeA segs) NodesAAndSysStepF.NodesA.fstepA RNG t (epostF Q) ms ->
  impl segs (Nodes.at_node segs) t (epost (fun a ms' => exists R', Q a R' ms')) ms.
Proof.
  intros segs A t RNG Q ms NM H. eapply impl_mono; [exact (implA_impl segs t RNG (epostF Q) ms NM H)|].
  intros [|a] ms' [R' HQ]; [exact I|]. exists R'. exact HQ.
Qed.

Lemma nomap_enode : forall {A} n (pl : resp -> option A), nomap_node n -> nomap (enode n pl).
Proof. intros A n pl H. split; [exact H|]. intros rsp. cbn. destruct (pl rsp); exact I. Qed.

(** Hooks and calls for a walk over [allF].  [acc_allF] closes an access side goal (a walk's
    [Local Ltac acc_hint ::= acc_allF.]); [pcall SPEC] calls a callee whose contract states [evt], as StepF's
    [call] does for an [evtF] contract. *)
Ltac acc_allF := lazymatch goal with |- acc_in allF _ => exact I end.

Tactic Notation "pcall" uconstr(SPEC) :=
  lazymatch goal with
  | |- evtF ?segs allF _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ apply evt_evtF_allF; eapply SPEC | post_call segs m ]
  end.

(** [picallk SPEC] calls a callee whose contract states [impl] over an [epost] tree, as SysStepF's [icallk] does
    for an [implF] contract; the walk's goal is [implF] over [atnP] and [fstP]. *)
Tactic Notation "picallk" uconstr(SPEC) :=
  (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
  eapply NodesAAndSysStepF.SysStepF.implF_epost_evtF; [ apply impl_implF_eq_e; eapply SPEC | ].
End SymPlain.

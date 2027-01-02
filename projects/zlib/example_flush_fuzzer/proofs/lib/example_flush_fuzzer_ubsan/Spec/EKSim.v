(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2027-01: 29 lemmas that no proof uses are taken out; comments are brought up to date. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Prelim Monad MSafe Sim MPaths.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Malloc KInv KStep PState KLink KEv JLedger Relim StepB EquivK_iface EKPlace.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Local Notation MP := (Monad.M PState).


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


Section EvPaths.
Context {stp : node -> Model -> resp -> Model -> list event -> Prop}.
Context (atop : Z).

Definition mval (a : mmap_ans) : Z := match a with MmErr e => neg_errno e | MmOk x => x end.

Definition fval (addr : Z) (x : fixed_ans) : Z := match x with FxKept e => neg_errno e | FxDone => addr | FxLost e => neg_errno e end.

Definition rval (x : range_ans) : Z := match x with RgErr e => neg_errno e | RgDone _ => 0 end.

End EvPaths.

Definition XMC (h : VmMaps) (BE RE : list (word * word)) : Prop :=
  let b0 := bv_unsigned (vm_start_brk h) in
  Permutation (vm_maps h) (BE ++ RE)
  /\ (forall e, In e BE -> b0 <= elo e /\ ehi e <= bv_unsigned (vm_brk h))
  /\ (forall e, In e RE -> slab_entry e)
  /\ bv_unsigned (vm_brk h) <= b0 + live_bytes BE + PGSZ
  /\ 0 < b0 /\ b0 + CORR <= 2^40.

Definition GB40 (L : mled) : Prop :=
  forall b l, (In (b, l) (ld_groups L) \/ exists k, In (b, l, k) (ld_metas L)) -> 2^40 <= b.

Definition KR (J : jled) (sG : PState) (moG : Model) (sC : PState) (moC : Model) : Prop :=
  KL (projG J) (ps_brk sG) moG /\ KL (projC J) (ps_brk sC) moC
  /\ vm_live_bytes (m_vmmaps moG) = vm_live_bytes (m_vmmaps moC)
  /\ vm_live_bytes (m_vmmaps moG) <= LBND
  /\ LBND + PGSZ <= vm_limit (m_vmmaps moC)
  /\ (exists BE RE, XMC (m_vmmaps moC) BE RE)
  /\ m_fds moG = m_fds moC /\ m_fs moG = m_fs moC
  /\ GB40 (projC J).

Definition ev_post (J : jled) (eG eC : ev) (sG0 sC0 : PState) (zG zC : Z) : rel PState PState :=
  fun sG moG sC moC =>
    jans_ok J eG eC zG zC = true /\ KR (jevent_post J eG eC zG zC) sG moG sC moC
    /\ ps_m sG = ps_m sG0 /\ ps_fa sG = ps_fa sG0 /\ ps_so sG = ps_so sG0
    /\ ps_m sC = ps_m sC0 /\ ps_fa sC = ps_fa sC0 /\ ps_so sC = ps_so sC0.

Definition KRJ (J : jled) : rel PState PState := fun sG moG sC moC => KR J sG moG sC moC.


Definition embed_post {R1 R2} (J : jled) (tG : stree ev Z R1) (tC : stree ev Z R2) (Post : jled -> R1 -> R2 -> Prop)
  (sG0 sC0 : PState) : R1 -> R2 -> rel PState PState :=
  fun rG rC sG moG sC moC =>
    exists J', jcpath J tG tC J' rG rC /\ Post J' rG rC /\ KR J' sG moG sC moC
    /\ ps_m sG = ps_m sG0 /\ ps_fa sG = ps_fa sG0 /\ ps_so sG = ps_so sG0
    /\ ps_m sC = ps_m sC0 /\ ps_fa sC = ps_fa sC0 /\ ps_so sC = ps_so sC0.

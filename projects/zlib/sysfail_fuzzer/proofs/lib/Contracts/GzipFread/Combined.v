(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZHooksS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require EntryCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Ports Sink Slot Remember.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Local Open Scope Z_scope.

Module A := ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Import Site.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition domain := A.actxA -> DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj ->
  heap -> GzStateS.gzst -> Z -> Z -> Prop.
Variable cases : domain.
Definition native := EntryCombined.callee_when resv cases.

#[local] Abbreviation caller := (@entry A.actxA).

Ltac statement_at t :=
  let args := arguments_of t in at_arguments native args.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof.
  let ty := statement_at t in
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms =>
        exact (k (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out))
    end).
Defined.

Definition initial (t : caller) : machine_state.
Proof.
  let ty := statement_at t in
  split_statement ty ltac:(fun _ last => lazymatch last with | ?impl ?k ?ms => exact ms end).
Defined.

Definition run (t : caller) (p : program) (Q : @response result -> Prop) :=
  implMDA (range t) (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0
    (p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL (stream t))) (world t)) (process t)
    (fun v st rng ms => Q (v, st, rng, ms)) (initial t).

Definition client (t : caller) :=
  A.aclientA AInstanceFSAU.AI_SA (A.arm_ctxA (arm t) (base t)) (A.winArmSAU (arm t) (base t)).
Definition abi : Hooked.layout request program.
Proof.
  refine {| Hooked.context := caller; Hooked.response := @response result;
    Hooked.argument := fun t => read (stream t) (width t) (number t);
    Hooked.memory := memory; Hooked.scratch := fun t => Preserve.footprint (client t) (fun _ => False);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K. unfold run, implMDA in *. eapply implF_epost_mono; [exact Run|].
    intros [v st] rng ms. exact (K (v,st,rng,ms)).
  - intros t [[[[[[value bytes] g] d] st] rng] ms] H.
    hnf in H. cbn [fst snd] in H. Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client _.
    match goal with K : A.presFA _ _ _ _ _ |- _ => exact (proj1 (K a Range Client)) end.
Defined.

Definition safe (t : caller) := width t * number t < 2^64 -> overflowed t = false.

Lemma checked (t : caller) : pre t -> safe t.
Proof.
  unfold pre, safe. intros H.
  repeat match type of H with
  | (if overflowed t then _ else _) /\ _ => destruct H as [H _]
  | _ /\ _ => destruct H as [_ H]
  end.
  destruct (overflowed t); [destruct H as [W N]; rewrite W,N; cbv; discriminate|reflexivity].
Qed.

Definition image : layout.
Proof.
  refine (Sink.bind observe (Remember.carry abi safe) DAUSImg.psegsAUS
    (fun _ => AddrAUS.d_sc_io) (fun _ => 32769)
    (fun _ => Resource.own (Sink.room DAUSImg.psegsAUS AddrAUS.d_sc_io 32769))
    (fun out => fst (fst (fst (fst out)))) _ (fun _ _ h => h) _).
  - intro t. change (Hooked.valid (Remember.carry abi safe) t) with (pre t).
    cbv beta iota zeta delta [pre A.MemInvAc A.sbufs_cellsA].
    Slot.owned DAUSImg.psegsAUS constr:(AddrAUS.d_sc_io) (memory t).
  - intros t [[[[[[value bytes] g] d] st] rng] ms] [Ok H].
    hnf in H. cbn [fst snd] in H. Operation.expose_memory H ms.
    lazymatch goal with |- holds _ ?m => change (holds (Sink.published DAUSImg.psegsAUS AddrAUS.d_sc_io 32769
      (observe (read (stream t) (width t) (number t)) (value, bytes, g))) m) end.
    unfold observe. cbn [fst snd Spec.width Spec.count].
    destruct (width t * number t <? 2^64) eqn:Size; [|exact I].
    destruct (0 <? value) eqn:Positive; [|exact I].
    apply Z.ltb_lt in Size, Positive. apply Sink.clip.
    exact (proj2 (proj2 (proj2 (H (Ok Size) Positive)))).
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  apply (Remember.lift abi safe model t (checked t Valid)).
  change (run t (model (read (stream t) (width t) (number t))) (post t)).
  specialize_at Run t Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until fc.
  pose (t := @here A.actxA F FB R d s m c sv idx e g p overflow size items a4 a5 a6 a7
    rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc).
  pack_premises ltac:(fun facts => exact (Remember.lower abi safe model t (Ports.lower _ _ H t facts))).
Qed.
End Adapter.

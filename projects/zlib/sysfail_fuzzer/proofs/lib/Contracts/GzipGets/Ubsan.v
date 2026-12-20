(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzgets_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Ports Sink Slot Channel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Local Open Scope Z_scope.

Module A := ArmStmtSU.
Section Adapter.
Context {rc : runConstT}.
Definition native := @gzgets_sitePSU.gzgets_sitePSU_stmt rc.
Definition state := DState.dstate bptr DslZlibS.zt DslZlibS.zobj.
Record entry := here {
  lib : heap -> state -> list Z -> list block -> list block -> Prop;
  handle_ptr : option DslZlibS.zobj -> Z -> Prop;
  arm : A.actxSU; world : state; process : PState; memory : heap; cells : VmCells.vmc;
  index : N; number : Z; stream : GzStateS.gzst; size : Z; buffer : list byte;
  ra : word; t0 : word; t1 : word; t2 : word; s0 : word; s1 : word;
  a3 : word; a4 : word; a5 : word; a6 : word; a7 : word;
  s2 : word; s3 : word; s4 : word; s5 : word; s6 : word; s7 : word;
  s8 : word; s9 : word; s10 : word; s11 : word;
  t3 : word; t4 : word; t5 : word; t6 : word;
  floats : bvmap 5 word; control : bv 32; fuel : nat; skip : nat
}.

Ltac site_at t k :=
  let ty := at_arguments native (lib t,handle_ptr t) in
  split_statement ty ltac:(fun laws body =>
    let args := constr:((arm t,world t,process t,memory t,cells t,index t,number t,stream t,size t,buffer t,
      ra t,t0 t,t1 t,t2 t,s0 t,s1 t,a3 t,a4 t,a5 t,a6 t,a7 t,s2 t,s3 t,s4 t,s5 t,s6 t,s7 t,
      s8 t,s9 t,s10 t,s11 t,t3 t,t4 t,t5 t,t6 t,floats t,control t)) in
    let site := at_arguments body args in let site := eval cbv zeta in site in
    split_statement site ltac:(fun valid tail =>
      let ending := at_arguments tail (fuel t,skip t) in
      split_statement ending ltac:(fun enough last => k laws valid enough last))).

Definition pre (t : entry) : Prop.
Proof. site_at t ltac:(fun laws valid enough _ => exact (laws /\ valid /\ enough)). Defined.
Definition post (t : entry) (out : @response result) : Prop.
Proof.
  site_at t ltac:(fun _ _ _ last =>
    lazymatch last with
    | ?impl ?k ?ms => exact (k (fst (fst out)) (snd (fst out)) (snd out))
    end).
Defined.
Definition initial (t : entry) : machine_state.
Proof. site_at t ltac:(fun _ _ _ last => lazymatch last with | ?impl ?k ?ms => exact ms end). Defined.

Definition run (t : entry) (p : program) (Q : @response result -> Prop) :=
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (p (fuel t) (skip t)) (world t)) (process t)
    (fun v st ms => Q (v, st, ms)) (initial t).

Definition client t := A.pclientSU (arm t) (A.winArmSU (arm t)).
Definition abi : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result;
    Hooked.argument := fun t => read (stream t) (size t);
    Hooked.memory := memory; Hooked.scratch := fun t => Preserve.footprint (client t) (fun _ => False);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K. unfold run in *.
    eapply implM_mono; [exact Run|]. intros v st ms. exact (K (v,st,ms)).
  - intros t [[[[out g] d] st] ms] H.
    hnf in H. cbn [fst snd] in H. Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client _.
    match goal with K : A.presSU _ _ _ _ |- _ => exact (proj1 (K a Range Client)) end.
Defined.

Definition image : layout.
Proof.
  refine (Sink.bind observe abi psegsUS (fun _ => AddrUS.d_sc_io) (fun _ => 32769)
    (fun t => Resource.own (Channel.space psegsUS AddrUS.d_sc_io 32769 (buffer t)))
    (fun out => fst (fst (fst out))) _ (fun _ _ h => h) _).
  - intro t. change (Hooked.valid abi t) with (pre t).
    cbv beta iota zeta delta [pre].
    Slot.known psegsUS constr:(AddrUS.d_sc_io) (memory t) (buffer t).
  - intros t [[[[value g] d] st] ms] H.
    hnf in H. cbn [fst snd] in H.
    Operation.expose_memory H ms.
    destruct value as [xs|]; [|exact I]. apply Sink.clip. exact H.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t [L [P [F S]]].
  destruct L as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
  specialize (Run (lib t) (handle_ptr t) L1 L2 L3 L4 L5 L6 L7
    (arm t) (world t) (process t) (memory t) (cells t) (index t) (number t) (stream t) (size t) (buffer t)
    (ra t) (t0 t) (t1 t) (t2 t) (s0 t) (s1 t) (a3 t) (a4 t) (a5 t) (a6 t) (a7 t)
    (s2 t) (s3 t) (s4 t) (s5 t) (s6 t) (s7 t) (s8 t) (s9 t) (s10 t) (s11 t)
    (t3 t) (t4 t) (t5 t) (t6 t) (floats t) (control t)).
  cbv zeta in Run.
  repeat match type of Run with
  | _ -> _ -> _ => let arg := fresh "premise" in destruct P as [arg P]; specialize (Run arg)
  end.
  exact (Run P (fuel t) (skip t) F S).
Qed.

Theorem lower : contract image -> native.
Proof.
  intros H rep hp L1 L2 L3 L4 L5 L6 L7. intros until fc. cbv zeta.
  intros until sf. intros F0 S0.
  pose (t := here rep hp F d st m c slot hnv g len io
    x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 FR fc f sf).
  assert (Valid : pre t).
  { unfold pre, t. cbn beta iota zeta delta [lib handle_ptr arm world process memory cells index
      number stream size buffer ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11 t3 t4 t5 t6 floats control fuel skip].
    repeat first [assumption | split]. }
  exact (Ports.lower _ _ H t Valid).
Qed.
End Adapter.

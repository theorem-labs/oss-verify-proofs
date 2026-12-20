(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Skip Combined.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pin := (GzipPinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Definition canonical := @GzReadSAUW2C.gz_skip_stmtSAUW2K rc
  (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)
  (C.gzc_aclientA AI) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA.
Definition native : Prop :=
  ltac:(let orig := eval unfold canonical,GzReadSAUW2C.gz_skip_stmtSAUW2K in (canonical depth) in
    lazymatch orig with context Ctx [GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU] =>
      let runtime := context Ctx [pin] in exact runtime end).
#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).

Section Registers.
Variables arg1 arg2 : word.
Variables f turns : nat.
Ltac statement_at t :=
  let rs := constr:(r t) in
  let body := at_arguments native (ptr t,stream t,arg1,arg2,f,turns) in
  lazymatch body with
  | ?F -> ?S -> ?call =>
    let ty := at_arguments call (arena t,range t,world t,process t,blocks t,owned t,frames t,mem rs,rs,low t,budget t) in
    constr:(F -> S -> ty)
  end.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun t (p : program) => p) stream
    Combined.state_bytes Combined.changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  Fields.checked (fun g : request => g) machine psegsAUS
    (fun t : caller => ptr t) (fun t : caller => stream t) (fun t : caller => r t)
    pre (fun v : result => snd v).
  - unfold pre, GzReadSAU.repA; Fields.extract GzStateAU.gzrepA.
  - unfold GzReadSAUW2.rd_hpostW2A, GzReadSAU.rd_hpostA, GzReadSAU.repA in *;
      Fields.recover GzStateAU.gzrepA.
Defined.

End Registers.

Variable allowed : ABase.alayout -> list ABase.ablock -> Prop.
Definition indexed : Prop :=
  ltac:(GzipLayoutBinder.after_layout native ABase.alayout (list ABase.ablock) allowed).
Definition selected a1 a2 f turns :=
  GzipState.Spec.restrict (fun g => g) (image a1 a2 f turns)
    (fun t : caller => allowed (arena t) (frames t)).
Definition calls := forall a1 a2 f turns, Skip.contract f turns (selected a1 a2 f turns).

Theorem lift : indexed -> calls.
Proof.
  intros Run a1 a2 f turns. apply Ports.lift. intros t [Layout [F [S Valid]]].
  specialize (Run (ptr t) (stream t) a1 a2 f turns F S (arena t) (range t)
    (world t) (process t) (blocks t) (owned t) (frames t) (mem (r t)) Layout).
  hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower : calls -> indexed.
Proof.
  intros H p g a1 a2 f turns F S L R d st lb lib fk m Layout. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H a1 a2 f turns)
        (@here ABase.alayout ABase.ablock L R rs st d lb lib fk p g lo B)
        (conj Layout (conj F (conj S facts)))))).
Qed.
End Adapter.

Section Unrestricted.
Context {rc : runConstT} (resv : list (Z * Z)) (depth : Z).
Definition any := calls resv depth (fun _ _ => True).
Lemma lift_any : native resv depth -> any.
Proof.
  intros Run. apply lift. intros p g a1 a2 f turns F S L R d st lb lib fk m _.
  exact (Run p g a1 a2 f turns F S L R d st lb lib fk m).
Qed.
Lemma lower_any : any -> native resv depth.
Proof.
  intros C p g a1 a2 f turns F S L R d st lb lib fk m.
  exact (lower resv depth (fun _ _ => True) C p g a1 a2 f turns F S L R d st lb lib fk m I).
Qed.
End Unrestricted.

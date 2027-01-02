(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzCallA GzWriteSA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfVacateSpecA.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable ticks : Z.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
Definition native : Prop :=
  @GzipPrintfVacateSpecA.gz_vacate_stmtA rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L=>AMalloc_iface.aresv_ok L resv) AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA D.GZERROR_STACK_SA D.MEMSET_STACK_SA
    D.STRERR_STACK_SA D.ERRNO_STACK_SA ticks.

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).
Ltac statement_at t := signature_at native t.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallA.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DASImg.psegsAS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun t (p : program) => p) stream
    state_bytes changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  unfold post, GzipPrintfVacateSpecA.gz_vacate_postA, GzWriteSA.gz_w_postA in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallA.gz_call_postA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (GzipState.Spec.bind (fun g => g) machine psegsAS ptr (fun t => Handle.checked psegsAS (ptr t) 248)
    (fun out => snd (fst (fst (fst (fst out))))) _ _).
  - intro t.
    change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (GzipState.Spec.fields psegsAS (ptr t) (stream t))
        (Handle.checked psegsAS (ptr t) 248))) (mem (r t)))).
    unfold pre. do 1 apply Factor.earlier.
    Fields.writer GzWriteSA.gz_whandle_cA GzStateA.gzrepA.
  - intros t [[[[[value g] d] st] rng] ms] H.
    cbn [machine GzipShadow.image Hooked.returns] in H.
    unfold post, GzipPrintfVacateSpecA.gz_vacate_postA, GzWriteSA.gz_w_postA in H.
    cbn [fst snd] in H. Operation.expose_memory H ms.
    Fields.after_write GzWriteSA.gz_whandle_cA GzStateA.gzrepA.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  unfold native, GzipPrintfVacateSpecA.gz_vacate_stmtA in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock AL RNG rs st d LB LBL FK p g lo B) facts))).
Qed.
End Adapter.

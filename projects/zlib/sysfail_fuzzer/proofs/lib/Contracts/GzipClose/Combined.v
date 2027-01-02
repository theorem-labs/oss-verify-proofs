(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU PinnedCloseSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseDepthA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Site.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA
    C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation spec f := (base f resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA
    DriverCloseDepthA.depth AciLocaleSAU.LOCP_SAU).
Definition native k : Prop := match k with
  | Dispatch => spec (@PinnedCloseSpecAU.gzclose_spec_sAU_stmt rc)
  | Read => spec (@PinnedCloseSpecAU.gzclose_r_spec_sAU_stmt rc)
  | Write => spec (@PinnedCloseSpecAU.gzclose_w_spec_sAU_stmt rc)
  end.

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).
Ltac statement_at k t := signature_at (native k) t.

Definition pre (k : path) (t : caller) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Dispatch t in read_pre ty.
  - let ty := statement_at Read t in read_pre ty.
  - let ty := statement_at Write t in read_pre ty.
Defined.

Definition post (t : caller) (out : @response Z) : Prop.
Proof. let ty := statement_at Dispatch t in GzipShadow.read_post ty out. Defined.

Definition initial (k : path) (t : caller) : machine_state.
Proof.
  destruct k.
  - let ty := statement_at Dispatch t in GzipShadow.read_start ty.
  - let ty := statement_at Read t in GzipShadow.read_start ty.
  - let ty := statement_at Write t in GzipShadow.read_start ty.
Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  let L := LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t) in
  (GzStateBlkA.gzfpA L (ptr t) (stream t) a \/
   GzStateBlkA.gz_blks_fpA L (GzStateS.gz_self (stream t) :: nil) a) \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine (k : path) : Hooked.layout GzStateS.gzst program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process (initial k) (fun t => mem (r t))
    (fun _ (p : program) => p) stream
    state_bytes changes (pre k) post _).
  intros t [[[[value d] st] rng] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [PinnedCloseSpecAU.cpostA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image (k : path) : layout.
Proof.
  refine (bind (machine k) psegsAUS ptr (fun t => Handle.checked psegsAUS (ptr t) 248) _).
  intro t. change (Factor.factor (pre k t)
    (holds (Resource.footprint (Resource.Build_resource
      (GzipState.Spec.fields psegsAUS (ptr t) (stream t)) (Handle.checked psegsAUS (ptr t) 248))) (mem (r t)))).
  destruct k; unfold pre, PinnedCloseSpecAU.gzclose_preA, GzStateAU.gz_handle_invA;
    Fields.extract GzStateAU.gzrepA.
Defined.

Theorem lift k : native k -> contract k (image k).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : contract k (image k) -> native k.
Proof.
  intro H. destruct k; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock L RNG rs st d LB LBL FK p g lo B) facts))).
Qed.
End Adapter.

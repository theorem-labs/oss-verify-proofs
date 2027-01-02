(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CharCallAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Site.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition native : Prop :=
  CharCallAU.spec resv.

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).
Ltac statement_at t := signature_at native t.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun t (p : program) => (p (buffer t))) (fun t => put (stream t) (byte_arg t))
    state_bytes changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  Fields.checked handle machine psegsAUS (@ptr ABase.alayout ABase.ablock) (@stream ABase.alayout ABase.ablock) (@r ABase.alayout ABase.ablock) pre (fun v : result => snd v).
  - unfold pre, GzWriteSAU.gz_ahandleAU, GzStateAU.gz_handle_invA; Fields.extract GzStateAU.gzrepA.
  - unfold GzWriteSAU.gz_ahandleAU, GzStateAU.gz_handle_invA in *. Fields.recover GzStateAU.gzrepA.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  hnf in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock AL RNG rs st d LB LBL FK p c g ab lo B) facts))).
Qed.
End Adapter.

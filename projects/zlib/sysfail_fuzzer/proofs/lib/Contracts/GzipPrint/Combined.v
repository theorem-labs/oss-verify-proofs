(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPrintfFixedAU GzipPinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Source Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Site.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Variable strings : Z -> Z -> Prop.
Definition full : Prop :=
  @GzipPrintfFixedAU.gzprintf_stmtSA rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA (C.gzc_aclientA AI)
    D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
    D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA
    strings D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA
    GzipPrintfFormats.format_result (GzipPinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).

Definition guard : Prop.
Proof. let ty := eval hnf in full in lazymatch ty with ?P -> _ => exact P end. Defined.
Definition native : Prop.
Proof. let ty := eval hnf in full in lazymatch ty with _ -> ?P => exact P end. Defined.

#[local] Abbreviation caller := (@entry OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock).
Ltac statement_at t := signature_at native t.

Definition inputs (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition pre (t : caller) := guard /\ inputs t.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
(* Formatting may allocate a buffer. The returned stream owns its new
   blocks in a heap that still contains the caller's blocks. *)
Definition returned (t : caller) a :=
  exists rng st m labels L g,
    C.gzc_AHEAPA AI (arena t) rng st (GzCallAU.gz_blocksA (blocks t) labels (frames t)) m /\
    GzStateBlkA.gz_in_heapA L g labels /\ GzStateBlkA.gzfpA L (ptr t) g a.

Definition changes (t : caller) a :=
  (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/ returned t a) \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition abi : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun _ (p : program) => p) (fun t => render (stream t) (text t) (parts t) (size t))
    state_bytes changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  keep_stream GzWriteSAU.gz_ahandleAU GzCallAU.gz_call_postA H ms.
Defined.

Definition image : layout.
Proof.
  refine (Source.bind format_text needed abi needed (fun _ h => h)
    (0 :: nil) address (fun _ => Resource.direct (seg_rom DAUSImg.psegsAUS)) _).
  intro t. Source.expose pre t. unfold inputs.
  Source.cstring DAUSImg.psegsAUS (mem (r t)) (address t) (text t)
    True.
Defined.

Theorem lift : full -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct Valid as [Law Valid]. specialize (Run Law). hnf in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> full.
Proof.
  intro H. intro Law. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m AL RNG st d LB LBL FK p g lo B A fmt args ps len canary.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock AL RNG rs st d LB LBL FK p g lo B A 0 fmt nil args ps len canary) (conj Law facts)))).
Qed.
End Adapter.

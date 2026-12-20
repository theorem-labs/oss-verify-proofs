(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzWriteSAU GzStateAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Window.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU PinnedWriteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation writer f := (f (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>AMalloc_iface.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation at_depth f := (f
      D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA
      StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA).
Inductive route := Writer | Buffered | Stream.
Definition native (k : route) :=
  match k with
  | Writer => at_depth (writer (@PinnedWriteAU.gz_comp_stmtAU rc) (C.gzc_aclientA AI))
  | Buffered => writer (@PinnedWriteAtAU.zcomp_atAU_bufs rc) (C.gzc_aclientA AI)
      (at_depth GzWriteSAU.GZCOMP_DEPTH_AU) 7
  | Stream => writer (@PinnedWriteAtAU.zcomp_atAU rc) (C.gzc_aclientA AI)
      (at_depth GzWriteSAU.GZCOMP_DEPTH_AU) 8
  end.

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).

Ltac statement_at k t := signature_at (native k) t.
Definition pre (k : route) (t : caller) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Writer t in read_pre ty.
  - let ty := statement_at Buffered t in read_pre ty.
  - let ty := statement_at Stream t in read_pre ty.
Defined.

Definition post (k : route) (t : caller) (out : @response result) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Writer t in GzipShadow.read_post ty out.
  - let ty := statement_at Buffered t in GzipShadow.read_post ty out.
  - let ty := statement_at Stream t in GzipShadow.read_post ty out.
Defined.

Definition initial (k : route) (t : caller) : machine_state.
Proof.
  destruct k.
  - let ty := statement_at Writer t in GzipShadow.read_start ty.
  - let ty := statement_at Buffered t in GzipShadow.read_start ty.
  - let ty := statement_at Stream t in GzipShadow.read_start ty.
Defined.

Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition abi (k : route) : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process (initial k) (fun t => mem (r t))
    (fun t (p : program) => p) (fun t => compress (stream t) (flag t) (bytes t))
    state_bytes changes (pre k) (post k) _).
  intros t [[[[[[value g] tail] d] st] rng] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition handle_image (k : route) : base.
Proof.
  let build k := Fields.checked handle (abi k) psegsAUS
    (fun t : caller => ptr t) (fun t : caller => stream t) (fun t : caller => r t)
    (pre k) (fun v : result => snd (fst v)) in
    destruct k; [build Writer | build Buffered | build Stream].
  { unfold pre, PinnedWriteAU.gz_whandle_cAU. Fields.extract GzStateAU.gzrepA. }
  { unfold PinnedWriteAU.gz_whandle_cAU in *. Fields.recover GzStateAU.gzrepA. }
  all: first [unfold pre, GzWriteSAU.gz_whandleAU; Fields.extract GzStateAU.gzrepA
             |unfold GzWriteSAU.gz_whandle_cAU in *; Fields.recover GzStateAU.gzrepA].
Defined.

Definition check (t : caller) (addr count : Z) := Window.single psegsAUS (range t) addr count.
Definition image (k : route) : layout.
Proof.
  let build k := refine (Spec.bind (handle_image k) check _) in
    destruct k; [build Writer | build Buffered | build Stream].
  all: intros t Valid;
    first [destruct Valid as (_ & _ & _ & _ & Read & _); let ty := type of Read in
           lazymatch ty with forall _ : Z, _ => idtac end
          |destruct Valid as (_ & _ & _ & _ & _ & Read & _)].
  all:
  apply (supplied psegsAUS (mem (r t)) (ptr t)
    (compress (stream t) (flag t) (bytes t)) (check t)).
  all: intros a At Positive; specialize (Read a At Positive).
  all: destruct Read as (_ & _ & Live & Bytes & _ & _ & Checked & Outside).
  all: exact (conj Live (conj Bytes (conj Checked (fun x R H => Outside x R (or_introl H))))).
Defined.

Theorem lift k : native k -> contract (image k).
Proof.
  intro Run. destruct k; apply Ports.lift; intros t Valid; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : contract (image k) -> native k.
Proof.
  intro H. destruct k; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here ABase.alayout ABase.ablock AL RNG rs st d LB LBL FK p g flush ext lo B) facts))).
Qed.
End Adapter.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RewindSpecAU GzLeafStateAU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU RewindSpecAU GzCallAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition pc op := match op with Seek => AddrAUS.f_gzseek | Seek64 => AddrAUS.f_gzseek64 end.
Definition native (op : entrypoint) : Prop :=
  (match op with Seek => @RewindSpecAU.gzseek_spec_sAU_stmt | Seek64 => @RewindSpecAU.gzseek64_spec_sAU_stmt end) rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA AciLocaleSAU.LOCP_SAU RtCellsA.rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.

Record entry := here {
  arena : ABase.alayout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list ABase.ablock;
  ptr : Z; stream : GzStateS.gzst; off_arg : Z; how_arg : Z; low : Z; budget : Z
}.

Ltac statement_at op t :=
  let s := constr:(r t) in
  let args := constr:((
    arena t, range t,
    s,mem s,process t,world t,blocks t,owned t,
    frames t,
    ptr t,stream t,off_arg t,how_arg t,low t,budget t)) in
  at_arguments (native op) args.

Definition pre (op : entrypoint) (t : entry) : Prop.
Proof.
  destruct op.
  - let ty := statement_at Seek t in read_pre ty.
  - let ty := statement_at Seek64 t in read_pre ty.
Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof.
  let ty := statement_at Seek t in
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms =>
        exact (k (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (op : entrypoint) (t : entry) (p : program) (Q : @response result -> Prop) :=
  implMDA (range t) (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 p (world t)) (process t)
    (fun v st rng ms => Q (v, st, rng, ms))
    (at_pc (seg_rom psegsAUS) (r t) (Z_to_bv 64 (pc op)) (x10 (r t))).

Definition state_bytes t :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine (op : entrypoint) : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result; Hooked.argument := fun t => seek (stream t) (off_arg t) (how_arg t);
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Preserve.footprint (state_bytes t) (changes t);
    Hooked.valid := pre op; Hooked.run := run op; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    unfold run, implMDA in *. eapply implF_epost_mono; [exact Run|].
    intros [v st] rng ms. exact (K (v,st,rng,ms)).
  - intros t [[[[[value g] d] st] rng] ms] H.
    unfold post, RewindSpecAU.gz_seek_postA in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
    match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
      destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
      exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image (op : entrypoint) : layout.
Proof.
  Fields.checked handle (machine op) psegsAUS ptr stream r (pre op) (fun v : result => snd v).
  - destruct op; unfold pre, RewindSpecAU.gz_seek_preA, RewindSpecAU.seek_repA; Fields.extract GzLeafStateAU.gzrepA.
  - unfold RewindSpecAU.seek_repA in *. Fields.recover GzLeafStateAU.gzrepA.
Defined.

Theorem lift op : native op -> contract (image op).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run op t (model (seek (stream t) (off_arg t) (how_arg t))) (post t)).
  destruct op; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower op : contract (image op) -> native op.
Proof.
  destruct op; intro H; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here L RNG rs st d LB LBL FK p g offset whence lo B) facts))).
Qed.
End Adapter.

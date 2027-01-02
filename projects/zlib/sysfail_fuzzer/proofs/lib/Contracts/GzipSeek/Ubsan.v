(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSUK GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Definition pc op := match op with Seek => AddrUS.f_gzseek | Seek64 => AddrUS.f_gzseek64 end.
Definition native (op : entrypoint) : Prop :=
  (match op with Seek => @GzSeekSUK.gzseek_spec_sUK_stmt | Seek64 => @GzSeekSUK.gzseek64_spec_sUK_stmt end) rc
    psegsUS AddrUS.d_fabsent (pc op)
    C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_bmapU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
    (match op with Seek => GzSkStackU.GZSEEK_STACK_SU | Seek64 => GzSkStackU.GZSEEK64_STACK_SU end).

Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  ptr : Z; stream : GzStateS.gzst; off_arg : Z; how_arg : Z; low : Z; budget : Z
}.

Ltac statement_at op t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,process t,world t,blocks t,owned t,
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
        exact (k (fst (fst out)) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (op : entrypoint) (t : entry) (p : program) (Q : @response result -> Prop) :=
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 p (world t)) (process t)
    (fun v st ms => Q (v, st, ms))
    (at_pc (seg_rom psegsUS) (r t) (Z_to_bv 64 (pc op)) (x10 (r t))).

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateP.gzfp (C.gzc_bmapU (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine (op : entrypoint) : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result; Hooked.argument := fun t => seek (stream t) (off_arg t) (how_arg t);
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Preserve.footprint (state_bytes t) (changes t);
    Hooked.valid := pre op; Hooked.run := run op; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    eapply implM_mono; [exact Run|]. intros v st ms. exact (K (v,st,ms)).
  - intros t [[[[value g] d] st] ms] H.
    unfold post, GzSeekSUK.gz_seek_postK in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
    match goal with K : context [GzCallP.gz_call_post] |- _ =>
      destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
      exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (op : entrypoint) : layout.
Proof.
  Fields.direct handle (machine op) psegsUS ptr stream r (pre op) (fun v : result => snd v).
  - destruct op; unfold pre, GzSeekSU.gz_seek_preU, GzSeekPS.gz_seek_pre; Fields.extract GzStateP.gzrep.
  - Fields.recover GzStateP.gzrep.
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
      exact (Ports.lower _ _ H (here rs st d LB LBL p g offset whence lo B) facts))).
Qed.
End Adapter.

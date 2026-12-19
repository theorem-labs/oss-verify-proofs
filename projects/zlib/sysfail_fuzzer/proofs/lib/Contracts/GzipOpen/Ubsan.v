(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDopenSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzOpenPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Resource Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Site Strings.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Variables (ctx : ArmStmtSU.actxSU) (live : list block) (limit : Z).
#[local] Abbreviation instantiate f :=
  (f C.gzc_SYS_BU C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU
    C.gzc_sched_fpU C.gzc_rauxv_okU (C.gzc_str_outU ctx live) C.gzc_RATPU C.gzc_prelro0U
    C.gzc_rclientU C.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
Definition pathname :=
  @GzOpenPathS.statement rc C.gzc_psegsU AddrUS.f_gzopen C.gzc_SYS_BU C.gzc_RHEAPU
    C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU (C.gzc_str_outU ctx live)
    C.gzc_RATPU C.gzc_prelro0U C.gzc_rclientU limit
    (GzOpenSU.gz_open_postU C.gzc_psegsU C.gzc_SYS_BU C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU
      C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU C.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
Definition descriptor := instantiate (@GzDopenSU.gzdopen_spec_sU_stmt rc C.gzc_psegsU)
  AddrUS.f_gzdopen limit.
Definition address (byfd : bool) := if byfd then AddrUS.f_gzdopen else AddrUS.f_gzopen.

Definition native (byfd : bool) := if byfd then descriptor else pathname.
Definition input (byfd : bool) (t : entry) : request :=
  ((if byfd then Descriptor (fd t) else Path (name t)), mode t).

Definition valid (byfd : bool) (t : entry) : Prop.
Proof.
  destruct byfd.
  - let ty := fd_at descriptor t in read_pre ty.
  - let ty := path_at pathname t in read_pre ty.
Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := path_at pathname t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  False \/ GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine (k : bool) : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsUS (address k) r world process
    (fun _ (p : program) => p) (input k) state_bytes changes (valid k) post _).
  intros t [[[value d] st] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzOpenS.cpost] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : bool) : layout.
Proof.
  refine (Spec.bind (machine k) (fun t => bv_unsigned (x10 (r t)))
    (fun t => bv_unsigned (x11 (r t))) (fun t => Resource.direct (seg_rom psegsUS)) _).
  intro t.
  Strings.inputs k t valid psegsUS (mem (r t)) (bv_unsigned (x10 (r t)))
    (bv_unsigned (x11 (r t))) (fd t) (name t) (mode t) (Resource.direct (seg_rom psegsUS)).
  all: cbn [Strings.read_name Resource.direct Resource.access emp holds];
    unfold GzOpenS.cstr, GzCallP.cstr_at, Strings.text; Factor.gather.
Defined.

Theorem lift k : native k -> contract (image k).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : contract (image k) -> native k.
Proof.
  intro H. destruct k.
  - intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      m st d LB LBL bits handle lo B. pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (here rs st d LB LBL nil handle bits lo B) facts))).
  - intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      m st d LB LBL path bits lo B. pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (here rs st d LB LBL path 0 bits lo B) facts))).
Qed.
End Adapter.

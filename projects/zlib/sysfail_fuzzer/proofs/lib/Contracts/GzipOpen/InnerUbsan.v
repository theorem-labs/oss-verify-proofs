(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Resource Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Site Strings Inner Marshal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSUB.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Variables (strings : Z -> Z -> Prop) (limit : Z).
Definition native :=
  @GzOpenSUB.gz_open_spec_sU_stmtB rc C.gzc_psegsU C.gzc_SYS_BU C.gzc_RHEAPU
    C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU strings
    C.gzc_RATPU C.gzc_prelro0U C.gzc_rclientU AddrUS.f_gz_open
    C.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC limit.

Definition input (t : entry) := Inner.open_file (name t) (fd t) (mode t).

Definition valid (t : entry) : Prop.
Proof. let ty := Marshal.Direct.specialize_entry native t in read_pre ty. Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := Marshal.Direct.specialize_entry native t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  False \/ GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine : Hooked.layout Inner.request program.
Proof.
  refine (GzipDirect.image psegsUS AddrUS.f_gz_open r world process
    (fun _ (p : program) => p) input state_bytes changes valid post _).
  intros t [[[value d] st] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzOpenS.cpost] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : Inner.layout.
Proof.
  refine (Inner.bind machine (fun t => bv_unsigned (x10 (r t)))
    (fun t => bv_unsigned (x12 (r t))) (fun t => Resource.direct (seg_rom psegsUS)) _).
  intro t.
  Marshal.inputs (valid t) psegsUS (mem (r t)) (x10 (r t)) (x12 (r t)) (name t) (mode t)
    (Resource.direct (seg_rom psegsUS)).
  cbn [Strings.read_name Resource.direct Resource.access emp holds].
  unfold valid, GzOpenS.cstr, GzCallP.cstr_at, Strings.text. Factor.gather.
Defined.

Theorem lift : native -> Inner.contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid. hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower : Inner.contract image -> native.
Proof.
  intro H. Marshal.Direct.enter H.
Qed.
End Adapter.

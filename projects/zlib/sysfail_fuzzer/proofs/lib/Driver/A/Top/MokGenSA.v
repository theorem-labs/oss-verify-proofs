(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl StepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
Import ListNotations.
Open Scope Z_scope.

Definition fp_outside_SA (addr len b : Z) (j : nat) : Prop :=
  b + Z.of_nat j <= bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= b.
Definition pg_outside_SA (addr len : Z) (p : word) : Prop :=
  bv_unsigned p < bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= bv_unsigned p.
Definition fstepS2_SA (n : node) (rsp : resp) (R R' : footprint) : Prop :=
  match n with
  | NMadvise addr len adv =>
      if adv =? AsanCtrl.MADV_DONTNEED then forall b j, R b j -> fp_outside_SA addr len b j -> R' b j
      else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AProto.fstepS n rsp R R'
  | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AProto.fstepS n rsp R R'
  end.
Definition alw_stepA_SA (n : node) (rsp : resp) (A A' : alw) : Prop :=
  match n with
  | NMadvise addr len adv =>
      if (adv =? AsanCtrl.MADV_DONTNEED) && (bv_unsigned (eff_ret rsp) =? 0)
      then forall p, A p -> pg_outside_SA addr len p -> A' p else alw_le A A'
  | _ => alw_le A A'
  end.
Definition tsafeA2_SA (NMAX : nat) {R} (RNG : footprint) (A : alw) (t : itree node R) (mo : Model) : Prop :=
  @tsafeQ node nstepA (nsafeA NMAX) fstepS2_SA alw_stepA_SA (acct_ok NMAX) R RNG A t mo (fun _ _ _ _ => True).
Definition roomA_SA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap addr len prot flags =>
      mmap_noreserve_b (Z_to_bv 64 flags) = true \/
      nonlazy_bytes mo + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) + Z.of_nat NMAX * page_size
        <= vm_limit (m_vmmaps mo)
  | _ => True
  end.
Definition noNR_SA (n : node) : Prop :=
  match n with
  | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false
  | _ => True
  end.
Definition PhiA_SA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  minvA mo /\ m_halted mo = None /\ nsafeA NMAX n mo /\ StepB.NF n mo /\ noNR_SA n /\ roomA_SA NMAX n mo.

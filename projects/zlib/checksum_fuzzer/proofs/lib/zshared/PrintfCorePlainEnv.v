(* SPDX-License-Identifier: MIT *)
(** What the plain and the UBSan build give the shared walk of printf_core (PrintfCoreWhole.v). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Exec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymPlain TreeEq.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require printf_core_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Strnlen_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require PrintfCoreKit.
Import ListNotations.
Import ITree.
Open Scope Z_scope.
Open Scope mspec_scope.

(** The record of the shared walk of printf_core for a build without shadow memory: the monadic goal [implM], which
    ignores the footprint, shadow facts that always hold, the lowest stack bound [klo] and the address [split] between
    the constant strings and the writable data. *)
Definition plain_env (segs : list Segment) (St : Type) (klo split : Z) : PrintfCoreKit.PCore.p2env segs St.
Proof.
  refine {|
    PrintfCoreKit.PCore.p2_implAM := fun (A : Type) (_ : footprint) (c : Monad.M St A) s Q ms => Monad.implM segs c s Q
      ms;
    PrintfCoreKit.PCore.p2_rclean := fun _ _ => True;
    PrintfCoreKit.PCore.p2_shclean := fun _ _ _ _ _ => True;
    PrintfCoreKit.PCore.p2_khi := klo;
    PrintfCoreKit.PCore.p2_split := split |}.
  - intros A RNG a s Q ms H. apply implM_ret. eapply evtF_evt. exact H.
  - intros A RNG s Q ms. apply implM_unr.
Defined.

(** One region that holds every address; its shadow range is empty. *)
Definition big : region := mkRegion 0 (2^64) 0 0.
Lemma big_in : forall a n, 0 <= a -> a + n <= 2^64 -> printf_core_c.S_PRO.inreg big a n.
Proof. intros a n H1 H2. split; [exact H1 | exact H2]. Qed.
Lemma big_rrng : printf_core_c.S_PRO.rrng allF big.
Proof. apply rng_allF; unfold big; cbn [r_rlo r_rhi]; vm_compute; discriminate. Qed.

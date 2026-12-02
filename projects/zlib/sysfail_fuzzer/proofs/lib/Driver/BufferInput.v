(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Local Open Scope Z_scope.

Definition cut (cap:Z) (bs:list Z) := ltakeN (Z.to_N cap) bs.
Lemma length_cut cap bs : 0<=cap -> zlength (cut cap bs)=Z.min (zlength bs) cap.
Proof. intros nonneg. unfold cut,zlength. rewrite ltakeN_firstn,length_firstn,Nat2Z.inj_min,Z.min_comm. f_equal;lia. Qed.
Lemma valid cap bs : bytes_ok bs -> bytes_ok (cut cap bs).
Proof. apply bytes_ok_ltakeN. Qed.
Lemma prefix segs m at_ cap bs : bytes_at segs m at_ (to_bytes bs) -> bytes_at segs m at_ (to_bytes (cut cap bs)).
Proof.
 intros data. unfold cut,to_bytes in *. rewrite ltakeN_firstn,<-firstn_map.
 rewrite <- (firstn_skipn (N.to_nat (Z.to_N cap)) (map (Z_to_bv 8) bs)) in data. now apply (proj1 (bytes_at_app _ _ _ _ _)) in data as [data _].
Qed.

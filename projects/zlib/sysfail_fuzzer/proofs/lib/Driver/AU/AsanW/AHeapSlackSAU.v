(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg ABase AMalloc_iface RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AInstanceFSAU AMallocTail AMallocTailI.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma AI_SA_slack8 : forall L RNG st LB m p A n x,
  AHEAP AI_SA L RNG st LB m -> In (HB p A n) LB -> A <= x <= A + n ->
  exists slack : list byte, bytes_at asegs m x slack
    /\ x + zlength slack = A + n + (- (A + n)) mod 8
    /\ (- x) mod 8 <= zlength slack
    /\ rng RNG x (zlength slack).
Proof.
  intros L RNG st LB m p A n x H HIN HX.
  pose proof (AI_block AI_SA L RNG st LB m p A n H HIN) as (N & _ & RN & _ & _ & WR & _).
  pose proof (AI_block_bounds AI_SA L RNG st LB m (HB p A n) H HIN) as (BB1 & BB2 & BB3).
  cbn [ab_addr ab_size] in BB1, BB2, BB3.
  destruct (AI_SA_tail8 L RNG st LB m p A n H HIN) as (bs & BT & LT & RT).
  assert (WX : wr_at asegs m x (A + n - x)) by (eapply wr_at_sub; [exact WR | lia | lia]).
  assert (NI : no_image asegs x (x + (A + n - x))) by (apply no_image_asan; unfold AIMG_HI in BB1; lia).
  destruct (rw_cells_of_wr_at asegs m x (A + n - x) WX NI ltac:(lia)) as (cs & LC & RC).
  destruct RC as [[_ BC] _]. cbn [cells_bytes cbytes app] in BC. rewrite app_nil_r in BC.
  assert (LEN : zlength (cs ++ bs) = A + n - x + (- (A + n)) mod 8).
  { unfold zlength. rewrite length_app, Nat2Z.inj_add, LC, LT, Z2Nat.id by lia. reflexivity. }
  exists (cs ++ bs). split; [| split; [| split]].
  - apply (proj2 (bytes_at_app asegs m x cs bs)). split; [exact BC|].
    rewrite LC, Z2Nat.id by lia. replace (x + (A + n - x)) with (A + n) by lia. exact BT.
  - rewrite LEN. lia.
  - rewrite LEN. Z.div_mod_to_equations. lia.
  - rewrite LEN. eapply rng_sub; [exact RT | lia | lia].
Qed.
End CANSEC1.

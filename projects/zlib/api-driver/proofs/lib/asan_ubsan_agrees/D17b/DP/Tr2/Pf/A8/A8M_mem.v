(*                       PURE MEMORY LEMMAS for the gz_header struct arm 8 fills, copied under the SAME NAMES from the
   11-15 text D17b/DP/Sp/P_dhdrO_mem.v (      ; no image constant), with CellBridge.le8_Z_to_bv / le4_Z_to_bv replaced
   by A8_pure's local copies (   ), plus P_dhdrO_xtr.zero_block_splitO and P_resetO_head.rw_cells_C8_lo (pure). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8M_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the struct's 44 middle bytes at A + 40 as typed cells: extra ; extra_len ; extra_max (0) ; name ; name_max (0) ;
    4 pad bytes ; comment ; comm_max (0) *)
Definition midT (ex xl nm cm : Z) : list cell :=
  [C8 (Z_to_bv 64 ex); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 nm); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 cm); C4 (Z_to_bv 64 0)].

Local Ltac readdr H a' :=
  lazymatch type of H with
  | rw_cells _ _ ?a _ => replace a with a' in H by first [ cbn [cells_size csize Nat.add]; lia | cbn; lia ]
  end.

Lemma zeros44_midT : forall m B,
  rw_cells psegs m B [CB 44 (repeat (Z_to_bv 8 0) 44)] -> rw_cells psegs m B (midT 0 0 0 0).
Proof.
  intros m B H. unfold midT.
  eapply rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. repeat split; try reflexivity; try exact I.
  - cbn [cells_bytes cbytes app]. rewrite ?le8_Z_to_bv, ?le4_Z_to_bv. reflexivity.
  - reflexivity.
Qed.

Lemma zeros8_done : forall m B,
  rw_cells psegs m B [CB 8 (repeat (Z_to_bv 8 0) 8)] -> rw_cells psegs m B [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m B H.
  eapply rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. repeat split; try reflexivity; try exact I.
  - cbn [cells_bytes cbytes app]. rewrite ?le8_Z_to_bv, ?le4_Z_to_bv. reflexivity.
  - reflexivity.
Qed.

Lemma hdr8_parts : forall m A (tx tm xf osw hc : word),
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) (C8 tm) (C4 xf) (C4 osw) (C4 hc)) ->
  rw_cells psegs m (A + 16) [C4 tx; CB 4 (repeat (Z_to_bv 8 0) 4); C8 tm; C4 xf; C4 osw]
  /\ rw_cells psegs m (A + 40) (midT 0 0 0 0)
  /\ rw_cells psegs m (A + 84) [C4 hc]
  /\ rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A tx tm xf osw hc H. unfold hdr8 in H.
  change [C4 tx; CB 4 (repeat (Z_to_bv 8 0) 4); C8 tm; C4 xf; C4 osw; CB 44 (repeat (Z_to_bv 8 0) 44); C4 hc; CB 8 (repeat (Z_to_bv 8 0) 8)]
    with ([C4 tx; CB 4 (repeat (Z_to_bv 8 0) 4); C8 tm; C4 xf; C4 osw]
          ++ ([CB 44 (repeat (Z_to_bv 8 0) 44)] ++ ([C4 hc] ++ [CB 8 (repeat (Z_to_bv 8 0) 8)]))) in H.
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H1 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H2 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H3 H4].
  readdr H2 (A + 40). readdr H3 (A + 84). readdr H4 (A + 88).
  split; [exact H1|]. split; [apply zeros44_midT; exact H2|]. split; [exact H3|]. apply zeros8_done. exact H4.
Qed.

Lemma midT_fields : forall m A ex xl nm cm,
  rw_cells psegs m (A + 40) (midT ex xl nm cm) ->
  rw_cells psegs m (A + 40) [C8 (Z_to_bv 64 ex)] /\ rw_cells psegs m (A + 48) [C4 (Z_to_bv 64 xl)]
  /\ rw_cells psegs m (A + 52) [C4 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 56) [C8 (Z_to_bv 64 nm)]
  /\ rw_cells psegs m (A + 64) [C4 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 72) [C8 (Z_to_bv 64 cm)]
  /\ rw_cells psegs m (A + 80) [C4 (Z_to_bv 64 0)].
Proof.
  intros m A ex xl nm cm H. unfold midT in H.
  change [C8 (Z_to_bv 64 ex); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 nm); C4 (Z_to_bv 64 0);
          CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 cm); C4 (Z_to_bv 64 0)]
    with ([C8 (Z_to_bv 64 ex)] ++ ([C4 (Z_to_bv 64 xl)] ++ ([C4 (Z_to_bv 64 0)] ++ ([C8 (Z_to_bv 64 nm)] ++ ([C4 (Z_to_bv 64 0)]
          ++ ([CB 4 (repeat (Z_to_bv 8 0) 4)] ++ ([C8 (Z_to_bv 64 cm)] ++ [C4 (Z_to_bv 64 0)]))))))) in H.
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H1 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H2 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H3 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H4 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H5 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H6 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H7 H8].
  readdr H2 (A + 48). readdr H3 (A + 52). readdr H4 (A + 56). readdr H5 (A + 64). readdr H7 (A + 72). readdr H8 (A + 80).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H7|]. exact H8.
Qed.

Lemma hdr_scalars : forall m A (tx tm xf osw : word),
  rw_cells psegs m (A + 16) [C4 tx; CB 4 (repeat (Z_to_bv 8 0) 4); C8 tm; C4 xf; C4 osw] ->
  rw_cells psegs m (A + 16) [C4 tx] /\ rw_cells psegs m (A + 24) [C8 tm]
  /\ rw_cells psegs m (A + 32) [C4 xf] /\ rw_cells psegs m (A + 36) [C4 osw].
Proof.
  intros m A tx tm xf osw H.
  change [C4 tx; CB 4 (repeat (Z_to_bv 8 0) 4); C8 tm; C4 xf; C4 osw]
    with ([C4 tx] ++ ([CB 4 (repeat (Z_to_bv 8 0) 4)] ++ ([C8 tm] ++ ([C4 xf] ++ [C4 osw])))) in H.
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H1 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H2 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H3 H].
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H4 H5].
  readdr H3 (A + 24). readdr H4 (A + 32). readdr H5 (A + 36).
  split; [exact H1|]. split; [exact H3|]. split; [exact H4|]. exact H5.
Qed.

Lemma hdr_done : forall m A,
  rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] -> rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  change [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] with ([C4 (Z_to_bv 64 0)] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)]) in H.
  apply (proj1 (rw_cells_app psegs m _ _ _)) in H. destruct H as [H1 _]. exact H1.
Qed.

(** (P_dhdrO_xtr.zero_block_splitO) the fresh zeroed block of 16 + n bytes as two header words + the n payload bytes *)
Lemma zero_block_splitO : forall m A n, 0 <= n ->
  rw_cells psegs m A [CB (Z.to_nat (16 + n)) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat (16 + n)))] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n N0 H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; try reflexivity. apply repeat_length.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. change (0 mod 256) with 0.
      rewrite <- !repeat_app. f_equal. lia.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** (P_resetO_head.rw_cells_C8_lo) a word cell as its low byte and the seven others *)
Lemma rw_cells_C8_lo : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.

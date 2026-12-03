(*              (Part D,             the P twin by                  , for        's E7.5 P; the U original         ): moving between srep_def's E1 cells (MemRel.cell / cells, DS6u's view) and
   the walks' byte blocks (rw_cells [CB n bs]), for the stores that do not match one DS6u field: deflateReset's
   lm_init clears head with memset and stores 8 bytes over two 4-byte fields (match_available + strstart). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** an E1 cell's bytes *)
Lemma cell2_bytes_at : forall (m : mem) a v, MemRel.cell psegs m a 2 v -> 0 <= a -> a + 2 <= 2^64 ->
  bytes_at psegs m a (le2 (Z_to_bv 64 v)).
Proof.
  intros m a v C H0 H1. destruct (CellBridge.cell_ro_cells_C2 psegs m a v C H0 H1) as (_ & B).
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
Qed.

Lemma cell4_bytes_at : forall (m : mem) a v, MemRel.cell psegs m a 4 v -> 0 <= a -> a + 4 <= 2^64 ->
  bytes_at psegs m a (le4 (Z_to_bv 64 v)).
Proof.
  intros m a v C H0 H1. destruct (CellBridge.cell_ro_cells_C4 psegs m a v C H0 H1) as (_ & B).
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
Qed.

(** two adjacent 4-byte fields as one 8-byte block *)
Lemma two_C4_CB8 : forall (m : mem) a v1 v2,
  MemRel.cell psegs m a 4 v1 -> MemRel.cell psegs m (a + 4) 4 v2 -> wr_at psegs m a 8 -> 0 <= a -> a + 8 <= 2^64 ->
  rw_cells psegs m a [CB 8 (le4 (Z_to_bv 64 v1) ++ le4 (Z_to_bv 64 v2))].
Proof.
  intros m a v1 v2 C1 C2 W H0 H1.
  pose proof (cell4_bytes_at m a v1 C1 H0 ltac:(lia)) as B1.
  pose proof (cell4_bytes_at m (a + 4) v2 C2 ltac:(lia) ltac:(lia)) as B2.
  split; [split|].
  - cbn [cells_wf cell_wf]. rewrite app_length, !length_le4. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite length_le4.
    split; [exact B1 | exact B2].
  - cbn [cells_size csize]. exact W.
Qed.

(** an 8-byte zero store over two 4-byte fields *)
Lemma C8z_two_cells : forall (m : mem) a, rw_cells psegs m a [C8 (Z_to_bv 64 0)] ->
  MemRel.cell psegs m a 4 0 /\ MemRel.cell psegs m (a + 4) 4 0.
Proof.
  intros m a ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  change (le8 (Z_to_bv 64 0)) with (le4 (Z_to_bv 64 0) ++ le4 (Z_to_bv 64 0)) in B.
  apply (proj1 (bytes_at_app psegs m a _ _)) in B. rewrite length_le4 in B. destruct B as (B1 & B2).
  pose proof B1 as (H0 & H1 & _). pose proof B2 as (H2 & H3 & _). rewrite length_le4 in H1, H3.
  split.
  - assert (R : ro_cells psegs m a [C4 (Z_to_bv 64 0)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1. }
    exact (CellBridge.ro_cells_C4_cell psegs m a _ R).
  - assert (R : ro_cells psegs m (a + 4) [C4 (Z_to_bv 64 0)]).
    { split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2. }
    exact (CellBridge.ro_cells_C4_cell psegs m (a + 4) _ R).
Qed.

(** n consecutive u16 cells (stride 2) as one byte block *)
Definition u16_bytes (f : Z -> Z) (n : nat) : list byte :=
  flat_map (fun i => le2 (Z_to_bv 64 (f (Z.of_nat i)))) (seq 0 n).

Lemma u16_bytes_length : forall f n, length (u16_bytes f n) = (2 * n)%nat.
Proof.
  intros f n. unfold u16_bytes. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, flat_map_app, app_length, IH. cbn [flat_map]. rewrite app_nil_r, length_le2. lia.
Qed.

Lemma cells2_bytes_at : forall (m : mem) P f (n : nat),
  (forall i, 0 <= i < Z.of_nat n -> MemRel.cell psegs m (P + 2 * i) 2 (f i)) -> 0 <= P -> P + 2 * Z.of_nat n <= 2^64 ->
  bytes_at psegs m P (u16_bytes f n).
Proof.
  intros m P f n. induction n as [|n IH]; intros C H0 H1.
  - split; [exact H0|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - unfold u16_bytes. rewrite seq_S, flat_map_app. cbn [flat_map]. rewrite app_nil_r.
    apply (proj2 (bytes_at_app psegs m P _ _)). split.
    + apply IH; [intros i Hi; apply C; lia | exact H0 | lia].
    + fold (u16_bytes f n). rewrite u16_bytes_length.
      replace (P + Z.of_nat (2 * n)) with (P + 2 * Z.of_nat n) by lia.
      apply cell2_bytes_at; [apply C; lia | lia | lia].
Qed.

Lemma cells2_CB : forall (m : mem) P f n,
  MemRel.cells psegs m P 2 2 n f -> 0 <= n -> 0 <= P -> P + 2 * n <= 2^64 -> wr_at psegs m P (2 * n) ->
  rw_cells psegs m P [CB (Z.to_nat (2 * n)) (u16_bytes f (Z.to_nat n))].
Proof.
  intros m P f n C Hn H0 H1 W.
  split; [split|].
  - cbn [cells_wf cell_wf]. rewrite u16_bytes_length. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply cells2_bytes_at; [| exact H0 | lia].
    intros i Hi. apply C. lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact W.
Qed.

Lemma skipn_rep : forall {A} (x : A) k n, skipn k (repeat x n) = repeat x (n - k).
Proof. intros A x k. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. apply IH. Qed.

Lemma firstn_rep : forall {A} (x : A) k n, firstn k (repeat x n) = repeat x (Nat.min k n).
Proof. intros A x k. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

(** a stored u16 zero as an E1 cell *)
Lemma rw_C2z_cell : forall (m : mem) a, rw_cells psegs m a [C2 (Z_to_bv 64 0)] -> MemRel.cell psegs m a 2 0.
Proof.
  intros m a ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.rdn_conv. rewrite R. reflexivity.
Qed.

(** a zeroed byte block as u16 cells of value 0 *)
Lemma CB0_cells2 : forall (m : mem) P n,
  rw_cells psegs m P [CB (Z.to_nat (2 * n)) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * n)))] -> 0 <= n ->
  MemRel.cells psegs m P 2 2 n (fun _ => 0).
Proof.
  intros m P n ((_ & B) & _) Hn i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  unfold MemRel.cell. pose proof B as (B0 & B1 & _). rewrite repeat_length in B1.
  pose proof (bytes_at_rdn psegs m P _ (Z.to_nat (2 * i)) 2 B ltac:(rewrite repeat_length; lia)) as R.
  rewrite Z2Nat.id in R by lia. unfold wa in R. unfold SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.rdn_conv. rewrite R.
  rewrite skipn_rep, firstn_rep. replace (Nat.min 2 (Z.to_nat (2 * n) - Z.to_nat (2 * i))) with 2%nat by lia.
  reflexivity.
Qed.

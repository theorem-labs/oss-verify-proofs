(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Intervals.
Import ListNotations.
Local Open Scope Z_scope.

Definition slide (ws v : Z) := if ws <=? v then v - ws else 0.

Lemma bounded : forall ws v, 1 <= ws -> 0 <= v < 2^16 -> 0 <= slide ws v < 2^16.
Proof. intros ws v Hw Hv. unfold slide. destruct (Z.leb_spec ws v); lia. Qed.

Lemma model : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = slide ws (arr_get a i).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Section Loop.
Variable segs : list Segment.

(* Each iteration slides the last untouched entry of a 16-bit table. *)
Lemma step : forall (m m' : heap) P hs n ws (f : Z -> Z),
  MemRel.cells segs m P 2 2 hs (fun i => if i <? n then f i else slide ws (f i)) ->
  munch [(P + 2 * (n - 1), P + 2 * (n - 1) + 2)] m m' -> 1 <= n <= hs -> 0 <= P -> P + 2 * hs <= 2^64 ->
  MemRel.cell segs m' (P + 2 * (n - 1)) 2 (slide ws (f (n - 1))) ->
  MemRel.cells segs m' P 2 2 hs (fun i => if i <? n - 1 then f i else slide ws (f i)).
Proof.
  intros m m' P hs n ws f C MU Hn HP HPH C1 i Hi.
  destruct (Z.eq_dec i (n - 1)) as [->|Ni].
  - rewrite (proj2 (Z.ltb_ge (n - 1) (n - 1)) ltac:(lia)). exact C1.
  - replace (if i <? n - 1 then f i else slide ws (f i)) with (if i <? n then f i else slide ws (f i))
      by (destruct (Z.ltb_spec i n), (Z.ltb_spec i (n - 1)); first [reflexivity | lia]).
    eapply (MemRel.cell_agree_out segs [(P + 2 * (n - 1), 2)] m m').
    + intros x Nx. apply MU. cbn [outside]. cbn [MemRel.in_franges] in Nx. tauto.
    + intros x Hx. cbn [MemRel.in_franges] in *. simpl in *. lia.
    + lia.
    + cbn. lia.
    + apply C. exact Hi.
Qed.

Lemma finish : forall (m : heap) P hs ws (f : Z -> Z),
  MemRel.cells segs m P 2 2 hs (fun i => if i <? 0 then f i else slide ws (f i)) ->
  MemRel.cells segs m P 2 2 hs (fun i => slide ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.

Lemma start : forall (m : heap) P hs ws (f : Z -> Z),
  MemRel.cells segs m P 2 2 hs f -> MemRel.cells segs m P 2 2 hs (fun i => if i <? hs then f i else slide ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.
End Loop.

Section Return.
Variable segs : list Segment.
Variable stack : option (Z * Z).
Variables (s ws hs ph pp : Z) (fh fp : Z -> Z) (m n : heap).
Definition writes :=
  (ph, ph + 2 * hs) :: (pp, pp + 2 * ws) ::
  match stack with
  | None => [(s + 5960, s + 5964)]
  | Some (_, sp) => [(sp - 16, sp); (s + 5960, s + 5964)]
  end.

Definition tables :=
  MemRel.cells segs n ph 2 2 hs (fun i => slide ws (fh i)) /\
  MemRel.cells segs n pp 2 2 ws (fun i => slide ws (fp i)) /\
  rw_cells segs n (s + 5960) [C4 (Z_to_bv 64 1)].

Definition post (keep : list ivl -> heap -> heap -> Prop) :=
  keep writes m n /\ wmono segs m n /\ mem_inv segs n /\
  match stack with None => tables | Some (lo, sp) => stk segs n lo sp /\ tables end.

Lemma invoke : post munch -> post Intervals.preserved.
Proof. intros [Same Rest]. exact (conj (Intervals.lift Same) Rest). Qed.
End Return.
Arguments invoke {_ _ _ _ _ _ _ _ _ _ _} _.

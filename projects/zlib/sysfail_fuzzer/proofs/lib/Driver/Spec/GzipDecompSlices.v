(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Cells Tac Walk InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Section Slices.
Variable image : list Segment.
Lemma inbuf_reslice : forall (m : mem) ia (ii : list Z) q n k j1 j2,
  0 <= q -> 0 <= k <= n -> q + n <= Z.of_nat (length ii) ->
  rw_cells image m ia [CB (Z.to_nat q) j1; CB (Z.to_nat (q + n - q)) (zbytes (gz_slice ii q (q + n)));
                    CB (length ii - Z.to_nat (q + n)) j2] ->
  exists j1' j2', rw_cells image m ia [CB (Z.to_nat (q + k)) j1';
                                    CB (Z.to_nat (q + k + (n - k) - (q + k))) (zbytes (gz_slice ii (q + k) (q + k + (n - k))));
                                    CB (length ii - Z.to_nat (q + k + (n - k))) j2'].
Proof.
  intros m ia ii q n k j1 j2 Hq Hk Hn RC.
  set (S := gz_slice ii q (q + n)) in *.
  assert (LS : length S = Z.to_nat n).
  { unfold S, gz_slice. rewrite firstn_length_le; [lia|]. rewrite skipn_length. lia. }
  assert (ES : gz_slice ii (q + k) (q + k + (n - k)) = skipn (Z.to_nat k) S).
  { unfold S, gz_slice. rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia|]. f_equal. lia. }
  exists (j1 ++ zbytes (firstn (Z.to_nat k) S)), j2.
  apply (rw_cells_recast image m ia _ _ RC).
  - pose proof RC as RC'. unfold Step.rw_cells, Cells.cells_at in RC'. destruct RC' as [[W _] _].
    cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & W3 & _).
    rewrite ES. unfold zbytes in *. rewrite app_length, !map_length, firstn_length_le by lia.
    rewrite skipn_length. split; [lia|]. split; [lia|]. split; [rewrite W3; f_equal; lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite ES. unfold zbytes.
    replace (map (Z_to_bv 8) S) with (map (Z_to_bv 8) (firstn (Z.to_nat k) S) ++ map (Z_to_bv 8) (skipn (Z.to_nat k) S))
      by (rewrite <- map_app, firstn_skipn; reflexivity).
    rewrite <- !app_assoc. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma inbuf_empty : forall (m : mem) ia (ii : list Z) q n j1 j2,
  0 <= q -> 0 <= n -> q + n <= Z.of_nat (length ii) ->
  rw_cells image m ia [CB (Z.to_nat q) j1; CB (Z.to_nat (q + n - q)) (zbytes (gz_slice ii q (q + n)));
                    CB (length ii - Z.to_nat (q + n)) j2] ->
  exists j1' j2', rw_cells image m ia [CB (Z.to_nat 0) j1'; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice ii 0 0));
                                    CB (length ii - Z.to_nat 0) j2'].
Proof.
  intros m ia ii q n j1 j2 Hq Hn Hl RC.
  exists [], (j1 ++ zbytes (gz_slice ii q (q + n)) ++ j2).
  apply (rw_cells_recast image m ia _ _ RC).
  - pose proof RC as RC'. unfold Step.rw_cells, Cells.cells_at in RC'. destruct RC' as [[W _] _].
    cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & W3 & _).
    split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    rewrite !app_length, W1, W2, W3. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.
End Slices.

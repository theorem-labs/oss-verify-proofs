(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Band.
 Variable segs : list Segment.
 Definition frame sp pre mid sv m := rw_cells segs m sp (pre ++ [CB 16 mid] ++ map C8 sv).
Lemma stack_bytes (m : word -> option byte) l h a n :
  stk segs m l h -> l <= a -> a + Z.of_nat n <= h ->
  exists bs, rw_cells segs m a [CB n bs].
Proof.
  intros S L H. destruct (stk_split segs m l (a + Z.of_nat n) h S ltac:(lia)) as [S' _].
  destruct (stk_carve segs m l (a + Z.of_nat n) n S' ltac:(lia)) as [_ C].
  now replace (a + Z.of_nat n - Z.of_nat n) with a in C by lia.
Qed.

Lemma preserve sp pre mid sv m m' W :
  cells_size pre=104%nat -> length sv = 13%nat -> frame sp pre mid sv m -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (sp) 104 -> disjoint_from W (sp+120) 104 ->
  (exists bs, rw_cells segs m' (sp+104) [CB 16 bs]) -> exists mid', frame sp pre mid' sv m'.
Proof.
  intros SZ LEN DF MU WM D1 D2 (bs & MID).
  change (rw_cells segs m (sp) (pre ++ [CB 16 mid] ++ map C8 sv)) in DF.
  apply rw_cells_app in DF. destruct DF as [P R]. rewrite SZ in R. change (rw_cells segs m (sp+104) ([CB 16 mid] ++ map C8 sv)) in R.
  apply rw_cells_app in R. destruct R as [_ R].
  change (rw_cells segs m (sp+104+16) (map C8 sv)) in R.
  replace (sp+104+16) with (sp+120) in R by lia.
  assert (SIZE : cells_size (map C8 sv) = 104%nat).
  { do 13 (destruct sv as [|? sv]; [discriminate LEN|]). destruct sv; [reflexivity|discriminate LEN]. }
  exists bs. change (rw_cells segs m' (sp) (pre ++ [CB 16 bs] ++ map C8 sv)).
  apply rw_cells_app. split; [eapply rw_cells_transport; [exact P|exact MU|exact WM|now rewrite SZ]|]. rewrite SZ.
  change (rw_cells segs m' (sp+104) ([CB 16 bs] ++ map C8 sv)). apply rw_cells_app. split; [exact MID|].
  change (rw_cells segs m' (sp+104+16) (map C8 sv)). replace (sp+104+16) with (sp+120) by lia.
  eapply rw_cells_transport; [exact R|exact MU|exact WM|now rewrite SIZE].
Qed.

End Band.

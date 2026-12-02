(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.
Local Notation wz z := (Z_to_bv 64 z).

Lemma rw_cells_nth1 : forall segs m A cs k c,
  rw_cells segs m A cs -> nth_error cs k = Some c -> rw_cells segs m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros segs m A cs k c H E.
  rewrite <- (firstn_skipn k cs) in H.
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as [_ H].
  assert (SK : skipn k cs = c :: skipn (S k) cs).
  { clear H. revert cs E. induction k as [|k IH]; intros [|x cs] E; cbn in *; try discriminate.
    - inversion E; reflexivity.
    - apply IH; exact E. }
  rewrite SK in H. change (c :: skipn (S k) cs) with ([c] ++ skipn (S k) cs) in H.
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as [H _]. exact H.
Qed.

Section GzrepFields.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma gzrep_wfields : forall m L p g,
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    rw_cells psegsUS m (p + 24) [C4 (wz (gz_mode g))] /\ rw_cells psegsUS m (p + 40) [C4 (wz (gz_size g))]
    /\ rw_cells psegsUS m (p + 76) [C4 (wz (gz_again g))] /\ rw_cells psegsUS m (p + 112) [C8 (wz (gz_skip g))]
    /\ rw_cells psegsUS m (p + 120) [C4 (wz (gz_err g))] /\ rw_cells psegsUS m (p + 144) [C4 (wz (gz_avail_in g))]
    /\ rw_cells psegsUS m (p + 16) [C8 (wz (gz_pos g))]
    /\ gz_ranges g.
  Proof using Type.
    intros m L p g H.
    destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                   BI & RW & L1 & L2 & L3 & L4 & RG & _).
    split; [exact (rw_cells_nth1 _ _ _ _ 4 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 7 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 14 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 22 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 23 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 27 _ RW eq_refl) |].
    split; [exact (rw_cells_nth1 _ _ _ _ 3 _ RW eq_refl) |].
    exact RG.
  Qed.
End GzrepFields.

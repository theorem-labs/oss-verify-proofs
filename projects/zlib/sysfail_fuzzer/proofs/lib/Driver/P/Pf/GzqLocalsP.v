(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Cells Step CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
Import ListNotations.
Open Scope Z_scope.

 
Lemma le_bytes_roundtrip : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b rest IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range _ b) as UB. unfold bv_modulus in UB. change (2 ^ Z.of_N 8) with 256 in UB.
  assert (RN : 0 <= bytes_le_to_Z rest) by apply bytes_le_to_Z_nonneg.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    change 256 with (2 ^ 8). rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    rewrite (Z.land_ones (bv_unsigned b) 8) by lia. rewrite Z.mod_small by lia.
    rewrite (Z.land_ones (Z.shiftl (bytes_le_to_Z rest) 8) 8) by lia.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_mul by lia. rewrite Z.lor_0_r. reflexivity.
  - rewrite Z.shiftr_lor. rewrite (Z.shiftr_div_pow2 (bv_unsigned b) 8) by lia. rewrite Z.div_small by lia.
    rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r. rewrite Z.lor_0_l. exact IH.
Qed.

Section Locals.
  Variable segs : list Segment.

   
  Lemma rw_cells_CB4_C4 : forall m A bs, rw_cells segs m A [CB 4 bs] -> exists w, rw_cells segs m A [C4 w].
  Proof.
    intros m A bs [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as [HL _].
    exists (Z_to_bv 64 (bytes_le_to_Z bs)). split; [split; [cbn; tauto|]|].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite le4_Z_to_bv. rewrite <- HL. rewrite le_bytes_roundtrip.
      cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
    - cbn [cells_size csize] in *. exact Hw.
  Qed.

   
  Lemma rw_cells_app2 : forall m A cs1 cs2, rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 ->
    rw_cells segs m A (cs1 ++ cs2).
  Proof.
    intros m A cs1 cs2 [[W1 B1] R1] [[W2 B2] R2]. split; [split|].
    - apply cells_wf_app. split; assumption.
    - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact W1. exact B2.
    - rewrite cells_size_app. destruct R1 as (A0 & A1 & H1). destruct R2 as (C0 & C1 & H2).
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (Z_lt_ge_dec i (Z.of_nat (cells_size cs1))) as [L|L]; [apply H1; lia|].
      replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply H2. lia.
  Qed.

   
  Lemma locals_split112 : forall m A loc, rw_cells segs m A [CB 232 loc] ->
    exists l1 w l2, rw_cells segs m A [CB 112 l1; C4 w; CB 116 l2].
  Proof.
    intros m A loc H.
    pose proof (rw_cells_split_CB segs m A [] 232 loc [] [112%nat; 4%nat; 116%nat] H eq_refl) as S. cbn [app mk_CB_cells] in S.
    set (l1 := firstn 112 loc) in S. set (l4 := firstn 4 (skipn 112 loc)) in S.
    set (l2 := firstn 116 (skipn 4 (skipn 112 loc))) in S.
    destruct S as [[Wf Hb] Hw]. cbn in Wf. destruct Wf as (L1 & L4 & L2 & _).
    exists l1, (Z_to_bv 64 (bytes_le_to_Z l4)), l2. split; [split|].
    - cbn. repeat split; assumption.
    - cbn [cells_bytes cbytes] in *. rewrite le4_Z_to_bv.
      replace (Z_to_le_bytes 4 (bytes_le_to_Z l4)) with l4 by (rewrite <- L4 at 1; symmetry; apply le_bytes_roundtrip).
      exact Hb.
    - cbn [cells_size csize] in *. exact Hw.
  Qed.

   
  Lemma locals_merge112 : forall m A l1 w l2, rw_cells segs m A [CB 112 l1; C4 w; CB 116 l2] ->
    exists loc, rw_cells segs m A [CB 232 loc].
  Proof.
    intros m A l1 w l2 H.
    pose proof (rw_cells_merge segs m A [] [CB 112 l1; C4 w; CB 116 l2] [] H) as X. cbn [app cells_size csize Nat.add] in X.
    eexists. exact X.
  Qed.

   
  Lemma locals_e_cell : forall m A l1 w l2, rw_cells segs m A [CB 112 l1; C4 w; CB 116 l2] -> rw_cells segs m (A + 112) [C4 w].
  Proof.
    intros m A l1 w l2 [[Wf Hb] Hw]. cbn in Wf. destruct Wf as (L1 & _ & L2 & _).
    split; [split|].
    - cbn. tauto.
    - cbn [cells_bytes cbytes] in *. rewrite app_nil_r. apply bytes_at_app in Hb as [_ Hb]. rewrite L1 in Hb.
      apply bytes_at_app in Hb as [Hb _]. exact Hb.
    - cbn [cells_size csize] in *. eapply (InitMem.wr_at_sub segs m A); [exact Hw| lia| lia].
  Qed.

   
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Lemma gzrep_gzerror_cells : forall m L p g, GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
    exists ma, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma.
  Proof.
    intros m L p g HR P0. pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & _).
    unfold GzStateS.gz_ranges, GzStateS.gz_s32 in Hr.
    pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as XM. cbn in XM.
    unfold GzStateP.c8, GzStateP.c4 in XM.
    match type of XM with rw_cells _ _ _ [C8 ?w] =>
      exists (bv_unsigned w); unfold GzqLeaf.gzerror_cells, GzStateS.gz_s32;
      pose proof (bv_unsigned_in_range 64 w) as WR; unfold bv_modulus in WR; change (2 ^ Z.of_N 64) with (2 ^ 64) in WR;
      rewrite Z_to_bv_bv_unsigned end.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [exact WR|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
    exact XM.
  Qed.
End Locals.

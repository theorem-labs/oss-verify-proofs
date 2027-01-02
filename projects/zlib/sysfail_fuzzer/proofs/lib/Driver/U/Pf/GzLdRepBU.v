(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepInP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdRep2U.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section RepKeep.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation REP := (gzrep psegsS gz_defrep gz_infrep).
  #[local] Notation REPP := (GzLdRep2U.REPP psegsS gz_defrep gz_infrep).
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.

  Lemma gz_load_rep_keep : forall (m m' : mem) (L : N -> option block) (p : Z) (g g1 : gzst)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (efx : Z),
    REPP m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ->
    (g1 = gz_set_again 0 g \/ g1 = gz_set_again 1 (gz_set_again 0 g) \/ g1 = gz_set_eof 1 (gz_set_again 0 g)) ->
    rw_cells psegsS m' p (gz_cells g1 pa ma ia oa nx st jk hw efx rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (forall b2 k2, In b2 (gz_blks g) -> L b2 = Some k2 -> 0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= 2 ^ 64) ->
    Frame.wmono psegsS m m' ->
    (forall a, 0 <= a < 2 ^ 64 -> gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) ->
       m' (wa a) = m (wa a)) ->
    REP m' L p g1.
  Proof.
    intros m m' L p g g1 pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 efx
      HP HG1 Hc1 ABND Hmono AGR.
    destruct HP as (Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
     
    assert (AWs : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha H76 H88. apply AGR; [lia | left; exact Ha | exact H76 | exact H88]. }
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (AWo : forall b0 k0 a, In b0 (gz_owned g) -> L b0 = Some k0 ->
                  blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> m' (wa a) = m (wa a)).
    { intros b0 k0 a H0 H2 H3.
      pose proof (Hap b0 k0 H0 H2) as Hap0.
      pose proof (ABND b0 k0 (EB b0 H0) H2) as AB0.
      apply AGR; [clear - H3 AB0; lia | right; exists b0, k0; split; [exact (EB b0 H0)|];
                  split; [exact (owned_not_self L g p b0 Hap Hs H0)|]; split; [exact H2 | exact H3]
                 | clear - H3 Hap0; lia | clear - H3 Hap0; lia]. }
    assert (S0 : gz_s32 0) by (unfold gz_s32; lia).
    assert (S1 : gz_s32 1) by (unfold gz_s32; lia).
    assert (Hr1 : gz_ranges g1).
    { destruct HG1 as [-> | [-> | ->]]; revert Hr S0 S1; unfold gz_ranges; cbn -[gz_u32 gz_s32 gz_s64]; tauto. }
    assert (G1blks : gz_blks g1 = gz_blks g) by (destruct HG1 as [-> | [-> | ->]]; reflexivity).
    exists pa, ma, ia, oa, nx, st, jk, hw, efx, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [destruct HG1 as [-> | [-> | ->]]; exact Hs|].
    split; [exact Hc1|].
    do 4 (split; [assumption|]).
    split; [exact Hr1|].
    split.
    { destruct HG1 as [EG1 | [EG1 | EG1]]; subst g1;
      (split; [exact Hpb|]);
      (split; [ destruct Hpb as (k0 & Hk0 & HA0 & Hn0); apply (rw_cells_agree psegsS m m' pa _ Hpc Hmono); intros a Hr2;
                apply (AWo _ k0 a (in_owned_path g) Hk0); cbn [cells_size csize] in Hr2; lia |]);
      (split; [ unfold msg_ok in *; cbn [gz_set_again gz_set_eof gz_msg gz_err];
                destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|];
                destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2); split; [exact He|];
                split; [exists k0; auto|];
                apply (rw_cells_agree psegsS m m' ma _ Hc2 Hmono); intros a Hr2;
                apply (AWo b k0 a (in_owned_msg g b s Em) Hk0); cbn [cells_size csize] in Hr2; lia |]);
      (split; [ intros BU1; destruct (Hbuf BU1) as [Hi Ho]; split;
                [ apply (buf_ok_agree psegsS m m' L _ _ _ _ Hi Hmono);
                  intros b0 s0 k0 a E0 Hk0 Hr2; cbn [gz_set_again gz_set_eof gz_in] in E0;
                  exact (AWo b0 k0 a (in_owned_in g b0 s0 E0) Hk0 Hr2)
                | apply (buf_ok_agree psegsS m m' L _ _ _ _ Ho Hmono);
                  intros b0 s0 k0 a E0 Hk0 Hr2; cbn [gz_set_again gz_set_eof gz_out] in E0;
                  exact (AWo b0 k0 a (in_owned_out g b0 s0 E0) Hk0 Hr2) ] |]);
      ( unfold gz_strm_ok in *; cbn [gz_set_again gz_set_eof gz_strm];
        destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |];
        [ destruct Hst as [Hd Hk0]; split; [|exact Hk0];
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hmono|];
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)];
          [ apply AWs; unfold gz_zs_kept in Hz; lia
          | assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0);
            exact (AWo b0 k0 a Ho2 Hk2 Hr2) ]
        | apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity| exact Hmono|];
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)];
          [ apply AWs; unfold gz_zs_kept in Hz; lia
          | assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0);
            exact (AWo b0 k0 a Ho2 Hk2 Hr2) ] ] ). }
    split; [destruct HG1 as [-> | [-> | ->]]; exact Hb|].
    split; [destruct HG1 as [-> | [-> | ->]]; exact Hm|].
    intros b0 k0 H0 Hk0.
    unfold gz_owned in H0. rewrite G1blks in H0. exact (Hap b0 k0 H0 Hk0).
  Qed.
End RepKeep.

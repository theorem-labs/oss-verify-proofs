(** * Bridge.IRelCallCH — J2-M4 (c) at Z_HUFFMAN_ONLY / Z_RLE: [em_core_b] on every exit (            , 2026-11-03)

    D16's [MHuff] / [MRle] (            ) step, loop and tail, with [IRelCall.em_core_b] on the [LRet] / [Some bs]
    exits and at the tail, whatever room is left: an early need_more has [em_inv]; a flush exit is
    [IRelCallC.pair_flush_block_b]; the tail is [IRelCallCF.m_tail_core_b].  The proofs follow MHuff / MRle's (the
    originals are untouched), as IRelCallCF follows MFast6 / MFast7. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields IRelCall IRelCallC IRelCallCF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DEmitIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MFast5 MFast6 MFast7 MHuff MRle.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MFill2 MFill3 MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  deflate_huff                                                          *)
(* ------------------------------------------------------------------------- *)

Theorem m_huff_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  match SBlk.deflate_huff_body s flush with (s', SBlk.LRet _) => em_core_b s' | _ => True end.
Proof.
  intros s t po pi flush Hd Hm He.
  destruct (m_huff_early s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E5 & E6).
  cbv zeta in E1, E2, E3, E5, E6.
  rewrite m_s5_huff_body_shape.
  set (p0 := RD.dh_fill t) in *.
  destruct (s5_huff_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I | exact (em_core_b_of s' E3)].
  - destruct E6 as (C1 & Hla1).
    destruct (m_huff_emit s' p0 po pi E1 E3 E2 Hla1) as (X1 & X2 & X3 & X4).
    pose proof (rt_huff_emit_facts p0 E2 Hla1) as Ef.
    pose proof (fb_lz_of_emit p0 _ E2 Ef) as Hfb.
    destruct (s5_huff_emit s') as [s3 bf] eqn:ES.
    destruct (rt_huff_emit p0) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb |- *. subst bf'.
    unfold s5_flush_step.
    destruct bf.
    + pose proof (pair_flush_block_b s3 t3 po pi 0 X2 X3 Hfb ltac:(lia)) as B.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + exact I.
Qed.

Theorem m_huff_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match SBlk.deflate_huff_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof (msr_nonneg t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof (m_huff_step s t po pi flush Hd Hm He) as Hs.
  pose proof (m_huff_step_b s t po pi flush Hd Hm He) as Hb.
  cbn [SBlk.deflate_huff_loop].
  destruct (SBlk.deflate_huff_body s flush) as [s' [| |bs]];
    destruct (RD.dh_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5). apply (IH m s' t' po pi flush); try assumption; lia.
  - exact I.
  - exact Hb.
Qed.

Theorem m_deflate_huff_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> em_core_b (fst (SBlk.deflate_huff s flush)).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (msr_nonneg t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof (m_huff_loop _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  pose proof (m_huff_loop_b _ _ s t po pi flush Hd Hm He Hn Hf) as HB.
  unfold SBlk.deflate_huff.
  destruct (SBlk.deflate_huff_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.dh_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel] in HL; try contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    pose proof (RK.mi_str _ (mt_ms t1 H2)) as Hst.
    destruct (m_tail_insert s1 t1 po pi 0 0 H1 H2 H3 eq_refl ltac:(lia)) as (J1 & J2 & J3).
    exact (m_tail_core_b _ _ po pi flush J1 J2 (em_inv_core _ J3)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  deflate_rle                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_step_b : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  match SBlk.deflate_rle_body s flush with (s', SBlk.LRet _) => em_core_b s' | _ => True end.
Proof.
  intros s t po pi flush Hd Hm He.
  destruct (m_rle_early s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  rewrite m_s5_rle_body_shape.
  set (p0 := RD.dr_fill t) in *.
  destruct (s5_rle_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [exact I | exact I | exact (em_core_b_of s' E3)].
  - destruct E6 as (C1 & C2 & Hla1).
    destruct (m_rle_run s' p0 po pi E1 E3 E2 E4) as (R1 & R2 & R3 & R4).
    set (l1 := rt_rle_l1 p0) in *.
    destruct (m_rle_emit (s5_rle_run s') p0 l1 po pi R1 R2 E2 Hla1 E4 R3 R4) as (X1 & X2 & X3 & X4).
    destruct (rt_rle_emit_facts p0 l1 E2 Hla1 R3 R4) as (Ef & Ehd & Epv & Eml0).
    pose proof (fb_lz_of_emit p0 _ E2 Ef) as Hfb.
    destruct (s5_rle_emit (s5_rle_run s')) as [s3 bf] eqn:ES.
    destruct (rt_rle_emit_g p0 l1) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb |- *. subst bf'.
    unfold s5_flush_step.
    destruct bf.
    + pose proof (pair_flush_block_b s3 t3 po pi 0 X2 X3 Hfb ltac:(lia)) as B.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5. cbn [fst] in B.
      destruct r5 as [bs|]; [exact B | exact I].
    + exact I.
Qed.

Theorem m_rle_loop_b : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  match SBlk.deflate_rle_loop n s flush with (s', Some _) => em_core_b s' | _ => True end.
Proof.
  induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof (msr_nonneg t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof (m_rle_step s t po pi flush Hd Hm He) as Hs.
  pose proof (m_rle_step_b s t po pi flush Hd Hm He) as Hb.
  cbn [SBlk.deflate_rle_loop].
  destruct (SBlk.deflate_rle_body s flush) as [s' [| |bs]];
    destruct (RD.dr_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5). apply (IH m s' t' po pi flush); try assumption; lia.
  - exact I.
  - exact Hb.
Qed.

Theorem m_deflate_rle_b : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s -> em_core_b (fst (SBlk.deflate_rle s flush)).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (msr_nonneg t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof (m_rle_loop _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  pose proof (m_rle_loop_b _ _ s t po pi flush Hd Hm He Hn Hf) as HB.
  unfold SBlk.deflate_rle.
  destruct (SBlk.deflate_rle_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.dr_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel] in HL; try contradiction.
  - exact HB.
  - destruct HL as (H1 & H2 & H3).
    pose proof (RK.mi_str _ (mt_ms t1 H2)) as Hst.
    destruct (m_tail_insert s1 t1 po pi 0 0 H1 H2 H3 eq_refl ltac:(lia)) as (J1 & J2 & J3).
    exact (m_tail_core_b _ _ po pi flush J1 J2 (em_inv_core _ J3)).
Qed.

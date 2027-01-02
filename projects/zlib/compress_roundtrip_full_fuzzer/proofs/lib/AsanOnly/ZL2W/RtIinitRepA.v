(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIinitRepA — the ASan inflate stream rep at inflateInit2_'s post (unit-d,           ;           s4).  NEW.
    [A14] g-residue            DEV draft, the ASan 1.4 edition (NOT BUILT).  At 1.4 inflateInit2_ memsets the state
    past byte 8 and the new inflateReset stores the rest, so the post is concrete:             's iar_repR14
    (RtIinitJ14_cells draft         ; it folds into RtIinitJ's 1.4 edition, names kept).  Edits from the 1.3.1 text:
    - REMOVED: r1's [iar_repR_IREPq] (the whole junk block, cell picks) and r2's [iar_keptD] / Section Kept /
      [iar_repR_IREPq_kept] (the bytes inflateInit2_ did not write still held junk: no 1.4 form, those bytes are 0).
    - NEW: [iar_repR14_IREPq]: from iar_repR14 at the round trip's allocator (rt_zalloc / rt_zfree, opaque 0),
      W5A/A/ZG_irep.IREPq at haII of the model's fresh state [iinit_of_wb (orc junk) wb] for ANY junk (the 1.4 model
      zeroes the state, so it never reads the allocator's bytes) and stream [iz_z (zi_init_wb wb)].  The state part
      is ZG_iinit_kit 1.4's [iinit_IST14A]; the stream part is r1's, with 1.4's data_type cell (S+88 := 0, 4 bytes).
    - Raw windowBits ([iar_wrap wb = 0]): as r1, the adler cell is a premise ([RAW]).
    - The layout facts of ilay_okA at the fresh state (no window yet) are premises, as the consumer holds them. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.HarnessSmall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZG_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA
  AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation asegs := RtImageA.rta_psegs.

(** ** cells: pick each cell of a list from one of two same-shaped lists that both hold at [a] (kept from 1.3.1) *)
Fixpoint cpick (sel : list bool) (c1 c2 : list cell) : list cell :=
  match sel, c1, c2 with
  | b :: sel', x :: c1', y :: c2' => (if b then x else y) :: cpick sel' c1' c2'
  | _, _, _ => []
  end.

Lemma rw_cells_nil_of : forall segs (m : mem) a cs, rw_cells segs m a cs -> rw_cells segs m a [].
Proof. intros segs m a cs H. exact (proj1 (proj1 (Startup_glue.rw_cells_app segs m a [] cs) H)). Qed.

Lemma rw_cells_pick : forall segs (m : mem) sel c1 c2 a,
  rw_cells segs m a c1 -> rw_cells segs m a c2 -> map csize c1 = map csize c2 -> rw_cells segs m a (cpick sel c1 c2).
Proof.
  intros segs m sel. induction sel as [|b sel IH]; intros c1 c2 a H1 H2 HS.
  - cbn [cpick]. exact (rw_cells_nil_of segs m a c1 H1).
  - destruct c1 as [|x c1]; [cbn [cpick]; exact H1|]. destruct c2 as [|y c2]; [cbn [cpick]; exact H2|].
    cbn [map] in HS. injection HS as Exy HS.
    destruct (proj1 (Startup_glue.rw_cells_app segs m a [x] c1) H1) as [X1 R1].
    destruct (proj1 (Startup_glue.rw_cells_app segs m a [y] c2) H2) as [Y1 R2].
    assert (E : cells_size [x] = cells_size [y]) by (cbn [cells_size]; rewrite Exy; reflexivity).
    cbn [cpick]. apply (proj2 (Startup_glue.rw_cells_app segs m a [if b then x else y] (cpick sel c1 c2))).
    destruct b.
    + split; [exact X1|]. apply IH; [exact R1| rewrite E; exact R2| exact HS].
    + split; [exact Y1|]. apply IH; [rewrite <- E; exact R1| exact R2| exact HS].
Qed.

(** replace one cell by another of its size that holds at its address *)
Lemma rw_cells_swap1 : forall segs (m : mem) a pre c c' post,
  rw_cells segs m a (pre ++ c :: post) -> rw_cells segs m (a + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
  rw_cells segs m a (pre ++ c' :: post).
Proof.
  intros segs m a pre c c' post H H' E.
  destruct (proj1 (Startup_glue.rw_cells_app segs m a pre (c :: post)) H) as [H1 H2].
  apply (proj2 (Startup_glue.rw_cells_app segs m a pre (c' :: post))). split; [exact H1|].
  destruct (proj1 (Startup_glue.rw_cells_app segs m _ [c] post) H2) as [_ H3].
  apply (proj2 (Startup_glue.rw_cells_app segs m _ [c'] post)). split; [exact H'|].
  cbn [cells_size] in *. rewrite E. exact H3.
Qed.

(** ** the model's fresh state at [wb]: wrap / wbits are inflateReset's, the stream's msg is NULL and its adler
    [wrap & 1] (raw: zstrm0's 0) *)
Lemma ir2_wrap_iar : forall wb, ir2_wrap wb =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb.
Proof. reflexivity. Qed.
Lemma ir2_wb_iar : forall wb,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok wb -> ir2_wb wb =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wbits wb.
Proof.
  intros wb H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok in
    H. unfold ir2_wb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wbits.
  destruct (Z.ltb_spec wb 0) as [L|L]; [reflexivity|]. destruct (Z.ltb_spec wb 48) as [L2|L2]; [reflexivity| lia].
Qed.

Lemma iz_wb_msg : forall wb, zs_msg (iz_wb wb) = MSG_NULL.
Proof. intros wb. unfold iz_wb, ireset_z. destruct (negb (is_wrap (s_pre HarnessSmall.g0 5%N wb) =? 0)); reflexivity. Qed.
Lemma iz_wb_adler : forall wb, zs_adler (iz_wb wb) = Z.land
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb) 1.
Proof.
  intros wb. unfold iz_wb, ireset_z.
  change (is_wrap (s_pre HarnessSmall.g0 5%N wb)) with
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb =? 0) eqn:E;
    cbn [negb].
  - apply Z.eqb_eq in E. rewrite E. reflexivity.
  - reflexivity.
Qed.

(** [A14]             's windowBits decode is the 1.3.1 one *)
Lemma wrap14_iar : forall wb, RtIinitJ14_cells.iar_wrap14 wb =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb.
Proof. reflexivity. Qed.
Lemma wbits14_iar : forall wb, RtIinitJ14_cells.iar_wbits14 wb =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wbits wb.
Proof. reflexivity. Qed.

(** ** [A14] the theorem: inflateInit2_'s 1.4 post on the round trip's stream gives IREPq at any junk *)
Theorem iar_repR14_IREPq : forall (m : mem) (S A wb : Z) (junk : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok wb ->
  RtIinitJ14_cells.iar_repR14 m S A wb
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE 0 ->
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb = 0 -> rw_cells asegs
    m (S + 96) [C8 (wz (zs_adler (iz_z (zi_init_wb wb))))]) ->
  ichunk_ok haII A ZI_SIZE -> istrm_ok haII S -> apart S 112 A ZI_SIZE -> sh_apart S A ZI_SIZE -> sh_apart S S 112 ->
  IREPq haII asegs m (Z_irep.mkIL S A 0 0 0) (iinit_of_wb (orc junk) wb) (iz_z (zi_init_wb wb)).
Proof.
  intros m S A wb junk WB [ST PR] RAW ICH ISO AP SH1 SH2.
  destruct ST as (GA & GZ & GT).
  split.
  - (* izq: the stream's private cells (1.4: data_type is a stored 4-byte 0, then 4 junk bytes) *)
    destruct PR as (jdt & jad & jrs & HP).
    unfold RtIinitJ14_cells.iar_privR14, RtIinitJ14_cells.iar_adler14 in HP. rewrite wrap14_iar in HP.
    assert (HP' : rw_cells asegs m (S + 48)
                    [C8 (wz 0); C8 (wz A); C8 (wz
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC);
                      C8 (wz
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE); C8
                      (wz 0); C4 (wz 0); CB 4 jdt;
                     C8 (wz (Z.land
                       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb)
                       1)); CB 8 jrs]).
    { destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb =? 0)
      eqn:E.
      - apply Z.eqb_eq in E. rewrite E. change (Z.land 0 1) with 0.
        change [C8 (wz 0); C8 (wz A); C8 (wz
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC); C8 (wz
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE); C8 (wz 0); C4
          (wz 0); CB 4 jdt; C8 (wz 0); CB 8 jrs]
          with ([C8 (wz 0); C8 (wz A); C8 (wz
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC); C8 (wz
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE); C8 (wz 0);
            C4 (wz 0); CB 4 jdt] ++ C8 (wz 0) :: [CB 8 jrs]).
        apply (rw_cells_swap1 asegs m (S + 48) _ (CB 8 jad)); [exact HP| | reflexivity].
        cbn [cells_size csize Nat.add]. replace (S + 48 + Z.of_nat 48) with (S + 96) by lia.
        pose proof (RAW E) as R0. cbn [iz_z zi_init_wb] in R0. rewrite iz_wb_adler, E in R0. exact R0.
      - exact HP. }
    clear HP.
    pose proof (proj1 (proj1 HP')) as WF. cbn [cells_wf cell_wf] in WF.
    destruct WF as (_ & _ & _ & _ & _ & _ & Ldt & _ & Lrs & _).
    exists (wz 0), jdt, (wz (init_u64 (orc jrs) 0 0)).
    cbn [iz_z zi_init_wb]. rewrite iz_wb_msg, iz_wb_adler. unfold izs_priv_cells. cbn [Z_irep.il_S Z_irep.il_As].
    eapply (ubsan_halts.P.InitMem.rw_cells_recast asegs); [exact HP'| | |].
    + cbn [cells_wf cell_wf]. repeat split; try exact Ldt.
    + cbn [cells_bytes cbytes].
      rewrite (le8_orc jrs 0) by (try rewrite Lrs; lia).
      change (Z.to_nat 0) with 0%nat.
      assert (Ers : sub jrs 0 8 = jrs) by (unfold sub; rewrite skipn_O; apply firstn_all2; rewrite Lrs; lia).
      rewrite Ers. change (imsg_ptr haII MSG_NULL) with 0. change (ii_zcalloc haII) with
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC.
      change (ii_zcfree haII) with
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE. reflexivity.
    + reflexivity.
  - (* IST: the state block, by ZG_iinit_kit 1.4 *)
    apply (iinit_IST14A haII asegs m S A 0 0 wb junk).
    + rewrite (ir2_wb_iar wb WB), ir2_wrap_iar. unfold ist_init14A.
      unfold RtIinitJ14_cells.ia_cellsA14 in GA. rewrite wrap14_iar, wbits14_iar in GA.
      exact GA.
    + unfold ist_init14T. unfold RtIinitJ14_cells.ia_tailA14 in GT. exact GT.
    + exact GZ.
    + unfold ilay_okA. iinit_red14A. refine (conj ICH (conj ISO (conj AP (conj SH1 (conj SH2 _))))).
      intros NE. exfalso. apply NE. reflexivity.
Qed.

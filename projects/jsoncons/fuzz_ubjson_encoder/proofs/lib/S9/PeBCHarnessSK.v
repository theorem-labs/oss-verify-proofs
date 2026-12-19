(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.SeqExec S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.HeapIface S8.HeapIfaceA S9.IcptIfaceAB0 S8.LibIface S8.AsanAcct S8.AxSymExec3 S8.AxSymExec3Sound S8.SegRun S8.BigLinkBase S8.BigLinkGlue S8.L5Defs S8.L5Kn S8.L5KnA S8.L5Core S8.L5CoreKit S8.L5LazyA S9.L5DefsAB0 S9.asan.L5CoreAB0S9 S9.asan.L5StepARB0S9 S9.asan.L5CoreBRB0S9 S9.asan.L5ADetailHRB0S9 S9.asan.L5AFrameKRB0S9 S8.HeapIfaceAEx.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PmLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S9.PmModelFactsA S8.PmStatics S8.PmStaticsA S8.PnStatics S8.PnStaticsA S9.PmSpecsA S9.PeSpecsAb S9.PeStepAB0.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PeCStaticsA S9.PeCSpecsAb S9.PeCModelA S9.PeBCHarnessStmts S9.PeBCHarnessKit.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Local Ltac lia := L5FastLia.plia.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Module PEBHSK.
Import L5A. Import L5CA. Import L5SAR. Import PEBCH.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Abbreviation AD := PeCLayoutB.CADDR_B.
Local Ltac inl := apply L5K.in_b; vm_compute; reflexivity.

Section SCFG_1.
Context {SCFG_P : ScfgP}.
Section Stage.
Variables (L : asan_layout) (ar : asan_run) (C : asan_statics_cells) (HI : asan_iface).
Hypothesis LY : PMB.layout L C.
Hypothesis HIok : HAJ.asan_iface_okR L ar C SCFG HI.
Let LYa := PMB.ly_as0 L C LY.
Variables (M : word -> option byte) (model : Model) (LB : list (Z * Z)) (FF LK : list fframe) (A : list (Z * Z)) (R : bvmap 5 word)
          (V2 cls F fl : Z) (LK2 : list fframe) (M2 : word -> option byte) (model2 : Model) (cr : credit) (W : list L5.range).
Hypothesis G : L5AFKR.gctx L ar HI LB FF LK A (V2 + cls) 36864 (V2 - 160) (V2 - 160) (V2 + cls) (tocell (V2 + cls)) (tfrk (V2 + cls) R) F fl 5 LK2 M2 model2 cr.
Hypothesis CLS : cls = 0 \/ cls = 16.
Hypothesis V2R : 140735332487392 <= V2 <= 140737488355328.
Hypothesis V2S : V2 + cls <= 140737488355328.
Hypothesis V2A : V2 mod 32 = 0.
Hypothesis GP : getr R (reg 3) = Z_to_bv 64 (pa_gp AD).
Hypothesis R2 : getr R (reg 2) = Z_to_bv 64 (V2 + cls).
Hypothesis TP : getr R (reg 4) = Z_to_bv 64 (hl_tp L).
Hypothesis FFRS : forall f, In f FF -> V2 + cls + 32 <= ff_rs f.
Hypothesis ROOM : forall LKc, incl LKc LK -> NoDup (map ff_addr ((F, 5, V2 - 160 + 32) :: FF ++ LKc)) -> PMSPA.ffroomA 11 ((F, 5, V2 - 160 + 32) :: FF) LKc.
Hypothesis STKSH : shadow_zero M (V2 + cls - 36864) 4608.
Hypothesis WAPP : PMKB.wapp W.
Local Notation Bv := (L5AFKR.binv L ar HI M model LB FF LK A (V2 + cls) 36864 (V2 - 160) (tfrk (V2 + cls) R) F 5).
Local Notation FF' := ((F, 5, V2 - 160 + 32) :: FF).

Lemma callee_stack BX Mc modelc LKc crc Ac h :
  Bv W BX Mc modelc LKc crc Ac -> 0 <= h <= 11 ->
  L5CA.astk ar Mc (V2 - 160) (PMSPA.pm_scr h) /\ shadow_zero Mc (V2 - 160 - PMSPA.pm_scr h) (PMSPA.pm_scr h / 8).
Proof.
  intros BI Hh. pose proof G as G'. destruct G' as [Hk SPT SLO SHI SPC OCR OWNAG FS1 FS2 FCEIL LKI2 FLP FLNC HH2 FLC FR F8 FBIG F32 FLA FLR FLBIG NCF NCS].
  pose proof BI as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  unfold PMSPA.pm_scr.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (AL1 : (V2 + cls - 36864) mod 8 = 0) by (clear - CLS V2A; lia).
  assert (AL2 : (V2 - 160 - (12288 + 2048 * h)) mod 8 = 0) by (clear - V2A; lia).
  assert (AL3 : (V2 + cls - (160 + cls)) mod 16 = 0) by (clear - V2A; lia).
  assert (DV : (12288 + 2048 * h) / 8 = 1536 + 256 * h) by (clear; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  rewrite DV. split.
  - replace (V2 - 160) with ((V2 + cls) - (160 + cls)) by (clear; lia).
    apply (L5SAR.astk_sub ar Mc Mc (V2 + cls) 36864 (160 + cls) (12288 + 2048 * h) B6 (fun _ X => X)); [clear - CLS; lia| clear - Hh; lia| clear - CLS Hh; lia| exact AL3].
  - apply (PMKB.shadow_zero_sub Mc (V2 + cls - 36864) 4608); [exact AL1| exact AL2| clear - CLS Hh; lia| clear - CLS Hh; lia| clear - Hh; lia|].
    apply (PMKB.stksh_keepA L ar LB FF (V2 + cls) 36864 W M Mc B7 WAPP); [clear - SLO SPT; lia| clear - SLO SPT; lia| clear - V2S CLS; lia| exact AL1| lia| exact STKSH].
Qed.

Lemma callee_entry BX Mc modelc LKc crc Ac Rc r h :
  Bv W BX Mc modelc LKc crc Ac -> rinvH R Rc (V2 - 160) F HeapIfaceA.SB -> getr Rc (reg 1) = Z_to_bv 64 r -> L5.ra_ok r -> 0 <= h <= 11 ->
  PMSPA.entryA AD L ar Rc Mc (V2 - 160) r h.
Proof.
  intros BI RI R1 RA Hh. pose proof RI as (X2 & X3 & X4 & X8 & X9 & X19 & X21 & X26 & X27).
  destruct (callee_stack BX Mc modelc LKc crc Ac h BI Hh) as (AS & SZ).
  split; [rewrite L5K.rl1; exact R1|]. split; [exact RA|]. split; [rewrite L5K.rl2; exact X2|].
  split; [rewrite L5K.rl3, X3; exact GP|]. split; [rewrite L5K.rl4, X4; exact TP|]. split; [exact AS| exact SZ].
Qed.

Lemma callee_room BX Mc modelc LKc crc Ac h :
  Bv W BX Mc modelc LKc crc Ac -> h <= 11 -> PMSPA.ffroomA h FF' LKc.
Proof.
  intros BI Hh. pose proof BI as (B1 & B2 & B3 & B4 & B5 & _).
  assert (NDF : NoDup (map ff_addr (FF' ++ LKc))).
  { pose proof (HAJ.aior_wf _ _ _ _ _ HIok _ _ _ _ _ _ _ B1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. }
  intros k0 Hk0. specialize (ROOM LKc B5 NDF k0 Hk0). lia.
Qed.

Lemma callee_rs : PMSPA.ffrsA FF' (V2 - 160).
Proof. intros f [<-|Hf]; [cbn [ff_rs fst snd]; lia| specialize (FFRS f Hf); clear - Hf FFRS CLS; lia]. Qed.

Lemma callee_frame : F mod 2048 = 0 -> PECA.frame_ok5 FF' F.
Proof. intros H. split; [exists (V2 - 160 + 32); left; reflexivity| exact H]. Qed.

Lemma own_shz BX Mc modelc LKc crc Ac : Bv W BX Mc modelc LKc crc Ac -> shadow_zero Mc (V2 - 160) 20.
Proof.
  intros BI. pose proof G as G'. destruct G' as [Hk SPT SLO SHI SPC OCR OWNAG FS1 FS2 FCEIL LKI2 FLP FLNC HH2 FLC FR F8 FBIG F32 FLA FLR FLBIG NCF NCS].
  pose proof BI as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (AL1 : (V2 + cls - 36864) mod 8 = 0) by (clear - CLS V2A; lia).
  assert (AL2 : (V2 - 160) mod 8 = 0) by (clear - V2A; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  apply (PMKB.shadow_zero_sub Mc (V2 + cls - 36864) 4608); [exact AL1| exact AL2| clear - CLS; lia| clear - CLS; lia| lia|].
  apply (PMKB.stksh_keepA L ar LB FF (V2 + cls) 36864 W M Mc B7 WAPP); [clear - SLO SPT; lia| clear - SLO SPT; lia| clear - V2S CLS; lia| exact AL1| lia| exact STKSH].
Qed.
End Stage.
End SCFG_1.
End PEBHSK.

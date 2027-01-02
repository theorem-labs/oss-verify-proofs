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
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmModelFacts S9.PmModelFactsA S8.PmStatics S8.PmStaticsA S8.PnStatics S8.PnStaticsA S8.PmSpecs S9.PmSpecsA S9.PeSpecsAb S9.PeStepAB0.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PeCStaticsA S9.PeCSink S9.PeCSinkA S9.PeCModel S9.PeCModelA S9.PeCFrameA S9.PeCSpecs S9.PeCSpecsA S9.PeCSpecsAb S9.PeBSrcKit S9.PeBCHarnessStmts S9.PeBCHarnessKit S9.PeBCHarnessKit2 S9.PeBCHarnessSK S9.PeBCHarnessKit3 S9.PeBCHarnessKit5 S9.PeBCHarnessP4.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Local Ltac lia := L5FastLia.plia.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Module PEBCH10.
Import L5A. Import L5CA. Import L5SAR. Import PEBCH.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Abbreviation AD := PeCLayoutB.CADDR_B.
Abbreviation AAD := PeCLayoutB.CAADDR_B.
Abbreviation EE := PeCLayoutB.EADDR_B.
Local Ltac inl := apply L5K.in_b; vm_compute; reflexivity.
Local Ltac asm := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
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
Hypothesis TP : getr R (reg 4) = Z_to_bv 64 (hl_tp L).
Hypothesis FFRS : forall f, In f FF -> V2 + cls + 32 <= ff_rs f.
Hypothesis ROOM : forall LKc, incl LKc LK -> NoDup (map ff_addr ((F, 5, V2 - 160 + 32) :: FF ++ LKc)) -> PMSPA.ffroomA 11 ((F, 5, V2 - 160 + 32) :: FF) LKc.
Hypothesis STKSH : shadow_zero M (V2 + cls - 36864) 4608.
Hypothesis WAPP : PMKB.wapp W.
Hypothesis FAL : F mod 2048 = 0.
Variable IL : icpt_layout.
Hypothesis ICok : aicpt_ok L ar IL SCFG HI.
Hypothesis ILY : as0_icpt_layout IL.
Local Notation Bv := (L5AFKR.binv L ar HI M model LB FF LK A (V2 + cls) 36864 (V2 - 160) (tfrk (V2 + cls) R) F 5).
Local Notation FF' := ((F, 5, V2 - 160 + 32) :: FF).
Local Notation NEG8 := 18446744073709551608.
Local Notation VTT := 1291632.

Lemma stage10_O (fx : FPState) (R' : bvmap 5 word) (M' : word -> option byte) (model' : Model) (K : TSet)
      (LK' : list fframe) (cr' : credit) (A' : list (Z * Z)) (s : PM.vstr) (st : Z) (g : PMST.st) :
  Bv W (PM.vs_own s) M' model' LK' cr' A' -> rinvH R R' (V2 - 160) F 2147450880 -> K [] -> PESTA.ls_okA RSEGS AD AAD EE g M' ->
  getr R' (reg 18) = Z_to_bv 64 VTT -> getr R' (reg 20) = Z_to_bv 64 NEG8 ->
  getr R' (reg 22) = Z_to_bv 64 (F + 432) -> getr R' (reg 23) = Z_to_bv 64 (F + 496) -> getr R' (reg 24) = Z_to_bv 64 (F + 1120) -> getr R' (reg 25) = Z_to_bv 64 (F + 592) ->
  PEBHK5.hfin F M' s st ->
  L5.u64_at RSEGS M' (V2 - 144) (F + 32) -> L5.u64_at RSEGS M' (V2 - 136) F ->
  (forall (fx11 : FPState) (R11 : bvmap 5 word) (M11 : word -> option byte) (model11 : Model) (LK11 : list fframe) (A11 : list (Z * Z)),
      Bv W (PM.vs_own s) M11 model11 LK11 cr' A11 -> rinvH R R11 (V2 - 160) F 2147450880 -> PESTA.ls_okA RSEGS AD AAD EE g M11 ->
      getr R11 (reg 1) = Z_to_bv 64 0xa9908 -> getr R11 (reg 10) = Z_to_bv 64 (F + 120) ->
      getr R11 (reg 18) = Z_to_bv 64 VTT -> getr R11 (reg 20) = Z_to_bv 64 NEG8 ->
      getr R11 (reg 22) = Z_to_bv 64 (F + 432) -> getr R11 (reg 23) = Z_to_bv 64 (F + 496) -> getr R11 (reg 24) = Z_to_bv 64 (F + 1120) -> getr R11 (reg 25) = Z_to_bv 64 (F + 592) ->
      PEBHK5.hfin F M11 s st ->
      L5.u64_at RSEGS M11 (V2 - 144) (F + 32) -> L5.u64_at RSEGS M11 (V2 - 136) F ->
      srealizes RSEGS SCFG (@L5A.cfg fx11 R11 0x10526c M11 model11) K) ->
  srealizes RSEGS SCFG (@L5A.cfg fx R' 0xa98f0 M' model') K.
Proof.
  intros BI RI K0 LS R18 R20 R22 R23 R24 R25 HF0 HSTKa HSTKb KONT.
  pose proof G as G'. destruct G' as [Hk SPT SLO SHI SPC OCR OWNAG FS1 FS2 FCEIL LKI2 FLP FLNC HH2 FLC FR F8 FBIG F32 FLA FLR FLBIG NCF NCS].
  change (ff_bytes 5) with 2048 in *. change (2048 / 8) with 256 in *.
  assert (FM8 : F mod 8 = 0) by (pose proof (proj1 F8) as E8; clear - E8; lia).
  assert (FHF : PEBHK2.hf F) by (unfold PEBHK2.hf, BIGSHADOW_LO, BIGSHADOW_HI; clear - FR FBIG FM8; lia).
  assert (SLOW : ahl_ceil ar <= V2 - 160) by (clear - SLO CLS; lia).
  assert (SHW : BIGSHADOW_HI <= V2 - 160) by (unfold BIGSHADOW_HI; clear - V2R; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (FBD : 0 <= F / 8 /\ F / 8 + 256 <= 2 ^ 44) by (clear - FR; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  assert (Q3 : V2 - 160 + 176 <= F \/ F + 2048 <= V2 - 160) by (clear - FCEIL SLO CLS; lia).
  assert (Q4 : V2 - 160 + 176 <= fl \/ fl + 1 <= V2 - 160) by (clear - FLR SLO CLS; lia).
  pose proof BI as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  assert (FIN : In (F, 5, V2 - 160 + 32) (FF' ++ LK')) by (apply in_or_app; left; left; reflexivity).
  pose proof (L5AFKR.vis_facts L ar C HI LYa HIok M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W _ M' model' LK' cr' A' BI)
    as ((VW & VIC & VSB & VUAR & VMS) & VOWN & (VFD & VFW & VFSW & VFLC & VFLW) & (FLCc & FLV & FV & SPV & FSV)).
  change (ff_bytes 5) with 2048 in *. change (2048 / 8) with 256 in *.
  set (H' := ahid A' model') in *. set (MV := mrestrict H' M') in *.
  pose proof RI as (X2 & X3 & X4 & X8 & X9 & X19 & X21 & X26 & X27).
  assert (Q5 : L5.writable RSEGS MV (V2 - 160) 160) by (eapply L5.writable_sub; [exact VW| clear; lia| clear - CLS; lia]).
  assert (Q6 : L5.u64_at RSEGS MV (F + 2040) fl) by (replace (F + 2040) with (F + 2048 - 8) by (clear; lia); exact VFLC).
  pose proof (PEBCHP4.bhnO_conc fx R' MV (fun j => match j with 2%nat => V2 | 40%nat => F | 41%nat => fl | 58%nat => U R' 1 | _ => 0 end)) as PP.
  cbn beta iota in PP.
  feed PP ltac:(first [ asm | apply UR | apply U_to | (clear - V2R; lia) | (clear - FR; lia) | (clear - FLR; lia) | exact F32
                      | exact VFD | exact VFW | exact VFSW | exact VFLW | exact Q5 | exact Q6 | exact VSB | exact VUAR | exact VIC | (unfold PEBCHP4.aligned; exact V2A) ]).
  destruct PP as (fx1 & R1 & M1v & MG1 & oFR & oFZ & (oMS & oKS & oR1 & oR10 & oU112 & oD1 & oD2)).
  set (W1 := fun a => F + 112 <= a < F + 112 + 8).
  apply (apiece L ar C HI LYa HIok _ FF' LK' cr' A' M' model' fx fx1 R' 0xa98f0 R1 0x10526c M1v W1 K B1 B2 oMS MG1).
  { intros a Ha Hna. apply oFZ; [exact Ha|..]; intros X0; apply Hna; subst W1; cbn beta; clear - X0; lia. }
  { intros a Ha Wa. subst W1; cbn beta in Wa. split.
    - apply (fframe_client L ar _ _ 0 0 F 5 (V2 - 160 + 32)). left; reflexivity. change (ff_bytes 5) with 2048. clear - Wa; lia.
    - clear - Wa FR. lia. }
  intros M1 model1 HH1 AM1 MRT1 HID1 VIS1 MGM1 FR1 VV1.
  assert (PF1 : PEBHK2.pfoot F (V2 - 160) V2 W1) by (intros a Wa; subst W1; cbn beta in Wa; clear - Wa; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (OA1 : forall o k2, (F + 32 <= o /\ o + k2 <= F + 112) \/ (F + 120 <= o /\ o + k2 <= F + 2040) -> PEBHK2.oav W1 o k2).
  { intros o k2 H12 x Hx. subst W1; cbn beta. pose proof (PMKB.S_in_shadow x ltac:(clear - Hx H12 FR; lia)) as SX.
    unfold HeapIfaceA.S, HeapIfaceA.SB, BIGSHADOW_LO, BIGSHADOW_HI in *. split; intros X0; clear - Hx X0 H12 SX FBIG FR FM8; lia. }
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  assert (FR1st : forall a, V2 - 160 <= a < V2 + cls -> M1 (Z_to_bv 64 a) = M' (Z_to_bv 64 a)).
  { intros a Ha. apply FR1; [clear - Ha V2R V2S CLS; lia|]. subst W1; cbn beta. intros X0. clear - Ha X0 FCEIL SLO CLS. lia. }
  apply (KONT fx1 R1 M1 model1 LK' A').
  - apply (L5AFKR.binv_piece L ar HI M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W _ M' model' LK' cr' A' M1 model1 W1 BI HH1 AM1 MRT1 MGM1 FR1).
    intros a Wa. subst W1; cbn beta in Wa. right; left. change (ff_bytes 5) with 2048. clear - Wa. lia.
  - apply (rinvH_ks R R' R1 (V2 - 160) F 2147450880 PEBCHP4.KS_bhnO RI oKS); unfold incl; apply L5K.incl_b; vm_compute; reflexivity.
  - apply (PEBHK.ls_piece _ M' M1 W1 FR1); [intros a Wa; subst W1; cbn beta in Wa; clear - Wa FR; lia| exact LS].
  - exact oR1.
  - exact oR10.
  - rewrite (oKS 18%nat) by inl. exact R18.
  - rewrite (oKS 20%nat) by inl. exact R20.
  - rewrite (oKS 22%nat) by inl. exact R22.
  - rewrite (oKS 23%nat) by inl. exact R23.
  - rewrite (oKS 24%nat) by inl. exact R24.
  - rewrite (oKS 25%nat) by inl. exact R25.
  - apply (PEBHK5.hfin_piece L ar C HI HIok _ _ _ _ _ _ _ F (V2 - 160 + 32) B1 FIN FHF (V2 - 160) V2 W1 M' M1 SLOW SHW FR1 PF1 s st);
      [intros x Hx; apply in_or_app; left; exact Hx| apply OA1; lia| apply OA1; lia| apply OA1; lia| exact HF0].
  - apply (L5C.u64_at_agree RSEGS M' M1 (V2 - 144) (F + 32)); [intros i Hi; apply FR1st; clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKa].
  - apply (L5C.u64_at_agree RSEGS M' M1 (V2 - 136) F); [intros i Hi; apply FR1st; clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKb].
Qed.

Lemma stage10a (OPD : PMSPA.opdel_spec RSEGS AD L ar HI)
      (fx10 : FPState) (R10 : bvmap 5 word) (M10 : word -> option byte) (model10 : Model) (K : TSet)
      (LK10 : list fframe) (cr10 : credit) (A10 : list (Z * Z)) (s s' : PM.vstr) (sm1 : PM.strm) (g : PMST.st) :
  Bv W (PM.vs_own s' ++ PM.vs_own s) M10 model10 LK10 cr10 A10 -> rinvH R R10 (V2 - 160) F 2147450880 -> K [] -> PESTA.ls_okA RSEGS AD AAD EE g M10 ->
  getr R10 (reg 18) = Z_to_bv 64 (F + 520) -> getr R10 (reg 20) = Z_to_bv 64 NEG8 ->
  getr R10 (reg 22) = Z_to_bv 64 (F + 432) -> getr R10 (reg 23) = Z_to_bv 64 (F + 496) -> getr R10 (reg 24) = Z_to_bv 64 (F + 1120) -> getr R10 (reg 25) = Z_to_bv 64 (F + 592) ->
  PEBHK2.hbase F M10 s s' sm1 ->
  L5.u64_at RSEGS M10 (V2 - 144) (F + 32) -> L5.u64_at RSEGS M10 (V2 - 136) F ->
  (forall (fx11 : FPState) (R11 : bvmap 5 word) (M11 : word -> option byte) (model11 : Model) (LK11 : list fframe) (A11 : list (Z * Z)),
      Bv W (PM.vs_own s) M11 model11 LK11 cr10 A11 -> rinvH R R11 (V2 - 160) F 2147450880 -> PESTA.ls_okA RSEGS AD AAD EE g M11 ->
      getr R11 (reg 1) = Z_to_bv 64 0xa9908 -> getr R11 (reg 10) = Z_to_bv 64 (F + 120) ->
      getr R11 (reg 18) = Z_to_bv 64 VTT -> getr R11 (reg 20) = Z_to_bv 64 NEG8 ->
      getr R11 (reg 22) = Z_to_bv 64 (F + 432) -> getr R11 (reg 23) = Z_to_bv 64 (F + 496) -> getr R11 (reg 24) = Z_to_bv 64 (F + 1120) -> getr R11 (reg 25) = Z_to_bv 64 (F + 592) ->
      PEBHK5.hfin F M11 s (PM.sm_st sm1) ->
      L5.u64_at RSEGS M11 (V2 - 144) (F + 32) -> L5.u64_at RSEGS M11 (V2 - 136) F ->
      srealizes RSEGS SCFG (@L5A.cfg fx11 R11 0x10526c M11 model11) K) ->
  srealizes RSEGS SCFG (@L5A.cfg fx10 R10 0xa9850 M10 model10) K.
Proof.
  intros BI RI K0 LS R18 R20 R22 R23 R24 R25 HB0 HSTKa HSTKb KONT.
  pose proof G as G'. destruct G' as [Hk SPT SLO SHI SPC OCR OWNAG FS1 FS2 FCEIL LKI2 FLP FLNC HH2 FLC FR F8 FBIG F32 FLA FLR FLBIG NCF NCS].
  change (ff_bytes 5) with 2048 in *. change (2048 / 8) with 256 in *.
  assert (FM8 : F mod 8 = 0) by (pose proof (proj1 F8) as E8; clear - E8; lia).
  assert (FHF : PEBHK2.hf F) by (unfold PEBHK2.hf, BIGSHADOW_LO, BIGSHADOW_HI; clear - FR FBIG FM8; lia).
  assert (SLOW : ahl_ceil ar <= V2 - 160) by (clear - SLO CLS; lia).
  assert (SHW : BIGSHADOW_HI <= V2 - 160) by (unfold BIGSHADOW_HI; clear - V2R; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (FBD : 0 <= F / 8 /\ F / 8 + 256 <= 2 ^ 44) by (clear - FR; lia).
  assert (SPA16 : (V2 - 160) mod 16 = 0) by (clear - V2A; lia).
  assert (E96 : (F + 96) / 8 = F / 8 + 12) by (clear - FM8; lia).
  assert (Q7 : 65536 + 6864896 <= F \/ F + 2048 <= 65536) by (clear - FR; lia).
  assert (QSH : F / 8 + 2147450880 + 256 <= 2147459072 \/ 2147459072 + 858112 <= F / 8 + 2147450880) by (clear - Q7 FM8; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  assert (Q3 : V2 - 160 + 176 <= F \/ F + 2048 <= V2 - 160) by (clear - FCEIL SLO CLS; lia).
  assert (Q4 : V2 - 160 + 176 <= fl \/ fl + 1 <= V2 - 160) by (clear - FLR SLO CLS; lia).
  set (X := PM.vs_own s' ++ PM.vs_own s) in *.
  pose proof BI as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  assert (FIN10 : In (F, 5, V2 - 160 + 32) (FF' ++ LK10)) by (apply in_or_app; left; left; reflexivity).
  assert (INS : incl (PM.vs_own s) (X ++ LB)) by (intros x Hx; apply in_or_app; left; subst X; apply in_or_app; right; exact Hx).
  assert (INT : incl (PM.vs_own s') (X ++ LB)) by (intros x Hx; apply in_or_app; left; subst X; apply in_or_app; left; exact Hx).
  pose proof HB0 as (VS0 & IS0 & VI0).
  pose proof IS0 as (IH0 & ID & IC & IH16 & IH24 & IH32 & IH40 & IH48 & IH64 & IVS & IH104 & IH112 & IOS & IE1 & IE2).
  replace (F + 96 + 24) with (F + 120) in IH24 by (clear; lia). replace (F + 96 + 80) with (F + 176) in IVS by (clear; lia).
  replace (F + 96 + 120) with (F + 216) in IOS by (clear; lia). replace (F + 96 + 16) with (F + 112) in IOS by (clear; lia).

  pose proof (L5AFKR.vis_facts L ar C HI LYa HIok M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W _ M10 model10 LK10 cr10 A10 BI)
    as ((VW & VIC & VSB & VUAR & VMS) & VOWN & (VFD & VFW & VFSW & VFLC & VFLW) & (FLCc & FLV & FV & SPV & FSV)).
  change (ff_bytes 5) with 2048 in *. change (2048 / 8) with 256 in *.
  set (H10 := ahid A10 model10) in *. set (MV := mrestrict H10 M10) in *.
  pose proof RI as (X2 & X3 & X4 & X8 & X9 & X19 & X21 & X26 & X27).
  assert (Q5 : L5.writable RSEGS MV (V2 - 160) 160) by (eapply L5.writable_sub; [exact VW| clear; lia| clear - CLS; lia]).
  assert (Q6 : L5.u64_at RSEGS MV (F + 2040) fl) by (replace (F + 2040) with (F + 2048 - 8) by (clear; lia); exact VFLC).
  assert (ZI : L5KA.zeros_at MV (F / 8 + 2147450892) 34).
  { apply (proj2 (L5A.zeros_at_vis H10 M10 (F / 8 + 2147450892) 34 (PEBHK.avis_sub H10 (F / 8 + HeapIfaceA.SB) 256 (F / 8 + 2147450892) 34 FSV ltac:(unfold HeapIfaceA.SB; lia) ltac:(unfold HeapIfaceA.SB; lia)))).
    replace (F / 8 + 2147450892) with (HeapIfaceA.S (F + 96)) by (unfold HeapIfaceA.S, HeapIfaceA.SB; rewrite E96; lia). apply PEBHK2.zeros_of_shz. exact VI0. }
  assert (ZV1 : L5KA.zeros_at MV 2147612334 1)
    by exact (PMBSK.img_shz_vis L ar C HI LY IL ICok ILY _ _ _ _ _ M10 model10 0x13b570 1 B1 ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(right; left; lia)).
  assert (ZV2 : L5KA.zeros_at MV 2147612337 1)
    by exact (PMBSK.img_shz_vis L ar C HI LY IL ICok ILY _ _ _ _ _ M10 model10 0x13b588 1 B1 ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(right; left; lia)).
  assert (ZV3 : L5KA.zeros_at MV 2147612324 1)
    by exact (PMBSK.img_shz_vis L ar C HI LY IL ICok ILY _ _ _ _ _ M10 model10 0x13b520 1 B1 ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(right; left; lia)).
  assert (FDEF : L5.defined M10 F 2048) by (apply (proj1 (L5A.defined_vis H10 M10 F 2048 FV)); exact VFD).
  assert (AV176 : L5A.avis H10 (F + 176) 8) by (apply (PEBHK.avis_sub H10 F 2048 (F + 176) 8 FV); lia).
  assert (AV192 : L5A.avis H10 (F + 192) 8) by (apply (PEBHK.avis_sub H10 F 2048 (F + 192) 8 FV); lia).
  set (W1 := fun a => F / 8 + 2147450934 <= a < F / 8 + 2147450934 + 3 \/ F + 96 <= a < F + 96 + 8 \/ F + 112 <= a < F + 112 + 8 \/ F + 216 <= a < F + 216 + 8).
  assert (WC1 : forall a, 0 <= a < 2 ^ 64 -> W1 a -> aclientw L ar (X ++ LB) FF' 0 0 a /\ ~ (65536 <= a < 6930432)).
  { intros a Ha Wa. subst W1; cbn beta in Wa. destruct Wa as [Wa|Wa]; split.
    - apply (fframe_shadow_client L ar _ _ 0 0 F 5 (V2 - 160 + 32)). left; reflexivity. change (ff_bytes 5) with 2048.
      unfold in_shadow_of, HeapIfaceA.S. rewrite (proj1 (proj2 F8)). unfold HeapIfaceA.SB. clear - Wa. lia.
    - unfold HeapIfaceA.SB in *. clear - Wa FR. lia.
    - apply (fframe_client L ar _ _ 0 0 F 5 (V2 - 160 + 32)). left; reflexivity. change (ff_bytes 5) with 2048. clear - Wa; lia.
    - clear - Wa FR. lia. }
  assert (PF1 : PEBHK2.pfoot F (V2 - 160) V2 W1) by (intros a Wa; subst W1; cbn beta in Wa; unfold HeapIfaceA.SB; clear - Wa; lia).
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  assert (OA1 : forall o k2, (F + 32 <= o /\ o + k2 <= F + 96) \/ (F + 120 <= o /\ o + k2 <= F + 216) -> PEBHK2.oav W1 o k2).
  { intros o k2 H12 x Hx. subst W1; cbn beta. pose proof (PMKB.S_in_shadow x ltac:(clear - Hx H12 FR; lia)) as SX.
    unfold HeapIfaceA.S, HeapIfaceA.SB, BIGSHADOW_LO, BIGSHADOW_HI in *. split; intros X0; clear - Hx X0 H12 SX FBIG FR FM8 FBD; lia. }
  assert (SH1 : forall x, F + 120 <= x < F + 432 -> ~ W1 (HeapIfaceA.S x)).
  { intros x Hx. subst W1; cbn beta. pose proof (PMKB.S_in_shadow x ltac:(clear - Hx FR; lia)) as SX.
    unfold HeapIfaceA.S, HeapIfaceA.SB, BIGSHADOW_LO, BIGSHADOW_HI in *. intros X0; clear - Hx X0 SX FBIG FR FM8 FBD; lia. }

  assert (FRD : forall M1 : word -> option byte, (forall a, 0 <= a < 2 ^ 64 -> ~ W1 a -> M1 (Z_to_bv 64 a) = M10 (Z_to_bv 64 a)) ->
            forall i, F <= i < F + 2048 -> ~ (F + 96 <= i < F + 104) -> ~ (F + 112 <= i < F + 120) -> ~ (F + 216 <= i < F + 224) -> M1 (Z_to_bv 64 i) = M10 (Z_to_bv 64 i)).
  { intros M1 FR1 i Hi N1 N2 N3. apply FR1; [clear - Hi FR; lia|]. subst W1; cbn beta. unfold HeapIfaceA.SB, BIGSHADOW_LO, BIGSHADOW_HI in *.
    intros [X0|[X0|[X0|X0]]]; [clear - Hi X0 FBIG FR FM8 FBD; lia| exact (N1 ltac:(clear - X0; lia))| exact (N2 ltac:(clear - X0; lia))| exact (N3 ltac:(clear - X0; lia))]. }
  assert (FRS : forall M1 : word -> option byte, (forall a, 0 <= a < 2 ^ 64 -> ~ W1 a -> M1 (Z_to_bv 64 a) = M10 (Z_to_bv 64 a)) ->
            forall a, V2 - 160 <= a < V2 + cls -> M1 (Z_to_bv 64 a) = M10 (Z_to_bv 64 a)).
  { intros M1 FR1 a Ha. apply FR1; [clear - Ha V2R V2S CLS; lia|]. subst W1; cbn beta. unfold HeapIfaceA.SB. intros X0. clear - Ha X0 FCEIL SLO CLS FBD V2R. lia. }
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

  assert (HFIN : forall M1 : word -> option byte, (forall a, 0 <= a < 2 ^ 64 -> ~ W1 a -> M1 (Z_to_bv 64 a) = M10 (Z_to_bv 64 a)) -> mem_grows M10 M1 ->
            L5.u64_at RSEGS M1 (F + 216) 1291616 -> PEBHK5.hfin F M1 s (PM.sm_st sm1)).
  { intros M1 FR1 MGM1 U216. assert (FDEF1 : L5.defined M1 F 2048) by (eapply L5.defined_grows; [exact MGM1| exact FDEF]).
    split; [|split].
    - apply (PEBHK2.vstr_keep_piece L ar C SCFG HI HIok _ _ _ _ _ _ _ F (V2 - 160 + 32) B1 FIN10 FHF (V2 - 160) V2 W1 M10 M1 SLOW SHW FR1 PF1 (F + 32) s INS);
        [clear - FR; lia| clear - FR; lia| apply OA1; lia| exact VS0].
    - apply (PEBHK2.u64_agA M10 M1 (F + 120) 8 (F + 120) _ (PEBHK.agA_frame M10 M1 W1 (F + 120) 8 FR1 ltac:(clear - FR; lia) ltac:(clear - FR; lia) (OA1 (F + 120) 8 ltac:(lia))));
        [lia| lia| lia| lia| exact IH24].
    - apply (PEBHK5.iosb_revptr M10 M1 (F + 216) _ _ (F + 112) (PM.sm_st sm1) IOS).
      + exact U216.
      + intros i Hi. apply (FRD M1 FR1); clear - Hi FR; lia.
      + intros x Hx. apply FR1; [pose proof (PMKB.S_in_shadow x ltac:(clear - Hx FR; lia)) as SX; unfold BIGSHADOW_LO, BIGSHADOW_HI in SX; clear - SX; lia|].
        apply SH1; clear - Hx; lia.
      + apply (L5.defined_sub M1 F 2048 (F + 216) 8 FDEF1); lia.
      + clear - FR; lia.
      + clear - FR; lia. }
  destruct s' as [nt | c nt q].
  -
    destruct IVS as (_ & _ & (Hnt & SB0)).
    assert (SBv : L5.u8_at RSEGS MV (F + 176) (2 * nt))
      by (apply (proj2 (L5A.u8_at_vis H10 M10 (F + 176) (2 * nt) (PEBHK.avis_sub H10 (F + 176) 8 (F + 176) 1 AV176 ltac:(lia) ltac:(lia)) ltac:(clear - FR; lia) ltac:(clear - FR; lia))); exact SB0).
    pose proof (PMF.even_byte nt) as EVB.
    pose proof (PEBCHP4.bhnNs_conc fx10 R10 MV (fun j => match j with 2%nat => V2 | 36%nat => 2 * nt | 40%nat => F | 41%nat => fl | 58%nat => U R10 1 | _ => 0 end)) as PP.
    cbn beta iota in PP.
    feed PP ltac:(first [ asm | apply UR | apply U_to | (clear - V2R; lia) | (clear - FR; lia) | (clear - FLR; lia) | (clear - Hnt; lia) | exact F32
                        | exact VFD | exact VFW | exact VFSW | exact VFLW | exact Q5 | exact Q6 | exact VSB | exact VUAR | exact VIC | exact ZI | exact ZV1 | exact ZV2 | exact ZV3
                        | exact SBv | exact EVB | (unfold PEBCHP4.aligned; exact V2A) ]).
    destruct PP as (fx1 & R1 & M1v & MG1 & sFR & sFZ & (sMS & sKS & sR10 & sR11 & sR12 & sR18 & sU112 & sU216 & sU96 & sSH1 & sSH2 & sSH3 & sD1 & sD2 & sD3 & sD4)).
    apply (apiece L ar C HI LYa HIok _ FF' LK10 cr10 A10 M10 model10 fx10 fx1 R10 0xa9850 R1 0xa98f0 M1v W1 K B1 B2 sMS MG1).
    { intros a Ha Hna. apply sFZ; [exact Ha|..]; intros X0; apply Hna; subst W1; cbn beta; clear - X0; lia. }
    { exact WC1. }
    intros M1 model1 HH1 AM1 MRT1 HID1 VIS1 MGM1 FR1 VV1.
    assert (U216 : L5.u64_at RSEGS M1 (F + 216) 1291616)
      by (apply (PEBHK.u64_vis H10 M1 M1v (F + 216) _ VV1 (PEBHK.avis_sub H10 F 2048 (F + 216) 8 FV ltac:(lia) ltac:(lia)) ltac:(clear - FR; lia) ltac:(clear - FR; lia)); exact sU216).
    subst X. cbn [PM.vs_own app] in BI, B1, INS, KONT, WC1.
    apply (stage10_O fx1 R1 M1 model1 K LK10 cr10 A10 s (PM.sm_st sm1) g).
    + apply (L5AFKR.binv_piece L ar HI M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W _ M10 model10 LK10 cr10 A10 M1 model1 W1 BI HH1 AM1 MRT1 MGM1 FR1).
      intros a Wa. subst W1; cbn beta in Wa. destruct Wa as [Wa|Wa]; [right; right| right; left]; change (ff_bytes 5) with 2048;
        [change (2048 / 8) with 256; unfold HeapIfaceA.SB in *; clear - Wa; lia| clear - Wa; lia].
    + apply (rinvH_ks R R10 R1 (V2 - 160) F 2147450880 PEBCHP4.KS_bhnNs RI sKS); unfold incl; apply L5K.incl_b; vm_compute; reflexivity.
    + exact K0.
    + apply (PEBHK.ls_piece _ M10 M1 W1 FR1); [| exact LS]. intros a Wa. subst W1; cbn beta in Wa. unfold HeapIfaceA.SB in *. clear - Wa FR. lia.
    + exact sR18.
    + rewrite (sKS 20%nat) by inl. exact R20.
    + rewrite (sKS 22%nat) by inl. exact R22.
    + rewrite (sKS 23%nat) by inl. exact R23.
    + rewrite (sKS 24%nat) by inl. exact R24.
    + rewrite (sKS 25%nat) by inl. exact R25.
    + exact (HFIN M1 FR1 MGM1 U216).
    + apply (L5C.u64_at_agree RSEGS M10 M1 (V2 - 144) (F + 32)); [intros i Hi; apply (FRS M1 FR1); clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKa].
    + apply (L5C.u64_at_agree RSEGS M10 M1 (V2 - 136) F); [intros i Hi; apply (FRS M1 FR1); clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKb].
    + exact KONT.
  -
    destruct IVS as (_ & _ & (TW0 & TW8 & TW16 & Hnt & Hc & Hc2 & TBP & _)).
    replace (F + 176 + 16) with (F + 192) in TW16 by (clear; lia).
    assert (Hc64 : 0 <= c + 1 < 2 ^ 64) by (clear - Hc; lia).
    pose proof (PMF.u8_of_u64 RSEGS M10 _ _ Hc64 TW0) as SB0.
    pose proof (PMF.odd_byte c Hc2 ltac:(clear - Hc; lia)) as ODB.
    pose proof (Z.mod_pos_bound (c + 1) 256 ltac:(clear; lia)) as HVB.
    assert (SBv : L5.u8_at RSEGS MV (F + 176) ((c + 1) mod 256))
      by (apply (proj2 (L5A.u8_at_vis H10 M10 (F + 176) _ (PEBHK.avis_sub H10 (F + 176) 8 (F + 176) 1 AV176 ltac:(lia) ltac:(lia)) ltac:(clear - FR; lia) ltac:(clear - FR; lia))); exact SB0).
    assert (TW0v : L5.u64_at RSEGS MV (F + 176) (c + 1)) by (apply (proj2 (L5A.u64_at_vis H10 M10 (F + 176) _ AV176 ltac:(clear - FR; lia) ltac:(clear - FR; lia))); exact TW0).
    assert (TW16v : L5.u64_at RSEGS MV (F + 192) q) by (apply (proj2 (L5A.u64_at_vis H10 M10 (F + 192) _ AV192 ltac:(clear - FR; lia) ltac:(clear - FR; lia))); exact TW16).
    assert (INP : In (q, c) (X ++ LB)) by (subst X; cbn [PM.vs_own app]; left; reflexivity).
    destruct (PEBHK.blk_facts L ar C SCFG HI HIok _ _ _ _ _ _ _ q c B1 INP) as (P0 & _ & _ & _ & _ & P47 & _).
    pose proof (PEBCHP4.bhnNl_conc fx10 R10 MV (fun j => match j with 2%nat => V2 | 36%nat => (c + 1) mod 256 | 37%nat => c + 1 | 38%nat => q
                                                      | 40%nat => F | 41%nat => fl | 58%nat => U R10 1 | _ => 0 end)) as PP.
    cbn beta iota in PP.
    feed PP ltac:(first [ asm | apply UR | apply U_to | (clear - V2R; lia) | (clear - FR; lia) | (clear - FLR; lia) | (clear - HVB; lia) | (clear - Hc64; lia) | (clear - P0 P47 Hc; lia)
                        | exact F32 | exact VFD | exact VFW | exact VFSW | exact VFLW | exact Q5 | exact Q6 | exact VSB | exact VUAR | exact VIC | exact ZI | exact ZV1 | exact ZV2 | exact ZV3
                        | exact SBv | exact TW0v | exact TW16v | exact ODB | (unfold PEBCHP4.aligned; exact V2A) ]).
    destruct PP as (fx1 & R1 & M1v & MG1 & lFR & lFZ & (lMS & lKS & lR1 & lR10 & lR11 & lR12 & lR18 & lU112 & lU216 & lU96 & lSH1 & lSH2 & lSH3 & lD1 & lD2 & lD3 & lD4)).
    apply (apiece L ar C HI LYa HIok _ FF' LK10 cr10 A10 M10 model10 fx10 fx1 R10 0xa9850 R1 0xd9208 M1v W1 K B1 B2 lMS MG1).
    { intros a Ha Hna. apply lFZ; [exact Ha|..]; intros X0; apply Hna; subst W1; cbn beta; clear - X0; lia. }
    { exact WC1. }
    intros M1 model1 HH1 AM1 MRT1 HID1 VIS1 MGM1 FR1 VV1.
    assert (U216 : L5.u64_at RSEGS M1 (F + 216) 1291616)
      by (apply (PEBHK.u64_vis H10 M1 M1v (F + 216) _ VV1 (PEBHK.avis_sub H10 F 2048 (F + 216) 8 FV ltac:(lia) ltac:(lia)) ltac:(clear - FR; lia) ltac:(clear - FR; lia)); exact lU216).
    assert (BI1 : Bv W X M1 model1 LK10 cr10 A10).
    { apply (L5AFKR.binv_piece L ar HI M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W _ M10 model10 LK10 cr10 A10 M1 model1 W1 BI HH1 AM1 MRT1 MGM1 FR1).
      intros a Wa. subst W1; cbn beta in Wa. destruct Wa as [Wa|Wa]; [right; right| right; left]; change (ff_bytes 5) with 2048;
        [change (2048 / 8) with 256; unfold HeapIfaceA.SB in *; clear - Wa; lia| clear - Wa; lia]. }
    assert (RI1 : rinvH R R1 (V2 - 160) F 2147450880) by (apply (rinvH_ks R R10 R1 (V2 - 160) F 2147450880 PEBCHP4.KS_bhnNl RI lKS); unfold incl; apply L5K.incl_b; vm_compute; reflexivity).
    assert (LS1 : PESTA.ls_okA RSEGS AD AAD EE g M1).
    { apply (PEBHK.ls_piece _ M10 M1 W1 FR1); [| exact LS]. intros a Wa. subst W1; cbn beta in Wa. unfold HeapIfaceA.SB in *. clear - Wa FR. lia. }
    pose proof (HFIN M1 FR1 MGM1 U216) as HF1.
    assert (HSTKa1 : L5.u64_at RSEGS M1 (V2 - 144) (F + 32))
      by (apply (L5C.u64_at_agree RSEGS M10 M1 (V2 - 144) (F + 32)); [intros i Hi; apply (FRS M1 FR1); clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKa]).
    assert (HSTKb1 : L5.u64_at RSEGS M1 (V2 - 136) F)
      by (apply (L5C.u64_at_agree RSEGS M10 M1 (V2 - 136) F); [intros i Hi; apply (FRS M1 FR1); clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKb]).

    pose proof BI1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10).
    assert (ASX : L5CA.astk ar M1 (V2 - 160) (PMSPA.pm_scr 0) /\ shadow_zero M1 (V2 - 160 - PMSPA.pm_scr 0) (PMSPA.pm_scr 0 / 8))
      by (eapply PEBHSK.callee_stack; first [exact BI1 | eassumption | lia]).
    destruct ASX as (AS0 & _). change (PMSPA.pm_scr 0) with 12288 in AS0.
    pose proof RI1 as (U2' & U3 & U4 & U8 & U9 & U19 & U21 & U26 & U27).
    unfold PMSPA.opdel_spec, PMSPA.opdel_spec_at in OPD. cbn [pa_opdel PeCLayoutB.CADDR_B] in OPD.
    apply (OPD fx1 R1 M1 model1 K _ FF' LK10 A10 cr10 q c (V2 - 160) 0xa98f0 C1 C2 K0 INP).
    { rewrite L5K.rl10. exact lR10. }
    { rewrite L5K.rl1. exact lR1. }
    { split; [lia| reflexivity]. }
    { rewrite L5K.rl2. exact U2'. }
    { rewrite L5K.rl4. rewrite U4. exact TP. }
    { replace (V2 - 160) with (V2 - 160 - 0) by lia. apply (L5SAR.astk_sub ar M1 M1 (V2 - 160) 12288 0 PMSPA.OPDEL_SCR AS0 (fun _ X0 => X0));
        [lia| unfold PMSPA.OPDEL_SCR, PMSPA.MALLOC_SCR; lia| unfold PMSPA.OPDEL_SCR, PMSPA.MALLOC_SCR; lia| replace (V2 - 160 - 0) with (V2 - 160) by (clear; lia); exact SPA16]. }
    intros fxo Ro Mo modo Ao RPo HPo MRTo INCAo AMo HHo.
    subst X. cbn [PM.vs_own app] in HPo, HHo, BI1, C1, INS.
    rewrite L5ADHR.lb_remove_head in HPo, HHo.
    unfold PMSPA.OPDEL_SCR, PMSPA.MALLOC_SCR in HPo.
    assert (BIo : Bv W (PM.vs_own s) Mo modo LK10 cr10 Ao).
    { apply (L5AFKR.binv_callee L ar C HI HIok M model LB FF LK A _ _ _ _ _ _ _ F fl 5 LK2 M2 model2 cr G W W _ (PM.vs_own s) _ M1 model1 LK10 cr10 A10 Mo modo LK10 cr10 Ao 4096 [] BI1 HPo HHo AMo MRTo INCAo (incl_refl _)).
      - lia.
      - clear - CLS; lia.
      - intros rr a [].
      - intros a _ _ rr [].
      - intros a X0. exact X0. }
    assert (LSo : PESTA.ls_okA RSEGS AD AAD EE g Mo) by (apply (PEBHK.ls_ahpres L C LY g ar _ FF' (V2 - 160) 4096 [] M1 Mo HPo PEBHK.far_nil LS1)).
    assert (FIN1 : In (F, 5, V2 - 160 + 32) (FF' ++ LK10)) by (apply in_or_app; left; left; reflexivity).
    assert (AGo : forall a, V2 - 160 <= a < V2 + cls -> Mo (Z_to_bv 64 a) = M1 (Z_to_bv 64 a)).
    { intros a Ha. apply (proj1 HPo a). split; [clear - Ha V2R V2S CLS; lia| split].
      - apply stack_client; [clear - Ha SLO V2S CLS; lia| clear - Ha; lia].
      - intros rr []. }
    apply (stage10_O fxo Ro Mo modo K LK10 cr10 Ao s (PM.sm_st sm1) g).
    + exact BIo.
    + exact (rinvH_pres R R1 Ro (V2 - 160) F 2147450880 RI1 RPo).
    + exact K0.
    + exact LSo.
    + rewrite (cs_of_preserved R1 Ro 18 RPo) by inl. exact lR18.
    + rewrite (cs_of_preserved R1 Ro 20 RPo) by inl. rewrite (lKS 20%nat) by inl. exact R20.
    + rewrite (cs_of_preserved R1 Ro 22 RPo) by inl. rewrite (lKS 22%nat) by inl. exact R22.
    + rewrite (cs_of_preserved R1 Ro 23 RPo) by inl. rewrite (lKS 23%nat) by inl. exact R23.
    + rewrite (cs_of_preserved R1 Ro 24 RPo) by inl. rewrite (lKS 24%nat) by inl. exact R24.
    + rewrite (cs_of_preserved R1 Ro 25 RPo) by inl. rewrite (lKS 25%nat) by inl. exact R25.
    + eapply PEBHK5.hfin_callee; first [ exact LY | exact HIok | exact C1 | exact HPo | exact HF1 | exact FHF | exact FIN1 | apply PEBHK2.wfi_nil | apply PEBHK2.wapart_nil
        | (left; reflexivity) | (split; reflexivity) | (intros x Hx; right; apply in_or_app; left; exact Hx) | (intros x Hx; apply in_or_app; left; exact Hx) | lia ].
    + apply (L5C.u64_at_agree RSEGS M1 Mo (V2 - 144) (F + 32)); [intros i Hi; apply AGo; clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKa1].
    + apply (L5C.u64_at_agree RSEGS M1 Mo (V2 - 136) F); [intros i Hi; apply AGo; clear - Hi CLS; lia| clear - V2R; lia| clear - V2R; lia| exact HSTKb1].
    + exact KONT.
Qed.
End Stage.
End SCFG_1.
End PEBCH10.

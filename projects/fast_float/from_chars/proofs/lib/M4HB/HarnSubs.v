(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics State Run Specs Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.fast_float.from_chars.images Require Import AsanUbsan.
From OSSVerify.Proofs.fast_float.from_chars.lib.Common Require ShapeSet RealizesCfg AsanAcct FxLin FxCore FxSound FxStep.
From OSSVerify.Proofs.fast_float.from_chars.lib.Common Require FxLoop.
From OSSVerify.Proofs.fast_float.from_chars.lib.Common Require FxImg FxSubst FxLoop FxPlan FxFrame FxFacts FxEcall FxEnt FxCall.
Import OSSVerify.Proofs.fast_float.from_chars.lib.Common.ShapeSet OSSVerify.Proofs.fast_float.from_chars.lib.Common.RealizesCfg OSSVerify.Proofs.fast_float.from_chars.lib.Common.AsanAcct OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxLin OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxCore OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxSound OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxStep OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxLoop.FxExplore OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxImg OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxSubst OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxLoop OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxPlan OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxFrame OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxFacts OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxEcall OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxEnt OSSVerify.Proofs.fast_float.from_chars.lib.Common.FxCall.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXC Require FxBacking FxChDen FxChNull FxChain.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXC Require FxChain.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXC Require FxWvC FxChEntM FxChSubst FxChMain FxChFam.
Import OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxBacking OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChDen OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChNull OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChain OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChain.FxChSys OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxWvC OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChEntM OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChSubst OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChMain OSSVerify.Proofs.fast_float.from_chars.lib.FXC.FxChFam.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanImgScan AsanImg AsanTbl AsanTblM AsanTblMd AsanEntry AsanPlan AsanStart AsanFinC.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanTMain2.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanEntry.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanTMain2.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanMainSF.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXGB Require AsanMainSF AsanMainWF.
Import OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanImgScan OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanImg OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanTbl OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanTblM OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanTblMd OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanEntry OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanPlan OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanStart OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanFinC OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanTMain2.AsanShort OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanEntry.AsanSegs OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanTMain2 OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanMainSF.AsanSpecF OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanMainSF OSSVerify.Proofs.fast_float.from_chars.lib.FXGB.AsanMainWF.
From OSSVerify.Proofs.fast_float.from_chars.lib Require Import AAC.AcAst AACB.AcHA AACB.AcFam AACB.AcSubst AACB.AcSubstR AACB.AcPri AACB.AcFam2 AACB.AcFam3 AACB.AcMALlib.
From OSSVerify.Proofs.fast_float.from_chars.lib Require Import FXDB.FxMchr FXDB.AsanQcsX FXDB.AsanPNodes FXD.FxPNodesX FXDB.AsanBodyE FXDB.AsanBNodes.
From OSSVerify.Proofs.fast_float.from_chars.lib Require M4H.M4Pure M4HB.HarnFam M4HB.HarnChain M4HB.HarnEnt M4HB.HarnDev M4HB.HarnSubCh M4HB.HarnMain M4HB.HarnCertFam M4HB.HarnCertLib M4HB.HarnPM2 M4HB.HPFP M4HB.HPTH M4HB.HPFHARN M4HB.HarnPrepCert M4HB.HarnCrlsCert_G M4HB.HarnCrlsSub_G.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXDB Require AsanCallTP.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXDB Require AsanCallTP.
From OSSVerify.Proofs.fast_float.from_chars.lib.M4HB Require HarnMidCert HarnMainCert.
Import OSSVerify.Proofs.fast_float.from_chars.lib.M4H.M4Pure OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnFam OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnChain OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnEnt OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnDev OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnSubCh OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnMain OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnCertFam OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnCertLib OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnPM2 OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HPFP OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HPTH OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HPFHARN OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnPrepCert OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnCrlsCert_G OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnCrlsSub_G OSSVerify.Proofs.fast_float.from_chars.lib.FXDB.AsanCallTP.HPMT OSSVerify.Proofs.fast_float.from_chars.lib.FXDB.AsanCallTP.HPMF OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnMidCert OSSVerify.Proofs.fast_float.from_chars.lib.M4HB.HarnMainCert.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* [comment removed for export] *)
Lemma some_inj4 : forall {A B C D : Type} (a a' : A) (b b' : B) (c c' : C) (d d' : D),
  Some (a, b, c, d) = Some (a', b', c', d') -> a = a' /\ b = b' /\ c = c' /\ d = d'.
Proof. intros A B C D a a' b b' c c' d d' H. inversion H. repeat split; reflexivity. Qed.

Section HarnSubs.
Variable cfg : SpuriousCfg.
Hypothesis Hoff : sc_alloc cfg = false.
Hypothesis Hanode3 : forall nk, anode_ok ASEGS cfg LIM (AcFam3.apost_alloc3 LIM) awf HA nk.
Hypothesis Hshm : forall model0 mem0 E S M ms model a, DEN ASEGS LIM model0 mem0 E S M ms model -> HA_on E M a mem0 -> a_pri a <> [] ->
  forall c, In c CLS -> 1 <= z_j (pden E a) c ->
  forall x, z_sh (pden E a) + 536870912 * c <= x < z_sh (pden E a) + 536870912 * c + 32768 ->
  rd1 ASEGS (mrestrict (Hof E M model) (ms_mem ms)) (Z_to_bv 64 x) <> None.
Hypothesis Hcons : Forall (con_ok ASEGS) CONS.

#[using="Hanode3 Hshm Hcons"] Theorem harn_prep_sub_ok : sub_ok ASEGS cfg LIM awf HA ENT_S ENT_M ENT_A PREP_FINS.
Proof. LiaFast.lf_pins (fun (Hanode3 Hshm Hcons : LiaFast.U) => LiaFast.u0).
  refine (sub_ok_of_PCHK cfg Hanode3 Hshm Hcons [] _ HARN_PREP ENT_S ENT_M ENT_A PREP_FINS prep_cert).
  intros j T MT aT fins H. destruct j; discriminate H.
Qed.
#[using="Hanode3 Hshm Hcons"] Lemma mid_subs_ok : forall j T MT aT fins, nth_error MID_SUBS j = Some (T, MT, aT, fins) -> sub_ok ASEGS cfg LIM awf HA T MT aT fins.
Proof. LiaFast.lf_pins (fun (Hanode3 Hshm Hcons : LiaFast.U) => LiaFast.u0).
  intros j T MT aT fins H.
  destruct j as [|j]; cbn [nth_error MID_SUBS] in H; try (destruct j; discriminate H); apply some_inj4 in H; destruct H as (<- & <- & <- & <-).
  exact (crls_sub_ok_G cfg Hanode3 Hshm Hcons).
Qed.
(* [comment removed for export] *)
#[using="Hanode3 Hshm Hcons"] Theorem mid_sub_ok : sub_ok ASEGS cfg LIM awf HA HPMT_S HPMT_M HPMT_A MID_FINS.
Proof. LiaFast.lf_pins (fun (Hanode3 Hshm Hcons : LiaFast.U) => LiaFast.u0).
  exact (sub_ok_of_PCHK cfg Hanode3 Hshm Hcons MID_SUBS mid_subs_ok MID_CH HPMT_S HPMT_M HPMT_A MID_FINS mid_cert).
Qed.
#[using="Hanode3 Hshm Hcons"] Lemma harn_subs_ok : forall j T MT aT fins, nth_error HARN_SUBS j = Some (T, MT, aT, fins) -> sub_ok ASEGS cfg LIM awf HA T MT aT fins.
Proof. LiaFast.lf_pins (fun (Hanode3 Hshm Hcons : LiaFast.U) => LiaFast.u0).
  intros j T MT aT fins H.
  destruct j as [|j]; cbn [nth_error HARN_SUBS] in H; try (destruct j; discriminate H); apply some_inj4 in H; destruct H as (<- & <- & <- & <-).
  exact mid_sub_ok.
Qed.
#[using="Hanode3 Hshm Hcons"] Theorem harn_sub_ok : sub_ok ASEGS cfg LIM awf HA HPTH_S HPTH_M HPTH_A HARN_FINS.
Proof. LiaFast.lf_pins (fun (Hanode3 Hshm Hcons : LiaFast.U) => LiaFast.u0).
  exact (sub_ok_of_PCHK cfg Hanode3 Hshm Hcons HARN_SUBS harn_subs_ok HARN_CH HPTH_S HPTH_M HPTH_A HARN_FINS harn_cert).
Qed.
End HarnSubs.
(* [comment removed for export] *)

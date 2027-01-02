(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatSim S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S8.ArtBridge S9.EbrInv S9.EbrFsInv S9.EbrFsInvLaws
     S8.HeapIfaceAEx S9.EbrIfaceInst S9.EbrWrapAnn.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation ASEGS := AsanUbsan.M.loaded_segments.

Lemma lit_7cbd8 : Z_to_bv 64 0x7cc28 = (0x7cc28%bv : word). Proof. apply bv_eq. reflexivity. Qed.

Section Inst.
Variables MAPS0 RESV0 NOACC0 : list (word * word).
Variables BASE BUDGET : Z.
Variable rn : art_run.
Variable scfg : SpuriousCfg.
Hypothesis Hwx : wx_segs_nowrap ASEGS.
Hypothesis Htp : rn_tp rn = 0x67a180.
#[local] Abbreviation HI := (art_iface art_fsg MAPS0 RESV0 NOACC0 BASE BUDGET art_fsinv rn).

#[using="Hwx Htp"] Theorem art_inst_annotate : HAJ.annotate_spec art_L (rn_ar rn) scfg HI 0x7cc28 2304.
Proof.
  intros fx R M model LB FF LK cr A K b c u u' sp INV Hh HMI H10 H11 H12 H13 Hin Hb16 Hu Hu' ANN H4 Hret AST K0 POST.
  cbn [art_L hl_segs hl_tp] in *. rewrite lit_7cbd8. rewrite <- Htp in H4.
  apply (art_wrap_annotate MAPS0 RESV0 NOACC0 BASE BUDGET rn scfg Hwx art_L eq_refl eq_refl eq_refl (fx := fx)
           R M model LB FF LK cr A K b c u u' INV Hh HMI H10 H11 H12 H13 Hin Hb16 Hu Hu' ANN H4 Hret AST K0).
  intros R' M' model' A' RP AN FR SD SC RT INC MI' RI'. exact (POST fx R' M' model' A' RP AN FR SD SC RT INC MI' RI').
Qed.
End Inst.

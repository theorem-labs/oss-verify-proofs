(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: its modules F0T_aTCe, F0T_aLTCf and F0T_aTCf are now in MallocB/m6a.v, MallocB/m6b.v and MallocB/m6c.v, so that the three compile side by side; it requires those files and keeps the modules under the same names. *)
(* [comment removed for export] *)
Local Set Warnings "-require-in-module".
(* [comment removed for export] *)
From Stdlib Require ZArith List Bool Lia NArith PArith.
From stdpp Require bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.tinyobjloader.fuzz_tobj_c.images Require AsanUbsan.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_top l3 m2.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require m6a m6b m6c.

(* [comment removed for export] *)
Module F0T_hxNT.


From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require TermBlob.
#[local] Ltac2 tbs__ () := ["@Corelib.Numbers.BinNums"; "Z"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells"; "in_rangesZ"; "cst_ok"; "xgl_ok"; "@Corelib.Init.Datatypes"; "list"; "prod"; "true"; "@Corelib.Init.Logic"; "False"; "and"; "not"; "or"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild"; "IMG_F"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_cNT"; "Erc_NT"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Inv"; "IA_BEG"; "IA_END"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8"; "QRD_img"; "@Stdlib.ZArith.BinInt.Z"; "le"; "lt"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_skeln"; "HBIGNET_stmt"; "HBIGNT_stmt"].
#[local] Ltac2 tb__ s := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib.TermBlob.dec2 (tbs__ ()) s.
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3 Require Import SymState SymStep SymEntail.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A Require Import StepA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require RtCells Iface F0A_rebuild InvQ8 F0A_skeln.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kf.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_hbN_cert.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kx.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require le.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kv.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lg.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kk.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ln.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lu.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Iface OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_skeln OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_cNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0A_hbN_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_hbN_cert OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kx.F0T_hbNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.le.F0A_hbN_entry OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kv.F0A_hbN_scand OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lg.F0A_hbN_disj OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kk.F0A_hbN_qsz OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kv.F0A_hbN_du OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ln.F0T_hbN_exit OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lu.F0T_hbN_asm.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i0.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ih.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kf.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.IfaceTol OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.UnwT_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_skeln.
Import ListNotations.
Open Scope Z_scope.
Ltac vmc := match goal with |- _ = ?b => vm_cast_no_check (eq_refl b) end.
Lemma E_N0_eq : Erc_NT = E_NT. Proof. Time vmc. Qed.
Lemma CF_N0_1 : hbcertF 0 1 E_NT FAM_N0_1.
Proof.
  constructor.
  - rewrite <- E_N0_eq. exact FAM_N0_1_ok.
  - Time vmc.
  - split; vmc.
  - split; vmc.
  - constructor. Time vmc.
Qed.
Lemma CV_N0_1L : hbcertV 0 1 true FAM_N0_1 VAR_N0_1L.
Proof.
  constructor.
  - exact VAR_N0_1L_ok.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - Time vmc.
  - Time vmc.
  - constructor; vmc.
Qed.
Lemma CV_N0_1M : hbcertV 0 1 false FAM_N0_1 VAR_N0_1M.
Proof.
  constructor.
  - exact VAR_N0_1M_ok.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - Time vmc.
  - Time vmc.
  - constructor; vmc.
Qed.
Lemma CF_N0_2 : hbcertF 0 2 E_NT FAM_N0_2.
Proof.
  constructor.
  - rewrite <- E_N0_eq. exact FAM_N0_2_ok.
  - Time vmc.
  - split; vmc.
  - split; vmc.
  - constructor. Time vmc.
Qed.
Lemma CV_N0_2L : hbcertV 0 2 true FAM_N0_2 VAR_N0_2L.
Proof.
  constructor.
  - exact VAR_N0_2L_ok.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - Time vmc.
  - Time vmc.
  - constructor; vmc.
Qed.
Lemma CV_N0_2M : hbcertV 0 2 false FAM_N0_2 VAR_N0_2M.
Proof.
  constructor.
  - exact VAR_N0_2M_ok.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - constructor. Time vmc.
  - Time vmc.
  - Time vmc.
  - constructor; vmc.
Qed.
Lemma TAG_N0_ok : hbtag_ok 0 true E_NT.
Proof. intros f FA. cbn [fam_allowed] in FA. destruct FA as [FA|FA]; subst f; [exists FAM_N0_1; split; [exact CF_N0_1 | intros [|]; [exists VAR_N0_1L; exact CV_N0_1L | exists VAR_N0_1M; exact CV_N0_1M]] | exists FAM_N0_2; split; [exact CF_N0_2 | intros [|]; [exists VAR_N0_2L; exact CV_N0_2L | exists VAR_N0_2M; exact CV_N0_2M]]]. Qed.
Theorem HBIGN_NT : ltac2:(tb__ "0|1|
S4S5S0S0A2A1M0G0S2R2A1S3R2A1S0S1R5R1A2SaS1SbR2A2S8S10SdR2A2S11R2SeA2A2A2S7F_;F_;Fa;S0S1R6R1A2S9SfR2A1A1F_;Fa;S13R6R5S6ScA4F_;F_;F_;F_;FXGL;FCST;").
Proof. intros CST XGL H1 H2 H3 H4. rewrite E_N0_eq. exact (hb_tag CST XGL H1 H2 H3 H4 true E_NT TAG_N0_ok). Qed.
Theorem HBIGNE_NT : ltac2:(tb__ "0|1|
S4S5S0S0A2A1M0G0S2R2A1S3R2A1S0S1R5R1A2SaS1SbR2A2S8S10SdR2A2S11R2SeA2A2A2S7F_;F_;Fa;S0S1R6R1A2S9SfR2A1A1F_;Fa;S12R6R5S6ScA4F_;F_;F_;F_;FXGL;FCST;").
Proof. intros CST XGL H1 H2 H3 H4. rewrite E_N0_eq. exact (hb_tagE CST XGL H1 H2 H3 H4 true E_NT TAG_N0_ok). Qed.
End F0T_hxNT.

(* [comment removed for export] *)
Module F0T_aTCe := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6a.F0T_aTCe.

(* [comment removed for export] *)
Module F0T_aLTCf := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6b.F0T_aLTCf.

(* [comment removed for export] *)
Module F0T_aTCf := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6c.F0T_aTCf.

(* [comment removed for export] *)
Module F0T_top.

From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require TermBlob.
#[local] Ltac2 tbs__ () := ["@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.CertStackFree"; "segsA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Iface"; "AE_A"; "KcA"; "Kc_ok"; "JL_free"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SoundA"; "SPA"; "liftKA"; "ok_frameA"; "@Corelib.Init.Datatypes"; "list"; "cons"; "nil"; "pair"; "prod"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3.SymState"; "valuation"; "rw"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.IfaceTol"; "Pre_free_tolI"; "J_free_tol_pre"; "L_free_tol"; "Pre_free_tol"; "free_tol_contract"; "free_tol_contract_ex"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Model"; "AA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.UnwT_node"; "J_free_tol_preT"; "@stdpp.bitvector.definitions"; "bv"; "bv_unsigned"; "@Corelib.Init.Logic"; "and"; "not"; "False"; "or"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells"; "in_rangesZ"; "@Corelib.Numbers.BinNums"; "Z"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw.Safety"; "world"; "etriple"; "triple"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_top"; "QFTT"; "C_q1c"; "armTE_stmt"; "armT_stmt"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Inv"; "AInvA"; "IA_BEG"; "IA_END"; "@Stdlib.ZArith.BinInt.Z"; "le"; "lt"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.StepA"; "axst"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SummaryA"; "jpostA"; "LQPA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SysCallA"; "ok_pframeA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Geometry"; "kQuarantineMax"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3.ExampleMemcpy"; "NF"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild"; "IMG_F"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_top"; "qcondC"; "top_pure"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8"; "QRD_img"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SegD_wf"; "dfp_static"].
#[local] Ltac2 tb__ s := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib.TermBlob.dec2 (tbs__ ()) s.
From Stdlib Require Import ZArith NArith List Bool PArith Lia.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.tinyobjloader.fuzz_tobj_c.images Require Import AsanUbsan.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw Require Import Safety.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3 Require Import SymState SymStep SymEntail SymFrame SymCFG SymCall SymSummary Glue3 ExampleMemcpy.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A Require Import Virt StepA SoundA EntailA CFGA GlueA SummaryA SysCallA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B Require Import ImageFacts.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require Geometry Budget Model RtCells Iface Inv InvLaws.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i0.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i1.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i2.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require SpineMallocI.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require it.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require SegD_wf DepotCall TopGlueA.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Geometry OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Budget OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Model OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Iface OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Inv OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvLaws OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.CertStackFree OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i1.CertStackMalloc OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i2.CertFreeNull OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SpineMallocI OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.it.SpineMallocS5 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SegD_wf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.DepotCall OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.TopGlueA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i7.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_skel.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ic.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iy.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ih.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_instok F0A_rebuild.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require k3.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kg.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require InvQ8 F0A_drain.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ix.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_top.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i7.F0A_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_skel OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ic.F0A_cls OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iy.F0A_inst OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.F0A_laws OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_instok OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.k3.F0A_depot OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kg.F0A_asm OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_drain OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.F0A_bigno OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_top.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require m5.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i0.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ih.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ix.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require km.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ke.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require jv.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.IfaceTol OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.UnwT_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.UnwT_node OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.km.F0T_depotG OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0T_asm OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.jv.F0T_minit OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0T_masm.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j3.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j7.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require l3.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j6.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ll.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j2.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iu.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lf.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lm.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j7.F0T_iTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l3.F0T_aTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_bTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ll.F0T_mTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j2.F0T_cLTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_iLTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l3.F0T_aLTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iu.F0T_bLTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lf.F0T_mLTA OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j7.F0T_iTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lf.F0T_aTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_bTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lm.F0T_mTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j2.F0T_cLTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_iLTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l3.F0T_aLTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iu.F0T_bLTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lf.F0T_mLTBe OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j7.F0T_iTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lf.F0T_aTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_bTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lm.F0T_mTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j7.F0T_iLTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l3.F0T_aLTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j6.F0T_bLTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ll.F0T_mLTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ll.F0T_mLTBf.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kf.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kt.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require m2.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_skeln OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_cNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kt.F0T_aNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_hxNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kf.F0T_cLNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kt.F0T_aLNT OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m2.F0T_hxLNT.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lr.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require m3.
Import ListNotations.
Close Scope bv_scope.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition QFTT (CST XGL : list (Z * Z)) (A : AA) (Kc : KcA) (rho : valuation) (tp : list word) : assn := ltac2:(tb__ "0|1|
S2dS0S30Vrho;Vtp;S9ScS2bS2cA2M0SbS2bS2cS11S1A1S4S26S0A1VCST;VXGL;VA;VKc;A5A4SaG0A1A3A5").

Definition armT_stmt (CST XGL : list (Z * Z)) (C : AA -> valuation -> Prop) : Prop := ltac2:(tb__ "0|0|
S1fOF_;S15S2SdS8S17Q40A1A1S3R3A1S7S0R6S6R4A1A3S2eS0R7S6R5A1A3VC;R7R5A2S21S0R9S5S0S16R8R7A2SfS1A1R6R5A5S22VCST;VXGL;R8R7R6R5A6A4F_;F_;F_;F_;Ftp;Frho;FKc;FA;Fok;").
Definition armTE_stmt (CST XGL : list (Z * Z)) (C : AA -> valuation -> Prop) : Prop := ltac2:(tb__ "0|0|
S15S2SdS8S17Q40A1A1S3R3A1VC;R5R3A2S20S0S5S0S16R6R5A2SfS1A1R4R3A5S22VCST;VXGL;R6R5R4R3A6A3F_;F_;Ftp;Frho;FKc;FA;").
Definition C_q1c (A : AA) (rho : valuation) : Prop := ltac2:(tb__ "0|0|
S19S29S18Q40SeVrho;PdA2A2S2fA2S32VA;A1A2").
Definition C_big (A : AA) (rho : valuation) : Prop := ltac2:(tb__ "0|0|
S2aS2fS18Q40SeVrho;PdA2A2A2").

Lemma top_pure_T : ltac2:(tb__ "0|0|
S15S2SdS8S17Q40A1A1S1fS5S0S16R5R4A2SfS1A1R3R2R1A6S33R6R4A2F_;Fw;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp w [_ [HJ _]]. destruct HJ as (HA & _ & HL & _). unfold top_pure. cbn zeta.
  assert (HC : blk_cls (bv_unsigned (rw rho 12%positive)) (bv_unsigned (rw rho 13%positive))).
  { pose proof HA as (_ & _ & _ & HRest & _). destruct HRest as (Hsep & _). destruct (Hsep _ _ HL) as (_ & _ & _ & _ & _ & _ & _ & S8). exact S8. }
  split; [exact HL|]. split; [exact HC|]. exact (qcond_cases A rho tp _ _ _ HA HL HC).
Qed.

Lemma SPA_free_tol_T : ltac2:(tb__ "0|0|
S15S2SdS8S17Q40A1A1S1fS5S0S10S0S26S0A1R5R4A4S12S1A1R3R2R1A6S5S0S16R6R5A2SfS1A1R4R3R2A6F_;Fw;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp w [Hsm ((HA & HU & HIn & HK & HT & HBud & HV) & HKM & HP)].
  destruct (pub_window segsA rho tp free_depth (Pre_free_tol AE_A) w ([mkObj (SVar 12) (SLit 0) (SVar 13) [] DUnknown] ++ A_globals) tol_facts
              ltac:(unfold free_depth; lia) Hsm eq_refl eq_refl) as (Wlo & Wneg & Wf).
  split.
  - eapply smatchA_drop_top; [exact Hsm | reflexivity | reflexivity | reflexivity |].
    intros p Hp. unfold Pre_free_tol, Pre_free_tolI in Hp |- *. cbn [ax_S mkA ss_facts] in Hp |- *. unfold pub_facts in *.
    rewrite ?in_app_iff in Hp. rewrite ?in_app_iff. tauto.
  - split; [|split; [exact HKM|]].
    + split; [exact HA|]. split; [exact HU|]. split; [exact HIn|]. split; [exact HK|]. split; [exact HT|]. split; [exact HBud|].
      exact (top_high_of_factsA A rho Wf Wlo Wneg HV).
    + unfold HB in HP. unfold top_var in HV. rewrite HV in HP. exact HP.
Qed.

Section FTopT.
Variables CST XGL : list (Z * Z).
Hypothesis HCST : cst_ok CST.
Hypothesis HXGL : xgl_ok XGL.
Hypothesis HCSTF : ltac2:(tb__ "0|0|
S1eS1dVCST;R1A2S1cS1dS31R2A2S19S29S27R2A2S2aR2S28A2A2A2S1bF_;F_;Fa;").
Hypothesis HCSTD : ltac2:(tb__ "0|0|
S1eS1dVCST;R1A2S1aS35R2A1A1F_;Fa;").
Hypothesis HCSTQ : ltac2:(tb__ "0|0|
S1eS1dVCST;R1A2S1aS34R2A1A1F_;Fa;").
Hypothesis HCST2 : ltac2:(tb__ "0|0|
S1eS1dVCST;R1A2S19S1aS19S29S27R2A2S2aR2S28A2A2A1S1aS19S29Z17db48R2A2S2aR2Z17db4cA2A2A1A2F_;Fa;").
Hypothesis HSEG : segD_T_stmt.     Hypothesis HSEGE : segD_TE_stmt.
Hypothesis HGEO : geomT_stmt.

Lemma HQ1C_T : ltac2:(tb__ "0|0|
S25VCST;VXGL;S23A3").
Proof.
  intros ok A Kc rho tp HK HF HP [Hn QC].
  apply (triple_pre_pure segsA ok _ _ (top_pure A rho /\ exists tp0 md0, AInvA segsA A rho tp0 md0)).
  { intros w Hw. split; [exact (top_pure_T A Kc rho tp w Hw)|]. destruct Hw as [_ [HJ _]]. destruct HJ as (HA & _). exists tp, (cfg_model (w_cfg w)). exact HA. }
  intros ((HL & HC & _) & tp0 & md0 & HA0).
  destruct (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lr.F0A_asmC.qcondC_split A rho tp0 md0 HA0 QC) as [QCx|QCx]; destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m3.F0T_aLTCe.free_lo_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCe.free_hi_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m3.F0T_aLTCe.free_lo_ia0_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCe.free_hi_ia0_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aLTCf.free_lo_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCf.free_hi_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aLTCf.free_lo_ia0_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCf.free_hi_ia0_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
Qed.
Lemma HQ1CE_T : ltac2:(tb__ "0|0|
S24VCST;VXGL;S23A3").
Proof.
  intros A Kc rho tp HK [Hn QC].
  apply (etriple_pre_pure segsA _ _ (top_pure A rho /\ exists tp0 md0, AInvA segsA A rho tp0 md0)).
  { intros w Hw. split; [exact (top_pure_T A Kc rho tp w Hw)|]. destruct Hw as [_ [HJ _]]. destruct HJ as (HA & _). exists tp, (cfg_model (w_cfg w)). exact HA. }
  intros ((HL & HC & _) & tp0 & md0 & HA0).
  destruct (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lr.F0A_asmC.qcondC_split A rho tp0 md0 HA0 QC) as [QCx|QCx]; destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m3.F0T_aLTCe.efree_lo_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCe.efree_hi_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m3.F0T_aLTCe.efree_lo_ia0_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCe.efree_hi_ia0_Ce_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aLTCf.efree_lo_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCf.efree_hi_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aLTCf.efree_lo_ia0_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6.F0T_aTCf.efree_hi_ia0_Cf_T CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii QCx Hn (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
Qed.

Lemma free_tol_top : ltac2:(tb__ "0|0|
S1fOF_;S15S2SdS8S17Q40A1A1S3R3A1S7S0R6S6R4A1A3S2eS0R7S6R5A1A3S21S0R8S5S0S16R7R6A2SfS1A1R5R4A5S22VCST;VXGL;R7R6R5R4A6A4F_;F_;F_;Ftp;Frho;FKc;FA;Fok;").
Proof.
  intros ok A Kc rho tp HK HF HP.
  apply (triple_pre_pure segsA ok _ _ (top_pure A rho)); [intros w Hw; exact (top_pure_T A Kc rho tp w Hw)|].
  intros (HL & HC & QCs).
  destruct (Z_le_gt_dec (bv_unsigned (rw rho 13%positive)) kQuarantineMax) as [Hn|Hbig]; [destruct QCs as [QC|[QC|[QC|QC]]] | clear QCs; apply Z.gt_lt in Hbig].
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (free_lo_LTA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_LTA _ big_fact_LTA HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_TA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_TA _ big_fact_TA HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_lo_ia0_LTA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_LTA _ big_fact_LTA HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_ia0_TA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_TA _ big_fact_TA HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (free_lo_LTBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_LTBe _ big_fact_LTBe HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_TBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_TBe _ big_fact_TBe HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_lo_ia0_LTBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_LTBe _ big_fact_LTBe HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_ia0_TBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_TBe _ big_fact_TBe HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (free_lo_LTBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_LTBf _ big_fact_LTBf HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_TBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun t jv HTJ HJM HR => contF_small 0 UStopLe false _ ok A Kc rho _ Ebg_TBf _ big_fact_TBf HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_lo_ia0_LTBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_LTBf _ big_fact_LTBf HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
    * exact (free_hi_ia0_TBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => contF_small 0 UStopLe false _ ok (set_inited A) Kc rho2 _ Ebg_TBf _ big_fact_TBf HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sum_all ok Kc HK HF HP)).
  - exact (HQ1C_T ok A Kc rho tp HK HF HP (conj Hn QC)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    + exact (free_lo_N_T CST XGL HCST HXGL HCSTD HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii Hbig (fun t jv HTJ HJM HR => HBIGN_LNT CST XGL HCST HXGL HCSTF HCSTQ ok A Kc rho tp _ _ t jv _ HK HF HP eq_refl eq_refl HL HLO Hii Hbig HTJ HR HJM (fun a H => H))).
    + exact (free_hi_N_T CST XGL HCST HXGL HCSTD HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii Hbig (fun t jv HTJ HJM HR => HBIGN_NT CST XGL HCST HXGL HCSTF HCSTQ ok A Kc rho tp _ _ t jv _ HK HF HP eq_refl eq_refl HL HHI Hii Hbig HTJ HR HJM (fun a H => H))).
    + exact (free_lo_ia0_N_T CST XGL HCST HXGL HCSTD HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HLO Hii Hbig (fun rho2 t jv ML HTJ HJM HR => HBIGN_LNT CST XGL HCST HXGL HCSTF HCSTQ ok (set_inited A) Kc rho2 tp _ _ t jv _ HK HF HP (proj1 (mid_link_pn A rho rho2 _ _ t jv ML)) (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)) HL HLO eq_refl Hbig HTJ HR HJM (fun a H => H))).
    + exact (free_hi_ia0_N_T CST XGL HCST HXGL HCSTD HCST2 HSEG HGEO ok A Kc rho tp HK HF HP HHI Hii Hbig (fun rho2 t jv ML HTJ HJM HR => HBIGN_NT CST XGL HCST HXGL HCSTF HCSTQ ok (set_inited A) Kc rho2 tp _ _ t jv _ HK HF HP (proj1 (mid_link_pn A rho rho2 _ _ t jv ML)) (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)) HL HHI eq_refl Hbig HTJ HR HJM (fun a H => H))).
Qed.
Lemma efree_tol_top : ltac2:(tb__ "0|0|
S15S2SdS8S17Q40A1A1S3R3A1S20S0S5S0S16R5R4A2SfS1A1R3R2A5S22VCST;VXGL;R5R4R3R2A6A3F_;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp HK.
  apply (etriple_pre_pure segsA _ _ (top_pure A rho)); [intros w Hw; exact (top_pure_T A Kc rho tp w Hw)|].
  intros (HL & HC & QCs).
  destruct (Z_le_gt_dec (bv_unsigned (rw rho 13%positive)) kQuarantineMax) as [Hn|Hbig]; [destruct QCs as [QC|[QC|[QC|QC]]] | clear QCs; apply Z.gt_lt in Hbig].
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (efree_lo_LTA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_LTA _ big_fact_LTA HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_TA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_TA _ big_fact_TA HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_lo_ia0_LTA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_LTA _ big_fact_LTA HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_ia0_TA CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_TA _ big_fact_TA HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (efree_lo_LTBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_LTBe _ big_fact_LTBe HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_TBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_TBe _ big_fact_TBe HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_lo_ia0_LTBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_LTBe _ big_fact_LTBe HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_ia0_TBe CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_TBe _ big_fact_TBe HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    * exact (efree_lo_LTBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_LTBf _ big_fact_LTBf HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_TBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun t jv HTJ HJM HR => econtF_small 0 UStopLe false _ A Kc rho _ Ebg_TBf _ big_fact_TBf HR Hn) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_lo_ia0_LTBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_LTBf _ big_fact_LTBf HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
    * exact (efree_hi_ia0_TBf CST XGL HCST HXGL HCSTF HCSTD HCSTQ HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii QC (fun rho2 t jv ML HTJ HJM HR => econtF_small 0 UStopLe false _ (set_inited A) Kc rho2 _ Ebg_TBf _ big_fact_TBf HR (eq_ind_r (fun z => z <= kQuarantineMax) Hn (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)))) (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m5.SegQ3_close.drain_sumE_all Kc HK)).
  - exact (HQ1CE_T A Kc rho tp HK (conj Hn QC)).
  - destruct (aa_internal_inited A) eqn:Hii; destruct HC as [HLO|HHI].
    + exact (efree_lo_N_T CST XGL HCST HXGL HCSTD HSEGE HGEO A Kc rho tp HK HLO Hii Hbig (fun t jv HTJ HJM HR => HBIGNE_LNT CST XGL HCST HXGL HCSTF HCSTQ A Kc rho tp _ _ t jv _ HK eq_refl eq_refl HL HLO Hii Hbig HTJ HR HJM (fun a H => H))).
    + exact (efree_hi_N_T CST XGL HCST HXGL HCSTD HSEGE HGEO A Kc rho tp HK HHI Hii Hbig (fun t jv HTJ HJM HR => HBIGNE_NT CST XGL HCST HXGL HCSTF HCSTQ A Kc rho tp _ _ t jv _ HK eq_refl eq_refl HL HHI Hii Hbig HTJ HR HJM (fun a H => H))).
    + exact (efree_lo_ia0_N_T CST XGL HCST HXGL HCSTD HCST2 HSEGE HGEO A Kc rho tp HK HLO Hii Hbig (fun rho2 t jv ML HTJ HJM HR => HBIGNE_LNT CST XGL HCST HXGL HCSTF HCSTQ (set_inited A) Kc rho2 tp _ _ t jv _ HK (proj1 (mid_link_pn A rho rho2 _ _ t jv ML)) (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)) HL HLO eq_refl Hbig HTJ HR HJM (fun a H => H))).
    + exact (efree_hi_ia0_N_T CST XGL HCST HXGL HCSTD HCST2 HSEGE HGEO A Kc rho tp HK HHI Hii Hbig (fun rho2 t jv ML HTJ HJM HR => HBIGNE_NT CST XGL HCST HXGL HCSTF HCSTQ (set_inited A) Kc rho2 tp _ _ t jv _ HK (proj1 (mid_link_pn A rho rho2 _ _ t jv ML)) (proj2 (mid_link_pn A rho rho2 _ _ t jv ML)) HL HHI eq_refl Hbig HTJ HR HJM (fun a H => H))).
Qed.

Theorem free_tol_contract_B : ltac2:(tb__ "0|0|
S13S0S1S26S0A1VCST;VXGL;A5").
Proof.
  intros ok A Kc rho tp HK HF HP.
  eapply triple_conseq; [intros w Hw; exact (SPA_free_tol_T A Kc rho tp w Hw) | intros w Hw; exact Hw | exact (free_tol_top ok A Kc rho tp HK HF HP)].
Qed.
Theorem free_tol_contract_ex_B : ltac2:(tb__ "0|0|
S14S0S1S26S0A1VCST;VXGL;A5").
Proof. intros A Kc rho tp HK w Hw. exact (efree_tol_top A Kc rho tp HK w (SPA_free_tol_T A Kc rho tp w Hw)). Qed.
End FTopT.
End F0T_top.


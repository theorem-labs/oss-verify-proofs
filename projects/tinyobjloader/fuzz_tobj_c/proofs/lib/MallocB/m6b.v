(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: copied from projects/tinyobjloader/fuzz_tobj_c/proofs/lib/MallocB/m6.v, its module F0T_aLTCf (the other two modules that moved: MallocB/m6a.v, MallocB/m6c.v), unchanged but that its table of names tbs__ names this file where it named m6.v. *)
(* [comment removed for export] *)
Local Set Warnings "-require-in-module".
(* [comment removed for export] *)
From Stdlib Require ZArith List Bool Lia NArith PArith.
From stdpp Require bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.tinyobjloader.fuzz_tobj_c.images Require AsanUbsan.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_top l3 m2.

Module F0T_aLTCf.

From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require TermBlob.
#[local] Ltac2 tbs__ () := ["@Corelib.Init.Logic"; "eq"; "and"; "not"; "or"; "False"; "@Corelib.Numbers.BinNums"; "Z"; "@Corelib.Init.Datatypes"; "true"; "bool"; "list"; "andb"; "cons"; "nil"; "prod"; "false"; "pair"; "negb"; "orb"; "length"; "option"; "Some"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.StepA"; "leafA"; "ax_S"; "axst"; "la_state"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.CertStackFree"; "segsA"; "GW"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3.SymState"; "valuation"; "rw"; "ss_lenient"; "ss_next"; "sv"; "ss_objs"; "swf"; "SVar"; "sv_below"; "SLit"; "sobj"; "sprop"; "ss_facts"; "ss_pc"; "@Stdlib.ZArith.BinInt.Z"; "le"; "add"; "lt"; "eqb"; "@stdpp.bitvector.definitions"; "bv_unsigned"; "bv"; "Z_to_bv"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Iface"; "UStopLe"; "KcA"; "Kc_ok"; "AE_A"; "JL_free"; "Wcan"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Model"; "AA"; "aa_geom"; "ag_stack_top"; "aa_internal_inited"; "aa_live"; "topG"; "aa_Kf"; "aa_Km"; "budget_ok_free"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SoundA"; "SPA"; "liftKA"; "ok_frameA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SummaryA"; "jpostA"; "LQPA"; "import_postA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i7.F0A_states"; "entsF"; "FUELF"; "CASX"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw.Safety"; "world"; "assn"; "etriple"; "triple"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6b.F0T_aLTCf"; "MT_LTCf"; "m1_LTCf"; "MX_LTCf"; "MH0_LTCf"; "m2_LTCf"; "m3_LTCf"; "m4_LTCf"; "okbm_LTCf"; "okbp_LTCf"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lt.F0T_cLTCf"; "ED_LTCf"; "PMID_LTCf"; "TD_LTCf"; "S1c_LTCf"; "P0_LTCf"; "LT_LTCf"; "l1_LTCf"; "EX_LTCf"; "LH0_LTCf"; "TM_LTCf"; "l2_LTCf"; "l3_LTCf"; "l4_LTCf"; "RD_LTCf"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Geometry"; "kQuarantineMax"; "SHADOW_BAND_LO"; "kQuarantineMin"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Inv"; "AInvA"; "IA_BEG"; "IA_END"; "@Stdlib.Lists.List"; "forallb"; "In"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0A_instokC"; "qcondCx"; "rhoC_of"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_skel"; "rigF"; "HDF"; "HDFE"; "JF"; "depot_onlyKf"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.UnwT_states"; "LOOPH"; "pFR"; "atpc"; "LOOPX"; "PostDv"; "PreDv"; "sDv_of"; "@Stdlib.PArith.BinPos.Pos"; "le"; "leb"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3.ExampleMemcpy"; "NF"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.IfaceTol"; "L_free_tol"; "Pre_free_tolI"; "HBz"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells"; "in_rangesZ"; "@LinuxProcessSemantics.LinuxProcessSem.State"; "Model"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.SysCallA"; "ok_pframeA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.DepotCall"; "KEEPD"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ic.F0A_cls"; "blk_cls"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_instok"; "junkF"; "j_min"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.m6b.F0T_aLTCf.ALTCf"; "contTM"; "econtTM"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i1.SegQ1_states"; "runA"; "DUMMY";
"@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.UnwT_node"; "JT"; "J_free_tol_preT"; "objs_le"; "obnd"; "side_chkb"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_drain"; "drain_sum"; "drain_sumE"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iu.F0T_mstates"; "fi_cutpcs"; "MIDx"; "fi_cuts"; "sa_i"; "fi_vcuts"; "sb_i"; "sc_i"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.il.UnwT_chk"; "eleaf_okb"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ig.UnwT_glue"; "carve_plain_state"; "carve_link_state"; "@Stdlib.Arith.PeanoNat.Nat"; "eqb"; "@Corelib.Lists.ListDef"; "map"; "nth"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.CFGA"; "vnodeA"; "check_cfgA"; "check_ecfgA"; "mkVNA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Budget"; "KMAX"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.k3.F0A_depot"; "tjv_ok"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RefillModel"; "refillA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.it.SpineMallocS5"; "hd_link"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3.Glue3"; "state_diff"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.CfgRunA"; "runsA"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.GlueA"; "ax_with_facts"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i1.CertStackMalloc"; "TP_A"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild"; "IMG_F"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8"; "QRD_img"; "@OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SegD_wf"; "dfp_static"].
#[local] Ltac2 tb__ s := OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib.TermBlob.dec2 (tbs__ ()) s.
From Stdlib Require Import ZArith NArith List Bool PArith Lia.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.tinyobjloader.fuzz_tobj_c.images Require Import AsanUbsan.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw Require Import Safety.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3 Require Import SymState SymStep SymEntail SymFrame SymCFG SymCall SymSummary Glue3 ExampleMemcpy.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A Require Import Virt StepA SoundA EntailA CompleteA CFGA GlueA SummaryA SysCallA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Malloc Require Import Glue.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require Import ObjXform ObjUnbase MuslMemset.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Lib Require InitState.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.LibA Require Import AxXform.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B Require ImageFacts Str_memcpy.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B Require n3.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.ImageFacts OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.Str_memcpy OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.B.n3.Str_memset.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocA Require Import GlueM.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require Geometry Budget Model RtCells Iface Inv InvLaws.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i0.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i1.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i2.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i6.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i5.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require SpineMallocI.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require it.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require SegD_wf DepotCall.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Geometry OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Budget OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Model OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RtCells OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Iface OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.Inv OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvLaws OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.CertStackFree OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i1.CertStackMalloc OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i2.CertFreeNull OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i6.CertFreeNullInit OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i5.CertMallocS1 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SpineMallocI OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.it.SpineMallocS5 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SegD_wf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.DepotCall.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require SegD_states.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i1.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i2.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i7.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ij.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_skel.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ic.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iy.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_instG.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ih.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_instok.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ke.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_rebuild.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require k3.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kg.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require InvQ8 F0A_drain.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ix.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.SegD_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i1.SegQ1_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i2.SegQ1 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i2.SegQlib OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i7.F0A_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ij.F0A_sem OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_skel OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ic.F0A_cls OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iy.F0A_inst OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_instG OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.F0A_laws OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_instok OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0A_instokC OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rebuild OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.k3.F0A_depot OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kg.F0A_asm OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.InvQ8 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_drain OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.F0A_bigno.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require RefillModel.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require jf.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ix.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lk.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require F0A_rcarve.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lr.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.RefillModel OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.jf.RefillS OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.F0A_skelC OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lk.F0A_refill OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.F0A_rcarve OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lr.F0A_statesC OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lr.F0A_asmC.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require i0.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ig.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ih.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ii.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require il.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require im.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ix.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j1.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iu.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require km.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ke.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lt.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.i0.IfaceTol OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ig.UnwT_glue OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.UnwT_glue2 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ii.UnwT_loop OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.il.UnwT_chk OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ih.UnwT_states OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.im.UnwT_s1 OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ix.UnwT_node OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j1.UnwT_pres OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iu.F0T_instG OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.km.F0T_depotG OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0T_asm OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lt.F0T_asmC.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iu.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require jv.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require iv.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ja.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require ke.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require lt.
Import OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iu.F0T_mstates OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.jv.F0T_minit OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.iv.F0T_minst OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ja.F0T_minstG OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.ke.F0T_masm OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.lt.F0T_cLTCf.
Require OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.CfgRunA.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require j3.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require l5.
From OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB Require kz.
Import ListNotations.
Close Scope bv_scope.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac vmr := match goal with |- _ = ?r => vm_cast_no_check (@eq_refl _ r) end.

Definition RUN1p_LTCf := RUN1_LTCf. Definition RUN2p_LTCf := RUN2f_LTCf. Definition RUN3p_LTCf := RUN3f_LTCf. Definition RUN4p_LTCf := RUN4f_LTCf.
Definition okbp_LTCf := l1okb_LTCf. Definition chkp_LTCf := chk_LTCf. Definition H0eqp_LTCf := LH0eq_LTCf. Definition SIDEp_LTCf := SIDE_LTCf. Definition OBNDp_LTCf := OBND_LTCf.
Lemma splitp_LTCf : ltac2:(tb__ "0|9|
S1S1S2S0S8S14A1M0S5aSbS14A1M1A3A1S1S2S0G0S5eG1A3A1S1S2S0G0S5fG1A3A1S2S0G0S60G1A3A1A2A2A2S1S0S7S53S5aA1S6A3S1S0S7S9aS11S14S73S71S5aA2A2U1A2S6A3S1S0S7S68S14S14S10S44S17R1A1M2S59A2S44G2S5bA2A2LL;S5eA3S6A3S1S0S7S20S15S98S59S21S72A1M3A2A1A1S6A3S1S0S7S22S1dS15S59A1M4A1M5G3A2S6A3S1S0S7S68S14S97S59S5bS72A3S5fA3S6A3S1S0S7S68S14S14S44G2S57A2LL;S60A3S6A3S1S1S78S19S1dS15S58A1M6A1A2S1S78S19S1dS15S5cA1M7A1A2S1S78S19G5A2S78S19S1dS15S5bA1M8A1A2A2A2A2S1S0S7S1cG6A1SdA3S1S0S7S1cG7A1SdA3S1S0S7S1cG4A1SdA3S0S7S1cG8A1SdA3A2A2A2A2A2A2A2A2A2A2A2A2").
Proof.
  pose proof chkp_LTCf as H. repeat (apply andb_prop in H as [H ?X]).
  repeat match goal with X : negb _ = true |- _ => apply negb_true_iff in X end.
  repeat match goal with X : Pos.leb _ _ = true |- _ => apply Pos.leb_le in X end.
  assert (NE : forall l : list leafA, match l with [] => true | _ => false end = false -> l <> []) by (intros [|? ?] E; [discriminate | discriminate]).
  repeat split; try assumption; try (apply NE; assumption).
Qed.
Lemma L1okp_LTCf : ltac2:(tb__ "0|1|
S14S69S14R1S5aA3S3S0S16S17R2A1M0S5cA3S0S7S44G0S57A2S6A3A2F_;FL;").
Proof.
  destruct splitp_LTCf as (_ & H1 & HN & _). intros L HinL.
  pose proof (proj1 (forallb_forall _ _) H1 L HinL) as HL. apply orb_prop in HL as [HP|HE]; [left | right; exact HE].
  assert (HinF : In L (atpc LOOPH l1_LTCf)).
  { unfold atpc. apply (proj2 (filter_In _ _ _)). split; [exact HinL | exact HP]. }
  rewrite <- H0eqp_LTCf. destruct (atpc LOOPH l1_LTCf) as [|L0 [|L1 r]]; try discriminate HN.
  destruct HinF as [<-|[]]. reflexivity.
Qed.
Lemma Wai_LTCf : ltac2:(tb__ "0|0|
S0S7S20S93S34U0A1S2fA2A1S6A3"). Proof. vmr. Qed.
Lemma Dai_LTCf : ltac2:(tb__ "0|4|
S0S12ScS8ScS1eS1eA2M0A1M1S8S25A1M2A2M3A1Sa5S15S7cS32A1A1S93S34U0A1S2fA2A2S13G3SeG1G2SaG0SeS1eS1eS21P18A1S23Sa8A1A4SbG0A1A3SbS25A1A4A2A3"). Proof. vmr. Qed.
Lemma Wbi_LTCf : ltac2:(tb__ "0|0|
S0S7S20S95S34U0A1S2fA2A1S6A3"). Proof. vmr. Qed.
Lemma Wci_LTCf : ltac2:(tb__ "0|0|
S0S7S20S96S34U0A1S2fA2A1S6A3"). Proof. vmr. Qed.
Definition Certi_LTCf__runs : ltac2:(tb__ "0|0|
S8S12S8S14A1A1A1") := ltac2:(tb__ "0|0|
Sa6S18Ubb8S90S92U0S2fA2A4").
Lemma Certi_LTCf : ltac2:(tb__ "0|1|
S0S7S9eS18Ubb8S90S19S92U0M0S2fA2SaS16S91S34G0A1S2fA2SbS16A1A3A6S6A3"). Proof. apply (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.CfgRunA.check_cfgA_of_runs segsA 3000%nat fi_cutpcs GW (fi_cuts 0 UStopLe) [MIDx (Wcan 0) UStopLe] Certi_LTCf__runs); [unfold Certi_LTCf__runs; reflexivity | vmr]. Qed.
Lemma ECerti_LTCf : ltac2:(tb__ "0|2|
S0S7S9fS18Ubb8S90S19S94U0M0S2fA2SaS9dSa0S91S34G0A1S2fA2Z0M1S23G1A1A3SbS9dA1A3A6S6A3"). Proof. apply (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.Fw3A.CfgRunA.check_ecfgA_of_runs segsA 3000%nat fi_cutpcs GW (fi_vcuts 0 UStopLe) [mkVNA (MIDx (Wcan 0) UStopLe) 0 (SLit 0)] Certi_LTCf__runs); [unfold Certi_LTCf__runs; reflexivity | vmr]. Qed.
Definition m1_LTCf : list leafA := Eval vm_compute in runA FUELF [LOOPH; CASX] PMID_LTCf.
Definition MH0_LTCf : axst := Eval vm_compute in la_state (nth 0 (atpc LOOPH m1_LTCf) DUMMY).
Definition m2_LTCf : list leafA := Eval vm_compute in runA FUELF [LOOPH; LOOPX] MH0_LTCf.
Definition MH1_LTCf : axst := Eval vm_compute in la_state (nth 0 (atpc LOOPH m2_LTCf) DUMMY).
Definition MT_LTCf : axst := Eval vm_compute in LT_ofg MH1_LTCf F0_LTCf.
Definition MX_LTCf : axst := Eval vm_compute in EX_ofg MH1_LTCf F0_LTCf.
Definition m3_LTCf : list leafA := Eval vm_compute in runA FUELF [LOOPH; LOOPX] (carve_link_state MT_LTCf (SVar pFR)).
Definition m4_LTCf : list leafA := Eval vm_compute in runA FUELF [CASX] MX_LTCf.
Lemma RUN1m_LTCf : ltac2:(tb__ "0|0|
S0S8S14A1S87S45SaS5S71SaS5S46SbS5A1A3A3S55A3S4cA3"). Proof. Time vmr. Qed.
Lemma RUN2m_LTCf : ltac2:(tb__ "0|0|
S0S8S14A1S87S45SaS5S71SaS5S74SbS5A1A3A3S4eA3S4fA3"). Proof. Time vmr. Qed.
Lemma RUN3m_LTCf : ltac2:(tb__ "0|0|
S0S8S14A1S87S45SaS5S71SaS5S74SbS5A1A3A3S99S4bS21S72A1A2A3S50A3"). Proof. Time vmr. Qed.
Lemma RUN4m_LTCf : ltac2:(tb__ "0|0|
S0S8S14A1S87S45SaS5S46SbS5A1A3S4dA3S51A3"). Proof. Time vmr. Qed.
Definition okbm_LTCf (l : list leafA) : bool := ltac2:(tb__ "0|1|
S68S14S14S10S2bS27S15S17R1A1M0A1A1S71A2S44G0S57A2A2LL;Vl;A3").
Lemma chkm_LTCf : ltac2:(tb__ "0|a|
S0S7S9S9S9S9S9S9S9S9S9S9S9S9S9S9S9S9S9S9SfS8S14A1M0S7Lx;M1S4cS6S14G0SdLl0;Ll;M2X8x2A1SfG1S4fS6G2X8x2A1A2SfG1S50S6G2X8x2A1A2SfG1S51S6G2X8x2A1A2S52S4cA1A2S9aS11S14S73S71S4cA2A2U1A2A2S68S14S14S10S44S17R1A1M3S4bA2S44G3S4dA2A2LL;S4fA3A2S20S15S98S4bS21S72A1M4A2A1A1A2S22S1dS15S4bA1M5A1M6G4A2A2S68S14S97S4bS4dS72A3S50A3A2S68S14S14S44G3S57A2LL;S51A3A2S79S19S1dS15S55A1M7A1A2A2S79S19S1dS15S4eA1M8A1A2A2S79S19G6A2A2S79S19S1dS15S4dA1M9A1A2A2SfS1cG7A1A1A2SfS1cG8A1A1A2SfS1cG5A1A1A2SfS1cG9A1A1A2S6A3").
Proof. Time vmr. Qed.
Lemma H0eqm_LTCf : ltac2:(tb__ "0|0|
S0S16S17S9cS14U0S73S71S4cA2S88A4A1S4eA3"). Proof. vmr. Qed.
Lemma SIDEm_LTCf : ltac2:(tb__ "0|0|
S0S7S8dS55S4bA2S6A3"). Proof. Time vmr. Qed.
Lemma OBNDm_LTCf : ltac2:(tb__ "0|1|
S0S8ScScS1eS1eA2S1eA2M0A1S9bS24G0S8cS1fS15S4bA1A1A4S9bS24G0S8cS1fS15S55A1A1A4A3"). Proof. Time vmr. Qed.
Lemma splitm_LTCf : ltac2:(tb__ "0|9|
S1S1S2S0S8S14A1M0S4cSbS14A1M1A3A1S1S2S0G0S4fG1A3A1S1S2S0G0S50G1A3A1S2S0G0S51G1A3A1A2A2A2S1S0S7S52S4cA1S6A3S1S0S7S9aS11S14S73S71S4cA2A2U1A2S6A3S1S0S7S68S14S14S10S44S17R1A1M2S4bA2S44G2S4dA2A2LL;S4fA3S6A3S1S0S7S20S15S98S4bS21S72A1M3A2A1A1S6A3S1S0S7S22S1dS15S4bA1M4A1M5G3A2S6A3S1S0S7S68S14S97S4bS4dS72A3S50A3S6A3S1S0S7S68S14S14S44G2S57A2LL;S51A3S6A3S1S1S78S19S1dS15S55A1M6A1A2S1S78S19S1dS15S4eA1M7A1A2S1S78S19G5A2S78S19S1dS15S4dA1M8A1A2A2A2A2S1S0S7S1cG6A1SdA3S1S0S7S1cG7A1SdA3S1S0S7S1cG4A1SdA3S0S7S1cG8A1SdA3A2A2A2A2A2A2A2A2A2A2A2A2").
Proof.
  pose proof chkm_LTCf as H. repeat (apply andb_prop in H as [H ?X]).
  repeat match goal with X : negb _ = true |- _ => apply negb_true_iff in X end.
  repeat match goal with X : Pos.leb _ _ = true |- _ => apply Pos.leb_le in X end.
  assert (NE : forall l : list leafA, match l with [] => true | _ => false end = false -> l <> []) by (intros [|? ?] E; [discriminate | discriminate]).
  repeat split; try assumption; try (apply NE; assumption).
Qed.
Lemma L1okm_LTCf : ltac2:(tb__ "0|1|
S14S69S14R1S4cA3S3S0S16S17R2A1M0S4eA3S0S7S44G0S57A2S6A3A2F_;FL;").
Proof.
  destruct splitm_LTCf as (_ & H1 & HN & _). intros L HinL.
  pose proof (proj1 (forallb_forall _ _) H1 L HinL) as HL. apply orb_prop in HL as [HP|HE]; [left | right; exact HE].
  assert (HinF : In L (atpc LOOPH m1_LTCf)).
  { unfold atpc. apply (proj2 (filter_In _ _ _)). split; [exact HinL | exact HP]. }
  rewrite <- H0eqm_LTCf. destruct (atpc LOOPH m1_LTCf) as [|L0 [|L1 r]]; try discriminate HN.
  destruct HinF as [<-|[]]. reflexivity.
Qed.

Section ALTCf.
Let segs : list Segment := segsA.
Variables CST XGL : list (Z * Z).
Definition contTM (keep : Z -> Prop) (ok : world -> Prop) (A : AA) (Kc : KcA) (rho1 : valuation) (Q : assn) : Prop := ltac2:(tb__ "0|0|
S35S1aS8S2dQ40A1A1S70VA;R3A2Sa4Vkeep;Vrho1;R3A3S1aS4aVsegs;Vok;S3eVsegs;S6fU0S2fSdR6VKc;R5A6S5dR1R4A5VQ;A4FrhoM;F_;F_;FtpM;Frho1';FA';").
Lemma spine_tail_LTCf : ltac2:(tb__ "0|2|
S5OF_;S47OF_;S35S30S1aS1aS8S2dQ40M0A1A1S48S31R5A1S40Vsegs;R8S3fR6A1A3S6cR6R5A2S28S2cG0S1bR7PdA2A2S62A2S6dU0M1S2fRcRbRaR9R7S54S56R5AaS85RdRcRbRaR8R6A6S1aS4aVsegs;ReS3eVsegs;S6fG1S2fS6RdRcRaA6S57R1R9A5R8A4FrhoE;F_;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fok;Fkeep;").
Proof.
  intros keep ok A Kc rho rho1 tp Q HKc Hok HR Hn HD1 HTM.
  assert (HUS : stopJ_stable (Wcan 0) UStopLe) by apply stopJ_stable_le.
  assert (KT : forall A' rho1' tpX, depot_onlyKf A A' -> hd_link keep rho1 rho1' ->
            (forall rhoX, triple segs ok (SPA segs (JF 0 UStopLe false A' Kc rho1') Eps_LTCf rhoX tpX) Q)
            /\ (forall rhoX, triple segs ok (SPA segs (JF 0 UStopLe false A' Kc rho1') Ebg_LTCf rhoX tpX) Q)).
  { intros A' rho1' tpX HDO HL. pose proof (rigF_hd keep rho rho1 rho1' HR HL) as HR'.
    split; [|intros rhoX; exact (contF_small 0 UStopLe false keep ok A Kc rho rho1 Ebg_LTCf Q BGF_LTCf HR Hn A' rho1' rhoX tpX HDO HL)].
    apply (f0_s4 0 UStopLe false Eps_LTCf C3_LTCf Ems_LTCf C4_LTCf TM0_LTCf run4_LTCf RM_LTCf D3_LTCf W3_LTCf EQ3_LTCf NX3b_LTCf RUN4_LTCf L4_LTCf D4_LTCf W4_LTCf EQ4_LTCf
             HeM_LTCf HchkM_LTCf HTM_LTCf FBM_LTCf ok A' Kc rho rho1' tpX Q HUS HKc Hok HR').
    intros rhoM tpM. rewrite ETM_LTCf. exact (HTM A' rho1' tpM HDO HL rhoM). }
  apply (f0_s2 0 UStopLe true S1c_LTCf C2_LTCf EfD_LTCf ED_LTCf run2_LTCf D2_LTCf W2_LTCf NX2_LTCf EQ2_LTCf RUN2_LTCf L2_LTCf AXD_LTCf
           ok A Kc rho rho1 tp Q HUS HKc Hok HR).
  intros rhoD. apply HD1. intros A' rho1' rhoX tp' HDO HL. destruct (KT A' rho1' tp' HDO HL) as [KP KB].
  exact (f0_s3 0 UStopLe false TD_LTCf TDr_LTCf CD_LTCf Eps_LTCf Ebg_LTCf run3_LTCf AXDr_LTCf ENTD_LTCf RUN3_LTCf L3_LTCf NX3_LTCf
           ok A' Kc rho1' tp' Q HUS HKc Hok KP KB rhoX).
Qed.
Theorem free_spine_LTCf : ltac2:(tb__ "0|4|
S5OF_;S47OF_;S35S30S1aS1aS8S2dQ40M0A1M1A1S48S31R5A1S40Vsegs;R8S3fR6A1A3S6cR6R5A2S28S2cG0S1bR7PdA2A2S62A2S8bR7S2cG0S1bR7PaA2A2S1fS15S58A1A1A3S0G1S1bR8P99A2S2eG0S37S36RbA1A1A2A3S1S28Z1S37S36RcA1M2A1M3A2S28G3S7dS3aG2A1A1A2A2S6dU0S2fRfReRdRcRaS54S56R8AaS85R10RfReRdRbR9A6S1aS4aVsegs;R11S3eVsegs;S89R10RfRdA3S58R1RcA5RbA4FrhoP;F_;F_;F_;F_;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fok;Fkeep;").
Proof.
  intros keep ok A Kc rho rho1 tp Q HKc Hok HR Hn HOB E153 HST HD1 HTM rhoP.
  destruct splitp_LTCf as ((NE1 & NE2 & NE3 & NE4) & _ & _ & H2 & HW & HB & H3 & H4 & HNX & HLEN).
  apply (f0t_s1 segsA HTOP_B (JT A Kc rho1) (JT_stable A Kc rho1 HKc) P0_LTCf LH0_LTCf LT_LTCf EX_LTCf S1c_LTCf pFR tp FUELF [LOOPH; CASX] [LOOPH; LOOPX] [LOOPH; LOOPX] [CASX]
           l1_LTCf l2_LTCf l3_LTCf l4_LTCf HNX HLEN
           (runT_some _ _ _ _ RUN1p_LTCf NE1) L1okp_LTCf (runT_some _ _ _ _ RUN2p_LTCf NE2) H2 HW HB (runT_some _ _ _ _ RUN3p_LTCf NE3) H3 (runT_some _ _ _ _ RUN4p_LTCf NE4) H4
           (hside_of A Kc rho1 P0_LTCf LT_LTCf tp SIDEp_LTCf OBNDp_LTCf HOB E153 HST) ok (JT_okf ok A Kc rho1 Hok) Q).
  intros rhoE. eapply triple_conseq; [intros w Hw; exact (SPA_JT_JF A Kc rho1 _ rhoE tp w Hw) | intros w Hw; exact Hw |].
  exact (spine_tail_LTCf keep ok A Kc rho rho1 tp Q HKc Hok HR Hn HD1 HTM rhoE).
Qed.
Theorem free_spine_m_LTCf : ltac2:(tb__ "0|4|
S5OF_;S47OF_;S35S30S1aS1aS8S2dQ40M0A1M1A1S48S31R5A1S40Vsegs;R8S3fR6A1A3S6cR6R5A2S28S2cG0S1bR7PdA2A2S62A2S8bR7S2cG0S1bR7PaA2A2S1fS15S55A1A1A3S0G1S1bR8P99A2S2eG0S37S36RbA1A1A2A3S1S28Z1S37S36RcA1M2A1M3A2S28G3S7dS3aG2A1A1A2A2S6dU0S2fRfReRdRcRaS54S56R8AaS85R10RfReRdRbR9A6S1aS4aVsegs;R11S3eVsegs;S89R10RfRdA3S55R1RcA5RbA4FrhoP;F_;F_;F_;F_;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fok;Fkeep;").
Proof.
  intros keep ok A Kc rho rho1 tp Q HKc Hok HR Hn HOB E153 HST HD1 HTM rhoP.
  destruct splitm_LTCf as ((NE1 & NE2 & NE3 & NE4) & _ & _ & H2 & HW & HB & H3 & H4 & HNX & HLEN).
  apply (f0t_s1 segsA HTOP_B (JT A Kc rho1) (JT_stable A Kc rho1 HKc) PMID_LTCf MH0_LTCf MT_LTCf MX_LTCf S1c_LTCf pFR tp FUELF [LOOPH; CASX] [LOOPH; LOOPX] [LOOPH; LOOPX] [CASX]
           m1_LTCf m2_LTCf m3_LTCf m4_LTCf HNX HLEN
           (runT_some _ _ _ _ RUN1m_LTCf NE1) L1okm_LTCf (runT_some _ _ _ _ RUN2m_LTCf NE2) H2 HW HB (runT_some _ _ _ _ RUN3m_LTCf NE3) H3 (runT_some _ _ _ _ RUN4m_LTCf NE4) H4
           (hside_of A Kc rho1 PMID_LTCf MT_LTCf tp SIDEm_LTCf OBNDm_LTCf HOB E153 HST) ok (JT_okf ok A Kc rho1 Hok) Q).
  intros rhoE. eapply triple_conseq; [intros w Hw; exact (SPA_JT_JF A Kc rho1 _ rhoE tp w Hw) | intros w Hw; exact Hw |].
  exact (spine_tail_LTCf keep ok A Kc rho rho1 tp Q HKc Hok HR Hn HD1 HTM rhoE).
Qed.
Definition econtTM (keep : Z -> Prop) (A : AA) (Kc : KcA) (rho1 : valuation) (Q : world -> Prop) : Prop := ltac2:(tb__ "0|0|
S35S1aS8S2dQ40A1A1S70VA;R3A2Sa4Vkeep;Vrho1;R3A3S1aS49Vsegs;S3eVsegs;S6fU0S2fSdR6VKc;R5A6S5dR1R4A5VQ;A3FrhoM;F_;F_;FtpM;Frho1';FA';").
Lemma espine_tail_LTCf : ltac2:(tb__ "0|2|
S5OF_;S35S30S1aS1aS8S2dQ40M0A1A1S47OF_;S31R5A1S6cR5R4A2S28S2cG0S1bR6PdA2A2S62A2S6eU0M1S2fRaR9R8R6S54S56R4A9S86RbRaR9R7R5A5S1aS49Vsegs;S3eVsegs;S6fG1S2fS6RcRbR9A6S57R1R8A5R7A3FrhoE;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fkeep;").
Proof.
  intros keep A Kc rho rho1 tp Q HKc HR Hn HD1 HTM.
  assert (HUS : stopJ_stable (Wcan 0) UStopLe) by apply stopJ_stable_le.
  assert (KT : forall A' rho1' tpX, depot_onlyKf A A' -> hd_link keep rho1 rho1' ->
            (forall rhoX, etriple segs (SPA segs (JF 0 UStopLe false A' Kc rho1') Eps_LTCf rhoX tpX) Q)
            /\ (forall rhoX, etriple segs (SPA segs (JF 0 UStopLe false A' Kc rho1') Ebg_LTCf rhoX tpX) Q)).
  { intros A' rho1' tpX HDO HL. pose proof (rigF_hd keep rho rho1 rho1' HR HL) as HR'.
    split; [|intros rhoX; exact (econtF_small 0 UStopLe false keep A Kc rho rho1 Ebg_LTCf Q BGF_LTCf HR Hn A' rho1' rhoX tpX HDO HL)].
    apply (ef0_s4 0 UStopLe false Eps_LTCf C3_LTCf Ems_LTCf C4_LTCf TM0_LTCf run4_LTCf RM_LTCf D3_LTCf W3_LTCf EQ3_LTCf NX3b_LTCf RUN4_LTCf L4_LTCf D4_LTCf W4_LTCf EQ4_LTCf
             HeM_LTCf HchkM_LTCf HTM_LTCf FBM_LTCf A' Kc rho rho1' tpX Q HUS HKc HR').
    intros rhoM tpM. rewrite ETM_LTCf. exact (HTM A' rho1' tpM HDO HL rhoM). }
  apply (ef0_s2 0 UStopLe true S1c_LTCf C2_LTCf EfD_LTCf ED_LTCf run2_LTCf D2_LTCf W2_LTCf NX2_LTCf EQ2_LTCf RUN2_LTCf L2_LTCf AXD_LTCf
           A Kc rho rho1 tp Q HUS HKc HR).
  intros rhoD. apply HD1. intros A' rho1' rhoX tp' HDO HL. destruct (KT A' rho1' tp' HDO HL) as [KP KB].
  exact (ef0_s3 0 UStopLe false TD_LTCf TDr_LTCf CD_LTCf Eps_LTCf Ebg_LTCf run3_LTCf AXDr_LTCf ENTD_LTCf RUN3_LTCf L3_LTCf NX3_LTCf
           A' Kc rho1' tp' Q HUS HKc KP KB rhoX).
Qed.
Theorem efree_spine_LTCf : ltac2:(tb__ "0|4|
S5OF_;S35S30S1aS1aS8S2dQ40M0A1M1A1S47OF_;S31R5A1S6cR5R4A2S28S2cG0S1bR6PdA2A2S62A2S8bR6S2cG0S1bR6PaA2A2S1fS15S58A1A1A3S0G1S1bR7P99A2S2eG0S37S36RaA1A1A2A3S1S28Z1S37S36RbA1M2A1M3A2S28G3S7dS3aG2A1A1A2A2S6eU0S2fRdRcRbR9S54S56R7A9S86ReRdRcRaR8A5S1aS49Vsegs;S3eVsegs;S89RfReRcA3S58R1RbA5RaA3FrhoP;F_;F_;F_;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fkeep;").
Proof.
  intros keep A Kc rho rho1 tp Q HKc HR Hn HOB E153 HST HD1 HTM rhoP.
  destruct splitp_LTCf as ((NE1 & NE2 & NE3 & NE4) & _ & _ & H2 & HW & HB & H3 & H4 & HNX & HLEN).
  apply (ef0t_s1 segsA HTOP_B (JT A Kc rho1) (JT_stable A Kc rho1 HKc) P0_LTCf LH0_LTCf LT_LTCf EX_LTCf S1c_LTCf pFR tp FUELF [LOOPH; CASX] [LOOPH; LOOPX] [LOOPH; LOOPX] [CASX]
           l1_LTCf l2_LTCf l3_LTCf l4_LTCf HNX HLEN
           (runT_some _ _ _ _ RUN1p_LTCf NE1) L1okp_LTCf (runT_some _ _ _ _ RUN2p_LTCf NE2) H2 HW HB (runT_some _ _ _ _ RUN3p_LTCf NE3) H3 (runT_some _ _ _ _ RUN4p_LTCf NE4) H4
           (hside_of A Kc rho1 P0_LTCf LT_LTCf tp SIDEp_LTCf OBNDp_LTCf HOB E153 HST) Q).
  intros rhoE. eapply etriple_conseq; [intros w Hw; exact (SPA_JT_JF A Kc rho1 _ rhoE tp w Hw) | intros w Hw; exact Hw |].
  exact (espine_tail_LTCf keep A Kc rho rho1 tp Q HKc HR Hn HD1 HTM rhoE).
Qed.
Theorem efree_spine_m_LTCf : ltac2:(tb__ "0|4|
S5OF_;S35S30S1aS1aS8S2dQ40M0A1M1A1S47OF_;S31R5A1S6cR5R4A2S28S2cG0S1bR6PdA2A2S62A2S8bR6S2cG0S1bR6PaA2A2S1fS15S55A1A1A3S0G1S1bR7P99A2S2eG0S37S36RaA1A1A2A3S1S28Z1S37S36RbA1M2A1M3A2S28G3S7dS3aG2A1A1A2A2S6eU0S2fRdRcRbR9S54S56R7A9S86ReRdRcRaR8A5S1aS49Vsegs;S3eVsegs;S89RfReRcA3S55R1RbA5RaA3FrhoP;F_;F_;F_;F_;F_;F_;F_;F_;FQ;Ftp;Frho1;Frho;FKc;FA;Fkeep;").
Proof.
  intros keep A Kc rho rho1 tp Q HKc HR Hn HOB E153 HST HD1 HTM rhoP.
  destruct splitm_LTCf as ((NE1 & NE2 & NE3 & NE4) & _ & _ & H2 & HW & HB & H3 & H4 & HNX & HLEN).
  apply (ef0t_s1 segsA HTOP_B (JT A Kc rho1) (JT_stable A Kc rho1 HKc) PMID_LTCf MH0_LTCf MT_LTCf MX_LTCf S1c_LTCf pFR tp FUELF [LOOPH; CASX] [LOOPH; LOOPX] [LOOPH; LOOPX] [CASX]
           m1_LTCf m2_LTCf m3_LTCf m4_LTCf HNX HLEN
           (runT_some _ _ _ _ RUN1m_LTCf NE1) L1okm_LTCf (runT_some _ _ _ _ RUN2m_LTCf NE2) H2 HW HB (runT_some _ _ _ _ RUN3m_LTCf NE3) H3 (runT_some _ _ _ _ RUN4m_LTCf NE4) H4
           (hside_of A Kc rho1 PMID_LTCf MT_LTCf tp SIDEm_LTCf OBNDm_LTCf HOB E153 HST) Q).
  intros rhoE. eapply etriple_conseq; [intros w Hw; exact (SPA_JT_JF A Kc rho1 _ rhoE tp w Hw) | intros w Hw; exact Hw |].
  exact (espine_tail_LTCf keep A Kc rho rho1 tp Q HKc HR Hn HD1 HTM rhoE).
Qed.

Hypothesis HCST : cst_ok CST.
Hypothesis HXGL : xgl_ok XGL.
Hypothesis HCSTF : ltac2:(tb__ "0|0|
S5S7eVCST;R1A2S3S7eSa9R2A2S1S28S66R2A2S2aR2S67A2A2A2S4F_;F_;Fa;").
Hypothesis HCSTD : ltac2:(tb__ "0|0|
S5S7eVCST;R1A2S2SabR2A1A1F_;Fa;").
Hypothesis HCSTQ : ltac2:(tb__ "0|0|
S5S7eVCST;R1A2S2SaaR2A1A1F_;Fa;").
Hypothesis HCST2 : ltac2:(tb__ "0|0|
S5S7eVCST;R1A2S1S2S1S28S66R2A2S2aR2S67A2A2A1S2S1S28Z17db48R2A2S2aR2Z17db4cA2A2A1A2F_;Fa;").
Hypothesis HSEG : segD_T_stmt.
Hypothesis HSEGE : segD_TE_stmt.
Hypothesis HGEO : geomT_stmt.
Lemma HTD_LTCf : ltac2:(tb__ "0|0|
S0S16S56Sa7S43S77S54A1S76S75S54S61A5S26S15S54A1A1A2A3").
Proof. unfold TD_LTCf, TDv_of, RD_LTCf; reflexivity. Qed.
Theorem hdf_LTCf : ltac2:(tb__ "0|1|
S35S30S1aS8S2dQ40M0A1A1S7fS5S5S5S83S31R8A1S28S29S3cRaA1S3bRaA1A2Sa1A2S65S18RbR9R8R7A5S69ScS5S5A2SeS5S5R7R6A4S39RcA1A3S82R8R7A2S0S5S2cG0S1bRcPcA2A2R9A3Sa2RfRdRaR9R8R7A6S6aS6R10A2S47OF_;S48S40S18R2S3fR12A1A3S80S18R3S3fR13A1A3S6dU0S2fS81VCST;VXGL;R15A3R4R15R14S6bR15R13R10RfReRdA6S54S56R3AaF_;F_;FQ;Fok;F_;F_;F_;F_;F_;F_;F_;F_;Fjv;Ft;Fn;Fp;Fmd0;Ftp0;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp0 md0 p n t jv HKc HKM HA HL HCL Hp [HT HJV] QC ok Q Hok Hokp.
  exact (depot_call_HDFT 0 (rd_okG (NVC true) 0) HSEG CST XGL HCST HXGL HCSTD ED_LTCf TD_LTCf (sDv_of ED_LTCf) RD_LTCf HeD_LTCf HchkD_LTCf HTD_LTCf DCHK_LTCf
           A Kc (rhoC_of A rho p n t jv) HKc HKM (rd_zone_C A rho tp0 md0 p n HA HL HCL Hp t HT jv HJV true QC 0) ok Q Hok Hokp).
Qed.
Theorem hdfe_LTCf : ltac2:(tb__ "0|1|
S35S30S1aS8S2dQ40M0A1A1S7fS5S5S5S83S31R8A1S28S29S3cRaA1S3bRaA1A2Sa1A2S65S18RbR9R8R7A5S69ScS5S5A2SeS5S5R7R6A4S39RcA1A3S82R8R7A2S0S5S2cG0S1bRcPcA2A2R9A3Sa2RfRdRaR9R8R7A6S6aS6R10A2S47OF_;S6eU0S2fS81VCST;VXGL;R12A3R12R11S6bR12R10RdRcRbRaA6S54S56R1A9FQ;F_;F_;F_;F_;F_;F_;F_;F_;Fjv;Ft;Fn;Fp;Fmd0;Ftp0;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp0 md0 p n t jv HKc HKM HA HL HCL Hp [HT HJV] QC Q.
  exact (depot_call_HDFET 0 (rd_okG (NVC true) 0) HSEGE CST XGL HCST HXGL HCSTD ED_LTCf TD_LTCf (sDv_of ED_LTCf) RD_LTCf HeD_LTCf HchkD_LTCf HTD_LTCf DCHK_LTCf
           A Kc (rhoC_of A rho p n t jv) HKc HKM (rd_zone_C A rho tp0 md0 p n HA HL HCL Hp t HT jv HJV true QC 0) Q).
Qed.
Lemma tail_LTCf : ltac2:(tb__ "0|3|
S47OF_;S35S30S1aS8S2dQ40M0A1A1M1S5S5S5S83G1S7fS31R9A1S40S18RcS3fRaA1A3S80S18RdS3fRbA1A3S8eReRcA2S65S18ReRcR6R5A5S3dRfA1S0S5S2cG0S1bRePcA2A2RcA3S0S5S2cG0S1bRfPdA2A2RcA3S69ScS5S5A2SeS5S5ReRdA4S39R12A1A3S82RfReA2S0S7S38R14A1S6A3S6aS6R15A2S6cR14S6bR16R14R12R11R10RfA6A2S0S5S84R10A1S64A3S85S81VCST;VXGL;R18A3R19R18R17S6bR18R16R14R13R12R11A6S42S18S7aR16R15SaScS16S41A2M2SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;Sa3R18Z18A2R17A5A4SbG2A1A3A5A6F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;Fmd0;Ftp0;Fjv;Ft;Fn;Fp;Ftp;Frho;FKc;FA;Fok;").
Proof.
  intros ok A Kc rho tp p n t jv tp0 md0 HKc Hok Hokp HDS HA0 HB Hp Hn HL HCL Hii QC HR HJM.
  destruct (virt_pure true A rho p n tp0 md0 HA0 HL Hii QC) as (HLV & HiiV & QCV).
  exact (c_tail 0 true CST XGL HCST HXGL TM_LTCf Erf_LTCf EC_LTCf run5_LTCf XR_LTCf NX5_LTCf RUN5_LTCf L5_LTCf AXR_LTCf T0_LTCf T1_LTCf T2_LTCf TR_LTCf sR_LTCf RR_LTCf KEPT_LTCf KEPT1_LTCf XS_LTCf eFRc HER_LTCf Hchk_LTCf OBJS_LTCf HT0_LTCf HXS_LTCf OBJS1_LTCf HT2_LTCf HTR_LTCf RCHK_LTCf TRs_LTCf Erq_LTCf Erq2_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.TQ_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.Edr_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.Xf_LTBf run5d_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.run6_LTBf XW_LTCf HTRs_LTCf CCHK_LTCf RUN5d_LTCf L5d_LTCf AXW_LTCf ENTQ_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.NX6_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.RUN6_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.L6_LTBf
           A Kc rho p n t jv tp0 md0 HKc HA0 HB Hp Hn HL HCL Hii QC HR HJM ok _ Hok Hokp
           (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l5.F0T_qLTBf.f0_drain_LTBf CST XGL HCST HXGL HCSTQ HCSTF ok (refillA A 24) Kc rho tp p n t jv (KEEPD CST XGL A) HKc Hok HDS HB Hp Hn HLV HCL HiiV QCV HR HJM (fun a H => H))
           (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kz.F0T_xiLTBf.f0_exit_LTBf CST XGL HCST HXGL HCSTF ok (refillA A 24) Kc rho tp p n t jv (KEEPD CST XGL A) Hp Hn HLV HCL HiiV QCV HR HJM (fun a H => H))).
Qed.
Lemma etail_LTCf : ltac2:(tb__ "0|3|
S35S30S1aS8S2dQ40M0A1A1M1S5S5S5S83G1S7fS31R9A1S8fRaA1S65S18RcRaR4R3A5S3dRdA1S0S5S2cG0S1bRcPcA2A2RaA3S0S5S2cG0S1bRdPdA2A2RaA3S69ScS5S5A2SeS5S5RcRbA4S39R10A1A3S82RdRcA2S0S7S38R12A1S6A3S6aS6R13A2S6cR12S6bR14R12R10RfReRdA6A2S0S5S84ReA1S64A3S86S81VCST;VXGL;R16A3R16R15S6bR16R14R12R11R10RfA6S42S18S7aR14R13SaScS16S41A2M2SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;Sa3R16Z18A2R15A5A4SbG2A1A3A5A5F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;F_;Fmd0;Ftp0;Fjv;Ft;Fn;Fp;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp p n t jv tp0 md0 HKc HDS HA0 HB Hp Hn HL HCL Hii QC HR HJM.
  destruct (virt_pure true A rho p n tp0 md0 HA0 HL Hii QC) as (HLV & HiiV & QCV).
  exact (ec_tail 0 true CST XGL HCST HXGL TM_LTCf Erf_LTCf EC_LTCf run5_LTCf XR_LTCf NX5_LTCf RUN5_LTCf L5_LTCf AXR_LTCf T0_LTCf T1_LTCf T2_LTCf TR_LTCf sR_LTCf RR_LTCf KEPT_LTCf KEPT1_LTCf XS_LTCf eFRc HER_LTCf Hchk_LTCf OBJS_LTCf HT0_LTCf HXS_LTCf OBJS1_LTCf HT2_LTCf HTR_LTCf RCHK_LTCf TRs_LTCf Erq_LTCf Erq2_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.TQ_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.Edr_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.Xf_LTBf run5d_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.run6_LTBf XW_LTCf HTRs_LTCf CCHK_LTCf RUN5d_LTCf L5d_LTCf AXW_LTCf ENTQ_LTCf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.NX6_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.RUN6_LTBf OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.j3.F0T_cLTBf.L6_LTBf
           A Kc rho p n t jv tp0 md0 HKc HA0 HB Hp Hn HL HCL Hii QC HR HJM _
           (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.l5.F0T_qLTBf.ef0_drain_LTBf CST XGL HCST HXGL HCSTQ HCSTF (refillA A 24) Kc rho tp p n t jv (KEEPD CST XGL A) HKc HDS HB Hp Hn HLV HCL HiiV QCV HR HJM (fun a H => H))
           (OSSVerify.Proofs.tinyobjloader.fuzz_tobj_c.lib.MallocB.kz.F0T_xiLTBf.ef0_exit_LTBf CST XGL HCST HXGL HCSTF (refillA A 24) Kc rho tp p n t jv (KEEPD CST XGL A) Hp Hn HLV HCL HiiV QCV HR HJM (fun a H => H))).
Qed.

Theorem free_lo_Cf_T : ltac2:(tb__ "0|2|
S47OF_;S35S30S1aS8S2dQ40M0A1A1S2cG0S1bR2PcA2A2S5S2cG0S1bR3PdA2A2S5S42S18S7aR4R3SaScS16S41A2M1SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;R6R5A5A4SbG1A1A3A5S48S31R6A1S40S18R9S3fR7A1A3S80S18RaS3fR8A1A3S28S29R6R5A2S63A2S0S7S38RbA1S6A3S6aS6RcA2S28R8S62A2S8eRfRdA2S4aS18R10S3eS18S8aRfReA2S7cS32A1RdRcA5R9A4F_;F_;F_;F_;F_;F_;F_;F_;TQ;Tn;Tp;Ftp;Frho;FKc;FA;Fok;").
Proof.
  intros ok A Kc rho tp p n Q HKc Hok Hokp HHI Hii QC Hn HDS. pose proof (cls_hyp_blk false p n HHI) as HCL.
  apply (triple_pre_pure segsA ok _ _ (aa_Km A + aa_Kf A <= KMAX)); [intros w Hw; exact (entry_KM_T A Kc rho tp w Hw)|]. intros HKM.
  apply (triple_pre_pure segsA ok _ _ (1 <= ag_stack_top (aa_geom A) <= HBz (topG (aa_geom A)))); [intros w Hw; exact (entry_geom_T HGEO A Kc rho tp w Hw)|]. intros HST.
  apply (triple_pre_pure segsA ok _ _ (entry_pureC false (Wcan 0) UStopLe true A rho)); [intros w Hw; exact (entry_pure_C_T false true A Kc rho tp w HHI Hii QC Hw)|].
  intros (HL & HB & (tp0 & md0 & HA0) & t & jv & HTJ & HJM & IFF). fold p n in HL, HTJ, IFF.
  eapply triple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_refill_T CST XGL A Kc rho tp w Hw) |].
  intros k Hg w Hw.
  destruct (t_instantiate false (NVC true) (VFC true) Wa_LTCf Da_LTCf Wb_LTCf Wc_LTCf Wd_LTCf Fb_LTCf XI_LTCf A Kc rho (rhoC_of A rho p n t jv) tp w p n (N8 n)
              (rhoF_agree (refillA A 24) rho p n t jv) IFF Hw) as (HR & Hw1 & HO).
  exact (free_spine_LTCf (KEEPD CST XGL A) ok A Kc rho (rhoC_of A rho p n t jv) tp _ HKc Hok HR Hn HO eq_refl HST
           (hdf_LTCf A Kc rho tp0 md0 _ _ t jv HKc HKM HA0 HL HCL eq_refl HTJ QC ok _ Hok Hokp)
           (tail_LTCf ok A Kc rho tp p n t jv tp0 md0 HKc Hok Hokp HDS HA0 HB eq_refl eq_refl HL HCL Hii QC HR HJM)
           (rhoC_of A rho p n t jv) k Hg w Hw1).
Qed.
Theorem free_lo_ia0_Cf_T : ltac2:(tb__ "0|2|
S47OF_;S35S30S1aS8S2dQ40M0A1A1S2cG0S1bR2PcA2A2S5S2cG0S1bR3PdA2A2S5S42S18S7aR4R3SaScS16S41A2M1SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;R6R5A5A4SbG1A1A3A5S48S31R6A1S40S18R9S3fR7A1A3S80S18RaS3fR8A1A3S28S29R6R5A2S63A2S0S7S38RbA1SdA3S6aS6RcA2S28R8S62A2S8eRfRdA2S4aS18R10S3eS18S8aRfReA2S7cS32A1RdRcA5R9A4F_;F_;F_;F_;F_;F_;F_;F_;TQ;Tn;Tp;Ftp;Frho;FKc;FA;Fok;").
Proof.
  intros ok A Kc rho tp p n Q HKc Hok Hokp HHI Hii QC Hn HDS. pose proof (cls_hyp_blk false p n HHI) as HCL.
  apply (triple_pre_pure segsA ok _ _ (aa_Km A + aa_Kf A <= KMAX)); [intros w Hw; exact (entry_KM_T A Kc rho tp w Hw)|]. intros HKM.
  apply (triple_pre_pure segsA ok _ _ (1 <= ag_stack_top (aa_geom A) <= HBz (topG (aa_geom A)))); [intros w Hw; exact (entry_geom_T HGEO A Kc rho tp w Hw)|]. intros HST.
  apply (triple_pre_pure segsA ok _ _ (In (p, n) (aa_live A) /\ budget_ok_free A /\ exists tp0 md0, AInvA segsA A rho tp0 md0)).
  { intros w [_ [HJ _]]. destruct HJ as (HA & _ & HL & _ & _ & HB & _). split; [exact HL | split; [exact HB | exists tp, (cfg_model (w_cfg w)); exact HA]]. }
  intros (HL & HB & tp0 & md0 & HA0).
  destruct (blkF_mem A rho tp0 md0 p n HA0 HL HCL) as (t & T1 & T2 & T3 & T4 & _).
  destruct (junkF_ok_min A rho tp0 md0 HA0) as (jv & JM & Hjv).
  assert (HTJ0 : tjv_ok A rho p n t jv) by exact (conj (conj T1 (conj T2 (conj T3 T4))) Hjv).
  apply (fi_prefix Wai_LTCf Dai_LTCf Wbi_LTCf Wci_LTCf Certi_LTCf ok A Kc rho tp Q p n t jv Hii HKc Hok).
  intros rho2 ML. set (A1 := set_inited A).
  pose proof (tjv_ok_mid A rho rho2 tp0 md0 p n t jv HA0 HL ML HTJ0) as HTJ. fold A1 in HTJ.
  pose proof ML as (AG & _ & RMO).
  assert (EID : rhoF_of A1 rho2 p n t jv = rho2) by exact (rhoF_of_id A rho rho2 p n t jv AG).
  assert (E12 : bv_unsigned (rw rho2 12%positive) = p) by (rewrite <- (proj1 AG 12%positive) by (unfold GW; lia); reflexivity).
  assert (E13 : bv_unsigned (rw rho2 13%positive) = n) by (rewrite <- (proj1 AG 13%positive) by (unfold GW; lia); reflexivity).
  assert (AGNF : agree_vals NF rho rho2).
  { pose proof (rhoF_agree A rho p n t jv) as (Rw & Rl & _). destruct AG as [Gw Gl].
    split; [intros i Hi; rewrite (Rw i Hi); apply Gw; unfold NF, GW in *; lia | intros l; rewrite (Rl l); apply Gl]. }
  eapply triple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_mid CST XGL HCST HXGL HCST2 0 A Kc rho rho2 tp tp0 md0 w HA0 AGNF RMO Hw) |].
  apply (triple_pre_pure segsA ok _ _ (exists tp1 md1, AInvA segsA A1 rho2 tp1 md1)).
  { intros w [_ [HJ _]]. destruct HJ as (HA & _). exists tp, (cfg_model (w_cfg w)). exact HA. }
  intros (tp1 & md1 & HA1).
  assert (QC1 : qcondCx true A1) by exact QC.
  assert (HB1 : budget_ok_free A1) by exact HB.
  assert (HKM1 : aa_Km A1 + aa_Kf A1 <= KMAX) by exact HKM.
  assert (IFF : instG_facts false (Wcan 0) UStopLe (NVC true) (VFC true) (rhoC_of A1 rho2 p n t jv) p n (N8 n) (topG (aa_geom A1))).
  { destruct HTJ as [HT HJV]. exact (instG_here_C A1 rho2 tp1 md1 p n HA1 HL HCL eq_refl E12 E13 t HT jv HJV true QC1 false (Wcan 0) UStopLe HHI). }
  destruct (repin_eqs A1 rho2 p n t jv EID) as (PW & PL & PM).
  eapply triple_conseq; [intros w Hw; exact (mid_repin_T A1 Kc rho2 (rhoC_of A1 rho2 p n t jv) tp w PW PL PM Hw) | intros w Hw; exact Hw |].
  eapply triple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_refill_T CST XGL A1 Kc rho2 tp w Hw) |].
  pose proof (ig_rig _ _ _ _ _ _ _ _ _ _ IFF rho2 (agree_below_vals _ _ _ (rhoF_agree (refillA A1 24) rho2 p n t jv))) as HR.
  assert (Hn2 : bv_unsigned (rw rho2 13%positive) <= kQuarantineMax) by (rewrite E13; exact Hn).
  intros k Hg w Hw.
  destruct (g_instantiate_mid false (NVC true) (VFC true) Wbm_LTCf Wcm_LTCf Wdm_LTCf Fb_LTCf XIm_LTCf A1 Kc (rhoC_of A1 rho2 p n t jv) (rhoC_of A1 rho2 p n t jv) tp w p n (N8 n)
              (agree_below_refl _ _) IFF Hw) as (_ & Hw1 & HO).
  exact (free_spine_m_LTCf (KEEPD CST XGL A1) ok A1 Kc rho2 (rhoC_of A1 rho2 p n t jv) tp _ HKc Hok HR Hn2 HO eq_refl HST
           (hdf_LTCf A1 Kc rho2 tp1 md1 _ _ t jv HKc HKM1 HA1 HL HCL E12 HTJ QC1 ok _ Hok Hokp)
           (tail_LTCf ok A1 Kc rho2 tp p n t jv tp1 md1 HKc Hok Hokp HDS HA1 HB1 E12 E13 HL HCL eq_refl QC1 HR JM)
           (rhoC_of A1 rho2 p n t jv) k Hg w Hw1).
Qed.

Theorem efree_lo_Cf_T : ltac2:(tb__ "0|2|
S35S30S1aS8S2dQ40M0A1A1S2cG0S1bR2PcA2A2S5S2cG0S1bR3PdA2A2S5S42S18S7aR4R3SaScS16S41A2M1SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;R6R5A5A4SbG1A1A3A5S48S31R6A1S28S29R4R3A2S63A2S0S7S38R9A1S6A3S6aS6RaA2S28R6S62A2S8fRbA1S49S18S3eS18S8aRdRcA2S7cS32A1RbRaA5R7A3F_;F_;F_;F_;F_;F_;TQ;Tn;Tp;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp p n Q HKc HHI Hii QC Hn HDS. pose proof (cls_hyp_blk false p n HHI) as HCL.
  apply (etriple_pre_pure segsA _ _ (aa_Km A + aa_Kf A <= KMAX)); [intros w Hw; exact (entry_KM_T A Kc rho tp w Hw)|]. intros HKM.
  apply (etriple_pre_pure segsA _ _ (1 <= ag_stack_top (aa_geom A) <= HBz (topG (aa_geom A)))); [intros w Hw; exact (entry_geom_T HGEO A Kc rho tp w Hw)|]. intros HST.
  apply (etriple_pre_pure segsA _ _ (entry_pureC false (Wcan 0) UStopLe true A rho)); [intros w Hw; exact (entry_pure_C_T false true A Kc rho tp w HHI Hii QC Hw)|].
  intros (HL & HB & (tp0 & md0 & HA0) & t & jv & HTJ & HJM & IFF). fold p n in HL, HTJ, IFF.
  eapply etriple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_refill_T CST XGL A Kc rho tp w Hw) |].
  intros w Hw.
  destruct (t_instantiate false (NVC true) (VFC true) Wa_LTCf Da_LTCf Wb_LTCf Wc_LTCf Wd_LTCf Fb_LTCf XI_LTCf A Kc rho (rhoC_of A rho p n t jv) tp w p n (N8 n)
              (rhoF_agree (refillA A 24) rho p n t jv) IFF Hw) as (HR & Hw1 & HO).
  exact (efree_spine_LTCf (KEEPD CST XGL A) A Kc rho (rhoC_of A rho p n t jv) tp _ HKc HR Hn HO eq_refl HST
           (hdfe_LTCf A Kc rho tp0 md0 _ _ t jv HKc HKM HA0 HL HCL eq_refl HTJ QC _)
           (etail_LTCf A Kc rho tp p n t jv tp0 md0 HKc HDS HA0 HB eq_refl eq_refl HL HCL Hii QC HR HJM)
           (rhoC_of A rho p n t jv) w Hw1).
Qed.
Theorem efree_lo_ia0_Cf_T : ltac2:(tb__ "0|2|
S35S30S1aS8S2dQ40M0A1A1S2cG0S1bR2PcA2A2S5S2cG0S1bR3PdA2A2S5S42S18S7aR4R3SaScS16S41A2M1SeS16S41S7bS32A1S33S65S18A1VCST;VXGL;R6R5A5A4SbG1A1A3A5S48S31R6A1S28S29R4R3A2S63A2S0S7S38R9A1SdA3S6aS6RaA2S28R6S62A2S8fRbA1S49S18S3eS18S8aRdRcA2S7cS32A1RbRaA5R7A3F_;F_;F_;F_;F_;F_;TQ;Tn;Tp;Ftp;Frho;FKc;FA;").
Proof.
  intros A Kc rho tp p n Q HKc HHI Hii QC Hn HDS. pose proof (cls_hyp_blk false p n HHI) as HCL.
  apply (etriple_pre_pure segsA _ _ (aa_Km A + aa_Kf A <= KMAX)); [intros w Hw; exact (entry_KM_T A Kc rho tp w Hw)|]. intros HKM.
  apply (etriple_pre_pure segsA _ _ (1 <= ag_stack_top (aa_geom A) <= HBz (topG (aa_geom A)))); [intros w Hw; exact (entry_geom_T HGEO A Kc rho tp w Hw)|]. intros HST.
  apply (etriple_pre_pure segsA _ _ (In (p, n) (aa_live A) /\ budget_ok_free A /\ exists tp0 md0, AInvA segsA A rho tp0 md0)).
  { intros w [_ [HJ _]]. destruct HJ as (HA & _ & HL & _ & _ & HB & _). split; [exact HL | split; [exact HB | exists tp, (cfg_model (w_cfg w)); exact HA]]. }
  intros (HL & HB & tp0 & md0 & HA0).
  destruct (blkF_mem A rho tp0 md0 p n HA0 HL HCL) as (t & T1 & T2 & T3 & T4 & _).
  destruct (junkF_ok_min A rho tp0 md0 HA0) as (jv & JM & Hjv).
  assert (HTJ0 : tjv_ok A rho p n t jv) by exact (conj (conj T1 (conj T2 (conj T3 T4))) Hjv).
  apply (efi_prefix Wai_LTCf Dai_LTCf Wbi_LTCf Wci_LTCf ECerti_LTCf A Kc rho tp Q p n t jv Hii HKc).
  intros rho2 ML. set (A1 := set_inited A).
  pose proof (tjv_ok_mid A rho rho2 tp0 md0 p n t jv HA0 HL ML HTJ0) as HTJ. fold A1 in HTJ.
  pose proof ML as (AG & _ & RMO).
  assert (EID : rhoF_of A1 rho2 p n t jv = rho2) by exact (rhoF_of_id A rho rho2 p n t jv AG).
  assert (E12 : bv_unsigned (rw rho2 12%positive) = p) by (rewrite <- (proj1 AG 12%positive) by (unfold GW; lia); reflexivity).
  assert (E13 : bv_unsigned (rw rho2 13%positive) = n) by (rewrite <- (proj1 AG 13%positive) by (unfold GW; lia); reflexivity).
  assert (AGNF : agree_vals NF rho rho2).
  { pose proof (rhoF_agree A rho p n t jv) as (Rw & Rl & _). destruct AG as [Gw Gl].
    split; [intros i Hi; rewrite (Rw i Hi); apply Gw; unfold NF, GW in *; lia | intros l; rewrite (Rl l); apply Gl]. }
  eapply etriple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_mid CST XGL HCST HXGL HCST2 0 A Kc rho rho2 tp tp0 md0 w HA0 AGNF RMO Hw) |].
  apply (etriple_pre_pure segsA _ _ (exists tp1 md1, AInvA segsA A1 rho2 tp1 md1)).
  { intros w [_ [HJ _]]. destruct HJ as (HA & _). exists tp, (cfg_model (w_cfg w)). exact HA. }
  intros (tp1 & md1 & HA1).
  assert (QC1 : qcondCx true A1) by exact QC.
  assert (HB1 : budget_ok_free A1) by exact HB.
  assert (HKM1 : aa_Km A1 + aa_Kf A1 <= KMAX) by exact HKM.
  assert (IFF : instG_facts false (Wcan 0) UStopLe (NVC true) (VFC true) (rhoC_of A1 rho2 p n t jv) p n (N8 n) (topG (aa_geom A1))).
  { destruct HTJ as [HT HJV]. exact (instG_here_C A1 rho2 tp1 md1 p n HA1 HL HCL eq_refl E12 E13 t HT jv HJV true QC1 false (Wcan 0) UStopLe HHI). }
  destruct (repin_eqs A1 rho2 p n t jv EID) as (PW & PL & PM).
  eapply etriple_conseq; [intros w Hw; exact (mid_repin_T A1 Kc rho2 (rhoC_of A1 rho2 p n t jv) tp w PW PL PM Hw) | intros w Hw; exact Hw |].
  eapply etriple_conseq; [intros w Hw; exact Hw | intros w Hw; exact (post_refill_T CST XGL A1 Kc rho2 tp w Hw) |].
  pose proof (ig_rig _ _ _ _ _ _ _ _ _ _ IFF rho2 (agree_below_vals _ _ _ (rhoF_agree (refillA A1 24) rho2 p n t jv))) as HR.
  assert (Hn2 : bv_unsigned (rw rho2 13%positive) <= kQuarantineMax) by (rewrite E13; exact Hn).
  intros w Hw.
  destruct (g_instantiate_mid false (NVC true) (VFC true) Wbm_LTCf Wcm_LTCf Wdm_LTCf Fb_LTCf XIm_LTCf A1 Kc (rhoC_of A1 rho2 p n t jv) (rhoC_of A1 rho2 p n t jv) tp w p n (N8 n)
              (agree_below_refl _ _) IFF Hw) as (_ & Hw1 & HO).
  exact (efree_spine_m_LTCf (KEEPD CST XGL A1) A1 Kc rho2 (rhoC_of A1 rho2 p n t jv) tp _ HKc HR Hn2 HO eq_refl HST
           (hdfe_LTCf A1 Kc rho2 tp1 md1 _ _ t jv HKc HKM1 HA1 HL HCL E12 HTJ QC1 _)
           (etail_LTCf A1 Kc rho2 tp p n t jv tp1 md1 HKc HDS HA1 HB1 E12 E13 HL HCL eq_refl QC1 HR JM)
           (rhoC_of A1 rho2 p n t jv) w Hw1).
Qed.
End ALTCf.
End F0T_aLTCf.

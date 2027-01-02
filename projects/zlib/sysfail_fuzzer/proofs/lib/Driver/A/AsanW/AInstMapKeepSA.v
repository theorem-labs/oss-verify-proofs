(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Arr ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ACanary. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepExt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import APoisonR_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecStore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import FsKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_adepot. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFake_arep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AInstance. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADslRanges. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeNull. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_apoison_remap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AMalloc. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AInstanceMSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeAll.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFreeRecI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ARecW2T8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_amerge. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_adorecW4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_arta. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ASysUnmapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ASysRelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMapKeepA AMallocKeepSA AFreeNullKeepSA.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.



Theorem AHI_malloc_keep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.amalloc_mk_stmt aci_I AHEAP_I.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMallocKeepSA.amalloc_all_keep adepot_iface AQUAR AFAKE AH_laws
           poison_remap_proof aci_I aci_okQ aci_ok2).
Qed.

Theorem AHI_free_keep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.afree_mk_stmt aci_I AHEAP_I.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFreeAll.afree_total_keep adepot_iface AFAKE AHQ_laws aci_I aci_okQ aci_ok2
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFreeRecI.adepot_mframe_I
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFreeRecI.afake_mframe_AFAKE
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARecW2T8.rec_spec8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_amerge.merge_spec
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_adorecW4.dorec_closed OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_arta.rta_spec
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASysUnmapP.unm_stmtA_ok
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ASysRelP.rel_stmtA_ok))).
Qed.

Theorem AHI_free_null_keep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.afree_null_mk_stmt aci_I AHEAP_I.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFreeNullKeepSA.afree_nullP_keep adepot_iface ASEC_of AFAKE AH_laws aci_I aci_okQ).
Qed.

 
Theorem AI_SA_mapkeep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.AI_mapkeep AI_SA.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.AI_mapkeep.
  split; [exact AHI_malloc_keep | split; [exact AHI_free_keep | exact AHI_free_null_keep]].
Qed.
End CANSEC1.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_nsiteA A_nsiteS RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciCellsSAU AciCellsStatSAU AciLocaleSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a GlobRelroA CalleeSnp6aP AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FakeHeapAU GlobalShadowAU MemsetHeapAU LiteralNoteAU.
Import ListNotations.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Ltac operation_frame :=
  first [exact (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full)
        |exact (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full)
        |exact GlobalShadowAU.gs_frame_AI_SA].

Ltac note_laws :=
  first [operation_frame
             |exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok
             |exact (fun L RNG st LB m H => GlobRelroA.stdout_sho_artA m (AMalloc_iface.AI_rtcells AI L RNG st LB m H))
             |exact FakeHeapAU.gzv_frel_SA |exact (MemsetHeapAU.rtms_heapA AI)
             |exact SmOcc6a.stack_malloc_occ6a_0 |exact SmOcc6a.stack_malloc_occ6a_3
             |exact FakeHeapAU.gzv_fake_flag_SA
             |exact CalleeSnp6aP.vsnprintf_run6a_proof |apply AsanFwrite6a.fwrite_run6a_ok |idtac].
Ltac cell_end iv I := exists iv; split; [apply AInstanceFSAU.AI_of_DRV_CI; exact I|lia].
Ltac operation_cell :=
  first [solve [destruct AciCellsStatSAU.cell_dslcSAU as (iv & I & L & H); cell_end iv I]
        |solve [destruct AciCellsSAU.cell_errnoSAU as (iv & I & L & H); cell_end iv I]
        |solve [destruct AciCellsSAU.cell_rauxvSAU as (iv & I & L & H); cell_end iv I]
        |solve [destruct AciCellsStatSAU.cell_stdout_fileSAU as (iv & I & L & H); cell_end iv I]
        |solve [destruct AciCellsStatSAU.cell_stdout_bufSAU as (iv & I & L & H); cell_end iv I]].
Theorem note_call {rc : runConstT} : A_nsiteS.note_siteA_stmt LR HP AI.
Proof. apply A_nsiteA.note_siteA; note_laws. all: operation_cell. Qed.
Theorem note_literal_call {rc : runConstT} : LiteralNoteAU.note_site_literal LR HP AI.
Proof. apply LiteralNoteAU.note_call_literal; note_laws. all: operation_cell. Qed.

Theorem note_runtime_call {rc : runConstT} : LiteralNoteAU.note_site_runtime LR HP AI.
Proof. apply LiteralNoteAU.note_call_runtime; note_laws. all: operation_cell. Qed.

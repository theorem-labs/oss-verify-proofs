(** * MgEqU.MgEqTopU6 — minigzip's UBSan equivalence ROW, closed (       , 2026-11-04; TL 08:36Z item 1)

    MgEqU/MgEqLinkU's [mg_ubsan_equiv_row_inst] (the row at the graded images, from [IMPL_U_STMT]) at        's
    premise-free [MgTopsU6.impl_u_u6c] (MgU/MgH/ImplMgU's [impl_u_of_prem] at MgU6Inst's [u6_prem_closed]).
    [mg_ubsan_equiv_row] states the row in the graded statement's form: strong_universal_error_free_T_scfg_budgets at
    alloc_forced_cfg and the shipped budgets, the plain image Src_zlib_minigzip_fuzzer_repro (source) and
    Tgt_minigzip_fuzzer_ubsan (target).  NEW.  No Axiom, no Admitted. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgU.MgH Require MgTopsU6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU Require MgEqLinkU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require FOCore.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.

Definition mg_ubsan_equiv_row_u6c :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU.MgEqLinkU.mg_ubsan_equiv_row_inst
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgU.MgH.MgTopsU6.impl_u_u6c.

Theorem mg_ubsan_equiv_row :
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence.strong_universal_error_free_T_scfg_budgets
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO.FOCore.alloc_forced_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_target
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.phdrs)
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof. exact mg_ubsan_equiv_row_u6c. Qed.

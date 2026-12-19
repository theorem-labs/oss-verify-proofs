(** * HaltsTopUOkr — the top file of the UBSan halts row with the exit statuses 0 and 2, for the UBSan build of
      minigzip_fuzzer

    [mg_halts_ubsan_okr_row] is [HaltsAllowed.halts_allowed_T_scfg_budgets] at [Run.forced_only_cfg],
    [Equivalence.ShippedBudgets.lim_source] and [OkrExitsIn.okr_codes] over the image names of
    World/Tgt_minigzip_fuzzer_ubsan.  It is OkrHaltsU's [mg_halts_ubsan_g_okr] at the plugs of HaltsTopU's
    [mg_halts_ubsan_u6c] (MgU/MgH/MgU6Inst's [u6_prem_closed], HaltsTopU's [r2l_ok], MgH/MgHaltsG's fuel and strerror
    bound, Mg3/MgS3Fin's [fin1T_ok] / [fin2T_ok]) and OkrProgExits' [prog_mg_exits_okr_at] at the UBSan read stage.
    MgH/MgHaltsG's [LC_MG] is MgH/MgHaltsG's [lc_mg_ok]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require HaltsTopU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgU6Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require OkrExitsIn OkrProgExits OkrHaltsU.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.
From Stdlib Require Import ZArith.

Theorem mg_halts_ubsan_okr_row :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrExitsIn.okr_codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  pose proof OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.lc_mg_ok as LC.
  exact (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrHaltsU.mg_halts_ubsan_g_okr
           (fun _ _ => None) (Z.to_nat (2 ^ 62 + 4))
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_closed
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.mg_gfuel
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.mg_se
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3Fin.fin1T_ok
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3Fin.fin2T_ok
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopU.r2l_ok
           LC
           (fun CE__ segs mo argv =>
              OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrProgExits.prog_mg_exits_okr_at
                (fun _ _ => None) (Z.to_nat (2 ^ 62 + 4)) CE__ segs
                OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib.ImageU.ustage_mg mo argv)).
Qed.

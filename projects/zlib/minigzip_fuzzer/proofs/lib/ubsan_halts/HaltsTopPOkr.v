(** * HaltsTopPOkr — the top file of the plain halts row with the exit statuses 0 and 2, for the Plain build of
      minigzip_fuzzer

    [mg_halts_plain_okr_row] is [HaltsAllowed.halts_allowed_T_scfg_budgets] at [Run.forced_only_cfg],
    [Equivalence.ShippedBudgets.lim_source] and [OkrExitsIn.okr_codes] (the statuses 0 and 2) over the image names of
    World/Src_zlib_minigzip_fuzzer_repro.  It is OkrHaltsP's [mg_halts_plain_g_okr] at the plugs of
    MgH/MgHaltsG's [mg_halts_plain_r2l] (the fuel, the strerror bound, Mg3/MgS3Fin's [fin1T_ok] / [fin2T_ok],
    HaltsTopP's [r2l_ok]) and OkrProgExits' [prog_mg_exits_okr], with MgH/MgHaltsG's [LC_MG] from MgH/MgHaltsG's
    [lc_mg_ok]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require HaltsTopP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require OkrExitsIn OkrProgExits OkrHaltsP.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_minigzip_fuzzer_repro.
From Stdlib Require Import ZArith.

Theorem mg_halts_plain_okr_row :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrExitsIn.okr_codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  pose proof OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.lc_mg_ok as LC.
  exact (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrHaltsP.mg_halts_plain_g_okr
           (fun _ _ => None) (Z.to_nat (2 ^ 62 + 4))
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.mg_gfuel
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.mg_se
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3Fin.fin1T_ok
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3Fin.fin2T_ok
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.HaltsTopP.r2l_ok
           LC
           (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts.OkrProgExits.prog_mg_exits_okr
              (fun _ _ => None) (Z.to_nat (2 ^ 62 + 4)))).
Qed.

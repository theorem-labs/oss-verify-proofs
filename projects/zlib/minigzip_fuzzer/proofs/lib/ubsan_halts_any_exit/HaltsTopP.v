(** * HaltsTopP — the top halts file of this proof library, for the Plain build of minigzip_fuzzer

    [mg_halts_plain_row] is the Plain halts row over the image names of World/Src_zlib_minigzip_fuzzer_repro (aliases
    of the repository's image of the Plain build): [HaltsAllowed.halts_allowed_T_scfg_budgets] at
    [Run.forced_only_cfg], [Equivalence.ShippedBudgets.lim_source] and [HaltsAllowed.AnyExit.codes].  It is
    MgH/MgHaltsG's [mg_halts_plain_r2l] with Mg3/MgS3J's R2L from MgH/MgR2J2's [r2j2_ok] and Mg3/MgR2RT's [r2rt]
    ([r2l_ok]).  minigzip_fuzzer never calls the model's vsnprintf, so it is [fun _ _ => None].  MgH/MgHaltsG's
    [LC_MG], the three launch clauses of every input, is MgH/MgHaltsG's [lc_mg_ok] (from Run.valid_image).

    The first five Require lines load the library in five steps (GzC3/BrSnprintf, GzI/IInflPostP, GzInst/GzOblMg,
    MgP/MgHcallGC, then the modules of the top), each about a fifth of it or less, so that no one sentence loads all
    of it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require BrSnprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInflPostP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require MgHcallGC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgHaltsG MgR2J2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3J MgR2RT.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Src_zlib_minigzip_fuzzer_repro.

(** Mg3/MgS3J's R2L (R2J2 /\ R2RT). *)
Definition r2l_ok : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3J.R2L :=
  conj OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgR2J2.r2j2_ok OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgR2RT.r2rt.

(** The Plain halts row at [Run.forced_only_cfg]. *)
Theorem mg_halts_plain_row :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.AnyExit.codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  exact (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.mg_halts_plain_r2l
           (fun _ _ => None) r2l_ok OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.lc_mg_ok).
Qed.

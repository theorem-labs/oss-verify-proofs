(** * HaltsTopU — the top halts file of this proof library, for the UBSan build of minigzip_fuzzer

    [mg_halts_ubsan_row] is the UBSan halts row over the image names of World/Tgt_minigzip_fuzzer_ubsan (aliases of
    the repository's image of the UBSan build): [HaltsAllowed.halts_allowed_T_scfg_budgets] at [Run.forced_only_cfg],
    [Equivalence.ShippedBudgets.lim_source] and [HaltsAllowed.AnyExit.codes].  It is MgU/MgH/MgHaltsU's
    [mg_halts_ubsan_r2l] at MgU/MgH/MgU6Inst's [u6_prem_closed], with Mg3/MgS3J's R2L from MgH/MgR2J2's [r2j2_ok] and
    Mg3/MgR2RT's [r2rt] ([r2l_ok]).  minigzip_fuzzer never calls the model's vsnprintf, so it is [fun _ _ => None].
    MgH/MgHaltsG's [LC_MG], the three launch clauses of every input, is MgH/MgHaltsG's [lc_mg_ok] (from
    Run.valid_image).

    The other Definitions are the same two tops (the halts row and MgU/MgH/ImplMgU's [impl_u_of_prem]) at
    MgU6Inst's other instances: [u6_prem_of_open] (its 14 premises left) and [u6_prem_of_infl] (inflate's twelve
    model statements left).  No Axiom, no Admitted.

    The first seven Require lines load the library in seven steps (GzI/IEndP, GzI/IInflPostP, Mg3/MgR2RT,
    MgT/TdInst, MgH/MgHaltsG, MgU/GzInst/GzOblMgEUT, then the modules of the tops), each about a fifth of it or
    less, so that no one sentence loads all of it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IEndP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInflPostP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgR2RT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdInst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzOblMgEUT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgHaltsU ImplMgU MgU6Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgR2J2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3J MgR2RT.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.

(** Mg3/MgS3J's R2L (R2J2 /\ R2RT). *)
Definition r2l_ok : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgS3J.R2L :=
  conj OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgR2J2.r2j2_ok OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3.MgR2RT.r2rt.

Definition mg_halts_ubsan_u6 vs Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 R2 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgHaltsU.mg_halts_ubsan_r2l vs
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_open Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6) R2.

(** The halts row with R2L discharged: what is left is u6_prem_of_open's 14 premises. *)
Definition mg_halts_ubsan_u6r vs Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  mg_halts_ubsan_u6 vs Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 r2l_ok.

Definition impl_u_u6 Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgU.impl_u_of_prem
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_open Ho Hl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6).

(** With OPEN / LSEEK discharged (MgU6Inst's [u6_prem_of_infl]): the two tops over inflate's twelve model
    statements only. *)
Definition mg_halts_ubsan_u6i vs F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgHaltsU.mg_halts_ubsan_r2l vs
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_infl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6) r2l_ok.

Definition impl_u_u6i F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgU.impl_u_of_prem
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_infl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6).

(** The two tops with no premise of MgU6Inst: [u6_prem_closed], and the halts row's R2L by [r2l_ok]. *)
Definition mg_halts_ubsan_u6c vs :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgHaltsU.mg_halts_ubsan_r2l vs
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_closed r2l_ok.

Definition impl_u_u6c :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgU.impl_u_of_prem
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_closed.

(** The UBSan halts row at [Run.forced_only_cfg]. *)
Theorem mg_halts_ubsan_row :
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.AnyExit.codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  exact (mg_halts_ubsan_u6c (fun _ _ => None)
           OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.lc_mg_ok).
Qed.

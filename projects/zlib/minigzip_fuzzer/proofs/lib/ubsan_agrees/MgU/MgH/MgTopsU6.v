(** * MgU.MgH.MgTopsU6 — minigzip's two UBSan tops at U6's instance (       , TL 07:00Z item 1, 2026-11-04)

    [mg_halts_ubsan_u6]: the UBSan halts row (MgU/MgH/MgHaltsU's [mg_halts_ubsan_r2l]) and [impl_u_u6]: the UBSan
    equivalence's impl body (MgU/MgH/ImplMgU's [impl_u_of_prem],        's IMPL_U_STMT form), each at
    MgU/MgH/MgU6Inst's [u6_prem_of_open].  What they still take is that theorem's named premises (OPEN / LSEEK at MU,
    inflate's twelve model statements); the halts row's R2L is discharged here ([r2l_ok], [mg_halts_ubsan_u6r]).
    No Axiom, no Admitted.  NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgHaltsU ImplMgU MgU6Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgR2J2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3J MgR2RT.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Tgt_minigzip_fuzzer_ubsan.

(** R2L (Mg3/MgS3J: R2J2 /\ R2RT) from        's MgH/MgR2J2 [r2j2_ok] and pc-inflate's Mg3/MgR2RT [r2rt] (mgr4's
    MgHaltsH / MgHaltsI route, laid into this tree). *)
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

(** With OPEN / LSEEK at MU discharged (       's GzOpenLseekMUI, through u6_prem_of_infl): the two tops over inflate's
    twelve model statements only. *)
Definition mg_halts_ubsan_u6i vs F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgHaltsU.mg_halts_ubsan_r2l vs
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_infl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6) r2l_ok.

Definition impl_u_u6i F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6 :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgU.impl_u_of_prem
    (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_of_infl F1 F2 F3 F4 F5 F6 D1 D2 D3 D4 D5 D6).

(** THE TWO UBSAN TOPS WITH NO PREMISE: U6 at MgU6Inst's [u6_prem_closed] (inflate's twelve by        's MgInfl12U),
    and the halts row's R2L by [r2l_ok]. *)
Definition mg_halts_ubsan_u6c vs :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgHaltsU.mg_halts_ubsan_r2l vs
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_closed r2l_ok.

Definition impl_u_u6c :=
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.ImplMgU.impl_u_of_prem
    OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgU6Inst.u6_prem_closed.

(** The UBSan halts row in the GRADED statement's form (Proof.v's halts_allowed_zlib_minigzip_fuzzer_halts_ubsan, whose
    HaltsCfgForcedOnly.cfg is Run.forced_only_cfg), as        's MgH/MgHaltsI closes the plain row: the model's
    vsnprintf is never called by minigzip's harness.  On lps #2049 it takes MgH/MgHaltsG's three launch clauses of
    every input ([LC_MG]), which Run.valid_image does not state on this model. *)
Theorem mg_halts_ubsan_row :
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgHaltsG.LC_MG ->
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.halts_allowed_T_scfg_budgets
    LinuxProcessSemantics.LinuxProcessSem.Run.forced_only_cfg
    LinuxProcessSemantics.EquivalenceDefinition.Equivalence.ShippedBudgets.lim_source
    LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed.AnyExit.codes
    (LinuxProcessSemantics.LinuxProcessSem.MemImageType.mkImage
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.loaded_segments
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.init_pc
       OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World.Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof. exact (mg_halts_ubsan_u6c (fun _ _ => None)). Qed.

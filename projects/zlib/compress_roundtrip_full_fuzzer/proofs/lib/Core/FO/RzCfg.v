(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * FO.RzCfg: [rz_cfg], the configuration gzio's ASan realization framework is stated at.  Written by
                                (step 1) in its own module, so FO/FOCore keeps the plain tree's text (team lead
            the equivalence union then holds one FOCore and one copy of everything above it). *)
From Stdlib Require Import ZArith List Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.

(** The configuration the realization framework is stated at (AS/ShapeAlg's [realizes], AS/SpinAlg's [srealizes],
    Lib/RzCPS and the node kits on them): gzio's ASan classifier row is at [alloc_forced_cfg] (         's eq-mode
    text; the classifier-row stage, team            ;        's W7 twin). *)
Definition rz_cfg : SpuriousCfg := alloc_forced_cfg.

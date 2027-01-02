(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.FrmA — the hole's frame as A5 consumes it (      ,           ).  NEW.
    Moved out of W5D/A4EHypA so that the A5 top (W5D/A5TopA) no longer Requires A4EHypA (HOLD: its A4E witness waits
    for A4 r5b).  The body is A4EHypA r2's [FRm] word for word, with its five Section variables as parameters: the hole
    model's mstrip is the ASan run's initial model's (       's frame), its entry counts and its limit (       's
               MAIN facts, in numeric form), and its tid is in range (       's MAIN has tid_ok).
             (G18A, lps 7706): the size and count bounds are StartupRtAI.entry_counts' new ones, ENTRY_TOTSZ +
    RESX_BYTES and n_res + RESX_N + ENTRY_MAPS = 24 (the launch's vDSO pair). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct
  Asan.AS.AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.AS.AsanPlanSound.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Open Scope Z_scope.

Definition FRm (rA : list (word * word)) (bA mbA spA : word) (limA : Z) (c : config) (inp : ProcInput) : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.AS.AsanPlanSound.APS.mstrip (cfg_model c) =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.AS.AsanPlanSound.APS.mstrip (init_model rA bA
    mbA spA limA inp)
  /\ eager_used (cfg_model c) <= 16519168
  /\ gw_sizes (vm_reserved (m_vmmaps (cfg_model c)) ++ vm_maps (m_vmmaps (cfg_model c))) <= 17729664598016 + 81920
  /\ (length (vm_reserved (m_vmmaps (cfg_model c)) ++ vm_maps (m_vmmaps (cfg_model c))) <= 24)%nat
  /\ vm_limit (m_vmmaps (cfg_model c)) = 2 ^ 39
  /\ (forall t', m_tid (cfg_model c) = Some t' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.AS.AsanPlanSound.APS.tid_ok t').

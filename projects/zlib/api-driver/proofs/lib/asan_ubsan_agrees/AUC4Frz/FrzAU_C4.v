(* SPDX-License-Identifier: MIT *)
(** * AUC4Frz.FrzAU_C4 (         , the AU C4 owner): THE TWO FROZEN AU C4 CONCLUSIONS, as Prop texts over       alone.
    - [AU_C4_agrees]: the conclusion of D17b/DUAU/Tr2/Sp/AsanTopC.zc_dsl_asan_closed; word for word the premise of
               's Top/Bridge_asan_ubsan_agrees.asan_ubsan_agrees_bridge (l.18-24).
    - [AU_C4_srz]: the conclusion of D17b/DUAU/Tr2/Sp/AsanTopC.zc_dsl_asan_srz_closed; word for word the premise of
               's Halts/AsanHaltsR2.asan_ubsan_halts_hi_r2 (l.80-94), its           section 0(b).
    The AU C4 texts state their theorems with these words; this file only names the two Props for the freeze. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.

Definition AU_C4_agrees : Prop :=
  strong_universal_error_free_T_scfg_budgets OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO.FOCore.alloc_forced_cfg
    SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs)
    (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs).

Definition AU_C4_srz : Prop :=
  exists (R : Type) (t : ProcInput -> ExecEntry -> itree node R) (mo : ProcInput -> ExecEntry -> Model),
     forall (en : ExecEntry) (inp : ProcInput),
       valid_entry
         (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs) en inp ->
       valid_input_either inp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.SpinAlgU2.srealizes
         (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs inp (en_sp en) (en_mmap_base en))
         (init_config
            (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs inp (en_sp en) (en_mmap_base en))
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs (en_sp en) (en_brk en) (en_mmap_base en)
            (en_draw en) target_alloc_limit inp)
         (tree_traces (t inp en) (mo inp en)).

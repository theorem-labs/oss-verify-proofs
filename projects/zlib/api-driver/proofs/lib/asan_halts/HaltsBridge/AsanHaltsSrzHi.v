(* SPDX-License-Identifier: MIT *)
(** * AsanHaltsSrzHi: every valid launch of the ASan world image exits, at [target_alloc_limit], from the closed
    srealizes fact of the ASan agreement library.

    [AsanTopC.zc_dsl_asan_srz_closed] gives, for some node-tree family [t] and model family [mo], a [srealizes] of
    the run of the ASan world image from its initial configuration at [target_alloc_limit] by the traces of
    [t inp en] from [mo inp en].  [HaltsAU2.halts_of_srealizes_lim] turns such a fact into [must_exit_in_scfg] once the
    trace family ends only in exits, and [HaltsAU2.tree_traces_ends_in_any] gives that for every tree family.  So no
    premise is left.  The world image is named by its full path, since the agreement library holds other modules of
    the same short name. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AS Require Import ShapeAlgU2 SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import TopLevelGenU2.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AsanTopC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_halts.ApiAsanHalts Require Import ShapeHaltsAU2 HaltsAU2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(** HALTS for any tree family the ASan run realizes *)
Lemma asan_halts_hi_of_tree : forall {R : Type} (t : ProcInput -> ExecEntry -> itree node R)
    (mo : ProcInput -> ExecEntry -> Model),
  (forall en inp,
    valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs) en inp ->
    valid_input_either inp ->
    srealizes (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs inp (en_sp en)
                 (en_mmap_base en))
      (init_config (run_segments OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs inp (en_sp en)
                      (en_mmap_base en))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) target_alloc_limit inp)
      (tree_traces (t inp en) (mo inp en))) ->
  forall en inp,
    valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes
      (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs)
      target_alloc_limit en inp.
Proof.
  intros R t mo H.
  apply (halts_of_srealizes_lim OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs target_alloc_limit
           (fun inp en => tree_traces (t inp en) (mo inp en))).
  intros en inp Hv Hi. cbv zeta. split; [exact (H en inp Hv Hi) | apply tree_traces_ends_in_any].
Qed.

(** THE fact: HALTS at [target_alloc_limit] for the ASan world image, with no open premise *)
Theorem asan_halts_hi_closed : forall en inp,
  valid_entry (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs) en inp ->
  valid_input inp ->
  must_exit_in_scfg alloc_forced_cfg AnyExit.codes
    (mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_init_pc
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.a_phdrs)
    target_alloc_limit en inp.
Proof.
  destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AsanTopC.zc_dsl_asan_srz_closed as (R & t & mo & H).
  exact (asan_halts_hi_of_tree t mo H).
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA ShadowA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg ABase AHeapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrMsgH3A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PenvKeepAS SspCellsA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation image := DAUSImg.psegsAUS.
Local Notation S := CalleeSnp6a.SNP6A_STK.
Section Runtime.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Lemma runtime L R st blocks m : AMalloc_iface.AHEAP AI L R st blocks m ->
  Stdio_kit.ashenv m /\ exists canary, ssp_cells m canary.
Proof.
  intros heap. split; [apply PenvKeepAS.artcells_ashenvP; exact (AMalloc_iface.AI_rtcells AI _ _ _ _ _ heap)|].
  rewrite AInstanceFSAU.AI_SA_E in heap. eapply SspCellsA.ssp_cellsA. exact heap.
Qed.

Lemma stack L R st blocks m sp lo : AMalloc_iface.AHEAP AI L R st blocks m ->
  ATOP <= lo -> lo <= sp - 32768 -> sp + 16 < al_top L ->
  ExecF.rng R (shadow_of lo) (shadow_of (al_top L) - shadow_of lo) ->
  Callee6a.asan_win m (sp - S) S /\ CalleeF6a.win_shad_rng R (sp - S) S.
Proof.
  intros heap floor room top shadow. pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ heap) as (_ & page & limit & _).
  rewrite AInstanceFSAU.AI_SA_E in heap. destruct heap as (_ & _ & [X [rep _]] & _).
  destruct rep as (_ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & mapped) & _).
  pose proof (@ATOP_lo rc) as high. pose proof (@ATOP_al16 rc) as align.
  assert (sN : S = 16480) by reflexivity.
  set (low := 64 * ((sp-S)/64)). set (hi := 64*((sp+63)/64)).
  assert (bracket : lo <= low /\ low <= sp - S /\ sp <= hi /\ hi <= al_top L /\ low < hi).
  { unfold low, hi. rewrite sN. Z.div_mod_to_equations. lia. }
  split.
  - split; [right; unfold HIGHMEM_LO; lia|]. split; [lia|]. exists low, hi.
    split; [unfold low; rewrite Z.mul_comm; apply Z.mod_mul; lia|].
    split; [unfold hi; rewrite Z.mul_comm; apply Z.mod_mul; lia|]. split; [lia|]. split; [lia|].
    eapply Shadow.wr_at_sub; [exact mapped| |].
    all: unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF, nshz, low, hi in *;
      rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
      try rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
  - unfold CalleeF6a.win_shad_rng. rewrite !GzErrMsgH3A.gem_shad_eqA.
    eapply ExecF.rng_sub; [exact shadow| |].
    all: unfold low,hi, shadow_of, SHB in *; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *; Z.div_mod_to_equations; lia.
Qed.
End Runtime.

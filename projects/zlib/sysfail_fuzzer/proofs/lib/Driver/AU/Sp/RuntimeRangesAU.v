(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsHeapA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition A_rt_pages (x : Z) : Prop :=
  (AddrAUS.sec_got_lo <= x < AddrAUS.sec_got_hi)
  \/ (AddrAUS.d__ZN14__interception11real_memcpyE <= x < AddrAUS.d__ZN14__interception11real_memsetE + 8)
  \/ (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE <= x < AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + AddrAUS.dz__ZN6__asan28asan_flags_dont_use_directlyE)
  \/ (AddrAUS.d___asan_shadow_memory_dynamic_address <= x < AddrAUS.d___asan_option_detect_stack_use_after_return + AddrAUS.dz___asan_option_detect_stack_use_after_return)
  \/ (AddrAUS.d__ZN6__asan21replace_intrin_cachedE <= x < AddrAUS.d__ZN6__asan10kMidMemEndE + 8)
  \/ (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE <= x < AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + AddrAUS.dz__ZN11__sanitizer21common_flags_dont_useE).
Lemma rt_cellsA_munch : forall W m m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, A_rt_pages x -> outside W x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros W m m' RT MU WM OUT.
  assert (K : forall x, A_rt_pages x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x).
  { intros x Hx. apply A_zallocA.rd_keep_eq.
    - apply MU. rewrite wa_unsigned by (unfold A_rt_pages in Hx; lia). apply OUT. exact Hx.
    - apply WM. }
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RT |- *.
  destruct RT as ((SG & SV) & UO & UG & (C1 & C2 & C3 & C4) & (L1 & L2)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in SG, SV.
  unfold uar_on, A_UAR in UO. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR in UG.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
  split; [split|]; [| | split; [| split; [| split]]].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SG|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SV|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
  - unfold uar_on, A_UAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact UO|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact UG|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_asan_mem in *. split; [| split; [| split]].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C1| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C2| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C3| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C4| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_layoutA in *. split.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact L1|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact L2|]. intros x Hx. cbn in Hx. apply K. unfold A_rt_pages. lia.
Qed.

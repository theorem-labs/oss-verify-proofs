(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AFakeOkA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AFake_sm0gP RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AInstance AFake_arep ABase AMalloc_iface F_adepot ARepQ ASec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Allocator.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAS R Q (MS regs F pc fc None M (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc + ofs))).


  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AInstanceFSA.AI_SA).
  #[local] Abbreviation result := (AFake_sm0gP.sm0g_postP F_adepot.adepot_iface ARepQ.AQUAR ASec.ASEC_of).
  #[local] Notation aligned := (Z.land (sp-96) (2^64-32)).
  Lemma enter L st blocks :
    heap L R st blocks m -> RtCellsA.rt_cellsA m -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
    x4=wz ABase.ATP -> ATOP+4096<=lo -> lo+4224<=sp -> sp<2^47 -> sp<=ABase.al_top L -> sp mod 16=0 ->
    rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> rng R lo (sp-lo) ->
    (forall m0 junk ms, munch [(sp-96,sp)] m m0 -> wmono psegsAS m m0 ->
      rw_cells psegsAS m0 (sp-96) (CharNativeFrameA.char_save [x23;x22;x21;x20;x19;x18;x9;x8;x1] junk) ->
      result L R (pc 100) (wz aligned) x3 x4 (wz sp) (wz aligned) x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 F fc st blocks lo m0 ms ->
      evtF psegsAS R Q ms) ->
    ev m (wz AddrAS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros H RT MI ST TP LOW DEP HI TOP AL RI RS K.
    pose proof (@RunDraw.atop_range rc) as TOP_RANGE.
    assert (UAR := proj1 (proj2 RT)). assert (SHBASE := proj2 (proj1 RT)).
    pose proof (AMalloc_iface.AI_relro AInstanceFSA.AI_SA L R st blocks m H) as REL.
    assert (GOTU : rw_cells psegsAS m AddrAS.a_gzputc_1 [C8 (wz AddrAS.d___asan_option_detect_stack_use_after_return)]) by
       (apply AFake_arep.relro_word;[exact REL|unfold ABase.ARELRO_LO;lia|unfold ABase.ARELRO_HI;lia|vm_compute;reflexivity]).
    assert (GOTS : rw_cells psegsAS m AddrAS.a_gzputc_2 [C8 (wz AddrAS.d___asan_shadow_memory_dynamic_address)]) by
       (apply AFake_arep.relro_word;[exact REL|unfold ABase.ARELRO_LO;lia|unfold ABase.ARELRO_HI;lia|vm_compute;reflexivity]).
    eapply CharNativeFrameA.entry;try solve [eassumption|unfold ATOP in *;lia|solve_rng].
    all: try lia.
    intros m0 junk MU WM MI0 ST0 FR.
    assert (H0:heap L R st blocks m0).
    { eapply GzCallInstSA.gzc_aheap_wrA with (lo:=lo)(sp:=sp)(W:=[(sp-96,sp)]);try solve [eassumption|lia].
      unfold GzCallA.gz_wr_okA. constructor;[left;cbn;lia|constructor]. }
    rewrite AInstanceFSA.AI_SA_E in H0.
    pose proof (proj1 (AFakeOkA.afake_factsA _ _ _ _ _ _ H0)) as RF.
    assert (AB:sp-127<=aligned<=sp-96).
    { change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by (unfold ATOP in *;lia). Z.div_mod_to_equations;lia. }
    assert (STA:stk psegsAS m0 lo aligned).
    { destruct ST0 as (LO & HIGH & MAPPED). split;[exact LO|]. split;[lia|]. intros i I. apply MAPPED;lia. }
    eapply evtF_cut.
    - eapply (AFake_sm0gP.stack_malloc_0_gPw _ _ _ AInstance.AHI_laws L R);try solve
          [exact H0|exact MI0|exact RF|exact TP|exact RI|exact LOW|now rewrite unsigned_lit by (unfold ATOP in *;lia)
           |rewrite unsigned_lit by (unfold ATOP in *;lia);unfold AFake_arep.SM_STACK;lia
           |rewrite unsigned_lit by (unfold ATOP in *;lia);solve_rng].
      all: replace (bv_unsigned (wz aligned)) with aligned by (rewrite unsigned_lit by lia;reflexivity);exact STA.
    - intros ms S. exact (K m0 junk ms MU WM FR S).
  Qed.
End Allocator.

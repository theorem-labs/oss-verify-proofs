(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: classblock_spec, calloc_hit_gen, calloc_pre_gen, calloc_popj_gen of F_acache3.v,
   F_acache4.v restated for any image and code address (1 function stepped by the shared step from code hypotheses; 15
   per-build addresses as section variables with range facts); cache_hit_post, calloc_pre_post copied over the image
   variable, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache3.v (lines
   17-126: its definitions, tactics and lemmas, classblock_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache4.v (lines 17-208: its
   definitions, tactics and lemmas, calloc_hit_gen, calloc_pre_gen, calloc_popj_gen among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache.v (lines 29-39:
   cache_hit_post); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache2.v (lines
   28-38: calloc_pre_post), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan
   image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/AKit, AsanW/F_acache, AsanW/F_acache2) dropped, so that this file
   loads no image; imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the
   names this file used from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF,
   Prog/AGen (which they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as
   atop_facts, as the global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 15 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Acache4PShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
Import AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
Import AsanW.KitCore.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import AsanW.KitCore.AKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts
  APrimFacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymTab SymAcc SymStore.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items (d_44 d_56 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_596 d_600 d_628 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m : Z) : list item := [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x01413023;
   IW 0x00163713; IW 0x00e60633; IW 0xfff64713; IW 0x02d77263; IA 10 d_44; IL (load_word 3 10 10) d_44 4;
   IW 0x00053583; IA 10 d_56; IL (addi_word 10 10) d_56 4; IJ 1 s__ZN11__sanitizer6ReportEPKcz; IW 0x00000513;
   IW 0x1bc0006f; IW 0x00900793; IW 0x00060713; IW 0x02f6e063; IW 0xfff68713; IW 0x00e6f733; IW 0x1c071263;
   IW 0x00c68733; IW 0xfff70713; IW 0x40d007b3; IW 0x00f77733; IW 0x000107b7; IW 0x00d7ee63; IW 0x00e7ec63;
   IW 0x20000613; IW 0x02e66a63; IW 0x01f70713; IW 0x00575413; IW 0x1040006f; IW 0x04050713; IW 0x2b050593;
   IW 0x00070513; IW 0x00068413;
   IJ 1 s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
   IW 0x00040693; IW 0x00900593; IW 0x14b47463; IW 0x1500006f; IW 0x00175613; IW 0x555557b7; IW 0x33333837;
   IW 0x0f0f18b7; IW 0x010102b7; IW 0x00c76633; IW 0x5557879b; IW 0x3338081b; IW 0xf0f8889b; IW 0x1012829b;
   IW 0x00265313; IW 0x00666633; IW 0x02079313; IW 0x006787b3; IW 0x02081313; IW 0x00680833; IW 0x02089313;
   IW 0x006888b3; IW 0x02029313; IW 0x006282b3; IW 0x00465313; IW 0x00666633; IW 0x00865313; IW 0x00666633;
   IW 0x01065313; IW 0x00666633; IW 0x02065313; IW 0x00666633; IW 0xfff64613; IW 0x00165313; IW 0x00f377b3;
   IW 0x40f60633; IW 0x010677b3; IW 0x00265613; IW 0x01067633; IW 0x00c78633; IW 0x00465793; IW 0x00f60633;
   IW 0x03e00793; IW 0x01167633; IW 0xfff00813; IW 0x02560633; IW 0x03865613; IW 0x40c787bb; IW 0x00161613;
   IW 0x00f758b3; IW 0x00f817bb; IW 0x07e64613; IW 0x0018f813; IW 0xfff7c793; IW 0x00f77733; IW 0x01066633;
   IW 0x00e03733; IW 0x00e60633; IW 0xffe60413; IW 0x0a040063; IW 0x02000613; IW 0x0cc47a63; IW 0x05000613;
   IW 0x02c404b3; IW 0x009584b3; IW 0x0004a603; IW 0x0e060063; IW 0xfff60613; IW 0x7ff58593; IW 0x02061713;
   IW 0x00c4a023; IW 0x21158593; IW 0x0084b603; IW 0x01e75713; IW 0x00e48733; IW 0x01076703; IW 0x00c5b02f;
   IW 0x02053503; IW 0x02041413; IW 0x00471713; IW 0x00a40533; IW 0x00a70533; IW 0x00900593; IW 0x00b6e863;
   IW 0xfff68693; IW 0x00a6f6b3; IW 0x04069a63; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903;
   IW 0x00813983; IW 0x00013a03; IW 0x03010113; IW 0x00008067; IA 10 d_548; IL (addi_word 10 10) d_548 4;
   IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IA 10 d_564; IA 11 d_568;
   IL (addi_word 10 10) d_564 8; IL (addi_word 12 11) d_568 8; IW 0x02300593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_596; IA 11 d_600; IL (addi_word 10 10) d_596 8;
   IL (addi_word 12 11) d_600 8; IW 0x04900593; IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
   IA 10 d_564; IA 12 d_628; IW 0x02400593; IL (addi_word 10 10) d_564 12; IL (addi_word 12 12) d_628 12;
   IW 0x02000713; IW 0x00040693; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00068913; IW 0x00050613;
   IW 0x00058993; IW 0x00058513; IW 0x00048593; IW 0x00060a13; IW 0x00040693;
   IJ 1 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
   IW 0x00050c63; IW 0x0004a603; IW 0x00090693; IW 0x000a0513; IW 0x00098593; IW 0xef1ff06f; IW 0x00090693;
   IW 0x00900593; IW 0xf2b974e3; IW 0xf31ff06f].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za : Z.
Variable d_44 : Z.
Variable d_56 : Z.
Variable s__ZN11__sanitizer6ReportEPKcz : Z.
Variable s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm : Z.
Variable d_548 : Z.
Variable s__ZN11__sanitizer8RawWriteEPKc : Z.
Variable s__ZN11__sanitizer3DieEv : Z.
Variable d_564 : Z.
Variable d_568 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_596 : Z.
Variable d_600 : Z.
Variable d_628 : Z.
Variable s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m : Z.
Variable AINSTANCE : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items d_44 d_56 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_596 d_600 d_628 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items d_44 d_56 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_596 d_600 d_628 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m) = true.
Hypothesis ZRG_AINSTANCE : (0x10000 <= AINSTANCE /\ AINSTANCE + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_44, d_56, s__ZN11__sanitizer6ReportEPKcz, s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm, d_548, s__ZN11__sanitizer8RawWriteEPKc, s__ZN11__sanitizer3DieEv, d_564, d_568, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_596, d_600, d_628, s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m, AINSTANCE, ZCA, ZOK, ZRG_AINSTANCE) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_stepA AMO ::= pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; sstep_amoadd HF; zsimp; pcnorm.
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation acache_rec t c := (t + 208 + c * 80) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).

Section CANSEC1. Context {rc : runConstT}.
Definition cb_sm (s : Z) : Z :=
  let x1 := Z.lor s (Z.shiftr s 1) in let x2 := Z.lor x1 (Z.shiftr x1 2) in let x3 := Z.lor x2 (Z.shiftr x2 4) in
  let x4 := Z.lor x3 (Z.shiftr x3 8) in let x5 := Z.lor x4 (Z.shiftr x4 16) in let x6 := Z.lor x5 (Z.shiftr x5 32) in
  Z.lxor x6 18446744073709551615.
End CANSEC1.
Arguments cb_sm : simpl never.
Section CANSEC2. Context {rc : runConstT}.
Definition cb_clz (y : Z) : Z :=
  let a := (y - Z.land (Z.shiftr y 1) 6148914691236517205) mod 18446744073709551616 in
  let b := Z.land a 3689348814741910323 + Z.land (Z.shiftr a 2) 3689348814741910323 in
  Z.shiftr ((Z.land ((b + Z.shiftr (b mod 18446744073709551616) 4) mod 18446744073709551616) 1085102592571150095
             * 72340172838076673) mod 18446744073709551616) 56.
End CANSEC2.
Arguments cb_clz : simpl never.
Section CANSEC3. Context {rc : runConstT}.
Definition cb_fin (s : Z) : Z :=
  let k := cb_clz (cb_sm s) in let sh := (bv_swrap 32 (62 - k)) mod 18446744073709551616 in
  Z.lor (Z.lxor ((Z.shiftl k 1) mod 18446744073709551616) 126) (Z.land (Z.shiftr s (sh mod 64)) 1)
  + Z.b2z (0 <? Z.land s (Z.lxor ((bv_swrap 32 (Z.shiftl 18446744073709551615 (sh mod 32))) mod 18446744073709551616) 18446744073709551615))
  + -2.
End CANSEC3.
Arguments cb_fin : simpl never.
Section CANSEC4. Context {rc : runConstT}.
Definition m64 (x : Z) : Z := Z.land x 18446744073709551615.
Lemma m64_eq : forall x, m64 x = x mod 18446744073709551616.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). intros x. unfold m64. change 18446744073709551615 with (Z.ones 64). rewrite
  Z.land_ones by lia. reflexivity. Qed.
Definition sw32 (z : Z) : Z := Z.land (z + 2147483648) 4294967295 - 2147483648.
Lemma sw32_eq : forall z, sw32 z = bv_swrap 32 z.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]).
  intros z. unfold sw32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity.
Qed.
Definition cb_clzF (y : Z) : Z :=
  let a := m64 (y - Z.land (Z.shiftr y 1) 6148914691236517205) in
  let b := Z.land a 3689348814741910323 + Z.land (Z.shiftr a 2) 3689348814741910323 in
  Z.shiftr (m64 (Z.land (m64 (b + Z.shiftr (m64 b) 4)) 1085102592571150095 * 72340172838076673)) 56.
Lemma cb_clzF_eq : forall y, cb_clzF y = cb_clz y.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). intros y. unfold cb_clzF, cb_clz. cbv zeta. rewrite !m64_eq. reflexivity.
  Qed.
Definition cb_finF (s : Z) : Z :=
  let k := cb_clzF (cb_sm s) in let sh := m64 (sw32 (62 - k)) in
  Z.lor (Z.lxor (m64 (Z.shiftl k 1)) 126) (Z.land (Z.shiftr s (sh mod 64)) 1)
  + Z.b2z (0 <? Z.land s (Z.lxor (m64 (sw32 (Z.shiftl 18446744073709551615 (sh mod 32)))) 18446744073709551615))
  + -2.
Lemma cb_finF_eq : forall s, cb_finF s = cb_fin s.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). intros s. unfold cb_finF, cb_fin. cbv zeta. rewrite !cb_clzF_eq, !m64_eq,
  !sw32_eq. reflexivity. Qed.

Definition smtbl (l : Z) : Z := 18446744073709551616 - Z.shiftl 1 (l + 1).
Definition smT (t : Z) : bool := Z.eqb (cb_sm (8 * t)) (smtbl (Z.log2 (8 * t))).
Lemma smT_all : forallb_range smT 65 (Z.to_nat (8192 - 65 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). vm_cast_no_check (eq_refl true). Qed.
Definition clzT (l : Z) : bool :=
  let y := smtbl l in let k := cb_clzF y in ((0 <=? y) && (y <? 18446744073709551616) && (47 <=? k) && (k <=? 54))%bool.
Lemma clzT_all : forallb_range clzT 9 (Z.to_nat (16 - 9 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). vm_cast_no_check (eq_refl true). Qed.
Definition finT (t : Z) : bool := Z.eqb (cb_finF (8 * t)) (class_id (8 * t)).
Lemma finT_all : forallb_range finT 65 (Z.to_nat (8192 - 65 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). vm_cast_no_check (eq_refl true). Qed.

Lemma size8_t : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> s = 8 * (s / 8) /\ 65 <= s / 8 <= 8192.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). intros s R M. Z.div_mod_to_equations. lia. Qed.
Lemma log2_size : forall s, 513 <= s <= 65536 -> 9 <= Z.log2 s <= 16.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]).
  intros s R. split.
  - change 9 with (Z.log2 512). apply Z.log2_le_mono. lia.
  - change 16 with (Z.log2 65536). apply Z.log2_le_mono. lia.
Qed.
Local Opaque cb_sm cb_clz cb_clzF cb_finF cb_fin.
Lemma cb_sm_range : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> 0 <= cb_sm s < 2^64 /\ 47 <= cb_clz (cb_sm s) <= 54.
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]).
  intros s R M. destruct (size8_t s R M) as [E T].
  pose proof (forallb_range_spec smT _ 65 smT_all (s / 8) ltac:(lia)) as H1. unfold smT in H1. rewrite <- E in H1. apply Z.eqb_eq in H1.
  pose proof (log2_size s R) as L.
  pose proof (forallb_range_spec clzT _ 9 clzT_all (Z.log2 s) ltac:(lia)) as H2. unfold clzT in H2. cbv zeta in H2.
  rewrite !Bool.andb_true_iff in H2. destruct H2 as [[[A B] C] D].
  apply Z.leb_le in A. apply Z.ltb_lt in B. apply Z.leb_le in C. apply Z.leb_le in D.
  rewrite cb_clzF_eq in C, D. rewrite H1. change (2 ^ 64) with 18446744073709551616. repeat split; assumption.
Qed.
Lemma cb_fin_class_id : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> Z_to_bv 64 (cb_fin s) = Z_to_bv 64 (class_id s).
Proof using . ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]).
  intros s R M. destruct (size8_t s R M) as [E T].
  pose proof (forallb_range_spec finT _ 65 finT_all (s / 8) ltac:(lia)) as H. unfold finT in H. rewrite <- E in H. apply Z.eqb_eq in H.
  rewrite <- cb_finF_eq, H. reflexivity.
Qed.
Local Transparent cb_sm cb_clz cb_clzF cb_finF cb_fin.

Lemma classblock_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (size : Z),
  513 <= size <= 65536 -> size mod 8 = 0 ->
  rng_aimg RNG ->
  evtF segs RNG (fun ms' => exists a2' a4' a5' a6' a7' t0' t1',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 (class_id size)) s1 a0 a1 a2' a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (za + 0x194)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (Z_to_bv 64 size) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0xb8)) fc None m (seg_rom segs)).
Proof using segs za d_44 d_56 s__ZN11__sanitizer6ReportEPKcz
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  d_596 d_600 d_628
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  AINSTANCE ZCA ZOK ZRG_AINSTANCE. ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE]). zport_use.
  intros until size. intros SZ M8 RIMG. pose proof (cb_sm_range size SZ M8) as [CBR CLZ].
  do 29 zstep. setreg 12 (Z_to_bv 64 (cb_sm size)) ltac:(reflexivity).
  do 14 zstep. setreg 12 (Z_to_bv 64 (cb_clz (cb_sm size))) ltac:(reflexivity).
  do 12 zstep. setreg 8 (Z_to_bv 64 (cb_fin size)) ltac:(reflexivity).
  setreg 8 (Z_to_bv 64 (class_id size)) ltac:(symmetry; exact (cb_fin_class_id size SZ M8)).
  apply evtF_done. do 7 eexists. reflexivity.
Qed.
End CANSEC4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.



Section CANSEC1. Context {rc : runConstT}.
Definition cache_hit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t c cnt idx spacebeg lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (spacebeg + c * 2^32 + 16 * idx)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (acache_rec t c, acache_rec t c + 4); (acache_stats t, acache_stats t + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (acache_rec t c) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' (acache_stats t) [C8 stj']).

Definition calloc_pre_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t c lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (za + 0x2b0)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 c) (Z_to_bv 64 (acache_rec t c))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (acache_rec t c)) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 c) a4 a5 a6 a7
                  (Z_to_bv 64 8) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 AINSTANCE) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp - 48)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma calloc_hit_gen : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t size c cnt spacebeg lo : Z) (maxc csz stj : word) (chunks : list word) (idxw : word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (t + 208) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  16 <= size <= 65536 -> size mod 8 = 0 -> class_id size = c ->
  rw_cells segs m (AINSTANCE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m (acache_rec t c) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m (acache_rec t c + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m (acache_stats t) [C8 stj] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 <= spacebeg < 2^47 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (cache_hit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t c cnt (bv_unsigned idxw) spacebeg lo maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_44 d_56 s__ZN11__sanitizer6ReportEPKcz
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  d_596 d_600 d_628
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  AINSTANCE ZCA ZOK ZRG_AINSTANCE rc. ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE; @rc]). zport_use.
  intros until idxw. intros ST CEIL LO MI -> -> -> -> SZ M8 HC SB CR CH LCH CNT NTH IXS STS T0 T1 TAL SBR RIMG RSTK RT. band_lin.
  unfold AIMG_HI in *.
  pose proof (class_facts size ltac:(lia)) as CF. cbv zeta in CF. rewrite HC in CF. destruct CF as (C1 & CS1 & CS2 & CS3 & CSM & CBG).
  word_range sp SPR. word_range idxw IXR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2784 + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  carve_frame 48%nat ST.
  do 7 step.
  do 3 zstep.
  replace (size <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z]. rewrite Z.add_0_r.
  rewrite (Z.mod_small size) by lia. rewrite zb_lxor_ones by lia.
  step. if_cases K0; zify_cond K0; [| exfalso; lia].
  do 2 step. step. if_lit.
  step. step. if_lit.
  step. if_cases K1; zify_cond K1. { exfalso. lia. }
  step. step. if_cases K2; zify_cond K2.
  1: eapply evtF_cut; [eapply (classblock_spec RNG); [lia | assumption | exact RIMG] |].
  1: cbv beta; intros msB PB; destruct PB as (a2b & a4b & a5b & a6b & a7b & t0b & t1b & ->); rewrite HC.
  2: do 2 zstep; rewrite <- (CSM ltac:(lia)); step.
  all: step.
  all: if_cases K3; zify_cond K3; [exfalso; lia|].
  all: step.
  all: step.
  all: if_cases K4; zify_cond K4; [exfalso; lia|].
  all: step.
  all: zstep.
  all: zstep.
  all: assert (RB : t + 208 + 80 <= t + 208 + c * 80 /\ t + 208 + c * 80 + 80 <= t + 2688) by lia.
  all: remember (t + 208 + c * 80) as R eqn:HR.
  all: lstep.
  all: step.
  all: if_cases K5; zify_cond K5; [exfalso; lia|].
  all: do 3 zstep.
  all: step.
  all: zstep.
  all: step.
  all: zstep.
  all: zstep.
  all: replace (Z.shiftr (Z.shiftl (cnt + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt + -1))
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 * 2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
  all: pose proof (u32arr_read segs _ _ chunks (cnt + -1) idxw (wa (R + 16 + 4 * (cnt + -1))) CH ltac:(replace (cnt + -1) with (cnt - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
  all: step.
  all: clear RD.
  all: rewrite (zx32_small idxw) by lia.
  all: assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia| Z.div_mod_to_equations; lia]).
  all: amo_stepA AMO.
  all: step.
  all: do 4 zstep.
  all: step.
  all: step.
  all: if_lit.
  all: do 8 step.
  all: release_frame FR ST (bv_unsigned sp).
  all: subst R.
  all: setreg 10 (Z_to_bv 64 (spacebeg + c * 2^32 + 16 * bv_unsigned idxw))
    ltac:(apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by lia; zeq).
  all: finish.
  all: eexists.
  all: exact STS.
Qed.

Lemma calloc_pre_gen : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t size c lo : Z) (maxc csz : word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (t + 208) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  16 <= size <= 65536 -> size mod 8 = 0 -> class_id size = c ->
  rw_cells segs m (acache_rec t c) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (calloc_pre_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t c lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_44 d_56 s__ZN11__sanitizer6ReportEPKcz
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  d_596 d_600 d_628
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  AINSTANCE ZCA ZOK ZRG_AINSTANCE rc. ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE; @rc]). zport_use.
  intros until csz. intros ST CEIL LO MI -> -> -> -> SZ M8 HC CR T0 T1 RIMG RSTK RT. band_lin.
  unfold AIMG_HI in *.
  pose proof (class_facts size ltac:(lia)) as CF. cbv zeta in CF. rewrite HC in CF. destruct CF as (C1 & CS1 & CS2 & CS3 & CSM & CBG).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  carve_frame 48%nat ST.
  do 7 step.
  do 3 zstep.
  replace (size <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z]. rewrite Z.add_0_r.
  rewrite (Z.mod_small size) by lia. rewrite zb_lxor_ones by lia.
  step. if_cases K0; zify_cond K0; [| exfalso; lia].
  do 2 step. step. if_lit.
  step. step. if_lit.
  step. if_cases K1; zify_cond K1. { exfalso. lia. }
  step. step. if_cases K2; zify_cond K2.
  1: eapply evtF_cut; [eapply (classblock_spec RNG); [lia | assumption | exact RIMG] |].
  1: cbv beta; intros msB PB; destruct PB as (a2b & a4b & a5b & a6b & a7b & t0b & t1b & ->); rewrite HC.
  2: do 2 zstep; rewrite <- (CSM ltac:(lia)); step.
  all: step.
  all: if_cases K3; zify_cond K3; [exfalso; lia|].
  all: step.
  all: step.
  all: if_cases K4; zify_cond K4; [exfalso; lia|].
  all: step.
  all: zstep.
  all: zstep.
  all: assert (RB : t + 208 + 80 <= t + 208 + c * 80 /\ t + 208 + c * 80 + 80 <= t + 2688) by lia.
  all: remember (t + 208 + c * 80) as R eqn:HR.
  all: lstep.
  all: step.
  all: if_cases K5; zify_cond K5; [| exfalso; apply K5; reflexivity].
  all: do 7 step.
  all: step.
  all: subst R.
  all: finish.
Qed.

Lemma calloc_popj_gen : forall RNG sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (rav s0v s1v s2v s3v s4v rv : word)
    (F : bvmap 5 word) fc (m : amem) (t c cnt spacebeg lo : Z) (maxc csz stj : word) (chunks : list word) (idxw : word),
  stk segs m lo (bv_unsigned sp - 48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  bv_unsigned rv <> 0 ->
  1 <= c <= 30 ->
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rw_cells segs m (AINSTANCE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m (acache_rec t c) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m (acache_rec t c + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m (acache_stats t) [C8 stj] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 <= spacebeg < 2^47 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (cache_hit_post rav sp gp tp s0v s1v s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 F fc t c cnt (bv_unsigned idxw) spacebeg lo maxc csz m)
    (MS (mkR (Z_to_bv 64 (za + 0x2b0)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
             (Z_to_bv 64 c) (Z_to_bv 64 (acache_rec t c))
             rv a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 8) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 AINSTANCE) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x2b0)) fc None m (seg_rom segs)).
Proof using segs za d_44 d_56 s__ZN11__sanitizer6ReportEPKcz
  s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  d_596 d_600 d_628
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  AINSTANCE ZCA ZOK ZRG_AINSTANCE rc. ltac2:(PinC.pin_clear [@segs; @za; @d_44; @d_56; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  @d_548; @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_564; @d_568;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_596; @d_600; @d_628;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @AINSTANCE; @ZCA; @ZOK; @ZRG_AINSTANCE; @rc]). zport_use.
  intros until idxw. intros ST CEIL LO MI RV C1 FR SB CR CH LCH CNT NTH IXS STS T0 T1 TAL SBR RIMG RSTK RT. band_lin.
  unfold AIMG_HI in *.
  word_range sp SPR. word_range idxw IXR. word_range rv RVR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2784 + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  assert (RB : t + 208 + 80 <= t + 208 + c * 80 /\ t + 208 + c * 80 + 80 <= t + 2688) by lia.
  remember (t + 208 + c * 80) as R eqn:HR.
  step. if_cases K0; zify_cond K0. { exfalso. apply RV. exact K0. }
  lstep.
  do 3 step.
  step.
  do 3 zstep.
  step.
  zstep. step. zstep. zstep.
  replace (Z.shiftr (Z.shiftl (cnt + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt + -1))
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 * 2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
  pose proof (u32arr_read segs _ _ chunks (cnt + -1) idxw (wa (R + 16 + 4 * (cnt + -1))) CH ltac:(replace (cnt + -1) with (cnt - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
  step. clear RD. rewrite (zx32_small idxw) by lia.
  assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia| Z.div_mod_to_equations; lia]).
  amo_stepA AMO.
  step.
  do 4 zstep.
  step. step. if_lit.
  do 8 step.
  release_frame FR ST (bv_unsigned sp). subst R.
  setreg 10 (Z_to_bv 64 (spacebeg + c * 2^32 + 16 * bv_unsigned idxw))
    ltac:(apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by lia; zeq).
  finish. eexists. exact STS.
Qed.
End CANSEC1.
End ZPORT.

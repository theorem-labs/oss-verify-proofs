(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: drain_norecycle_spec of F_adrain.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 6 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adrain.v (lines 17-115:
   its definitions, tactics and lemmas, drain_norecycle_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/ABase, AsanW/AQConst, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ) dropped, so that this file loads no
   image; imported at their places: the modules AImg, ABase, AKit, AKit2, AKitQ of AsanW/KitCore; the module ZAKitQ of
   zshared/KitCore; AsanW/KitCells (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: LibA/SysStepF, Prog/AGen (which they loaded, for the same effects); after the imports, a
   Local redefinition of zify_pre_extra as atop_facts, as the global one of AsanW/AImg (no longer loaded here) did;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 1 section lemma; drain_norecycle_spec's proof no
   longer unfolds the kit name AINSTANCE. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: enqueue_new_spec, enqueue_append_spec of F_aenqueue.v and enqueue_to_refill_spec,
   enqueue_from_refill_spec of F_aenqueueR.v restated for any image and code address (1 function stepped by the shared
   step from code hypotheses; 10 per-build addresses as section variables with range facts; the refill lemmas in a
   section of their own, with a range fact for d_104 - 0x20 and their own step tactics), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueue.v (lines 17-225: its
   definitions, tactics and lemmas, enqueue_new_spec, enqueue_append_spec among them) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueueR.v (lines 17-222: its
   definitions, tactics and lemmas, enqueue_to_refill_spec, enqueue_from_refill_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/ABase, AsanW/AQConst, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ) dropped, so that this file loads no
   image; imported at their places: the modules AImg, ABase, AKit, AKit2, AKitQ of AsanW/KitCore; the module ZAKitQ of
   zshared/KitCore; AsanW/KitCells (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: LibA/SysStepF, Prog/AGen (which they loaded, for the same effects); lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 2 comments are reworded in the modules
   DrainPShared (1), EnqPShared (1); 2 comments are removed in the modules DrainPShared (1), EnqPShared (1); a new
   comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/DrainPShared.v,
   sha256 7c8b70a55cde91e31fa1e69519f3915443bac174cd22179851238b94b112a550;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/EnqPShared.v,
   sha256 6021633c88207ed3fafe5ca7420063a1a0d0d4d8e2beb2579aea53709abd9af5. *)
(* 2 modules, each named after the file that it was; other files name them SharedRuntimeWalks.<module>. What they
   hold:
   - walks of the sanitizer runtime's functions, for any image that holds their code: DrainPShared, EnqPShared. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore KitCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 KitCore SymTab SymRet SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module DrainPShared.
(* module DrainPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code
   hypothesis holds; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr InitMem.
Import AsanCtrl.
Import AsanW.KitCore.AImg.
Import ATypes.
Import AsanW.KitCore.ABase.
Import KitCells.
Import StepF.
Import AsanW.KitCore.AKit AsanW.KitCore.AKit2 AsanW.KitCore.AKitQ.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
Import SymTab SymRet SymAcc SymStore.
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
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items (s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_388 d_392 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item := [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x09850713;
   IW 0x0ff00793; IW 0xffc77813; IW 0x00100893; IW 0x140822af; IW 0x00088313; IW 0x0062c333; IW 0x00f37333;
   IW 0x0062c333; IW 0x1868232f; IW 0xfe0314e3; IW 0x0ff2f793; IW 0x10079663; IW 0x0a050713; IW 0x12b70a63;
   IW 0x0005b783; IW 0x04078863; IW 0x00073803; IW 0x02080263; IW 0x0b053703; IW 0x0085b883; IW 0x0105b283;
   IW 0x00f807b3; IW 0x01173023; IW 0x0af53023; IW 0x0a553823; IW 0x01c0006f; IW 0x0105b783; IW 0x00f73823;
   IW 0x0085b783; IW 0x00f73423; IW 0x0005b783; IW 0x00f73023; IW 0x0005b023; IW 0x0005b423; IW 0x0005b823;
   IW 0x0185b703; IW 0x0b853783; IW 0x00e78733; IW 0x0ae53c23; IW 0x0005bc23; IW 0x0310000f; IW 0x08050c23;
   IW 0x0b853583; IW 0x04053703; IW 0x04b77663; IW 0x09950593; IW 0x0ff00713; IW 0x00100793; IW 0xffc5f813;
   IW 0x0035f593; IW 0x00359593; IW 0x00b7173b; IW 0x00b797bb; IW 0x140828af; IW 0x00078293; IW 0x0058c2b3;
   IW 0x00e2f2b3; IW 0x0058c2b3; IW 0x185822af; IW 0xfe0294e3; IW 0x00b8d5bb; IW 0x0ff5f593; IW 0x02058063;
   IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113; IW 0x00008067;
   IW 0x04853583; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113;
   IJ 0 s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_; IW 0x00050413;
   IW 0x00070513; IW 0x00068493; IW 0x00060993; IW 0x00058913; IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
   IW 0x00090593; IW 0x00040513; IW 0x00098613; IW 0x00048693; IW 0x0a040713; IW 0xed271ae3; IA 10 d_388;
   IA 12 d_392; IL (addi_word 10 10) d_388 8; IL (addi_word 12 12) d_392 8; IW 0x00058693; IW 0x06700593;
   IW 0x00068713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za : Z.
Variable s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ : Z.
Variable s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z.
Variable d_388 : Z.
Variable d_392 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable AQUAR_Q : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_388 d_392 s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_388 d_392 s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Hypothesis ZRG_AQUAR_Q : (0x10000 <= AQUAR_Q /\ AQUAR_Q + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZAL_AQUAR_Q : (AQUAR_Q mod 16 = 0)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_, s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv, d_388, d_392, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, AQUAR_Q, ZCA, ZOK, ZRG_AQUAR_Q, ZAL_AQUAR_Q) as ZU; clear ZU.
Local Ltac zstep ::= land_align; pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Section CANSEC1. Context {rc : runConstT}.
Definition drain_post (gfull : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb gnb gfst glst gqb lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((AQUAR_Q + 0x98), (AQUAR_Q + 0x98) + 4); ((AQUAR_Q + 0xa0), (AQUAR_Q + 0xa0) + 32); (glst, glst + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m' (AQUAR_Q + 0x98) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m' (AQUAR_Q + 0xa0) [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells segs m' glst [C8 (Z_to_bv 64 fst)] else True).

Lemma drain_norecycle_spec : forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells segs m (AQUAR_Q + 0x98) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (AQUAR_Q + 0xa0) [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8 (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> gqb + qb <= Q_MAX -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells segs m (AQUAR_Q + 0x40) [C8 (Z_to_bv 64 Q_MAX)] ->
  (if gfull then 0 < gnb /\ rw_cells segs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst Q_BATCH_BYTES else True) ->
  evtF segs RNG (drain_post gfull ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb gnb gfst glst gqb lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_
  s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_388 d_392 s__ZN11__sanitizer11CheckFailedEPKciS1_yy AQUAR_Q ZCA ZOK
  ZRG_AQUAR_Q ZAL_AQUAR_Q rc. ltac2:(PinC.pin_clear [@segs; @za;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_388; @d_392; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @AQUAR_Q;
  @ZCA; @ZOK; @ZRG_AQUAR_Q; @ZAL_AQUAR_Q; @rc]). zport_use.
  intros until lo. intros ST CEIL LO MI -> -> QC NB QB FST LST MX GC GNB GQB GQ GFST GLST QM GFULL T0 T1 RIMG RSTK RT RGL. band_lin.
  unfold AIMG_HI, Q_BATCH_BYTES, Q_MAX in *.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((AQUAR_Q + 0x98), (AQUAR_Q + 0x98) + 4);
                          ((AQUAR_Q + 0xa0), (AQUAR_Q + 0xa0) + 32); (glst, glst + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 48%nat ST.
  destruct gfull.
  - destruct GFULL as (GNB1 & GLB & GL0 & GL1 & DTG).
    do 6 step.
    zstep. step. zstep. step.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. step. if_lit.
    zstep. step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. step. if_cases K2; zify_cond K2; [exfalso; lia|].
    step. step. step. zstep.
    step. step. step. step.
    step. step. step.
    step. step. zstep. step. step.
    step.
    apply (rw_C4_to_C1x4 _ _ 1 0 ltac:(lia) ltac:(lia)) in MX.
    step.
    step. step. step. if_cases K3; zify_cond K3; [|exfalso; lia].
    do 7 step.
    release_frame FR ST (bv_unsigned sp).
    unfold drain_post. finish.
  - pose proof GFULL as GNB0. clear GFULL.
    do 6 step.
    zstep. step. zstep. step.
    apply (rw_C1x4_to_C4 _ _ 0 0 ltac:(lia) ltac:(lia)) in MX. change (0 + 256 * 0) with 0 in MX.
    amo_step. lits.
    do 4 zstep.
    amo_step.
    step. if_lit.
    zstep. step. if_lit.
    zstep. step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. step. if_cases K2; zify_cond K2; [|exfalso; lia].
    step. step. step. step. step. step.
    step. step. step.
    step. step. zstep. step. step.
    step.
    apply (rw_C4_to_C1x4 _ _ 1 0 ltac:(lia) ltac:(lia)) in MX.
    step.
    step. step. step. if_cases K3; zify_cond K3; [|exfalso; lia].
    do 7 step.
    release_frame FR ST (bv_unsigned sp).
    unfold drain_post. finish.
    subst gnb. exact GC.
Qed.

End CANSEC1.
End ZPORT.
End DrainPShared.

Module EnqPShared.
(* module EnqPShared (shared walk): the proofs hold for any image [segs] and base address [za] where the code
   hypothesis holds; zstep is the shared step. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr InitMem.
Import AsanCtrl.
Import AsanW.KitCore.AImg.
Import ATypes.
Import AsanW.KitCore.ABase.
Import KitCells.
Import StepF.
Import AsanW.KitCore.AKit AsanW.KitCore.AKit2 AsanW.KitCore.AKitQ.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
Import SymAcc SymStore.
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
Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items (d_104 d_292 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x00053783; IW 0x00078a63; IW 0x01053803; IW 0x01083783; IW 0x3fd00893; IW 0x09179463;
   IW 0x7805a783; IW 0x0e078263; IW 0xfff78793; IW 0x02079813; IW 0x78f5a023; IW 0x01e85793; IW 0x00f587b3;
   IW 0x7885b803; IW 0x7ff58593; IW 0x21158593; IW 0x7907e783; IW 0x0105b02f; IA 11 d_104;
   IL (load_word 3 11 11) d_104 4; IW 0x00300813; IW 0x00479793; IW 0x02381813; IW 0x010585b3; IW 0x00b785b3;
   IW 0x0e058863; IW 0x00100613; IW 0x000027b7; IW 0x00f70733; IW 0x00053783; IW 0x0005b023; IW 0x00e5b423;
   IW 0x00c5b823; IW 0x00d5bc23; IW 0x02078e63; IW 0x01053603; IW 0x00b63023; IW 0x00178613; IW 0x0300006f;
   IW 0x0d17fc63; IW 0x00883583; IW 0x00379613; IW 0x00178793; IW 0x00c80633; IW 0x00e585b3; IW 0x00b83423;
   IW 0x00f83823; IW 0x00d63c23; IW 0x0100006f; IW 0x00b53423; IW 0x00c53023; IW 0x00b53823; IW 0x01853583;
   IW 0x00e585b3; IW 0x00b53c23; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983;
   IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00008067; IW 0x78058413; IA 15 d_292;
   IL (addi_word 15 15) d_292 4; IW 0x00068913; IW 0x01800693; IW 0x00050993; IW 0x00058493; IW 0x00058513;
   IW 0x00040593; IW 0x00060a13; IW 0x00078613; IW 0x00070a93;
   IJ 1 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
   IW 0x000a0613; IW 0x00050e63; IW 0x00090693; IW 0x000a8713; IW 0x00098513; IW 0x00042783; IW 0x00048593;
   IW 0xed1ff06f; IA 10 d_372; IL (load_word 3 10 10) d_372 4; IW 0x02050c63; IA 10 d_384;
   IL (load_word 3 10 10) d_384 4; IW 0x00052503; IW 0x04051a63; IW 0x0000006f; IA 10 d_404; IA 12 d_408;
   IW 0x02e00593; IL (addi_word 10 10) d_404 12; IL (addi_word 12 12) d_408 12; IW 0x3fd00713; IW 0x00078693;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00002537; IW 0x00060593;
   IJ 1 s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; IA 10 d_404; IA 11 d_452;
   IL (addi_word 10 10) d_404 8; IL (addi_word 12 11) d_452 8; IW 0x0dc00593; IW 0x00000693; IW 0x00000713;
   IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IJ 1 s__ZN11__sanitizer5AbortEv].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za : Z.
Variable d_104 : Z.
Variable s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m : Z.
Variable d_372 : Z.
Variable d_384 : Z.
Variable d_404 : Z.
Variable d_408 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE : Z.
Variable d_452 : Z.
Variable s__ZN11__sanitizer5AbortEv : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items d_104 (d_104 - 0x20) s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv)).
Hypothesis ZOK : items_okb za 0 (_ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items d_104 (d_104 - 0x20) s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv) = true.
Hypothesis ZRG_d_104 : (0x10000 <= d_104 /\ d_104 + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_104, s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m, d_372, d_384, d_404, d_408, s__ZN11__sanitizer11CheckFailedEPKciS1_yy, s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE, d_452, s__ZN11__sanitizer5AbortEv, ZCA, ZOK, ZRG_d_104) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8 ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items : simpl never.
Local Ltac StepF.step ::= zstep.
Local Ltac amo_stepA AMO ::= pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; sstep_amoadd HF; zsimp; pcnorm.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Notation acache24 t := (t + 2128) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).

Section CANSEC1. Context {rc : runConstT}.
Definition enq_new_post (full : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt24 b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64 b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' (acache24 t) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' (acache_stats t) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).

Lemma enqueue_new_spec : forall (full : bool) (t lst b : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt24 spacebeg lo : Z) (maxc csz stj idxw : word) (chunks : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m d_104 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m (acache24 t) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] ->
  u32arr segs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt24 <= 16 -> nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b + Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF segs RNG (enq_new_post full ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n nx bsz cnt24 b lo maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_104
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv ZCA ZOK
  ZRG_d_104 rc. ltac2:(PinC.pin_clear [@segs; @za; @d_104;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @d_372; @d_384; @d_404; @d_408; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; @d_452; @s__ZN11__sanitizer5AbortEv; @ZCA;
  @ZOK; @ZRG_d_104; @rc; @ZRG_d_104_m20]). zport_use.
  intros until chunks. intros ST CEIL LO MI -> -> -> -> QC NB QB QBN N HM FST LST FULL SB CR CH LCH CNT NTH IXS STS HB BJ T0 T1 TAL SBP B0 B1 DTB DTL DBL RIMG RSTK RT RB RL. band_lin.
  unfold AIMG_HI, Q_BATCH, Q_BATCH_BYTES, K_BATCH_CLASS in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR. word_range idxw IXR.
  destruct BJ as [junkb BJ]. pose proof (stk_of_cb _ _ _ _ BJ ltac:(lia)) as TB. clear BJ junkb.
  carve_frame 64%nat ST.
  destruct full.
  -
    destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1).
    do 8 step.
    step.
    step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    lstep.
    step. if_cases K2; zify_cond K2; [exfalso; lia|].
    zstep. zstep.
    step.
    zstep. zstep.
    replace (Z.shiftr (Z.shiftl (cnt24 + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt24 + -1))
      by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 * 2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
    step. zstep. zstep.
    pose proof (u32arr_read segs _ _ chunks (cnt24 + -1) idxw (wa (t + 2128 + 16 + 4 * (cnt24 + -1))) CH ltac:(replace (cnt24 + -1) with (cnt24 - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
    step. clear RD. rewrite (zx32_small idxw) by lia.
    assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia| Z.div_mod_to_equations; lia]).
    amo_stepA AMO.
    step. step.
    step. zstep. zstep. zstep. zstep.
    setreg 11%Z (Z_to_bv 64 b) ltac:(rewrite HB; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    step. if_cases K3; zify_cond K3; [exfalso; lia|].
    step. step. zstep.
    step.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm b (b + 32) (b + 8192) TB ltac:(lia)) as [TB0 TB1];
      destruct (stk_cb mm _ _ TB0 ltac:(lia)) as [junk32 BH] end.
    clear TB TB0. replace (Z.to_nat (b + 32 - b)) with 32%nat in BH by lia.
    step. step. step. step.
    step. if_cases K4; zify_cond K4; [exfalso; lia|].
    step. step. zstep. step.
    step. step.
    step. zstep. step.
    do 9 step.
    release_frame FR ST (bv_unsigned sp).
    rw_split BH 3%nat BH1 BH2.
    unfold enq_new_post. finish.
    + eexists. exact STS.
    + apply u64arr_one. exact BH2.
    + lazymatch goal with |- exists bs, rw_cells _ ?mm _ _ => destruct (stk_cb mm _ _ TB1 ltac:(lia)) as [bs Hbs] end.
      exists bs. replace (b + 8192 - (b + 32)) with (8192 - 24 - 8 * 1) in Hbs by lia. replace (b + 32) with (b + 24 + 8 * 1) in Hbs by lia. exact Hbs.
  -
    pose proof FULL as NB0. clear FULL.
    do 8 step.
    step.
    step. if_cases K0; zify_cond K0; [|exfalso; lia].
    lstep.
    step. if_cases K2'; zify_cond K2'; [exfalso; lia|].
    zstep. zstep.
    step.
    zstep. zstep.
    replace (Z.shiftr (Z.shiftl (cnt24 + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt24 + -1))
      by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 * 2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
    step. zstep. zstep.
    pose proof (u32arr_read segs _ _ chunks (cnt24 + -1) idxw (wa (t + 2128 + 16 + 4 * (cnt24 + -1))) CH ltac:(replace (cnt24 + -1) with (cnt24 - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
    step. clear RD. rewrite (zx32_small idxw) by lia.
    assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia| Z.div_mod_to_equations; lia]).
    amo_stepA AMO.
    step. step.
    step. zstep. zstep. zstep. zstep.
    setreg 11%Z (Z_to_bv 64 b) ltac:(rewrite HB; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    step. if_cases K3'; zify_cond K3'; [exfalso; lia|].
    step. step. zstep.
    step.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm b (b + 32) (b + 8192) TB ltac:(lia)) as [TB0 TB1];
      destruct (stk_cb mm _ _ TB0 ltac:(lia)) as [junk32 BH] end.
    clear TB TB0. replace (Z.to_nat (b + 32 - b)) with 32%nat in BH by lia.
    step. step. step. step.
    step. if_cases K4; zify_cond K4; [|exfalso; lia].
    step.
    step. step.
    step. zstep. step.
    do 9 step.
    release_frame FR ST (bv_unsigned sp).
    rw_split BH 3%nat BH1 BH2.
    unfold enq_new_post. finish.
    + subst nb. exact QC.
    + eexists. exact STS.
    + apply u64arr_one. exact BH2.
    + lazymatch goal with |- exists bs, rw_cells _ ?mm _ _ => destruct (stk_cb mm _ _ TB1 ltac:(lia)) as [bs Hbs] end.
      exists bs. replace (b + 8192 - (b + 32)) with (8192 - 24 - 8 * 1) in Hbs by lia. replace (b + 32) with (b + 24 + 8 * 1) in Hbs by lia. exact Hbs.
Qed.

Definition enq_append_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (C nb fst lst qb hm n nx bsz cnt lo : Z) (hs : list word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst + 24 + 8 * cnt + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (qb + n))]
    /\ rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
    /\ u64arr segs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
    /\ (exists bs, rw_cells segs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs]).

Lemma enqueue_append_spec : forall (C lst cnt : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (hs : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 C -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> qb + n < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 ->
  rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)] ->
  0 <= cnt < Q_BATCH -> 0 <= bsz -> bsz + n < 2^63 -> 0 <= nx < 2^64 ->
  u64arr segs m (lst + 24) hs -> length hs = Z.to_nat cnt ->
  (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (Q_BATCH_BYTES - 24 - 8 * cnt)) bs]) ->
  iclr C 32 -> C + 32 <= ATOP -> AIMG_HI <= lst -> lst + Q_BATCH_BYTES <= ATOP ->
  (C + 32 <= lst \/ lst + Q_BATCH_BYTES <= C) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG C 32 -> rng RNG lst Q_BATCH_BYTES ->
  evtF segs RNG (enq_append_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc C nb fst lst qb hm n nx bsz cnt lo hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_104
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv ZCA ZOK
  ZRG_d_104 rc. ltac2:(PinC.pin_clear [@segs; @za; @d_104;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @d_372; @d_384; @d_404; @d_408; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; @d_452; @s__ZN11__sanitizer5AbortEv; @ZCA;
  @ZOK; @ZRG_d_104; @rc; @ZRG_d_104_m20]). zport_use.
  intros until hs. intros ST CEIL LO MI -> -> -> QC NB QB QBN N HM FST LB CNT BSZ BSZN NX LA LEN LJ C0 C1 L0 L1 DJ RIMG RSTK RC RL. band_lin.
  unfold AIMG_HI, Q_BATCH, Q_BATCH_BYTES in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst + 24 + 8 * cnt + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  destruct LJ as [junkt LJ]. pose proof (stk_of_cb _ _ _ _ LJ ltac:(lia)) as TJ. clear LJ junkt.
  carve_frame 64%nat ST.
  do 8 step.
  step. step. if_cases K0; zify_cond K0; [exfalso; lia|].
  step. step. step. step. if_cases K1; zify_cond K1; [|exfalso; lia].
  step. if_cases K2; zify_cond K2; [exfalso; lia|].
  step. zstep.
  replace (Z.shiftl cnt 3) with (8 * cnt) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zstep. zstep. zstep.
  step. step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (stk_split segs mm (lst + 24 + 8 * cnt) (lst + 24 + 8 * cnt + 8) _ TJ ltac:(lia)) as [TJ0 TJ1];
    destruct (stk_cb mm _ _ TJ0 ltac:(lia)) as [junk8 E8] end.
  clear TJ TJ0. replace (Z.to_nat (lst + 24 + 8 * cnt + 8 - (lst + 24 + 8 * cnt))) with 8%nat in E8 by lia.
  replace (lst + 24 + 8 * cnt) with (lst + 8 * cnt + 24) in E8 by lia.
  step.
  step.
  step. zstep. step.
  do 9 step.
  release_frame FR ST (bv_unsigned sp).
  unfold enq_append_post. finish.
  - eapply u64arr_snoc; [exact LA|]. rewrite LEN. replace (lst + 24 + 8 * Z.of_nat (Z.to_nat cnt)) with (lst + 8 * cnt + 24) by lia. exact E8.
  - lazymatch goal with |- exists bs, rw_cells _ ?mm _ _ => destruct (stk_cb mm _ _ TJ1 ltac:(lia)) as [bs Hbs] end.
    exists bs. replace (lst + 24 + 8 * cnt + (8192 - 24 - 8 * cnt) - (lst + 24 + 8 * cnt + 8)) with (8192 - 24 - 8 * (cnt + 1)) in Hbs by lia.
    replace (lst + 24 + 8 * cnt + 8) with (lst + 24 + 8 * (cnt + 1)) in Hbs by lia. exact Hbs.
Qed.
End CANSEC1.

Section REFILL.
Hypothesis ZRG_d_104_m20 : (0x10000 <= d_104 - 0x20 /\ d_104 - 0x20 + 0x1000 <= 0x5f7000)%Z.
Local Ltac zport_use ::= let ZU := fresh "ZU" in pose proof (segs, za, d_104,
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m,
  d_372, d_384, d_404, d_408, s__ZN11__sanitizer11CheckFailedEPKciS1_yy,
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE, d_452, s__ZN11__sanitizer5AbortEv, ZCA, ZOK,
  ZRG_d_104, ZRG_d_104_m20) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

Section CANSEC1. Context {rc : runConstT}.
Definition enq_to_refill_post (ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv
  32)
    (t hm n lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64 (za + 0x154)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2
                  (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (d_104 - 0x20)) (Z_to_bv 64
                    K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a2 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -64)
    /\ rw_cells segs m' (bv_unsigned sp + -64) [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma enqueue_to_refill_spec : forall (full : bool) (t lst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (maxc csz : word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP /\ rng RNG lst Q_BATCH_BYTES
   else nb = 0) ->
  rw_cells segs m (acache24 t) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (enq_to_refill_post ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_104
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv ZCA ZOK
  ZRG_d_104 ZRG_d_104_m20 rc. ltac2:(PinC.pin_clear [@segs; @za; @d_104;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @d_372; @d_384; @d_404; @d_408; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; @d_452; @s__ZN11__sanitizer5AbortEv; @ZCA;
  @ZOK; @ZRG_d_104; @ZRG_d_104_m20; @rc]). zport_use.
  intros until csz. intros ST CEIL LO MI -> -> -> -> QC NB LST FULL CR T0 T1 TAL DTL RSTK RT. band_lin.
  unfold AIMG_HI, Q_BATCH, Q_BATCH_BYTES, K_BATCH_CLASS in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 64%nat ST.
  destruct full.
  -
    destruct FULL as (NB1 & LB & L0 & L1 & RL).
    do 8 step.
    step.
    step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step. step. step. step. if_cases K1; zify_cond K1; [exfalso; lia|].
    lstep.
    step. if_cases K2; zify_cond K2; [|exfalso; lia].
    zstep. step. step.
    step. step. step. step. step. step.
    step. step. step.
    step.
    unfold enq_to_refill_post. finish. exact FR.
  -
    pose proof FULL as NB0. clear FULL.
    do 8 step.
    step.
    step. if_cases K0; zify_cond K0; [|exfalso; lia].
    lstep.
    step. if_cases K2'; zify_cond K2'; [|exfalso; lia].
    zstep. step. step.
    step. step. step. step. step. step.
    step. step. step.
    step.
    unfold enq_to_refill_post. finish. exact FR.
Qed.

Definition enq_from_refill_post (full : bool) (vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5
  word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 64)) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom segs)
    /\ munch [(t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + 64)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64
      b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' (acache24 t) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' (acache_stats t) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).

Lemma enqueue_from_refill_spec : forall (full : bool) (t lst b : Z) RNG
    (ra0 sp gp tp t0 t1 t2 vra v0 v1 v2 v3 v4 v5 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt spacebeg lo : Z) (maxc csz stj idxw : word) (chunks :
      list word) (j0 : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp + 64 < 2^64 ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp) [CB 8 j0; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst
    < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m d_104 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m (acache24 t) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b +
    Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp) 64 -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst
    Q_BATCH_BYTES else True) ->
  evtF segs RNG (enq_from_refill_post full vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n
    nx bsz cnt b lo maxc csz m)
    (MS (mkR ra0 sp gp tp t0 t1 t2 (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x154)) fc None m (seg_rom segs)).
Proof using segs za d_104
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv ZCA ZOK
  ZRG_d_104 ZRG_d_104_m20 rc. ltac2:(PinC.pin_clear [@segs; @za; @d_104;
  @s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @d_372; @d_384; @d_404; @d_408; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; @d_452; @s__ZN11__sanitizer5AbortEv; @ZCA;
  @ZOK; @ZRG_d_104; @ZRG_d_104_m20; @rc]). zport_use.
  intros until j0. intros ST CEIL LO SP64 MI FR QC NB QB QBN N HM FST LST FULL SB CR CH LCH CNT NTH IXS STS HB BJ T0 T1
    TAL SBP B0 B1 DTB DTL DBL RIMG RSTK RT RB RL. band_lin.
  unfold AIMG_HI, Q_BATCH, Q_BATCH_BYTES, K_BATCH_CLASS in *.
  pose proof (munch_refl [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b +
    8192)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR. word_range idxw IXR.
  destruct BJ as [junkb BJ]. pose proof (stk_of_cb _ _ _ _ BJ ltac:(lia)) as TB. clear BJ junkb.
  step.
  step. if_cases KR; zify_cond KR; [exfalso; lia|].
  step. step. step.
  lstep.
  step. step.
  destruct full.
  -
    destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1).
    zstep. zstep.
    step.
    zstep. zstep.
    replace (Z.shiftr (Z.shiftl (cnt + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt + -1))
      by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 *
        2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
    step. zstep. zstep.
    pose proof (u32arr_read segs _ _ chunks (cnt + -1) idxw (wa (t + 2128 + 16 + 4 * (cnt + -1))) CH ltac:(replace (cnt
      + -1) with (cnt - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
    step. clear RD. rewrite (zx32_small idxw) by lia.
    assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia|
      Z.div_mod_to_equations; lia]).
    amo_stepA AMO.
    step. step.
    step. zstep. zstep. zstep. zstep.
    setreg 11%Z (Z_to_bv 64 b) ltac:(rewrite HB; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    step. if_cases K3; zify_cond K3; [exfalso; lia|].
    step. step. zstep.
    step.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm b (b + 32) (b + 8192) TB ltac:(lia)) as [TB0 TB1];
      destruct (stk_cb mm _ _ TB0 ltac:(lia)) as [junk32 BH] end.
    clear TB TB0. replace (Z.to_nat (b + 32 - b)) with 32%nat in BH by lia.
    step. step. step. step.
    step. if_cases K4; zify_cond K4; [exfalso; lia|].
    step. step. zstep. step.
    step. step.
    step. zstep. step.
    do 9 step.
    release_frame FR ST (bv_unsigned sp + 64).
    rw_split BH 3%nat BH1 BH2.
    unfold enq_from_refill_post. finish.
    + eexists. exact STS.
    + apply u64arr_one. exact BH2.
    + lazymatch goal with |- exists bs, rw_cells _ ?mm _ _ => destruct (stk_cb mm _ _ TB1 ltac:(lia)) as [bs Hbs] end.
      exists bs. replace (b + 8192 - (b + 32)) with (8192 - 24 - 8 * 1) in Hbs by lia. replace (b + 32) with (b + 24 + 8
        * 1) in Hbs by lia. exact Hbs.
  -
    pose proof FULL as NB0. clear FULL.
    zstep. zstep.
    step.
    zstep. zstep.
    replace (Z.shiftr (Z.shiftl (cnt + -1) 32 mod 18446744073709551616) 30) with (4 * (cnt + -1))
      by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; rewrite Z.mod_small by lia; change (2^32) with (4 *
        2^30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).
    step. zstep. zstep.
    pose proof (u32arr_read segs _ _ chunks (cnt + -1) idxw (wa (t + 2128 + 16 + 4 * (cnt + -1))) CH ltac:(replace (cnt
      + -1) with (cnt - 1) by lia; exact NTH) ltac:(lia) ltac:(f_equal; lia)) as RD.
    step. clear RD. rewrite (zx32_small idxw) by lia.
    assert (AMO : amo_aligned AD (Z_to_bv 64 (t + 2784)) = true) by (apply amo_alignedD_intro; [lia|
      Z.div_mod_to_equations; lia]).
    amo_stepA AMO.
    step. step.
    step. zstep. zstep. zstep. zstep.
    setreg 11%Z (Z_to_bv 64 b) ltac:(rewrite HB; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    step. if_cases K3'; zify_cond K3'; [exfalso; lia|].
    step. step. zstep.
    step.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct (stk_split segs mm b (b + 32) (b + 8192) TB ltac:(lia)) as [TB0 TB1];
      destruct (stk_cb mm _ _ TB0 ltac:(lia)) as [junk32 BH] end.
    clear TB TB0. replace (Z.to_nat (b + 32 - b)) with 32%nat in BH by lia.
    step. step. step. step.
    step. if_cases K4; zify_cond K4; [|exfalso; lia].
    step.
    step. step.
    step. zstep. step.
    do 9 step.
    release_frame FR ST (bv_unsigned sp + 64).
    rw_split BH 3%nat BH1 BH2.
    unfold enq_from_refill_post. finish.
    + subst nb. exact QC.
    + eexists. exact STS.
    + apply u64arr_one. exact BH2.
    + lazymatch goal with |- exists bs, rw_cells _ ?mm _ _ => destruct (stk_cb mm _ _ TB1 ltac:(lia)) as [bs Hbs] end.
      exists bs. replace (b + 8192 - (b + 32)) with (8192 - 24 - 8 * 1) in Hbs by lia. replace (b + 32) with (b + 24 + 8
        * 1) in Hbs by lia. exact Hbs.
Qed.
End CANSEC1.
End REFILL.
End ZPORT.
End EnqPShared.

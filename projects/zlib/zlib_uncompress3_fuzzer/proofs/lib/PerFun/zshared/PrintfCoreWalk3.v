(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_t3.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 122-126, 131-140, 161-163, 166-172, 174-183, 185-215, 217,
   222, 224-243, 263-269, 271-295, 297, 299-355, with new proofs at 299-355), F_printf_core_common.v (release lines
   55-59, 69-70, 570, 632-633, 648-659, 661-666, 672-676, 749-756, 758-765, 771-772), F_printf_core_t4.v (release
   lines 297, 299-351, with new proofs at 299-351), F_printf_core_t6.v (release lines 298-361, with new proofs at
   298-361), F_printf_core_tail.v (release lines 297-298, 300-308, 310-322, 324-361, with new proofs at 300-308,
   324-361), F_printf_core_prec.v (release lines 298-333, 335-364, with new proofs at 298-333, 335-364),
   F_printf_core_width.v (release lines 298-334, 336-353, with new proofs at 298-334, 336-353), F_printf_core_state.v
   (release lines 298-312, with new proofs at 298-312); the declarations at these lines keep their statements (names
   with the suffix _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for
   zbl, below); the new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses
   and code, the callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_t3,
   P_t4, P_t6, P_tail, P_prec, P_width and P_state) and in the step tactics mseq and p2_mk_tinv, a goal of numerals
   alone is closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia.
   *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc3.v, sha256
   3490ccbac3891bf8e6aa049b3f9f5738e735702148563619b296e5e74c4986dd,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk3.v,
   SHA-256 0df838c0d466ce24ef191f82e3c5e1da401bf8b7a8b74cd12ddd133ef3310f0d; the end of the image is a variable or a
   field, not a number; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; tactics called by another name. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreWalk3.v, SHA-256
   b34afbec44220c912efbc4bc84b11e1f08f3053618816fff22b035d5f7c80be8; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
Import SFModel_generalAndF_memset_general.SFModel_general.SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib
  Stdio_pureAndMM_syscalls.
Import F_fmt_fp_lib Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.StdioFiles AsanW.KitCore.AProto AsanW.KitCore.MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  NodesAAndSysStepF.
Import StepFAndExecF.StepF NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo SymZh.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymZh.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.SymMonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymPlainAnd3More SymRet.
Import SymPlainAnd3More.SymTab SymPlainAnd3More.SymCall SymRet SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require printf_core_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C7_9_general PrintfCoreKit_general
  PrintfCoreWalk3_general Printf_zfacts_data BothRuntimeState_general2And3More.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation mem := (word -> option byte).
Set Suggest Proof Using.

Local Ltac acc_hint ::= first [ acc_zrg
  | lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact
  H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  RegsEquivAnd2More
  MemAnd3More.
Import Arr RegsEquivAnd2More.Image MemAnd3More.FP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  SFW1_lemmasAnd2More.
Import StrFun SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model
  Printf_piecesAnd4More.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
Import Printf_zfacts_data.Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require pop_arg_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Import PrintfCoreCode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit.
Import PrintfCoreKit_general.PCore PrintfCoreKit_general.PCore_3 PrintfCoreKit.PCore.
Local Ltac Lia.lia ::= lia_tuned.

Module PCore3.
Local Notation PC_DEPTH := printf_core_c.S_PRO.PC_DEPTH.
Import PrintfCoreWalk3_general.PCore3.
Section CANSEC3. Context {ZT : imgTopT}. Context {rc : runConstT}. Context {segs : list Segment}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::= PrintfCoreKit_general.PCore_3.acc_enrich_of_PCore_3.
  Context {St : Type}.
  Context {PE0 : p2env segs St}.
  Variables (img_lo img_hi : Z).
  Variables (s_printf_core g___stack_chk_guard s___fwritex s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512
    s____errno_location d_1528 s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen d_1704 s_xdigits
    s___interceptor_trampoline_wctomb s_pad s___interceptor_trampoline_memset s___stack_chk_fail_local : Z).
  Variables (s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE s___asan_shadow_memory_dynamic_address : Z).
  Hypothesis ZCP : code_at segs s_printf_core (fill s_printf_core (printf_core_items g___stack_chk_guard s___fwritex
    s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
    s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
    s___interceptor_trampoline_memset s___stack_chk_fail_local)).
  Hypothesis ZOKP : items_okb s_printf_core 0 (printf_core_items g___stack_chk_guard s___fwritex s_states s_pop_arg
    d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
    s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
    s___interceptor_trampoline_memset s___stack_chk_fail_local) = true.
  Hypothesis ZRG_g___stack_chk_guard : (img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s___stack_chk_guard : (img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s__ZN6__asanL17kSuppressionTypesE :
    (img_lo <= s__ZN6__asanL17kSuppressionTypesE /\ s__ZN6__asanL17kSuppressionTypesE + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s___asan_shadow_memory_dynamic_address :
    (img_lo <= s___asan_shadow_memory_dynamic_address /\ s___asan_shadow_memory_dynamic_address + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s_states : (img_lo <= s_states /\ s_states + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s_xdigits : (img_lo <= s_xdigits /\ s_xdigits + 0x800 <= img_hi)%Z.
  Hypothesis ZORD :((p2_split (segs:=segs) (St:=St) <=? img_hi) && (img_lo <=? d_1440) &&
    (d_1440 + 0x9 <=? p2_split (segs:=segs) (St:=St)) &&
    (p2_split (segs:=segs) (St:=St) <=? g___stack_chk_guard) &&
    (g___stack_chk_guard + 8 <=? s__ZN6__asanL17kSuppressionTypesE) &&
    (s__ZN6__asanL17kSuppressionTypesE <=? s___asan_shadow_memory_dynamic_address) &&
    (s___asan_shadow_memory_dynamic_address <=? s___stack_chk_guard))%Z = true.
  Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
  Local Ltac zstep ::= try ret_norm; pcnorm; first [ sstep8_1 ZCP ZOKP | zswap; sstep8_1 ZCP ZOKP ].
  Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCP.
  Local Ltac if_cases H ::=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
  Local Arguments code_at : simpl never.
  Local Arguments fill : simpl never.
  Local Arguments items_okb : simpl never.
  Local Arguments printf_core_items : simpl never.
  Local Notation rng_aimg RNG := (rng RNG img_lo (img_hi - img_lo)).
  Local Notation rclean := (p2_rclean (segs:=segs) (St:=St)).
  Local Notation inreg := BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.inreg.
  Local Notation rrng := BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.rrng.
  Variable ssp_cells : mem -> word -> Prop.
  Hypothesis ssp_cells_eq : ssp_cells = fun (m : mem) (canary : word) =>
    rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)] /\ rw_cells segs m s___stack_chk_guard [C8
      canary].
  Local Notation implAM := (p2_implAM (segs:=segs) (St:=St)).
  Local Notation sink_frame_stmt := (SymAmoAddAnd5More.printf_core_c_general.S_PRO.sink_frame_stmt segs).
  Local Notation sink_flags_stmt := (printf_core_c.S_PRO.sink_flags_stmt segs).
  Variable ashenv : mem -> Prop.
  Variable arg_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> word -> parg -> Prop.
  Variable args_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> list word -> list parg -> Prop.
  Variable fpcall_stmt : Z -> Z -> Z -> region -> (mem -> St -> Prop) -> (Z -> Prop) ->
    (Z -> Z -> Z -> Z -> Z -> M St Z) -> Z * Z * Z * Z * Z -> Prop.
  Variable ctx_all : unit.
  Hypothesis implAM_bind : forall {A B} RNG (m : StdioAnd5More.Monad.M St A) (f : A -> StdioAnd5More.Monad.M St B) s Q1
    Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Hypothesis implAM_mono : forall {A} RNG (m : StdioAnd5More.Monad.M St A) s (Q Q' : A -> St -> machine_state -> Prop)
    ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Hypothesis implAM_unr_l : forall {A B} RNG (k : A -> StdioAnd5More.Monad.M St B) s Q ms, implAM RNG (mbind munr k) s Q
    ms.
  Hypothesis implAM_assoc : forall {A B C} RNG (a : StdioAnd5More.Monad.M St A) (b : A -> StdioAnd5More.Monad.M St B) (k
    : B -> StdioAnd5More.Monad.M St C) s Q
    ms,
    implAM RNG (mbind a (fun x => mbind (b x) k)) s Q ms -> implAM RNG (mbind (mbind a b) k) s Q ms.
  Hypothesis implAM_ret_l : forall {A B} RNG (v : A) (k : A -> StdioAnd5More.Monad.M St B) s Q ms,
    implAM RNG (k v) s Q ms -> implAM RNG (mbind (mret v) k) s Q ms.
  Hypothesis implAM_from_evt : forall {A} RNG (c : StdioAnd5More.Monad.M St A) s Q ms,
    evtF segs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Hypothesis inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
  Hypothesis rclean_shclean : forall m r,
    rclean m r -> p2_shclean (segs:=segs) (St:=St) m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
  Hypothesis implAM_teq : forall {A} RNG (c c' : StdioAnd5More.Monad.M St A) s Q ms,
    (forall s0, teq (c s0) (c' s0)) -> implAM RNG c s Q ms -> implAM RNG c' s Q ms.
  Hypothesis mteq_sym : forall {A} (c c' : StdioAnd5More.Monad.M St A), (forall s, teq (c s) (c' s)) -> forall s, teq
    (c' s) (c s).
  Hypothesis mteq_trans : forall {A} (c1 c2 c3 : StdioAnd5More.Monad.M St A),
    (forall s, teq (c1 s) (c2 s)) -> (forall s, teq (c2 s) (c3 s)) -> forall s, teq (c1 s) (c3 s).
  Hypothesis mteq_assoc : forall {A B C} (a : StdioAnd5More.Monad.M St A) (b : A -> StdioAnd5More.Monad.M St B) (k : B
    -> StdioAnd5More.Monad.M St C),
    forall s, teq (mbind (mbind a b) k s) (mbind a (fun x => mbind (b x) k) s).
  Hypothesis mteq_cong : forall {A B} (a : StdioAnd5More.Monad.M St A) (f g : A -> StdioAnd5More.Monad.M St B),
    (forall x s, teq (f x s) (g x s)) -> forall s, teq (mbind a f s) (mbind a g s).
  Hypothesis mteq_ret_l : forall {A B} (v : A) (k : A -> StdioAnd5More.Monad.M St B), forall s, teq (mbind (mret v) k s)
    (k v s).
  Ltac p2_ienter := PrintfCoreWalk3_general.PCore3.p2_ienter_with segs St implAM_from_evt.
  Local Ltac p2_ileave := lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end;
    idtac.
  Local Ltac p2_ord := p2_ord_of ZORD.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Variables (RNG : footprint) (rstk rfmt : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (img_hi <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= p2_split (segs:=segs) (St:=St))%Z.
  Hypothesis SEP_F : ((s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= s___asan_shadow_memory_dynamic_address) \/
    (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : (((s___stack_chk_guard + 0x8) <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (p2_khi (segs:=segs) (St:=St) <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt d_1440 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.
  Local Notation p2_memset_postZ := (PrintfCoreKit.PCore.p2_memset_postZ (segs:=segs)).
  Hypothesis memset_callZ : forall (SLO SHI RLO RHI : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (q D C N : Z) (junk : list byte) (lo : Z),
    rw_cells segs m D [CB (Z.to_nat N) junk] ->
    mem_inv segs m ->
    (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z -> (0 <= C < 2^64)%Z -> (0 <= N < 2^64)%Z ->
    stk segs m lo q -> (lo <= q - 2240)%Z -> (p2_khi (segs:=segs) (St:=St) <= lo)%Z ->
    ashenv m -> p2_shclean (segs:=segs) (St:=St) m SLO SHI RLO RHI -> (SLO <= D)%Z -> (D + N <= SHI)%Z ->
    (D + N <= lo \/ q <= D)%Z -> (N <= 2^40)%Z ->
    rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG D N -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
    evtF segs RNG (p2_memset_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D C N lo m)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___interceptor_trampoline_memset) fc None m (seg_rom segs)).
  Local Notation p2_W := (PrintfCoreKit.PCore.p2_W Fp B BS q lo AP).
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Hypothesis env_now : forall m, munch p2_W m0 m -> wmono segs m0 m -> ashenv m.
  Hypothesis rc_now : forall r m, rclean m0 r -> munch p2_W m0 m -> wmono segs m0 m -> rclean m r.
  Notation FPv := (Z_to_bv 64 Fp).
  Local Notation p2_hi_cells := (PrintfCoreKit.PCore.p2_hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    canary).
  Local Notation p2_lo_cells := (PrintfCoreKit.PCore.p2_lo_cells s___stack_chk_guard AP nla nlt).
  Local Notation p2_finv := (PrintfCoreKit.PCore.p2_finv (segs:=segs) g___stack_chk_guard s___stack_chk_guard Fp B BS ra
    q s0e
    s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Ltac p2_dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh
    "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold p2_W in MU; unfold p2_hi_cells in FRhi;
    idtac; unfold printf_core_c.S_PRO.va_area in VAA;
    unfold PC_DEPTH in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Local Ltac p2_mk_finv := unfold p2_finv, p2_W, p2_hi_cells, printf_core_c.S_PRO.va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Local Notation u8_lit_g := (PrintfCoreKit.PCore.u8_lit_g).
  Local Notation fmt_rng_g := (PrintfCoreKit_general.PCore_3.fmt_rng_g fmt HF).
  Local Ltac fix_u8 i := cbv beta; rewrite (u8_lit_g (znth fmt i)) by (apply fmt_rng_g; unfold zlength in *; lia).
  Ltac rd_fmt := PrintfCoreWalk3_general.PCore3.rd_fmt_with A fmt HF.
  Hypothesis states0_bytes : forall m, mem_inv segs m -> bytes_at segs m s_states (zb STATES0).
  Local Notation states0_read_g := (PrintfCoreKit.PCore.states0_read_g (segs:=segs) s_states states0_bytes).
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
  Local Notation sextw_small_g := (PrintfCoreKit.PCore.sextw_small_g).
  Local Notation pad_test_xor_g := (PrintfCoreKit.PCore.pad_test_xor_g).
  Local Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Local Notation implAM_eq_ms_g := (PrintfCoreKit_general.PCore_3.implAM_eq_ms_g (segs:=segs) (St:=St) RNG).
  Local Tactic Notation "jumpM" tactic3(tac) :=
    try (p2_ienter; ret_norm); (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms_g; [ | tac ]; [ mseq | .. ].
  Local Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red
    in T in change T' in NX.
  Local Notation sink_store_g := (PrintfCoreKit_general.PCore_3.sink_store_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call_g := (PrintfCoreKit_general.PCore_3.sink_call_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
  Hypothesis arg_ok_W : forall m m' w a, arg_ok Fp B BS RNG m lo q AP w a -> munch p2_W m m' -> wmono segs m m' ->
    arg_ok Fp B BS RNG m' lo q AP w a.
  Hypothesis args_ok_W : forall m m' ws args, args_ok Fp B BS RNG m lo q AP ws args -> munch p2_W m m' -> wmono segs m
    m' -> args_ok Fp B BS RNG m' lo q AP ws args.
  Hypothesis arg_ok_s_W : forall m m' w s, arg_ok Fp B BS RNG m lo q AP w (PA_s s) -> munch p2_W m m' ->
    exists slack : list byte,
        bytes_at segs m' (bv_unsigned w) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z s
        /\ ((- (bv_unsigned w + zlength s + 1)) mod 8 <= zlength slack)%Z
        /\ (0 < bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= lo \/ q <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= AP \/ AP + 8 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
        /\ rng RNG (bv_unsigned w) (zlength s + 1 + zlength slack)
        /\ exists r : region, rclean m r /\ inreg r (bv_unsigned w) (zlength s + 1 + zlength slack) /\ rrng RNG r.
  Local Ltac transport_after_call segs m m' MU WM ::= PrintfCoreWalk3_general.PCore3.transport_after_call_of_PCore3 segs
  St Fp B BS SINK SFR segs m m' MU WM.
  Local Notation p2_out_postq := (PrintfCoreKit.PCore.p2_out_postq (segs:=segs) (St:=St) ssp_cells Fp B BS SINK q gp tp
    lo
    canary).
  Hypothesis out_callq : forall (rs : region) ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at segs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk segs m lo (q + -544) -> ssp_cells m canary -> mem_inv segs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    (S + zlength bs <= 2^47)%Z ->
    munch p2_W m0 m -> wmono segs m0 m -> rclean m0 rs -> inreg rs S (zlength bs) -> rng RNG S (zlength bs) -> rrng RNG
      rs ->
    implAM RNG (OUT bs) st (p2_out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s___fwritex) fc None m (seg_rom segs)).
  Ltac p2_out_ret := PrintfCoreWalk3_general.PCore3.p2_out_ret_with segs St g___stack_chk_guard s___stack_chk_guard
  ssp_cells ssp_cells_eq implAM_from_evt.
  Local Ltac p2_fix_rsegs := idtac.
  Local Notation p2_S_WLOOP := (PrintfCoreKit.PCore.p2_S_WLOOP (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_WIDTH := (PrintfCoreKit.PCore.p2_S_WIDTH (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_PLOOP := (PrintfCoreKit.PCore.p2_S_PLOOP (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_PREC := (PrintfCoreKit.PCore.p2_S_PREC (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_S_STATE := (PrintfCoreKit.PCore.p2_S_STATE (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_body_loc := (PrintfCoreKit.PCore.p2_body_loc Fp B BS q lo).
  Local Notation p2_S_TAIL := (PrintfCoreKit.PCore.p2_S_TAIL (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_tregs := (PrintfCoreKit.PCore.p2_tregs Fp q gp tp A).
  Local Notation p2_tinv := (PrintfCoreKit.PCore.p2_tinv (segs:=segs) (St:=St) g___stack_chk_guard d_1440
    s___stack_chk_guard
    args_ok fpcall_stmt Fp B BS RB SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo
    canary A fmt AP VA slots nla nlt).
  Local Ltac p2_dest_tinv H body prefix :=
    let FI := fresh "FI" in
    let rb := fresh "rb" in let RCb := fresh "RCb" in let IRb := fresh "IRb" in let RRb := fresh "RRb" in let RGb := fresh "RGb" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & (rb & RCb & IRb & RRb) & RGb & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & PFlo & PFhi & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; p2_dest_finv FI; unfold p2_lo_cells in LOW; unfold p2_body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Local Ltac p2_mk_tinv :=
    lazymatch goal with |- p2_tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold p2_tinv, p2_body_loc;
      split; [p2_mk_finv|];
      split; [unfold p2_lo_cells; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [first [assumption | reflexivity | lia | zl] |];
      split; [match goal with H : rclean m0 ?r, H2 : inreg ?r _ _, H3 : rrng _ ?r |- _ => exists r; split; [exact H| split; [exact H2| exact H3]] end |];
      split; [assumption|];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.
  Local Notation p2_S_T6 := (PrintfCoreKit.PCore.p2_S_T6 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T5 := (PrintfCoreKit.PCore.p2_S_T5 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T4 := (PrintfCoreKit.PCore.p2_S_T4 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T3 := (PrintfCoreKit.PCore.p2_S_T3 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T2 := (PrintfCoreKit.PCore.p2_S_T2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T1 := (PrintfCoreKit.PCore.p2_S_T1 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Section P_t3.


  Ltac hypMU := C7_9_general.F_printf_core.hypMU_with m0.
  Ltac hypWM := C7_9_general.F_printf_core.hypWM_with m0.
  Local Ltac memset_pad PADa :=
    eapply (memset_callZ (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | zbl | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Local Ltac out_call_with_t3 r :=
    p2_ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | rewrite ssp_cells_eq; split;
        [ match goal with H : rw_cells _ _ g___stack_chk_guard _ |- _ => exact H end
        | match goal with H : rw_cells _ _ s___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Local Tactic Notation "out_call_t3" constr(r) := out_call_with_t3 r.
  Local Tactic Notation "out_call_t3" := out_call_with_t3 rfmt.

  Hypothesis HS_T4 : p2_S_T4.

  Lemma L_T3_g : p2_S_T3.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F
    RR_stk RC_stk HS_T4 env_now implAM_bind implAM_from_evt implAM_unr_l memset_callZ out_callq rc_now rclean_shclean
    ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @RNG; @rstk; @ra;
    @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RG_stk;
    @RG_img; @RG_F; @RR_stk; @RC_stk; @HS_T4; @env_now; @implAM_bind; @implAM_from_evt; @implAM_unr_l; @memset_callZ;
    @out_callq; @rc_now; @rclean_shclean; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw.
    pose proof TI as TI'. p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    unfold mpad at 1. unfold LEFT_ADJ, ZERO_PAD. change (Z.lor 8192 65536) with 73728%Z. rewrite (pad_test_xor_g fl
      65536) by reflexivity.
    p2_ienter. zs. zs. brf K1.
    -
      rewrite (proj2 (Z.eqb_neq _ _) K1). cbn [negb orb].
      stmt (HS_T4 fuel HH) as NX4.
      jumpM (eapply NX4 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
        [ exact TI' | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
    - rewrite K1, Z.eqb_refl. cbn [negb orb].
      zs. zs. brf K2.
      + rewrite (proj2 (Z.leb_le _ _)) by lia.
        stmt (HS_T4 fuel HH) as NX4.
        jumpM (eapply NX4 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
          [ exact TI' | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
      + rewrite (proj2 (Z.leb_gt _ _)) by lia.
        destruct (Z.leb_spec0 256 (wq - (pl + pq))) as [|N256]; [p2_ileave; apply implAM_unr_l|].
        set (n4 := (wq - (pl + pq))%Z) in *.
        zs. zs. try rewrite (swrap32_small (wq - (pl + pq))) by lia. fold n4.
        zs. zs. zs. brf K3; [|exfalso; try rewrite unsigned_lit in K3 by lia; lia].
        zs. zs.
        apply (rw_cells_split_CB segs _ _ [] 256 _ [] [Z.to_nat n4; 256 - Z.to_nat n4]%nat) in PAD; [ | cbn; lia ].
        cbn [mk_CB_cells app] in PAD.
        apply (proj1 (rw_cells_app segs _ _ [_] _)) in PAD. destruct PAD as [PADa PADb].
        cbn [cells_size csize] in PADb. rewrite Nat.add_0_r, Z2Nat.id in PADb by lia.
        zs. callx (memset_pad PADa).
        p2_fix_rsegs. rename MI0 into MI.
        match goal with H : rw_cells _ _ (q + -368)%Z [CB (Z.to_nat n4) (repeat _ _)] |- _ => rename H into PADa end.
        rewrite (Z.mod_small 48 256) in PADa by zbl.
        zs. brf K4; [|exfalso; try rewrite unsigned_lit in K4 by lia; lia].
        destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. zs. br K5. clear FLC.
        zs. zs. zs. zs.
        pose proof (proj2 (proj1 PADa)) as SRC. cbn [cells_bytes cbytes app] in SRC. rewrite app_nil_r in SRC.
        out_call_t3 rstk.
        1:{ unfold zb, zrepeat. rewrite map_repeat. exact SRC. }
        1:{ unfold zrepeat. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. zbl. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. reflexivity. }
        1:{ lia. } 1:{ lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        match goal with |- context [p2_out_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => p2_out_ret mm end.
        match goal with Ha : rw_cells _ ?mm (q + -368)%Z [CB (Z.to_nat n4) ?l1], Hb : rw_cells _ ?mm (q + -368 + n4)%Z [CB _ ?l2] |- _ =>
          assert (PAD : rw_cells segs mm (q + -368) ([] ++ [CB (Z.to_nat n4) l1; CB (256 - Z.to_nat n4) l2] ++ []));
          [ cbn [app]; apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact Ha|]; cbn [cells_size csize]; rewrite
            Nat.add_0_r, Z2Nat.id by lia; exact Hb
          | apply rw_cells_merge in PAD; cbn [cells_size cells_bytes csize cbytes app] in PAD; rewrite app_nil_r in PAD;
            replace (Z.to_nat n4 + (256 - Z.to_nat n4 + 0))%nat with 256%nat in PAD by lia; clear Ha Hb ]
        end.
        stmt (HS_T4 fuel HH) as NX4.
        jumpM (eapply NX4 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
          [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_t3.
  Section P_t4.


  Ltac hypMU := C7_9_general.F_printf_core.hypMU_with m0.
  Ltac hypWM := C7_9_general.F_printf_core.hypWM_with m0.
  Local Ltac memset_pad PADa :=
    eapply (memset_callZ (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | zbl | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Local Ltac out_call_with_t4 r :=
    p2_ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | rewrite ssp_cells_eq; split;
        [ match goal with H : rw_cells _ _ g___stack_chk_guard _ |- _ => exact H end
        | match goal with H : rw_cells _ _ s___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Local Tactic Notation "out_call_t4" constr(r) := out_call_with_t4 r.
  Local Tactic Notation "out_call_t4" := out_call_with_t4 rfmt.

  Hypothesis HS_T5 : p2_S_T5.

  Lemma L_T4_g : p2_S_T4.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F
    RR_stk RC_stk HS_T5 env_now implAM_bind implAM_from_evt implAM_unr_l memset_callZ out_callq rc_now rclean_shclean
    ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @RNG; @rstk; @ra;
    @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RG_stk;
    @RG_img; @RG_F; @RR_stk; @RC_stk; @HS_T5; @env_now; @implAM_bind; @implAM_from_evt; @implAM_unr_l; @memset_callZ;
    @out_callq; @rc_now; @rclean_shclean; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw.
    pose proof TI as TI'. p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    unfold mpad at 1. change (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD) =? 0)%Z with true. cbn [negb orb].
    p2_ienter.
    pose proof (c8_read4_g _ _ [C8 (Z_to_bv 64 PFXA); C8 (Z_to_bv 64 (Z.land fl 73728))] (Z_to_bv 64 n) _ _ LOW eq_refl)
      as RD4. cbn [cells_size csize Nat.add] in RD4.
    zs. rewrite (sx32_lit n) by lia. zs. brf K2.
    -
      rewrite (proj2 (Z.leb_le _ _)) by lia.
      stmt (HS_T5 fuel HH) as NX5.
      jumpM (eapply NX5 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
        [ exact TI' | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
    - rewrite (proj2 (Z.leb_gt _ _)) by lia.
      destruct (Z.leb_spec0 256 (pq - n)) as [|N256]; [p2_ileave; apply implAM_unr_l|].
      set (n4 := (pq - n)%Z) in *.
      zs. zs. zs. try rewrite (swrap32_small (pq - n)) by lia. fold n4.
      zs. zs. zs. brf K3; [|exfalso; try rewrite unsigned_lit in K3 by lia; lia].
      zs. zs.
      apply (rw_cells_split_CB segs _ _ [] 256 _ [] [Z.to_nat n4; 256 - Z.to_nat n4]%nat) in PAD; [ | cbn; lia ].
      cbn [mk_CB_cells app] in PAD.
      apply (proj1 (rw_cells_app segs _ _ [_] _)) in PAD. destruct PAD as [PADa PADb].
      cbn [cells_size csize] in PADb. rewrite Nat.add_0_r, Z2Nat.id in PADb by lia.
      zs. callx (memset_pad PADa).
      p2_fix_rsegs. rename MI0 into MI.
      match goal with H : rw_cells _ _ (q + -368)%Z [CB (Z.to_nat n4) (repeat _ _)] |- _ => rename H into PADa end.
      rewrite (Z.mod_small 48 256) in PADa by zbl.
      zs. brf K4; [|exfalso; try rewrite unsigned_lit in K4 by lia; lia].
      destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. zs. br K5. clear FLC.
      zs. zs. zs. zs.
      pose proof (proj2 (proj1 PADa)) as SRC. cbn [cells_bytes cbytes app] in SRC. rewrite app_nil_r in SRC.
      out_call_t4 rstk.
      1:{ unfold zb, zrepeat. rewrite map_repeat. exact SRC. }
      1:{ unfold zrepeat. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. zbl. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. reflexivity. }
      1:{ lia. } 1:{ lia. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
      1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
      match goal with |- context [p2_out_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => p2_out_ret mm end.
      match goal with Ha : rw_cells _ ?mm (q + -368)%Z [CB (Z.to_nat n4) ?l1], Hb : rw_cells _ ?mm (q + -368 + n4)%Z [CB _ ?l2] |- _ =>
        assert (PAD : rw_cells segs mm (q + -368) ([] ++ [CB (Z.to_nat n4) l1; CB (256 - Z.to_nat n4) l2] ++ []));
        [ cbn [app]; apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact Ha|]; cbn [cells_size csize]; rewrite
          Nat.add_0_r, Z2Nat.id by lia; exact Hb
        | apply rw_cells_merge in PAD; cbn [cells_size cells_bytes csize cbytes app] in PAD; rewrite app_nil_r in PAD;
          replace (Z.to_nat n4 + (256 - Z.to_nat n4 + 0))%nat with 256%nat in PAD by lia; clear Ha Hb ]
      end.
      stmt (HS_T5 fuel HH) as NX5.
      jumpM (eapply NX5 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
        [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_t4.
  Section P_t6.


  Ltac hypMU := C7_9_general.F_printf_core.hypMU_with m0.
  Ltac hypWM := C7_9_general.F_printf_core.hypWM_with m0.
  Local Ltac memset_pad PADa :=
    eapply (memset_callZ (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | zbl | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Local Ltac out_call_with_t6 r :=
    p2_ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | rewrite ssp_cells_eq; split;
        [ match goal with H : rw_cells _ _ g___stack_chk_guard _ |- _ => exact H end
        | match goal with H : rw_cells _ _ s___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Local Tactic Notation "out_call_t6" constr(r) := out_call_with_t6 r.
  Local Tactic Notation "out_call_t6" := out_call_with_t6 rfmt.


  Lemma L_T6_g : p2_S_T6.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F
    RR_stk RC_stk env_now implAM_bind implAM_from_evt implAM_unr_l memset_callZ out_callq rc_now rclean_shclean
    ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @RNG; @rstk; @ra;
    @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RG_stk;
    @RG_img; @RG_F; @RR_stk; @RC_stk; @env_now; @implAM_bind; @implAM_from_evt; @implAM_unr_l; @memset_callZ;
    @out_callq; @rc_now; @rclean_shclean; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw.
    p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    unfold mpad, LEFT_ADJ, ZERO_PAD. change (Z.lor 8192 65536) with 73728%Z. rewrite (pad_test_xor_g fl 8192) by
      reflexivity.
    p2_ienter. zs. zs. brf K1.
    -
      rewrite (proj2 (Z.eqb_neq _ _) K1). cbn [negb orb].
      stmt HH as NXH.
      jumpM (eapply NXH with (i := i4) (cnt := c) (l := wq) (k := k));
        [ p2_mk_finv | unfold p2_lo_cells; exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK |
          exact FPC
        | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
    - rewrite K1, Z.eqb_refl. cbn [negb orb].
      zs. zs. brf K2.
      +
        rewrite (proj2 (Z.leb_le _ _)) by lia.
        stmt HH as NXH.
        jumpM (eapply NXH with (i := i4) (cnt := c) (l := wq) (k := k));
          [ p2_mk_finv | unfold p2_lo_cells; exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK
            | exact FPC
          | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
      + rewrite (proj2 (Z.leb_gt _ _)) by lia.
        destruct (Z.leb_spec0 256 (wq - (pl + pq))) as [|N256]; [p2_ileave; apply implAM_unr_l|].
        set (n4 := (wq - (pl + pq))%Z) in *.
        zs. zs. try rewrite (swrap32_small (wq - (pl + pq))) by lia. fold n4.
        zs. zs. zs. brf K3; [|exfalso; try rewrite unsigned_lit in K3 by lia; lia].
        zs. zs.
        apply (rw_cells_split_CB segs _ _ [] 256 _ [] [Z.to_nat n4; 256 - Z.to_nat n4]%nat) in PAD; [ | cbn; lia ].
        cbn [mk_CB_cells app] in PAD.
        apply (proj1 (rw_cells_app segs _ _ [_] _)) in PAD. destruct PAD as [PADa PADb].
        cbn [cells_size csize] in PADb. rewrite Nat.add_0_r, Z2Nat.id in PADb by lia.
        zs. callx (memset_pad PADa).
        p2_fix_rsegs. rename MI0 into MI.
        match goal with H : rw_cells _ _ (q + -368)%Z [CB (Z.to_nat n4) (repeat _ _)] |- _ => rename H into PADa end.
        rewrite (Z.mod_small 32 256) in PADa by zbl.
        zs. brf K4; [|exfalso; try rewrite unsigned_lit in K4 by lia; lia].
        destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. br K5. clear FLC.
        zs. zs. zs. zs.
        pose proof (proj2 (proj1 PADa)) as SRC. cbn [cells_bytes cbytes app] in SRC. rewrite app_nil_r in SRC.
        out_call_t6 rstk.
        1:{ unfold zb, zrepeat. rewrite map_repeat. exact SRC. }
        1:{ unfold zrepeat. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. zbl. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. reflexivity. }
        1:{ lia. } 1:{ lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        1:{ unfold zlength, zrepeat. rewrite repeat_length, Z2Nat.id by lia. lia. }
        lazymatch goal with |- forall _ _ _, _ -> _ => idtac end.
        match goal with |- context [p2_out_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => p2_out_ret mm end.
        zs.
        match goal with Ha : rw_cells _ ?mm (q + -368)%Z [CB (Z.to_nat n4) ?l1], Hb : rw_cells _ ?mm (q + -368 + n4)%Z [CB _ ?l2] |- _ =>
          assert (PAD : rw_cells segs mm (q + -368) ([] ++ [CB (Z.to_nat n4) l1; CB (256 - Z.to_nat n4) l2] ++ []));
          [ cbn [app]; apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact Ha|]; cbn [cells_size csize]; rewrite
            Nat.add_0_r, Z2Nat.id by lia; exact Hb
          | apply rw_cells_merge in PAD; cbn [cells_size cells_bytes csize cbytes app] in PAD; rewrite app_nil_r in PAD;
            replace (Z.to_nat n4 + (256 - Z.to_nat n4 + 0))%nat with 256%nat in PAD by lia; clear Ha Hb ]
        end.
        stmt HH as NXH.
        jumpM (eapply NXH with (i := i4) (cnt := c) (l := wq) (k := k));
          [ p2_mk_finv | unfold p2_lo_cells; exact LOW | exact DIG | exact PAD | | exact APC | lia | exact AOK | exact
            FPC
          | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
        match goal with H : SINK _ _ |- _ => exact H end.
  Qed.
  End P_t6.
  Section P_tail.


  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.

  Hypothesis HS_T1 : p2_S_T1.
  Hypothesis HS_T2 : p2_S_T2.

  Lemma conv_tail_k_g : forall (a1 a2 a3 a4 a5 a6 : M St unit) (v : Z) (k : Z -> M St Z) s Q ms,
    implAM RNG (a1 ;;; a2 ;;; a3 ;;; a4 ;;; a5 ;;; a6 ;;; k v) s Q ms ->
    implAM RNG (x <- (a1 ;;; a2 ;;; a3 ;;; a4 ;;; a5 ;;; a6 ;;; mret v) ;; k x) s Q ms.
  Proof using St RNG implAM_teq mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans. ltac2:(PinC.pin_clear [@St; @RNG;
    @lo; @rstk; @RC_stk; @RR_stk; @m0; @KH; @RG_img; @LO; @GLO; @fmt; @slots; @A; @SINK; @rfmt; @q; @AP; @F;
    @implAM_teq; @mteq_assoc; @mteq_cong; @mteq_ret_l; @mteq_sym; @mteq_trans]).
    intros a1 a2 a3 a4 a5 a6 v k s Q ms H.
    eapply implAM_teq; [| exact H]. apply mteq_sym.
    repeat (eapply mteq_trans; [apply mteq_assoc|]; apply mteq_cong; intros _).
    apply mteq_ret_l.
  Qed.

  Local Ltac set_x11 v tac :=
    lazymatch goal with
    |- evtF ?sg ?RNG ?Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x3) (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?o) (TNode TEmpty (Some ?x27) TEmpty))) (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5) (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4) (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2) (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6) (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))) ?F ?pc ?fc ?rv ?m ?ro) =>
        apply (evtF_eq sg RNG Q _ (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some x15) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some v) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some x13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x16) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some x12) (TNode TEmpty (Some x28) TEmpty))) (Some x2) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) F pc fc rv m ro));
        [ first [ reflexivity | let E := fresh "E" in assert (E : o = v) by tac; rewrite E; reflexivity ] | ]
    end.
  Local Ltac set_x26 v tac :=
    lazymatch goal with
    |- evtF ?sg ?RNG ?Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x3) (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty))) (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5) (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4) (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2) (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?o) TEmpty)) (Some ?x6) (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))) ?F ?pc ?fc ?rv ?m ?ro) =>
        apply (evtF_eq sg RNG Q _ (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some x15) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some x11) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some x13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x16) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some x12) (TNode TEmpty (Some x28) TEmpty))) (Some x2) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some v) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) F pc fc rv m ro));
        [ first [ reflexivity | let E := fresh "E" in assert (E : o = v) by tac; rewrite E; reflexivity ] | ]
    end.

  Lemma L_TAIL_g : p2_S_TAIL.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk HS_T1 HS_T2 implAM_from_evt
    implAM_ret_l implAM_teq implAM_unr_l mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans ZCP ZOKP
    ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @RG_stk; @HS_T1; @HS_T2; @RC_stk;
      @RR_stk; @KH; @RG_img; @implAM_from_evt; @implAM_ret_l; @implAM_teq; @implAM_unr_l; @mteq_assoc; @mteq_cong;
      @mteq_ret_l; @mteq_sym; @mteq_trans; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD]).
    p2_ord.
    intros fuel HH x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p prefix body BA PFXA s2s za plp alo ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK BODY BRNG BLOC BHI BIM REGB RGb HPFX PRNG PF0 PF1 PL2 PFlo PFhi Hi4 Hfl Hw Hp Hc.
    destruct REGB as (rb & RCb & IRb & RRb).
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW. unfold p2_body_loc in BLOC.
    pose proof (bytes_at_bound _ _ _ _ BODY) as BB. pose proof (zb_length body) as LB. rewrite LB in BB.
    set (n := Z.of_nat (length body)) in *. set (pl := Z.of_nat (length prefix)) in *.
    unfold conv_tail. unfold zlength. fold n. fold pl. cbv zeta.
    p2_ienter.
    zs. rewrite (sextw_small_g p) by lia. zs. replace (BA + n - BA)%Z with n by lia. zs. zs. zs.
    join_cut JOIN1.
    { brf K1; [ | zs ]; set_x11 (Z_to_bv 64 (Z.max p n)) ltac:(f_equal; lia); exact JOIN1. }
    zs; try rewrite (sextw_small_g (Z.max p n)) by lia; fixr; zs; zs; fixr; zs; brf K2;
      [ replace (INT_MAX - pl <? Z.max p n)%Z with true by (symmetry; apply Z.ltb_lt; unfold INT_MAX; lia); p2_ileave;
        apply implAM_unr_l
      | replace (INT_MAX - pl <? Z.max p n)%Z with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia) ].
    all: zs; zs; zs; fixr; zs; zs; zs.
    join_cut JOIN2.
    { brf K3; [ | zs ]; set_x26 (Z_to_bv 64 (Z.max w (pl + Z.max p n))) ltac:(f_equal; lia); exact JOIN2. }
    all: zs; brf K4;
      [ replace (INT_MAX - c <? Z.max w (pl + Z.max p n))%Z with true by (symmetry; apply Z.ltb_lt; unfold INT_MAX;
        lia); p2_ileave; apply implAM_unr_l
      | replace (INT_MAX - c <? Z.max w (pl + Z.max p n))%Z with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia) ].
    all: zs; zs; zs; zs; brf K5.
    all: p2_ileave; apply conv_tail_k_g.
    all: match goal with
         | K : Z.land ?flv 73728 <> 0%Z |- _ =>
             unfold mpad at 1; change (Z.lor LEFT_ADJ ZERO_PAD) with 73728%Z; rewrite (proj2 (Z.eqb_neq _ 0) K); cbn [negb orb]; apply implAM_ret_l;
             stmt (HS_T2 fuel HH) as NX2;
             jumpM (eapply NX2 with (k := k) (i4 := i4) (c := c) (w := w) (wq := Z.max w (pl + Z.max p n)) (pq := Z.max p n) (args := args)
                                     (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
             [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ]
         | K : Z.land ?flv 73728 = 0%Z |- _ =>
             stmt (HS_T1 fuel HH) as NX1;
             jumpM (eapply NX1 with (k := k) (i4 := i4) (c := c) (w := w) (wq := Z.max w (pl + Z.max p n)) (pq := Z.max p n) (args := args)
                                     (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
             [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia | exact K ]
         end.
  Qed.
  End P_tail.
  Section P_prec.


  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.


  Lemma L_PLOOP_g : p2_S_PLOOP.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots
    nla nlt HF LO RG_stk RG_fmt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla;
    @nlt; @HF; @LO; @RG_stk; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 Ft fc m Q pos acc p s3 pfx s2s za pl plp alo ahi j128 _
           FI LOW Hpos Hacc DG G NE HK.
    remember (Z.to_nat (zlength fmt - pos)) as kk eqn:Hkk.
    revert pos acc x13 x14 x15 Hpos Hacc DG G HK Hkk.
    induction kk as [|kk IH]; intros; [unfold zlength in *; exfalso; lia|].
    pose proof FI as FI'. p2_dest_finv FI. unfold p2_lo_cells in LOW.
    pose proof (proj1 (digit_range _) DG) as DGR.
    rewrite (sfx_cons_g fmt pos) in G by zl. rewrite (getint_cons_digit _ _ _ DG) in G.
    destruct (214748364 <? acc) eqn:OV1; [discriminate|]. destruct (INT_MAX - 10 * acc <? znth fmt pos - 48) eqn:OV2; [discriminate|]. cbn [orb] in G.
    apply Z.ltb_ge in OV1. apply Z.ltb_ge in OV2. unfold INT_MAX in OV2.
    assert (Hnx : (pos + 1 < zlength fmt)%Z).
    { destruct (Z.lt_ge_cases (pos + 1) (zlength fmt)) as [|Hge]; [assumption|]. exfalso.
      rewrite sfx_nil_g in G by lia. cbn in G. injection G as _ <-. apply NE. reflexivity. }
    zs. zs. br K.
    zs. try rewrite (swrap32_small (acc * 10)) by lia.
    zs. rewrite Z.add_0_r, (swrap32_small (znth fmt pos + -48)) by lia.
    zs. try rewrite (lxor_imax (acc * 10)) by lia.
    zs. try rewrite (proj2 (Z.ltb_ge (2147483647 - acc * 10) (znth fmt pos + -48))) by lia. cbn [Z.b2z].
    zs. try rewrite (swrap32_small (acc * 10 + (znth fmt pos + -48))) by lia.
    zs. try change (bv_swrap 32 (0 - 0)) with 0%Z.
    zs. try rewrite Z.lor_0_l.
    rd_fmt (pos + 1)%Z. zs. fix_u8 (pos + 1)%Z. zs. zs. zs. zs. brf K2.
    -
      assert (ND : is_digit (znth fmt (pos + 1)) = false).
      { destruct (is_digit (znth fmt (pos + 1))) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG)) in E. lia. }
      rewrite (sfx_cons_g fmt (pos + 1)) in G by zl. rewrite (getint_cons_nondigit _ _ _ ND) in G.
      injection G as Ew Es2.
      zs. zs. zs. zs.
      jump (apply (HK (pos + 1)%Z); [zl | | exact ND | unfold INT_MAX; zl]).
      rewrite (sfx_cons_g fmt (pos + 1)) by zl. symmetry. exact Es2.
    - assert (D2 : is_digit (znth fmt (pos + 1)) = true) by (apply (proj1 (digit_test _ RG)); lia).
      jump (apply (IH (pos + 1)%Z (10 * acc + (znth fmt pos - 48))%Z); [zl | zl | exact D2 | exact G | | zl]).
      intros k3 a1' a3' a4' Hk3 Hs3 Hnd Hp. apply HK; try assumption. zl.
  Qed.

  Lemma L_PREC_g : p2_S_PLOOP -> p2_S_PREC.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots
    nla nlt HF RG_fmt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e;
    @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @HF; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros HPL x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q k2 k3 p xp pfx s2s za pl plp alo ahi j128 _
           FI LOW Hk2 PX HK.
    pose proof FI as FI'. p2_dest_finv FI.
    rd_fmt k2. zs. fix_u8 k2. zs. zs.
    destruct PX as [(N46 & Hp & Hxp & Hk3) | (E46 & Hxp & Hk21 & N42 & G & Hk3)].
    - br K. subst p xp k3. do 6 zs. jump (apply HK; unfold INT_MAX; zbl).
    - br K. rd_fmt (k2 + 1)%Z. zs. fix_u8 (k2 + 1)%Z. zs. zs. br K1.
      subst xp. zsto (s_printf_core + 0x398)%Z.
      pose proof (fmt_rng_g (k2 + 1) ltac:(zl)) as RG3.
      zs. brf K3.
      +
        assert (ND : is_digit (znth fmt (k2 + 1)) = false).
        { destruct (is_digit (znth fmt (k2 + 1))) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG3)) in E. lia. }
        rewrite (sfx_cons_g fmt (k2 + 1)) in G by zl. rewrite (getint_cons_nondigit _ _ _ ND) in G.
        injection G as Ep Es. subst p.
        assert (k3 = k2 + 1)%Z.
        { pose proof (sfx_length_g fmt k3 ltac:(zl)) as L1. pose proof (sfx_length_g fmt (k2 + 1) ltac:(zl)) as L2.
          rewrite (sfx_cons_g fmt (k2 + 1)) in L2 by zl. rewrite Es in L2. lia. }
        subst k3. zs. zs. zs. jump (apply HK; unfold INT_MAX; zbl).
      + assert (D3 : is_digit (znth fmt (k2 + 1)) = true) by (apply (proj1 (digit_test _ RG3)); lia).
        zs. zs.
        stmt HPL as NXL. jump (eapply NXL with (pos := (k2 + 1)%Z) (acc := 0%Z); [exact FI' | exact LOW | zl | zbl |
          exact D3 | exact G | | ]).
        { intros E. pose proof (sfx_length_g fmt k3 ltac:(zl)) as L. rewrite E in L. change (zlength (@nil Z)) with 0%Z
          in L; change (Z.of_nat (length (@nil Z))) with 0%Z in L. zl. }
        intros k3' a1' a3' a4' Hk3' Hs3 Hnd Hp.
        assert (k3' = k3)%Z.
        { pose proof (sfx_length_g fmt k3 ltac:(zl)) as L1. pose proof (sfx_length_g fmt k3' ltac:(zl)) as L2. rewrite
          <- Hs3 in L2. lia. }
        subst k3'. apply HK. lia.
  Qed.
  End P_prec.
  Section P_width.


  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.


  Lemma L_WLOOP_g : p2_S_WLOOP.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots
    nla nlt HF LO RG_stk RG_fmt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla;
    @nlt; @HF; @LO; @RG_stk; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q pos acc w s2 pfx s2s za pl plp alo ahi j128 _
           FI LOW Hpos Hacc DG G NE HK.
    remember (Z.to_nat (zlength fmt - pos)) as kk eqn:Hkk.
    revert pos acc x5 x6 x12 x14 x15 x16 x17 Hpos Hacc DG G HK Hkk.
    induction kk as [|kk IH]; intros; [unfold zlength in *; exfalso; lia|].
    pose proof FI as FI'. p2_dest_finv FI. unfold p2_lo_cells in LOW.
    pose proof (proj1 (digit_range _) DG) as DGR.
    rewrite (sfx_cons_g fmt pos) in G by (unfold zlength in *; lia). rewrite (getint_cons_digit _ _ _ DG) in G.
    destruct (214748364 <? acc) eqn:OV1; [discriminate|]. destruct (INT_MAX - 10 * acc <? znth fmt pos - 48) eqn:OV2; [discriminate|]. cbn [orb] in G.
    apply Z.ltb_ge in OV1. apply Z.ltb_ge in OV2. unfold INT_MAX in OV2.
    assert (Hnx : (pos + 1 < zlength fmt)%Z).
    { destruct (Z.lt_ge_cases (pos + 1) (zlength fmt)) as [|Hge]; [assumption|]. exfalso.
      rewrite sfx_nil_g in G by lia. cbn in G. injection G as _ <-. apply NE. reflexivity. }
    zs. zs. br K.
    zs. zs. try rewrite (swrap32_small (acc * 10)) by lia.
    zs. rewrite Z.add_0_r, (swrap32_small (znth fmt pos + -48)) by lia.
    rd_fmt (pos + 1)%Z. zs. fix_u8 (pos + 1)%Z.
    zs. try rewrite (lxor_imax (acc * 10)) by lia.
    zs. try rewrite (swrap32_small (acc * 10 + (znth fmt pos + -48))) by lia.
    zs. try rewrite (proj2 (Z.ltb_ge (2147483647 - acc * 10) (znth fmt pos + -48))) by lia. cbn [Z.b2z].
    zs. try change (bv_swrap 32 (0 - 0)) with 0%Z.
    zs. zs. zs. try rewrite Z.lor_0_l. zs. zs. brf K2.
    -
      assert (ND : is_digit (znth fmt (pos + 1)) = false).
      { destruct (is_digit (znth fmt (pos + 1))) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG)) in E. lia. }
      rewrite (sfx_cons_g fmt (pos + 1)) in G by (unfold zlength in *; lia). rewrite (getint_cons_nondigit _ _ _ ND) in
        G.
      injection G as Ew Es2.
      zs. br K3.
      jump (apply (HK (pos + 1)%Z); [zl | | exact ND | unfold INT_MAX; zl]).
      rewrite (sfx_cons_g fmt (pos + 1)) by zl. symmetry. exact Es2.
    -
      assert (D2 : is_digit (znth fmt (pos + 1)) = true) by (apply (proj1 (digit_test _ RG)); lia).
      jump (apply (IH (pos + 1)%Z (10 * acc + (znth fmt pos - 48))%Z); [zl | zl | exact D2 | exact G | | zl]).
      intros k2 t0' t1' a1' a3' a4' a5' a6' a7' Hk2 Hs2 Hnd Hw. apply HK; try assumption. zl.
  Qed.

  Lemma L_WIDTH_g : p2_S_WLOOP -> p2_S_WIDTH.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots
    nla nlt HF ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e;
    @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF;
    @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros HWL x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q k1 w s2 pfx s2s za pl plp alo ahi j128 _
           FI LOW Hk1 G NE HK.
    pose proof FI as FI'. p2_dest_finv FI.
    pose proof (fmt_rng_g k1 ltac:(zl)) as RG1.
    zs. zs. zs. zs. brf K.
    -
      assert (ND : is_digit (znth fmt k1) = false).
      { destruct (is_digit (znth fmt k1)) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG1)) in E. lia. }
      rewrite (sfx_cons_g fmt k1) in G by zl. rewrite (getint_cons_nondigit _ _ _ ND) in G. injection G as Ew Es2.
      subst w. jump (apply (HK k1); [zl | | exact ND | unfold INT_MAX; zbl]).
      rewrite (sfx_cons_g fmt k1) by zl. symmetry. exact Es2.
    - assert (DG : is_digit (znth fmt k1) = true) by (apply (proj1 (digit_test _ RG1)); lia).
      zs. zs.
      stmt HWL as NXL. jump (eapply NXL with (pos := k1) (acc := 0%Z); [exact FI' | exact LOW | zl | zbl | exact DG |
        exact G | exact NE | ]).
      intros k2 t0' t1' a1' a3' a4' a5' a6' a7' Hk2 Hs2 Hnd Hw. apply HK; try assumption. zl.
  Qed.
  End P_width.
  Section P_state.


  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store_g m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite
          Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs p2_W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.


  Lemma L_STATE_g : p2_S_STATE.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF
    RG_img RG_fmt states0_bytes ZCP ZOKP ZORD ZRG_s_states. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP;
    @VA; @slots; @HF; @RG_img; @RG_fmt; @RC_stk; @RR_stk; @KH; @LO; @GLO; @SINK; @states0_bytes; @ZCP; @ZOKP; @ZORD;
    @ZRG_s_states]).
    p2_ord.
    intros x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q k3 ty _ FI Hk3 CT HK.
    pose proof FI as FI'. p2_dest_finv FI.
    pose proof (conv_type_range _ _ CT) as TR. pose proof (conv_type_ty _ _ CT) as TY.
    zs. zs. rd_fmt k3. zs. fix_u8 k3. zs. zs. brf K.
    { exfalso. rewrite land_M64_neg in K by lia. lia. }
    clear K. zs. zs. zs. zs. zs. zs.
    pose proof (states0_read_g m _ _ MI CT) as RD2. zs. cbv beta. rewrite (u8_lit_g ty) by lia.
    zs. zs. zs. brf K2. { exfalso. try rewrite land_M64_id in K2 by lia. lia. }
    clear K2. zs. zs. brf K3. { exfalso. try rewrite land_M64_id in K3 by lia. lia. }
    clear K3. zs. brf K4. { exfalso. try rewrite land_M64_id in K4 by lia. lia. }
    clear K4. zs. br K5.
    jump (apply HK).
  Qed.
  End P_state.
End PrintfCore.
End CANSEC3.
End PCore3.

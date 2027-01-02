(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_cvd.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-98, 100-109, 113-119, 121, 128, 131-133, 141-142, 146-148, 150-155, 161-163,
   174-175, 183, 185-202, 206-215, 217, 222, 224-243, 297, 299-306, 308-354, with new proofs at 308-354),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-676, 733-747, 771-772, 1005-1011,
   1087-1093), F_printf_core_cvfp.v (release lines 298-344, with new proofs at 298-344), F_printf_core_cvs.v (release
   lines 297, 299-305, 307-384, with new proofs at 307-384), F_printf_core_cvu.v (release lines 299-310, with new
   proofs at 299-310), F_printf_core_cvx.v (release lines 297-298, 300-359, with new proofs at 300-359),
   F_printf_core_end.v (release lines 297, 299-306, with new proofs at 299-306), F_printf_core_exit.v (release lines
   298-315, with new proofs at 298-315), F_printf_core_exit1.v (release lines 298-315, with new proofs at 298-315),
   F_printf_core_intc.v (release lines 297, 299-325, with new proofs at 299-325), F_printf_core_flags.v (release lines
   298-346, with new proofs at 298-346); the declarations at these lines keep their statements (names with the suffix
   _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the
   new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses and code, the
   callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_cvd, P_cvfp, P_cvs,
   P_cvu, P_cvx, P_end, P_exit, P_exit1, P_intc and P_flags) and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc1.v, sha256
   e6632278f180973c3382e0f231f0c9e979dcaafcb1a1474693eb628a797717c4,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the symbolic walk of printf_core's conversion block, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_conv.v (release lines
   41-48, 52-54, 61-93, 100-101, 104-107, 109, 111, 113-127, 139, 142, 156-157, 160-162, 170-172, 192, 194-226, 231,
   233-252, 306-310, 312-404, with new proofs at 312-404), F_printf_core_common.v (release lines 55-59, 69-70, 570,
   632-633, 648-652, 661-666, 672-676, 714-721, 723-730, 733-747, 771-772, 1087-1093); the declarations at these lines
   keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the lines of new
   proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for each block of
   code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the walk of the
   conversion block (section P_conv), in the lemma jt_okb_le4 and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 19 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc5.v, sha256
   17ab24dfa6b5da8b5a5078f429d3e41f5f09e095b85071cfd3b6a2ed41ab64fb,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk1.v,
   sha256 86192279e8edaafe333f181f9dfbf731a525e475d8762db61d71f991a3441fc2;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk5.v,
   sha256 6deaad69bbf76da6802a66cdf7ff4710565ab2e62cb3c5b71ad0769bd695b2ed. *)
(* 2 modules, each named after the file that it was; other files name them
   SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.<module>. What they hold:
   - the shared walks of printf_core, for any image that holds its code: PrintfCoreWalk1;
   - the shared walk of printf_core's conversion block, up to the five conversions that it branches to, for any image
     that holds its code: PrintfCoreWalk5. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode SysStep
  Arr Image FP Bytes MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SFModel F_fmt_fp_lib
  Stdio_pure RunDraw SoftFloat FmtFp StrFun SFW1_lemmas Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Shadow StepF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore Printf_zfacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require ATypes printf_core_c pop_arg_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymZh KitCore SymTab SymCall SymRet SymAcc SymStore PrintfCoreCode PrintfCoreKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module PrintfCoreWalk1.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import SFModel.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio.
Import F_fmt_fp_lib Stdio_pure.
Import Shadow.
Import AsanW.KitCore.StdioFiles AsanW.KitCore.AProto AsanW.KitCore.MonadF.
Import ATypes.
Import StepF SysStepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymZh.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.SymMonadF.
Import SymTab SymCall SymRet SymAcc SymStore.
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
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Import ZArithSel.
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
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
(** A branch on a closed condition: compute the condition (a closed boolean), then take the branch. *)
Local Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota;
    pcnorm
  end.

Import Arr Image FP.
Import SoftFloat FmtFp.
Import StrFun SFW1_lemmas.
Import Printf_model Printf_mlib.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Printf_zfacts.
Import PrintfCoreCode.
Import PrintfCoreKit.PCore.
Local Ltac Lia.lia ::= lia_tuned.

Module PCore1.
Local Notation PC_DEPTH := printf_core_c.S_PRO.PC_DEPTH.
Local Notation OUT_DEPTH := printf_core_c.S_PRO.OUT_DEPTH.
Local Notation STRNLEN_I_DEPTH := printf_core_c.S_PRO.STRNLEN_I_DEPTH.
Local Notation strnlen_rl := printf_core_c.S_PRO.strnlen_rl.
Section CANSEC3. Context {rc : runConstT}. Context {segs : list Segment}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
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
  Hypothesis ZRG_g___stack_chk_guard : (img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s___stack_chk_guard : (img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s__ZN6__asanL17kSuppressionTypesE :
    (img_lo <= s__ZN6__asanL17kSuppressionTypesE /\ s__ZN6__asanL17kSuppressionTypesE + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s___asan_shadow_memory_dynamic_address :
    (img_lo <= s___asan_shadow_memory_dynamic_address /\ s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s_states : (img_lo <= s_states /\ s_states + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s_xdigits : (img_lo <= s_xdigits /\ s_xdigits + 0x1000 <= img_hi)%Z.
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
  Local Notation inreg := printf_core_c.S_PRO.inreg.
  Local Notation rrng := printf_core_c.S_PRO.rrng.
  Local Notation va_area := (printf_core_c.S_PRO.va_area segs).
  Variable ssp_cells : mem -> word -> Prop.
  Hypothesis ssp_cells_eq : ssp_cells = fun (m : mem) (canary : word) =>
    rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)] /\ rw_cells segs m s___stack_chk_guard [C8
      canary].
  Local Notation implAM := (p2_implAM (segs:=segs) (St:=St)).
  Local Notation implAM_ret := (p2_law_ret (segs:=segs) (St:=St)).
  Local Notation sink_frame_stmt := (printf_core_c.S_PRO.sink_frame_stmt segs).
  Local Notation sink_flags_stmt := (printf_core_c.S_PRO.sink_flags_stmt segs).
  Local Notation topok_stmt := printf_core_c.S_PRO.topok_stmt.
  Local Notation pop_arg_lo := pop_arg_c.pop_arg.pop_arg_lo.
  Local Notation pop_arg_hi := pop_arg_c.pop_arg.pop_arg_hi.
  Local Notation T_PTR := pop_arg_c.pop_arg.T_PTR.
  Local Notation T_INT := pop_arg_c.pop_arg.T_INT.
  Local Notation T_UINT := pop_arg_c.pop_arg.T_UINT.
  Local Notation T_DBL := pop_arg_c.pop_arg.T_DBL.
  Variable ashenv : mem -> Prop.
  Variable arg_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> word -> parg -> Prop.
  Variable args_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> list word -> list parg -> Prop.
  Variable fpcall_stmt : Z -> Z -> Z -> region -> (mem -> St -> Prop) -> (Z -> Prop) ->
    (Z -> Z -> Z -> Z -> Z -> M St Z) -> Z * Z * Z * Z * Z -> Prop.
  Variable ctx_all : unit.
  Hypothesis implAM_bind : forall {A B} RNG (m : Monad.M St A) (f : A -> Monad.M St B) s Q1 Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Hypothesis implAM_mono : forall {A} RNG (m : Monad.M St A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Hypothesis implAM_unr_l : forall {A B} RNG (k : A -> Monad.M St B) s Q ms, implAM RNG (mbind munr k) s Q ms.
  Hypothesis implAM_assoc : forall {A B C} RNG (a : Monad.M St A) (b : A -> Monad.M St B) (k : B -> Monad.M St C) s Q
    ms,
    implAM RNG (mbind a (fun x => mbind (b x) k)) s Q ms -> implAM RNG (mbind (mbind a b) k) s Q ms.
  Hypothesis implAM_ret_l : forall {A B} RNG (v : A) (k : A -> Monad.M St B) s Q ms,
    implAM RNG (k v) s Q ms -> implAM RNG (mbind (mret v) k) s Q ms.
  Hypothesis implAM_from_evt : forall {A} RNG (c : Monad.M St A) s Q ms,
    evtF segs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Hypothesis inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
  Hypothesis strnlen_rl_cstr : forall n (str slack : list byte), ~ In (Z_to_bv 8 0) str -> 0 <= n ->
    strnlen_rl n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str) + 1) n.
  Hypothesis rclean_shclean : forall m r,
    rclean m r -> p2_shclean (segs:=segs) (St:=St) m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
  Hypothesis implAM_teq : forall {A} RNG (c c' : Monad.M St A) s Q ms,
    (forall s0, teq (c s0) (c' s0)) -> implAM RNG c s Q ms -> implAM RNG c' s Q ms.
  Hypothesis mteq_sym : forall {A} (c c' : Monad.M St A), (forall s, teq (c s) (c' s)) -> forall s, teq (c' s) (c s).
  Hypothesis mteq_trans : forall {A} (c1 c2 c3 : Monad.M St A),
    (forall s, teq (c1 s) (c2 s)) -> (forall s, teq (c2 s) (c3 s)) -> forall s, teq (c1 s) (c3 s).
  Hypothesis mteq_assoc : forall {A B C} (a : Monad.M St A) (b : A -> Monad.M St B) (k : B -> Monad.M St C),
    forall s, teq (mbind (mbind a b) k s) (mbind a (fun x => mbind (b x) k) s).
  Hypothesis mteq_cong : forall {A B} (a : Monad.M St A) (f g : A -> Monad.M St B),
    (forall x s, teq (f x s) (g x s)) -> forall s, teq (mbind a f s) (mbind a g s).
  Hypothesis mteq_ret_l : forall {A B} (v : A) (k : A -> Monad.M St B), forall s, teq (mbind (mret v) k s) (k v s).
  Local Ltac p2_ienter := p2_ienter_of implAM_from_evt.
  Local Ltac p2_ileave := lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end;
    idtac.
  Local Ltac p2_massocF :=
    repeat match goal with
    | |- p2_implAM _ (mbind ?m _) _ _ _ =>
        lazymatch m with mbind _ _ => apply implAM_assoc | mret _ => apply implAM_ret_l end
    end.
  Local Ltac p2_ssp_split :=
    repeat match goal with H : ssp_cells _ _ |- _ => rewrite ssp_cells_eq in H; destruct H as [? ?] end.
  Local Ltac p2_ord := p2_ord_of ZORD.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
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
  Local Notation p2_Fokd := (PrintfCoreKit.PCore.p2_Fokd).
  Local Notation p2_Fok := (PrintfCoreKit.PCore.p2_Fok F).
  Local Notation Fok_trans_g := (PrintfCoreKit.PCore.Fok_trans_g F).
  Local Notation p2_POST := (PrintfCoreKit.PCore.p2_POST (segs:=segs) (St:=St) ssp_cells Fp B BS SINK ra q gp tp s0e s1e
    s2e s3e
    s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation p2_hi_cells := (PrintfCoreKit.PCore.p2_hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    canary).
  Local Notation p2_lo_cells := (PrintfCoreKit.PCore.p2_lo_cells s___stack_chk_guard AP nla nlt).
  Local Notation p2_finv := (PrintfCoreKit.PCore.p2_finv (segs:=segs) g___stack_chk_guard s___stack_chk_guard Fp B BS ra
    q s0e
    s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Ltac hush := idtac.
  Local Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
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
  Local Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Local Ltac p2_mk_finv := unfold p2_finv, p2_W, p2_hi_cells, printf_core_c.S_PRO.va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Local Notation u8_lit_g := (PrintfCoreKit.PCore.u8_lit_g).
  Local Notation fmt_rng_g := (PrintfCoreKit.PCore.fmt_rng_g fmt HF).
  Local Ltac fix_u8 i := cbv beta; rewrite (u8_lit_g (znth fmt i)) by (apply fmt_rng_g; unfold zlength in *; lia).
  Local Ltac rd_fmt idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read_g m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng_g idx ltac:(unfold zlength in *; lia)) as RG;
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Hypothesis states0_bytes : forall m, mem_inv segs m -> bytes_at segs m s_states (zb STATES0).
  Local Notation p2_PFXSTR := (PrintfCoreKit.PCore.p2_PFXSTR).
  Hypothesis pfx_bytes : forall m, mem_inv segs m -> bytes_at segs m d_1440 (zb p2_PFXSTR).
  Local Notation pfx_sub_g := (PrintfCoreKit.PCore.pfx_sub_g (segs:=segs) d_1440 pfx_bytes).
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
  Local Notation nzmask_eq_g := (PrintfCoreKit.PCore.nzmask_eq_g).
  Local Notation land_bound'_g := (PrintfCoreKit.PCore.land_bound'_g).
  Local Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Local Notation implAM_eq_ms_g := (PrintfCoreKit.PCore.implAM_eq_ms_g (segs:=segs) (St:=St) RNG).
  Local Tactic Notation "jumpM" tactic3(tac) :=
    try (p2_ienter; ret_norm); (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms_g; [ | tac ]; [ mseq | .. ].
  Local Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in
    change T' in NX.
  Local Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red
    in T in change T' in NX.
  Local Notation sink_store_g := (PrintfCoreKit.PCore.sink_store_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call_g := (PrintfCoreKit.PCore.sink_call_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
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
  Local Ltac transport_after_call segs m m' MU WM ::=
    let p2_W := lazymatch type of MU with munch ?p2_W _ _ => p2_W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs p2_W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs p2_W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs p2_W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs p2_W m m' loq hiq) in H; [ | exact MU | exact WM | cbn
          [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken p2_W Wq m m'); [ unfold sub_fp; cbn
          [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
  Hypothesis pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells segs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells segs m (q + -544 + 112) [C8 x; C8 y] ->
    stk segs m lo (q + -544) ->
    mem_inv segs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL)%Z ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ rw_cells segs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells segs m' (q + -544 + 112) [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
                 /\ p2_Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_pop_arg) fc None m (seg_rom segs)).
  Hypothesis strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte) (r : region),
    stk segs m lo (q + -544) ->
    bytes_at segs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv segs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    munch p2_W m0 m -> wmono segs m0 m ->
    rclean m0 r -> inreg r P (strnlen_rl n buf) -> (strnlen_rl n buf <= 2^40)%Z ->
    rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(lo, q + -544)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ bytes_at segs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s___interceptor_trampoline_strnlen) fc None m (seg_rom segs)).
  Local Notation zb_nonul_g := (PrintfCoreKit.PCore.zb_nonul_g).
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
  Local Notation p2_fp_postq := (PrintfCoreKit.PCore.p2_fp_postq (segs:=segs) (St:=St) ssp_cells Fp B BS SINK q gp tp lo
    canary).
  Hypothesis fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk segs m lo (q + -544) -> ssp_cells m canary -> mem_inv segs m -> frm0 fc ->
    munch p2_W m0 m -> wmono segs m0 m ->
    implAM RNG (OUTFP y w p fl t) st (p2_fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_fmt_fp) fc None m (seg_rom segs)).
  Local Notation conv_type_dbl_g := (PrintfCoreKit.PCore.conv_type_dbl_g).
  Local Notation p2_S_EXIT := (PrintfCoreKit.PCore.p2_S_EXIT (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_FLAGS := (PrintfCoreKit.PCore.p2_S_FLAGS (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_S_END := (PrintfCoreKit.PCore.p2_S_END (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_body_loc := (PrintfCoreKit.PCore.p2_body_loc Fp B BS q lo).
  Local Notation p2_S_TAIL := (PrintfCoreKit.PCore.p2_S_TAIL (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_tregs := (PrintfCoreKit.PCore.p2_tregs Fp q gp tp A).
  Local Notation p2_S_INTC2 := (PrintfCoreKit.PCore.p2_S_INTC2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_INTC := (PrintfCoreKit.PCore.p2_S_INTC (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_FMTU := (PrintfCoreKit.PCore.p2_S_FMTU (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_D := (PrintfCoreKit.PCore.p2_S_CV_D (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_U := (PrintfCoreKit.PCore.p2_S_CV_U (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_XLOOP := (PrintfCoreKit.PCore.p2_S_XLOOP (segs:=segs) s_printf_core ctx_all RNG q gp tp).
  Local Notation p2_S_CV_X := (PrintfCoreKit.PCore.p2_S_CV_X (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_S := (PrintfCoreKit.PCore.p2_S_CV_S (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_FP := (PrintfCoreKit.PCore.p2_S_CV_FP (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_POST1 := (PrintfCoreKit.PCore.p2_POST1 (segs:=segs) ssp_cells ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e
    s9e s10e s11e F fc0 m0 lo canary).
  Local Notation p2_S_EXIT1 := (PrintfCoreKit.PCore.p2_S_EXIT1 (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0
    m0 lo canary A fmt AP VA slots nla nlt).
  Section P_cvd.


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

  Hypothesis HS_FMTU : p2_S_FMTU.

  Lemma fl_shl52_g : forall fl, (0 <= fl < 131072)%Z ->
    (Z.land (Z.shiftl fl 52) 18446744073709551615 < 9223372036854775808 <-> Z.land fl 2048 = 0)%Z.
  Proof using . ltac2:(PinC.pin_clear [@lo; @rstk; @RC_stk; @RR_stk; @m0; @RNG; @KH; @RG_img; @LO; @GLO; @fmt; @slots;
    @A; @SINK; @rfmt; @q; @AP]).
    clear. intros fl Hfl. rewrite Z.shiftl_mul_pow2 by zbl.
    change 2048%Z with (2^11)%Z. rewrite zb_land_pow2 by zbl.
    change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by zbl.
    split; intros H; Z.div_mod_to_equations; nia.
  Qed.

  Lemma L_CV_D_g : p2_S_CV_D.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_FMTU implAM_from_evt pfx_bytes
    ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_FMTU; @RC_stk; @RR_stk; @KH;
      @RG_img; @implAM_from_evt; @pfx_bytes; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp i pfx s2s za pl plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi4 Hfl Hw Hc XP Hi.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    stmt (HS_FMTU fuel HH) as NX.
    pose proof (Z.mod_pos_bound i (2^64) ltac:(zbl)) as RA.
    set (argi := (i mod 2^64)%Z) in *.
    unfold INTMAX_MAX, MARK_POS, PAD_POS.
    p2_ienter.
    zs. zs. brf K1.
    -
      zs. zs. zs. zs. zs. zs. zs. zs.
      replace (Z_to_bv 64 (0 - argi)) with (Z_to_bv 64 ((- argi) mod 2 ^ 64)) in * by (apply Z_to_bv_eqm; rewrite
        Z.mod_mod by zbl; f_equal; lia).
      replace (9223372036854775807 <? argi)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      pose proof (Z.mod_pos_bound (- argi) (2^64) ltac:(zbl)) as RBm.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x :=
        ((- argi) mod 2 ^ 64)%Z) (prefix := [45%Z]) (PFXA := d_1440%Z));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK
        | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 1 MIq ltac:(zbl))) | repeat constructor;
          zbl | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
    - replace (9223372036854775807 <? argi)%Z with false by (symmetry; apply Z.ltb_ge; lia).
      zs. zs. zs. zs. zs. brf K2.
      +
        assert (HM : Z.land fl 2048 <> 0%Z) by (intros E; apply (proj2 (fl_shl52_g fl Hfl)) in E; lia).
        replace (Z.land fl 2048 =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact HM). cbn [negb].
        zs. zs. zs.
        jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x :=
          argi) (prefix := [43%Z]) (PFXA := (d_1440 + 0x1)%Z));
          [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
            FRM | exact FOK
          | intros mq MIq; exact (pfx_sub_g mq 1 1 MIq ltac:(zbl)) | repeat constructor; zbl | lia | zl | zl | lia | zl
            | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
      + assert (HM : Z.land fl 2048 = 0%Z) by (apply (proj1 (fl_shl52_g fl Hfl)); lia).
        replace (Z.land fl 2048 =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact HM). cbn [negb].
        zs. zs. zs. zs. zs.
        pose proof (land_bound'_g fl 1 ltac:(lia) ltac:(zbl)) as B1.
        assert (C1 : (Z.land fl 1 = 0 \/ Z.land fl 1 = 1)%Z).
        { pose proof (Z.land_ones fl 1 ltac:(zbl)) as E. change (Z.ones 1) with 1%Z in E. change (2^1)%Z with 2%Z in E.
          rewrite E.
          pose proof (Z.mod_pos_bound fl 2 ltac:(zbl)). lia. }
        destruct C1 as [E1 | E1]; rewrite E1 in *.
        *
          cbn [Z.eqb negb Z.mul Z.add]. rewrite Z.shiftl_0_l, (Z.add_0_r d_1440).
          jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x
            := argi) (prefix := []) (PFXA := d_1440%Z));
            [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC |
              exact FRM | exact FOK
            | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 0 MIq ltac:(zbl))) | apply Forall_nil
              | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
        *
          cbn [Z.eqb negb Z.mul Z.add].
          jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x
            := argi) (prefix := [32%Z]) (PFXA := (d_1440 + 0x2)%Z));
            [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC |
              exact FRM | exact FOK
            | intros mq MIq; exact (pfx_sub_g mq 2 1 MIq ltac:(zbl)) | repeat constructor; zbl | lia | zl | zl | lia |
              zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
  Qed.
  End P_cvd.
  Section P_cvfp.


  Local Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Local Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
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


  Lemma L_CV_FP_g : p2_S_CV_FP.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0
    lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA RG_stk fp_callq implAM_assoc implAM_bind
    implAM_from_evt implAM_ret_l implAM_unr_l ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZORD. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT;
    @OUTFP; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0;
    @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @RC_stk;
    @RR_stk; @fp_callq; @implAM_assoc; @implAM_bind; @implAM_from_evt; @implAM_ret_l; @implAM_unr_l; @ssp_cells_eq;
    @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZORD]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp y t pfx s2s za pl plp j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Hfl Hw Hc XP Hy CT.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (conv_type_dbl_g t CT) as [Ht Hta].
    pose proof (lo64_range y) as RL. pose proof (hi64_range y) as RH.
    p2_ienter.
    assert (XF : (xp && (p <? 0))%bool = false).
    { destruct XP as [[-> ->] | [-> Hp]]; [reflexivity|]. cbn [andb]. apply Z.ltb_ge. lia. }
    rewrite XF.
    destruct XP as [[-> ->] | [-> Hp]]; cbn [Z.b2z];
      [ zs; zs; rewrite Z.land_0_l; zs; if_lit
      | zs; zs;
        replace (Z.lxor p 9223372036854775808 <? 9223372036854775808)%Z with false
          by (symmetry; apply Z.ltb_ge; change 9223372036854775808%Z with (2^63)%Z; rewrite zb_lxor_sign by lia; rewrite Z.mod_small by lia; lia);
        cbn [Z.b2z Z.land]; zs; if_lit ].
    all: destruct (Z.ltb_spec0 1 w) as [W1|W1]; [cbn [orb]; p2_ileave; apply implAM_unr_l|].
    all: match goal with |- context [if (?a || ?b)%bool then munr else _] =>
           destruct b eqn:P20; [p2_ileave; apply implAM_unr_l | cbn [orb]] end.
    all: match goal with P20 : (?a <=? ?pp)%Z = false |- _ => apply Z.leb_gt in P20 end.
    all: zs; zs; zs; zs; zs; zs; zs; zs.
    all: p2_ileave; p2_massocF; eapply implAM_bind;
      [ eapply fp_callq;
        [ exact FPC1 | exact HS | rewrite !unsigned_lit by lia; symmetry; apply lo64_hi64; lia | rewrite unsigned_lit by
          zbl; zbl | lia | zbl | lia | lia | exact Hta
        | exact ST | rewrite ssp_cells_eq; split; [exact SSP1 | exact SSP2] | exact MI | exact FRM | hypMU | hypWM ]
      | cbv beta ].
    all: intros r st'; lazymatch goal with |- context [p2_fp_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => (post_call segs
      mm; p2_ssp_split) end.
    all: try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end).
    all: match goal with H : p2_Fokd ?F1 ?F2, G : p2_Fok ?F1 |- _ => pose proof (Fok_trans_g _ _ G H) as FOK2 end.
    all: unfold INT_MAX in *.
    all: destruct (Z.lt_ge_cases r 0) as [RN|RP];
      [ replace ((r <? 0) || (2147483647 - c <? r))%bool with true by (symmetry; apply orb_true_iff; left; apply Z.ltb_lt; exact RN); apply implAM_unr_l | ].
    all: destruct (Z.lt_ge_cases 2147483647 r) as [RBg|RS];
      [ replace ((r <? 0) || (2147483647 - c <? r))%bool with true by (symmetry; apply orb_true_iff; right; apply Z.ltb_lt; lia); apply implAM_unr_l | ].
    all: replace (r <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia); cbn [orb].
    all: destruct (Z.ltb_spec0 (2147483647 - c) r) as [OV|OV]; [apply implAM_unr_l|].
    all: apply implAM_ret_l.
    all: p2_ienter;
         try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
    all: zs; zs; brf KR; [ | exfalso; try rewrite unsigned_lit in KR by lia; try rewrite land_M64_id in KR by lia; lia ].
    all: stmt HH as NXH.
    all: jumpM (eapply NXH with (i := i4) (cnt := c) (l := r) (k := k));
        [ p2_mk_finv | unfold p2_lo_cells; hyp | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC
        | assumption | exact FOK2 | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_cvfp.
  Section P_cvs.
  Local Ltac StoreFast.tlia ::= tlia_body.


  Local Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Local Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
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

  Hypothesis HS_TAIL : p2_S_TAIL.

  Local Ltac join_cut J := let G := fresh "GJ" in evar (G : Prop); cut G; [ subst G; intro J | subst G ].
  Local Ltac set_x11 v tac :=
    lazymatch goal with
    |- evtF ?sg ?RNG ?Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x3) (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?o) (TNode TEmpty (Some ?x27) TEmpty))) (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5) (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4) (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2) (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6) (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))) ?F ?pc ?fc ?rv ?m ?ro) =>
        apply (evtF_eq sg RNG Q _ (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some x15) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some v) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some x13) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x16) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some x12) (TNode TEmpty (Some x28) TEmpty))) (Some x2) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some x10) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) F pc fc rv m ro));
        [ first [ reflexivity | let E := fresh "E" in assert (E : o = v) by tac; rewrite E; reflexivity ] | ]
    end.

  Lemma L_CV_S_g : p2_S_CV_S.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk HS_TAIL implAM_from_evt
    implAM_unr_l inreg_sub pfx_bytes strnlen_callq strnlen_rl_cstr ZCP ZOKP ZRG_g___stack_chk_guard
    ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e;
    @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA;
    @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @RG_stk; @HS_TAIL; @RC_stk; @RR_stk; @implAM_from_evt; @implAM_unr_l; @inreg_sub;
    @pfx_bytes; @strnlen_callq; @strnlen_rl_cstr; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p fl10 xp P s slack pfx s2s za pl plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi4 Hfl Hw Hc XP STR SRNG SPAD P0 SD1 SD2 SD3 SD5 RGS REGS E10.
    destruct REGS as (rs & RCS & IRS & RRS).
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (bytes_at_bound _ _ _ _ STR) as SB. rewrite length_app, zb_length in SB. cbn [length] in SB.
    assert (LSB : Z.of_nat (length (zb s ++ Z_to_bv 8 0 :: slack)) = (Z.of_nat (length s) + 1 + Z.of_nat (length slack))%Z)
      by (rewrite length_app, zb_length; cbn [length]; lia).
    pose proof (zb_nonul_g s SRNG) as NONUL. pose proof (zb_length s) as LZS.
    pose proof (land_bound'_g fl 18446744073709486079 ltac:(lia) ltac:(zbl)) as FLB. rewrite (nzmask_eq_g fl) in FLB by
      lia.
    assert (BRNG : forall n, Forall (fun c0 => 0 <= c0 < 256)%Z (firstn n s)).
    { intros n. rewrite <- (skipn_O s). apply Forall_sub. eapply Forall_impl; [|exact SRNG]. cbv beta. intros. lia. }
    stmt (HS_TAIL fuel HH) as NX.
    set (len := Z.of_nat (length s)) in *.
    unfold ZERO_PAD.
    p2_ienter.
    zs. zs. brf K0; [|exfalso; lia].
    destruct XP as [[-> ->] | [-> Hp]].
    -
      cbn [Z.b2z]. change ((-1) <? 0)%Z with true. cbn [andb].
      destruct (Z.leb_spec0 2147483647 len) as [BIG|SMALL]; [p2_ileave; apply implAM_unr_l|].
      rewrite ?ift, ?iff.
      zs. zs. if_lit. zs. zs. zs.
      callx (eapply strnlen_callq with (buf := zb s ++ Z_to_bv 8 0 :: slack) (n := 2147483647%Z) (r := rs);
        [ exact ST | exact STR | apply memchr_ok_cstr; [exact NONUL | rewrite zb_length; unfold zlength in *; lia] | exact MI
        | rewrite length_app, zb_length; cbn [length]; unfold zlength in *; lia | lia | zbl
        | hypMU | hypWM | exact RCS
        | rewrite (strnlen_rl_cstr _ (zb s) slack NONUL) by zbl; rewrite zb_length; eapply inreg_sub; [exact IRS | lia |
          unfold zlength in *; lia]
        | rewrite (strnlen_rl_cstr _ (zb s) slack NONUL) by zbl; rewrite zb_length; unfold zlength in *; lia
        | rewrite length_app, zb_length; cbn [length]; eapply rng_sub'; [exact RGS | unfold zlength in *; lia] | exact RRS ]).
      rewrite (strnlen_res_cstr 0) by exact NONUL. rewrite zb_length. fold len. replace (Z.min len 2147483647) with len by lia.
      match goal with H : bytes_at _ ?mm P _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into STR1 end.
      zs. zs. if_lit.
      assert (NTH : nth_error (zb s ++ Z_to_bv 8 0 :: slack) (Z.to_nat len) = Some (Z_to_bv 8 0)).
      { rewrite nth_error_app2 by (rewrite zb_length; lia). rewrite zb_length. replace (Z.to_nat len - length s)%nat with 0%nat by lia. reflexivity. }
      pose proof (u8ro_read segs _ P (zb s ++ Z_to_bv 8 0 :: slack) len (Z_to_bv 8 0) _ STR1 NTH ltac:(lia) eq_refl) as
        RD.
      zs. cbv beta. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z. zs. if_lit. zs. zs. zs. zs. zs. zs. zs.
      match goal with H : bytes_at _ ?mm P _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into STR2 end.
      lazymatch type of STR2 with bytes_at _ ?mm _ _ => assert (SUB : bytes_at segs mm P (zb s)) end.
      { pose proof STR2 as STR3. apply bytes_at_app in STR3. exact (proj1 STR3). }
      rewrite (@firstn_all2 Z (Z.to_nat len) s) by (unfold len; lia).
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := Z.land fl (Z.lnot 65536)) (w := w) (p :=
        len) (prefix := []) (body := s) (BA := P) (PFXA := d_1440%Z));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact
          FOK
        | exact SUB | eapply Forall_impl; [|exact SRNG]; cbv beta; intros; lia
        | unfold p2_body_loc; zl | zl | unfold INT_MAX; zl
        | exists rs; split; [exact RCS | split; [eapply inreg_sub; [exact IRS | lia | unfold zlength in *; lia] | exact RRS]]
        | eapply rng_sub'; [exact RGS | unfold zlength in *; lia]
        | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 0 MIq ltac:(zbl))) | apply Forall_nil |
          lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | unfold INT_MAX; lia ].
      match goal with H : SINK ?mm _ |- SINK ?mm _ => exact H end.
    -
      replace (p <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb Z.b2z]. rewrite ?ift, ?iff.
      zs. zs.
      join_cut JOIN1.
      { brf K1; [ | zs ]; set_x11 (Z_to_bv 64 p) ltac:(f_equal; lia); exact JOIN1. }
      all: zs; zs.
      all: callx (eapply strnlen_callq with (buf := zb s ++ Z_to_bv 8 0 :: slack) (r := rs);
        [ exact ST | exact STR | apply memchr_ok_cstr; [exact NONUL | rewrite zb_length; unfold zlength in *; lia] | exact MI
        | rewrite length_app, zb_length; cbn [length]; unfold zlength in *; lia | lia | lia
        | hypMU | hypWM | exact RCS
        | rewrite (strnlen_rl_cstr _ (zb s) slack NONUL) by lia; rewrite zb_length; eapply inreg_sub; [exact IRS | lia | unfold zlength in *; lia]
        | rewrite (strnlen_rl_cstr _ (zb s) slack NONUL) by lia; rewrite zb_length; unfold zlength in *; lia
        | rewrite length_app, zb_length; cbn [length]; eapply rng_sub'; [exact RGS | unfold zlength in *; lia] | exact RRS ]).
      all: rewrite (strnlen_res_cstr 0) by exact NONUL; rewrite zb_length; fold len.
      all: zs; zs; br K2; zs; zs; zs; zs; zs; zs; zs.
      all: match goal with H : bytes_at _ ?mm ?PP (zb _ ++ _) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into STR2 end.
      all: lazymatch type of STR2 with bytes_at _ ?mm _ _ => assert (SUB : bytes_at segs mm P (zb (firstn (Z.to_nat
        (Z.min len p)) s)))
        by (pose proof STR2 as STR3; rewrite <- (firstn_skipn (Z.to_nat (Z.min len p)) s) in STR3; rewrite zb_app, <- app_assoc in STR3; apply bytes_at_app in STR3; exact (proj1 STR3)) end.
      all: assert (LF : zlength (firstn (Z.to_nat (Z.min len p)) s) = Z.min len p) by (unfold zlength; rewrite length_firstn; lia).
      all: jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := Z.land fl (Z.lnot 65536)) (w := w)
        (p := Z.min len p) (prefix := []) (body := firstn (Z.to_nat (Z.min len p)) s) (BA := P) (PFXA := d_1440%Z));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact
          FOK
        | exact SUB | apply BRNG
        | unfold p2_body_loc; rewrite LF; lia | rewrite LF; lia | rewrite LF; unfold INT_MAX; lia
        | exists rs; split; [exact RCS | split; [rewrite LF; eapply inreg_sub; [exact IRS | lia | unfold zlength in *; lia] | exact RRS]]
        | rewrite LF; eapply rng_sub'; [exact RGS | unfold zlength in *; lia]
        | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 0 MIq ltac:(zbl))) | apply Forall_nil |
          lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | unfold INT_MAX; lia ].
      all: match goal with H : SINK ?mm _ |- SINK ?mm _ => exact H end.
  Qed.
  End P_cvs.
  Section P_cvu.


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

  Hypothesis HS_FMTU : p2_S_FMTU.

  Lemma L_CV_U_g : p2_S_CV_U.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_FMTU implAM_from_evt pfx_bytes
    ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_FMTU; @RC_stk; @RR_stk; @KH;
      @RG_img; @implAM_from_evt; @pfx_bytes; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp u pfx s2s za pl plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi4 Hfl Hw Hc XP Hu.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    stmt (HS_FMTU fuel HH) as NX.
    p2_ienter.
    zs. zs. zs. zs. zs. zs.
    jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x := u)
      (prefix := []) (PFXA := d_1440%Z));
      [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact FRM
        | exact FOK
      | intros m' MI'; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g m' 0 0 MI' ltac:(zbl))) | apply Forall_nil | lia
        | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
  Qed.
  End P_cvu.
  Section P_cvx.
  Local Ltac StoreFast.tlia ::= tlia_body.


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

  Hypothesis HS_INTC : p2_S_INTC.
  Hypothesis HS_XLOOP : p2_S_XLOOP.

  Lemma L_CV_X_g : p2_S_CV_X.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_INTC HS_XLOOP implAM_from_evt
    pfx_bytes ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD
    ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_INTC; @HS_XLOOP; @RC_stk;
      @RR_stk; @KH; @RG_img; @implAM_from_evt; @pfx_bytes; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
      @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp u t pfx s2s za pl plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi4 Hfl Hw Hc XP Hu Ht.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (rw_CB_length_g _ _ _ _ DIG) as LDS.
    stmt (HS_INTC fuel HH) as NX.
    unfold ALT_FORM.
    assert (Hl : (Z.land t 32 = 0 \/ Z.land t 32 = 32)%Z) by (destruct Ht as [-> | ->]; [right | left]; reflexivity).
    pose proof (hex_digits_length (Z.land t 32) u) as LH.
    assert (HRNG : Forall (fun c0 => 0 <= c0 < 256)%Z (hex_digits (Z.land t 32) u)).
    { eapply Forall_impl; [|apply hex_digits_range; exact Hl]. cbv beta. intros. lia. }
    p2_ienter.
    zs. zs. zs. zs. brf K0.
    -
      replace (u =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact K0). cbn [negb andb].
      zs. zs. zs. zs.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi :=
        u) (prefix := []) (BA := (q + -368)%Z) (PFXA := d_1440%Z));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK
        | rewrite K0, hex_digits_0; apply bytes_at_nil_g; lia | exact HRNG | rewrite K0, hex_digits_0; zl | zl
        | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 0 MIq ltac:(zbl))) | apply Forall_nil |
          lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | zbl ].
    - replace (u =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact K0). cbn [negb andb].
      zs. zs.
      replace (Z.land t 32) with (Z.land t 32) by reflexivity.
      stmt HS_XLOOP as NL.
      callx (eapply NL with (l := Z.land t 32) (x := u) (j := 24%Z) (ds := digs);
             [ exact MI | exact DIG | lia | exact Hl | unfold zlength; lia | f_equal; lia ]).
      destruct_ands POST. cbv zeta in *.
      match goal with H : rw_cells _ _ (q + -392)%Z [CB 24 ?l] |- _ =>
        rewrite (skipn_all2 digs) in H by (rewrite LDS; zbl); rewrite app_nil_r in H; rename H into DIG' end.
      pose proof (proj2 (proj1 DIG')) as BODY. cbn [cells_bytes cbytes app] in BODY. rewrite app_nil_r in BODY.
      apply bytes_at_app in BODY. destruct BODY as [_ BODY]. rewrite length_firstn, LDS in BODY.
      replace (Z.of_nat (Nat.min (Z.to_nat (24 - zlength (hex_digits (Z.land t 32) u))) 24)) with (24 - zlength (hex_digits (Z.land t 32) u))%Z in BODY by (unfold zlength in *; lia).
      zs. zs. brf K1.
      +
        replace (Z.land fl 8 =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact K1). cbn [negb andb].
        zs. zs. zs. zs. zs. zs. zs. zs.
        destruct Ht as [-> | ->]; cbn [Z.eqb Pos.eqb].
        * jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [48; 120]%Z)
                                 (BA := (q + -392 + (24 - zlength (hex_digits (Z.land 120 32) u)))%Z) (PFXA := (d_1440 +
                                   0x7)%Z));
            [ p2_mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM |
              exact FOK
            | exact BODY | exact HRNG | unfold zlength in *; lia | zl
            | intros mq MIq; exact (pfx_sub_g mq 7 2 MIq ltac:(zbl)) | repeat constructor; zbl | lia | zl | zl | lia |
              zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
          match goal with H : SINK _ _ |- _ => exact H end.
        * jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [48; 88]%Z)
                                 (BA := (q + -392 + (24 - zlength (hex_digits (Z.land 88 32) u)))%Z) (PFXA := (d_1440 +
                                   0x5)%Z));
            [ p2_mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM |
              exact FOK
            | exact BODY | exact HRNG | unfold zlength in *; lia | zl
            | intros mq MIq; exact (pfx_sub_g mq 5 2 MIq ltac:(zbl)) | repeat constructor; zbl | lia | zl | zl | lia |
              zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
          match goal with H : SINK _ _ |- _ => exact H end.
      +
        replace (Z.land fl 8 =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact K1). cbn [negb andb].
        zs. zs. zs.
        jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := u) (prefix := [])
                               (BA := (q + -392 + (24 - zlength (hex_digits (Z.land t 32) u)))%Z) (PFXA := d_1440%Z));
          [ p2_mk_finv | exact LOW | exact DIG' | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM |
            exact FOK
          | exact BODY | exact HRNG | unfold zlength in *; lia | zl
          | intros mq MIq; (rewrite <- (Z.add_0_r d_1440); exact (pfx_sub_g mq 0 0 MIq ltac:(zbl))) | apply Forall_nil |
            lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
        match goal with H : SINK _ _ |- _ => exact H end.
  Qed.
  End P_cvx.
  Section P_end.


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

  Hypothesis HS_EXIT : p2_S_EXIT.

  Lemma L_END_g : p2_S_END.
  Proof using St Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP
    VA slots nla nlt LO GLO SEP_F HAP VAHI HS_EXIT ZCP ZOKP
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @SINK; @RNG; @ra;
    @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @SEP_F; @HAP; @VAHI; @HS_EXIT; @RC_stk; @RR_stk; @KH; @RG_img; @ZCP;
    @ZOKP; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m st r pfx s2s za pl plp l10n alo ahi j128 digs pad apv _
           FI LOW DIG PAD HS APC FRM FOK Hr.
    pose proof FI as FI'. p2_dest_finv FI.
    zs. br K.
    stmt HS_EXIT as NX. jump (eapply NX; [exact FI' | exact LOW | exact DIG | exact PAD | exact HS | exact APC | exact FRM | exact FOK | exact Hr]).
  Qed.
  End P_end.
  Section P_exit.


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


  Lemma L_EXIT_g : p2_S_EXIT.
  Proof using St Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP
    VA slots nla nlt LO RG_stk RG_img ssp_cells_eq ZCP ZOKP ZRG_s___stack_chk_guard ZORD. ltac2:(PinC.pin_clear [@St;
    @Fp; @B; @BS; @SINK; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e;
    @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH;
    @GLO; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_s___stack_chk_guard; @ZORD]).
    p2_ord.
    intros x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           Ft fc m st r pfx s2s za pl plp l10n alo ahi j128 digs pad apv _ FI LOW DIG PAD HS APC FRM FOK Hr.
    p2_dest_finv FI. unfold p2_lo_cells in LOW.
    zstep. zstep. zstep. zstep. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 14 zstep.
    zstep. zstep.
    release_frame LOW ST (q + -392)%Z.
    release_frame DIG ST (q + -368)%Z.
    release_frame PAD ST (q + -112)%Z.
    release_frame FRhi ST q.
    apply evtF_done. unfold p2_POST.
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FRM|]. split; [exact FOK|].
    split; [exact ST|]. split; [exact HS|]. split; [rewrite ssp_cells_eq; split; [exact SSP1 | exact SSP2]|]. split;
      [exact APC|]. exact Hr.
  Qed.
  End P_exit.
  Section P_exit1.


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


  Lemma L_EXIT1_g : p2_S_EXIT1.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA
    slots nla nlt LO RG_stk RG_img ssp_cells_eq ZCP ZOKP ZRG_s___stack_chk_guard ZORD. ltac2:(PinC.pin_clear [@Fp; @B;
    @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @GLO;
    @SINK; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_s___stack_chk_guard; @ZORD]).
    p2_ord.
    intros x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           m r pfx s2s za pl plp l10n alo ahi j128 digs pad _ FI MU1 LOW DIG PAD Hr.
    p2_dest_finv FI. unfold p2_lo_cells in LOW.
    zstep. zstep. zstep. zstep. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 14 zstep.
    zstep. zstep.
    release_frame LOW ST (q + -392)%Z.
    release_frame DIG ST (q + -368)%Z.
    release_frame PAD ST (q + -112)%Z.
    release_frame FRhi ST q.
    apply evtF_done. unfold p2_POST1.
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU1|]. split; [exact WM|]. split; [exact MI|].
    split; [exact ST|]. rewrite ssp_cells_eq; split; [exact SSP1 | exact SSP2].
  Qed.
  End P_exit1.
  Section P_intc.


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

  Hypothesis HS_INTC2 : p2_S_INTC2.

  Lemma L_INTC_g : p2_S_INTC.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0
    lo canary A fmt AP VA slots nla nlt LO RG_stk HS_INTC2 implAM_from_evt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@St;
    @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e;
    @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @RG_stk;
    @HS_INTC2; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @implAM_from_evt; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros fuel HH x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp argi prefix body BA PFXA s2s za plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK BODY BRNG BEND BLEN HPFX PRNG PF0 PF1 PL2 PFlo PFhi Hi4 Hfl Hw Hc XP Hargi.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    stmt (HS_INTC2 fuel HH) as NX.
    unfold conv_int.
    p2_ienter.
    destruct XP as [[-> ->] | [-> Hp]]; cbn [Z.b2z].
    -
      replace (false && (-1 <? 0))%bool with false by reflexivity.
      zs. zs. rewrite Z.land_0_l. zs. if_lit. zs. if_lit.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := (-1)%Z) (argi := argi) (prefix := prefix) (body := body) (BA := BA) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK | exact BODY | exact BRNG | zl | zl
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; zbl |
          unfold INT_MAX; lia | lia ].
    -
      replace (true && (p <? 0))%bool with false by (cbn; symmetry; apply Z.ltb_ge; lia).
      zs. zs.
      replace (Z.lxor p 9223372036854775808 <? 9223372036854775808)%Z with false
        by (symmetry; apply Z.ltb_ge; change 9223372036854775808%Z with (2^63)%Z; rewrite zb_lxor_sign by lia; rewrite Z.mod_small by lia; lia).
      cbn [Z.b2z Z.land]. zs. if_lit. zs. if_lit. zs. zs.
      pose proof (land_bound'_g fl 18446744073709486079 ltac:(lia) ltac:(zbl)) as FLB.
      rewrite (nzmask_eq_g fl) in FLB |- * by lia.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := Z.land fl (Z.lnot 65536)) (w := w) (p := p) (argi := argi) (prefix := prefix) (body := body) (BA := BA) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK | exact BODY | exact BRNG | zl | zl
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | unfold INT_MAX; lia | lia ].
  Qed.
  End P_intc.
  Section P_flags.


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


  Lemma L_FLAGS_g : p2_S_FLAGS.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF
    RG_fmt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @HF; @RG_fmt; @RC_stk;
    @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros x1 x6 x7 x10 x11 x12 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q p k fl b w3 FL s1 _
           FI Hp Hk Hpk Hw3 Hfl Hb PF NE HK.
    remember (Z.to_nat (zlength fmt - (p + k))) as kk eqn:Hkk.
    revert k fl b w3 x11 x12 x15 Hk Hpk Hw3 Hfl Hb PF HK Hkk.
    induction kk as [|kk IH]; intros.
    { rewrite sfx_nil_g in PF by (unfold zlength in *; lia). cbn in PF. injection PF as _ <-. exfalso. apply NE.
      reflexivity. }
    assert (Hlt : (p + k < zlength fmt)%Z) by (unfold zlength in *; lia).
    pose proof FI as FI'. p2_dest_finv FI.
    zs. rd_fmt (p + k)%Z. zs. fix_u8 (p + k)%Z. zs. zs. rewrite Hw3. zs. brf K.
    -
      assert (NF : flag_bit (znth fmt (p + k)) = None).
      { destruct (flag_bit (znth fmt (p + k))) eqn:E; [|reflexivity]. exfalso.
        pose proof (flag_bit_range (znth fmt (p + k)) ltac:(congruence)) as R.
        pose proof (proj2 (sp_test (znth fmt (p + k)) RG) R). lia. }
      rewrite (sfx_cons_g fmt (p + k)) in PF by (unfold zlength in *; lia). rewrite (parse_flags_cons_none _ _ _ NF) in
        PF.
      injection PF as EFL Es1.
      rewrite Z.lor_comm, EFL.
      jump (eapply (HK (p + k)%Z (znth fmt (p + k))); try reflexivity; try assumption; try lia).
      { rewrite (sfx_cons_g fmt (p + k)) by (unfold zlength in *; lia). symmetry. exact Es1. }
      rewrite <- EFL. apply lor_bound17; lia.
    - assert (Hc : (32 <= znth fmt (p + k) < 64)%Z) by (apply (proj1 (sp_test _ RG)); exact K).
      rewrite (land_M64_id (znth fmt (p + k) + -32)) in * by lia.
      zs. zs. zs. zs. brf K2.
      +
        change (Z.land (bv_swrap 32 (Z.shiftl 1 ((znth fmt (p + k) + -32) mod 32))) 18446744073709551615) with (flagw (znth fmt (p + k))) in K2.
        destruct (flag_bit (znth fmt (p + k))) as [b'|] eqn:E.
        2:{ exfalso. apply (proj2 (flag_none _ Hc)) in E. lia. }
        pose proof (flag_some _ _ Hc E) as [Hfw Hb'].
        rewrite (sfx_cons_g fmt (p + k)) in PF by (unfold zlength in *; lia). rewrite (parse_flags_cons_some _ _ _ _ E)
          in PF.
        replace (A + p + k + 1)%Z with (A + p + (k + 1))%Z by lia.
        rewrite Z.lor_comm.
        eapply (IH (k + 1)%Z (Z.lor fl b) b'); try lia.
        { rewrite unsigned_lit_land. exact Hfw. }
        { apply lor_bound17; lia. }
        { replace (p + (k + 1))%Z with (p + k + 1)%Z by lia. exact PF. }
        { intros k' c' a3 a4 a5 Hk' Hs1 Hc' HN HFL. eapply HK; try eassumption; lia. }
        all: unfold zlength in *; lia.
      +
        change (Z.land (bv_swrap 32 (Z.shiftl 1 ((znth fmt (p + k) + -32) mod 32))) 18446744073709551615) with (flagw (znth fmt (p + k))) in K2.
        assert (NF : flag_bit (znth fmt (p + k)) = None) by (apply (proj1 (flag_none _ Hc)); lia).
        rewrite (sfx_cons_g fmt (p + k)) in PF by (unfold zlength in *; lia). rewrite (parse_flags_cons_none _ _ _ NF)
          in PF.
        injection PF as EFL Es1.
        rewrite Z.lor_comm, EFL.
        jump (eapply (HK (p + k)%Z (znth fmt (p + k))); try reflexivity; try assumption; try lia).
        { rewrite (sfx_cons_g fmt (p + k)) by (unfold zlength in *; lia). symmetry. exact Es1. }
        rewrite <- EFL. apply lor_bound17; lia.
  Qed.
  End P_flags.
End PrintfCore.
End CANSEC3.
End PCore1.
End PrintfCoreWalk1.

Module PrintfCoreWalk5.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import SFModel.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio.
Import F_fmt_fp_lib Stdio_pure.
Import Shadow.
Import AsanW.KitCore.StdioFiles AsanW.KitCore.AProto AsanW.KitCore.MonadF.
Import ATypes.
Import StepF SysStepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymZh.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.SymMonadF.
Import SymTab SymCall SymRet SymAcc SymStore.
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
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Import ZArithSel.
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
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
(** A branch on a closed condition: compute the condition (a closed boolean), then take the branch. *)
Local Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota;
    pcnorm
  end.

Import Arr Image FP.
Import SoftFloat FmtFp.
Import StrFun SFW1_lemmas.
Import Printf_model Printf_mlib.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Printf_zfacts.
Import PrintfCoreCode.
Import PrintfCoreKit.PCore.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.

Module PCore5.
Local Notation PC_DEPTH := printf_core_c.S_PRO.PC_DEPTH.
Local Notation OUT_DEPTH := printf_core_c.S_PRO.OUT_DEPTH.
Local Notation STRNLEN_I_DEPTH := printf_core_c.S_PRO.STRNLEN_I_DEPTH.
Local Notation strnlen_rl := printf_core_c.S_PRO.strnlen_rl.
(** A jump-table entry: four bytes in the table, the little-endian value [e] a small non-negative word. *)
Definition jt_okb (b0 b1 b2 b3 e : Z) : bool :=
  (0 <=? b0) && (b0 <? 256) && (0 <=? b1) && (b1 <? 256) && (0 <=? b2) && (b2 <? 256) && (0 <=? b3) && (b3 <? 128) &&
  (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 =? e).
Lemma jt_okb_le4 : forall b0 b1 b2 b3 e, jt_okb b0 b1 b2 b3 e = true ->
  [Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 b2; Z_to_bv 8 b3] = le4 (Z_to_bv 64 e) /\ (0 <= e < 2^31)%Z.
Proof.
  intros b0 b1 b2 b3 e H. unfold jt_okb in H. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in H.
  destruct H as [[[[[[[[H0 H1] H2] H3] H4] H5] H6] H7] E]. split; [|lia].
  unfold le4. rewrite inr64_unsigned_lit by (unfold inr64; lia). cbn [Z_to_le_bytes].
  rewrite !Z.shiftr_div_pow2 by zbl. subst e.
  repeat (apply (f_equal2 cons); [apply Z_to_bv8_mod; change (2^8)%Z with 256%Z; Z.div_mod_to_equations; lia|]).
  reflexivity.
Qed.
(** The jump target: the entry's value [t + k - d], sign-extended, plus the table address [d]. *)
Lemma jt_sum : forall t k d, (0 <= t + k - d < 2^31)%Z ->
  Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 (t + k - d))) + d) = Z_to_bv 64 (t + k).
Proof.
  intros t k d H. rewrite sx32_small by lia. rewrite inr64_unsigned_lit by (unfold inr64; lia). f_equal. lia.
Qed.
Section CANSEC3. Context {rc : runConstT}. Context {segs : list Segment}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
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
  Hypothesis ZRG_g___stack_chk_guard : (img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s___stack_chk_guard : (img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s__ZN6__asanL17kSuppressionTypesE :
    (img_lo <= s__ZN6__asanL17kSuppressionTypesE /\ s__ZN6__asanL17kSuppressionTypesE + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s___asan_shadow_memory_dynamic_address :
    (img_lo <= s___asan_shadow_memory_dynamic_address /\ s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s_states : (img_lo <= s_states /\ s_states + 0x1000 <= img_hi)%Z.
  Hypothesis ZRG_s_xdigits : (img_lo <= s_xdigits /\ s_xdigits + 0x1000 <= img_hi)%Z.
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
  Local Notation inreg := printf_core_c.S_PRO.inreg.
  Local Notation rrng := printf_core_c.S_PRO.rrng.
  Local Notation va_area := (printf_core_c.S_PRO.va_area segs).
  Variable ssp_cells : mem -> word -> Prop.
  Hypothesis ssp_cells_eq : ssp_cells = fun (m : mem) (canary : word) =>
    rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)] /\ rw_cells segs m s___stack_chk_guard [C8
      canary].
  Local Notation implAM := (p2_implAM (segs:=segs) (St:=St)).
  Local Notation implAM_ret := (p2_law_ret (segs:=segs) (St:=St)).
  Local Notation sink_frame_stmt := (printf_core_c.S_PRO.sink_frame_stmt segs).
  Local Notation sink_flags_stmt := (printf_core_c.S_PRO.sink_flags_stmt segs).
  Local Notation topok_stmt := printf_core_c.S_PRO.topok_stmt.
  Local Notation pop_arg_lo := pop_arg_c.pop_arg.pop_arg_lo.
  Local Notation pop_arg_hi := pop_arg_c.pop_arg.pop_arg_hi.
  Local Notation T_PTR := pop_arg_c.pop_arg.T_PTR.
  Local Notation T_INT := pop_arg_c.pop_arg.T_INT.
  Local Notation T_UINT := pop_arg_c.pop_arg.T_UINT.
  Local Notation T_DBL := pop_arg_c.pop_arg.T_DBL.
  Variable ashenv : mem -> Prop.
  Variable arg_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> word -> parg -> Prop.
  Variable args_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> list word -> list parg -> Prop.
  Variable fpcall_stmt : Z -> Z -> Z -> region -> (mem -> St -> Prop) -> (Z -> Prop) ->
    (Z -> Z -> Z -> Z -> Z -> M St Z) -> Z * Z * Z * Z * Z -> Prop.
  Variable ctx_all : unit.
  Hypothesis implAM_bind : forall {A B} RNG (m : Monad.M St A) (f : A -> Monad.M St B) s Q1 Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Hypothesis implAM_mono : forall {A} RNG (m : Monad.M St A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Hypothesis implAM_unr_l : forall {A B} RNG (k : A -> Monad.M St B) s Q ms, implAM RNG (mbind munr k) s Q ms.
  Hypothesis implAM_assoc : forall {A B C} RNG (a : Monad.M St A) (b : A -> Monad.M St B) (k : B -> Monad.M St C) s Q
    ms,
    implAM RNG (mbind a (fun x => mbind (b x) k)) s Q ms -> implAM RNG (mbind (mbind a b) k) s Q ms.
  Hypothesis implAM_ret_l : forall {A B} RNG (v : A) (k : A -> Monad.M St B) s Q ms,
    implAM RNG (k v) s Q ms -> implAM RNG (mbind (mret v) k) s Q ms.
  Hypothesis implAM_from_evt : forall {A} RNG (c : Monad.M St A) s Q ms,
    evtF segs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Hypothesis inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
  Hypothesis strnlen_rl_cstr : forall n (str slack : list byte), ~ In (Z_to_bv 8 0) str -> 0 <= n ->
    strnlen_rl n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str) + 1) n.
  Hypothesis rclean_shclean : forall m r,
    rclean m r -> p2_shclean (segs:=segs) (St:=St) m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
  Hypothesis implAM_teq : forall {A} RNG (c c' : Monad.M St A) s Q ms,
    (forall s0, teq (c s0) (c' s0)) -> implAM RNG c s Q ms -> implAM RNG c' s Q ms.
  Hypothesis mteq_sym : forall {A} (c c' : Monad.M St A), (forall s, teq (c s) (c' s)) -> forall s, teq (c' s) (c s).
  Hypothesis mteq_trans : forall {A} (c1 c2 c3 : Monad.M St A),
    (forall s, teq (c1 s) (c2 s)) -> (forall s, teq (c2 s) (c3 s)) -> forall s, teq (c1 s) (c3 s).
  Hypothesis mteq_assoc : forall {A B C} (a : Monad.M St A) (b : A -> Monad.M St B) (k : B -> Monad.M St C),
    forall s, teq (mbind (mbind a b) k s) (mbind a (fun x => mbind (b x) k) s).
  Hypothesis mteq_cong : forall {A B} (a : Monad.M St A) (f g : A -> Monad.M St B),
    (forall x s, teq (f x s) (g x s)) -> forall s, teq (mbind a f s) (mbind a g s).
  Hypothesis mteq_ret_l : forall {A B} (v : A) (k : A -> Monad.M St B), forall s, teq (mbind (mret v) k s) (k v s).
  Local Ltac p2_ienter := p2_ienter_of implAM_from_evt.
  Local Ltac p2_ileave := lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end;
    idtac.
  Local Ltac p2_massocF :=
    repeat match goal with
    | |- p2_implAM _ (mbind ?m _) _ _ _ =>
        lazymatch m with mbind _ _ => apply implAM_assoc | mret _ => apply implAM_ret_l end
    end.
  Local Ltac p2_ssp_split :=
    repeat match goal with H : ssp_cells _ _ |- _ => rewrite ssp_cells_eq in H; destruct H as [? ?] end.
  Local Ltac p2_ord := p2_ord_of ZORD.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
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
  Local Notation p2_Fokd := (PrintfCoreKit.PCore.p2_Fokd).
  Local Notation p2_Fok := (PrintfCoreKit.PCore.p2_Fok F).
  Local Notation Fok_trans_g := (PrintfCoreKit.PCore.Fok_trans_g F).
  Local Notation p2_hi_cells := (PrintfCoreKit.PCore.p2_hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    canary).
  Local Notation p2_finv := (PrintfCoreKit.PCore.p2_finv (segs:=segs) g___stack_chk_guard s___stack_chk_guard Fp B BS ra
    q s0e
    s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Ltac hush := idtac.
  Local Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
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
  Local Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Local Ltac p2_mk_finv := unfold p2_finv, p2_W, p2_hi_cells, printf_core_c.S_PRO.va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Local Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Local Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Local Notation u8_lit_g := (PrintfCoreKit.PCore.u8_lit_g).
  Local Notation fmt_rng_g := (PrintfCoreKit.PCore.fmt_rng_g fmt HF).
  Local Ltac fix_u8 i := cbv beta; rewrite (u8_lit_g (znth fmt i)) by (apply fmt_rng_g; unfold zlength in *; lia).
  Local Ltac rd_fmt idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read_g m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng_g idx ltac:(unfold zlength in *; lia)) as RG;
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Hypothesis states0_bytes : forall m, mem_inv segs m -> bytes_at segs m s_states (zb STATES0).
  Local Notation p2_PFXSTR := (PrintfCoreKit.PCore.p2_PFXSTR).
  Hypothesis pfx_bytes : forall m, mem_inv segs m -> bytes_at segs m d_1440 (zb p2_PFXSTR).
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
  Local Notation conv_type_cases_g := (PrintfCoreKit.PCore.conv_type_cases_g).
  Local Notation fl_shl50_g := (PrintfCoreKit.PCore.fl_shl50_g).
  Local Notation nzmask_eq_g := (PrintfCoreKit.PCore.nzmask_eq_g).
  Local Notation land_bound'_g := (PrintfCoreKit.PCore.land_bound'_g).
  Local Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _
    => k M end end.
  Local Notation implAM_eq_ms_g := (PrintfCoreKit.PCore.implAM_eq_ms_g (segs:=segs) (St:=St) RNG).
  Local Tactic Notation "jumpM" tactic3(tac) :=
    try (p2_ienter; ret_norm); (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms_g; [ | tac ]; [ mseq | .. ].
  Local Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in
    change T' in NX.
  Local Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red
    in T in change T' in NX.
  Local Notation sink_store_g := (PrintfCoreKit.PCore.sink_store_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call_g := (PrintfCoreKit.PCore.sink_call_g (segs:=segs) (St:=St) Fp B BS SINK SFR).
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
  Local Notation p2_lo_cells14 := (PrintfCoreKit.PCore.p2_lo_cells14 s___stack_chk_guard AP nla nlt).
  Local Notation lo_split_g := (PrintfCoreKit.PCore.lo_split_g (segs:=segs) s___stack_chk_guard q AP nla nlt).
  Local Notation lo_join_g := (PrintfCoreKit.PCore.lo_join_g (segs:=segs) s___stack_chk_guard q AP nla nlt).
  Local Ltac transport_after_call segs m m' MU WM ::=
    let p2_W := lazymatch type of MU with munch ?p2_W _ _ => p2_W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs p2_W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs p2_W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs p2_W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call_g p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs p2_W m m' loq hiq) in H; [ | exact MU | exact WM | cbn
          [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken p2_W Wq m m'); [ unfold sub_fp; cbn
          [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
  Hypothesis pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells segs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells segs m (q + -544 + 112) [C8 x; C8 y] ->
    stk segs m lo (q + -544) ->
    mem_inv segs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL)%Z ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ rw_cells segs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells segs m' (q + -544 + 112) [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
                 /\ p2_Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_pop_arg) fc None m (seg_rom segs)).
  Hypothesis strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte) (r : region),
    stk segs m lo (q + -544) ->
    bytes_at segs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv segs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    munch p2_W m0 m -> wmono segs m0 m ->
    rclean m0 r -> inreg r P (strnlen_rl n buf) -> (strnlen_rl n buf <= 2^40)%Z ->
    rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(lo, q + -544)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ bytes_at segs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s___interceptor_trampoline_strnlen) fc None m (seg_rom segs)).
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
  Local Notation p2_fp_postq := (PrintfCoreKit.PCore.p2_fp_postq (segs:=segs) (St:=St) ssp_cells Fp B BS SINK q gp tp lo
    canary).
  Hypothesis fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk segs m lo (q + -544) -> ssp_cells m canary -> mem_inv segs m -> frm0 fc ->
    munch p2_W m0 m -> wmono segs m0 m ->
    implAM RNG (OUTFP y w p fl t) st (p2_fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_fmt_fp) fc None m (seg_rom segs)).
  Local Notation conv_type_dbl_g := (PrintfCoreKit.PCore.conv_type_dbl_g).
  Local Notation p2_S_CONV := (PrintfCoreKit.PCore.p2_S_CONV (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_tregs := (PrintfCoreKit.PCore.p2_tregs Fp q gp tp A).
  Local Notation p2_S_CV_D := (PrintfCoreKit.PCore.p2_S_CV_D (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_U := (PrintfCoreKit.PCore.p2_S_CV_U (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_X := (PrintfCoreKit.PCore.p2_S_CV_X (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_S := (PrintfCoreKit.PCore.p2_S_CV_S (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_FP := (PrintfCoreKit.PCore.p2_S_CV_FP (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Section P_conv.
  Hypothesis ZRG_d_1328 : (img_lo <= d_1328 /\ d_1328 + 0x1000 <= img_hi)%Z.
  (** The table load: its address from the range fact of [d_1328] and the bound [TB] on the entry's offset. *)
  Local Ltac acc_jt :=
    lazymatch goal with
    | |- acc_in ?RNG (Z_to_bv 64 ?E, ?n) =>
        let nz := eval cbv beta iota zeta delta [Z.of_nat Pos.of_succ_nat Pos.succ] in (Z.of_nat n) in
        apply (rng_acc_litZ' RNG img_lo (img_hi - img_lo) E n nz RG_img (@eq_refl Z nz) (@eq_refl bool true));
        match goal with TB : (0 <= 4 * (_ - 65) <= 220)%Z |- _ => clear - ZRG_d_1328 TB; Stdlib.micromega.Lia.lia end
    end.

  Local Ltac acc_hint ::=
    lazymatch goal with
    | |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1
    | |- acc_in _ (Z_to_bv 64 (d_1328 + _)%Z, _) => acc_jt
    | |- acc_in _ (Z_to_bv 64 (?base + _)%Z, _) => is_Zlit base; solve_acc_with RG_img
    end.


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

  Hypothesis HS_CV_D : p2_S_CV_D.
  Hypothesis HS_CV_U : p2_S_CV_U.
  Hypothesis HS_CV_X : p2_S_CV_X.
  Hypothesis HS_CV_S : p2_S_CV_S.
  Hypothesis HS_CV_FP : p2_S_CV_FP.
  (** The jump table at [d_1328]: the build's [jt1_read_*] facts, and its entries lead to the five conversions. *)
  Variables (jS0 jS1 jS2 jS3 jD0 jD1 jD2 jD3 jU0 jU1 jU2 jU3 jX0 jX1 jX2 jX3 jF0 jF1 jF2 jF3 : Z).
  Hypothesis JT_S : forall m t, mem_inv segs m -> t = 115%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jS0; Z_to_bv 8 jS1; Z_to_bv 8 jS2; Z_to_bv 8
      jS3].
  Hypothesis JT_D : forall m t, mem_inv segs m -> (t = 100 \/ t = 105)%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jD0; Z_to_bv 8 jD1; Z_to_bv 8 jD2; Z_to_bv 8
      jD3].
  Hypothesis JT_U : forall m t, mem_inv segs m -> t = 117%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jU0; Z_to_bv 8 jU1; Z_to_bv 8 jU2; Z_to_bv 8
      jU3].
  Hypothesis JT_X : forall m t, mem_inv segs m -> (t = 120 \/ t = 88)%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jX0; Z_to_bv 8 jX1; Z_to_bv 8 jX2; Z_to_bv 8
      jX3].
  Hypothesis JT_FP : forall m t, mem_inv segs m -> conv_type t = Some Printf_model.T_DBL ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jF0; Z_to_bv 8 jF1; Z_to_bv 8 jF2; Z_to_bv 8
      jF3].
  (** The argument facts that the conversion takes apart (the iface's [args_ok] and [arg_ok]). *)
  Hypothesis args_ok_nil : forall m a args, args_ok Fp B BS RNG m lo q AP [] (a :: args) -> False.
  Hypothesis args_ok_cons : forall m w ws a args, args_ok Fp B BS RNG m lo q AP (w :: ws) (a :: args) ->
    arg_ok Fp B BS RNG m lo q AP w a /\ args_ok Fp B BS RNG m lo q AP ws args.
  Hypothesis arg_ok_i : forall m w i, arg_ok Fp B BS RNG m lo q AP w (PA_i i) ->
    (-2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32)%Z.
  Hypothesis arg_ok_u : forall m w u, arg_ok Fp B BS RNG m lo q AP w (PA_u u) ->
    (0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u)%Z.
  Hypothesis arg_ok_g : forall m w y, arg_ok Fp B BS RNG m lo q AP w (PA_g y) -> bv_unsigned w = y.
  Hypothesis JTOK : (jt_okb jS0 jS1 jS2 jS3 (s_printf_core + 0x5e0 - d_1328) &&
    jt_okb jD0 jD1 jD2 jD3 (s_printf_core + 0x598 - d_1328) && jt_okb jU0 jU1 jU2 jU3 (s_printf_core + 0x6d0 - d_1328)
      &&
    jt_okb jX0 jX1 jX2 jX3 (s_printf_core + 0x748 - d_1328) && jt_okb jF0 jF1 jF2 jF3 (s_printf_core + 0x548 -
      d_1328))%Z
    = true.
  Lemma L_CONV_g : p2_S_CONV.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e
    s11e F m0 lo canary A fmt AP VA slots nla nlt HF LO GLO HA SEP_F SEP_B HAP HVA VAHI RG_stk RG_img RG_F RG_fmt
    HS_CV_D HS_CV_U HS_CV_X HS_CV_S HS_CV_FP arg_ok_s_W implAM_from_evt implAM_unr_l pop_arg_callq ZCP ZOKP
    ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s__ZN6__asanL17kSuppressionTypesE
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG JT_S JT_D JT_U JT_X JT_FP JTOK args_ok_nil args_ok_cons
    arg_ok_i arg_ok_u arg_ok_g ZRG_d_1328. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP;
    @SFR; @SFL; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @VAHI;
    @RG_stk; @RG_img; @RG_F; @RG_fmt; @HS_CV_D; @HS_CV_U; @HS_CV_X; @HS_CV_S; @HS_CV_FP; @RC_stk; @RR_stk; @KH;
    @arg_ok_s_W; @implAM_from_evt; @implAM_unr_l; @pop_arg_callq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s__ZN6__asanL17kSuppressionTypesE; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZORD; @ZIMG; @JT_S; @JT_D; @JT_U; @JT_X; @JT_FP; @JTOK; @args_ok_nil; @args_ok_cons; @arg_ok_i; @arg_ok_u;
    @arg_ok_g; @ZRG_d_1328]).
    p2_ord.
    intros fuel HH x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c d a args pfx s2s za pl plp alo ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Ht CT Hfl Hw Hp XP Hc.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *.
    pose proof JTOK as JK. rewrite !Bool.andb_true_iff in JK. destruct JK as [[[[JK1 JK2] JK3] JK4] JK5].
    destruct (jt_okb_le4 _ _ _ _ _ JK1) as [JES JRS], (jt_okb_le4 _ _ _ _ _ JK2) as [JED JRD],
      (jt_okb_le4 _ _ _ _ _ JK3) as [JEU JRU], (jt_okb_le4 _ _ _ _ _ JK4) as [JEX JRX],
      (jt_okb_le4 _ _ _ _ _ JK5) as [JEF JRF]. clear JK1 JK2 JK3 JK4 JK5.
    destruct (skipn (Z.to_nat k) slots) as [|slot slots'] eqn:ESK; [destruct (args_ok_nil _ _ _ AOK)|]. apply
      args_ok_cons in AOK. destruct AOK as [AOK1 AOK].
    assert (NTH : nth_error slots (Z.to_nat k) = Some slot).
    { rewrite <- (Nat.add_0_r (Z.to_nat k)), <- nth_error_skipn, ESK. reflexivity. }
    assert (ESK' : skipn (Z.to_nat (k + 1)) slots = slots').
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, ESK. reflexivity. }
    rewrite <- ESK' in AOK.
    destruct (lo_split_g _ _ _ _ _ _ _ _ _ _ LOW) as (LOW14 & ARGC & J128). unfold p2_lo_cells14 in LOW14. clear LOW.
    pose proof (conv_type_cases_g _ _ CT) as CASES. pose proof (conv_type_range _ _ CT) as TR.
    pose proof (land_bound'_g (d_fl d) 18446744073709486079 ltac:(lia) ltac:(zbl)) as FLB. rewrite (nzmask_eq_g (d_fl
      d)) in FLB by lia.
    unfold conv. cbv zeta. unfold LEFT_ADJ, ZERO_PAD.
    assert (T120 : (d_t d <= 120)%Z).
    { pose proof CASES as CS'; destruct CS' as [[_ E]|[[_ E]|[[_ E]|E]]]; [lia | lia | lia | rewrite E in CT; pose proof
      (proj1 (conv_type_dbl_g _ CT)); lia]. }
    p2_ienter; zs; br K; zs; zs; zs; zs.
    callx (eapply pop_arg_callq; [lia | exact APC | exact VAA | exact NTH | lia | exact ARGC | exact ST | exact MI | first [clear - CASES; unfold T_PTR, T_INT, T_UINT, T_DBL in *; lia | unfold T_PTR, T_INT, T_UINT, T_DBL in *; lia]]).
    match goal with H : rw_cells _ _ (q + -544 + 112)%Z _ |- _ => rename H into ARGC' end.
    match goal with H : p2_Fokd ?F1 ?F2, G : p2_Fok ?F1 |- _ => pose proof (Fok_trans_g _ _ G H) as FOK2 end.
    zs.
    match goal with H : SINK ?mm _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => destruct (SFL _ _ H) as (fb & FLC & FB) end; zs; zs; zs; br K1; clear FLC.
    rd_fmt (i4 - 1)%Z; zs; fix_u8 (i4 - 1)%Z; rewrite Ht.
    zsto (s_printf_core + 0x504)%Z; change (Z.b2z (0 <? 0)) with 0%Z; rewrite Z.land_0_l; zs; br K2a; zsto
      (s_printf_core + 0x518)%Z; rewrite (nzmask_eq_g (d_fl d)) by lia; zs; brf K2;
      [ apply (proj1 (fl_shl50_g _ Hfl)) in K2; rewrite (proj2 (Z.eqb_eq _ _) K2); rewrite ?ift
      | assert (K2' : Z.land (d_fl d) 8192 <> 0%Z) by (intros E; apply (proj2 (fl_shl50_g _ Hfl)) in E; lia);
        rewrite (proj2 (Z.eqb_neq _ _) K2'); rewrite ?iff; zs ].
    all: zsto (s_printf_core + 0x528)%Z; zs; br K3; zsto (s_printf_core + 0x53c)%Z.
    all: replace (Z.shiftl (d_t d + -65) 2 + d_1328)%Z with (d_1328 + 4 * (d_t d - 65))%Z by (rewrite Z.shiftl_mul_pow2;
      zbl).
    all: destruct a as [sv | iv | uv | dd];
      [ destruct (Z.eqb_spec (d_ty d) Printf_model.T_PTR) as [ETY|NTY]; [cbn [negb]; assert (T115 : d_t d = 115%Z) by
        (unfold T_PTR, T_INT, T_UINT, T_DBL, Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT,
        Printf_model.T_DBL in CASES, ETY; lia) | cbn [negb]; p2_ileave; apply implAM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) Printf_model.T_INT) as [ETY|NTY]; [cbn [negb]; assert (TDI : (d_t d = 100 \/ d_t d
        = 105)%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT,
        Printf_model.T_DBL in CASES, ETY; lia) | cbn [negb]; p2_ileave; apply implAM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) Printf_model.T_UINT) as [ETY|NTY]; [cbn [negb]; assert (TUX : (d_t d = 117 \/ (d_t
        d = 120 \/ d_t d = 88))%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Printf_model.T_PTR, Printf_model.T_INT,
        Printf_model.T_UINT, Printf_model.T_DBL in CASES, ETY; lia); destruct TUX as [T117 | TX]; [ rewrite (proj2
        (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; lia) ] | cbn [negb];
        p2_ileave; apply implAM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) Printf_model.T_DBL) as [ETY|NTY]; [cbn [negb]; assert (TFP : conv_type (d_t d) =
        Some Printf_model.T_DBL) by (rewrite <- ETY; exact CT); pose proof (proj1 (conv_type_dbl_g _ TFP)) as TFR | cbn
        [negb]; p2_ileave; apply implAM_unr_l] ].
    all: rewrite ETY in ARGC'; cbn [pop_arg_lo pop_arg_hi Printf_model.T_PTR Printf_model.T_INT Printf_model.T_UINT
      Printf_model.T_DBL T_PTR T_INT T_UINT T_DBL Z.eqb Pos.eqb] in ARGC'; rewrite ?ift, ?iff.
    all: assert (TB : (0 <= 4 * (d_t d - 65) <= 220)%Z) by lia.
    all: first [ the_mi ltac:(fun M => pose proof (JT_S _ _ M T115) as RD1; rewrite JES in RD1)
               | the_mi ltac:(fun M => pose proof (JT_D _ _ M TDI) as RD1; rewrite JED in RD1)
               | the_mi ltac:(fun M => pose proof (JT_U _ _ M T117) as RD1; rewrite JEU in RD1)
               | the_mi ltac:(fun M => pose proof (JT_X _ _ M TX) as RD1; rewrite JEX in RD1)
               | the_mi ltac:(fun M => pose proof (JT_FP _ _ M TFP) as RD1; rewrite JEF in RD1) ].
    all: zs; zs; rewrite jt_sum by assumption; zs; ret_norm.
    all: let s8v := StepF.getreg 24%Z in lazymatch s8v with Z_to_bv 64 ?f => set (fl' := f) in |- * end.
    all: assert (Hfl' : (0 <= fl' < 131072)%Z) by (subst fl'; lia).
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      lazymatch pc with
      | (s_printf_core + 0x5e0)%Z =>
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join_g _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_s_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & RGS & rs & RCS & IRS & RRS) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ p2_mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5
          | exact RGS | exists rs; split; [exact RCS | split; [exact IRS | exact RRS]]
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | (s_printf_core + 0x598)%Z =>
          destruct (arg_ok_i _ _ _ AOK1) as [Hiv Emod];
          rewrite (sx32_int slot iv Hiv Emod) in ARGC';
          pose proof (lo_join_g _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ p2_mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact Hiv ]
      | (s_printf_core + 0x6d0)%Z =>
          destruct (arg_ok_u _ _ _ AOK1) as [Huv Emod];
          rewrite (zx32_uint slot uv Emod) in ARGC';
          pose proof (lo_join_g _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ p2_mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact Huv ]
      | (s_printf_core + 0x748)%Z =>
          destruct (arg_ok_u _ _ _ AOK1) as [Huv Emod];
          rewrite (zx32_uint slot uv Emod) in ARGC';
          pose proof (lo_join_g _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ p2_mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact Huv | exact TX ]
      | (s_printf_core + 0x548)%Z =>
          rewrite (arg_ok_g _ _ _ AOK1) in ARGC';
          pose proof (lo_join_g _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ p2_mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC |
            exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end.
  Qed.
  End P_conv.
End PrintfCore.
End CANSEC3.
End PCore5.
End PrintfCoreWalk5.

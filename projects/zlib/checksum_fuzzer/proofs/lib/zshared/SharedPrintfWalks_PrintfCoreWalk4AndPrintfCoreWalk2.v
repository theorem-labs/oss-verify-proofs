(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_head.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120-121, 123, 125-134, 139-141, 159, 161-163, 166-183,
   185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 297-300, 302-395, with new proofs at 302-395),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-676, 771-772),
   F_printf_core_dir.v (release lines 297-300, 302-407, with new proofs at 302-407), F_printf_core_intc2.v (release
   lines 297, 299-335, with new proofs at 299-335), F_printf_core_t1.v (release lines 297, 299-350, with new proofs at
   299-350); the declarations at these lines keep their statements (names with the suffix _g, notations with the
   prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the new proofs work over
   symbolic addresses (a walk for each block of code); the facts on addresses and code, the callee hypotheses and the
   step tactics are new; in the walks of the blocks above (sections P_head, P_dir, P_intc2 and P_t1) and in the step
   tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal that
   keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc2.v, sha256
   154ab8ce7243de3de144140502644536fb7d633e259f66ca9ab1f7f1ffea8314,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_pro.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120, 127, 131, 133-136, 138-139, 142-146, 149-150, 155-157,
   159, 161-163, 166-172, 174-175, 183, 185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 298-337, with new
   proofs at 298-337), F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-681,
   771-772), F_printf_core_dloop.v (release lines 298-359, with new proofs at 298-359), F_printf_core_fmtu.v (release
   lines 297-298, 300-329, with new proofs at 300-329), F_printf_core_fmtu2.v (release lines 297, 299-339, with new
   proofs at 299-339), F_printf_core_t2.v (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_t5.v
   (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_xloop.v (release lines 298-359, with new
   proofs at 298-359), F_printf_core_p1.v (release lines 297-299, 301-362, with new proofs at 301-362),
   F_printf_core_scan.v (release lines 298-335, 337-358, with new proofs at 298-335, 337-358); the declarations at
   these lines keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the
   lines of new proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for
   each block of code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the
   walks of the blocks above (sections P_pro, P_dloop, P_fmtu, P_fmtu2, P_t2, P_t5, P_xloop, P_p1 and P_scan) and in
   the step tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal
   that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc4.v, sha256
   ed009445b40f78b71bb3762f6e90bc199f03e090609e0f394848e2c85b585cfc,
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
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk2.v,
   sha256 a23c43fbb062bae850fa65eee2c79dc0f6e74a671836b13efb24ee761a7a5b23;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk4.v,
   sha256 7dfe3d113e7ea08d9ad6d021b91b61a79235e1fe56e6786a541bc13df8eccc52. *)
(* 2 modules, each named after the file that it was; other files name them
   SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.<module>. What they hold:
   - the shared walks of printf_core, for any image that holds its code: PrintfCoreWalk2, PrintfCoreWalk4. *)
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

Module PrintfCoreWalk2.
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

Module PCore2.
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
  Local Notation implAM_unr := (p2_law_unr (segs:=segs) (St:=St)).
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
  Notation p2_sfx := (p2_sfx fmt).
  Local Notation p2_W := (PrintfCoreKit.PCore.p2_W Fp B BS q lo AP).
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Hypothesis env_now : forall m, munch p2_W m0 m -> wmono segs m0 m -> ashenv m.
  Hypothesis rc_now : forall r m, rclean m0 r -> munch p2_W m0 m -> wmono segs m0 m -> rclean m r.
  Notation FPv := (Z_to_bv 64 Fp).
  Local Notation p2_Fokd := (PrintfCoreKit.PCore.p2_Fokd).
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
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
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
  Local Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn,
    ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Local Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Local Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Local Ltac p2_out_ret m :=
    let st' := fresh "st" in intros [] st'; (post_call segs m; p2_ssp_split);
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    p2_ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Local Ltac p2_fix_rsegs := idtac.
  Local Notation p2_S_SCAN := (PrintfCoreKit.PCore.p2_S_SCAN (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation p2_S_FLAGS := (PrintfCoreKit.PCore.p2_S_FLAGS (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_S_WIDTH := (PrintfCoreKit.PCore.p2_S_WIDTH (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_PREC := (PrintfCoreKit.PCore.p2_S_PREC (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_S_STATE := (PrintfCoreKit.PCore.p2_S_STATE (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_S_DIR := (PrintfCoreKit.PCore.p2_S_DIR (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_S_END := (PrintfCoreKit.PCore.p2_S_END (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_HEAD := (PrintfCoreKit.PCore.p2_S_HEAD (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CONV := (PrintfCoreKit.PCore.p2_S_CONV (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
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
  Local Notation p2_S_T2 := (PrintfCoreKit.PCore.p2_S_T2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T1 := (PrintfCoreKit.PCore.p2_S_T1 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_INTC2 := (PrintfCoreKit.PCore.p2_S_INTC2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Section P_head.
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

  Hypothesis HS_SCAN : p2_S_SCAN.
  Hypothesis HS_DIR : p2_S_DIR.
  Hypothesis HS_CONV : p2_S_CONV.
  Hypothesis HS_END : p2_S_END.

  Lemma L_HEAD_g : forall fuel, p2_S_HEAD fuel.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e
    s11e F m0 lo canary A fmt AP VA slots nla nlt HF LO GLO HA SEP_F SEP_B HAP HVA A0 VAHI BS0 RFM RG_F RG_fmt RR_fmt
    RC_fmt HS_SCAN HS_DIR HS_CONV HS_END implAM_bind implAM_from_evt out_callq ssp_cells_eq ZCP ZOKP
    ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s__ZN6__asanL17kSuppressionTypesE
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFL; @RNG; @rfmt; @ra; @q; @gp; @tp;
      @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP;
      @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @A0; @VAHI; @BS0; @RFM; @RG_F; @RG_fmt;
      @RR_fmt; @RC_fmt; @HS_SCAN; @HS_DIR; @HS_CONV; @HS_END; @RC_stk; @RR_stk; @implAM_bind; @implAM_from_evt;
      @out_callq; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s__ZN6__asanL17kSuppressionTypesE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    induction fuel as [|fuel IH]; intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 Ft fc m st i cnt l k args pfx s2s za pl plp alo ahi j128 digs pad _
        FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK Hi Hcnt Hl Hcl.
    { cbn [printf_loop]. apply implAM_unr. }
    rewrite printf_loop_S. rewrite fp_calls_S in FPC.
    destruct (p2_sfx i) as [|c s'] eqn:Es. { apply implAM_unr. }
    destruct (sfx_cons_inv_g fmt i c s' Hi Es) as (Hilt & Ec & Es').
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. pose proof LOW as LOW'. unfold p2_lo_cells in LOW.
    pose proof (fmt_rng_g i ltac:(zl)) as RGi.
    destruct (Z.eqb_spec c 0) as [C0|C0].
    {
      apply implAM_ret.
      zs. zs. zs. br K. zs. rd_fmt i. zs. fix_u8 i. rewrite <- Ec, C0. zs. fixr. zs. if_lit.
      stmt HS_END as NX. jump (eapply NX; [exact FI' | exact LOW' | exact DIG | exact PAD | exact HS | exact APC | exact FRM | exact FOK | unfold INT_MAX; lia]). }
    rewrite <- Es in *. cbv zeta. cbv zeta in FPC.
    pose proof (lit_run_sfx_g fmt i Hi) as (Hn & Hs1 & LIT & Hlit). cbv zeta in Hn, Hs1, LIT, Hlit. unfold zlength in *.
    set (lit := lit_run (p2_sfx i)) in *. set (n := Z.of_nat (length lit)) in *.
    rewrite Hs1. rewrite Hs1 in FPC.
    assert (Hn0 : (0 <= n)%Z) by (unfold n; lia).
    destruct (p2_sfx (i + n)) as [|c1 s2] eqn:Es1. { apply implAM_unr. }
    destruct (sfx_cons_inv_g fmt (i + n) c1 s2 ltac:(lia) Es1) as (Hin & Ec1 & Es2). unfold zlength in Hin.
    match goal with |- context [if ?b then munr else _] => destruct b eqn:PCT; [apply implAM_unr|] end.
    assert (TERM : (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z).
    { pose proof (lit_run_stop (p2_sfx i) c1 s2 Hs1) as ST12. rewrite <- Ec1.
      destruct ST12 as [E0|E37]; [left; exact E0 | right]. split; [exact E37|].
      rewrite E37, Z.eqb_refl in PCT. cbn [andb] in PCT. destruct s2 as [|c2 s2q]; [discriminate|].
      destruct (sfx_cons_inv_g fmt (i + n + 1) c2 s2q ltac:(lia) (eq_sym Es2)) as (Hin1 & Ec2 & Es2q).
      split; [exact Hin1|]. rewrite <- Ec2. apply Z.eqb_neq. exact PCT. }
    stmt HS_SCAN as NXS.
    destruct (0 <? n) eqn:En; try rewrite En in FPC; [apply Z.ltb_lt in En; rename En into Npos | apply Z.ltb_ge in En; rename En into Nz].
    -
      destruct (Z.ltb_spec0 (2147483647 - (cnt + l)) n) as [|Hncl]; [apply implAM_unr|].
      p2_ienter.
      zs. zs. zs. br K. zs. rd_fmt i. zs. fix_u8 i. zs. fixr. rewrite <- Ec. zs. br K0. rewrite Ec.
      jump (eapply NXS with (i := i) (n := n) (cnt' := (cnt + l)%Z); [exact FI' | lia | lia | zl | exact LIT | exact TERM | left; exact Npos | unfold INT_MAX; lia | unfold INT_MAX; lia | ]).
      intros a1 a2.
      zs. br K1.
      destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. br K2. clear FLC.
      zs. zs. zs. zs.
      p2_ileave. eapply implAM_bind.
      { eapply (out_callq rfmt); try exact HS; try exact ST; try exact MI;
          try match goal with |- munch _ m0 _ => hypMU | |- wmono _ m0 _ => hypWM | |- rclean _ _ => assumption | |- rrng _ _ => assumption end.
        - rewrite Hlit, zb_firstn. unfold p2_sfx. rewrite zb_skipn. replace (A + i)%Z with (A + Z.of_nat (Z.to_nat i))%Z
          by lia. apply bytes_at_sub_g; [exact BY | zl].
        - rewrite Hlit. unfold p2_sfx. apply Forall_sub. exact HF.
        - unfold n, zlength. reflexivity.
        - rewrite ssp_cells_eq. split; [exact SSP1 | exact SSP2].
        - lia. - zl. - zl. - zl. - zl. - unfold INT_MAX in *; zl. - zl. - inreg_side. - rng_side. }
      cbv beta. intros [] st'. (post_call segs m; p2_ssp_split). rename MI0 into MI.
      p2_ienter.
      zs. zs. br K3.
      rewrite <- Es1. rewrite <- Es1 in FPC.
      stmt IH as NXH.
      jumpM (eapply NXH with (i := (i + n)%Z) (cnt := (cnt + l)%Z) (l := n) (k := k));
        [ p2_mk_finv | unfold p2_lo_cells; exact LOW | exact DIG | exact PAD | exact PC0 | exact APC | lia | exact AOK |
          exact FPC
        | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
    -
      assert (En0 : n = 0%Z) by lia. rewrite En0 in *.
      assert (C37 : znth fmt i = 37%Z).
      { destruct TERM as [E0 | [E37 _]]; rewrite Z.add_0_r in *; [|exact E37]. exfalso. apply C0. rewrite Ec. exact E0. }
      replace (i + 0 + 1)%Z with (i + 1)%Z in Es2 by lia.
      destruct (parse_dir s2) as [[d s3]|] eqn:PD; [|apply implAM_unr].
      destruct args as [|a args']; [apply implAM_unr|].
      p2_ienter.
      zs. zs. zs. br K. zs. rd_fmt i. zs. fix_u8 i. zs. fixr. rewrite <- Ec. zs. br K0. rewrite Ec.
      jump (eapply NXS with (i := i) (n := 0%Z) (cnt' := (cnt + l)%Z); [exact FI' | lia | zbl | zl | intros j Hj; lia |
        rewrite !Z.add_0_r in TERM |- *; exact TERM | right; exact C37 | unfold INT_MAX; lia | unfold INT_MAX; lia | ]).
      intros a1 a2.
      zs. br K1.
      destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. br K2. clear FLC.
      zs. zs. zs. zs.
      p2_ileave. eapply implAM_bind.
      { eapply (out_callq rfmt); try exact HS; try exact ST; try exact MI;
          try match goal with |- munch _ m0 _ => hypMU | |- wmono _ m0 _ => hypWM | |- rclean _ _ => assumption | |- rrng _ _ => assumption end.
        - apply bytes_at_nil_g; zl.
        - constructor.
        - reflexivity.
        - rewrite ssp_cells_eq. split; [exact SSP1 | exact SSP2].
        - lia. - zl. - change (zlength (@nil Z)) with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z; zl. - change
          (zlength (@nil Z)) with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z; zl. - change (zlength (@nil Z))
          with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z; zl. - change (zlength (@nil Z)) with 0%Z; change
          (Z.of_nat (length (@nil Z))) with 0%Z; zbl.
        - change (zlength (@nil Z)) with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z; zl.
        - change (zlength (@nil Z)) with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z. inreg_side. - change
          (zlength (@nil Z)) with 0%Z; change (Z.of_nat (length (@nil Z))) with 0%Z. rng_side. }
      cbv beta. intros [] st'. (post_call segs m; p2_ssp_split). rename MI0 into MI.
      p2_ienter.
      zs. zs. br K3.
      stmt HS_DIR as NXD.
      jump (eapply NXD with (i := i) (d := d) (rest := s3)); [p2_mk_finv | unfold p2_lo_cells; exact LOW | lia | zl |
        rewrite <- Es2; exact PD | ].
      intros k4 a2' a3' a4' t1' Hk4 Hrest Ht Hfl Hw Hp. subst s3.
      stmt (HS_CONV fuel IH) as NXC.
      jumpM (eapply NXC with (i4 := k4) (k := k) (c := (cnt + l)%Z) (d := d) (a := a) (args := args'));
        [ p2_mk_finv | unfold p2_lo_cells; exact LOW | exact DIG | exact PAD | exact PC0 | exact APC | lia | exact AOK
        | | | exact FRM | exact FOK | lia | exact Ht | | lia | exact Hw | exact Hp | exact (parse_dir_xp _ _ _ PD) | unfold INT_MAX; lia ].
      + destruct a; try exact I. exact (Forall_inv FPC).
      + destruct a; try exact FPC. exact (Forall_inv_tail FPC).
      + exact (parse_dir_conv_type _ _ _ PD).
  Qed.
  End P_head.
  Section P_dir.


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

  Hypothesis HS_FLAGS : p2_S_FLAGS.
  Hypothesis HS_WIDTH : p2_S_WIDTH.
  Hypothesis HS_PREC : p2_S_PREC.
  Hypothesis HS_STATE : p2_S_STATE.

  Lemma L_DIR_g : p2_S_DIR.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots
    nla nlt HF LO RG_stk RG_fmt HS_FLAGS HS_WIDTH HS_PREC HS_STATE ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS;
    @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo;
    @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_fmt; @HS_FLAGS; @HS_WIDTH; @HS_PREC;
    @HS_STATE; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q i d rest pfx s2s za pl plp alo ahi j128 _
           FI LOW Hi Hi1 PD HK.
    pose proof FI as FI'. p2_dest_finv FI. pose proof LOW as LOW'. unfold p2_lo_cells in LOW.
    pose proof (parse_dir_shape _ _ _ PD) as (POSN & SH).
    destruct (parse_flags (p2_sfx (i + 1)) 0) as [fl s1] eqn:PF.
    destruct SH as (Efl & c1' & s1b & Es1 & N42 & s2 & G & c2 & s2b & Es2 & PX).
    destruct (parse_flags_suffix _ _ _ _ PF) as (n1 & Hs1 & Hn1). rewrite sfx_skipn_g in Hs1 by lia. set (k1 := (i + 1 +
      Z.of_nat n1)%Z) in Hs1.
    rewrite Hs1 in Es1. destruct (sfx_cons_inv_g fmt k1 c1' s1b ltac:(lia) Es1) as (Hk1 & Ec1' & Es1b).
    destruct (getint_suffix _ _ _ _ G) as (n2 & Hs2 & Hn2). rewrite Hs1, sfx_skipn_g in Hs2 by lia. set (k2 := (k1 +
      Z.of_nat n2)%Z) in Hs2.
    rewrite Hs2 in Es2. destruct (sfx_cons_inv_g fmt k2 c2 s2b ltac:(lia) Es2) as (Hk2 & Ec2 & Es2b).
    assert (Hi1' : (i + 1 < zlength fmt)%Z) by zl.
    rewrite (sfx_cons_g fmt (i + 1)) in POSN, PF by zl.
    assert (POSTFLAGS : forall (t0 t1 a3 a4 a5 a6 a7 : word),
      evtF segs RNG Q
        (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) a3 a4 a5 a6 a7
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (s_printf_core + 0x228)) fc None m (seg_rom segs))).
    { intros t0 t1 a3 a4 a5 a6 a7.
      pose proof (parse_flags_range (p2_sfx (i + 1)) 0 ltac:(zbl)) as FLR. rewrite (sfx_cons_g fmt (i + 1)), PF in FLR
        by zl. cbn [fst] in FLR.
      stmt HS_WIDTH as NXW. jump (eapply NXW with (k1 := k1) (w := d_w d) (s2 := s2); [exact FI' | exact LOW' | lia | rewrite <- Hs1; exact G | rewrite Hs2, Es2; discriminate | ]).
      intros k2' t0' t1' a1' a3' a4' a5' a6' a7' Hk2' Hs2' Hnd Hw.
      assert (k2' = k2).
      { pose proof (sfx_length_g fmt k2 ltac:(zl)) as L1. pose proof (sfx_length_g fmt k2' ltac:(zl)) as L2. rewrite <-
        Hs2', Hs2 in L2. lia. }
      subst k2'.
      stmt HS_PREC as NXP. jump (eapply NXP with (k2 := k2) (p := d_p d) (xp := d_xp d) (k3 := (if d_xp d then k2 + 1 + Z.of_nat (length s2b) - Z.of_nat (length rest) - 1 else k2)%Z);
              [exact FI' | exact LOW' | lia | | ]).
      { destruct PX as [(N46 & Hp & Hxp & Ht & Hrest & CT) | (E46 & Hxp & c3 & s3b & Es2bq & N42q & s3 & G2 & Es3 & CT)].
        - left. rewrite <- Ec2, Hxp. repeat split; try assumption; reflexivity.
        - right. rewrite Hxp. rewrite Es2b in Es2bq. destruct (sfx_cons_inv_g fmt (k2 + 1) c3 s3b ltac:(lia) Es2bq) as
          (Hk21 & Ec3 & Es3b).
          destruct (getint_suffix _ _ _ _ G2) as (n3 & Hs3 & Hn3). rewrite Es2b, sfx_skipn_g in Hs3 by lia.
          rewrite Hs3 in Es3.
          assert (Hk30 : (0 <= k2 + 1 + Z.of_nat n3)%Z) by (subst k1 k2; lia).
          destruct (sfx_cons_inv_g fmt (k2 + 1 + Z.of_nat n3) (d_t d) rest Hk30 Es3) as (Hk3 & Et & Erest).
          assert (EK : (k2 + 1 + Z.of_nat (length s2b) - Z.of_nat (length rest) - 1 = k2 + 1 + Z.of_nat n3)%Z).
          { rewrite Es2b, Erest. pose proof (sfx_length_g fmt (k2 + 1) ltac:(zl)). pose proof (sfx_length_g fmt (k2 + 1
            + Z.of_nat n3 + 1) ltac:(zl)). unfold zlength in *. lia. }
          rewrite EK. split; [congruence|]. split; [reflexivity|]. split; [zl|]. split; [rewrite <- Ec3; exact N42q|].
          split; [rewrite <- Es2b, <- Hs3; exact G2 | zl]. }
      intros a1q a3q a4q Hp.
      destruct PX as [(N46 & Hpq & Hxp & Ht & Hrest & CT) | (E46 & Hxp & c3 & s3b & Es2bq & N42q & s3 & G2 & Es3 & CT)].
      - rewrite Hxp. cbn [Z.b2z].
        stmt HS_STATE as NXS. jump (eapply NXS with (k3 := k2) (ty := d_ty d); [exact FI' | zl | rewrite <- Ec2; exact CT | ]).
        intros a2q a3q2. rewrite Hxp in HK. cbn [Z.b2z] in HK.
        jump (apply (HK (k2 + 1)%Z); [zl | rewrite Hrest, Es2b; reflexivity | replace (k2 + 1 - 1)%Z with k2 by lia; rewrite <- Ec2, Ht; reflexivity | lia | lia | lia]).
      - rewrite Hxp. cbn [Z.b2z]. rewrite Es2b in Es2bq. destruct (sfx_cons_inv_g fmt (k2 + 1) c3 s3b ltac:(lia) Es2bq)
        as (Hk21 & Ec3 & Es3b).
        destruct (getint_suffix _ _ _ _ G2) as (n3 & Hs3 & Hn3). rewrite Es2b, sfx_skipn_g in Hs3 by lia.
        rewrite Hs3 in Es3.
        assert (Hk30 : (0 <= k2 + 1 + Z.of_nat n3)%Z) by (subst k1 k2; lia).
        destruct (sfx_cons_inv_g fmt (k2 + 1 + Z.of_nat n3) (d_t d) rest Hk30 Es3) as (Hk3 & Et & Erest).
        assert (EK : (k2 + 1 + Z.of_nat (length s2b) - Z.of_nat (length rest) - 1 = k2 + 1 + Z.of_nat n3)%Z).
        { rewrite Es2b, Erest. pose proof (sfx_length_g fmt (k2 + 1) ltac:(zl)). pose proof (sfx_length_g fmt (k2 + 1 +
          Z.of_nat n3 + 1) ltac:(zl)). unfold zlength in *. lia. }
        rewrite EK.
        stmt HS_STATE as NXS. jump (eapply NXS with (k3 := (k2 + 1 + Z.of_nat n3)%Z) (ty := d_ty d); [exact FI' | zl | rewrite <- Et; exact CT | ]).
        intros a2q a3q2. rewrite Hxp in HK. cbn [Z.b2z] in HK.
        jump (apply (HK (k2 + 1 + Z.of_nat n3 + 1)%Z); [zl | exact Erest | replace (k2 + 1 + Z.of_nat n3 + 1 - 1)%Z with (k2 + 1 + Z.of_nat n3)%Z by lia; symmetry; exact Et | lia | lia | lia]). }
    assert (FL34 : forall (a3 a4 a5 : word), evtF segs RNG Q
      (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 (znth fmt (i + 1))) (Z_to_bv 64 (A + i + 1)) a3 a4 a5 (Z_to_bv 64 1) x17
               x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          Ft (Z_to_bv 64 (s_printf_core + 0x198)) fc None m (seg_rom segs))).
    { intros a3q a4q a5q. pose proof (fmt_rng_g (i + 1) ltac:(zl)) as RG.
      assert (NOFLAG : flag_bit (znth fmt (i + 1)) = None -> fl = 0%Z /\ k1 = (i + 1)%Z).
      { intros NF. rewrite (parse_flags_cons_none _ _ _ NF) in PF. injection PF as Efl0 Es1q. split; [congruence|].
        pose proof (sfx_length_g fmt k1 ltac:(zl)) as L1. pose proof (sfx_length_g fmt (i + 1) ltac:(zl)) as L2.
        rewrite (sfx_cons_g fmt (i + 1)) in L2 by zl. rewrite Es1q, Hs1 in L2. lia. }
      zs. zs. zs. brf K2.
      -
        assert (NF : flag_bit (znth fmt (i + 1)) = None).
        { destruct (flag_bit (znth fmt (i + 1))) eqn:E; [|reflexivity]. exfalso.
          pose proof (flag_bit_range (znth fmt (i + 1)) ltac:(congruence)) as R. rewrite land_M64_id in K2 by lia. lia. }
        destruct (NOFLAG NF) as [Efl0 Ek1].
        zs. zs. zs. brf K3. { exfalso. apply N42. rewrite Ec1', Ek1. exact K3. }
        jump (apply POSTFLAGS).
      - assert (Hc : (32 <= znth fmt (i + 1) < 64)%Z) by (apply (proj1 (sp_test _ RG)); lia).
        rewrite (land_M64_id (znth fmt (i + 1) + -32)) in * by lia.
        zs. zs. zs. zs. zs. brf K3.
        +
          change (Z.land (bv_swrap 32 (Z.shiftl 1 ((znth fmt (i + 1) + -32) mod 32))) 18446744073709551615) with (flagw (znth fmt (i + 1))) in K3.
          assert (NF : flag_bit (znth fmt (i + 1)) = None) by (apply (proj1 (flag_none _ Hc)); lia).
          destruct (NOFLAG NF) as [Efl0 Ek1].
          zs. zs. brf K4; [ jump (apply POSTFLAGS) | exfalso; apply N42; rewrite Ec1', Ek1; exact K4 ].
        +
          change (Z.land (bv_swrap 32 (Z.shiftl 1 ((znth fmt (i + 1) + -32) mod 32))) 18446744073709551615) with (flagw (znth fmt (i + 1))) in K3.
          destruct (flag_bit (znth fmt (i + 1))) as [b|] eqn:E.
          2:{ exfalso. apply (proj2 (flag_none _ Hc)) in E. lia. }
          pose proof (flag_some _ _ Hc E) as [Hfw Hb].
          rewrite (parse_flags_cons_some _ _ _ _ E) in PF.
          zs.
          stmt HS_FLAGS as NXF. jump (eapply NXF with (p := (i + 1)%Z) (k := 1%Z) (fl := 0%Z) (b := b) (FL := fl) (s1 := s1);
                 [exact FI' | lia | zbl | zl | rewrite unsigned_lit_land; exact Hfw | zbl | lia | rewrite Z.lor_0_l;
                   exact PF | rewrite Hs1, Es1; discriminate | ]).
          intros k' c' a3' a4' a5' Hk' Hs1' Hc' HN HFL.
          assert (Ek1 : k' = k1).
          { pose proof (sfx_length_g fmt k1 ltac:(zl)) as L1. pose proof (sfx_length_g fmt k' ltac:(zl)) as L2. rewrite
            <- Hs1', Hs1 in L2. lia. }
          subst k'. subst c'. pose proof (fmt_rng_g k1 ltac:(zl)) as RGk.
          zs. zs. brf K4; [ | exfalso; apply N42; rewrite Ec1'; exact K4 ].
          jump (apply POSTFLAGS). }
    rd_fmt (i + 1)%Z. zs. fix_u8 (i + 1)%Z. zs. zs. zs. zs. zs. brf K.
    - zs. zs. apply FL34.
    - assert (DG : is_digit (znth fmt (i + 1)) = true) by (apply (proj1 (digit_test _ RG)); lia).
      assert (Hi2 : (i + 2 < zlength fmt)%Z).
      { destruct (Z.lt_ge_cases (i + 2) (zlength fmt)); [assumption|]. exfalso.
        rewrite (sfx_nil_g fmt (i + 1 + 1)) in POSN by lia. rewrite DG in POSN. discriminate. }
      replace (i + 1 + 1)%Z with (i + 2)%Z in POSN by lia.
      rewrite (sfx_cons_g fmt (i + 2)) in POSN by zl. rewrite DG in POSN. cbn [andb] in POSN. apply Z.eqb_neq in POSN.
      rd_fmt (i + 2)%Z. zs. fix_u8 (i + 2)%Z. zs. zs. zs. zs. br K1. apply FL34.
  Qed.
  End P_dir.
  Section P_intc2.


  Local Ltac body_reg_stk := exists rstk; split; [ exact RC_stk | split; [ inreg_side | exact RR_stk ] ].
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

  Lemma L_INTC2_g : p2_S_INTC2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI RSK RG_stk RR_stk RC_stk HS_TAIL implAM_from_evt ZCP ZOKP
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @RNG; @rstk; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @RSK; @RG_stk; @RR_stk; @RC_stk; @HS_TAIL; @KH; @RG_img; @implAM_from_evt;
      @ZCP; @ZOKP; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p argi prefix body BA PFXA s2s za plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK BODY BRNG BEND BLEN HPFX PRNG PF0 PF1 PL2 PFlo PFhi Hi4 Hfl Hw Hp Hc Hargi.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (zb_length body) as LB.
    set (n := Z.of_nat (length body)) in *.
    stmt (HS_TAIL fuel HH) as NX.
    p2_ienter.
    zs. zs. brf K1.
    -
      replace (argi =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb]. rewrite ?if_false_Z, ?Z.add_0_r.
      zs. zs. zs. zs. replace (argi <? 1)%Z with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z]. rewrite ?Z.add_0_r.
      zs. brf K2; [ | zs ]; zs; zs.
      all: jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := Z.max p n) (prefix := prefix) (body := body) (BA := BA) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK | exact BODY | exact BRNG
        | unfold p2_body_loc; zl | zl | unfold INT_MAX; zl | body_reg_stk | rng_side | exact HPFX | exact PRNG | lia |
          zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | unfold INT_MAX; lia ].
    -
      replace (argi =? 0)%Z with true by (symmetry; apply Z.eqb_eq; zbl). cbn [andb]. rewrite ?if_true_Z.
      zs. brf K3.
      +
        assert (Hp0 : p <> 0%Z) by (intros E; apply K3; apply (proj2 (landM64_zero p ltac:(zbl))); exact E).
        replace (p =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hp0).
        zs. zs. zs. zs. replace (argi <? 1)%Z with true by (symmetry; apply Z.ltb_lt; zbl). cbn [Z.b2z].
        zs. brf K2; [ | zs ]; zs; zs.
        all: jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := Z.max p (n + 1)) (prefix := prefix) (body := body) (BA := BA) (PFXA := PFXA));
          [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
            FRM | exact FOK | exact BODY | exact BRNG
          | unfold p2_body_loc; zl | zl | unfold INT_MAX; zl | body_reg_stk | rng_side | exact HPFX | exact PRNG | lia |
            zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | unfold INT_MAX; lia ].
      +
        assert (Hp0 : p = 0%Z) by (apply (proj1 (landM64_zero p ltac:(lia))); exact K3).
        replace (p =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact Hp0).
        zs. zs. zs.
        jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (prefix := prefix) (body := []) (BA := (q + -368)%Z) (PFXA := PFXA));
          [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
            FRM | exact FOK
          | apply bytes_at_nil_g; lia | apply Forall_nil
          | unfold p2_body_loc; zl | zl | unfold INT_MAX; zl | body_reg_stk | rng_side | exact HPFX | exact PRNG | lia |
            zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; zbl | unfold INT_MAX; lia ].
  Qed.
  End P_intc2.
  Section P_t1.


  Local Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Local Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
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
  Local Ltac out_call_with_t1 r :=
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
  Local Tactic Notation "out_call_t1" constr(r) := out_call_with_t1 r.
  Local Tactic Notation "out_call_t1" := out_call_with_t1 rfmt.

  Hypothesis HS_T2 : p2_S_T2.

  Lemma L_T1_g : p2_S_T1.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F
    RR_stk RC_stk HS_T2 env_now implAM_bind implAM_from_evt implAM_unr_l memset_callZ out_callq rc_now rclean_shclean
    ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZORD ZIMG. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @RNG; @rstk; @ra;
    @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RG_stk;
    @RG_img; @RG_F; @RR_stk; @RC_stk; @HS_T2; @env_now; @implAM_bind; @implAM_from_evt; @implAM_unr_l; @memset_callZ;
    @out_callq; @rc_now; @rclean_shclean; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw Hfl0.
    pose proof TI as TI'. p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    unfold mpad at 1. unfold LEFT_ADJ, ZERO_PAD. change (Z.lor 8192 65536) with 73728%Z.
    replace (Z.land fl 73728 =? 0)%Z with true by (rewrite Hfl0; reflexivity). cbn [negb orb].
    p2_ienter. zs. zs. brf K2.
    -
      rewrite (proj2 (Z.leb_le _ _)) by lia.
      stmt (HS_T2 fuel HH) as NX2.
      jumpM (eapply NX2 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
        [ exact TI' | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
    - rewrite (proj2 (Z.leb_gt _ _)) by lia.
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
      destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. zs. br K5. clear FLC.
      zs. zs. zs. zs.
      pose proof (proj2 (proj1 PADa)) as SRC. cbn [cells_bytes cbytes app] in SRC. rewrite app_nil_r in SRC.
      out_call_t1 rstk.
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
      stmt (HS_T2 fuel HH) as NX2.
      jumpM (eapply NX2 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
        [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_t1.
End PrintfCore.
End CANSEC3.
End PCore2.
End PrintfCoreWalk2.

Module PrintfCoreWalk4.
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

Module PCore4.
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
  Notation p2_sfx := (p2_sfx fmt).
  Local Notation p2_W := (PrintfCoreKit.PCore.p2_W Fp B BS q lo AP).
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Hypothesis env_now : forall m, munch p2_W m0 m -> wmono segs m0 m -> ashenv m.
  Hypothesis rc_now : forall r m, rclean m0 r -> munch p2_W m0 m -> wmono segs m0 m -> rclean m r.
  Notation FPv := (Z_to_bv 64 Fp).
  Local Notation p2_Fokd := (PrintfCoreKit.PCore.p2_Fokd).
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
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
  Local Notation xdigits_read_g := (PrintfCoreKit.PCore.xdigits_read_g (segs:=segs) s_xdigits xdigits_bytes).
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
  Local Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn,
    ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Local Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Local Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Local Ltac p2_out_ret m :=
    let st' := fresh "st" in intros [] st'; (post_call segs m; p2_ssp_split);
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    p2_ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Local Ltac p2_fix_rsegs := idtac.
  Local Notation p2_S_SCAN := (PrintfCoreKit.PCore.p2_S_SCAN (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation p2_S_DIR := (PrintfCoreKit.PCore.p2_S_DIR (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_body_loc := (PrintfCoreKit.PCore.p2_body_loc Fp B BS q lo).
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
  Local Notation p2_S_T3 := (PrintfCoreKit.PCore.p2_S_T3 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T2 := (PrintfCoreKit.PCore.p2_S_T2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_INTC := (PrintfCoreKit.PCore.p2_S_INTC (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_dloop_post := (PrintfCoreKit.PCore.p2_dloop_post (segs:=segs) s_printf_core q gp tp).
  Local Notation p2_S_DLOOP := (PrintfCoreKit.PCore.p2_S_DLOOP (segs:=segs) s_printf_core ctx_all RNG q gp tp).
  Local Notation p2_S_FMTU2 := (PrintfCoreKit.PCore.p2_S_FMTU2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_FMTU := (PrintfCoreKit.PCore.p2_S_FMTU (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_xloop_post := (PrintfCoreKit.PCore.p2_xloop_post (segs:=segs) s_printf_core q gp tp).
  Local Notation p2_S_XLOOP := (PrintfCoreKit.PCore.p2_S_XLOOP (segs:=segs) s_printf_core ctx_all RNG q gp tp).
  Local Notation p2_S_EXIT1 := (PrintfCoreKit.PCore.p2_S_EXIT1 (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0
    m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_P1 := (PrintfCoreKit.PCore.p2_S_P1 (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt
    AP VA slots nla nlt).
  Local Notation p2_S_PRO := (PrintfCoreKit.PCore.p2_S_PRO (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt
    AP VA slots nla nlt).
  Section P_pro.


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


  Lemma L_PRO_g : p2_S_PRO.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA
    slots nla nlt LO GLO QHI HA HAP HVA RG_stk RG_img ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard
    ZRG_s___stack_chk_guard ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e;
    @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla;
    @nlt; @LO; @GLO; @QHI; @HA; @HAP; @HVA; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @SINK; @ssp_cells_eq; @ZCP; @ZOKP;
    @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZORD]).
    p2_ord.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 f Q _ ST0 MI0 BY0 VAA0 SSP0 Hf CONT.
    unfold PC_DEPTH in LO, GLO. unfold zlength in *.
    rewrite ssp_cells_eq in SSP0; destruct SSP0 as [SSP1 SSP2]. idtac. p2_fix_rsegs.
    pose proof (zb_length fmt) as LZB. pose proof (u64s_length slots) as LU. unfold printf_core_c.S_PRO.va_area in VAA0.
    pose proof (munch_refl [(q + -544, q)]%Z m0) as MU. pose proof (wmono_refl segs m0) as WM.
    pose proof ST0 as ST.
    carve_frame 112%nat ST. rename FR into FRhi.
    destruct (stk_split segs _ lo (q + -432) (q + -112) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
    carve_frame 72%nat ST. rename FR into FRmid.
    do 43 zs.
    carve_frame 40%nat ST. rename FR into FRa.
    lazymatch type of STP with stk _ ?mm _ _ =>
      destruct (stk_carve segs mm (q + -432) (q + -112) 320 STP ltac:(lia)) as [_ [jB FRb]] end.
    replace (q + -112 - Z.of_nat 320)%Z with (q + -432)%Z in FRb by lia.
    lazymatch type of FRa with rw_cells _ _ _ [CB 40 ?ja] => set (jA := ja) in FRa; clearbody jA end.
    lazymatch type of FRmid with rw_cells _ ?mm _ ?cm =>
      assert (LOWa : rw_cells segs mm (q + -544) ([CB 40 jA] ++ (cm ++ [CB 320 jB])))
        by (apply (proj2 (rw_cells_app segs _ _ _ _)); split; [exact FRa|]; cbn [cells_size csize Nat.add];
            replace (q + -544 + Z.of_nat 40)%Z with (q + -504)%Z by lia;
            apply (proj2 (rw_cells_app segs _ _ _ _)); split; [exact FRmid|]; cbn [cells_size csize Nat.add];
            replace (q + -504 + Z.of_nat 72)%Z with (q + -432)%Z by lia; exact FRb) end.
    cbn [app] in LOWa. clear FRa FRmid FRb.
    apply (rw_cells_split_CB segs _ _ [_;_;_;_;_;_;_;_;_;_] 320 _ [] [16; 24; 24; 256]%nat) in LOWa; [ | cbn; zbl ].
    cbn [mk_CB_cells app] in LOWa.
    apply (rw_cells_split_CB segs _ _ [] 40 _ _ [8; 8; 8; 8; 8]%nat) in LOWa; [ | cbn; zbl ].
    cbn [mk_CB_cells app] in LOWa.
    apply (rw_cells_split_CB segs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] 16 _ _ [8; 8]%nat) in LOWa; [ | cbn; zbl ].
    cbn [mk_CB_cells app] in LOWa.
    do 7 c8ify LOWa.
    apply (proj1 (rw_cells_app segs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in LOWa. destruct LOWa as [LOW DP]. cbn
      [cells_size csize Nat.add app] in DP.
    apply (proj1 (rw_cells_app segs _ _ [_] _)) in DP. destruct DP as [DIG PAD]. cbn [cells_size csize Nat.add app] in
      PAD.
    replace (q + -544 + Z.of_nat 152)%Z with (q + -392)%Z in DIG by lia.
    replace (q + -544 + Z.of_nat 152 + Z.of_nat 24)%Z with (q + -368)%Z in PAD by lia.
    eapply CONT; [ | exact MU | exact LOW | exact DIG | exact PAD ].
    unfold p2_finv, p2_W, p2_hi_cells, printf_core_c.S_PRO.va_area.
    split; [assumption|]. split; [eapply munch_weaken; [|exact MU]; unfold sub_fp; cbn [outside]; intros; lia|]. split; [exact WM|].
    split; [exact FRhi|]. split; [exact ST|]. split; [exact BY0|]. split; [exact VAA0|]. split; [exact SSP1|exact SSP2].
  Qed.
  End P_pro.
  Section P_dloop.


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


  Lemma L_DLOOP_g : p2_S_DLOOP.
  Proof using RNG q gp tp lo LO GLO QHI RG_stk ZCP ZOKP ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@RNG; @q; @gp; @tp; @lo; @LO; @GLO; @QHI; @RG_stk; @RC_stk; @RR_stk; @KH; @RG_img; @SINK;
    @ZCP; @ZOKP; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m x.
    remember (Z.to_nat x) as nx eqn:Enx. revert x Enx x11 x12 x13 x23 m.
    induction nx as [nx IH] using lt_wf_ind.
    intros x Enx x11 x12 x13 x23 m j ds _ MI DIG Hx Hj ->.
    unfold PC_DEPTH in LO, GLO.
    pose proof (munch_refl [(q + -392, q + -368)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof (dec_digits_step x ltac:(lia)) as DS.
    pose proof (Z.div_pos x 10 ltac:(lia) ltac:(zbl)) as Q0.
    pose proof (Z.mod_pos_bound x 10 ltac:(zbl)) as R0.
    assert (Q1 : (x / 10 < 1844674407370955162)%Z) by (apply Z.div_lt_upper_bound; zbl).
    assert (LD : (2 <= zlength (dec_digits x))%Z).
    { rewrite DS. unfold zlength. rewrite length_app. cbn [length].
      destruct (Z.lt_ge_cases (x / 10) 10).
      - rewrite dec_digits_small by lia. cbn. zbl.
      - rewrite (dec_digits_step (x / 10)) by lia. rewrite length_app. cbn [length]. lia. }
    pose proof (rw_CB_length_g _ _ _ _ DIG) as LDS.
    zs. zs. zs. zs. zs.
    rewrite (land_W64_small (Z.shiftr (x * 14757395258967641293) 64)) by (rewrite Z.shiftr_div_pow2 by zbl; split;
      [apply Z.div_pos; zbl | apply Z.div_lt_upper_bound; zbl]).
    rewrite div10_magic by lia. zs. zs. zs.
    replace (bv_swrap 32 (x - x / 10 * 10)) with (x mod 10)%Z by (rewrite swrap32_small by lia; lia).
    rewrite (land_W64_small (x mod 10)) by lia. rewrite lor48_digit by lia.
    set (c := (48 + x mod 10)%Z) in *.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DIG) as DA.
    pose proof (u8arr_store_ok segs _ _ _ (j - 1)%Z (wa (q + -392 + j + -1)) DA ltac:(rewrite LDS; lia) ltac:(f_equal;
      lia)) as SOK.
    zs. zs. rewrite le1_small by lia. replace (q + -392 + j + -1)%Z with (q + -392 + (j - 1))%Z by lia.
    pose proof (u8arr_write segs _ _ _ (j - 1)%Z (Z_to_bv 8 c) DA ltac:(rewrite LDS; lia)) as DA2. clear DA.
      StepF.store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DIG1. rewrite upd_length, LDS in DIG1.
    zs. zs. brf K.
    -
      eapply evtF_mono.
      { eapply (IH (Z.to_nat (x / 10)) ltac:(lia) (x / 10)%Z eq_refl); [ exact MI | exact DIG1 | lia | | reflexivity ].
        rewrite DS in Hj. unfold zlength in *. rewrite length_app in Hj. cbn [length] in Hj. lia. }
      cbv beta. intros ms' P. destruct P as (a2' & a3' & xq & W' & m' & -> & MU' & WM' & MI' & DIG' & Hxq & HD & HW).
      unfold p2_dloop_post. exists a2', a3', xq, (W' ++ [c]), m'.
      assert (EL : zlength (W' ++ [c]) = (zlength W' + 1)%Z) by (unfold zlength; rewrite length_app; cbn [length]; lia).
      rewrite EL.
      split; [ mseq | ].
      split; [ eapply munch_trans; [exact MU | exact MU'] | ].
      split; [ eapply wmono_trans; [exact WM | exact WM'] | ].
      split; [ exact MI' | ].
      split.
      { replace (firstn (Z.to_nat (j - (zlength W' + 1))) ds ++ zb (W' ++ [c]) ++ skipn (Z.to_nat j) ds)
          with (firstn (Z.to_nat (j - 1 - zlength W')) (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c)) ++ zb W' ++ skipn (Z.to_nat (j - 1)) (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c))); [exact DIG'|].
        rewrite upd_firstn_part by (rewrite LDS; unfold zlength in *; lia). rewrite upd_skipn_at by (rewrite LDS; lia).
        replace (Z.to_nat (j - 1 - zlength W')) with (Z.to_nat (j - (zlength W' + 1))) by lia.
        replace (S (Z.to_nat (j - 1))) with (Z.to_nat j) by lia.
        rewrite zb_app, <- !app_assoc. reflexivity. }
      split; [ exact Hxq | ]. split; [ rewrite DS, HD; reflexivity | ]. unfold zlength in *. lia.
    -
      zs. apply evtF_done.
      unfold p2_dloop_post. eexists (Z_to_bv 64 x), (Z_to_bv 64 c), (x / 10)%Z, [c], _.
      split; [ mseq | ].
      split; [ exact MU | ]. split; [ exact WM | ]. split; [ exact MI | ].
      split.
      { replace (firstn (Z.to_nat (j - zlength [c])) ds ++ zb [c] ++ skipn (Z.to_nat j) ds) with (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c)); [exact DIG1|].
        rewrite upd_firstn_skipn by (rewrite LDS; lia). cbn [zb map app zlength length Z.of_nat Pos.of_succ_nat].
        replace (Z.to_nat (j - 1)) with (Z.to_nat (j - 1)) by reflexivity.
        replace (S (Z.to_nat (j - 1))) with (Z.to_nat j) by lia. reflexivity. }
      split; [ lia | ]. split; [ rewrite DS, dec_digits_small by lia; reflexivity | ]. zl.
  Qed.
  End P_dloop.
  Section P_fmtu.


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

  Hypothesis HS_FMTU2 : p2_S_FMTU2.
  Hypothesis HS_DLOOP : p2_S_DLOOP.

  Lemma L_FMTU_g : p2_S_FMTU.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA RG_stk HS_FMTU2 HS_DLOOP implAM_from_evt ZCP
    ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZORD.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_FMTU2; @HS_DLOOP; @RC_stk; @RR_stk;
      @KH; @RG_img; @implAM_from_evt; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD]).
    p2_ord.
    intros fuel HH x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp x prefix PFXA pfx s2s za plp ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC FRM FOK HPFX PRNG PF0 PF1 PL2 PFlo PFhi Hi4 Hfl Hw Hc XP Hx.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (rw_CB_length_g _ _ _ _ DIG) as LDS.
    pose proof (dec_digits_length x) as LDX.
    stmt (HS_FMTU2 fuel HH) as NX.
    p2_ienter.
    zs. zs. zs. brf K.
    -
      zs.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x := x)
        (d := x) (jj := 24%Z) (p2_W := []) (prefix := prefix) (PFXA := PFXA) (pre := digs));
        [ p2_mk_finv | exact LOW | rewrite app_nil_r; exact DIG | zl | zbl
        | destruct (Z.eq_dec x 0) as [-> | NZ]; [left; split; [reflexivity|]; split; [reflexivity|]; apply dec_digits_0 | right; split; [lia|]; apply dec_digits_small; lia]
        | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
    -
      zs.
      stmt HS_DLOOP as NL.
      callx (eapply NL with (j := 24%Z) (ds := digs); [ exact MI | exact DIG | lia | unfold zlength; lia | f_equal; lia ]).
      destruct_ands POST.
      match goal with H : rw_cells _ _ (q + -392)%Z [CB 24 ?l] |- _ => rewrite (skipn_all2 digs) in H by (rewrite LDS;
        zbl); rewrite app_nil_r in H; rename H into DIG' end.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (x := x) (prefix := prefix) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG' | unfold zlength in *; rewrite length_firstn, LDS; lia | unfold zlength in
          *; lia
        | right; split; [assumption | assumption]
        | exact PAD | | exact APC | lia | exact AOK | exact FPC | exact FRM | exact FOK
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
      match goal with H : SINK _ _ |- _ => exact H end.
  Qed.
  End P_fmtu.
  Section P_fmtu2.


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

  Lemma L_FMTU2_g : p2_S_FMTU2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_INTC implAM_from_evt ZCP ZOKP
    ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s__ZN6__asanL17kSuppressionTypesE
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @ra; @q; @gp; @tp; @s0e;
      @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
      @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_INTC; @RC_stk; @RR_stk; @KH;
      @RG_img; @implAM_from_evt; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
      @ZRG_s__ZN6__asanL17kSuppressionTypesE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 Ft fc m st i4 k c args fl w p xp x d jj p2_W
      prefix PFXA pfx s2s za plp ahi j128 pre pad _
           FI LOW DIG Hjj Hjj1 HD PAD HS APC Hk AOK FPC FRM FOK HPFX PRNG PF0 PF1 PL2 PFlo PFhi Hi4 Hfl Hw Hc XP Hx.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. unfold p2_lo_cells in LOW.
    pose proof (rw_CB_length_g _ _ _ _ DIG) as LDS. rewrite length_app, zb_length in LDS.
    pose proof (dec_digits_length x) as LDX.
    stmt (HS_INTC fuel HH) as NX.
    p2_ienter.
    zs. zs. brf K1.
    -
      destruct HD as [(Hd0 & -> & DX) | (Hd & DX)]; [|exfalso; lia].
      rewrite app_nil_r in DIG.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := x) (prefix := prefix) (body := dec_digits x) (BA := (q + -368)%Z) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK
        | rewrite DX; apply bytes_at_nil_g; lia | eapply Forall_impl; [|apply dec_digits_range]; cbv beta; intros; lia |
          rewrite DX; zl | rewrite DX; zl
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
    -
      destruct HD as [(Hd0 & -> & DX) | (Hd & DX)]; [exfalso; lia|].
      assert (LW : (Z.of_nat (length p2_W) + 1 <= 20)%Z) by (rewrite DX in LDX; cbn [length] in LDX; lia).
      zs. rewrite lor48_digit by lia. zs.
      pose proof (u8arr_of_rw_cells _ _ _ _ _ DIG) as DA. clear DIG.
      pose proof (u8arr_store_ok segs _ _ _ (jj - 1)%Z (wa (q + -392 + jj + -1)) DA ltac:(rewrite length_app, zb_length;
        unfold zlength in *; lia) ltac:(f_equal; lia)) as SOK.
      zs. rewrite le1_small by lia. replace (q + -392 + jj + -1)%Z with (q + -392 + (jj - 1))%Z by lia.
      pose proof (u8arr_write segs _ _ _ (jj - 1)%Z (Z_to_bv 8 (48 + d)) DA ltac:(rewrite length_app, zb_length; unfold
        zlength in *; lia)) as DA2. clear DA. StepF.store_done.
      assert (EU : upd (pre ++ zb p2_W) (Z.to_nat (jj - 1)) (Z_to_bv 8 (48 + d)) = firstn (Z.to_nat (jj - 1)) pre ++ zb
        ((48 + d)%Z :: p2_W)).
      { rewrite upd_firstn_skipn by (rewrite length_app, zb_length; unfold zlength in *; lia).
        rewrite firstn_app. replace (Z.to_nat (jj - 1) - length pre)%nat with 0%nat by (unfold zlength in *; lia). cbn [firstn]. rewrite app_nil_r.
        replace (S (Z.to_nat (jj - 1))) with (length pre) by (unfold zlength in *; lia). rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
      rewrite EU in DA2.
      pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DIG.
      replace (length (firstn (Z.to_nat (jj - 1)) pre ++ zb ((48 + d)%Z :: p2_W))) with 24%nat in DIG
        by (rewrite length_app, length_firstn, zb_length; cbn [length]; unfold zlength in *; lia).
      pose proof (proj1 DA2) as BODY. apply bytes_at_app in BODY. destruct BODY as [_ BODY].
      rewrite length_firstn in BODY. replace (Z.of_nat (Nat.min (Z.to_nat (jj - 1)) (length pre))) with (jj - 1)%Z in BODY by (unfold zlength in *; lia).
      zs.
      jumpM (eapply NX with (i4 := i4) (k := k) (c := c) (args := args) (fl := fl) (w := w) (p := p) (xp := xp) (argi := x) (prefix := prefix) (body := dec_digits x) (BA := (q + -392 + (jj - 1))%Z) (PFXA := PFXA));
        [ p2_mk_finv | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC | exact
          FRM | exact FOK
        | rewrite DX; exact BODY | eapply Forall_impl; [|apply dec_digits_range]; cbv beta; intros; lia | rewrite DX; zl | rewrite DX; zl
        | exact HPFX | exact PRNG | lia | zl | zl | lia | zl | zl | lia | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ].
  Qed.
  End P_fmtu2.
  Section P_t2.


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
  Local Ltac out_call_with_t2 r :=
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
  Local Tactic Notation "out_call_t2" constr(r) := out_call_with_t2 r.
  Local Tactic Notation "out_call_t2" := out_call_with_t2 rfmt.

  Hypothesis HS_T3 : p2_S_T3.

  Lemma L_T2_g : p2_S_T2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e
    s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA BS0 RPF RG_stk RG_img RG_F RR_fmt RC_fmt
    HS_T3 implAM_bind implAM_from_evt out_callq ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG. ltac2:(PinC.pin_clear
    [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFL; @RNG; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e;
    @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @LO; @GLO; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @RPF; @RG_stk; @RG_img; @RG_F; @RR_fmt; @RC_fmt; @HS_T3; @RC_stk;
    @RR_stk; @implAM_bind; @implAM_from_evt; @out_callq; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard;
    @ZRG_s___stack_chk_guard; @ZRG_s___asan_shadow_memory_dynamic_address;
    @ZORD; @ZIMG]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw.
    pose proof TI as TI'. p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    p2_ienter.
    destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. br K5. clear FLC.
    zs. zs. zs. zs.
    out_call_t2 rfmt.
    1:{ apply HPFX. exact MI. }
    1:{ exact PRNG. }
    1:{ rewrite Hpl. reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ zl. } 1:{ zl. } 1:{ zl. } 1:{ zl. }
    1:{ zl. }
    match goal with |- context [p2_out_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => p2_out_ret mm end.
    stmt (HS_T3 fuel HH) as NX3.
    jumpM (eapply NX3 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
      [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_t2.
  Section P_t5.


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
  Local Ltac out_call_with_t5 r :=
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
  Local Tactic Notation "out_call_t5" constr(r) := out_call_with_t5 r.
  Local Tactic Notation "out_call_t5" := out_call_with_t5 rfmt.

  Hypothesis HS_T6 : p2_S_T6.

  Lemma L_T5_g : p2_S_T5.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F
    m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk RG_F HS_T6 implAM_bind
    implAM_from_evt out_callq ssp_cells_eq ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZORD. ltac2:(PinC.pin_clear [@St;
    @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFL; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e;
    @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO;
    @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @RG_stk; @RG_F; @HS_T6; @RC_stk; @RR_stk; @implAM_bind;
    @implAM_from_evt; @out_callq; @ssp_cells_eq; @ZCP; @ZOKP; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZORD]).
    p2_ord.
    intros fuel HH xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 Ft fc m st k i4 c w wq pq args PFXA fl n pl BA prefix body alo ahi j128 digs pad _
           TI FRM FOK Hc Hw Hwq Hcw.
    pose proof TI as TI'. p2_dest_tinv TI body prefix. cbv delta [p2_tregs].
    p2_ienter.
    destruct (SFL _ _ HS) as (fb & FLC & FB). zs. zs. zs. br K5. clear FLC.
    zs. zs. zs. zs.
    out_call_t5 rb.
    1:{ exact BODY. }
    1:{ exact BRNG. }
    1:{ rewrite Hn. reflexivity. }
    1:{ lia. } 1:{ lia. } 1:{ zl. } 1:{ zl. } 1:{ zl. } 1:{ zl. }
    1:{ zl. }
    match goal with |- context [p2_out_postq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm] => p2_out_ret mm end.
    stmt (HS_T6 fuel HH) as NX6.
    jumpM (eapply NX6 with (k := k) (i4 := i4) (c := c) (w := w) (wq := wq) (pq := pq) (args := args) (PFXA := PFXA) (fl := fl) (n := n) (pl := pl) (BA := BA) (prefix := prefix) (body := body));
      [ p2_mk_tinv | exact FRM | exact FOK | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  End P_t5.
  Section P_xloop.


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


  Lemma L_XLOOP_g : p2_S_XLOOP.
  Proof using RNG q gp tp lo LO GLO QHI RG_stk RG_img xdigits_bytes ZCP ZOKP ZORD ZIMG ZRG_s_xdigits.
    ltac2:(PinC.pin_clear [@RNG; @q; @gp; @tp; @lo; @LO; @GLO; @QHI; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @SINK;
    @xdigits_bytes; @ZCP; @ZOKP; @ZORD; @ZIMG; @ZRG_s_xdigits]).
    p2_ord.
    intros x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m l x.
    remember (Z.to_nat x) as nx eqn:Enx. revert x Enx x12 x13 x23 m.
    induction nx as [nx IH] using lt_wf_ind.
    intros x Enx x12 x13 x23 m j ds _ MI DIG Hx Hl Hj ->.
    unfold PC_DEPTH in LO, GLO.
    pose proof (munch_refl [(q + -392, q + -368)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof (hex_digits_step l x ltac:(lia)) as DS.
    pose proof (Z.div_pos x 16 ltac:(lia) ltac:(zbl)) as Q0.
    pose proof (Z.mod_pos_bound x 16 ltac:(zbl)) as R0.
    assert (Q1 : (x / 16 < 1152921504606846976)%Z) by (apply Z.div_lt_upper_bound; zbl).
    assert (LD : (1 <= zlength (hex_digits l x))%Z) by (rewrite DS; unfold zlength; rewrite length_app; cbn [length]; lia).
    pose proof (rw_CB_length_g _ _ _ _ DIG) as LDS.
    pose proof (hexchar_range 0 (x mod 16)%Z ltac:(zbl) ltac:(lia)) as XR. rewrite Z.lor_0_r in XR.
    pose proof (hexchar_range l (x mod 16)%Z Hl ltac:(lia)) as HR.
    zs. zs. zs. zs.
    replace (Z.land x 15) with (x mod 16)%Z in * by (change 15%Z with (Z.ones 4); rewrite Z.land_ones by zbl;
      reflexivity).
    pose proof (xdigits_read_g _ (x mod 16)%Z MI ltac:(lia)) as RD.
    zs. cbv beta. rewrite (u8_lit_g (znth XDIGITS (x mod 16))) by lia.
    zs. replace (Z.shiftr x 4) with (x / 16)%Z by (rewrite Z.shiftr_div_pow2 by zbl; reflexivity).
    zs. try rewrite (land_W64_small (znth XDIGITS (x mod 16))) by lia.
    set (c := Z.lor (znth XDIGITS (x mod 16)) l) in *.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DIG) as DA.
    pose proof (u8arr_store_ok segs _ _ _ (j - 1)%Z (wa (q + -392 + j + -1)) DA ltac:(rewrite LDS; lia) ltac:(f_equal;
      lia)) as SOK.
    zs. rewrite le1_small by lia. replace (q + -392 + j + -1)%Z with (q + -392 + (j - 1))%Z by lia.
    pose proof (u8arr_write segs _ _ _ (j - 1)%Z (Z_to_bv 8 c) DA ltac:(rewrite LDS; lia)) as DA2. clear DA.
      StepF.store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DIG1. rewrite upd_length, LDS in DIG1.
    zs. zs. brf K.
    -
      eapply evtF_mono.
      { eapply (IH (Z.to_nat (x / 16)) ltac:(lia) (x / 16)%Z eq_refl) with (j := (j - 1)%Z); [ exact MI | exact DIG1 | lia | exact Hl | | f_equal; lia ].
        rewrite DS in Hj. unfold zlength in *. rewrite length_app in Hj. cbn [length] in Hj. lia. }
      cbv beta. intros ms' P. destruct P as (a2' & a3' & m' & -> & MU' & WM' & MI' & DIG' & HW).
      unfold p2_xloop_post. exists a2', a3', m'. cbv zeta.
      assert (EL : zlength (hex_digits l x) = (zlength (hex_digits l (x / 16)) + 1)%Z) by (rewrite DS; unfold zlength; rewrite length_app; cbn [length]; lia).
      rewrite EL.
      split; [ mseq | ].
      split; [ eapply munch_trans; [exact MU | exact MU'] | ].
      split; [ eapply wmono_trans; [exact WM | exact WM'] | ].
      split; [ exact MI' | ].
      split.
      { replace (firstn (Z.to_nat (j - (zlength (hex_digits l (x / 16)) + 1))) ds ++ zb (hex_digits l x) ++ skipn (Z.to_nat j) ds)
          with (firstn (Z.to_nat (j - 1 - zlength (hex_digits l (x / 16)))) (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c)) ++ zb (hex_digits l (x / 16)) ++ skipn (Z.to_nat (j - 1)) (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c))); [exact DIG'|].
        rewrite upd_firstn_part by (rewrite LDS; unfold zlength in *; lia). rewrite upd_skipn_at by (rewrite LDS; lia).
        replace (Z.to_nat (j - 1 - zlength (hex_digits l (x / 16)))) with (Z.to_nat (j - (zlength (hex_digits l (x / 16)) + 1))) by lia.
        replace (S (Z.to_nat (j - 1))) with (Z.to_nat j) by lia.
        rewrite DS, zb_app, <- !app_assoc. reflexivity. }
      unfold zlength in *. lia.
    -
      apply evtF_done. unfold p2_xloop_post. eexists _, _, _. cbv zeta.
      assert (E0 : hex_digits l (x / 16) = []) by (replace (x / 16)%Z with 0%Z by lia; apply hex_digits_0).
      assert (EL : zlength (hex_digits l x) = 1%Z) by (rewrite DS, E0; reflexivity).
      rewrite EL.
      split; [ mseq | ].
      split; [ exact MU | ]. split; [ exact WM | ]. split; [ exact MI | ].
      split.
      { replace (firstn (Z.to_nat (j - 1)) ds ++ zb (hex_digits l x) ++ skipn (Z.to_nat j) ds) with (upd ds (Z.to_nat (j - 1)) (Z_to_bv 8 c)); [exact DIG1|].
        rewrite upd_firstn_skipn by (rewrite LDS; lia). rewrite DS, E0. cbn [zb map app].
        replace (S (Z.to_nat (j - 1))) with (Z.to_nat j) by lia. reflexivity. }
      lia.
  Qed.
  End P_xloop.
  Section P_p1.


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

  Hypothesis HS_SCAN : p2_S_SCAN.
  Hypothesis HS_DIR : p2_S_DIR.
  Hypothesis HS_EXIT1 : p2_S_EXIT1.

  Lemma L_P1_g : p2_S_P1.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA
    slots nla nlt HF LO RG_stk RG_fmt HS_SCAN HS_DIR HS_EXIT1 ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG;
    @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo;
    @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_fmt; @HS_SCAN; @HS_DIR; @HS_EXIT1; @RC_stk;
    @RR_stk; @KH; @RG_img; @GLO; @SINK; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 m pfx s2s za pl plp alo ahi j128 digs pad _
           FI MU1 LOW DIG PAD P1.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *. pose proof LOW as LOW'. unfold p2_lo_cells in LOW.
    stmt HS_EXIT1 as NXE. stmt HS_SCAN as NXS. stmt HS_DIR as NXD.
    unfold pass1_ok in P1. apply andb_true_iff in P1. destruct P1 as [LITB P1]. apply Z.leb_le in LITB. unfold INT_MAX in LITB.
    pose proof (lit_run_sfx_g fmt 0 ltac:(zbl)) as (Hn & Hs1 & LIT & Hlit). change (p2_sfx 0) with fmt in Hn, Hs1, LIT,
      Hlit.
    cbv zeta in Hn, Hs1, LIT, Hlit. unfold zlength in *.
    set (n := Z.of_nat (length (lit_run fmt))) in *.
    rewrite Hs1 in P1. rewrite !Z.add_0_l in *.
    destruct (p2_sfx n) as [|c1 s2] eqn:Es1; [discriminate|].
    destruct (sfx_cons_inv_g fmt n c1 s2 ltac:(lia) Es1) as (Hin & Ec1 & Es2). unfold zlength in Hin.
    pose proof (lit_run_stop fmt c1 s2 Hs1) as C1.
    assert (TERM : (znth fmt n = 0 \/ (znth fmt n = 37 /\ n + 1 < Z.of_nat (length fmt) /\ znth fmt (n + 1) <> 37))%Z
            /\ (znth fmt n <> 0%Z -> exists d rest, parse_dir (p2_sfx (n + 1)) = Some (d, rest))).
    { rewrite <- Ec1. destruct (Z.eqb_spec c1 0) as [E0|E0]; [split; [left; exact E0 | intros X; exfalso; exact (X E0)]|].
      destruct s2 as [|c2 s2q]; [discriminate|].
      destruct (sfx_cons_inv_g fmt (n + 1) c2 s2q ltac:(lia) (eq_sym Es2)) as (Hin1 & Ec2 & Es2q).
      apply andb_true_iff in P1. destruct P1 as [P37 PD]. destruct (Z.eqb_spec c2 37) as [|N37]; [discriminate|].
      split. { right. split; [lia|]. split; [unfold zlength in Hin1; exact Hin1|]. rewrite <- Ec2. exact N37. }
      intros _. rewrite <- Es2. destruct (parse_dir (c2 :: s2q)) as [[d rest]|]; [|discriminate]. exists d, rest. reflexivity. }
    destruct TERM as [TERM PDX].
    zs. zs. zs. br K. zs. rd_fmt 0%Z. rewrite Z.add_0_r in RD. zs. fix_u8 0%Z. zs. fixr. zs. brf K0.
    -
      assert (n = 0)%Z as N0. { destruct (Z.eq_dec n 0); [assumption|]. exfalso. destruct (LIT 0%Z ltac:(lia)) as [X _]. apply X. exact K0. }
      zs. if_lit. zs. zs. if_lit. zs. zs.
      jump (eapply NXE; [exact FI' | exact MU1 | exact LOW' | exact DIG | exact PAD | zbl]).
    -
      jump (eapply NXS with (i := 0%Z) (n := n) (cnt' := 0%Z);
              [ exact FI' | zbl | lia | zl | intros j Hj; rewrite Z.add_0_l; apply LIT; exact Hj | rewrite Z.add_0_l;
                exact TERM
              | destruct (Z.lt_ge_cases 0 n); [left; assumption | right; replace (znth fmt 0) with c1 by (rewrite Ec1; f_equal; lia); destruct C1 as [C1|C1]; [exfalso; apply K0; replace (znth fmt 0) with c1 by (rewrite Ec1; f_equal; lia); exact C1 | exact C1]]
              | unfold INT_MAX; zbl | unfold INT_MAX; lia | ]).
      intros a1 a2. rewrite !Z.add_0_r.
      zs. if_lit. zs. brf K1.
      +
        assert (N0 : n = 0%Z) by lia.
        destruct C1 as [C1|C1]; [exfalso; apply K0; replace (znth fmt 0) with c1 by (rewrite Ec1; f_equal; lia); exact C1|].
        destruct (PDX ltac:(rewrite <- Ec1, C1; zbl)) as (d & rest & PD).
        rewrite N0 in PD.
        jump (eapply NXD with (i := 0%Z) (d := d) (rest := rest); [exact FI' | exact LOW' | zbl | zl | exact PD | ]).
        intros k4 a2' a3' a4' t1' Hk4 Hrest Ht Hfl Hw Hp.
        zs. if_lit. zs. zs.
        jump (eapply NXE; [exact FI' | exact MU1 | exact LOW' | exact DIG | exact PAD | zbl]).
      +
        zs. zs. zs. br K2. zs. rd_fmt n. zs. fix_u8 n. zs. fixr. zs. brf K3.
        *
          zs. if_lit. zs. zs. if_lit. zs. zs.
          jump (eapply NXE; [exact FI' | exact MU1 | exact LOW' | exact DIG | exact PAD | zbl]).
        *
          destruct C1 as [C1|C1]; [exfalso; apply K3; rewrite <- Ec1, C1; reflexivity|].
          destruct (PDX K3) as (d & rest & PD).
          jump (eapply NXS with (i := n) (n := 0%Z) (cnt' := n);
                  [ exact FI' | lia | zbl | zl | intros j Hj; exfalso; lia | rewrite Z.add_0_r; exact TERM
                  | right; rewrite <- Ec1; exact C1 | unfold INT_MAX; lia | unfold INT_MAX; lia | ]).
          intros a1' a2''. rewrite !Z.add_0_r.
          zs. if_lit. zs. if_lit.
          jump (eapply NXD with (i := n) (d := d) (rest := rest); [exact FI' | exact LOW' | lia | zl | exact PD | ]).
          intros k4 a2' a3' a4' t1' Hk4 Hrest Ht Hfl Hw Hp.
          zs. if_lit. zs. zs.
          jump (eapply NXE; [exact FI' | exact MU1 | exact LOW' | exact DIG | exact PAD | zbl]).
  Qed.
  End P_p1.
  Section P_scan.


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


  Lemma L_LOOP1_g : forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 x26 x27 x28 x29 x30 x31 :
    word)
      (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (i n : Z) (Q : machine_state -> Prop) (k : nat) (j : Z),
      p2_finv m ->
      k = Z.to_nat (n - j) -> (0 <= j)%Z -> (j < n \/ (j = n /\ znth fmt (i + n) = 37))%Z ->
      (0 <= i)%Z -> (i + n < zlength fmt)%Z ->
      (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z ->
      (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z ->
      (forall a0, evtF segs RNG Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 (Z_to_bv 64 (A + i + n)) x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 (if (znth fmt (i + n) =? 0)%Z then (s_printf_core + 0xe4) else (s_printf_core + 0xec))) fc
                 None m (seg_rom segs))) ->
      evtF segs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt (i + j))) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i + j)) x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 (s_printf_core + 0xd4)) fc None m (seg_rom segs)).
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF
    RG_fmt ZCP ZOKP ZORD. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @HF; @RG_fmt; @rstk;
    @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK; @rfmt; @ZCP; @ZOKP; @ZORD]).
    p2_ord.
    intros until k. induction k as [|k IH]; intros j FI Hk Hj Hjn Hi Hin LIT TERM HK.
    -
      assert (j = n) by lia. subst j. destruct Hjn as [|[_ T37]]; [lia|].
      p2_dest_finv FI. unfold INT_MAX in *.
      zs. rewrite T37. if_lit. specialize (HK (Z_to_bv 64 37)). rewrite T37, (proj2 (Z.eqb_neq 37 0)) in HK by zbl.
        exact HK.
    - destruct Hjn as [Hjn|[Hjn _]]; [|exfalso; lia].
      pose proof (LIT j ltac:(lia)) as [NZ N37].
      pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *.
      pose proof (fmt_rng_g (i + j) ltac:(unfold zlength in *; lia)) as RG0.
      zs. br K.
      rd_fmt (i + j + 1)%Z. zs. fix_u8 (i + j + 1)%Z. zs. zs.
      destruct (Z.lt_ge_cases (j + 1) n) as [Hlt|Hge].
      +
        pose proof (LIT (j + 1)%Z ltac:(lia)) as [NZ1 _]. replace (i + j + 1)%Z with (i + (j + 1))%Z in * by lia.
        br K1. replace (A + i + j + 1)%Z with (A + i + (j + 1))%Z by lia.
        eapply (IH (j + 1)%Z FI'); try lia; try assumption.
      + assert (j + 1 = n)%Z by lia. replace (i + j + 1)%Z with (i + n)%Z in * by lia.
        replace (A + i + j + 1)%Z with (A + i + n)%Z by lia.
        destruct TERM as [T0 | (T37 & Hn1 & T1)].
        * rewrite T0. if_lit. specialize (HK (Z_to_bv 64 0)). rewrite T0, Z.eqb_refl in HK. exact HK.
        * br K1. eapply (IH n FI'); try lia; try assumption.
  Qed.

  Lemma L_SCAN_g : p2_S_SCAN.
  Proof using Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF
    HA A0 RG_fmt ZCP ZOKP ZRG_g___stack_chk_guard ZORD ZIMG. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RNG; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @m0; @lo; @canary; @A; @fmt; @AP;
    @VA; @slots; @HF; @HA; @A0; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK; @ZCP; @ZOKP;
    @ZRG_g___stack_chk_guard; @ZORD; @ZIMG]).
    p2_ord.
    intros x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m i n cnt' Q _
           FI Hi Hn Hin LIT TERM Hnz Hc Hnc HK.
    pose proof FI as FI'. p2_dest_finv FI. unfold INT_MAX in *.
    assert (NZ0 : znth fmt i <> 0%Z).
    { destruct Hnz as [Hp|H37]; [|rewrite H37; zbl]. pose proof (LIT 0%Z ltac:(lia)) as [X _]. rewrite Z.add_0_r in X.
      exact X. }
    pose proof (fmt_rng_g i ltac:(unfold zlength in *; lia)) as RGi.
    zs. zs. br K.
    eapply evtF_eq; [ | eapply L_LOOP1_g with (i := i) (n := n) (k := Z.to_nat (n - 0)) (j := 0%Z); try exact FI'; try
      zbl; try assumption ].
    { cbv delta [mkR]. rewrite !Z.add_0_r. reflexivity. }
    { destruct Hnz as [Hp|H37]; [left; lia|]. destruct (Z.lt_ge_cases 0 n); [left; lia|]. right. split; [lia|]. replace (i + n)%Z with i by lia. exact H37. }
    intros a0.
    assert (TL : forall a1 a2, evtF segs RNG Q
      (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
          Ft (Z_to_bv 64 (s_printf_core + 0x118)) fc None m (seg_rom segs))).
    { intros a1 a2. zs. replace (A + i + n - (A + i))%Z with n by lia. zs. fixr. zs. br K1. zs. fixr. apply HK. }
    destruct TERM as [T0 | (T37 & Hn1 & T1)].
    - rewrite T0, Z.eqb_refl. zs. zs. apply TL.
    - rewrite T37. cbn [Z.eqb Pos.eqb]. zs. zs. rd_fmt (i + n + 1)%Z. zs. fix_u8 (i + n + 1)%Z. zs. br K1. zs. apply TL.
  Qed.
  End P_scan.
End PrintfCore.
End CANSEC3.
End PCore4.
End PrintfCoreWalk4.

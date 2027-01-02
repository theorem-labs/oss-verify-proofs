(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: poison_core, poison_shadow_spec, poison_core0, poison_shadow_spec0,
   poison_shadow_spec_k, poison_shadow_spec0_k of F_apoison.v, F_apoison0.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 22 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 17-165:
   its definitions, tactics and lemmas, poison_core, poison_shadow_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison0.v (lines 18-178: its
   definitions, tactics and lemmas, poison_core0, poison_shadow_spec0, poison_shadow_spec_k, poison_shadow_spec0_k among
   them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image
   (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/F_memset, AsanW/AKit) dropped, so that this file loads no image;
   imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the names this file used
   from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen (which
   they loaded, for the same effects); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7 section
   lemmas; goals of numerals alone in poison_tail, poison_core, poison_shadow_spec, poison_core0 and
   poison_shadow_spec0 closed by a boolean computation (the tactic zcl_lia) in place of lia. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/PoisonQShared.v,
   SHA-256 3e6ba04c6961e5978c0b7e721a078d77508cb54833356949de5b593773215f44; the end of the image is a variable or a
   field, not a number; without its lists of instruction words, which have a file of their own; a name that holds an
   address says this target's symbol and offset; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; tactics called by another name;
   one tactic under another name. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PoisonQShared.v, SHA-256
   17eced29832371d430870711ada2d65b22ee82d568c63e21f042582c39bec8eb; with the module paths of this target. *)
(* PoisonQShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
Import AsanW.KitCore.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase AsanW.KitCore.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_1_general.
Import C8_1_general.AKit AsanW.KitCore.AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymPlainAnd3More SymRet.
Import SymPlainAnd3More.SymCall SymRet OffsetPairAnd3More.SymZb SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MemsetShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C78_general3And7More.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3CodeAnd17More.
Export P3CodeAnd17More.PoisonQSharedCode.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* zcl_lia closes a closed goal (no evar, no variable) by a boolean over its numerals; any other goal goes to lia. *)
Local Ltac zcl_lia :=
  lazymatch goal with
  | |- ?g =>
    first
      [ assert_fails (idtac; has_evar g);
        assert_fails (idtac; match goal with |- context [?x] => is_var x end);
        lazymatch g with
        | (_ <= _ < _)%Z => split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity
        | (_ <= _ <= _)%Z => split; apply Z.leb_le; reflexivity
        | (_ < _ < _)%Z => split; apply Z.ltb_lt; reflexivity
        | (_ < _ <= _)%Z => split; [apply Z.ltb_lt | apply Z.leb_le]; reflexivity
        | (_ <= _)%Z => apply Z.leb_le; reflexivity
        | (_ < _)%Z => apply Z.ltb_lt; reflexivity
        | (_ <> _)%Z => apply Z.eqb_neq; reflexivity
        end
      | lia ]
  end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variable za : Z.
Variable d_36 : Z.
Variable d_512 : Z.
Variable d_516 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_684 : Z.
Variable c_720 : Z.
Variable s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb : Z.
Variable d_1100 : Z.
Variable d_1132 : Z.
Variable d_1196 : Z.
Variable d_1228 : Z.
Variable d_1256 : Z.
Variable s__ZN11__sanitizer8RawWriteEPKc : Z.
Variable s__ZN11__sanitizer3DieEv : Z.
Variable s__ZN11__sanitizer5AbortEv : Z.
Variable s_memcpy : Z.
Variable s_memset : Z.
Variable s__ZN14__interception11real_memcpyE : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asan11kHighMemEndE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN6__asan12PoisonShadowEmmh_items d_36 (d_684 + 0x10) (d_684 + 0x18) (d_684 + 0x20) (d_684 + 0x28) (d_684 + 0x8) d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy (d_684 + 0x30) d_684 (d_684 - 0x10) c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 (d_684 + 0x50) (d_684 + 0x58) d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv)).
Hypothesis ZOK : items_okb za 0 (_ZN6__asan12PoisonShadowEmmh_items d_36 (d_684 + 0x10) (d_684 + 0x18) (d_684 + 0x20) (d_684 + 0x28) (d_684 + 0x8) d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy (d_684 + 0x30) d_684 (d_684 - 0x10) c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 (d_684 + 0x50) (d_684 + 0x58) d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv) = true.
Hypothesis ZRG_d_36 : (0x10000 <= d_36 /\ d_36 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_d_684 : (0x10000 <= d_684 /\ d_684 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_memcpy : (0x10000 <= s_memcpy /\ s_memcpy + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_memset : (0x10000 <= s_memset /\ s_memset + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN14__interception11real_memcpyE : (0x10000 <= s__ZN14__interception11real_memcpyE /\
  s__ZN14__interception11real_memcpyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (0x10000 <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (0x10000 <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (0x10000 <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE +
  0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (0x10000 <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_top)%Z.
Hypothesis ZCA_memset : code_at segs s_memset (fill s_memset P3CodeAnd17More.MemsetSharedCode.memset_items).
Hypothesis ZOK_memset : items_okb s_memset 0 P3CodeAnd17More.MemsetSharedCode.memset_items = true.
Definition zc_memset := @MemsetShared.memset_spec segs s_memset ZCA_memset ZOK_memset.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_36, d_512, d_516,
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy, d_684, c_720, s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb, d_1100,
  d_1132, d_1196, d_1228, d_1256, s__ZN11__sanitizer8RawWriteEPKc, s__ZN11__sanitizer3DieEv, s__ZN11__sanitizer5AbortEv,
  s_memcpy, s_memset, s__ZN14__interception11real_memcpyE, s__ZN6__asan28asan_flags_dont_use_directlyE,
  s___asan_shadow_memory_dynamic_address, s__ZN6__asan11kHighMemEndE, s__ZN11__sanitizer21common_flags_dont_useE, ZCA,
  ZOK, ZRG_d_36, ZRG_d_684, ZRG_s_memcpy, ZRG_s_memset, ZRG_s__ZN14__interception11real_memcpyE,
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE, ZRG_s___asan_shadow_memory_dynamic_address,
  ZRG_s__ZN6__asan11kHighMemEndE, ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZCA_memset, ZOK_memset) as ZU; clear
  ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan12PoisonShadowEmmh_items : simpl never.
Local Arguments P3CodeAnd17More.MemsetSharedCode.memset_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Definition poison_cells (m : amem) : Prop :=
     rw_cells segs m d_684 [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
       s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 (s__ZN6__asan11kHighMemEndE + 0x8)); C8 (Z_to_bv 64
                                 (s__ZN6__asan11kHighMemEndE + 0x10)); C8 (Z_to_bv 64 s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells segs m (d_684 + 0x30) [C8 (Z_to_bv 64 (s__ZN14__interception11real_memcpyE + 0x8))]
  /\ rw_cells segs m s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 s_memcpy); C8 (Z_to_bv 64 s_memset)]
  /\ rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells segs m s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m d_36 [C1 (Z_to_bv 8 1)]
  /\ rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 18446744073709551615)].

Lemma poison_cells_frame : forall m m' W,
  poison_cells m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m'.
Proof using segs d_36 d_684 s_memcpy s_memset s__ZN14__interception11real_memcpyE
  s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
  s__ZN11__sanitizer21common_flags_dont_useE ZRG_d_36 ZRG_d_684 ZRG_s__ZN14__interception11real_memcpyE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE. ltac2:(PinC.pin_clear [@segs; @d_36; @d_684; @s_memcpy; @s_memset;
    @s__ZN14__interception11real_memcpyE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_d_36; @ZRG_d_684; @ZRG_s__ZN14__interception11real_memcpyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @za; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
    @c_720;
  @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @ZCA; @ZOK; @ZRG_s_memcpy;
  @ZRG_s_memset; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZCA_memset; @ZOK_memset]).
  intros m m' W PC MU WM HW.
  assert (D : forall A n, A + n <= AIMG_HI -> disjoint_from W A n).
  { intros A n HA. clear MU. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH]. }
  unfold poison_cells, AIMG_HI in *.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat split; (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply D; cbn; lia]).
Qed.

Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr size v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))].

End CANSEC1.
Local Ltac poison_tail sp v MU WM DST RSH FR ST :=
  do 3 step; do 8 step; step;
  eapply evtF_mono;
  [ call_entry ZCA_memset; eapply zc_memset;
    [ rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
      Z.div_mod_to_equations; lia); exact DST
    | assumption
    | rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
      Z.div_mod_to_equations; lia); exact RSH ]
  | ];
  let ms' := fresh "ms'" in let PO := fresh "PO" in let MU2 := fresh "MU2" in let WM2 := fresh "WM2" in
  let MI2 := fresh "MI2" in let DST2 := fresh "DST2" in let FR' := fresh "FR'" in let ST' := fresh "ST'" in
  intros ms' PO; unfold MemsetShared.memset_post in PO; unfold poison_post; destruct_exs PO;
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2);
  rewrite !unsigned_lit in MU2, DST2 by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by zcl_lia;
    Z.div_mod_to_equations; lia);
  rewrite ?unsigned_lit in DST2 by lia; rewrite ?(Z.mod_small v 256) in DST2 by lia; change (0 mod 256) with 0 in DST2;
  do 16 eexists; split; [reflexivity|];
  split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU2]; let xq := fresh in let Hxq := fresh in intros xq Hxq; cbn in Hxq |- *; tauto |];
  split; [eapply wmono_trans; [exact WM| exact WM2] |]; split; [exact MI2|];
  split; [| exact DST2];
  pose proof (rw_cells_transport segs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
  pose proof (stk_transport_disjoint segs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST';
  eapply stk_release in FR'; [| exact ST' | lia]; cbn [cells_size csize Nat.add] in FR';
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end; exact FR'.

Section CANSEC2. Context {rc : runConstT}.
Lemma poison_core : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m m1 : amem) (addr size v lo : Z) (junk fj : list byte),
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m1 ->
  poison_cells m1 ->
  rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m1 -> wmono segs m m1 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m1 (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 addr) (Z_to_bv 64 size) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x34)) fc None m1 (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until fj. intros ST CEIL LO MI PC FR MU WM AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. destruct PC as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  unfold ablk, AIMG_HI, KLS in HI.
  assert (SHR : 0x7fffa000 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  zstep. step. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by zcl_lia. change (2^3) with 8. exact AL. }
  do 3 step.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  step. if_cases K2; zify_cond K2.
  2: do 6 step.
  2: zstep; step; if_cases K3; zify_cond K3; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K4; zify_cond K4; [exfalso; lia|].
  2: step; if_cases K5; zify_cond K5; [| exfalso; lia].
  2: step; do 2 zstep.
  2: step; if_cases K6; zify_cond K6; [exfalso; lia|].
  2: step; if_cases K7; zify_cond K7; [| exfalso; lia].
  all: zstep; step; if_cases K8; zify_cond K8;
       [ exfalso; apply K8; change 7 with (Z.ones 3); rewrite Z.land_ones by zcl_lia; change (2^3) with 8; exact SL |].
  all: do 2 zstep.
  all: step; if_cases K9; zify_cond K9.
  all: try (exfalso; lia).
  2: do 6 step; zstep.
  2: step; if_cases K10; zify_cond K10; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K11; zify_cond K11; [exfalso; lia|].
  2: step; if_cases K12; zify_cond K12; [exfalso; lia|].
  all: do 3 step.
  all: step; if_lit.
  all: do 5 zstep.
  all: replace ((Z.shiftr (addr + size + -8) 3 + 1) mod 18446744073709551616 - Z.shiftr addr 3) with (shlen size)
      by (unfold shlen; rewrite !Z.shiftr_div_pow2 by zcl_lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  all: change (2147450880 + Z.shiftr addr 3) with (shad addr).
  all: step; if_cases KV; zify_cond KV;
      [| do 2 step; lstep; step; if_cases KT; zify_cond KT;
         [| exfalso; rewrite ?Z.mod_small in KT by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); lia]].
  all: poison_tail sp v MU WM DST RSH FR ST.
Qed.

Lemma poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC -> -> -> AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. pose proof PC as PC'. destruct PC' as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x7fffa000 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  word_range sp SPR.
  carve_frame 64%nat ST.
  do 8 step.
  step. if_cases KV; zify_cond KV.
  2: step; lstep; step; step; if_lit.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         eapply (poison_core RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mm addr size v lo junk) end.
  all: try eassumption; try lia.
  all: eapply poison_cells_frame; [exact PC | exact MU | exact WM | ].
  all: apply Forall_cons; [cbn; unfold AIMG_HI; lia|]; apply Forall_cons; [cbn; unfold AIMG_HI; lia | apply Forall_nil].
Qed.
End CANSEC2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Lemma poison_core0 : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m m1 : amem) (addr size v lo : Z) (junk fj : list byte),
  stk segs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m1 ->
  poison_cells m1 ->
  rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m1 -> wmono segs m m1 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m1 (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 addr) (Z_to_bv 64 size) (Z_to_bv 64 v) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x34)) fc None m1 (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until fj. intros ST CEIL LO MI PC FR MU WM AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. destruct PC as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x7fffa000 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 <= shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  zstep. step. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by zcl_lia. change (2^3) with 8. exact AL. }
  do 3 step.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  step. if_cases K2; zify_cond K2.
  2: do 6 step.
  2: zstep; step; if_cases K3; zify_cond K3; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K4; zify_cond K4; [exfalso; lia|].
  2: step; if_cases K5; zify_cond K5; [| exfalso; lia].
  2: step; do 2 zstep.
  2: step; if_cases K6; zify_cond K6; [exfalso; lia|].
  2: step; if_cases K7; zify_cond K7; [| exfalso; lia].
  all: zstep; step; if_cases K8; zify_cond K8;
       [ exfalso; apply K8; change 7 with (Z.ones 3); rewrite Z.land_ones by zcl_lia; change (2^3) with 8; exact SL |].
  all: do 2 zstep.
  all: step; if_cases K9; zify_cond K9.
  all: try (exfalso; lia).
  2: do 6 step; zstep.
  2: step; if_cases K10; zify_cond K10; [| exfalso; lia].
  2: do 3 step; do 2 zstep.
  2: step; if_cases K11; zify_cond K11; [exfalso; lia|].
  2: step; if_cases K12; zify_cond K12; [exfalso; lia|].
  all: do 3 step.
  all: step; if_lit.
  all: do 5 zstep.
  all: replace ((Z.shiftr (addr + size + -8) 3 + 1) mod 18446744073709551616 - Z.shiftr addr 3) with (shlen size)
      by (unfold shlen; rewrite !Z.shiftr_div_pow2 by zcl_lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  all: change (2147450880 + Z.shiftr addr 3) with (shad addr).
  all: step; if_cases KV; zify_cond KV;
      [| do 2 step; lstep; step; if_cases KT; zify_cond KT;
         [| exfalso; rewrite ?Z.mod_small in KT by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia); lia]].
  all: poison_tail sp v MU WM DST RSH FR ST.
Qed.

Lemma poison_shadow_spec0 : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC -> -> -> AL SL SZ HI HE V V0 DST RIMG RSTK RSH.
  atop_facts. pose proof PC as PC'. destruct PC' as (GOT & GOTMS & REAL & SHB & LAY & CANP & THR).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'.
  assert (SHR : 0x7fffa000 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 <= shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by zcl_lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  word_range sp SPR.
  carve_frame 64%nat ST.
  do 8 step.
  step. if_cases KV; zify_cond KV.
  2: step; lstep; step; step; if_lit.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         eapply (poison_core0 RNG ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m mm addr size v lo junk) end.
  all: try eassumption; try lia.
  all: eapply poison_cells_frame; [exact PC | exact MU | exact WM | ].
  all: apply Forall_cons; [cbn; unfold AIMG_HI; lia|]; apply Forall_cons; [cbn; unfold AIMG_HI; lia | apply Forall_nil].
Qed.

Definition poison_post_k (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr k v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + k)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat k) (repeat (Z_to_bv 8 v) (Z.to_nat k))].

Lemma poison_shadow_spec_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC Ha0 Ha1 Ha2 AL SL SZ HI HE V V0 HK DST RIMG RSTK RSH. subst k.
  unfold poison_post_k. eapply poison_shadow_spec; eassumption.
Qed.

Lemma poison_shadow_spec0_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells segs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF segs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs za d_36 d_512 d_516 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_684 c_720
  s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb d_1100 d_1132 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc
  s__ZN11__sanitizer3DieEv s__ZN11__sanitizer5AbortEv s_memcpy s_memset s__ZN14__interception11real_memcpyE
    s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address s__ZN6__asan11kHighMemEndE
    s__ZN11__sanitizer21common_flags_dont_useE ZCA ZOK
  ZRG_d_36 ZRG_d_684 ZRG_s_memcpy ZRG_s_memset ZRG_s__ZN14__interception11real_memcpyE
    ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN11__sanitizer21common_flags_dont_useE ZCA_memset
  ZOK_memset rc. ltac2:(PinC.pin_clear [@segs; @za; @d_36; @d_512; @d_516; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  @d_684; @c_720; @s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; @d_1100; @d_1132; @d_1196; @d_1228; @d_1256;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @s__ZN11__sanitizer5AbortEv; @s_memcpy; @s_memset;
  @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ZCA; @ZOK; @ZRG_d_36; @ZRG_d_684; @ZRG_s_memcpy; @ZRG_s_memset;
  @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
    @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZCA_memset; @ZOK_memset; @rc]). zport_use.
  intros until junk. intros ST CEIL LO MI PC Ha0 Ha1 Ha2 AL SL SZ HI HE V V0 HK DST RIMG RSTK RSH. subst k.
  unfold poison_post_k. eapply poison_shadow_spec0; eassumption.
Qed.
End CANSEC1.
End ZPORT.

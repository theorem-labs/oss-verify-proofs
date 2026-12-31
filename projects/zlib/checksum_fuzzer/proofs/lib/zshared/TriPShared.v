(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: tryinit_spec of F_tryinit.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_tryinit.v (lines 15-47: its
   definitions, tactics and lemmas, tryinit_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 26: rt_inited), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address range as section variables
   img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 2 section lemmas; closing theorem tryinit_c_w (the contract over the family's
   symbol record), from the walk tryinit_w that ends in a continuation (tryinit_spec now follows from it). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* TriPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require _ZN6__asan18TryAsanInitFromRtlEv_c.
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
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition _ZN6__asan18TryAsanInitFromRtlEv_items (d_12 c_128 : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x00813023; IA 10 d_12; IL (addi_word 8 10) d_12 4; IW 0x00040583;
   IW 0x00100513; IW 0x0230000f; IW 0x00a59a63; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067;
   IW 0x00240513; IW 0x00ff05b7; IW 0xffc57513; IW 0x00010637; IW 0x140526af; IW 0x00060713; IW 0x00e6c733;
   IW 0x00b77733; IW 0x00e6c733; IW 0x18e5272f; IW 0xfe0714e3; IW 0x02869693; IW 0x0386d693; IW 0x00068c63;
   IW 0x00000513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067; IJ 1 c_128; IW 0x00100513;
   IW 0x0310000f; IW 0x00040123; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_12 : Z.
Variable c_128 : Z.
Hypothesis ZCA : code_at segs za (fill za (_ZN6__asan18TryAsanInitFromRtlEv_items d_12 c_128)).
Hypothesis ZOK : items_okb za 0 (_ZN6__asan18TryAsanInitFromRtlEv_items d_12 c_128) = true.
Hypothesis ZRG_d_12 : (img_lo <= d_12 /\ d_12 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_12, c_128, ZCA, ZOK, ZRG_d_12, ZIMG) as ZU;
  clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan18TryAsanInitFromRtlEv_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Notation rt_inited m := (rw_cells segs m d_12 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
Definition tryinit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rt_inited m'.

(** The walk, ending in a continuation [KC]: the exit state's facts (frame munched, image monotone, the memory
    invariant, the stack and [rt_inited]) give [KC] of the return state. *)
Lemma tryinit_w : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (KC : machine_state -> Prop),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
     munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' -> wmono segs m m' -> mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) -> rt_inited m' ->
     KC (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
              t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evtF segs RNG KC
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_12 c_128 ZCA ZOK ZRG_d_12 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @d_12; @c_128; @ZCA; @ZOK; @ZRG_d_12; @ZIMG]). zport_use.
  intros until KC. intros MI ST LO KLO INI RI RSTK KX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
  carve_frame 16%nat ST.
  do 5 zstep. fold_lits. zstep. rewrite sxb_sval. change (sval (Z_to_bv 8 1)) with 1%Z. zstep. zstep.
  zstep. if_cases K; zify_cond K. { exfalso. clear - K. cbv in K. lia. }
  do 4 zstep. release_frame FR ST (bv_unsigned sp). apply evtF_done. eapply KX; eassumption.
Qed.

(** The post form, for the walks that call tryinit through [call_sp] (IsnPShared, IrdPShared) and the links. *)
Lemma tryinit_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (tryinit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_12 c_128 ZCA ZOK ZRG_d_12 ZIMG.
  intros. eapply tryinit_w; try eassumption. intros. finish.
Qed.
End CANSEC1.
End ZPORT.

(** The contract [tryinit_c] over the family's symbol record [SY]: the walk with the record's fields, the image's
    extent 0x10000 .. 0x5f7000 (from [IMG]) and the code fact [CODE] at the record's address; [KC] is the contract's
    own [tryinit_post]. *)
Lemma tri_zimg : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
Proof. split; apply Z.leb_le; reflexivity. Qed.

Theorem tryinit_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)
      (_ZN6__asan18TryAsanInitFromRtlEv_items (AsanS.s__ZN6__asanL11asan_initedE SY)
         (AsanS.s__ZN6__asanL16AsanInitInternalEv SY)))
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true) :
  _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  unfold _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_c. rewrite EI.
  intros. rewrite <- (Z.add_0_r (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)).
  eapply (tryinit_w segs 0x10000 0x5f7000 (AsanS.s__ZN6__asan18TryAsanInitFromRtlEv SY)
    (AsanS.s__ZN6__asanL11asan_initedE SY) (AsanS.s__ZN6__asanL16AsanInitInternalEv SY) (proj1 CODE) (proj2 CODE)
    (AsanS.s__ZN6__asanL11asan_initedE_rng SY) tri_zimg); try eassumption.
  intros. unfold _ZN6__asan18TryAsanInitFromRtlEv_c.tryinit.tryinit_post. finish.
Qed.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: m2s_spec of F_m2s.v restated for any image and code address (1 function stepped by
   the shared step from code hypotheses; 8 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_m2s.v (lines 15-63: its definitions,
   tactics and lemmas, m2s_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got,
   rt_shbase, rt_layout), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address
   range as section variables img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* M2sPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypothesis
   holds; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymAcc SymStore.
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
Definition m2s_items (d_0 d_32 d_40 d_68 d_108 d_284 d_288 c_312 : Z) : list item := [IA 11 d_0; IL (load_word 3 11 11) d_0 4; IW 0x0005b583; IW 0xfff58613; IW 0x00c5b6b3; IW 0xfff68693;
   IW 0x00c6f6b3; IW 0x04a6f263; IA 13 d_32; IL (load_word 3 13 13) d_32 4; IA 14 d_40;
   IL (load_word 3 14 14) d_40 4; IW 0x0006b803; IW 0x00073683; IW 0xfff80793; IW 0x00a7f463; IW 0x02a6f063;
   IA 14 d_68; IL (load_word 3 14 14) d_68 4; IW 0x00073283; IW 0x0032d713; IW 0x00b708b3; IW 0x00a2ea63;
   IW 0x00a8f863; IW 0x00355513; IW 0x00a58533; IW 0x00008067; IA 5 d_108; IL (load_word 3 5 5) d_108 4;
   IW 0x04e2c283; IW 0x08029e63; IW 0x04080063; IW 0x00385813; IW 0x00c80833; IW 0x06a87063; IW 0x00158813;
   IW 0x00a7e863; IW 0x0036d793; IW 0x010787b3; IW 0xfcf572e3; IW 0x00168693; IW 0x06d56863; IW 0x01070733;
   IW 0x00375713; IW 0x00c70633; IW 0xfaa676e3; IW 0x05c0006f; IW 0x04058463; IW 0x00365693; IW 0x00b686b3;
   IW 0x00068663; IW 0x00168693; IW 0x04d56263; IW 0x00188893; IW 0x0038d693; IW 0x00c68633; IW 0xf8a670e3;
   IW 0x0300006f; IW 0xf6058ce3; IW 0x00365613; IW 0x00b60633; IW 0xf60606e3; IW 0x00160613; IW 0xf6c572e3;
   IW 0x0140006f; IW 0x00170713; IW 0x00375713; IW 0xfff70713; IW 0xf4a778e3; IW 0xff010113; IW 0x00113423;
   IA 10 d_284; IA 11 d_288; IL (addi_word 10 10) d_284 8; IL (addi_word 12 11) d_288 8; IW 0x17700593;
   IW 0x00000693; IW 0x00000713; IJ 1 c_312].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_284 : Z.
Variable d_288 : Z.
Variable c_312 : Z.
Variable L_99778 : Z.
Variable L_9f1f8 : Z.
Variable L_a19f8 : Z.
Variable L_a26e0 : Z.
Variable L_133528 : Z.
Hypothesis ZCA : code_at segs za (fill za (m2s_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 + 0x20) (L_99778 + 0x28) (L_99778 + 0x8) d_284 d_288 c_312)).
Hypothesis ZOK : items_okb za 0 (m2s_items (L_99778 + 0x10) (L_99778 + 0x18) (L_99778 + 0x20) (L_99778 + 0x28) (L_99778 + 0x8) d_284 d_288 c_312) = true.
Hypothesis ZRG_L_99778 : (img_lo <= L_99778 /\ L_99778 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_9f1f8 : (img_lo <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a19f8 : (img_lo <= L_a19f8 /\ L_a19f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a26e0 : (img_lo <= L_a26e0 /\ L_a26e0 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_133528 : (img_lo <= L_133528 /\ L_133528 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_284, d_288, c_312, L_99778, L_9f1f8, L_a19f8,
  L_a26e0, L_133528, ZCA, ZOK, ZRG_L_99778, ZRG_L_9f1f8, ZRG_L_a19f8, ZRG_L_a26e0, ZRG_L_133528, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments m2s_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Notation rt_got m :=
  (rw_cells segs m L_99778 [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                              C8 (Z_to_bv 64 (L_a26e0 + 0x8)); C8 (Z_to_bv 64 (L_a26e0 + 0x10)); C8 (Z_to_bv 64 L_a26e0)]).
Local Notation rt_shbase m := (rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_layout m := (rw_cells segs m L_a26e0 [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.
Ltac is_Zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.

Section CANSEC2. Context {rc : runConstT}.
Definition m2s_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t1 t2 t3 t4 t5 t6 : word) (a0 : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 a1 a2 a3 a4 a5 a6 a7,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (shad (bv_unsigned a0))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom segs)
    /\ munch [] m m /\ wmono segs m m /\ mem_inv segs m.

Lemma m2s_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv segs m ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  ((bv_unsigned a0 + 1 <= KLOW) \/ (KHIGH <= bv_unsigned a0 /\ bv_unsigned a0 + 1 <= KEND))%Z ->
  rng RNG img_lo (img_hi - img_lo) ->
  evtF segs RNG (m2s_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t1 t2 t3 t4 t5 t6 a0 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_284 d_288 c_312 L_99778 L_9f1f8 L_a19f8 L_a26e0 L_133528 ZCA ZOK ZRG_L_99778
  ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26e0 ZRG_L_133528 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_284;
  @d_288; @c_312; @L_99778; @L_9f1f8; @L_a19f8; @L_a26e0; @L_133528; @ZCA; @ZOK; @ZRG_L_99778; @ZRG_L_9f1f8;
  @ZRG_L_a19f8; @ZRG_L_a26e0; @ZRG_L_133528; @ZIMG]). zport_use.
  intros until m. intros MI GOT SHB LAY APP RI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl segs m) as WM.
  unfold KLOW, KHIGH, KEND in APP.
  do 5 zstep. fold_lits. zsimp. do 3 zstep.
  if_cases K; zify_cond K.
  -
    do 3 zstep. finish.
  - do 7 zstep. fold_lits. zsimp. zstep.
    if_cases K2; zify_cond K2. 2: { exfalso; lia. }
    do 6 zstep.
    if_cases K3; zify_cond K3. { exfalso; lia. }
    zstep.
    if_cases K4; zify_cond K4. { exfalso; lia. }
    do 3 zstep.
    finish.
Qed.
End CANSEC2.
End ZPORT.

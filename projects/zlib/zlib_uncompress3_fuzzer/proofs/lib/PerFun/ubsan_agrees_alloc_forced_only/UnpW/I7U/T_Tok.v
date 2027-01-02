(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7U/T_Tok.v, SHA-256
   f20a71a5893cd8a3e97ccf5debc8cb78abeecf73cbab7805903d99bed2d6a361; stated over the image's own segments in place of
   one run's; names of files that are joined now; the walk's own theorem; the contract file only passed it on; lemmas
   name the section variables that they use; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7U/T_Tok.v, SHA-256
   c6d5232d52254be507fdcf2831093b84d4f2eed55be6996f50726216289f0999 and
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I8U/T_Tok.v, SHA-256
   075271745ca5db2658e609eb7637792b089edc47f455f06e5723b1408b715ae2; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes, since this harness computes the length that it passes;
   as in the second file. *)

Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Require
OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInvTabAndInflateInv.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FuzzMem. Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7MemcpyBase.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7Memcpy.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7AdlerBase.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7AdlerIface.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7LibStmt.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.BaseAndClDefs.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2A.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_It1AndT_It2.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateFastAnd2More.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ItCovMathAnd3More.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZTac.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZStepAnd3More.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZCall.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZArrAnd2More.


Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IDefs.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ISpecs.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ITac.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.S_It0.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.S_It3.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.S_It6And2More.

Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.Base.


Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_TokI. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_TokI.




Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_Fast2.


Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_TokF. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_TokF.







From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Import InflateInvTabAndInflateInv.InflateInv.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.Frame.
Import StoreOkAnd2More.Hoare.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.RefMemcpyLib.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FuzzMem. Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7MemcpyBase.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7Memcpy.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7AdlerBase.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7AdlerIface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require S7MemcpyBase_general.
Import S7MemcpyBase_general.U7LibStmt.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7LibStmt.
Import BaseAndClDefs.TBase. Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C.T_LeaveA.
    Require
  Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2A. Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C.T_U2B. Require
    Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_U2C.
Import T_It1AndT_It2.T_It1. Import T_It7. Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_Fast2. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U.T_Fast2.T_Fast1.
    Import
  T_Fast7.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW Require Import
  U7Adler.
Unset Lia Cache. Unset Nia Cache.

Lemma w64_lit : forall z (w : word), bv_unsigned w = z -> w64 z = w.
Proof. intros z w <-. apply w64_of_word. Qed.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma msteps_memcpy_U7  : msteps_memcpy R_segs A_MEMCPY.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros mem0 dst src n bs rom Hn Hlen Hsrc Hdst Hdisj Hnws Hnwd regs ret Hret H1 H10 H11 H12.
  unfold A_MEMCPY. rewrite (w64_lit 136460 (0x2150c%bv : word)) by reflexivity.
  apply (ref_memcpy mem0 dst src n bs rom); try assumption.
  constructor; assumption.
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem memcpy_ok_t  : memcpy_spec_t.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  unfold memcpy_spec_t. apply memcpy_glue. apply msteps_memcpy_U7. Qed.
End FXG.

Lemma img_ok_of_rom_ok : forall m, rom_ok m -> img_ok m.
Proof.
  intros m H. apply (img_ok_of_range m ROM_LO ROM_HI).
  - apply rom_hyp_of_okG; [cbv [ROM_LO]; lia_std | rewrite two64_eq; cbv [ROM_HI]; lia_std | exact H].
  - cbv [ROM_LO RO_LO]. lia_std.
  - cbv [ROM_HI RO_HI]. lia_std.
Qed.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma msteps_adler32_U7  : msteps_adler32 R_segs A_ADLER32 FR_AD rom_ok.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom retw usp a adr v len. unfold A_ADLER32, FR_AD. rewrite (w64_lit 99180 (0x1836c%bv : word)) by reflexivity.
  intros. eapply (u7_adler32 regs m rom retw usp a adr v len); try eassumption. apply img_ok_of_rom_ok. assumption.
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem adler32_ok_t  : adler32_spec_t.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  unfold adler32_spec_t. apply adler32_glue; [cbv [FR_AD]; lia_std | apply msteps_adler32_U7]. Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma msteps_adler32_null_U7  : msteps_adler32_nullF R_segs A_ADLER32 FR_AD.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs m rom retw usp. unfold A_ADLER32, FR_AD. rewrite (w64_lit 99180 (0x1836c%bv : word)) by reflexivity.
  intros. eapply (u7_adler32_null regs m rom retw usp); try eassumption.
Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem adler32_null_ok_t  : adler32_null_spec_t.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  unfold adler32_null_spec_t. apply adler32_nullF_glue; [cbv [FR_AD]; lia_std | apply msteps_adler32_null_U7]. Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem itable_ok_t  : itable_spec_t.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]). exact itable_t. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem ifast_ok_t  : ifast_spec_t.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]). exact ifast_t. Qed.
End FXG.

Section Local.
Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Variable P : word -> Prop.
Variables M M' : mem.
Hypothesis AG : forall x, P x -> M' x = M x.

Lemma mem_is_local : forall a bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> P x) ->
  0 <= a -> a + Z.of_nat (length bs) <= two64 ->
  mem_is R_segs M a bs -> mem_is R_segs M' a bs.
Proof.
  intros a bs HP Ha Hn H. unfold mem_is in *.
  destruct bs as [|b bs']; [exact H|].
  assert (Ha' : bv_unsigned (w64 a) = a).
  { rewrite w64_unsigned, mod_small_u64; [reflexivity|]. cbn [length] in Hn. lia_std. }
  rewrite (rdn_ext R_segs (length (b :: bs')) M' M (w64 a)); [exact H | |].
  - rewrite Ha'. rewrite <- two64_eq. exact Hn.
  - intros x Hx. apply AG. apply HP. rewrite Ha' in Hx. exact Hx.
Qed.

Lemma mem_u64_local : forall a v,
  (forall x : word, a <= bv_unsigned x < a + 8 -> P x) -> 0 <= a -> a + 8 <= two64 ->
  mem_u64 R_segs M a v -> mem_u64 R_segs M' a v.
Proof.
  intros a v HP Ha Hn H. unfold mem_u64 in *.
  apply (mem_is_local a (Z_to_le_bytes 8 v)); rewrite ?length_Z_to_le_bytes; first [exact HP | exact Ha | exact Hn | exact H].
Qed.
Lemma mem_u32_local : forall a v,
  (forall x : word, a <= bv_unsigned x < a + 4 -> P x) -> 0 <= a -> a + 4 <= two64 ->
  mem_u32 R_segs M a v -> mem_u32 R_segs M' a v.
Proof.
  intros a v HP Ha Hn H. unfold mem_u32 in *.
  apply (mem_is_local a (Z_to_le_bytes 4 v)); rewrite ?length_Z_to_le_bytes; first [exact HP | exact Ha | exact Hn | exact H].
Qed.
Lemma mem_arr_local : forall k base n f,
  (forall x : word, base <= bv_unsigned x < base + k * n -> P x) ->
  mem_arr k R_segs M base n f -> mem_arr k R_segs M' base n f.
Proof.
  intros k base n f HP (A & B & C & D & H). split; [exact A | split; [exact B | split; [exact C | split; [exact D |]]]].
  intros i Hi. eapply mem_is_local; [ | nia | rewrite length_Z_to_le_bytes; nia | apply H; exact Hi].
  intros x Hx. apply HP. rewrite length_Z_to_le_bytes in Hx. nia.
Qed.

Lemma i_frame_local : forall cx,
  (forall x : word, c_u cx + -248 <= bv_unsigned x < c_u cx -> P x) ->
  0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  i_frame cx M -> i_frame cx M'.
Proof.
  intros cx HP Hu1 Hu2 H. unfold i_frame in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27).
  repeat split; (eapply mem_u64_local; [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma i_hooks_local : forall cx,
  (forall x : word, c_u cx + 64 <= bv_unsigned x < c_u cx + 80 -> P x) ->
  0 <= c_u cx -> c_u cx + 208 <= two64 ->
  i_hooks cx M -> i_hooks cx M'.
Proof.
  intros cx HP Hu1 Hu2 [A B].
  split; (eapply mem_u64_local; [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma i_cst_local : forall cx,
  (forall x : word, (c_u cx + 56 <= bv_unsigned x < c_u cx + 88) \/ (c_p cx <= bv_unsigned x < c_p cx + 7164) -> P x) ->
  0 <= c_u cx -> c_u cx + 208 <= two64 -> 0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  i_cst R_segs cx M -> i_cst R_segs cx M'.
Proof.
  intros cx HP Hu1 Hu2 Hp1 Hp2 H. unfold i_cst, STATE_SIZE in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; ((eapply mem_u64_local || eapply mem_u32_local); [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma st_at_local : forall cx st,
  (forall x : word, c_p cx + 8 <= bv_unsigned x < c_p cx + 168 -> P x) ->
  0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  st_at R_segs cx st M -> st_at R_segs cx st M'.
Proof.
  intros cx st HP Hp1 Hp2 H. unfold st_at, st_rest, STATE_SIZE in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
  repeat split; ((eapply mem_u64_local || eapply mem_u32_local); [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma strm_at_local : forall cx st,
  (forall x : word, (c_u cx <= bv_unsigned x < c_u cx + 36) \/ (c_p cx + 96 <= bv_unsigned x < c_p cx + 108) -> P x) ->
  0 <= c_u cx -> c_u cx + 208 <= two64 -> 0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  strm_at R_segs cx st M -> strm_at R_segs cx st M'.
Proof.
  intros cx st HP Hu1 Hu2 Hp1 Hp2 H. unfold strm_at, STATE_SIZE in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6).
  repeat split; ((eapply mem_u64_local || eapply mem_u32_local); [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma s_lo_local : forall cx st,
  (forall x : word, (c_u cx + -168 <= bv_unsigned x < c_u cx + -160) \/ (c_u cx + -160 <= bv_unsigned x < c_u cx + -152)
    -> P x) ->
  0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  s_lo cx st M -> s_lo cx st M'.
Proof.
  intros cx st HP Hu1 Hu2 [A B].
  split; (eapply mem_u64_local; [ | | | eassumption]; [intros x Hx; apply HP; lia_std | lia_std | lia_std]).
Qed.
Lemma s_bk_local : forall cx st,
  (forall x : word, c_p cx + 7164 <= bv_unsigned x < c_p cx + 7168 -> P x) ->
  0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  s_bk cx st M -> s_bk cx st M'.
Proof.
  intros cx st HP Hp1 Hp2 (c & A & B). unfold STATE_SIZE in *. exists c. split; [| exact B].
  eapply mem_u32_local; [ | | | exact A]; [intros x Hx; apply HP; lia_std | lia_std | lia_std].
Qed.
End Local.

(* 1.4 UBSan: the context gains s5 (the harness's, carried through uncompress2_z, which does not save it) *)
Definition cxw (u p q n s5 s6 s7 s8 s9 s10 s11 zc osz cin0 cout0 W0 ra : Z) : ictx :=
  cxc u p q n 0 0 s5 s6 s7 s8 s9 s10 s11 zc osz 0 cin0 cout0 W0 ra.

(* updatewindow's frame at its zalloc call (T_U2C's KW): ra, then the unpatched inflate's s0 .. s5 = p, strm, bits, put,
   out, v4 (= s4u). s5u (v5) stays in s6 and is not stored; the parameter is kept for the arity. *)
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition tok_mem  (cx : ictx) (st : ist) (s4u s5u : Z) (lf cf : Z -> Z) (M : mem) : Prop :=
  mem_u64 R_segs M (c_u cx + -264) L_UW_RET /\ mem_u64 R_segs M (c_u cx + -272) (c_p cx) /\
  mem_u64 R_segs M (c_u cx + -280) (c_u cx) /\ mem_u64 R_segs M (c_u cx + -288) (t_bits st) /\
  mem_u64 R_segs M (c_u cx + -296) (c_ob cx + t_cout st) /\
  mem_u64 R_segs M (c_u cx + -304) (t_out st) /\ mem_u64 R_segs M (c_u cx + -312) s4u /\
  i_frame cx M /\ i_cst R_segs cx M /\ i_hooks cx M /\
  st_at R_segs cx st M /\ strm_at R_segs cx st M /\ s_lo cx st M /\ s_bk cx st M /\
  mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf /\ mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf.
End FXG.

(* the pure side conditions of the zw invariant *)
Definition tok_pure (u p q n s5 s6 s7 s8 s9 s10 s11 zc osz cin0 cout0 W0 ra s4u s5u s7u s9u rvu : Z) (st : ist) (lf cf : Z -> Z) : Prop :=
  (ra = RA_C1 \/ ra = RA_C2) /\ 0 <= cin0 <= n /\ 0 <= cout0 <= osz /\
  0 <= s5 < two64 /\ 0 <= s6 < two64 /\ 0 <= s7 < two64 /\ 0 <= s8 < two64 /\ 0 <= s9 < two64 /\ 0 <= s10 < two64 /\ 0 <= s11 < two64 /\
  0 <= s4u < two64 /\ 0 <= s5u < two64 /\ 0 <= s7u < two64 /\ 0 <= s9u < two64 /\ 0 <= rvu < two64 /\
  sinv (cxw u p q n s5 s6 s7 s8 s9 s10 s11 zc osz cin0 cout0 W0 ra) st lf cf /\ cout0 < t_cout st /\ t_mode st <= DONE
    /\
  zc + FRA <= u /\ u + 208 <= 140737488355328 /\ 0 < p /\ p + STATE_SIZE <= zc /\ 0 <= osz <= 262144.

(* s0 .. s11 at the zalloc call (T_U2C's KW): updatewindow's s0 .. s3 (put, copy, 1, p), then the unpatched inflate's s4
   = out, s5 = v4, s6 = v5, s7 = s7u (free), s8 = have, s9 = s9u (free), s10 = next, s11 = rv *)
Definition tok_regs (p q n osz s4u s5u s7u s9u rvu : Z) (st : ist) : list Z :=
  [BUF + t_cout st; t_out st - (osz - t_cout st); 1; p; t_out st; s4u;
   s5u; s7u; n - t_cin st; s9u; q + t_cin st; rvu].

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition zwtok_U7  : ZWINV := fun u p q n zc sE sW M =>
  exists (osz s5 s6 s7 s8 s9 s10 s11 cin0 cout0 W0 ra s4u s5u s7u s9u rvu : Z) (st : ist) (lf cf : Z -> Z),
    sE = [s5; s6; s7; s8; s9; s10; s11] /\ sW = tok_regs p q n osz s4u s5u s7u s9u rvu st /\
    tok_pure u p q n s5 s6 s7 s8 s9 s10 s11 zc osz cin0 cout0 W0 ra s4u s5u s7u s9u rvu st lf cf /\
    tok_mem (cxw u p q n s5 s6 s7 s8 s9 s10 s11 zc osz cin0 cout0 W0 ra) st s4u s5u lf cf M.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem zw_local  : zw_local_stmt_U7 zwtok_U7.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros u p q n zc sE sW M M' AG H.
  dand H as (osz & s5 & s6 & s7 & s8 & s9 & s10 & s11 & cin0 & cout0 & W0 & ra & s4u & s5u & s7u & s9u & rvu & st & lf & cf & EsE & EsW & PURE & TM).
  exists osz, s5, s6, s7, s8, s9, s10, s11, cin0, cout0, W0, ra, s4u, s5u, s7u, s9u, rvu, st, lf, cf.
  split; [exact EsE | split; [exact EsW | split; [exact PURE |]]].
  pose proof two64_eq as TW64.
  assert (HL : zc + FRA <= u /\ u + 208 <= 140737488355328 /\ 0 < p /\ p + STATE_SIZE <= zc /\ 0 <= osz <= 262144).
  { unfold tok_pure in PURE. destr_conj PURE. split_conj; assumption. }
  clear PURE EsE EsW. cbv [FRA STATE_SIZE] in HL. dand HL as (Hu0 & Hu1 & Hp0 & Hp1 & Hosz).
  unfold tok_mem, cxw, cxc in *. icx_cbn.
  dand TM as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & FRM & CST & HK & SAT & STRM & SLO & SBK & Hlens & Hcodes).
  unfold in_fpw_U7, U7_ZWD, U7_INFL_N, U7_BUF, U7_BUF_N in AG.
  split_conj.
  all: first [ eapply (mem_u64_local _ M M' AG); [ | | | eassumption]; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (i_frame_local _ M M' AG); [ | | | eassumption]; icx_cbn; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (i_hooks_local _ M M' AG); [ | | | eassumption]; icx_cbn; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (i_cst_local _ M M' AG); [ | | | | | eassumption]; icx_cbn; cbv [STATE_SIZE]; [intros x Hx; lia_std | lia_std | lia_std | lia_std | lia_std]
             | eapply (st_at_local _ M M' AG); [ | | | eassumption]; icx_cbn; cbv [STATE_SIZE]; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (strm_at_local _ M M' AG); [ | | | | | eassumption]; icx_cbn; cbv [STATE_SIZE BUF]; [intros x Hx; lia_std | lia_std | lia_std | lia_std | lia_std]
             | eapply (s_lo_local _ M M' AG); [ | | | eassumption]; icx_cbn; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (s_bk_local _ M M' AG); [ | | | eassumption]; icx_cbn; cbv [STATE_SIZE]; [intros x Hx; lia_std | lia_std | lia_std]
             | eapply (mem_arr_local _ M M' AG); [ | eassumption]; cbv [N_LENS N_CODES]; intros x Hx; lia_std
             | match goal with |- ?G => idtac "LOCSIDE" G end ].
Qed.
End FXG.

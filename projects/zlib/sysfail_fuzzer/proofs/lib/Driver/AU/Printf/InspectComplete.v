(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require FormatWrappers FixedInspect.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_irt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_atoll.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_pcgModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_pcgWalkH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Lemma requires_two_slots RNG m slots args ps r :
  Printf_model2.printf_pieces2 [37;46;42;115;0] args = Some (ps,r) ->
  pc_argsH RNG m slots args -> exists w0 w1 tail, slots = w0 :: w1 :: tail.
Proof.
  intros output area. destruct args as [|a more]; [discriminate|].
  destruct more as [|b rest]; [destruct a; discriminate|].
  destruct slots as [|w0 slots']; [destruct area|].
  destruct slots' as [|w1 tail]; [destruct area as [_ empty]; destruct empty|].
  now exists w0,w1,tail.
Qed.
Theorem inspect_fixed {rc : runConstT} : FormatWrappers.inspect_args.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m lo A VA fmt slots args ps r A1 A2 PSTR P1 PP [formats STAR] FPC VAB PCA PCD SEPV VA0 VAHI MI ST LO KH ENV RI RSTK RVA.
  destruct PSTR as (FB & FC & A0 & AH & FRLO & FRHI & FSH & RFS).
  destruct ENV as (GOT & _ & SHB & _ & LAY & _).
  unfold PCG_STK, zlength, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.GLOBALS_TOP in *.
  destruct formats as [E | [E | E]].
  - eapply FixedInspect.inspect_fixed_char; first [eassumption | (split; lia) | lia].
  - rewrite E in PP. destruct (requires_two_slots _ _ _ _ _ _ PP PCA) as (w0 & w1 & tail & ->).
    pose proof (I_pcgWalkH.slot_bytes m fmt VA (w0 :: w1 :: tail) VAB 1%nat w1 tail eq_refl) as [slot1 range1].
    replace (VA + 8 * Z.of_nat 1)%Z with (VA+8)%Z in slot1 by lia.
    assert (base : bv_unsigned a2 = VA) by (rewrite A2; apply unsigned_lit; cbn [length] in VAHI; lia).
    eapply FixedInspect.inspect_fixed_string with (w:=w1);
      first [eassumption | rewrite base; exact slot1 | rewrite base; cbn [length] in SEPV, VAHI; lia |
             rewrite base; eapply rng_sub'; [exact RVA | cbn [length]; lia] | (split; lia) | lia].
  - eapply FixedInspect.inspect_fixed_integers; first [eassumption | (split; lia) | lia].
Qed.

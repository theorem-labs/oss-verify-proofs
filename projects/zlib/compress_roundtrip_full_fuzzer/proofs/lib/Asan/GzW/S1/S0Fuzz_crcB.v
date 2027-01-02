(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 10b30da1be8f9c379f96a93211710382 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.PropExec
  ubsan_halts.GzW.S1.CatExec ubsan_halts.GzW.S1.CatSim ubsan_halts.GzW.S1.SeqExec ubsan_halts.GzW.S1.StepTac
  ubsan_halts.GzW.S1.Hoare ubsan_halts.GzW.S1.WalkTac ubsan_halts.GzW.S1.StoreOk ubsan_halts.GzW.S1.Frame
  ubsan_halts.GzW.S1.RefMemcpyLib ubsan_halts.GzW.S1.AgentLib ubsan_halts.GzW.S1.SumWalkTac ubsan_halts.GzW.S1.FuzzLib
  ubsan_halts.GzW.S1.FuzzZ ubsan_halts.GzW.S1.FuzzCk ubsan_halts.GzW.S1.FuzzMem Asan.GzW.S1.S0FuzzBase
  Asan.GzW.S1.S0Fuzz_code ubsan_halts.GzW.S1.FuzzCrcLib Asan.GzW.S1.S0Fuzz_crcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.LiaFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.cks.CkTables
  ubsan_halts.GzW.S1.cks.CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

(* [comment removed for export] *)
Definition KBB : list reg := [1; 2; 3; 4; 25; 26; 27; 6; 7; 10; 12; 13; 28; 29; 30]%bv.

Lemma KBB_KB : forall regs r, lkeeps KBB regs r -> lkeeps KB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.




  (* [comment removed for export] *)

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  (* [comment removed for export] *)

  (* [comment removed for export] *)

  Ltac srliR F D y Hy := stepi F D; znorm; rewrite (zv_srli y _) by exact Hy.

  (* [comment removed for export] *)
  Definition BH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 5 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072).

  (* [comment removed for export] *)
  Definition B1 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 y0 /\ getr regs 5 = Z_to_bv 64 y1 /\ getr regs 17 = Z_to_bv 64 y2
    /\ getr regs 16 = Z_to_bv 64 y3 /\ getr regs 15 = Z_to_bv 64 y4 /\ getr regs 11 = Z_to_bv 64 (a + 20)
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (BTAB + Z.land y0 255 * 2 ^ 2)
    /\ getr regs 8 = Z_to_bv 64 (BTAB + Z.land y1 255 * 2 ^ 2)
    /\ getr regs 9 = Z_to_bv 64 (BTAB + Z.land y2 255 * 2 ^ 2)
    /\ getr regs 18 = Z_to_bv 64 (BTAB + Z.land y3 255 * 2 ^ 2)
    /\ getr regs 19 = Z_to_bv 64 (BTAB + Z.land y4 255 * 2 ^ 2)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y0 6) 1020)
    /\ getr regs 21 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y1 6) 1020)
    /\ getr regs 22 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y2 6) 1020)
    /\ getr regs 23 = Z_to_bv 64 (Z.shiftr y3 6)
    /\ getr regs 24 = Z_to_bv 64 (Z.shiftr y4 6).


  (* [comment removed for export] *)
  Definition L01 (y : Z) : Z := Z.lxor (bT1 y) (bT0 y).

  Definition B2 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 (Z.shiftr (y0 mod two32) 24) /\ getr regs 5 = Z_to_bv 64 (Z.shiftr (y1 mod two32) 24)
    /\ getr regs 17 = Z_to_bv 64 (Z.shiftr (y2 mod two32) 24) /\ getr regs 16 = Z_to_bv 64 (Z.shiftr (y3 mod two32) 24)
    /\ getr regs 15 = Z_to_bv 64 (Z.shiftr (y4 mod two32) 24) /\ getr regs 11 = Z_to_bv 64 (a + 20)
    /\ getr regs 7 = Z_to_bv 64 BTAB /\ getr regs 28 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 29 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 30 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (L01 y0) /\ getr regs 8 = Z_to_bv 64 (L01 y1) /\ getr regs 9 = Z_to_bv 64 (L01 y2)
    /\ getr regs 18 = Z_to_bv 64 (L01 y3) /\ getr regs 19 = Z_to_bv 64 (L01 y4)
    /\ getr regs 20 = Z_to_bv 64 (bT2 y0) /\ getr regs 21 = Z_to_bv 64 (bT2 y1)
    /\ getr regs 22 = Z_to_bv 64 (Z.land (Z.shiftr y2 14) 1020)
    /\ getr regs 23 = Z_to_bv 64 (Z.land (Z.shiftr y3 14) 1020)
    /\ getr regs 24 = Z_to_bv 64 (Z.land (Z.shiftr y4 14) 1020).



  (* [comment removed for export] *)

  (* [comment removed for export] *)
End CRCB.
End GFX.

(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
Import ListNotations.
Open Scope Z_scope.

Definition ISY_ENTRY : Z := 0xa4830.     (* inflateSync *)
Definition ISY_C : Z := 0xa4868.         (* after the frame and the 13 saves: inflateStateCheck starts (li a1,-2) *)
Definition ISY_B : Z := 0xa4994.         (* cut B: the parameter checks passed *)
Definition ISY_DR : Z := 0xa49b8.        (* the first-time drain (unrolled: bits / 8 = 0 .. 4) *)
Definition ISY_S1 : Z := 0xa4b44.        (* the head of the search over buf *)
Definition ISY_J : Z := 0xa4b84.         (* the join after the search over buf: have := got *)
Definition ISY_E : Z := 0xa4b98.         (* cut E: the first-time drain is done *)
Definition ISY_S2 : Z := 0xa4bf0.        (* the head of the search over next_in *)
Definition ISY_G : Z := 0xa4c60.         (* cut G: the input search is done *)
Definition ISY_RST_RA : Z := 0xa4d20.    (* the return site of `jal inflateReset` at 0xa4d1c *)
Definition ISY_X : Z := 0xa4e2c.         (* the exit: a1 = the return code *)

Definition ISY_IRESET : Z := 0x9cbf0.    (* flush B's inflateReset *)

(* the two cells the shadow base is read through (0xa4878 .. 0xa4880): the GOT slot and the runtime's variable
   __asan_shadow_memory_dynamic_address (nm of the both symbol build: 0xc7638) *)
Definition ISY_GOT_SHB : Z := 0xbe5f0.
Definition ISY_SHB_VAR : Z := 0xc7638.
Definition isy_shb_cells (m : word -> option byte) : Prop :=
  ro_cells bsegs m ISY_GOT_SHB [C8 (Z_to_bv 64 ISY_SHB_VAR)] /\ ro_cells bsegs m ISY_SHB_VAR [C8 (Z_to_bv 64 SHB)].

(** the 13 saves of the frame, at sp - 144 + 40 .. sp - 144 + 136 *)
Definition isy_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the 40 bytes below the saves: four spill slots (0, 8, 16, 24), 4 bytes of padding, buf[4] at 36 *)
Definition isy_low (j0 j8 j16 j24 jp b0 b1 b2 b3 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 4 jp; CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3].

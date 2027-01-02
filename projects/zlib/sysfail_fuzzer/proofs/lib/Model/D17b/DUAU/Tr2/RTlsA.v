(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RTlsA to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Plain/RMallocTree.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
Import ListNotations.
Open Scope Z_scope.

Definition RATP_A : Z := (addr! (AddrAU.d_builtin_tls + 0xc8)).           
Definition RERRNO_A : Z := (addr! (AddrAU.d_builtin_tls + 0x24)).         



Definition rauxv_listA (vs : list Z) (r : bool) (rnd : Z) : list word :=
  map (Z_to_bv 64) ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43; nth 4 vs 0;
                     44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
                     16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
                     5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
                     12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
                     31; nth 24 vs 0]
                    ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]).

Lemma rauxv_listA_length : forall vs r rnd,
  length (rauxv_listA vs r rnd) = (if r then 58 else 54)%nat.
Proof. intros vs [|] rnd; reflexivity. Qed.

Section RA. Context {rc : runConstT}.
Definition rauxv_okA (m : word -> option byte) (B : Z) : Prop :=
  exists av (vs : list Z) (r : bool) rnd,
    rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 av)]
    /\ bytes_at psegs m av (u64s (rauxv_listA vs r rnd))
    /\ bytes_at psegs m (rnd + 8) (le8 (Z_to_bv 64 SECRET))
    /\ ATOP <= B /\ B <= av /\ av + 8 * Z.of_nat (length (rauxv_listA vs r rnd)) <= 2^47
    /\ B <= rnd + 8 /\ rnd + 16 <= 2^47 /\ 0 <= rnd < 2^64.
End RA.

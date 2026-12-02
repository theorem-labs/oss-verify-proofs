(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_ireset2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 12 of its 28 lines of code are new or changed and 48 lines of the source are left out. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Zlib_iface Zh_kit Z_ikit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Definition ireset_pre (S : Z) (v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144 : word) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 v12; C4 v16; C4 v20; C8 v24; C8 v32; C8 v40; C8 v48; C4 v56; C4 v60; C8 v64; C8 (wz 0);
   C8 v80; C4 v88; C4 v92; C4 v96; C4 v100; C8 v104; C8 v112; C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 v144].

Definition ireset_post (S As : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz 5); C4 (wz 0); C8 (wz 140741783322623); C8 v32; C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C8 (wz 0); C4 (wz 0); C4 v92; C4 v96; C4 v100; C8 (wz (As + 1384)); C8 (wz (As + 1384)); C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 (wz (As + 1384))].

Definition ireset2_post (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; C8 (wz 1); CB 8 jrs])
    /\ rw_cells psegs m' As (ireset_post S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)
    /\ rw_cells psegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].


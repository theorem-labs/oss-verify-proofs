(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_calcore_stmt.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 10 of its 32 lines of code are new or changed and 16 lines of the source are left out. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs R_sizeclass R_cache_defs R_thread R_asan_defs
  R_allocate1 RT_state RT_rep RT_maltail RT_caltail RT_calcore_stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ccore_post_z (Σ : rtsA) (PMc : Model -> Prop) (B : Z) (gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A : word)
    (n lo : Z) (mX : mem) : config -> Prop :=
  fun cf => exists (Σ' : rtsA) (p : Z),
    ASTA RTA Σ' PMc (fun ms => exists m', ret_st (Z_to_bv 64 0x363e8) (Z_to_bv 64 (B + -56)) gp (Z_to_bv 64 tpA)
                                             s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A (Z_to_bv 64 p) m' ms
        /\ ART_A Σ' m' /\ mem_inv asegs m' /\ wmono asegs mX m' /\ stk asegs m' lo (B + -56)
        /\ rt_pres (live Σ) (frames Σ) (B + -56) mX m' /\ wr_at asegs m' p n /\ acc asegs m' p n
        /\ bytes_at asegs m' p (repeat (Z_to_bv 8 0) (Z.to_nat n))) cf
    /\ live Σ' = (p, n) :: live Σ /\ frames Σ' = frames Σ /\ rtA_sp0 Σ' = rtA_sp0 Σ /\ credit Σ' = credit Σ - mcost n
    /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
    /\ (p < l_SB (lay Σ') \/ l_SB (lay Σ') + 2 ^ 37 <= p).

Definition core_stmt_calloc_sec : Prop :=
  forall (Σ : rtsA) (PMc : Model -> Prop) (mX : mem) (B : Z)
         (gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (tr : list Z) (tb : list word) (j0 : list byte),
  fdfs_only PMc -> mat_stable PMc -> 64512 < n <= 0x8000000 ->
  Z.of_nat (length (live Σ)) < LIVE_MAX -> mcost n <= credit Σ ->
  ART_A Σ mX -> mem_inv asegs mX ->
  stk asegs mX lo (B + -184) -> l_ACEIL (lay Σ) <= lo -> lo + 0x1000 <= B + -184 -> B + 2144 <= USTACK_TOP -> B mod 16 = 8 ->
  In tr T_MAIN -> (1 <= length tr <= 5)%nat -> trc_cells B tr mX tb ->
  caf_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A mX j0 ->
  cps asegs (ASTA RTA Σ PMc (eq (ccore_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX)))
            (ccore_post_z Σ PMc B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A n lo mX).

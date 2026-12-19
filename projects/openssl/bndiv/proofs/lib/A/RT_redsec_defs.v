(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.openssl.bndiv.lib.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.openssl.bndiv.lib.AS Require Import AsanAcct.
From OSSVerify.Proofs.openssl.bndiv.lib Require Import A.Layout A.Shadow A.RT_iface B.R_sizeclass A.R_cache_defs A.R_prim_defs A.R_glue_defs A.R_thread
  A.R_sec_defs A.R_depot_defs A.R_quar_defs A.R_qrec_defs A.R_qrecycle A.R_qdorec A.R_qcbrec A.R_mmapordie
  A.RT_state A.RT_rep A.RT_freestate A.RT_drain_defs A.RT_drain_ldefs A.RT_dsec_defs A.RT_refreeG A.RT_redrain_ldefs A.RT_redrain_istmt A.RT_redrain_loop A.RT_redrain_itemp A.RT_redrain_batch.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Cuts.
Variables (p : dlp) (j : list byte) (b : Z) (ents : list (Z * Z)) (i : nat) (rest : list batch) (Σk : rtsA) (k : nat) (s : secst).
#[local] Notation Σ0 := (dl_Σ0 p).
#[local] Notation usp := (dl_usp p).
#[local] Notation C := (dl_usp p - 2288).
#[local] Notation T := (l_T (lay (dl_Σ0 p))).

(* [comment removed for export] *)
Definition ds_loopmem_r (m : mem) : Prop :=
  (exists G, wmono_out G (dl_m0 p) m /\ dl_gone_r p G)
  /\ rt_pres (live Σ0) (frames Σ0) (C + 32) (dl_m0 p) m
  /\ drec_frame m C j (T + 208) (usp - 2056) (Z_to_bv 64 0x19cdac) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p)
       (dl_r5 p) (dl_r6 p) (dl_r7 p) (dl_r8 p) (dl_r9 p)
  /\ qcache_rep m C rest /\ qbatch m b (qfirst rest) ents.

(* [comment removed for export] *)
Definition svc_mun_r : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a2' a3' a4' a5' a6' t3' t4' t5' t6' : word) (m' : mem),
    ms = MSsvc (uod_regs (Z_to_bv 64 0x19d068) (Z_to_bv 64 (C - 112)) (dl_gp p) (Z_to_bv 64 tpA) t0' t1' t2' (s_mb s) (smsz (s_n s))
                 a2' a3' a4' a5' a6' (Z_to_bv 64 6740104) (Z_to_bv 64 b) (Z_to_bv 64 (2^37)) (Z_to_bv 64 (Z.of_nat (length ents)))
                 (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16)) (Z_to_bv 64 (16 + Z.of_nat i))
                 (dl_s10 p) (dl_s11 p) t3' t4' t5' t6')
               (dl_F p) (Z_to_bv 64 sec_munmap_ecall) (Z_to_bv 64 215) (dl_fc p) None m' (seg_rom asegs)
    /\ ARTc (recs Σk k) m' /\ mem_inv asegs m'
    /\ uod_frame m' (Z_to_bv 64 (C - 112)) (Z_to_bv 64 0x19d068) (Z_to_bv 64 C) (Z_to_bv 64 INST) (Z_to_bv 64 6739480)
    /\ stk asegs m' (dl_lo p) (C - 112 - 48)
    /\ ds_loopmem_r m'.

End Cuts.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the root run is checked at each value of the run's CONFIG_RSEQ flag, with the plan's fresh variables renumbered for the longer run (vsh_root), and the state it hands off at 201 is computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the 201 run is checked at each value of the run's CONFIG_RSEQ flag from the state Bo0CertK_root.v computes, with the plan's fresh variables renumbered for the longer run (vsh_201), and the state it hands off at 202 is computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the 202 run is checked at each value of the run's CONFIG_RSEQ flag from the state Bo0CertK_201.v computes, with the plan's fresh variables renumbered for the longer run (vsh_202), and the main phase's entry states (HS_as0) are computed from that run (PlanRegenK.collect_handoffs), not recorded. *)
(* Modified by Theorem Labs, 2026-12: the plans of the three start-up runs, their expected shapes and the renumbering of their variables, cut from lib/Bo0CertK_root.v, lib/Bo0CertK_201.v and lib/Bo0CertK_202.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147, so that a file for each CONFIG_RSEQ flag can use them. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_bigint.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_bigint.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Bo0DefsK Bo0ResK PlanRegenK.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Definition planK_root : plan :=
  PRun [] (PX XIMemset [] 
  (PRun [] (PX XEnvScan [] 
  (PRun [] (PX XPnScan [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PSys YSetTid 
  (PRun [] (PX XIMemcpy [] 
  (PRun [0xbdd4c] (PExt 98 [ELit 0; ELit 0x631948; ELit 8] 
  (PRun [0x72c28] (PExt 97 [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [0x71a0c] (PX XIStrncpy [] 
  (PRun [0x71a0c] (PX XIStrncpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemset [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemset [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [0x67048] (PDropRange (escale 4096 (EVar 94)) (ELit 65536) 
  (PRun [0x67070] (PDropRange (escale 4096 (EVar 94)) (ELit 65536) 
  (PRun [0x72c28] (PExt 97 [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [0x79a50] (PFresh 9 12 None 
  (PRun [] (PMmapIn PContra 
  (PRun [0x61250] (PExt 95 [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [0x61250] (PExt 95 [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemIsZero [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PSys YMunmap 
  (PRun [0x79f84] (PHandoff 201)))))))))))))))))))))))))))))))))))) PContra))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition shape_root : shape := (SHole 201).
(* At LPS 727298f3 the root run is checked at each value
   [rz] of the run's CONFIG_RSEQ flag, and the state it hands off at 201 is
   computed from that run ([Bo0CertK_root_0.v], [Bo0CertK_root_1.v]), not recorded.

   The plan's one fresh-variable literal, [EVar 94], is four below the run's:
   [V_GID] and the readable auxv values add four fresh variables before it, so
   [vsh_root] maps [v >= 12 -> v + 4].  Where the plan names [EVar 94], the run's one mapping
   is [4096 * EVar 98], at both rz; with this map the run reaches handoff 201 at
   both rz. *)
Definition vsh_root (v : nat) : nat := if Nat.ltb v 12 then v else v + 4.
Definition planK_root_k : plan := psh vsh_root planK_root.

Definition planK_201 : plan :=
  PSplit (EVar 6) 10
 (PFresh 10 12 (Some (eadd (escale 32768 (EVar 0)) (escale 4096 (EVar 10))))
  (PRun [0x61250] (PExt 95 [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XMemcpy [] 
  (PRun [] (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 376))) 3935) 0 4095) (PFact (KRange (EVar 376) 0 1) (PHavoc [1; 5; 6; 7; 28; 29; 30; 31]%nat (PHandoff 202))))))))))))))))
 (PFresh 10 12 (Some (eadd (escale 32768 (EVar 0)) (escale 4096 (EVar 10))))
  (PRun [0x61250] (PExt 95 [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XMemcpy [] 
  (PRun [] (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 376))) 3935) 0 4095) (PFact (KRange (EVar 376) 0 1) (PHavoc [1; 5; 6; 7; 28; 29; 30; 31]%nat (PHandoff 202)))))))))))))))).

Definition shape_201 : shape := (SCase (EVar 6) 10 (SHole 202) (SHole 202)).
(* At LPS 727298f3 the 201 run starts from the computed
   [HS_201 r] ([Bo0CertK_root.v]) at each rz, and the state it hands off at 202
   is computed ([Bo0CertK_201_0.v], [Bo0CertK_201_1.v]), not recorded.

   The plan names one fresh variable of the root run, [EVar 376], numbered six
   lower than the root run numbers it ([HS_201 r]'s counter is 382), so [vsh_201] maps
   [v >= 12 -> v + 6].  With that map the
   run reaches 202 at both rz with counter 448.
   The plan splits on [EVar 6] into two
   arms, and the state at 202 is the join of the two arms' states
   ([PlanRegenK.collect_handoffs], [join_states]); [cert_201] checks the plan
   against it at both rz. *)
Definition vsh_201 (v : nat) : nat := if Nat.ltb v 12 then v else v + 6.
Definition planK_201_k : plan := psh vsh_201 planK_201.

Definition planK_202 : plan :=
  PSys YBrk
 (PRun [] (PSplit (EVar 5) 0x7fff5
 (PBrk2
  (PRun [] (PMmap PContra 
  (PFact (KDisj (SA (ELit 0x7fff7000) 0) (ELit 0x100000001000) (SA (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 442)) (ELit 4096)) 0) (ELit 4096)) (PRun [] (PMprotect PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemset [] 
  (PRun [] (PX XIMemset [] 
  (PRun [0x80b60] (PCase2 (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 376))) 3935) 4030
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 476)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 1)))))))))))))))))))))))))))))))))))))))))
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 476)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 1))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (PRun [] (PMmapIn PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemset [] 
  (PRun [] (PX XIMemset [] 
  (PRun [0x80b60] (PCase2 (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 376))) 3935) 4030
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 475)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 0)))))))))))))))))))))))))))))))))))))))))
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 475)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 0))))))))))))))))))))))))))))))))))))))))))))))))) PContra)))
 (PSys YBrk
  (PRun [] (PMmap PContra 
  (PFact (KDisj (SA (ELit 0x7fff7000) 0) (ELit 0x100000001000) (SA (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 442)) (ELit 4096)) 0) (ELit 4096)) (PRun [] (PMprotect PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemset [] 
  (PRun [] (PX XIMemset [] 
  (PRun [0x80b60] (PCase2 (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 376))) 3935) 4030
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 476)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 1)))))))))))))))))))))))))))))))))))))))))
   (PRun [0x4aab4] (PJoin e_sp0 (-2280) 8 
  (PRun [] (PMmap PContra 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PMmap PContra 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XIMemcpy [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [] (PX XMemset [] 
  (PRun [0x8dc68] (PJoin (ELit 0) 6024476 4 (PJoin (ELit 0) 3022220 4 (PAbsWord (ELit 0) 1771016 8 2 3 (PAbsWord (ELit 0) 1771040 4 2 3 (PAbsWord (ELit 0) 6024476 4 0 1 (PAbsWord (ELit 0) 3022220 4 0 1 (PAbsWord (EMd Instr.M_MUL (ELit 4096) (EVar 476)) 16 8 0 18446744073709551615 (PHavoc [5; 6; 7; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat (PFact (KRange (EVar 376) 0 1) (PHandoff 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition shape_202 : shape := (SCase (EVar 5) 524277 (SAlt2 (SHole 1) (SHole 0)) (SHole 1)).
(* At LPS 727298f3 the 202 run starts from the computed
   [HS_202 r] ([Bo0CertK_201.v]) at each rz, and the states it hands to the
   main phase, [HS_as0 r 0] and [HS_as0 r 1], are computed
   ([Bo0CertK_202_0.v], [Bo0CertK_202_1.v]), not recorded.

   The plan names fresh variables of the earlier runs ([EVar 376], [EVar 442]);
   both are numbered six lower than this run numbers them ([HS_202 r]'s counter is 448),
   so [vsh_202] maps [v >= 12 -> v + 6].  With it the run reaches the
   main-phase handoff at pc 580712 at both rz; [HSL_202_0]/[HSL_202_1] collect
   the states it hands off there, and [cert_202] checks the shifted plan. *)
Definition vsh_202 (v : nat) : nat := if Nat.ltb v 12 then v else v + 6.
Definition planK_202_k : plan := psh vsh_202 planK_202.

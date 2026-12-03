(* SPDX-License-Identifier: MIT *)
(*            (               )           , lps         , images v6,      the B start-up plan for CONFIG_RSEQ = false,
   re-derived by running the checker in Rocq:          's derivation (RSP span / brk fix, RLB relayout and PR.repair in regen mode, from
   asan_a_init false, over the old B plan StartupPlanAsan b0f882fd),
   with ONE changed input: the globals-registration chain before each PHandoff is 2 (PRun [] / PX XMemset []) pairs
   longer (a Rocq function over the template plan: v6 registers 63 asan_globals records, the template's chains were
   set for 61), so that every handoff is at main's entry (checked in the run: pc = RtSymsB.s_main at all 4).
   Written by              from the printed PR.flat; do not edit by hand. startup_plan_ranges: unchanged from the
   previous text (the old windows plus the added runs, as RtSymsB symbol plus words). *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS Require Import AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS Require Import StartupJSAsanRz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtSymsB.
Module RSB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtSymsB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Definition startup_plan_r6 : plan :=
  PRun []
  (PMprotect PSpin
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PUnvis (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PGhost (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 0))))))))))))))))).

Definition startup_plan_r7 : plan :=
  PRun []
  (PMprotect PSpin
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PUnvis (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PGhost (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 0))))))))))))))))).

Definition startup_plan_r5 : plan :=
  PRun []
  (PBump 84
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 8192) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 8192) (ELit 65536) (ELit 6221824)
  (PCaseDisj (ELit 2147446784) (EMd Instr.M_MUL (ELit 4096) (EVar 84)) startup_plan_r6 startup_plan_r7))))).

Definition startup_plan_r9 : plan :=
  PRun []
  (PBump 84
  (PIntroW 4295491576 [KRange (EVar 84) 1 34359736318; KDisj {| a_base := ELit 2147446784; a_off := 0 |} (ELit 17592186048512) {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 84); a_off := 0 |} (ELit 8192); KDisj {| a_base := ELit 65536; a_off := 0 |} (ELit 6221824) {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 84); a_off := 0 |} (ELit 8192)]
  (PGhost (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PUnvis (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 0))))))))))))))))).

Definition startup_plan_r8 : plan :=
  PRun []
  (PMmapIn PSpin startup_plan_r9 PSpin).

Definition startup_plan_r4 : plan :=
  PBrk2S startup_plan_r5 startup_plan_r8.

Definition startup_plan_r11 : plan :=
  PRun [275804]
  (PJoin (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (-2280) 8
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [544692] (PHandoff 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_r12 : plan :=
  PRun [275804]
  (PJoin (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (-2280) 8
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [544692] (PHandoff 1000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_r10 : plan :=
  PRename [(26%nat, 22%nat); (59%nat, 23%nat); (84%nat, 24%nat); (85%nat, 25%nat); (182%nat, 26%nat); (183%nat, 27%nat); (184%nat, 28%nat); (185%nat, 29%nat); (186%nat, 30%nat); (187%nat, 31%nat); (188%nat, 32%nat); (189%nat, 33%nat); (190%nat, 34%nat); (191%nat, 35%nat); (192%nat, 36%nat); (193%nat, 37%nat); (194%nat, 38%nat); (195%nat, 39%nat); (196%nat, 40%nat); (197%nat, 41%nat)]
  (PCase2 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 22))) (ELit 36703)) 4030 startup_plan_r11 startup_plan_r12).

Definition startup_plan_r3 : plan :=
  PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemcpy []
  (PRun []
  (PSys YBrk
  (PRun []
  (PVia 0 js_f_0 183 startup_plan_r4 startup_plan_r10)))))))))))).

Definition startup_plan_r16 : plan :=
  PRun []
  (PMprotect PSpin
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PUnvis (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PGhost (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 3))))))))))))))))).

Definition startup_plan_r17 : plan :=
  PRun []
  (PMprotect PSpin
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PUnvis (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PGhost (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 3))))))))))))))))).

Definition startup_plan_r15 : plan :=
  PRun []
  (PBump 84
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 8192) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 8192) (ELit 65536) (ELit 6221824)
  (PCaseDisj (ELit 2147446784) (EMd Instr.M_MUL (ELit 4096) (EVar 84)) startup_plan_r16 startup_plan_r17))))).

Definition startup_plan_r19 : plan :=
  PRun []
  (PBump 84
  (PIntroW 4295491576 [KRange (EVar 84) 1 34359736318; KDisj {| a_base := ELit 2147446784; a_off := 0 |} (ELit 17592186048512) {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 84); a_off := 0 |} (ELit 8192); KDisj {| a_base := ELit 65536; a_off := 0 |} (ELit 6221824) {| a_base := EMd Instr.M_MUL (ELit 4096) (EVar 84); a_off := 0 |} (ELit 8192)]
  (PGhost (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 84)) (ELit 4096)) (ELit 4096)
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 85)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PBump 182
  (PFog 1 8192
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PUnvis (EMd Instr.M_MUL (ELit 4096) (EVar 5)) (ELit 8192)
  (PHavocBrk 6287360 2153771008
  (PHavoc [1%nat; 5%nat; 6%nat; 7%nat; 11%nat; 12%nat; 13%nat; 14%nat; 15%nat; 16%nat; 17%nat; 28%nat; 29%nat; 30%nat; 31%nat] (PMerge 3))))))))))))))))).

Definition startup_plan_r18 : plan :=
  PRun []
  (PMmapIn PSpin startup_plan_r19 PSpin).

Definition startup_plan_r14 : plan :=
  PBrk2S startup_plan_r15 startup_plan_r18.

Definition startup_plan_r21 : plan :=
  PRun [275804]
  (PJoin (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (-2280) 8
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [544692] (PHandoff 2000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_r22 : plan :=
  PRun [275804]
  (PJoin (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (-2280) 8
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 42)) (ELit 1048576) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 43)) (ELit 8388608) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 60)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [544692] (PHandoff 3000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_r20 : plan :=
  PRename [(26%nat, 22%nat); (59%nat, 23%nat); (84%nat, 24%nat); (85%nat, 25%nat); (182%nat, 26%nat); (183%nat, 27%nat); (184%nat, 28%nat); (185%nat, 29%nat); (186%nat, 30%nat); (187%nat, 31%nat); (188%nat, 32%nat); (189%nat, 33%nat); (190%nat, 34%nat); (191%nat, 35%nat); (192%nat, 36%nat); (193%nat, 37%nat); (194%nat, 38%nat); (195%nat, 39%nat); (196%nat, 40%nat); (197%nat, 41%nat)]
  (PCase2 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 22))) (ELit 36703)) 4030 startup_plan_r21 startup_plan_r22).

Definition startup_plan_r13 : plan :=
  PVisSlice (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 4096) (EVar 26))) (ELit (-8421376))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 16) (EVar 6)) (EMd Instr.M_MUL (ELit (-4096)) (EVar 26))) (ELit 32768))
  (PX XMemset []
  (PDropRange (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 0)) (EMd Instr.M_MUL (ELit 512) (EVar 26))) (ELit 2146398208)) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2) (EVar 6)) (EMd Instr.M_MUL (ELit (-512)) (EVar 26))) (ELit 4096))
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 59)) (ELit 11571200) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XMemcpy []
  (PRun []
  (PSys YBrk
  (PRun []
  (PVia 3 js_f_3 183 startup_plan_r14 startup_plan_r20)))))))))))))).

Definition startup_plan_r2 : plan :=
  PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 241)) (ELit 8388608) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 241)) (ELit 8388608) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 242)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 242)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 243)) (ELit 65536) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 243)) (ELit 65536) (ELit 65536) (ELit 6221824)
  (PCaseDisjJ (ELit 2147446784) (EMd Instr.M_MUL (ELit 4096) (EVar 243)) 363032 []
  (PBump 276
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 292)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 292)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemIsZero []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 357)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 357)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 358)) (ELit 4096) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 358)) (ELit 4096) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PSys YMunmap
  (PRename [(43%nat, 10%nat); (44%nat, 11%nat); (77%nat, 12%nat); (206%nat, 13%nat); (223%nat, 14%nat); (224%nat, 15%nat); (241%nat, 16%nat); (242%nat, 17%nat); (243%nat, 18%nat); (292%nat, 19%nat); (357%nat, 20%nat); (358%nat, 21%nat); (387%nat, 22%nat); (388%nat, 23%nat); (389%nat, 24%nat); (390%nat, 25%nat)]
  (PRun [463568]
  (PFresh 10 12 (Some (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (ELit (-32768))))
  (PRun []
  (PCase2 (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 2) (EVar 6)) (EMd Instr.M_MUL (ELit (-512)) (EVar 26))) (ELit 11776)) 7679 startup_plan_r3 startup_plan_r13)))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_r1 : plan :=
  PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [385940]
  (PDropRange (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 65536)
  (PRun [434036]
  (PX XSniff []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 206)) (ELit 3727360) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 206)) (ELit 3727360) (ELit 65536) (ELit 6221824)
  (PRun [353340]
  (PX XHeapSort []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 223)) (ELit 137439023104) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 223)) (ELit 137439023104) (ELit 65536) (ELit 6221824)
  (PDropRange (ELit 817784) (ELit 4784)
  (PRun [462236]
  (PFresh 9 12 None
  (PRun []
  (PMmapIn PSpin startup_plan_r2 PSpin))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan : plan :=
  PRun []
  (PX XIMemset []
  (PRun []
  (PX XEnvScan []
  (PRun []
  (PX XPnScan []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PSys YSetTid
  (PRun []
  (PRun [722688]
  (PHavocCell (ELit 6279640) 8
  (PRun [434036]
  (PX XSniff []
  (PRun []
  (PMmap PSpin
  (PRun []
  (PMmap PSpin
  (PRun []
  (PMmap PSpin
  (PRun [429400]
  (PX XIStrncpy []
  (PRun [429400]
  (PX XIStrncpy []
  (PRun []
  (PMmap PSpin
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 65536) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 32768) (EVar 0)) (EMd Instr.M_MUL (ELit 16) (EVar 6))) (ELit (-8388608))) (EAlu Instr.ALU_ADD (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit (-32768)) (EVar 0)) (EMd Instr.M_MUL (ELit (-16)) (EVar 6))) (ELit 140737496743936))
  (PShDisj (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 65536) (ELit 65536) (ELit 6221824)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PRun [427376]
  (PGcKeep [(EMd Instr.M_MUL (ELit 4096) (EVar 77), ELit 1536); (EAlu Instr.ALU_ADD (EMd Instr.M_MUL (ELit 4096) (EVar 77)) (ELit 5808), ELit 16)]
  (PRun [427376]
  (PRun [427376] startup_plan_r1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_ranges : list (Z * nat) := [(0x34c08, 448%nat); (0x370c4, 640%nat); (0x382c4, 320%nat); (0x3b8c4, 320%nat); (0x3bec4, 320%nat); (0x3fcc4, 192%nat); (0x40ac4, 320%nat); (0x412c4, 256%nat); (0x41cc4, 1088%nat); (0x431c4, 1024%nat); (0x445c4, 320%nat); (0x44dc4, 1088%nat); (0x465c4, 320%nat); (0x4b328, 256%nat); (0x4c328, 320%nat); (0x4d5c0, 6848%nat); (0x561c0, 384%nat); (0x56ac0, 512%nat); (0x573c0, 448%nat); (0x57bc0, 192%nat); (0x585c0, 576%nat); (0x58fc0, 320%nat); (0x596c0, 384%nat); (0x5d3c0, 256%nat); (0x5dbc0, 256%nat); (0x5e0c0, 1344%nat); (0x5fcc0, 512%nat); (0x605c0, 1344%nat); (0x626c0, 448%nat); (0x62fc0, 320%nat); (0x646c0, 256%nat); (0x64dc0, 1024%nat); (0x65fc0, 3456%nat); (0x69cc0, 1344%nat); (0x6b2c0, 1088%nat); (0x6d5c0, 640%nat); (0x6e1c0, 960%nat); (0x6f5c0, 512%nat); (0x701c0, 384%nat); (0x70ac0, 2048%nat); (0x72cc0, 448%nat); (0x747c0, 704%nat); (0x756c0, 320%nat); (0x76ec0, 640%nat); (0x779c0, 448%nat); (0x781c0, 320%nat); (0x7ecc0, 704%nat); (0x81bc0, 256%nat); (0x84ac0, 448%nat); (0x85674, 192%nat); (0x86cc0, 64%nat); (0x87cf8, 64%nat); (0xafdc4, 1280%nat); (0xb14c4, 256%nat); (0xb1bc4, 1280%nat); (0xb4fc4, 384%nat); (0xba0c4, 1024%nat); (0xbbcc4, 832%nat); (0xbccc4, 256%nat)]%Z ++
  [(RSB.s__ZN6__asan9Allocator21InitLinkerInitializedERKNS_16AllocatorOptionsE + 360, 88%nat);
   (RSB.s___interceptor_strlen + 340, 2%nat);
   (RSB.s__ZN6__asan26InitializeAsanInterceptorsEv, 212%nat)].

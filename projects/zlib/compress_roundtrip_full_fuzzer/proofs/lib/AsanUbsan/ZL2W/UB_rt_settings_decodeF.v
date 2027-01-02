(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_settings_decodeF — rt_settings_decode(c, s) on the both-image (ASan + UBSan 1.3.1) with the plan S
      placed anywhere the harness may put it (pc-inflate           ,           s3).  NEW.
    [rtb_settings_decode_stmtF] is UB_rt_settings_decode's frozen [rtb_settings_decode_stmt] with ONE premise
    changed, as UA_rt_settings_decodeF does for A: the frozen [bv_unsigned sp <= S] becomes the disjunction
      bv_unsigned sp <= S
      \/ (S + 28 <= lo /\ (S + 28 <= pcb_img_lo \/ pcb_img_hi <= S)
          /\ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP))).
    The right disjunct is the ASan fake arm (the plan in the fake frame below lo, outside the image and outside the
    shadow of user space).  Every other premise and the conclusion are the frozen text, word for word.  It is
           's UB_rt_plan_chainB0.rtb_settings_decode_stmtF (SDF) token for token (UTOP is Lib.Mem's, through Tac;
    pcb_img_lo / pcb_img_hi have B0's values, defined here).
    UB_rt_settings_decode_pf proves it (rtb_settings_decode_proofF), one state after each byte read, and the frozen
    statement from it (rtb_settings_decode_proof_h). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA2
  AsanUbsan.ZL2W.UB_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  AsanUbsan.ZL2W.UB_rt_cur.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the both-image's loaded image [       ,         ) (       's UB_rt_plan_chainB0 l.388-389, the same names) *)
Definition pcb_img_lo : Z := 0x10000.
Definition pcb_img_hi : Z := 0x5ff000.

Definition rtb_settings_decode_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m UB_rt_settings_decode.rtb_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S
     \/ (S + 28 <= lo /\ (S + 28 <= pcb_img_lo \/ pcb_img_hi <= S)
         /\ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad UB_rt_settings_decode.rtb_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).

(** the frozen statement is this one at the left disjunct *)
Lemma rtb_settings_decode_frozen_of_F : rtb_settings_decode_stmtF -> rtb_settings_decode_stmt.
Proof.
  unfold rtb_settings_decode_stmtF, rtb_settings_decode_stmt. intros HF.
  intros until junk. intros ST LO LOG EA0 EA1 C0 CA CH S0 SA SH CUR DAT LEN SET Hp Hp2 Hn SC ZS AP AS AT SPC SPS.
  eapply HF; first [ exact (or_introl SPS) | eassumption ].
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
Import ListNotations.
Open Scope Z_scope.

Definition SU_BUILD_MODE : Z := AddrUS.f_build_mode.

 
Fixpoint bm_extrasU (fe : Z) (payload : list byte) (pc : Z) (k : nat) : list Z * Z :=
  match k with
  | O => ([], pc)
  | S k' => let '(c, pc1) := U_u32.obyte fe payload pc in
            let '(rest, pc2) := bm_extrasU fe payload pc1 k' in
            (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21) :: rest, pc2)
  end.

 
Definition build_mode_funU (fe : Z) (payload : list byte) (pc0 : Z) : list Z * Z * Z :=
  let '(b, pc1) := U_u32.obyte fe payload pc0 in
  let '(nx, pc2) := U_u32.obyte fe payload pc1 in
  let base := Prelim.znth ZArmsD.GZ_BASE (b mod 5) in
  let '(ex, pc3) := bm_extrasU fe payload pc2 (Z.to_nat (nx mod 7)) in
  let s := (if base =? 0 then [] else [base]) ++ ex in
  (s, ZArmsD.gz_rw s, pc3).

Definition U_build_mode_SU_post (x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA pmode prw : Z) (v : vmc) (payload : list byte) (lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x1 x10 x11 x12 x13 x14 x15 x16 : word) (m' : word -> option byte),
    let '(s, rw, pc') := build_mode_funU (mv_frame_end v) payload (mv_pc v) in
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4); (sp - 96, sp)] m m' /\ wmono psegsUS m m'
    /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp
    /\ VAT psegsUS m' vA (set_pc v pc') /\ u8ro psegsUS m' (mv_prog v) payload
    /\ bytes_at psegsUS m' pmode (Stdio.to_bytes (s ++ [0])) /\ rw_cells psegsUS m' prw [C4 (Z_to_bv 64 rw)].

 
Definition U_build_mode_SU_stmt : Prop :=
  forall (sp vA pmode prw lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (mb : list (bv 8)) (w0 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) payload -> mem_inv psegsUS m -> u8_pre vA v payload ->
  length mb = 8%nat -> rw_cells psegsUS m pmode [CB 8 mb] -> rw_cells psegsUS m prw [C4 w0] ->
   
  prw mod 4 = 0 -> 0 < pmode -> pmode + 8 <= 2^64 ->
   
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  (pmode + 8 <= sp - 96 \/ sp <= pmode) -> (prw + 4 <= sp - 96 \/ sp <= prw) ->
   
  stk psegsUS m lo sp -> lo + 96 <= sp -> sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegsUS (U_build_mode_SU_post x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                F fc x1 sp vA pmode prw v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_BUILD_MODE) fc None m (seg_rom psegsUS)).

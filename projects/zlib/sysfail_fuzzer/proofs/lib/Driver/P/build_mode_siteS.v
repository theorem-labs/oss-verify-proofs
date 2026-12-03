(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.    
Import ListNotations.
Open Scope Z_scope.

Definition S_BUILD_MODE : Z := AddrPS.f_build_mode.

 
Fixpoint bm_extras (fe : Z) (payload : list byte) (pc : Z) (k : nat) : list Z * Z :=
  match k with
  | O => ([], pc)
  | S k' => let '(c, pc1) := obyte fe payload pc in
            let '(rest, pc2) := bm_extras fe payload pc1 k' in
            (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21) :: rest, pc2)
  end.

 
Definition build_mode_fun (fe : Z) (payload : list byte) (pc0 : Z) : list Z * Z * Z :=
  let '(b, pc1) := obyte fe payload pc0 in
  let '(nx, pc2) := obyte fe payload pc1 in
  let base := Prelim.znth ZArmsD.GZ_BASE (b mod 5) in
  let '(ex, pc3) := bm_extras fe payload pc2 (Z.to_nat (nx mod 7)) in
  let s := (if base =? 0 then [] else [base]) ++ ex in
  (s, ZArmsD.gz_rw s, pc3).

Definition P_build_mode_S_post (x2 x3 x4 x8 x9 x11 x12 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (vA pmode prw : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x13 x14 x15 x16 x17 x28 : word) (m' : word -> option byte),
    let '(s, rw, pc') := build_mode_fun (mv_frame_end v) payload (mv_pc v) in
    ms' = MS (mkR ra x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ VAT psegsS m' vA (set_pc v pc') /\ u8ro psegsS m' (mv_prog v) payload
    /\ bytes_at psegsS m' pmode (Stdio.to_bytes (s ++ [0])) /\ rw_cells psegsS m' prw [C4 (Z_to_bv 64 rw)].

 
Definition P_build_mode_S_stmt : Prop :=
  forall (vA pmode prw : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (mb : list (bv 8)) (w0 : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> opnd_pre vA v payload ->
  length mb = 8%nat -> rw_cells psegsS m pmode [CB 8 mb] -> rw_cells psegsS m prw [C4 w0] ->
   
  (pmode + 8 <= vA \/ vA + VSIZE <= pmode) -> (prw + 4 <= vA \/ vA + VSIZE <= prw) -> (pmode + 8 <= prw \/ prw + 4 <= pmode) ->
  (pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode) -> (prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw) ->
  evt psegsS (P_build_mode_S_post x2 x3 x4 x8 x9 (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31
                F fc x1 vA pmode prw v payload m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 pmode) (Z_to_bv 64 prw) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
             x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_BUILD_MODE) fc None m (seg_rom psegsS)).

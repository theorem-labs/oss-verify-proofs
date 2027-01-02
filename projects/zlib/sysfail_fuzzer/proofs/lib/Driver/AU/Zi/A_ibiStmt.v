(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUo.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation wz z := (Z_to_bv 64 z).
Definition A_IBI : Z := AddrAUS.f_inflateBackInit_.
Definition A_IBI_RA_ZA : Z := AddrAUS.f_inflateBackInit_ + 0x13c.
Definition IBI_STATE_SIZE : Z := AddrAUo.osz_inflate_state.
Definition abiA_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
  rw_cells psegsAUS m (sp - 48) [CB 8 jk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
Definition abi_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (wz msg); C8 (wz st); C8 (wz zah); C8 (wz zfh); C8 (wz opq)].
Definition abi_state_cells (j0 j1 jp j3 j3' j4 : list byte) (wb w : Z) : list cell :=
  [CB 32 j0; C4 (wz 32768); CB 32 j1; C4 (wz wb); C4 (wz (2 ^ wb)); C4 (wz 0); C4 (wz 0); CB 4 jp; C8 (wz w);
   CB 4000 j3; CB 3064 j3'; C4 (wz 1); CB 12 j4].
Definition abiA_geo (sp lo pv : Z) : Prop :=
  lo + 48 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ AddrAUS.img_hi <= pv /\ AddrAUS.img_hi <= lo.
Definition abiA_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (sp - 48) 48
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.
Section Stmts.
Context {rc : runConstT}.
Definition abiA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (VER vk msg st zah zfh opq wb w : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegsAUS m lo sp -> mem_inv psegsAUS m -> rt_cellsA m ->
    rw_cells psegsAUS m (pv + 48) (abi_strm msg st zah zfh opq) -> shz0 psegsAUS m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    8 <= wb <= 15 -> 0 < w < 2 ^ 64 ->
    AddrAUS.img_lo <= VER < AddrAUS.img_hi -> bytes_at psegsAUS m VER [Z_to_bv 8 49] ->
    u8ro psegsAUS m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (jk : list byte) (t0 a4 a5 a6 a7 : word),
       munch [(sp - 40, sp); (pv + 48, pv + 56)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' ->
       stk psegsAUS m' lo (sp - 48) -> abiA_frame sp m' jk x1 x8 x9 x18 x19 ->
       rw_cells psegsAUS m' (pv + 48) (abi_strm 0 st zah zfh opq) -> shz0 psegsAUS m' pv 112 ->
       evtF psegsAUS RNG Q
         (MS (mkR (wz A_IBI_RA_ZA) (wz (sp - 48)) x3 x4 t0 x6 x7 (wz SHB) (wz wb)
                  (wz opq) (wz 1) (wz IBI_STATE_SIZE) (wz zah) a4 a5 a6 a7
                  (wz w) (wz pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz zah) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz wb) (wz w) (wz VER) (wz 112)
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_IBI) fc None m (seg_rom psegsAUS)).
Definition abiA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegsAUS m lo (sp - 48) -> mem_inv psegsAUS m -> abiA_frame sp m jk x1 x8 x9 x18 x19 ->
    (stk psegsAUS m lo sp ->
       Q (MS (mkR x1 (wz sp) y3 y4 y5 y6 y7 x8 x9 (wz (-4)) y11 y12 y13 y14 (wz (-4)) y16 y17
                 x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (wz (sp - 48)) y3 y4 y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IBI_RA_ZA) fc None m (seg_rom psegsAUS)).
Definition abiA_zaS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (st wb w : Z) (body jk : list byte) (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abiA_geo sp lo pv -> abiA_fp RNG sp pv ->
    stk psegsAUS m lo (sp - 48) -> mem_inv psegsAUS m -> abiA_frame sp m jk x1 x8 x9 x18 x19 ->
    rw_cells psegsAUS m (pv + 56) [C8 (wz st)] -> shz0 psegsAUS m pv 112 ->
    8 <= wb <= 15 -> 0 < w < 2 ^ 64 ->
    rw_cells psegsAUS m S [CB (Z.to_nat IBI_STATE_SIZE) body] -> shz0 psegsAUS m S IBI_STATE_SIZE ->
    0 < S -> S mod 8 = 0 -> amem_rng S IBI_STATE_SIZE -> AddrAUS.img_hi <= S ->
    (S + IBI_STATE_SIZE <= sp - 48 \/ sp <= S) -> (pv + 112 <= S \/ S + IBI_STATE_SIZE <= pv) ->
    rng RNG S IBI_STATE_SIZE -> rng RNG (shadow_of S) (IBI_STATE_SIZE / 8) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96); (S + 7160, S + 7164)] m m' ->
       wmono psegsAUS m m' ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
       rw_cells psegsAUS m' (pv + 56) [C8 (wz S)] ->
       (exists j0 j1 jp j3 j3' j4, rw_cells psegsAUS m' S (abi_state_cells j0 j1 jp j3 j3' j4 wb w)) ->
       shz0 psegsAUS m' pv 112 -> shz0 psegsAUS m' S IBI_STATE_SIZE ->
       Q (MS (mkR x1 (wz sp) y3 y4 t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (wz (sp - 48)) y3 y4 y5 y6 y7 (wz SHB) (wz wb) (wz S) y11 y12 y13 y14 y15 y16 y17
               (wz w) (wz pv) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IBI_RA_ZA) fc None m (seg_rom psegsAUS)).
End Stmts.

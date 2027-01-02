(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zi Require Import A_irStmt A_leafStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_IGD : Z := AddrA.f_inflateGetDictionary.
 
Definition AGD_RT_HI : Z := (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x6c0).



Definition agdA_geo (sp lo pv S : Z) : Prop :=
  lo + 64 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 64 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrA.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrA.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrA.img_hi <= lo.
Definition agdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 64 - AM_STK) (64 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

 
Definition agd_dict (whave wnext : Z) (wbs : list byte) : list byte :=
  firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs) ++ firstn (Z.to_nat wnext) wbs.



Definition agd_apart (sp pv S P n : Z) : Prop :=
  0 < P /\ amem_rng P n /\ AGD_RT_HI <= P /\ (P + n <= sp - 64 - AM_STK \/ sp <= P)
  /\ (P + n <= pv \/ pv + 112 <= P) /\ (P + n <= S \/ S + 7176 <= P).

Section Stmts.
Context {rc : runConstT}.



Definition agdA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S D L : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode whave wnext W dl : Z) (wbs jd : list byte)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    agdA_geo sp lo pv S -> agdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 64) AM_STK ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= wnext <= whave -> whave <= Z.of_nat (length wbs) -> Z.of_nat (length wbs) <= 32768 -> 0 <= D < 2 ^ 64 -> 0 <= L < 2 ^ 64 ->
     
    (0 < whave ->
       rw_cells psegs m W [CB (length wbs) wbs] /\ agd_apart sp pv S W (Z.of_nat (length wbs))
       /\ shz0 psegs m W (Z.of_nat (length wbs)) /\ asan_win m W (Z.of_nat (length wbs))
       /\ rng RNG W (Z.of_nat (length wbs)) /\ win_shad_rng RNG W (Z.of_nat (length wbs))) ->
     
    (D <> 0 -> 0 < whave ->
       rw_cells psegs m D [CB (Z.to_nat whave) jd] /\ agd_apart sp pv S D whave
       /\ (D + whave <= W \/ W + Z.of_nat (length wbs) <= D)
       /\ shz psegs m D whave /\ asan_win m D whave /\ rng RNG D whave /\ win_shad_rng RNG D whave) ->
     
    (L <> 0 ->
       rw_cells psegs m L [C4 (Z_to_bv 64 dl)] /\ shz psegs m L 4 /\ agd_apart sp pv S L 4
       /\ (0 < whave -> L + 4 <= W \/ W + Z.of_nat (length wbs) <= L) /\ (L + 4 <= D \/ D + whave <= L)
       /\ rng RNG L 4 /\ rng RNG (shadow_of L) 1) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 64 - AM_STK, sp); (shadow_of (sp - 64 - AM_STK), shadow_of (sp - 64)); (D, D + whave); (L, L + 4)]
         m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' (sp - 64) AM_STK -> alfA_live m' pv S zah zfh mode ->
       rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)] ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 W)] ->
       (D <> 0 -> 0 < whave -> rw_cells psegs m' D [CB (Z.to_nat whave) (agd_dict whave wnext wbs)]) ->
       (L <> 0 -> rw_cells psegs m' L [C4 (Z_to_bv 64 whave)]) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 D) (Z_to_bv 64 L) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IGD) fc None m (seg_rom psegs)).
End Stmts.

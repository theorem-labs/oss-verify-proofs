(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_iinitStmt A_irStmt A_ir2Stmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.

Definition A_I2 : Z := AddrAS.f_inflateInit2_.                         
Definition A_I2_RA_ZA : Z := AddrAS.f_inflateInit2_ + 0x13c.           
Definition A_I2_RA_MS : Z := AddrAS.f_inflateInit2_ + 0x15c.           
Definition A_I2_RA_IR : Z := AddrAS.f_inflateInit2_ + 0x280.           
Definition A_I2_RA_ZF : Z := AddrAS.f_inflateInit2_ + 0x2a8.           

 
Definition ai2A_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : Prop :=
  rw_cells psegsAS m (sp - 112) [CB 8 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19;
                               C8 x18; C8 x9; C8 x8; C8 x1].



Definition ai2A_geo (sp lo pv : Z) : Prop :=
  lo + 112 + 144 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - 144 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ AddrAS.img_hi <= pv /\ AddrAS.img_hi <= lo.

 
Definition ai2A_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 112 - 144 - AM_STK) (112 + 144 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.



Definition ai2A_state (RNG : footprint) (sp pv S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S II_STATE_SIZE /\ AddrAS.img_hi <= S
  /\ (S + II_STATE_SIZE <= sp - 112 - 144 - AM_STK \/ sp <= S) /\ (pv + 112 <= S \/ S + II_STATE_SIZE <= pv)
  /\ rng RNG S II_STATE_SIZE /\ rng RNG (shadow_of S) (II_STATE_SIZE / 8)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (S + 8) (II_STATE_SIZE - 8).



Definition ai2_z (n : nat) : cell := CB n (repeat (Z_to_bv 8 0) n).
Definition ai2_zstate (pv : Z) : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180); ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96;
   ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].
Definition ai2_fresh (pv wr bits : Z) : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180); ai2_z 4; C4 (Z_to_bv 64 wr); C4 (Z_to_bv 64 wr); ai2_z 40;
   C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 bits); ai2_z 96; ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].

Section Stmts.
Context {rc : runConstT}.



Definition ai2A_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (VER vk msg st zah zfh opq w : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 48) (aii_strm msg st zah zfh opq) -> shz0 psegsAS m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    AddrAS.img_lo <= VER < AddrAS.img_hi -> bytes_at psegsAS m VER [Z_to_bv 8 49] ->
    u8ro psegsAS m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (jk : list byte) (a4 a5 a6 : word),
       munch [(sp - 112, sp); (pv + 48, pv + 56)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 112) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegsAS m' pv 112 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_ZA) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 II_STATE_SIZE) (Z_to_bv 64 zah) a4 a5 a6 x17
                  x18 (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) x21 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 (shadow_of (pv + 80))) x25 (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) x28 x29 x30 x31)
             F (Z_to_bv 64 zah) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_I2) fc None m (seg_rom psegsAS)).

 
Definition ai2A_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegsAS m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) y11 y12 y13 (Z_to_bv 64 (-4)) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZA) fc None m (seg_rom psegsAS)).



Definition ai2A_zaS : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeR6a.asan_memset_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (st zah zfh opq : Z) (body jk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y21 y25 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv -> ai2A_state RNG sp pv S ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m -> rt_cellsA m -> stk_shz0 psegsAS m (sp - 112) (144 + AM_STK) ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegsAS m pv 112 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> - 2 ^ 31 <= w < 2 ^ 31 ->
    rw_cells psegsAS m S [CB (Z.to_nat II_STATE_SIZE) body] -> length body = Z.to_nat II_STATE_SIZE ->
    shz0 psegsAS m S II_STATE_SIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (S + 8) (II_STATE_SIZE - 8) ->
     
    (~ ir2_ok w ->
     forall (m' : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 112 - AM_STK, sp); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (pv + 56, pv + 64);
              (S, S + II_STATE_SIZE)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 112) -> stk_shz0 psegsAS m' (sp - 112) (144 + AM_STK) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegsAS m' pv 112 ->
       rw_cells psegsAS m' S (ai2_zstate pv) -> shz0 psegsAS m' S II_STATE_SIZE ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_ZF) (Z_to_bv 64 (sp - 112)) y3 y4 t0 t1 t2 (Z_to_bv 64 (pv + 80))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 a4 a5 a6 a7
                  (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                  (Z_to_bv 64 w) t3 t4 t5 t6)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegsAS))) ->
     
    (ir2_ok w ->
     forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 112 - AM_STK, sp); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (pv + 56, pv + 64);
              (S, S + II_STATE_SIZE)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 112) -> stk_shz0 psegsAS m' (sp - 112) (144 + AM_STK) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegsAS m' pv 112 ->
       rw_cells psegsAS m' S (ai2_fresh pv (ir2_wrap w) (ir2_bits w)) -> shz0 psegsAS m' S II_STATE_SIZE ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_IR) (Z_to_bv 64 (sp - 112)) y3 y4 t0 t1 t2 (Z_to_bv 64 (pv + 80))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                  (Z_to_bv 64 w) t3 t4 t5 t6)
             F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) y21 (Z_to_bv 64 SHB)
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80))) y25
               (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZA) fc None m (seg_rom psegsAS)).

 
Definition ai2A_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : Z) (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 sv)] -> shz0 psegsAS m pv 112 ->
    (forall (m' : mem),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegsAS m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-2)) y11 y12 y13 (Z_to_bv 64 (-2)) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) y21 y22 y23 y24 (Z_to_bv 64 (shadow_of (pv + 56))) y26 y27
               y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZF) fc None m (seg_rom psegsAS)).

 
Definition ai2A_ir : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegsAS m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 (Z_to_bv 64 0) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_IR) fc None m (seg_rom psegsAS)).
End Stmts.

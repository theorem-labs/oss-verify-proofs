(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Definition A_IE : Z := AddrAS.f_inflateEnd.                        
Definition A_IE_RA_W : Z := AddrAS.f_inflateEnd + 0x128.           
Definition A_IE_RA_S : Z := AddrAS.f_inflateEnd + 0x15c.           
Definition IE_HEAD : Z := 16180.    
Definition IE_SYNC : Z := 16211.    

 
Definition aieA_frame (sp : Z) (m : mem) (x1 x8 x9 x18 x19 x20 x21 x22 : word) : Prop :=
  rw_cells psegsAS m (sp - 64) [C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Definition aie_strm (S zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].



Definition aieA_geo (sp lo pv S : Z) : Prop :=
  lo + 64 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 64
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 96 /\ (S + 96 <= lo \/ sp <= S)
  /\ (pv + 88 <= S \/ S + 96 <= pv + 56) /\ AddrAS.img_hi <= S /\ AddrAS.img_hi <= pv /\ AddrAS.img_hi <= lo.



Definition aieA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 64) 64
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4
  /\ rng RNG S 96 /\ rng RNG (shadow_of S) 12.



Definition aieA_fpz (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 64) 64
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4.

Section Stmts.
Context {rc : runConstT}.



Definition aieA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (aie_strm S zah zfh opq) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegsAS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    shz0 psegsAS m (pv + 56) 32 -> shz0 psegsAS m S 96 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> IE_HEAD <= mode <= IE_SYNC ->
    0 < W < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 64, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 64) ->
       aieA_frame sp m' x1 x8 x9 x18 x19 x20 x21 x22 ->
       rw_cells psegsAS m' (pv + 56) (aie_strm S zah zfh opq) ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegsAS m' (S + 88) [C8 (Z_to_bv 64 W)] ->
       shz0 psegsAS m' (pv + 56) 32 -> shz0 psegsAS m' S 96 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_W) (Z_to_bv 64 (sp - 64)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 opq) (Z_to_bv 64 zfh) x14 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IE) fc None m (seg_rom psegsAS)).



Definition aieA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (aie_strm S zah zfh opq) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegsAS m (S + 88) [C8 (Z_to_bv 64 0)] ->
    shz0 psegsAS m (pv + 56) 32 -> shz0 psegsAS m S 96 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> IE_HEAD <= mode <= IE_SYNC ->
    (forall (m' : mem) (a3 : word),
       munch [(sp - 64, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 64) ->
       aieA_frame sp m' x1 x8 x9 x18 x19 x20 x21 x22 ->
       rw_cells psegsAS m' (pv + 56) (aie_strm S zah zfh opq) ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegsAS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' (pv + 56) 32 -> shz0 psegsAS m' S 96 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_S) (Z_to_bv 64 (sp - 64)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 x14 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IE) fc None m (seg_rom psegsAS)).



Definition aieA_zfw : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 56) (aie_strm S zah zfh opq) -> shz0 psegsAS m (pv + 56) 32 ->
    0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (forall (a3 : word),
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_S) (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 pv) y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 zfh) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
               (Z_to_bv 64 pv) y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IE_RA_W) fc None m (seg_rom psegsAS)).

 
Definition aieA_zfs : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x8 x9 x18 x19 x20 x21 x22 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aieA_geo sp lo pv S -> aieA_fpz RNG sp pv ->    
    stk psegsAS m lo (sp - 64) -> mem_inv psegsAS m ->
    aieA_frame sp m x1 x8 x9 x18 x19 x20 x21 x22 ->
    rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S)] -> shz0 psegsAS m (pv + 56) 32 ->
    (forall (m' : mem) (a1 : word),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegsAS m' (pv + 56) 32 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IE_RA_S) fc None m (seg_rom psegsAS)).
End Stmts.

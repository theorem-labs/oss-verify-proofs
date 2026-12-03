(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

Definition A_DE : Z := AddrAS.f_deflateEnd.                  
Definition A_DE_RA_PB : Z := AddrAS.f_deflateEnd + 0x14c.    
Definition A_DE_L4 : Z := AddrAS.f_deflateEnd + 0x240.       
Definition A_DE_RA_ST : Z := AddrAS.f_deflateEnd + 0x270.    



Definition ade_tab : list (Z * Z * Z) :=
  [(AddrAS.f_deflateEnd + 0x150, 120, AddrAS.f_deflateEnd + 0x19c);
   (AddrAS.f_deflateEnd + 0x1a0, 112, AddrAS.f_deflateEnd + 0x1ec);
   (AddrAS.f_deflateEnd + 0x1f0, 96, AddrAS.f_deflateEnd + 0x23c)].
 
Definition ade_ras : list Z :=
  [A_DE_RA_PB; AddrAS.f_deflateEnd + 0x19c; AddrAS.f_deflateEnd + 0x1ec; AddrAS.f_deflateEnd + 0x23c].

 
Definition ade_ret (st : Z) : Z := if st =? 113 then -3 else 0.

 
Definition adeA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word) : Prop :=
  rw_cells psegsAS m (sp - 80) [CB 8 j; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].



Definition adeA_geo (sp lo pv S : Z) : Prop :=
  lo + 80 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 80
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 128 /\ (S + 128 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 128 <= pv) /\ AddrAS.img_hi <= S /\ AddrAS.img_hi <= pv /\ AddrAS.img_hi <= lo.

 
Definition adeA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 80) 80
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 128 /\ rng RNG (shadow_of S) 16.



Definition adeA_fpz (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 80) 80
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.

 
Definition ade_strm (S za zf opq : Z) : list cell :=
  [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq)].

Section Stmts.
Context {rc : runConstT}.



Definition adeA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st pb : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (ade_strm S za zf opq) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m (S + 16) [C8 (Z_to_bv 64 pb)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 128 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> drk_status_ok st -> 0 < pb < 2 ^ 64 ->
    (forall (m' : mem) (j : list byte) (a3 a4 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 80) ->
       adeA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       rw_cells psegsAS m' (pv + 56) (ade_strm S za zf opq) ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m' (S + 16) [C8 (Z_to_bv 64 pb)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 128 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DE_RA_PB) (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 opq) (Z_to_bv 64 pb) (Z_to_bv 64 zf) a3 a4 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zf) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DE) fc None m (seg_rom psegsAS)).

 
Definition adeA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) (ade_strm S za zf opq) ->
    rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m (S + 16) [C8 (Z_to_bv 64 0)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 128 ->
    0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> drk_status_ok st ->
    (forall (m' : mem) (j : list byte) (a1 a2 a3 a4 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 80) ->
       adeA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       rw_cells psegsAS m' (pv + 56) (ade_strm S za zf opq) ->
       rw_cells psegsAS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegsAS m' (S + 16) [C8 (Z_to_bv 64 0)] ->
       shz0 psegsAS m' pv 112 -> shz0 psegsAS m' S 128 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 pv) a1 a2 a3 a4 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (AddrAS.f_deflateEnd + 0x150)) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DE) fc None m (seg_rom psegsAS)).

 
Definition adeA_back : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem) (ra pv : Z)
         (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    In ra ade_ras -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> 0 <= pv < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 (ra + 4)) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 ra) fc None m (seg_rom psegsAS)).



Definition adeA_tfW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st L off ra p : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    In (L, off, ra) ade_tab -> adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 56) (ade_strm S za zf opq) -> rw_cells psegsAS m (S + off) [C8 (Z_to_bv 64 p)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 128 ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 < p < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 ra) (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 opq) (Z_to_bv 64 p) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 L) fc None m (seg_rom psegsAS)).

 
Definition adeA_tf0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st L off ra : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    In (L, off, ra) ade_tab -> adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 56) (ade_strm S za zf opq) -> rw_cells psegsAS m (S + off) [C8 (Z_to_bv 64 0)] ->
    shz0 psegsAS m pv 112 -> shz0 psegsAS m S 128 ->
    (forall a1 a2 : word,
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 pv) a1 a2 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 (ra + 4)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 L) fc None m (seg_rom psegsAS)).



Definition adeA_st : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq st : Z)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 56) (ade_strm S za zf opq) -> shz0 psegsAS m pv 112 ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 A_DE_RA_ST) (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DE_L4) fc None m (seg_rom psegsAS)).



Definition adeA_ret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S st : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : word) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    adeA_geo sp lo pv S -> adeA_fpz RNG sp pv ->    
    stk psegsAS m lo (sp - 80) -> mem_inv psegsAS m -> rt_cellsA m ->
    adeA_frame sp m j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
    rw_cells psegsAS m (pv + 56) [C8 sv] -> shz0 psegsAS m pv 112 -> drk_status_ok st ->
    (forall (m' : mem) (a1 : word),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegsAS m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (ade_ret st)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DE_RA_ST) fc None m (seg_rom psegsAS)).

End Stmts.

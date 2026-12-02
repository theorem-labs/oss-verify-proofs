(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_irkStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.

Definition A_IR : Z := AddrAS.f_inflateReset.                          


Definition A_IR_RA_MS : Z := AddrAS.f_inflateReset + 0x2f4.            
Definition A_IR_RA_ZF : Z := AddrAS.f_inflateReset + 0x178.            
 
Definition A_IR_K : Z := 18446744073709535436.    

 
Definition airA_geo (sp lo pv S : Z) : Prop :=
  lo + 144 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 144 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAS.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAS.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAS.img_hi <= lo.

 
Definition airA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 144 - AM_STK) (144 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.



Definition airA_frame (sp : Z) (m : mem) (jk : list byte) (pv S : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 144)
    [CB 8 jk; C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 (Z_to_bv 64 (S + 68)); C8 (Z_to_bv 64 A_IR_K); C8 (Z_to_bv 64 pv);
     C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section Stmts.
Context {rc : runConstT}.



Definition airA_cells (m : mem) (pv S : Z) (tin tout msg zah zfh opq dt adl : Z)
    (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z) (rqw rqb wb wsz whv wnx W : Z) : Prop :=
  rw_cells psegsAS m (pv + 16) [C8 (Z_to_bv 64 tin)]
  /\ rw_cells psegsAS m (pv + 40) [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 dt)]
  /\ rw_cells psegsAS m (pv + 96) [C8 (Z_to_bv 64 adl)]
  /\ shz0 psegsAS m pv 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (pv + 40) 16
  /\ airk_state0 m pv S mode last wrap hd fl dm tot head hold bits lc dc nx sane back
  /\ rw_cells psegsAS m (S + 20) [C4 (Z_to_bv 64 rqw)]
  /\ rw_cells psegsAS m (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 wsz); C4 (Z_to_bv 64 whv);
                                C4 (Z_to_bv 64 wnx)]
  /\ rw_cells psegsAS m (S + 88) [C8 (Z_to_bv 64 W)]
  /\ shz0 psegsAS m S 7176.



Definition airA_cells1 (m : mem) (pv S : Z) (zah zfh opq adl rqw rqb W' : Z) : Prop :=
  rw_cells psegsAS m (pv + 16) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegsAS m (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAS m (pv + 96) [C8 (Z_to_bv 64 (if rqw =? 0 then adl else Z.land rqw 1))]
  /\ shz0 psegsAS m pv 112
  /\ airk_state1 m pv S rqw
  /\ rw_cells psegsAS m (S + 20) [C4 (Z_to_bv 64 rqw)]
  /\ rw_cells psegsAS m (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                                C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAS m (S + 88) [C8 (Z_to_bv 64 W')]
  /\ shz0 psegsAS m S 7176.



Definition airA_vals (tin tout msg zah zfh opq adl mode rqw rqb wb W : Z) : Prop :=
  0 < zah < 2 ^ 64 /\ 0 < zfh < 2 ^ 64 /\ 0 <= tin < 2 ^ 64 /\ 0 <= tout < 2 ^ 64 /\ 0 <= msg < 2 ^ 64
  /\ 0 <= opq < 2 ^ 64 /\ 0 <= adl < 2 ^ 64 /\ 16180 <= mode <= 16211
  /\ 0 <= rqw < 2 ^ 31 /\ 0 <= rqb < 2 ^ 31 /\ 0 <= wb < 2 ^ 31 /\ 0 <= W < 2 ^ 64.



Definition airA : Prop :=
  CalleeF6a.asan_memset_run6aF ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m -> stk_shz0 psegsAS m (sp - 144) AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W ->
    (wb = rqb \/ W = 0) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp -> stk_shz0 psegsAS m' (sp - 144) AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl rqw rqb W ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR) fc None m (seg_rom psegsAS)).



Definition airA_fr : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W -> zfh mod 2 = 0 ->
    wb <> rqb -> W <> 0 ->
    (forall (m' : mem) (jk : list byte),
       munch [(sp - 144, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 144) ->
       airA_frame sp m' jk pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       airA_cells m' pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
         rqw rqb wb wsz whv wnx W ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_IR_RA_ZF) (Z_to_bv 64 (sp - 144)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 zfh) x14 (Z_to_bv 64 (S + 68))
                  (Z_to_bv 64 A_IR_K) x17
                  (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 (S + 64)) (Z_to_bv 64 (S + 88))
                  (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 S) x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR) fc None m (seg_rom psegsAS)).



Definition airA_zf : Prop :=
  CalleeF6a.asan_memset_run6aF ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 144) -> mem_inv psegsAS m -> rt_cellsA m -> stk_shz0 psegsAS m (sp - 144) AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    airA_frame sp m jk pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 68, S + 84); (S + 88, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp -> stk_shz0 psegsAS m' (sp - 144) AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl rqw rqb 0 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 144)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 (S + 64)) (Z_to_bv 64 (S + 88))
               (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (shadow_of (pv + 72)))
               (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 S) y28 y29 y30 y31)
          F (Z_to_bv 64 A_IR_RA_ZF) fc None m (seg_rom psegsAS)).
End Stmts.

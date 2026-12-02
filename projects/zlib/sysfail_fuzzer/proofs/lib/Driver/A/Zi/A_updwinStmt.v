(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.

Definition A_UW : Z := AddrAS.f_updatewindow.                         
Definition A_UW_RA_ZA : Z := AddrAS.f_updatewindow + 0xd8.            
Definition A_UW_WIN : Z := AddrAS.f_updatewindow + 0xf0.              



Definition uw_cells (wbits wsize whave wnext : Z) : list cell :=
  [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 wsize); C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)].
Definition uw_blk (m : mem) (S wbits wsize whave wnext win : Z) : Prop :=
  rw_cells psegsAS m (S + 68) (uw_cells wbits wsize whave wnext) /\ rw_cells psegsAS m (S + 88) [C8 (Z_to_bv 64 win)].

 
Definition lblit (bs : list byte) (o : nat) (src : list byte) : list byte :=
  firstn o bs ++ src ++ skipn (o + length src) bs.
Definition uw_out (wbits wsize whave wnext copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  let ws := 2 ^ wbits in
  let wh := if wsize =? 0 then 0 else whave in
  let wn := if wsize =? 0 then 0 else wnext in
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

 
Definition uwA_frame (sp : Z) (m : mem) (junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 112) [CB 8 junk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                               C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].



Definition uwA_geo (sp lo pv S : Z) : Prop :=
  lo + 112 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 96 /\ (S + 96 <= lo \/ sp <= S)
  /\ (pv + 88 <= S + 68 \/ S + 96 <= pv + 56) /\ AddrAS.img_hi <= S /\ AddrAS.img_hi <= lo.



Definition uwA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 112 - AM_STK) (112 + AM_STK)
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4
  /\ rng RNG (S + 68) 28 /\ rng RNG (shadow_of (S + 68)) 4.

Section Stmts.
Context {rc : runConstT}.



Definition auwA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext opq zah : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsAS m (pv + 64) [C8 (Z_to_bv 64 zah)] ->
    rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    uw_blk m S wbits wsize whave wnext 0 ->
    shz0 psegsAS m (pv + 56) 32 -> shz0 psegsAS m (S + 68) 28 ->
    0 <= wbits < 31 -> 0 <= opq < 2 ^ 64 -> 0 <= zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= e < 2 ^ 64 -> 0 <= copy < 2 ^ 64 ->
    (forall (m' : mem) (junk : list byte),
       munch [(sp - 112, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 112) ->
       uwA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsAS m' (pv + 64) [C8 (Z_to_bv 64 zah)] ->
       rw_cells psegsAS m' (pv + 80) [C8 (Z_to_bv 64 opq)] ->
       uw_blk m' S wbits wsize whave wnext 0 ->
       shz0 psegsAS m' (pv + 56) 32 -> shz0 psegsAS m' (S + 68) 28 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_UW_RA_ZA) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (2 ^ wbits)) (Z_to_bv 64 1) (Z_to_bv 64 zah) (Z_to_bv 64 0) x15 x16 x17
                  (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) x20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) x23
                  (Z_to_bv 64 (shadow_of (S + 88))) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zah) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegsAS)).



Definition auwA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    uw_blk m S wbits wsize whave wnext W ->
    shz0 psegsAS m (pv + 56) 32 -> shz0 psegsAS m (S + 68) 28 ->
    0 < W < 2 ^ 64 -> 0 <= e < 2 ^ 64 -> 0 <= copy < 2 ^ 64 ->
    (forall (m' : mem) (junk : list byte) (a0 a2 a3 : word),
       munch [(sp - 112, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 112) ->
       uwA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) [C8 (Z_to_bv 64 S)] ->
       uw_blk m' S wbits wsize whave wnext W ->
       shz0 psegsAS m' (pv + 56) 32 -> shz0 psegsAS m' (S + 68) 28 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e)
                  a0 (Z_to_bv 64 W) a2 a3 x14 x15 x16 x17
                  (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) x20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) x23
                  (Z_to_bv 64 (shadow_of (S + 88))) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_UW_WIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegsAS)).

 
Definition auwA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext : Z) (junk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegsAS m (S + 68) 28 ->
    (forall (m' : mem) (a1 a2 : word),
       munch [(S + 88, S + 96)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
       uw_blk m' S wbits wsize whave wnext 0 -> shz0 psegsAS m' (S + 68) 28 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 1) a1 a2 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) (Z_to_bv 64 0) y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_RA_ZA) fc None m (seg_rom psegsAS)).

 
Definition auwA_zaW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S -> 0 < W < 2 ^ 64 ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegsAS m (S + 68) 28 ->
    (forall (m' : mem) (a0 a2 : word),
       munch [(S + 88, S + 96)] m m' -> wmono psegsAS m m' ->
       uw_blk m' S wbits wsize whave wnext W -> shz0 psegsAS m' (S + 68) 28 ->
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) a0 (Z_to_bv 64 W) a2 y13 y14
                  y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
                  (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 A_UW_WIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) (Z_to_bv 64 W) y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_RA_ZA) fc None m (seg_rom psegsAS)).



Definition auwA_from_win : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeR6a.asan_memcpy_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z) (bs dcb junk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m -> rt_cellsA m -> stk_shz0 psegsAS m (sp - 112) AM_STK ->
    uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    uw_blk m S wbits wsize whave wnext W -> shz0 psegsAS m (S + 68) 28 ->
    rw_cells psegsAS m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegsAS m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 ->
     
    0 < W -> AddrAS.img_hi <= W -> amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
    (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) ->
    shz0 psegsAS m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) ->
    rng RNG W (2 ^ wbits) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG W (2 ^ wbits) ->
     
    (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> rng RNG (e - copy) copy ->
    (0 < copy ->
       amem_rng (e - copy) copy /\ (e <= sp - 112 - AM_STK \/ sp <= e - copy) /\ (e <= S + 68 \/ S + 96 <= e - copy)
       /\ shz psegsAS m (e - copy) copy /\ asan_win m (e - copy) copy
       /\ rng RNG (e - copy) copy /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (e - copy) copy) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (wh' wn' : Z) (bs' : list byte),
       uw_out wbits wsize whave wnext copy bs dcb = (wh', wn', bs') ->
       munch [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (S + 68, S + 96);
              (W, W + 2 ^ wbits)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp -> stk_shz0 psegsAS m' (sp - 112) AM_STK ->
       uw_blk m' S wbits (2 ^ wbits) wh' wn' W ->
       rw_cells psegsAS m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) y10 y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_WIN) fc None m (seg_rom psegsAS)).

End Stmts.

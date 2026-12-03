(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.

Definition A_DR : Z := AddrAUS.f_deflateReset.
Definition A_DR_RA : Z := AddrAUS.f_deflateReset + 0x2c.

Definition cfgA_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfgA_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfgA_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfgA_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

Definition cfg_tab_bytesA : list byte :=
  [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 192; Z_to_bv 8 231; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0;
   Z_to_bv 8 84; Z_to_bv 8 34; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 5; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0;
   Z_to_bv 8 84; Z_to_bv 8 34; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 6; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 84; Z_to_bv 8 34; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 1;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 128; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 4;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0;
   Z_to_bv 8 32; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 2; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 16;
   Z_to_bv 8 216; Z_to_bv 8 57; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0].

Example cfg_tab_bytesA_image :
  option_map (map bv_unsigned) (image_bytes psegsAUS AddrAUS.d_configuration_table 160)
  = Some (map bv_unsigned cfg_tab_bytesA).
Proof. vm_compute. reflexivity. Qed.

Definition cfgA_row (lv : Z) : list cell :=
  [C2 (Z_to_bv 64 (cfgA_good lv)); C2 (Z_to_bv 64 (cfgA_lazy lv)); C2 (Z_to_bv 64 (cfgA_nice lv));
   C2 (Z_to_bv 64 (cfgA_chain lv))].

Definition drA_frame (sp : Z) (m : mem) (x1 x8 x9 x18 x19 : word) : Prop :=
  exists j : list byte, rw_cells psegsAUS m (sp - 48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition drA_ms (bs ml pm ma ss msx la pl mc mlz lv st gm nm : word) : list cell :=
  [C8 bs; C4 ml; C4 pm; C4 ma; C4 ss; C4 msx; C4 la; C4 pl; C4 mc; C4 mlz; C4 lv; C4 st; C4 gm; C4 nm].

Definition drA_geo (sp lo pv S hd hs : Z) : Prop :=
  lo + 48 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ 0 < hd /\ hd mod 8 = 0 /\ amem_rng hd (2 * hs) /\ (hd + 2 * hs <= lo \/ sp <= hd)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ (hd + 2 * hs <= S \/ S + 5968 <= hd) /\ (hd + 2 * hs <= pv \/ pv + 112 <= hd)
  /\ AddrAUS.img_hi <= S /\ AddrAUS.img_hi <= pv /\ AddrAUS.img_hi <= hd /\ AddrAUS.img_hi <= lo.

Definition drA_fp (RNG : footprint) (sp pv S hd hs : Z) : Prop :=
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (sp - 48 - AM_STK) (48 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746
  /\ rng RNG hd (2 * hs) /\ rng RNG (shadow_of hd) (Z.of_nat (nshz hd (2 * hs)))
  /\ rng RNG (shadow_of AddrAUS.d_configuration_table) 20
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG hd (2 * (hs - 1)).

Section Stmts.
Context {rc : runConstT}.

Definition adrA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    stk psegsAUS m lo sp -> mem_inv psegsAUS m -> rt_cellsA m ->
    (forall (m' : mem) (a1 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' -> stk psegsAUS m' lo (sp - 48) ->
       drA_frame sp m' x1 x8 x9 x18 x19 ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 A_DR_RA) (Z_to_bv 64 (sp - 48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 pv) a1 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_DRK) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DR) fc None m (seg_rom psegsAUS)).

Definition adrA_lm : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memset_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs wsz lv : Z) (Q : machine_state -> Prop)
         (m : mem) (jws jih : word) (jh : list byte) (jhl : word)
         (bs ml pm ma ss msx la pl mc mlz st gm nm jins jmt jsl : word)
         (x1 x8 x9 x18 x19 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    drA_geo sp lo pv S hd hs -> drA_fp RNG sp pv S hd hs ->
    stk psegsAUS m lo (sp - 48) -> mem_inv psegsAUS m -> rt_cellsA m -> stk_shz0 psegsAUS m (sp - 48) AM_STK ->
    drA_frame sp m x1 x8 x9 x18 x19 ->
    rw_cells psegsAUS m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegsAUS m (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegsAUS m (S + 104) [C8 jws] ->
    rw_cells psegsAUS m (S + 120) [C8 (Z_to_bv 64 hd); C4 jih; C4 (Z_to_bv 64 hs)] ->
    rw_cells psegsAUS m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv) st gm nm) ->
    rw_cells psegsAUS m (S + 5928) [C4 jmt; C4 jins] -> rw_cells psegsAUS m (S + 5960) [C4 jsl] ->
    rw_cells psegsAUS m hd [CB (Z.to_nat (2 * (hs - 1))) jh] -> rw_cells psegsAUS m (hd + 2 * (hs - 1)) [C2 jhl] ->
    ro_cells psegsAUS m (AddrAUS.d_configuration_table + 16 * lv) (cfgA_row lv) ->
    shz0 psegsAUS m pv 112 -> shz0 psegsAUS m S 5968 -> shz0 psegsAUS m hd (2 * hs) ->
    shz0 psegsAUS m AddrAUS.d_configuration_table 160 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m hd (2 * (hs - 1)) ->
    0 <= wsz < 2 ^ 31 -> 256 <= hs <= 65536 -> 0 <= lv <= 9 ->
    (forall (m' : mem) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 48 - AM_STK, sp); (shadow_of (sp - 48 - AM_STK), shadow_of (sp - 48));
              (S + 104, S + 112); (S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964);
              (hd, hd + 2 * hs)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' -> stk psegsAUS m' lo sp -> stk_shz0 psegsAUS m' (sp - 48) AM_STK ->
       rw_cells psegsAUS m' (S + 104) [C8 (Z_to_bv 64 (2 * wsz))] ->
       rw_cells psegsAUS m' (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 hs)] ->
       rw_cells psegsAUS m' (S + 152)
         (drA_ms (Z_to_bv 64 0) (Z_to_bv 64 2) pm (Z_to_bv 64 0) (Z_to_bv 64 0) msx (Z_to_bv 64 0) (Z_to_bv 64 2)
                 (Z_to_bv 64 (cfgA_chain lv)) (Z_to_bv 64 (cfgA_lazy lv)) (Z_to_bv 64 lv) st
                 (Z_to_bv 64 (cfgA_good lv)) (Z_to_bv 64 (cfgA_nice lv))) ->
       rw_cells psegsAUS m' (S + 5928) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAUS m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsAUS m' hd [CB (Z.to_nat (2 * (hs - 1))) (repeat (Z_to_bv 8 0) (Z.to_nat (2 * (hs - 1))))] ->
       rw_cells psegsAUS m' (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 z5 z6 z7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 z28 z29 z30 z31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB) (Z_to_bv 64 0) y11 y12 y13 y14
               y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DR_RA) fc None m (seg_rom psegsAUS)).

End Stmts.

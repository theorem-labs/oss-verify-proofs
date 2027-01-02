(*                        (               ,            ):                           = the r2 ASan+UBSan twin of the 11-15 both
   text D17b/Both/DUA/Sp/A_tr_J.v (                     , replay 0): the join's cut points and the loop register file, same
   names (A_TR_JOIN0, A_TR_LOOP0, A_TR_TD0, A_TR_UNR0, lregs0); its walk lemmas are in A_tr_JW.v (the 11-15 split by name).
   Over the r2 ASan+UBSan pin 82286177, code read by symbol + offset (           's dis/target_run.rel.dis):
   join target_run+0x3648, loop head target_run+0x610, teardown target_run+0x3ae0, unreached target_run+0x3a20.
   r2 changes, forced by the r2 code and r2's ASpInv.lregsA (DUAU, c72e506e): the loop file is lregsA's: sp = SP,
   s0 = SPE, s1 = S1, s5 = FB + 160, s7 = shadow_of FB, s8 = 1, s10 = V, s11 = V + 576 (s2 s3 s4 s6 s9 free: x18 x19 x20 x22
   x25). The 11-15 both file had s3 = V + 576, s4 = V + 192, s5 = 16, s7 = SHF, s9 = SHB, s10 = V, s11 = 1 and took the raw
   shadow value SHF; r2's file takes the fake frame base FB (shadow_of FB is computed), as              's r2 ASan A_tr_J.
   So ASpInv.lregsA F SPE .. is lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) .. by unfolding. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_JOIN0 : Z := AddrAU.f_target_run + 0x3648.
Definition A_TR_LOOP0 : Z := AddrAU.f_target_run + 0x610.
Definition A_TR_TD0 : Z := AddrAU.f_target_run + 0x3ae0.
Definition A_TR_UNR0 : Z := AddrAU.f_target_run + 0x3a20.

(** the loop's register file over raw values (ASpInv.lregsA unfolds to it): sp = SP, s0 = SPE, s1 = S1, s5 = FB + 160,
    s7 = shadow_of FB, s8 = 1, s10 = V, s11 = V + 576; s2 s3 s4 s6 s9 free *)
Definition lregs0 (SP GP SPE S1 V FB : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 SP) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (Z_to_bv 64 (FB + 160)) x22 (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 1) x25
      (Z_to_bv 64 V) (Z_to_bv 64 (V + 576)) x28 x29 x30 x31.

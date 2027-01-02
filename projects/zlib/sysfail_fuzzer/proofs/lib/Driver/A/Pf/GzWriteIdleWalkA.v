(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWritePfA GzWriteFPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzWriteIdleWalkA.
  Context {rc : runConstT}.

   
  Lemma gz_write_len0_walkA : forall (RNG : footprint) (p buf size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 160 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 160 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 160 ->
    0 < p -> rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    evtF psegsAS RNG
      (fun ms' => exists m' : mem,
         ms' = MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz 0) (wz buf) (wz 0)
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsAS)
         /\ munch [(sp - 160, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz buf) (wz 0)
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAS.f_gz_write) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG p buf size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR SB BLK FP SEP.
    eapply gzw_headA;
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CSZ | exact SZR | lia | exact SB | exact BLK | exact FP | exact SEP | | | ].
    - intros _ m' j MU WM MI' ST' FR.
      apply gzw_p780A; [exact RIMG |].
      eapply gzw_epiA; [exact RIMG | exact RSTK | exact MI' | exact ST' | exact LO | exact SPH | exact FR |].
      intros ST2. apply evtF_done. exists m'. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI' | exact ST2].
    - intros NE. exfalso. apply NE. reflexivity.
    - intros NE. exfalso. apply NE. reflexivity.
  Qed.

   
  Lemma gzwrite_notw_walkA : forall (RNG : footprint) (p mode sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 32 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 32 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 32) 32 ->
    0 < p -> rw_cells psegsAS m (p + 24) [C4 (wz mode)] -> 0 <= mode < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 32 \/ sp <= p) ->
    mode <> GZF_WRITE_MODE ->
    evtF psegsAS RNG
      (fun ms' => exists (b13 b15 : word) (m' : mem),
         ms' = MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 b13 (wz SHB) b15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsAS)
         /\ munch [(sp - 32, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAS.f_gzwrite) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG p mode sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD MDR SB BLK FP SEP NE.
    eapply gzf_headA;
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CMD | exact MDR | exact SB | exact BLK | exact FP | exact SEP | | ].
    - intros _ m' y13 y15 MU WM MI' ST' FR.
      apply gzf_p196A; [exact RIMG |].
      eapply (gzf_epiA RNG _ 0);
        [exact RIMG | exact RSTK | exact MI' | exact ST' | exact LO | exact SPH | exact FR | lia |].
      intros ST2. apply evtF_done. exists y13, y15, m'. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI' | exact ST2].
    - intros E. exfalso. exact (NE E).
  Qed.

End GzWriteIdleWalkA.

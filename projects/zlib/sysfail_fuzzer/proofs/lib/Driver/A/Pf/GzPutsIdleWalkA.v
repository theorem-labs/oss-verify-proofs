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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWriteFPfA GzPutsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzPutsIdleWalkA.
  Context {rc : runConstT}.

   
  Lemma gzputs_notw_walkA : forall (RNG : footprint) (p mode sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 48) 48 ->
    0 < p -> rw_cells psegsAS m (p + 24) [C4 (wz mode)] -> 0 <= mode < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 48 \/ sp <= p) ->
    mode <> GZF_WRITE_MODE ->
    evtF psegsAS RNG
      (fun ms' => exists (b12 b14 : word) (m' : mem),
         ms' = MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 b12 (wz SHB) b14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsAS)
         /\ munch [(sp - 48, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAS.f_gzputs) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG p mode sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD MDR SB BLK FP SEP NE.
    eapply gzs_headA;
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CMD | exact MDR | exact SB | exact BLK | exact FP | exact SEP | | ].
    - intros _ m' j y12 y14 MU WM MI' ST' FR.
      eapply (gzs_epiA RNG _ (-1));
        [exact RIMG | exact RSTK | exact MI' | exact ST' | exact LO | exact SPH | exact FR | lia |].
      intros ST2. apply evtF_done. exists y12, y14, m'. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI' | exact ST2].
    - intros E. exfalso. exact (NE E).
  Qed.

   
  Lemma gzputs_errw_walkA : forall (RNG : footprint) (p er ag sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 48) 48 ->
    0 < p -> rw_cells psegsAS m (p + 24) [C4 (wz GZF_WRITE_MODE)] ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 48 \/ sp <= p) ->
    (forall m' : mem, munch [(sp - 48, sp)] m m' -> wmono psegsAS m m' ->
       gz_blkA m' p /\ rw_cells psegsAS m' (p + 120) [C4 we] /\ rw_cells psegsAS m' (p + 76) [C4 (wz ag)]) ->
    sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 -> er <> 0 -> ag = 0 ->
    evtF psegsAS RNG
      (fun ms' => exists (b12 b13 b14 : word) (m' : mem),
         ms' = MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 b12 b13 b14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsAS)
         /\ munch [(sp - 48, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAS.f_gzputs) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG p er ag sp lo m F fc we x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD SB BLK FP SEP CELLS HE ERR EN AG0.
    assert (MDR : 0 <= GZF_WRITE_MODE < 2 ^ 31) by (unfold GZF_WRITE_MODE; lia).
    eapply (gzs_headA RNG _ p GZF_WRITE_MODE);
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CMD | exact MDR | exact SB | exact BLK | exact FP | exact SEP | | ].
    - intros NE. exfalso. apply NE. reflexivity.
    - intros _ m' j y12 y14 MU WM MI' ST' FR.
      destruct (CELLS m' MU WM) as (BLK' & CER & CAG).
      eapply (gzs_p80A RNG _ p er ag sp m' F fc we);
        [exact RIMG | exact P0 | exact BLK' | exact FP | exact CER | exact HE | exact ERR | exact CAG | lia | | ].
      + intros [E | E]; exfalso; [exact (EN E) | exact (E AG0)].
      + intros _ _ z12 z13 z14.
        eapply (gzs_epiA RNG _ (-1));
          [exact RIMG | exact RSTK | exact MI' | exact ST' | exact LO | exact SPH | exact FR | lia |].
        intros ST2. apply evtF_done. exists z12, z13, z14, m'. split; [reflexivity |].
        split; [exact MU |]. split; [exact WM |]. split; [exact MI' | exact ST2].
  Qed.

End GzPutsIdleWalkA.

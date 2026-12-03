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

Section GzWriteWPreWalkA.
  Context {rc : runConstT}.

  

  Lemma gzwrite_w_pre_walkA : forall (RNG : footprint) (p er ag sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 32 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 32 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 32) 32 ->
    0 < p -> rw_cells psegsAS m (p + 24) [C4 (wz GZF_WRITE_MODE)] ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 32 \/ sp <= p) ->
    (forall m' : mem, munch [(sp - 32, sp)] m m' -> wmono psegsAS m m' ->
       gz_blkA m' p /\ rw_cells psegsAS m' (p + 120) [C4 we] /\ rw_cells psegsAS m' (p + 76) [C4 (wz ag)]) ->
    sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 -> 0 <= ag < 2 ^ 31 -> (er = 0 \/ ag <> 0) ->
    evtF psegsAS RNG
      (fun ms' => exists (y13 y14 y15 : word) (m' : mem),
         ms' = gzf_any (wz GZF_152) sp x3 x4 x5 x6 x7 (wz p) x11 (wz p) (wz 0) (wz 0) y13 y14 y15 x16 x17
                 x12 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F AddrAS.f_gz_error fc m'
         /\ munch [(sp - 32, sp)] m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m'
         /\ stk psegsAS m' lo (sp - 32)
         /\ rw_cells psegsAS m' (sp - 32) (gzf_frame x1 x8 x9 x18))
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAS.f_gzwrite) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG p er ag sp lo m F fc we x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD SB BLK FP SEP CELLS HE ERR AGR HEA.
    assert (MDR : 0 <= GZF_WRITE_MODE < 2 ^ 31) by (unfold GZF_WRITE_MODE; lia).
    eapply (gzf_headA RNG _ p GZF_WRITE_MODE);
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CMD | exact MDR | exact SB | exact BLK | exact FP | exact SEP | | ].
    - intros NE. exfalso. apply NE. reflexivity.
    - intros _ m' y13 y15 MU WM MI' ST' FR.
      destruct (CELLS m' MU WM) as (BLK' & CER & CAG).
      eapply (gzf_p72A RNG _ p er ag sp m' F fc we);
        [exact RIMG | exact P0 | exact BLK' | exact FP | exact CER | exact HE | exact ERR | exact CAG | exact AGR | | ].
      + intros _ z13 z14 z15.
        apply gzf_p128A; [exact RIMG |].
        apply evtF_done. exists z13, z14, z15, m'. split; [reflexivity |].
        split; [exact MU |]. split; [exact WM |]. split; [exact MI' |]. split; [exact ST' | exact FR].
      + intros EN AG0. exfalso. destruct HEA as [E | E]; [exact (EN E) | exact (E AG0)].
  Qed.

End GzWriteWPreWalkA.

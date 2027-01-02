(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWritePfAU GzWriteFPfAU GzFwritePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section ItemWriteHeadAU.
  Context {rc : runConstT}.

  Lemma enter : forall (RNG : footprint) (p er ag sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 48 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 48 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 48) 48 ->
    0 < p -> rw_cells psegsAUS m (p + 24) [C4 (wz GZFU_WRITE_MODE)] ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 48 \/ sp <= p) ->
    (forall m' : mem, munch [(sp - 48, sp)] m m' -> wmono psegsAUS m m' ->
       gz_blkA m' p /\ rw_cells psegsAUS m' (p + 120) [C4 we] /\ rw_cells psegsAUS m' (p + 76) [C4 (wz ag)]) ->
    sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 -> 0 <= ag < 2 ^ 31 -> (er = 0 \/ ag <> 0) ->
    evtF psegsAUS RNG
      (fun ms' => exists (y14 y15 y16 : word) (j:list byte) (m' : mem),
         ms' = gzgu_any (wz GZGU_172) sp x3 x4 x5 x6 x7 (wz p) x10 (wz p) (wz 0) (wz 0) (wz p) y14 y15 y16 x17
                 x11 x12 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F AddrAUS.f_gz_error fc m'
         /\ munch [(sp - 48, sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
         /\ stk psegsAUS m' lo (sp - 48)
         /\ rw_cells psegsAUS m' (sp - 48) (gzgu_frame j x1 x8 x9 x18 x19))
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
               (wz p) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG p er ag sp lo m F fc we x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD SB BLK FP SEP CELLS HE ERR AGR HEA.
    assert (MDR : 0 <= GZFU_WRITE_MODE < 2 ^ 31) by (unfold GZFU_WRITE_MODE; lia).
    eapply (gzgu_headAU RNG _ p GZFU_WRITE_MODE);
      [exact MI | exact ST | exact LO | exact SP16 | exact SPH | exact SPL | exact RIMG | exact RSTK | exact P0
      | exact CMD | exact MDR | exact SB | exact BLK | exact FP | exact SEP | | ].
    - intros NE. exfalso. apply NE. reflexivity.
    - intros _ m' j y14 y16 MU WM MI' ST' FR.
      destruct (CELLS m' MU WM) as (BLK' & CER & CAG).
      eapply (gzgu_p84AU RNG _ p er ag sp m' F fc we);
        [exact RIMG | exact P0 | exact BLK' | exact FP | exact CER | exact HE | exact ERR | exact CAG | exact AGR | | ].
      + intros _ z14 z15 z16.
        apply gzgu_p140AU; [exact RIMG |].
        apply evtF_done. exists z14, z15, z16, j, m'. split; [reflexivity |].
        split; [exact MU |]. split; [exact WM |]. split; [exact MI' |]. split; [exact ST' | exact FR].
      + intros EN AG0. exfalso. destruct HEA as [E | E]; [exact (EN E) | exact (E AG0)].
  Qed.

End ItemWriteHeadAU.

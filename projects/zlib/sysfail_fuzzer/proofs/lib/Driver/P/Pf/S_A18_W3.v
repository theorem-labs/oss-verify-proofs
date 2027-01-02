(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A18_W1 S_A18_W2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma s18_w11g : forall (Q : machine_state -> Prop) (h pv pe pn pc em nm cm : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= h -> h + 80 <= 2^64 -> 0 <= pv < 2^64 ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^64 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m h [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
  (forall (m' : word -> option byte) (emx nmx cmx : Z),
     emx = (if pe =? 0 then 0 else em) -> nmx = (if pn =? 0 then 0 else nm) -> cmx = (if pc =? 0 then 0 else cm) ->
     rw_cells psegsS m' h (hcellsIH pe emx pn nmx pc cmx) ->
     munch [(h, h + 80)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_GH) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) (Z_to_bv 64 pv) (Z_to_bv 64 h) x12 x13 x14
                          x15 x16 x17 (Z_to_bv 64 h) (Z_to_bv 64 pv) (Z_to_bv 64 pe) (Z_to_bv 64 nmx) (Z_to_bv 64 pn) (Z_to_bv 64 pc)
                          (Z_to_bv 64 cmx) (Z_to_bv 64 emx) x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_inflateGetHeader) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 h) (Z_to_bv 64 pv) (Z_to_bv 64 pe) (Z_to_bv 64 nm) (Z_to_bv 64 pn) (Z_to_bv 64 pc)
                        (Z_to_bv 64 cm) x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros H0 HB PVR PER PNR PCR EMR NMR CMR MI HZ K.
  unfold S18_J3, S18_RA_GH in *.
  pose proof (hcells_zeroIH _ _ HZ) as HC. clear HZ. unfold hcellsIH in HC.
  pose proof (munch_refl [(h, h + 80)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  

  do 9 zstep.
   
  do 6 zstep.
   
  do 3 zstep.
  eapply K; [selIH| selIH| selIH| unfold hcellsIH; eassumption| exact MU| exact WM| eassumption].
Qed.

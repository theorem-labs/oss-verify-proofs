(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.                                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.                        
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS u32_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_def_site_stmtOS deflatePending_siteOS deflateBound_siteOS
     compressBound_seg_r2 towrite_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_sites PA_hnO.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag PA_model.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A11.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_DQ_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x8a4)).       
Definition S_DQ_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x8b4)).      
Definition S_DQ_RET_U32 : Z := (addr! (AddrPS.f_dsl_step + 0x8c0)).     
Definition S_DQ_RET_PEND : Z := (addr! (AddrPS.f_dsl_step + 0x8e4)).    
Definition S_DQ_RET_BOUND : Z := (addr! (AddrPS.f_dsl_step + 0x8fc)).   
Definition S_DQ_RET_CB : Z := (addr! (AddrPS.f_dsl_step + 0x908)).      
Definition S_DQ_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x934)).    
Definition S_DQ_WANT_DEF : Z := AddrPS.f_want_def.
Definition S_DQ_U32 : Z := AddrPS.f_dsl_u32.
Definition S_DQ_PENDING : Z := AddrPS.f_deflatePending.
Definition S_DQ_BOUND : Z := AddrPS.f_deflateBound.
Definition S_DQ_CBOUND : Z := AddrPS.f_compressBound.
Definition S_DQ_NOTE : Z := AddrPS.f_dsl_note.
Definition S_FMT_DEF_QUERY : Z := AddrPS.a_dsl_step_17.    

Lemma S_DQ_ENTRY_arm : S_DQ_ENTRY = S_ARM_ENTRY 11.
Proof. vm_compute. reflexivity. Qed.

 
Lemma low20 : forall u, 0 <= u -> Z.land u 1048575 = u mod 2^20.
Proof. intros u Hu. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma land64_nzS : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma sa_s0 : forall (Q : machine_state -> Prop) (SP VV : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall m', munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) (Z_to_bv 64 (SP + 112))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_WANT_DEF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S_DQ_ENTRY, S_DQ_WANT_DEF, S_DQ_RET_WD in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma sa_s1 : forall (Q : machine_state -> Prop) (SP VV : Z) (sw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_U32) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) sw (Z_to_bv 64 VV) x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_U32) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 sw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DQ_RET_WD, S_DQ_RET_U32, S_DQ_U32 in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma sa_s2 : forall (Q : machine_state -> Prop) (SP VV pv uw : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= uw < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 64) [C4 j1] -> rw_cells psegsS m (SP + 228) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 2) (Z_to_bv 64 uw) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
  (forall m', pv <> 0 -> munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 pv)
                      (Z_to_bv 64 (SP + 64)) (Z_to_bv 64 (SP + 228)) x13 x14 x15 x16 x17 (Z_to_bv 64 (uw mod 2^20))
                      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_PENDING) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 uw) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_U32) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR UWR MI F1 F2 KS KC. unfold S_DQ_RET_U32, S_DQ_RET_PEND, S_DQ_PENDING, S_DEPI in *.
  pose proof (munch_refl [(SP + 64, SP + 68); (SP + 228, SP + 232)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.   zstep. zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(low20 uw) by lia.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.



Lemma sa_s3 : forall (Q : machine_state -> Prop) (SP VV pv slen hnv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= hnv < 2^64 ->
  rw_cells psegsS m (SP + 112) [CB 8 (le8 (Z_to_bv 64 hnv))] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_BOUND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 slen)
                   x12 x13 x14 x15 x16 x17 (Z_to_bv 64 slen) rcw (Z_to_bv 64 (hnv mod 256 - 64)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_BOUND) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) rcw x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_PEND) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB HR HC K. unfold S_DQ_RET_PEND, S_DQ_RET_BOUND, S_DQ_BOUND in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (hnv mod 256 + -64) with (hnv mod 256 - 64) by lia.
  exact K.
Qed.

 
Lemma sa_s4 : forall (Q : machine_state -> Prop) (SP VV slen : Z) (bw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) bw (Z_to_bv 64 slen) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_CBOUND) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 bw x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_BOUND) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DQ_RET_BOUND, S_DQ_RET_CB, S_DQ_CBOUND in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma sa_s5 : forall (Q : machine_state -> Prop) (SP VV slen bound cb pend bits wbz : Z) (rcw s0w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 64) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsS m (SP + 228) [C4 (Z_to_bv 64 bits)] ->
  rw_cells psegsS m SP [C8 s0w] ->
  (forall m', munch [(SP, SP + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> rw_cells psegsS m' SP [C8 rcw] ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 bits)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 bound)
                      (Z_to_bv 64 VV) (Z_to_bv 64 S_FMT_DEF_QUERY) (Z_to_bv 64 wbz) (Z_to_bv 64 slen) (Z_to_bv 64 bound) (Z_to_bv 64 cb)
                      (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits))
                      (Z_to_bv 64 slen) rcw (Z_to_bv 64 wbz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_NOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 bound) (Z_to_bv 64 cb) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) rcw (Z_to_bv 64 wbz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_CB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PR BR MI FP FB F0 K. unfold S_DQ_RET_CB, S_DQ_RET_NOTE, S_DQ_NOTE, S_FMT_DEF_QUERY in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  

  do 11 zstep.
  eapply (K _); [exact MU| exact WM| | | |]; assumption.
Qed.

 
Lemma sa_s6 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_DEPI, S_DQ_RET_NOTE in *.
   
  zstep. zstep.
  match goal with |- context [Z.b2z (0 <? ?t)] => replace (Z.b2z (0 <? t)) with (if rcz =? 0 then 0 else 1) end.
  -   zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE].
    + cbn. reflexivity.
    + first [ pose proof (land64_nzS rcz ltac:(lia) NE); pose proof (Z.land_nonneg rcz 18446744073709551615)
            | idtac ].
      first [ destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia]
            | assert (0 < rcz mod 18446744073709551616)
                by (destruct (Z.lt_ge_cases rcz 0);
                    [rewrite <- (Z.mod_add rcz 1 18446744073709551616) by lia; rewrite Z.mod_small by lia; lia
                    | rewrite Z.mod_small by lia; lia]);
              destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia] ].
Qed.

 
 

 
Definition query_line11 (wb slen bound cb pend bits rc : Z) : list Z :=
  s"def_query wb=" ++ sdecZ wb ++ s" len=" ++ udecZ slen ++ s" bound=" ++ udecZ bound ++ s" cbound=" ++ udecZ cb
  ++ s" pend=" ++ udecZ pend ++ s" bits=" ++ sdecZ bits ++ s" rc=" ++ sdecZ rc ++ nl.

 
Lemma zline_def_query11 : forall wb slen bound cb pend bits rc,
  -2^31 <= wb < 2^31 -> 0 <= slen < 2^64 -> 0 <= bound < 2^64 -> 0 <= cb < 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_query_wb [PA_i wb; PA_lu slen; PA_lu bound; PA_lu cb; PA_u pend; PA_i bits; PA_i rc] (query_line11 wb slen bound cb pend bits rc).
Proof. intros. unfold query_line11, nl. pp_zline. Qed.

 
Lemma udigits_aux_length11 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length11 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length11 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length11 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length11 (- v)). pose proof (udecZ_length11 v). destruct (v <? 0); cbn [length]; lia. Qed.

Lemma query_line11_len : forall wb slen bound cb pend bits rc, 1 <= zlength (query_line11 wb slen bound cb pend bits rc) <= 239.
Proof.
  intros. unfold query_line11, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length11 wb) as L1. pose proof (udecZ_length11 slen) as L2. pose proof (udecZ_length11 bound) as L3.
  pose proof (udecZ_length11 cb) as L4. pose proof (udecZ_length11 pend) as L5. pose proof (sdecZ_length11 bits) as L6.
  pose proof (sdecZ_length11 rc) as L7. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ slen). generalize dependent (udecZ bound).
  generalize dependent (udecZ cb). generalize dependent (udecZ pend). generalize dependent (sdecZ bits). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line11_bytes : forall wb slen bound cb pend bits rc, Forall (fun ch => 0 <= ch < 256) (query_line11 wb slen bound cb pend bits rc).
Proof.
  intros. unfold query_line11, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma sx32_u32_low11 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

 
Lemma sx32_i32_low11 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

 
Lemma pend_cells11 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

 
Lemma rc_ok11 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

Lemma wb_of_mod11 : forall n, 0 <= n -> WB_OF n = n mod 256 - 64.
Proof. intros n Hn. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.



Lemma zjunk4_rangeS : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4S : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeS bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4S : forall m A pre (w : word) post,
  rw_cells psegsS m A (pre ++ C8 w :: post) ->
  rw_cells psegsS m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4S (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4S (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

 
Lemma rw_cells_at : forall m A B cs, rw_cells psegsS m A cs -> A = B -> rw_cells psegsS m B cs.
Proof. intros m A B cs H E. subst B. exact H. Qed.

 
Lemma locals_split11 : forall m A loc, rw_cells psegsS m A [CB 232 loc] ->
  exists (w0 : word) (b1 : list byte) (p0 p1 : word) (b3 : list byte) (wh : word) (b5 : list byte) (q0 q1 : word),
    rw_cells psegsS m A [C8 w0] /\ rw_cells psegsS m (A + 8) [CB 56 b1] /\ rw_cells psegsS m (A + 64) [C4 p0]
    /\ rw_cells psegsS m (A + 68) [C4 p1] /\ rw_cells psegsS m (A + 72) [CB 40 b3] /\ rw_cells psegsS m (A + 112) [C8 wh]
    /\ rw_cells psegsS m (A + 120) [CB 104 b5] /\ rw_cells psegsS m (A + 224) [C4 q0] /\ rw_cells psegsS m (A + 228) [C4 q1].
Proof.
  intros m A loc H.
  pose proof (rw_cells_split_CB psegsS m A [] 232 loc [] [8; 56; 8; 40; 8; 104; 8]%nat H ltac:(reflexivity)) as LS.
  cbn [mk_CB_cells app] in LS.
  lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 56 ?b :: CB 8 ?c :: CB 40 ?e :: CB 8 ?f :: CB 104 ?g :: CB 8 ?h :: _) =>
    set (l0 := a) in LS; set (l1 := b) in LS; set (l2 := c) in LS; set (l3 := e) in LS; set (l4 := f) in LS;
    set (l5 := g) in LS; set (l6 := h) in LS end.
  pose proof (rw_cells_cb_wordsS m A [] 1 l0 _ LS) as S1. cbn [zcells zjunks app map firstn skipn] in S1. clear LS.
  pose proof (rw_cells_cb_wordsS m A [_; CB 56 l1] 1 l2 _ S1) as S2. cbn [zcells zjunks app map firstn skipn] in S2. clear S1.
  pose proof (rw_cells_cb_wordsS m A [_; CB 56 l1; _; CB 40 l3] 1 l4 _ S2) as S3. cbn [zcells zjunks app map firstn skipn] in S3. clear S2.
  pose proof (rw_cells_cb_wordsS m A [_; CB 56 l1; _; CB 40 l3; _; CB 104 l5] 1 l6 _ S3) as S4.
  cbn [zcells zjunks app map firstn skipn] in S4. clear S3.
  pose proof (rw_cells_c8_c4S m A [_; CB 56 l1] _ _ S4) as S5. cbn [app] in S5. clear S4.
  pose proof (rw_cells_c8_c4S m A [_; CB 56 l1; _; _; CB 40 l3; _; CB 104 l5] _ [] S5) as S6. cbn [app] in S6. clear S5.
  lazymatch type of S6 with rw_cells _ _ _ [C8 ?w0; CB 56 _; C4 ?p0; C4 ?p1; CB 40 _; C8 ?wh; CB 104 _; C4 ?q0; C4 ?q1] =>
    exists w0, l1, p0, p1, l3, wh, l5, q0, q1 end.
  repeat match type of S6 with rw_cells _ _ ?B (?x :: ?r) =>
    lazymatch r with [] => fail | _ => idtac end;
    let H1 := fresh "P" in let H2 := fresh "R" in
    destruct (proj1 (Startup_kit.rw_cells_app psegsS m B [x] r) S6) as [H1 H2]; clear S6; rename H2 into S6 end.
   
  repeat match goal with |- _ /\ _ => split end.
  all: (eapply rw_cells_at; [eassumption| cbn; lia]).
Qed.

 
Lemma rw_cells_C8_CB11S : forall m A w, rw_cells psegsS m A [C8 w] -> rw_cells psegsS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegsS m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.
Lemma rw_cat11S : forall m A A2 cs1 cs2, rw_cells psegsS m A cs1 -> rw_cells psegsS m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsS m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (Startup_kit.rw_cells_app psegsS m A cs1 cs2)). split; assumption. Qed.
Lemma rw_band11S : forall m A cs N, rw_cells psegsS m A cs -> cells_size cs = N -> exists bs, rw_cells psegsS m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegsS m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegsS m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

 
Lemma locals_join11 : forall m A (w0 : word) (b1 : list byte) (p0 p1 : word) (b3 : list byte) (wh : word) (b5 : list byte) (q0 q1 : word),
  rw_cells psegsS m A [C8 w0] -> rw_cells psegsS m (A + 8) [CB 56 b1] -> rw_cells psegsS m (A + 64) [C4 p0]
  -> rw_cells psegsS m (A + 68) [C4 p1] -> rw_cells psegsS m (A + 72) [CB 40 b3] -> rw_cells psegsS m (A + 112) [C8 wh]
  -> rw_cells psegsS m (A + 120) [CB 104 b5] -> rw_cells psegsS m (A + 224) [C4 q0] -> rw_cells psegsS m (A + 228) [C4 q1] ->
  exists loc', rw_cells psegsS m A [CB 232 loc'].
Proof.
  intros m A w0 b1 p0 p1 b3 wh b5 q0 q1 R0 R1 R2 R3 R4 R5 R6 R7 R8.
  eapply (rw_band11S m A [C8 w0; CB 56 b1; C4 p0; C4 p1; CB 40 b3; C8 wh; CB 104 b5; C4 q0; C4 q1]); [| reflexivity].
  change [C8 w0; CB 56 b1; C4 p0; C4 p1; CB 40 b3; C8 wh; CB 104 b5; C4 q0; C4 q1]
    with ([C8 w0] ++ [CB 56 b1] ++ [C4 p0] ++ [C4 p1] ++ [CB 40 b3] ++ [C8 wh] ++ [CB 104 b5] ++ [C4 q0] ++ [C4 q1]).
  eapply (rw_cat11S m A (A + 8)); [exact R0| | cbn; lia].
  eapply (rw_cat11S m (A + 8) (A + 64)); [exact R1| | cbn; lia].
  eapply (rw_cat11S m (A + 64) (A + 68)); [exact R2| | cbn; lia].
  eapply (rw_cat11S m (A + 68) (A + 72)); [exact R3| | cbn; lia].
  eapply (rw_cat11S m (A + 72) (A + 112)); [exact R4| | cbn; lia].
  eapply (rw_cat11S m (A + 112) (A + 120)); [exact R5| | cbn; lia].
  eapply (rw_cat11S m (A + 120) (A + 224)); [exact R6| | cbn; lia].
  eapply (rw_cat11S m (A + 224) (A + 228)); [exact R7| exact R8| cbn; lia].
Qed.



Lemma stk_store11 : forall m m' lo hi A cs W,
  stk psegsS m lo hi -> munch W m m' -> wmono psegsS m m' -> rw_cells psegsS m' A cs ->
  disjoint_from W lo (A - lo) -> disjoint_from W (A + Z.of_nat (cells_size cs)) (hi - (A + Z.of_nat (cells_size cs))) ->
  lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A cs W S MU WM R D1 D2 L1 L2.
  destruct (stk_split psegsS m lo A hi S ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsS m A (A + Z.of_nat (cells_size cs)) hi S2 ltac:(lia)) as [_ S3].
  eapply (stk_merge psegsS m' lo A hi); [ | | lia].
  - eapply (stk_transport_disjoint psegsS W m m' lo A); [exact S1| exact MU| exact WM| exact D1].
  - eapply (stk_merge psegsS m' A (A + Z.of_nat (cells_size cs)) hi);
      [ eapply stk_of_rw_cells; exact R
      | eapply (stk_transport_disjoint psegsS W m m' _ hi); [exact S3| exact MU| exact WM| exact D2]
      | lia ].
Qed.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition u32D (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_run : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlibS.zt DslZlibS.zobj Z) d st = mret (u32D d) st.
Proof.
  intros d st. unfold DslPrimD.dsl_u32, u32D.
  unfold bindD, mbind. rewrite A26D.dsl_u16_run. unfold mret. cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [ITree.ebind ITree.bind fst snd].
  rewrite A26D.dsl_u16_run. unfold mret, DslPrimD.ret, retD. cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.



Lemma implMD_run_bindS : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegsS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsS (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.

 
Lemma obyte_u8 : forall (v : vmc) P, obyte (mv_frame_end v) P (mv_pc v) = (u8_val v P, u8_pc v).
Proof. intros v P. unfold u8_val, u8_pc, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma set_pc_set_pc : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

 
Lemma u16_simS : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)) = fst (A26D.u16D d)
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (snd (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
  /\ vm_wf (snd (A26D.u16D d)) /\ dkeep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF. unfold u16_fun, A26D.u16D.
  rewrite obyte_u8.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  set (c1 := set_pc c (u8_pc c)) in *.
  change (obyte (mv_frame_end c) (to_bytes (d_prog d)) (u8_pc c)) with (obyte (mv_frame_end c1) (to_bytes (d_prog d)) (mv_pc c1)).
  rewrite obyte_u8.
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (u8_sim hp PAY CFG d1 c1 R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  rewrite P1 in A2. cbn [fst snd].
  split; [rewrite <- A1, <- A2; reflexivity|].
  split; [unfold c1 in R2; rewrite set_pc_set_pc in R2; exact R2|].
  split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]].
Qed.

 
Lemma u32_simS : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)) = fst (u32D d)
  /\ vm_rel hp PAY CFG (snd (u32D d)) (set_pc c (snd (u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
  /\ vm_wf (snd (u32D d)) /\ dkeep d (snd (u32D d)).
Proof.
  intros hp PAY CFG d c R WF. unfold u32_fun, u32D.
  pose proof (u16_simS hp PAY CFG d c R WF) as S1.
  destruct (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)) as [a pc1] eqn:F1.
  destruct (A26D.u16D d) as [a' d1] eqn:E1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  set (c1 := set_pc c pc1) in *.
  pose proof (u16_simS hp PAY CFG d1 c1 R1 W1) as S2.
  change (mv_frame_end c1) with (mv_frame_end c) in S2. change (mv_pc c1) with pc1 in S2. rewrite P1 in S2.
  destruct (u16_fun (mv_frame_end c) (to_bytes (d_prog d)) pc1) as [b pc2] eqn:F2.
  destruct (A26D.u16D d1) as [b' d2] eqn:E2. cbn [fst snd] in S2 |- *. destruct S2 as (A2 & R2 & W2 & K2).
  split; [rewrite A1, A2; reflexivity|].
  split; [unfold c1 in R2; rewrite set_pc_set_pc in R2; exact R2|].
  split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]].
Qed.



Lemma opnd_pre_ofS : forall {rc : runConstT} hp F (d : DS) st m c LA LBL,
  sactx_ok F ->
  VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
  arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
  blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
  ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
  vmc_wf c /\ opnd_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
Proof.
  intros rc hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
  unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. pose proof S_V_OFF_val as EVO.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
  assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; lia).
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  split; [exact WFC|]. split; [| lia].
  unfold opnd_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
  split; [exact WFC|]. split; [Z.div_mod_to_equations; lia|]. repeat split; try lia.
Qed.

 
Lemma rw_cells_of_stkS : forall m lo hi A (n : nat), stk psegsS m lo hi -> lo <= A -> A + Z.of_nat n <= hi ->
  exists bs, rw_cells psegsS m A [CB n bs].
Proof.
  intros m lo hi A n (S0 & S1 & S2) L1 L2.
  exists (map (fun i => match mrd psegsS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn. rewrite app_nil_r. split; [lia|]. rewrite length_map, length_seq. split; [lia|].
    intros i Hi. rewrite nth_error_map, (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn.
    destruct (S2 (A + Z.of_nat i) ltac:(lia)) as [_ (b & Hb)]. rewrite Hb. reflexivity.
  - cbn. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (S2 (A + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

 
Lemma rw_cells_cb4_c4S : forall m A bs, rw_cells psegsS m A [CB 4 bs] -> rw_cells psegsS m A [C4 (Z_to_bv 64 (zjunk bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| | |].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite (junk4_le4S bs L). reflexivity.
  - cbn [cells_size csize]. reflexivity.
Qed.

 
Lemma rw_cells_nilS : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof. intros m A HA. unfold rw_cells, cells_at, wr_at, bytes_at. cbn. repeat split; cbn; try lia; intros; cbn in *; lia. Qed.

 
Lemma WD_DEPTH_S_le : WD_DEPTH_S <= 65536.
Proof. vm_compute. discriminate. Qed.

 
Lemma obyte_valS : forall fe payload pc, 0 <= fst (obyte fe payload pc) < 256.
Proof.
  intros fe payload pc. unfold obyte. destruct (pc <? fe); cbn [fst]; [pose proof (zbyte_at_range payload pc); lia| lia].
Qed.
Lemma u16_valS : forall fe payload pc, 0 <= fst (u16_fun fe payload pc) < 65536.
Proof.
  intros fe payload pc. unfold u16_fun.
  pose proof (obyte_valS fe payload pc) as R1. destruct (obyte fe payload pc) as [a pc1]. cbv beta iota zeta. cbn [fst] in R1.
  pose proof (obyte_valS fe payload pc1) as R2. destruct (obyte fe payload pc1) as [b pc2]. cbv beta iota zeta. cbn [fst] in R2 |- *.
  lia.
Qed.
Lemma u32_valS : forall fe payload pc, 0 <= fst (u32_fun fe payload pc) < 2^32.
Proof.
  intros fe payload pc. unfold u32_fun.
  pose proof (u16_valS fe payload pc) as R1. destruct (u16_fun fe payload pc) as [a pc1]. cbv beta iota zeta. cbn [fst] in R1.
  pose proof (u16_valS fe payload pc1) as R2. destruct (u16_fun fe payload pc1) as [b pc2]. cbv beta iota zeta. cbn [fst] in R2 |- *.
  lia.
Qed.

 
Lemma prstep_transS : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2).
  exists p2, r2. split; [destruct d1; reflexivity|].
  destruct d1; cbn in *. split; [lia|]. intros H. apply R2, R1, H.
Qed.
Lemma u32D_prstepS : forall d, prstep d (snd (u32D d)).
Proof.
  intros d. unfold u32D, A26D.u16D.
  pose proof (u8D_prstep d) as P1. destruct (A26D.u8D d) as [a d1]. cbv beta iota zeta. cbn [snd] in P1.
  pose proof (u8D_prstep d1) as P2. destruct (A26D.u8D d1) as [b d2]. cbv beta iota zeta. cbn [snd] in P2.
  pose proof (u8D_prstep d2) as P3. destruct (A26D.u8D d2) as [a' d3]. cbv beta iota zeta. cbn [snd] in P3.
  pose proof (u8D_prstep d3) as P4. destruct (A26D.u8D d3) as [b' d4]. cbv beta iota zeta. cbn [snd] in P4 |- *.
  eapply prstep_transS; [exact P1|]. eapply prstep_transS; [exact P2|]. eapply prstep_transS; [exact P3| exact P4].
Qed.

 
Lemma stk_store2_11 : forall m m' lo hi A1 cs1 A2 cs2 W,
  stk psegsS m lo hi -> munch W m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' A1 cs1 -> rw_cells psegsS m' A2 cs2 ->
  disjoint_from W lo (A1 - lo) ->
  disjoint_from W (A1 + Z.of_nat (cells_size cs1)) (A2 - (A1 + Z.of_nat (cells_size cs1))) ->
  disjoint_from W (A2 + Z.of_nat (cells_size cs2)) (hi - (A2 + Z.of_nat (cells_size cs2))) ->
  lo <= A1 -> A1 + Z.of_nat (cells_size cs1) <= A2 -> A2 + Z.of_nat (cells_size cs2) <= hi -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A1 cs1 A2 cs2 W S MU WM R1 R2 D1 D2 D3 L1 L2 L3.
  destruct (stk_split psegsS m lo A1 hi S ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsS m A1 (A1 + Z.of_nat (cells_size cs1)) hi S2 ltac:(lia)) as [_ S3].
  destruct (stk_split psegsS m (A1 + Z.of_nat (cells_size cs1)) A2 hi S3 ltac:(lia)) as [S4 S5].
  destruct (stk_split psegsS m A2 (A2 + Z.of_nat (cells_size cs2)) hi S5 ltac:(lia)) as [_ S6].
  eapply (stk_merge psegsS m' lo A1 hi); [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| |lia].
  eapply (stk_merge psegsS m' A1 (A1 + Z.of_nat (cells_size cs1)) hi); [apply stk_of_rw_cells; exact R1| |lia].
  eapply (stk_merge psegsS m' (A1 + Z.of_nat (cells_size cs1)) A2 hi);
    [eapply stk_transport_disjoint; [exact S4| exact MU| exact WM| exact D2]| |lia].
  eapply (stk_merge psegsS m' A2 (A2 + Z.of_nat (cells_size cs2)) hi); [apply stk_of_rw_cells; exact R2| |lia].
  eapply stk_transport_disjoint; [exact S6| exact MU| exact WM| exact D3].
Qed.

 
Lemma scr_ivs_nilS : forall LA, scr_ivs LA [].
Proof. intros LA iv []. Qed.

 
Lemma cells_size_C8S : forall (l : list word), cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length] in *; [reflexivity|]. rewrite IH. lia. Qed.

 
Lemma implMD_hd_getS : forall {B} (id : Z) k (d : DS) st (Q : B * DS -> PState -> machine_state -> Prop) ms,
  implM psegsS (k (hd_lookup (DslZlibS.zt_heads (d_t d)) id) d) st Q ms ->
  implM psegsS (bindD (ZArmsGen.hd_get id : MD PState bptr DslZlibS.zt DslZlibS.zobj _) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (DslZlibS.zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
Lemma fmt_static_dqS : Pf_iface.fmt_static S_FMT_DEF_QUERY ZF_def_query_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls_dqS : forall a b c e f g h,
  fp_calls (length ZF_def_query_wb) ZF_def_query_wb [PA_i a; PA_lu b; PA_lu c; PA_lu e; PA_u f; PA_i g; PA_i h] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma unsigned_litS : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hz.
Qed.
Lemma unsigned_mod32S : forall z, bv_unsigned (Z_to_bv 64 z) mod 2^32 = z mod 2^32.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
Qed.

 
Section Arm11.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
   
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis WD_S : want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis U32_S : P_dsl_u32_S_stmt.
  Hypothesis PEND_S : deflatePending_siteOS_stmt librep hp.
  Hypothesis BOUND_S : deflateBound_siteOS_stmt librep hp.
  Hypothesis CB_S : compressBound_seg_r2_stmt.
  Hypothesis TW : towrite_proof_r2_stmt.
  Hypothesis NOTE_S : note_siteGS_stmt.
   
  Hypothesis Z11S : zstepS 11%N = ZArmsGen.op_def_query raw_malloc raw_free ps_so set_so_ps.
   
  Hypothesis BK11S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 11%N.
  Hypothesis BKK11S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 11%N.

  Theorem S_A11_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 11%N.
  Proof using BOUND_S CB_S HPUT KILL LR_FA_READY LR_FRAME LR_HP_NZ LR_KINDS LR_VM LR_ZTINV NOTE_S PEND_S TW U32_S WD_S Z11S.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SAV LOC -> -> FRM FSZ GZR EXK.
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 11%N d) with (zstepS 11%N d).
    rewrite Z11S. unfold ZArmsGen.op_def_query.
    rewrite <- S_DQ_ENTRY_arm.
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS
                      & SB & MEMI & ST & AUX).
     
    destruct (locals_split11 m (ac_sp F - S_DS_FRAME) loc LOC)
      as (w0 & b1 & p0 & p1 & b3 & wh & b5 & q0 & q1 & L0 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8).
     
    apply implM_prefix'.
    unfold KLink.wz, MallocRep.wz.
    eapply (sa_s0 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) wh m FR fc);
      [ (unfold S_DS_FRAME, ARM_STACK_S in *; lia)
      | (unfold S_DS_FRAME, S_TR_FRAME in *; lia)
      | (unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia)
      | exact MEMI | exact L5 | ].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
     
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_store11 m m1 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME + 112) [C8 (Z_to_bv 64 0)] _ ST MU1 WM1 HN1);
        cbn; unfold S_DS_FRAME, ARM_STACK_S in *; first [ (repeat split; lia) | intuition lia ]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite vcells_size. cbn. unfold S_V_OFF, S_DS_FRAME in *; try unfold VSIZE; first [ (repeat split; lia) | intuition lia ]. }
    assert (MC1 : MemInvSc librep hp F d s m1 c).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d s m m1 _ c c);
        try first [exact AOK| exact MI| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity
                  | apply Z.le_refl].
      unfold wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
     
    eapply implMD_bind.
    { pose proof (WD_S LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT) as WDs.
      pose proof WD_DEPTH_S_le as WDL. pose proof ROOM as (RM1 & RM2 & RM3).
      eapply (WDs F (ac_sp F - S_DS_FRAME) [] d s m1 c (ac_sp F - S_DS_FRAME + 112));
        [ exact AOK | exact MC1
        | apply rw_cells_nilS; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
        | cbn; unfold S_DS_FRAME in *; lia
        | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
        | lia
        | unfold S_DS_FRAME, ARM_STACK_S in *; lia
        | exact DI | exact RM1
        | unfold ZD_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_TICKS_MAX in *; lia
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_OUT_MAX,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_NOTES_MAX in *; lia
        | right; split; [lia|]; split; [unfold S_DS_SAVES_OFF; lia|]; split; [cbn; lia|]; split;
            [unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia| eexists; exact HN1]
        | exact FRM
         
        | exact (proj2 (proj2 (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1
                   (fun a Ha => ltac:(pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as Hi;
                                      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside];
                                      unfold S_DS_FRAME, ARM_STACK_S in *; split; [lia| exact I])) EXK)))
         
        | clear - RM2; unfold GzCloseM.GZCLOSE_TICKS_S,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_TICKS_MAX in *; lia ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FRC2 & PR12 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even S_DQ_RET_WD) by (unfold S_DQ_RET_WD; cbn; lia).
    destruct (HNC ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as (hw & HN2 & HWE). clear HNC.
     
    eapply (implMD_run_bindS _ u32D); [intros st0; apply dsl_u32_run|].
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2).
    pose proof (u32_simS hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (U32V & REL3 & WF3 & K23).
    pose proof (opnd_pre_ofS hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & OPR2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & _).
     
    apply implM_prefix'.
    unfold KLink.wz, MallocRep.wz.
    eapply (sa_s1 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (Z_to_bv 64 pv) m2 FR2 fc2).
    eapply evt_cut.
    { eapply (U32_S (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c2 (to_bytes (d_prog d2)) (ac_lo F) m2 FR2 fc2);
        [ exact V2
        | rewrite F1; unfold u8ro; exact PAY2
        | exact MEMI2
        | exact OPR2
        | destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST2 ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as [SS _]; exact SS
        | unfold S_DS_FRAME, ARM_STACK_S in *; lia
        | unfold S_DS_FRAME, S_V_OFF in *; lia
        | pose proof REL2 as (E1' & E2' & _); rewrite E1', E2'; unfold zlength in *; lia ]. }
     
    intros ms3 (x1u & y11 & y12 & y13 & y14 & m3 & -> & MU3 & WM3 & MI3 & V3 & U8R3 & ST3a).
    rewrite (ret_pc_even S_DQ_RET_U32) by (unfold S_DQ_RET_U32; cbn; lia).
    pose proof (u32_valS (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)) as U32R.
    rewrite U32V in U32R |- *.
     
    pose proof (u32D_prstepS d2) as PS3.
    pose proof (mf_pcfe _ _ _ MF2) as PC2.
    pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (MF3 : ArmKitP.mf (6 + GzCloseM.GZCLOSE_TICKS_S) d (snd (u32D d2))).
    { replace (6 + GzCloseM.GZCLOSE_TICKS_S) with ((6 + GzCloseM.GZCLOSE_TICKS_S) + 0) by lia.
      eapply ArmKitP.mf_trans; [exact MF2| apply prstep_mf; [exact PS3| exact PC2]| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
     
    assert (E3ST : d_steps (snd (u32D d2)) = d_steps d2).
    { pose proof PS3 as (p3 & r3 & E3R & _). rewrite E3R. destruct d2; reflexivity. }
     
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST2 ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as [_ SH].
      eapply (stk_merge psegsS m3 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F)); [exact ST3a| | unfold S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (stk_transport_disjoint psegsS _ m2 m3); [exact SH| exact MU3| exact WM3|].
      cbn. unfold S_DS_FRAME, S_V_OFF in *. first [ (repeat split; lia) | intuition lia ]. }
    assert (MC3 : MemInvSc librep hp F (snd (u32D d2)) st2 m3 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d2 _ st2 m2 m3 _ c2 _);
        try first [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL3| exact WF3
                  | exact E3P| exact E3C| exact E3H| exact E3T| exact E3A| exact E3B| exact E3S| exact E3N| exact E3ST
                  | reflexivity| (clear - E3ST; lia)].
      unfold wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
     
    assert (PR01 : presS F (winArmS F) m m1).
    { eapply (presS_storeO F s (LA ++ LBL) m m1 (winArmS F) (ac_sp F - S_DS_FRAME + 112) (ac_sp F - S_DS_FRAME + 120));
        [exact HP| exact AOK| lia| exact MU1| exact WM1| intros a Ha; right; unfold winDS, S_DS_SAVES_OFF; lia]. }
    assert (PR12w : presS F (winArmS F) m1 m2).
    { eapply presS_weakenO; [| exact PR12]. intros a Ha. unfold hnWinOS in Ha.
      destruct Ha as [Ha|(_ & Ha)]; [left; exact Ha| right; unfold winDS, S_DS_SAVES_OFF; lia]. }
    assert (PR23 : presS F (winArmS F) m2 m3).
    { eapply (presS_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | apply scr_ivs_nilS].
      unfold wpres. constructor; [cbn; right; left; unfold S_DS_FRAME, S_V_OFF in *; lia|].
      constructor; [cbn; left; unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia| constructor]. }
    assert (PR03 : presS F (winArmS F) m m3) by (eapply presS_trans; [exact PR01| eapply presS_trans; [exact PR12w| exact PR23]]).
     
    destruct (rw_cells_of_stkS m3 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME + 64) 4%nat ST3
                ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia) ltac:(unfold S_DS_FRAME in *; lia)) as (pb3 & P3).
    destruct (rw_cells_of_stkS m3 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME + 228) 4%nat ST3
                ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia) ltac:(unfold S_DS_FRAME in *; lia)) as (qb3 & Q3).
    apply rw_cells_cb4_c4S in P3. apply rw_cells_cb4_c4S in Q3.
     
    eapply (sa_s2 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) pv (u32D d2).1 _ _ m3 FR2 fc2);
      [ unfold S_DS_FRAME, ARM_STACK_S in *; lia
      | unfold S_DS_FRAME, S_TR_FRAME in *; lia
      | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
      | destruct w as [[[[slot hnv] z] ds]|]; cbn in WRES; [destruct WRES as (WR1 & _); lia| lia]
      | lia
      | exact MI3 | exact P3 | exact Q3 | | ].
    -  
      intros m4 PZ MU4 WM4 MI4 P4 Q4. apply evt_done.
      destruct w as [[[[slot hnv] z] ds]|]; [cbn in WRES; destruct WRES as (WR1 & _); exfalso; lia|].
      apply implMD_ret. apply evt_done.
      assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|].
        rewrite vcells_size. cbn. unfold S_V_OFF, S_DS_FRAME in *; try unfold VSIZE; first [ (repeat split; lia) | intuition lia ]. }
      assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
      { eapply (stk_store2_11 m3 m4 (ac_lo F) (ac_sp F) _ _ _ _ _ ST3 MU4 WM4 P4 Q4);
          cbn; unfold S_DS_FRAME, ARM_STACK_S in *; first [ (repeat split; lia) | intuition lia ]. }
      assert (MC4 : MemInvSc librep hp F (snd (u32D d2)) st2 m4 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m3 m4 _ _ _);
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL3| exact WF3| reflexivity
                    | apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
      assert (PR34 : presS F (winArmS F) m3 m4).
      { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _).
        eapply (presS_arm F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | apply scr_ivs_nilS].
        unfold wpres. constructor; [cbn; left; unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia|].
        constructor; [cbn; left; unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia| constructor]. }
      assert (PR04 : presS F (winArmS F) m m4) by (eapply presS_trans; [exact PR03| exact PR34]).
      assert (SAV4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presS_keepO F (winArmS F) m m4); [exact SAV| exact PR04| unfold S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_C8S, LSV. unfold S_DS_FRAME, S_DS_SAVES_OFF, S_TR_FRAME, ARM_STACK_S in *; lia.
        - rewrite cells_size_C8S, LSV. intros a Ha [Hv|Hd]; unfold winVS, winDS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *; lia. }
      destruct (rw_cells_of_stkS m4 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) 232%nat ST4
                  ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia) ltac:(unfold S_DS_FRAME in *; lia)) as (loc4 & LOC4).
      unfold arm_postS.
      do 27 eexists. exists FR2, fc2, m4, loc4.
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))); exact MC4|].
      split; [exact SAV4|]. split; [exact LOC4|]. split; [exact PR04|].
      eapply ArmKitP.mf_arm_frame; [exact MF3| vm_compute; discriminate].
    -  
      intros m4 PNZ MU4 WM4 MI4 P4 Q4.
      destruct w as [[[[slot hnv] z] ds]|]; [| cbn in WRES; exfalso; lia].
      cbn in WRES. destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
      cbn in HWE. subst hw.
       
      assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|].
        rewrite vcells_size. cbn. unfold S_V_OFF, S_DS_FRAME in *; try unfold VSIZE; first [ (repeat split; lia) | intuition lia ]. }
      assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)).
      { eapply (stk_store2_11 m3 m4 (ac_lo F) (ac_sp F) _ _ _ _ _ ST3 MU4 WM4 P4 Q4);
          cbn; unfold S_DS_FRAME, ARM_STACK_S in *; first [ (repeat split; lia) | intuition lia ]. }
      assert (MC4 : MemInvSc librep hp F (snd (u32D d2)) st2 m4 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m3 m4 _ _ _);
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL3| exact WF3| reflexivity
                    | apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
      assert (PR34 : presS F (winArmS F) m3 m4).
      { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _).
        eapply (presS_arm F st2 LA3 LBL3 m3 m4 _ []); [exact HP3| exact AOK| exact MU4| exact WM4| | apply scr_ivs_nilS].
        unfold wpres. constructor; [cbn; left; unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia|].
        constructor; [cbn; left; unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia| constructor]. }
      assert (NTH3 : nthN slot (d_h (snd (u32D d2))) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite E3H; exact NTH2).
      assert (PWS3 : nthN slot (pws (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))) 0 = pv)
        by exact PWS2.
      assert (HN4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + 112) [C8 (wz hnv)]).
      { eapply rw_cells_transport; [| exact MU4| exact WM4| cbn; unfold S_DS_FRAME in *; first [ (repeat split; lia) | intuition lia ]].
        eapply rw_cells_transport; [exact HN2| exact MU3| exact WM3| cbn; unfold S_DS_FRAME, S_V_OFF in *; first [ (repeat split; lia) | intuition lia ]]. }
      assert (SLR : 0 <= (u32D d2).1 mod 2^20 < 2^20) by (apply Z.mod_pos_bound; lia).
       
      destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] pbits] eqn:EPD.
      cbv beta iota zeta.
       
      rewrite <- PWS3.
      eapply evt_cut.
      { eapply (PEND_S F (ac_sp F - S_DS_FRAME) (snd (u32D d2)) st2 m4
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))) [] slot z ds hnv
                  (Z_to_bv 64 0) (Z_to_bv 64 0));
          [ exact AOK | exact MC4 | apply rw_cells_nilS; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | cbn; unfold DPD_PEND_OFF_S; lia
          | cbn; unfold S_DS_FRAME in *; lia
          | unfold DPD_BITS_OFF_S, S_DS_FRAME in *; lia
          | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold DPD_DEPTH_S, S_DS_FRAME, ARM_STACK_S in *; lia
          | exact SLT | exact NTH3 | exact P4 | exact Q4
          | vm_compute; reflexivity
          | exact FRM2 ]. }
      intros ms5 PO5. unfold dpd_postOS in PO5. rewrite EPD in PO5. cbv beta iota in PO5.
      destruct PO5 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & fc5 & m5 & -> & FRM5 & RCR & PDR & PBR
                       & MC5 & PC5 & BC5 & PR45 & MU5 & WM5 & FRC5).
      rewrite PWS3.
      pose proof (pend_cells11 ds rcv pending pbits EPD) as [PCe BCe]. rewrite PCe in PC5. rewrite BCe in BC5.
      rewrite (ret_pc_even S_DQ_RET_PEND) by (unfold S_DQ_RET_PEND; cbn; lia).
      assert (PR45w : presS F (winArmS F) m4 m5).
      { eapply presS_weakenO; [| exact PR45]. intros a Ha. right. unfold winDS, DPD_PEND_OFF_S, DPD_BITS_OFF_S, S_DS_SAVES_OFF in *. lia. }
      assert (HN5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + 112) [C8 (wz hnv)]).
      { eapply (rw_cells_presS_keepO F _ m4 m5); [exact HN4| exact PR45| lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia|].
        intros a Ha. cbn in Ha. unfold DPD_PEND_OFF_S, DPD_BITS_OFF_S. lia. }
       
      eapply (sa_s3 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) pv ((u32D d2).1 mod 2^20) hnv (Z_to_bv 64 rcv) m5 FR2 fc5);
        [ unfold S_DS_FRAME, ARM_STACK_S in *; lia | unfold S_DS_FRAME, S_TR_FRAME in *; lia | exact HNR
        | apply rw_cells_C8_CB11S; exact HN5 | ].
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _ & LR5 & _).
      rewrite <- PWS3.
      eapply evt_cut.
      { eapply (BOUND_S F (ac_sp F - S_DS_FRAME) (snd (u32D d2)) st2 m5
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)))) [] slot z ds hnv
                  ((u32D d2).1 mod 2^20));
          [ exact AOK | exact MC5 | apply rw_cells_nilS; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | cbn; unfold S_DS_FRAME in *; lia
          | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold DBD_DEPTH_S, S_DS_FRAME, ARM_STACK_S in *; lia
          | exact SLT | exact NTH3
          | intros NZ; destruct (LR_ZTINV _ _ _ _ _ LR5) as (_ & _ & GZN & _);
            destruct (GZN (nth (N.to_nat slot) (d_h (snd (u32D d2))) h_empty) z ds
                        ltac:(apply nth_In; rewrite (vw_h_len _ WF3); lia) ltac:(rewrite <- nthN_nth, NTH3; reflexivity)) as [G0|[_ HN]];
              [contradiction| exact HN]
          | lia
          | vm_compute; reflexivity
          | exact FRM5 ]. }
      intros ms6 PO6. unfold dbd_postOS in PO6.
      destruct PO6 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & fc6 & m6 & -> & FRM6 & BNDR & MC6 & PR56 & FRC6).
      rewrite PWS3.
      rewrite (ret_pc_even S_DQ_RET_BOUND) by (unfold S_DQ_RET_BOUND; cbn; lia).
      assert (PR56w : presS F (winArmS F) m5 m6) by (eapply presS_weakenO; [| exact PR56]; intros a []).
       
      eapply (sa_s4 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) ((u32D d2).1 mod 2^20) _ m6 FR2 fc6).
      eapply (CB_S _ ((u32D d2).1 mod 2^20) m6 FR2 fc6); [exact SLR|]. intros y11' y12' y13'.
      rewrite (ret_pc_even S_DQ_RET_CB) by (unfold S_DQ_RET_CB; cbn; lia).
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                         & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6).
      assert (PC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + 64) [C4 (Z_to_bv 64 pending)]).
      { eapply (rw_cells_presS_keepO F _ m5 m6); [exact PC5| exact PR56| lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia| intros a _ []]. }
      assert (BC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + 228) [C4 (Z_to_bv 64 pbits)]).
      { eapply (rw_cells_presS_keepO F _ m5 m6); [exact BC5| exact PR56| lia| cbn; unfold S_DS_FRAME, S_TR_FRAME in *; lia| intros a _ []]. }
      destruct (rw_cells_of_stkS m6 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) 8%nat ST6
                  ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia) ltac:(unfold S_DS_FRAME in *; lia)) as (rb6 & RB6).
      pose proof (rw_cells_cb_wordsS m6 (ac_sp F - S_DS_FRAME) [] 1 rb6 [] RB6) as RB6'.
      cbn [zcells zjunks app map firstn skipn] in RB6'.
      eapply (sa_s5 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) ((u32D d2).1 mod 2^20)
                (dbd_valS (snd (u32D d2)) ds ((u32D d2).1 mod 2^20)) (Deflate.compressBound_m ((u32D d2).1 mod 2^20))
                pending pbits (hnv mod 256 - 64) (Z_to_bv 64 rcv) _ m6 FR2 fc6);
        [ unfold S_DS_FRAME, ARM_STACK_S in *; lia | unfold S_DS_FRAME, S_TR_FRAME in *; lia
        | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
        | exact PDR | exact PBR | exact MEMI6 | exact PC6 | exact BC6 | exact RB6' | ].
      intros m7 MU7 WM7 MI7 RC7 PC7 BC7. apply evt_done. cbv beta.
       
      assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { unfold VAT in *. eapply rw_cells_transport; [exact V6| exact MU7| exact WM7|].
        rewrite vcells_size. cbn. unfold S_V_OFF, S_DS_FRAME in *; try unfold VSIZE; first [ (repeat split; lia) | intuition lia ]. }
      assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
      { eapply (stk_store11 m6 m7 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) _ _ ST6 MU7 WM7 RC7);
          cbn; unfold S_DS_FRAME, ARM_STACK_S in *; first [ (repeat split; lia) | intuition lia ]. }
      assert (MC7 : MemInvSc librep hp F (snd (u32D d2)) st2 m7 (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
      { eapply (minvc_step librep hp LR_FRAME LR_VM F _ _ st2 m6 m7 _ _ _);
          try first [exact AOK| exact MC6| exact MU7| exact WM7| exact MI7| exact ST7| exact V7| exact REL3| exact WF3| reflexivity
                    | apply Z.le_refl].
        unfold wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
      assert (PR67 : presS F (winArmS F) m6 m7).
      { eapply (presS_storeO F st2 (LA6 ++ LBL6) m6 m7 (winArmS F) (ac_sp F - S_DS_FRAME) (ac_sp F - S_DS_FRAME + 8));
          [exact HP6| exact AOK| lia| exact MU7| exact WM7| intros a Ha; right; unfold winDS, S_DS_SAVES_OFF; lia]. }
       
      apply implMD_hd_getS. cbv beta.
      rewrite (wb_of_mod11 hnv) by lia.
      rewrite (low20 ((u32D d2).1)) by lia.
      pose proof ROOM as (RM1 & RM2 & RM3).
      pose proof (ArmKitP.mf_out_bytes _ _ _ MF3) as OBX.
      pose proof (compressBound_small ((u32D d2).1 mod 2^20) SLR) as [_ CBR].
      assert (WBR : 0 <= hnv mod 256 < 256) by (apply Z.mod_pos_bound; lia).
      eapply implMD_bind.
      { eapply (NOTE_S librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) (snd (u32D d2)) st2 m7
                  (set_pc c2 (snd (u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))
                  ZF_def_query_wb
                  (query_line11 (hnv mod 256 - 64) ((u32D d2).1 mod 2^20) (dbd_valS (snd (u32D d2)) ds ((u32D d2).1 mod 2^20))
                                (Deflate.compressBound_m ((u32D d2).1 mod 2^20)) pending pbits rcv)
                  [PA_i (hnv mod 256 - 64); PA_lu ((u32D d2).1 mod 2^20); PA_lu (dbd_valS (snd (u32D d2)) ds ((u32D d2).1 mod 2^20));
                   PA_lu (Deflate.compressBound_m ((u32D d2).1 mod 2^20)); PA_u pending; PA_i pbits; PA_i rcv]
                  S_FMT_DEF_QUERY [Z_to_bv 64 rcv] []);
          [ exact AOK | exact MC7
          | apply rw_cells_nilS; unfold S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; lia
          | cbn; unfold S_DS_FRAME in *; lia
          | unfold S_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia
          | lia
          | unfold S_VNOTE_DEPTH, S_DS_FRAME, ARM_STACK_S in *; lia
          | pose proof (rw_cells_bytes_at _ _ _ _ RC7) as B; cbn [cells_bytes cbytes u64s] in B |- *; exact B
          | exact fmt_static_dqS
          | cbn [Pf_iface.args_static Pf_iface.arg_static app];
            repeat split; try lia;
            first [ apply unsigned_mod32S | apply unsigned_litS; lia | apply sx32_u32_low11; lia | apply sx32_i32_low11; lia ]
          | apply zline_def_query11; lia
          | apply fp_calls_dqS
          | apply query_line11_len
          | apply query_line11_bytes
          | unfold zlength; cbn [length]; unfold S_DS_FRAME, S_V_OFF in *; lia
          | unfold GzCloseM.GZCLOSE_TICKS_S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_OUT_MAX,
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.ARM_NOTES_MAX in *; lia
          | exact FRM6 ]. }
      cbv beta. intros [] d9 st9 ms9 PO9.
      destruct PO9 as (h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9
                       & MC9 & FRc9 & PR79 & MU9 & WM9).
      cbn [snd] in Ed9. subst d9.
      set (l9 := query_line11 _ _ _ _ _ _ _) in *.
      assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply query_line11_len).
      pose proof (mf_pcfe _ _ _ MF3) as PC3.
      assert (MF9 : ArmKitP.mf (6 + GzCloseM.GZCLOSE_TICKS_S + 1) d (PA_model.vnote_d true l9 (snd (u32D d2)))).
      { eapply ArmKitP.mf_trans; [exact MF3| apply vnote_d_mf; [lia| exact PC3]| unfold GzCloseM.GZCLOSE_TICKS_S; lia| lia]. }
      rewrite (ret_pc_even S_DQ_RET_NOTE) by (unfold S_DQ_RET_NOTE; cbn; lia).
       
      assert (PR09 : presS F (winArmS F) m m9).
      { eapply presS_trans; [exact PR03|]. eapply presS_trans; [exact PR34|]. eapply presS_trans; [exact PR45w|].
        eapply presS_trans; [exact PR56w|]. eapply presS_trans; [exact PR67|].
        eapply presS_weakenO; [| exact PR79]. intros a Ha. left. exact Ha. }
      assert (SAV9 : rw_cells psegsS m9 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presS_keepO F (winArmS F) m m9); [exact SAV| exact PR09| unfold S_DS_SAVES_OFF; lia| |].
        - rewrite cells_size_C8S, LSV. unfold S_DS_FRAME, S_DS_SAVES_OFF, S_TR_FRAME, ARM_STACK_S in *; lia.
        - rewrite cells_size_C8S, LSV. intros a Ha [Hv|Hd]; unfold winVS, winDS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *; lia. }
      pose proof MC9 as (LA9 & LBL9 & V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & CB9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39
                         & ERR9 & UP9 & UR9 & SYS9 & SB9 & MEMI9 & ST9 & AUX9).
      destruct (rw_cells_of_stkS m9 (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) 232%nat ST9
                  ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia) ltac:(unfold S_DS_FRAME in *; lia)) as (loc9 & LOC9).
       
      apply implMD_ret.
      eapply (sa_s6 _ rcv m9 FR9 fc9); [exact RCR|].
      apply evt_done. rewrite (rc_ok11 rcv).
      unfold arm_postS.
      do 27 eexists. exists FR9, fc9, m9, loc9.
      split; [reflexivity|].
      split; [exact FRM9|].
      split; [unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia|].
      split; [eexists; exact MC9|].
      split; [exact SAV9|]. split; [exact LOC9|]. split; [exact PR09|].
      eapply ArmKitP.mf_arm_frame; [exact MF9| vm_compute; discriminate].
  Qed.

   
  Theorem S_A11 : S_A11_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK11S BKK11S BOUND_S CB_S HPUT KILL LR_FA_READY LR_FRAME LR_HP_NZ LR_KINDS LR_VM LR_ZTINV NOTE_S PEND_S TW U32_S WD_S Z11S.
    unfold S_A11_stmt.
    apply (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 11%N);
      [exact S_A11_core| exact BK11S| exact BKK11S].
  Qed.
End Arm11.

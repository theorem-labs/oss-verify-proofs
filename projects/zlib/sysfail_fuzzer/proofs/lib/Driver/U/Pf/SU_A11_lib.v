(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
                                                                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU deflatePending_siteOSU deflateBound_siteOSU
     compressBound_seg_r2 note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_hnO PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_lib.                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_minv.               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A11.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

                                                  
Definition S_DQ_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x9f8)).                              
Definition S_DQ_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0xa08)).                                  
Definition S_DQ_RET_U32 : Z := (addr! (AddrUS.f_dsl_step + 0xa14)).                                
Definition S_DQ_RET_PEND : Z := (addr! (AddrUS.f_dsl_step + 0xa38)).                                      
Definition S_DQ_RET_BOUND : Z := (addr! (AddrUS.f_dsl_step + 0xa50)).                                   
Definition S_DQ_RET_CB : Z := (addr! (AddrUS.f_dsl_step + 0xa5c)).                                       
Definition S_DQ_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0xa88)).                                
Definition S_DQ_WANT_DEF : Z := AddrUS.f_want_def.
Definition S_DQ_U32 : Z := AddrUS.f_dsl_u32.
Definition S_DQ_PENDING : Z := AddrUS.f_deflatePending.
Definition S_DQ_BOUND : Z := AddrUS.f_deflateBound.
Definition S_DQ_CBOUND : Z := AddrUS.f_compressBound.
Definition S_DQ_NOTE : Z := AddrUS.f_dsl_note.
Definition SU_FMT_DEF_QUERY : Z := AddrUS.a_dsl_step_20.                                                                                        

Lemma S_DQ_ENTRY_arm : S_DQ_ENTRY = SU_ARM_ENTRY 11.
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
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) (Z_to_bv 64 (SP + 128))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_WANT_DEF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S_DQ_ENTRY, S_DQ_WANT_DEF, S_DQ_RET_WD in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
                                                                 
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

                                                                                       
Lemma sa_s1 : forall (Q : machine_state -> Prop) (SP VV : Z) (sw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_U32) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) sw (Z_to_bv 64 VV) x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_U32) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 sw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S_DQ_RET_WD, S_DQ_RET_U32, S_DQ_U32 in *.
                                         
  zstep. zstep. zstep. exact K.
Qed.

                                                                                                                 
                                                                                                                          
Lemma sa_s2 : forall (Q : machine_state -> Prop) (SP VV pv uw : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= uw < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C4 j1] -> rw_cells psegsUS m (SP + 244) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 2) (Z_to_bv 64 uw) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  (forall m', pv <> 0 -> munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 pv)
                      (Z_to_bv 64 (SP + 80)) (Z_to_bv 64 (SP + 244)) x13 x14 x15 x16 x17 (Z_to_bv 64 (uw mod 2^20))
                      x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_PENDING) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 uw) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_U32) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR UWR MI F1 F2 KS KC. unfold S_DQ_RET_U32, S_DQ_RET_PEND, S_DQ_PENDING, SU_DEPI in *.
  pose proof (munch_refl [(SP + 80, SP + 84); (SP + 244, SP + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
                                                  
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.                                 zstep. zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_f B0. try clear B0.
                                                                                                        
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(low20 uw) by lia.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.

                                                                                                                         
                            
Lemma sa_s3 : forall (Q : machine_state -> Prop) (SP VV pv slen hnv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= hnv < 2^64 ->
  rw_cells psegsUS m (SP + 128) [CB 8 (le8 (Z_to_bv 64 hnv))] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_BOUND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 slen)
                   x12 x13 x14 x15 x16 x17 (Z_to_bv 64 slen) rcw (Z_to_bv 64 (hnv mod 256 - 64)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_BOUND) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 pv) rcw x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_PEND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB HR HC K. unfold S_DQ_RET_PEND, S_DQ_RET_BOUND, S_DQ_BOUND in *.
                                                                                          
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (hnv mod 256 + -64) with (hnv mod 256 - 64) by lia.
  exact K.
Qed.

                                                                                                          
Lemma sa_s4 : forall (Q : machine_state -> Prop) (SP VV slen : Z) (bw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) bw (Z_to_bv 64 slen) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_CBOUND) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 bw x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_BOUND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S_DQ_RET_BOUND, S_DQ_RET_CB, S_DQ_CBOUND in *.
                                               
  zstep. zstep. zstep. exact K.
Qed.

                                                                                                                         
                                                                                                              
Lemma sa_s5 : forall (Q : machine_state -> Prop) (SP VV slen bound cb pend bits wbz : Z) (rcw s0w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsUS m (SP + 244) [C4 (Z_to_bv 64 bits)] ->
  rw_cells psegsUS m SP [C8 s0w] ->
  (forall m', munch [(SP, SP + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> rw_cells psegsUS m' SP [C8 rcw] ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 bits)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S_DQ_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 bound)
                      (Z_to_bv 64 VV) (Z_to_bv 64 SU_FMT_DEF_QUERY) (Z_to_bv 64 wbz) (Z_to_bv 64 slen) (Z_to_bv 64 bound) (Z_to_bv 64 cb)
                      (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits))
                      (Z_to_bv 64 slen) rcw (Z_to_bv 64 wbz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DQ_NOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 bound) (Z_to_bv 64 cb) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 slen) rcw (Z_to_bv 64 wbz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_CB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PR BR MI FP FB F0 K. unfold S_DQ_RET_CB, S_DQ_RET_NOTE, S_DQ_NOTE, SU_FMT_DEF_QUERY in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
                                                                                                                        
                               
  do 11 zstep.
  eapply (K _); [exact MU| exact WM| | | |]; assumption.
Qed.

                                                                                          
Lemma sa_s6 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DQ_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_DEPI, S_DQ_RET_NOTE in *.
                              
  zstep. zstep.
  match goal with |- context [Z.b2z (0 <? ?t)] => replace (Z.b2z (0 <? t)) with (if rcz =? 0 then 0 else 1) end.
  -                                                 exact K.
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
  rw_cells psegsUS m A (pre ++ C8 w :: post) ->
  rw_cells psegsUS m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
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

                                      
Lemma rw_cells_at : forall m A B cs, rw_cells psegsUS m A cs -> A = B -> rw_cells psegsUS m B cs.
Proof. intros m A B cs H E. subst B. exact H. Qed.

                                                                                                                      
Lemma locals_split11 : forall m A loc, rw_cells psegsUS m A [CB 248 loc] ->
  exists (w0 : word) (b1 : list byte) (p0 p1 : word) (b3 : list byte) (wh : word) (b5 : list byte) (q0 q1 : word),
    rw_cells psegsUS m A [C8 w0] /\ rw_cells psegsUS m (A + 8) [CB 72 b1] /\ rw_cells psegsUS m (A + 80) [C4 p0]
    /\ rw_cells psegsUS m (A + 84) [C4 p1] /\ rw_cells psegsUS m (A + 88) [CB 40 b3] /\ rw_cells psegsUS m (A + 128) [C8 wh]
    /\ rw_cells psegsUS m (A + 136) [CB 104 b5] /\ rw_cells psegsUS m (A + 240) [C4 q0] /\ rw_cells psegsUS m (A + 244) [C4 q1].
Proof.
  intros m A loc H.
  pose proof (rw_cells_split_CB psegsUS m A [] 248 loc [] [8; 72; 8; 40; 8; 104; 8]%nat H ltac:(reflexivity)) as LS.
  cbn [mk_CB_cells app] in LS.
  lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 72 ?b :: CB 8 ?c :: CB 40 ?e :: CB 8 ?f :: CB 104 ?g :: CB 8 ?h :: _) =>
    set (l0 := a) in LS; set (l1 := b) in LS; set (l2 := c) in LS; set (l3 := e) in LS; set (l4 := f) in LS;
    set (l5 := g) in LS; set (l6 := h) in LS end.
  pose proof (rw_cells_cb_wordsSU m A [] 1 l0 _ LS) as S1. cbn [zcells zjunks app map firstn skipn] in S1. clear LS.
  pose proof (rw_cells_cb_wordsSU m A [_; CB 72 l1] 1 l2 _ S1) as S2. cbn [zcells zjunks app map firstn skipn] in S2. clear S1.
  pose proof (rw_cells_cb_wordsSU m A [_; CB 72 l1; _; CB 40 l3] 1 l4 _ S2) as S3. cbn [zcells zjunks app map firstn skipn] in S3. clear S2.
  pose proof (rw_cells_cb_wordsSU m A [_; CB 72 l1; _; CB 40 l3; _; CB 104 l5] 1 l6 _ S3) as S4.
  cbn [zcells zjunks app map firstn skipn] in S4. clear S3.
  pose proof (rw_cells_c8_c4S m A [_; CB 72 l1] _ _ S4) as S5. cbn [app] in S5. clear S4.
  pose proof (rw_cells_c8_c4S m A [_; CB 72 l1; _; _; CB 40 l3; _; CB 104 l5] _ [] S5) as S6. cbn [app] in S6. clear S5.
  lazymatch type of S6 with rw_cells _ _ _ [C8 ?w0; CB 72 _; C4 ?p0; C4 ?p1; CB 40 _; C8 ?wh; CB 104 _; C4 ?q0; C4 ?q1] =>
    exists w0, l1, p0, p1, l3, wh, l5, q0, q1 end.
  repeat match type of S6 with rw_cells _ _ ?B (?x :: ?r) =>
    lazymatch r with [] => fail | _ => idtac end;
    let H1 := fresh "P" in let H2 := fresh "R" in
    destruct (proj1 (Startup_kit.rw_cells_app psegsUS m B [x] r) S6) as [H1 H2]; clear S6; rename H2 into S6 end.
                                                                                            
  repeat match goal with |- _ /\ _ => split end.
  all: (eapply rw_cells_at; [eassumption| cbn; lia]).
Qed.

                                                                                           
Lemma rw_cells_C8_CB11S : forall m A w, rw_cells psegsUS m A [C8 w] -> rw_cells psegsUS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegsUS m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.
Lemma rw_cat11S : forall m A A2 cs1 cs2, rw_cells psegsUS m A cs1 -> rw_cells psegsUS m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsUS m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (Startup_kit.rw_cells_app psegsUS m A cs1 cs2)). split; assumption. Qed.
Lemma rw_band11S : forall m A cs N, rw_cells psegsUS m A cs -> cells_size cs = N -> exists bs, rw_cells psegsUS m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegsUS m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegsUS m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

                                                                                                         
Lemma locals_join11 : forall m A (w0 : word) (b1 : list byte) (p0 p1 : word) (b3 : list byte) (wh : word) (b5 : list byte) (q0 q1 : word),
  rw_cells psegsUS m A [C8 w0] -> rw_cells psegsUS m (A + 8) [CB 72 b1] -> rw_cells psegsUS m (A + 80) [C4 p0]
  -> rw_cells psegsUS m (A + 84) [C4 p1] -> rw_cells psegsUS m (A + 88) [CB 40 b3] -> rw_cells psegsUS m (A + 128) [C8 wh]
  -> rw_cells psegsUS m (A + 136) [CB 104 b5] -> rw_cells psegsUS m (A + 240) [C4 q0] -> rw_cells psegsUS m (A + 244) [C4 q1] ->
  exists loc', rw_cells psegsUS m A [CB 248 loc'].
Proof.
  intros m A w0 b1 p0 p1 b3 wh b5 q0 q1 R0 R1 R2 R3 R4 R5 R6 R7 R8.
  eapply (rw_band11S m A [C8 w0; CB 72 b1; C4 p0; C4 p1; CB 40 b3; C8 wh; CB 104 b5; C4 q0; C4 q1]); [| reflexivity].
  change [C8 w0; CB 72 b1; C4 p0; C4 p1; CB 40 b3; C8 wh; CB 104 b5; C4 q0; C4 q1]
    with ([C8 w0] ++ [CB 72 b1] ++ [C4 p0] ++ [C4 p1] ++ [CB 40 b3] ++ [C8 wh] ++ [CB 104 b5] ++ [C4 q0] ++ [C4 q1]).
  eapply (rw_cat11S m A (A + 8)); [exact R0| | cbn; lia].
  eapply (rw_cat11S m (A + 8) (A + 80)); [exact R1| | cbn; lia].
  eapply (rw_cat11S m (A + 80) (A + 84)); [exact R2| | cbn; lia].
  eapply (rw_cat11S m (A + 84) (A + 88)); [exact R3| | cbn; lia].
  eapply (rw_cat11S m (A + 88) (A + 128)); [exact R4| | cbn; lia].
  eapply (rw_cat11S m (A + 128) (A + 136)); [exact R5| | cbn; lia].
  eapply (rw_cat11S m (A + 136) (A + 240)); [exact R6| | cbn; lia].
  eapply (rw_cat11S m (A + 240) (A + 244)); [exact R7| exact R8| cbn; lia].
Qed.

                                                                                                                       
                                                                                                                   
Lemma stk_store11 : forall m m' lo hi A cs W,
  stk psegsUS m lo hi -> munch W m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' A cs ->
  disjoint_from W lo (A - lo) -> disjoint_from W (A + Z.of_nat (cells_size cs)) (hi - (A + Z.of_nat (cells_size cs))) ->
  lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A cs W S MU WM R D1 D2 L1 L2.
  destruct (stk_split psegsUS m lo A hi S ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsUS m A (A + Z.of_nat (cells_size cs)) hi S2 ltac:(lia)) as [_ S3].
  eapply (stk_merge psegsUS m' lo A hi); [ | | lia].
  - eapply (stk_transport_disjoint psegsUS W m m' lo A); [exact S1| exact MU| exact WM| exact D1].
  - eapply (stk_merge psegsUS m' A (A + Z.of_nat (cells_size cs)) hi);
      [ eapply stk_of_rw_cells; exact R
      | eapply (stk_transport_disjoint psegsUS W m m' _ hi); [exact S3| exact MU| exact WM| exact D2]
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
  implM psegsUS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsUS (bindD f k d) st Q ms.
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

                                                                                                                          
                                         
Definition u16_fun (fe : Z) (payload : list byte) (pc : Z) : Z * Z :=
  let '(a, pc1) := obyte fe payload pc in let '(b, pc2) := obyte fe payload pc1 in (a + 256 * b, pc2).
Lemma u32_fun_u16 : forall fe payload pc, u32_fun fe payload pc =
  let '(x, pc2) := u16_fun fe payload pc in let '(y, pc4) := u16_fun fe payload pc2 in (x + 65536 * y, pc4).
Proof.
  intros fe payload pc. unfold u32_fun, u16_fun.
  destruct (obyte fe payload pc) as [a pc1]. destruct (obyte fe payload pc1) as [b pc2].
  destruct (obyte fe payload pc2) as [c pc3]. destruct (obyte fe payload pc3) as [e pc4].
  f_equal. lia.
Qed.

                                                                                                                               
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
  intros hp PAY CFG d c R WF. rewrite u32_fun_u16. unfold u32D.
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
  suactx_ok F ->
  VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
  arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
  blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
  ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
  vmc_wf c /\ u8_pre (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
Proof. intros rc hp. exact (@PA_lib.u8_pre_ofA rc hp). Qed.

                                                                                                      
Lemma rw_cells_of_stkS : forall m lo hi A (n : nat), stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat n <= hi ->
  exists bs, rw_cells psegsUS m A [CB n bs].
Proof.
  intros m lo hi A n (S0 & S1 & S2) L1 L2.
  exists (map (fun i => match mrd psegsUS m (wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn. rewrite app_nil_r. split; [lia|]. rewrite length_map, length_seq. split; [lia|].
    intros i Hi. rewrite nth_error_map, (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn.
    destruct (S2 (A + Z.of_nat i) ltac:(lia)) as [_ (b & Hb)]. rewrite Hb. reflexivity.
  - cbn. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (S2 (A + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

                                                      
Lemma rw_cells_cb4_c4S : forall m A bs, rw_cells psegsUS m A [CB 4 bs] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 (zjunk bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| | |].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite (junk4_le4S bs L). reflexivity.
  - cbn [cells_size csize]. reflexivity.
Qed.

                                                                    
Lemma rw_cells_nilS : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof. intros m A HA. unfold rw_cells, cells_at, wr_at, bytes_at. cbn. repeat split; cbn; try lia; intros; cbn in *; lia. Qed.

                                                                                 
Lemma WD_DEPTH_SU_le : forall gzs, 0 <= gzs <= GzCloseS.GZCLOSE_STACK_S -> want_def_site_stmtOSU.WD_DEPTH_SU gzs <= 65536.
Proof.
  intros gzs G. unfold GzCloseS.GZCLOSE_STACK_S in G.
  unfold want_def_site_stmtOSU.WD_DEPTH_SU, want_def_site_stmtOSU.WD_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
  lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
    assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
  apply Z.leb_le in CV. lia.
Qed.

                                                                                                                        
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
  intros fe payload pc. rewrite u32_fun_u16.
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
  stk psegsUS m lo hi -> munch W m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' A1 cs1 -> rw_cells psegsUS m' A2 cs2 ->
  disjoint_from W lo (A1 - lo) ->
  disjoint_from W (A1 + Z.of_nat (cells_size cs1)) (A2 - (A1 + Z.of_nat (cells_size cs1))) ->
  disjoint_from W (A2 + Z.of_nat (cells_size cs2)) (hi - (A2 + Z.of_nat (cells_size cs2))) ->
  lo <= A1 -> A1 + Z.of_nat (cells_size cs1) <= A2 -> A2 + Z.of_nat (cells_size cs2) <= hi -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A1 cs1 A2 cs2 W S MU WM R1 R2 D1 D2 D3 L1 L2 L3.
  destruct (stk_split psegsUS m lo A1 hi S ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsUS m A1 (A1 + Z.of_nat (cells_size cs1)) hi S2 ltac:(lia)) as [_ S3].
  destruct (stk_split psegsUS m (A1 + Z.of_nat (cells_size cs1)) A2 hi S3 ltac:(lia)) as [S4 S5].
  destruct (stk_split psegsUS m A2 (A2 + Z.of_nat (cells_size cs2)) hi S5 ltac:(lia)) as [_ S6].
  eapply (stk_merge psegsUS m' lo A1 hi); [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| |lia].
  eapply (stk_merge psegsUS m' A1 (A1 + Z.of_nat (cells_size cs1)) hi); [apply stk_of_rw_cells; exact R1| |lia].
  eapply (stk_merge psegsUS m' (A1 + Z.of_nat (cells_size cs1)) A2 hi);
    [eapply stk_transport_disjoint; [exact S4| exact MU| exact WM| exact D2]| |lia].
  eapply (stk_merge psegsUS m' A2 (A2 + Z.of_nat (cells_size cs2)) hi); [apply stk_of_rw_cells; exact R2| |lia].
  eapply stk_transport_disjoint; [exact S6| exact MU| exact WM| exact D3].
Qed.

                           
Lemma scr_ivs_nilS : forall LA, PA_minv.scr_ivs LA [].
Proof. intros LA iv []. Qed.

                            
Lemma cells_size_C8S : forall (l : list word), cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length] in *; [reflexivity|]. rewrite IH. lia. Qed.

                                                                                                       
Lemma implMD_hd_getS : forall {B} (id : Z) k (d : DS) st (Q : B * DS -> PState -> machine_state -> Prop) ms,
  implM psegsUS (k (hd_lookup (DslZlibS.zt_heads (d_t d)) id) d) st Q ms ->
  implM psegsUS (bindD (ZArmsGen.hd_get id : MD PState bptr DslZlibS.zt DslZlibS.zobj _) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (DslZlibS.zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
Lemma fmt_static_dqS : Pf_iface.fmt_static SU_FMT_DEF_QUERY ZF_def_query_wb = true.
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

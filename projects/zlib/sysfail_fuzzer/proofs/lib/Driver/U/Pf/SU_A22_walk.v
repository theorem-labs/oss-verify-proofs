(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec MState Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SU22_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1ba4)).        
Definition SU22_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x1bb0)).       
Definition SU22_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x1bdc)).    
Definition SU22_RET_SYNC : Z := (addr! (AddrUS.f_dsl_step + 0x1c00)).     
Definition SU22_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1c24)).     
Definition SU22_RET_MSG : Z := (addr! (AddrUS.f_dsl_step + 0x1c30)).      
Definition SU22_DEPI : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition SU22_FMT : Z := AddrUS.a_dsl_step_46.                          
Definition SU22_STATICS : Z := AddrUS.d_sc_in - 1708.                     

 
Lemma su22_s0 : forall (Q : machine_state -> Prop) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU22_RET_WI) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 0) x12 x13 x14
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_want_inf) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU22_ENTRY, SU22_RET_WI in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su22_s1 : forall (Q : machine_state -> Prop) (V pv scin : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= scin < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 scin)] ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU22_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> scin = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) (Z_to_bv 64 scin) x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 SU22_STATICS) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU22_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> scin <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU22_RET_STAGE) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 scin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 SU22_STATICS)
                      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SCR MI SC KS0 KS1 KC.
  unfold SU22_RET_WI, SU22_RET_STAGE, SU22_DEPI, SU22_STATICS in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec scin 0) as [DZ|DNZ].
    + subst scin. br_f B1. try clear B1.   zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

 
Lemma land7_mod8_22 : forall pv, 0 <= pv -> pv mod 8 = 0 -> Z.land pv 7 = 0.
Proof. intros pv P M. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact M. Qed.



Lemma su22_s2 : forall (Q : machine_state -> Prop) (V pv scin n : Z) (ni ai : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 16 <= 2^64 -> pv mod 8 = 0 -> 0 < scin < 2^64 -> 0 <= n < 2^32 ->
  mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 scin)] ->
  rw_cells psegsUS m pv [C8 ni] -> rw_cells psegsUS m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegsUS m' pv [C8 (Z_to_bv 64 scin)] -> rw_cells psegsUS m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     munch [(pv + 8, pv + 12); (pv, pv + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU22_RET_SYNC) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 n) (Z_to_bv 64 pv)
                      (Z_to_bv 64 0) x12 x13
                      x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 SU22_STATICS) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_inflateSync) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) (Z_to_bv 64 SU22_STATICS) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV0 PVH P8 SCR NR MI SC NI AI K.
  unfold SU22_RET_STAGE, SU22_RET_SYNC, SU22_STATICS in *.
  pose proof (munch_refl [(pv + 8, pv + 12); (pv, pv + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  rewrite (land7_mod8_22 pv) by lia.
  br_t B0. try clear B0.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact MU | exact WM |]; assumption.
Qed.

 
Lemma su22_s34 : forall (Q : machine_state -> Prop) (V pv left tin : Z) (n rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 24 <= 2^64 -> 0 <= left < 2^32 -> 0 <= tin < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (pv + 8) [C4 (Z_to_bv 64 left)] -> rw_cells psegsUS m (pv + 16) [C8 (Z_to_bv 64 tin)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU22_RET_NOTE) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) n (Z_to_bv 64 V) (Z_to_bv 64 SU22_FMT)
                   n rc (Z_to_bv 64 left) (Z_to_bv 64 tin) x16 x17 (Z_to_bv 64 pv) rc x20 x21 x22 x23 x24 x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) n rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_RET_SYNC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV0 PVH LR TR MI LC TC K. unfold SU22_RET_SYNC, SU22_RET_NOTE, SU22_FMT in *.
   
  zstep.
  replace (zx32 (Z_to_bv 64 left)) with (Z_to_bv 64 left)
    by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
   
  do 8 zstep. exact K.
Qed.

 
Lemma su22_s5 : forall (Q : machine_state -> Prop) (V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU22_RET_MSG) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 pv) x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_note_msg) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU22_RET_NOTE, SU22_RET_MSG in *.
   
  do 3 zstep. exact K.
Qed.

 
Lemma su22_s6 : forall (Q : machine_state -> Prop) (pv rcz : Z) (ni ai : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 16 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m pv [C8 ni] -> rw_cells psegsUS m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegsUS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     munch [(pv, pv + 8); (pv + 8, pv + 12)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU22_DEPI) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU22_RET_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV0 PVH RC MI NI AI K. unfold SU22_RET_MSG, SU22_DEPI in *.
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  assert (E2 : Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1)).
  { destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551616 with (2 ^ 64).
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia]. }
  assert (E1 : Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1)).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact E2. }
   
  zstep. zstep. zstep. zstep.
  rewrite ?E1, ?E2.
  eapply K; [| | exact MU | exact WM |]; assumption.
Qed.

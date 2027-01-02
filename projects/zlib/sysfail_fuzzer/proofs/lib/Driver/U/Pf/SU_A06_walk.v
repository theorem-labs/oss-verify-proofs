(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S6_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1598)).
Definition S6_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0x15a4)).      
Definition S6_SDBASE : Z := (addr! (AddrUS.d_sc_dict + 824)).         
Definition S6_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x15d0)).   
Definition S6_RET_DSD : Z := (addr! (AddrUS.f_dsl_step + 0x15e4)).     
Definition S6_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1d90)).    
Definition S6_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S6_FMT : Z := AddrUS.a_dsl_step_38.       

 
Lemma ss6_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S6_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_want_def) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S6_ENTRY, S6_RET_WD in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma ss6_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
   
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S6_EXIT) fc None m (seg_rom psegsUS))) ->
   
  (pv <> 0 -> sdict = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 S6_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S6_EXIT) fc None m (seg_rom psegsUS))) ->
   
  (pv <> 0 -> sdict <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S6_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 sdict)
                       (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 S6_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SDR MI SD KS0 KS1 KC.
  unfold S6_RET_WD, S6_RET_STAGE, S6_EXIT, S6_SDBASE in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. br_f B1. try clear B1.   zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.



Lemma ss6_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S6_RET_DSD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                    (Z_to_bv 64 n) x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S6_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_deflateSetDictionary) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S6_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SDR NR MI SD K.
  unfold S6_RET_STAGE, S6_RET_DSD, S6_SDBASE in *.
   
  zstep. zstep. zstep. zstep. zstep.
   
  rewrite Z.add_0_r, (swrap32_id n) by lia. exact K.
Qed.

 
Lemma land7_mod8 : forall pv, 0 <= pv -> pv mod 8 = 0 -> Z.land pv 7 = 0.
Proof. intros pv P M. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact M. Qed.



Lemma ss6_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (n rc aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> pv mod 8 = 0 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (pv + AddrUS.o_z_stream__adler) [C8 aw] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S6_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n x8 (Z_to_bv 64 S6_FMT) n rc aw x15 x16 x17
                    (Z_to_bv 64 pv) rc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n rc x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_RET_DSD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR P8 MI AD K. unfold S6_RET_DSD, S6_RET_NOTE, S6_FMT in *.
   
  zstep. zstep.
   
  rewrite (land7_mod8 pv) by lia.
  br_t B0. try clear B0.
   
  do 9 zstep. exact K.
Qed.

 
Lemma snez_rc6 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ss6_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S6_RET_NOTE, S6_EXIT in *.
   
  zstep. zstep.
  rewrite (snez_rc6 rcz RC).
  exact K.
Qed.

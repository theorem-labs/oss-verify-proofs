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

Definition SU5_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x142c)).
Definition SU5_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0x1438)).      
Definition SU5_RET_B1 : Z := (addr! (AddrUS.f_dsl_step + 0x1448)).      
Definition SU5_RET_B2 : Z := (addr! (AddrUS.f_dsl_step + 0x1458)).      
Definition SU5_RET_B3 : Z := (addr! (AddrUS.f_dsl_step + 0x1468)).      
Definition SU5_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1474)).      
Definition SU5_RET_TUNE : Z := (addr! (AddrUS.f_dsl_step + 0x14bc)).    
Definition SU5_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x14e4)).    
Definition SU5_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition SU5_FMT : Z := AddrUS.a_dsl_step_35.      

 
Lemma su5_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_want_def) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_ENTRY, SU5_RET_WD in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su5_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_B1) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 258) x12 x13 x14 x15 x16 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_RET_WD, SU5_RET_B1 in *.
  do 4 zstep. exact K.
Qed.

 
Lemma su5_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_B2) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 258) x12 x13 x14 x15 x16 x17
                    x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_B1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_RET_B1, SU5_RET_B2 in *.
  do 4 zstep. exact K.
Qed.

 
Lemma su5_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_B3) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 258) x12 x13 x14 x15 x16 x17
                    x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_B2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_RET_B2, SU5_RET_B3 in *.
  do 4 zstep. exact K.
Qed.

 
Lemma su5_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_B3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_RET_B3, SU5_RET_U8 in *.
  do 3 zstep. exact K.
Qed.



Definition su5_chain_term (b : Z) : Z :=
  Z.land ((b + Z.land ((Z.b2z (Z.land b 65408 <? 1) + -1) mod 18446744073709551616) 18446744073709551488)
            mod 18446744073709551616) 65535.

Lemma su5_chain_all : forallb (fun b => Z.eqb (su5_chain_term b) (b mod 128)) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma su5_chain : forall b, 0 <= b < 256 ->
  Z.land ((b + Z.land ((Z.b2z (Z.land b 65408 <? 1) + -1) mod 18446744073709551616) 18446744073709551488)
            mod 18446744073709551616) 65535 = b mod 128.
Proof.
  intros b Hb. change (su5_chain_term b = b mod 128). apply Z.eqb_eq.
  pose proof su5_chain_all as A. rewrite forallb_forall in A. apply A.
  apply in_map_iff. exists (Z.to_nat b). split; [lia | apply in_seq; lia].
Qed.

 
Lemma su5_s5 : forall (Q : machine_state -> Prop) (pv b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU5_EXIT) fc None m (seg_rom psegsUS))) ->
  (forall ch : Z, pv <> 0 -> ch = b mod 128 + 1 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_TUNE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 ch) (Z_to_bv 64 pv) x18 x20 x21
                       (Z_to_bv 64 ch) x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_deflateTune) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR B KS KT.
  unfold SU5_RET_U8, SU5_RET_TUNE, SU5_EXIT in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. apply KS. reflexivity.
  - br_t B0. try clear B0.
     
    do 16 zstep.
    eapply KT; [exact PNZ|].
    rewrite (su5_chain b) by lia. reflexivity.
Qed.



Lemma su5_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU5_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU5_FMT) x18 x20 x21 x9 x10 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_TUNE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU5_RET_TUNE, SU5_RET_NOTE, SU5_FMT in *.
  do 10 zstep. exact K.
Qed.

 
Lemma snez_rc5 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma su5_s7 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU5_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU5_RET_NOTE, SU5_EXIT in *.
   
  zstep. zstep.
  rewrite (snez_rc5 rcz RC).
  exact K.
Qed.

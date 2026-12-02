(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU14_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x754)).
Definition SU14_RET_B1 : Z := (addr! (AddrUS.f_dsl_step + 0x75c)).
Definition SU14_RET_B2 : Z := (addr! (AddrUS.f_dsl_step + 0x768)).
Definition SU14_RET_FL : Z := (addr! (AddrUS.f_dsl_step + 0x78c)).
Definition SU14_RET_NS : Z := (addr! (AddrUS.f_dsl_step + 0x2918)).
Definition SU14_RET_I1 : Z := (addr! (AddrUS.f_dsl_step + 0x2938)).
Definition SU14_RET_I2 : Z := (addr! (AddrUS.f_dsl_step + 0x295c)).
Definition SU14_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x297c)).
Definition SU14_RET_MSG : Z := (addr! (AddrUS.f_dsl_step + 0x298c)).
Definition SU14_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x29a4)).
Definition SU14_U8 : Z := AddrUS.f_dsl_u8.
Definition SU14_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU14_NEW_STREAM : Z := AddrUS.f_new_stream.
Definition SU14_INIT_ : Z := AddrUS.f_inflateInit_.
Definition SU14_INIT2 : Z := AddrUS.f_inflateInit2_.
Definition SU14_NOTE : Z := AddrUS.f_dsl_note.
Definition SU14_NOTE_MSG : Z := AddrUS.f_note_msg.
Definition SU14_HPUT : Z := AddrUS.f_dsl_hput.
Definition SU14_FMT : Z := AddrUS.a_dsl_step_71.     
Definition SU14_ZVER : Z := AddrUS.a_dsl_step_27.    

Lemma su14_entry_arm : SU14_ENTRY = SU_ARM_ENTRY 14.
Proof. vm_compute. reflexivity. Qed.

Local Ltac unf := unfold SU14_ENTRY, SU14_RET_B1, SU14_RET_B2, SU14_RET_FL, SU14_RET_NS, SU14_RET_I1, SU14_RET_I2, SU14_RET_NOTE,
                         SU14_RET_MSG, SU14_RET_HPUT, SU14_U8, SU14_FLAG, SU14_NEW_STREAM, SU14_INIT_, SU14_INIT2, SU14_NOTE,
                         SU14_NOTE_MSG, SU14_HPUT, SU14_FMT, SU14_ZVER, SU_DEPI in *.

 
Local Ltac byte_eq b Hb :=
  apply bv_eq;
  lazymatch goal with
  | |- ?L = ?R =>
      let f0 := eval pattern b in (Z.eqb L R) in
      lazymatch f0 with
      | ?f _ =>
          let E := fresh "EB" in
          pose proof (byte_cases f ltac:(vm_compute; reflexivity) b Hb) as E;
          cbv beta in E; apply Z.eqb_eq in E; exact E
      end
  end.

 
Local Ltac zb := zstep; try (let B := fresh "BRK" in first [ br_t B; try clear B | br_f B; try clear B ]).

 
Lemma su14_w_entry : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_B1) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zstep. zstep. exact K.
Qed.

 
Lemma su14_w_b1 : forall (Q : machine_state -> Prop) (b1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b1 < 256 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_B2) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 (b1 mod 8)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_B1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B1 K. unf.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall w19 : word, w19 = Z_to_bv 64 (b1 mod 8) ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                       x18 w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x760))) fc None mx (seg_rom psegsUS))) end.
  { intros w19 ->. zstep. zstep. exact K. }
  eapply KK. clear KK K. byte_eq b1 B1.
Qed.



Lemma su14_w_b2 : forall (Q : machine_state -> Prop) (b2 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b2 < 256 ->
  (forall z11 z12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_FL) x2 x3 x4 x5 x6 x7 x8 x9 x8 z11 z12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (b2 mod 5)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU14_FLAG) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_B2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B2 K. unf.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall w18 w10 z11 z12 : word, w18 = Z_to_bv 64 (b2 mod 5) ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                       w18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x784))) fc None mx (seg_rom psegsUS))) end.
  { intros w18 w10 z11 z12 ->. zstep. zstep. apply K. }
  eapply KK. clear KK K. byte_eq b2 B2.
Qed.



Lemma su14_w_mode : forall (Q : machine_state -> Prop) (k md : Z) (fl : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= k < 8 ->
  0 <= md < 5 ->
  (forall z11 z12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_NS) x2 x3 x4 x5 x6 x7 x8 x9 x8 z11 z12 x13 x14 x15 x16 x17
                    fl (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + k) (Z.to_N md))) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU14_NEW_STREAM) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 fl x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 md) (Z_to_bv 64 k) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_FL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K8 M5 K. unf.
  assert (KB : 0 <= k < 256) by lia.
   
  assert (KK : forall (w19 w10 z11 z12 : word),
      w19 = Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.iwb_of (8 + k) (Z.to_N md)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                     fl w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2910))) fc None m (seg_rom psegsUS))).
  { intros w19 w10 z11 z12 ->. zstep. zstep. apply K. }
  clear K.
  assert (MD : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct MD as [->|[->|[->|[->| ->]]]].
  -  
    zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  -  
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  -  
    zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  -  
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  -  
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
Qed.

 
Lemma su14_w_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_NS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zb. exact K.
Qed.



Lemma su14_w_i1 : forall (Q : machine_state -> Prop) (sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sv < 2^64 ->
  sv <> 0 ->
  bv_unsigned x18 <> 0 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_I1) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) (Z_to_bv 64 SU14_ZVER) (Z_to_bv 64 112) x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_INIT_) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_NS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SV SV0 FL K. unf.
  zb. zb. zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrUS.a_dsl_step_27 ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x292c))) fc None mx (seg_rom psegsUS))) end.
  { intros w10 w11 ->. zb. zb. zb. exact K. }
  eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.



Lemma su14_w_i2 : forall (Q : machine_state -> Prop) (sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sv < 2^64 ->
  sv <> 0 ->
  bv_unsigned x18 = 0 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_I2) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x19 (Z_to_bv 64 SU14_ZVER) (Z_to_bv 64 112) x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_INIT2) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_NS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SV SV0 FL K. unf.
  zb. zb. zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w12 : word), w12 = Z_to_bv 64 AddrUS.a_dsl_step_27 ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 x11 w12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x294c))) fc None mx (seg_rom psegsUS))) end.
  { intros w10 w12 ->. zb. zb. zb. zb. exact K. }
  eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.



Lemma su14_w_n1 : forall (Q : machine_state -> Prop) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 SU14_FMT) (Z_to_bv 64 15) x18 rc x15 x16 x17
                    x18 (Z_to_bv 64 15) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_I1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zb. zb. zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrUS.a_dsl_step_71 ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc w10 w11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 15) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2968))) fc None mx (seg_rom psegsUS))) end.
  { intros w10 w11 ->. zb. zb. zb. zb. zb. exact K. }
  eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.



Lemma su14_w_n2 : forall (Q : machine_state -> Prop) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 SU14_FMT) x19 x18 rc x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_I2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrUS.a_dsl_step_71 ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc w10 w11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2968))) fc None mx (seg_rom psegsUS))) end.
  { intros w10 w11 ->. zb. zb. zb. zb. zb. exact K. }
  eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.



Lemma su14_w_ok : forall (Q : machine_state -> Prop) (wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= wb < 2^31 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x8 (Z_to_bv 64 4) x20 (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17
                    x18 (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_HPUT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros WB K. unf.
  zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w13 : word), w13 = Z_to_bv 64 (wb + 64) ->
      evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 w13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2994))) fc None mx (seg_rom psegsUS))) end.
  { intros w13 ->. zb. zb. zb. zb. exact K. }
  eapply KK. apply Z_to_bv_eqm. rewrite ?unsigned_lit_wrap, ?Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

 
Lemma su14_w_err : forall (Q : machine_state -> Prop) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU14_RET_MSG) x2 x3 x4 x5 x6 x7 x8 rc x8 x20 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_NOTE_MSG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RN K. unf.
  zb. zb. zb. zb. exact K.
Qed.

 
Lemma su14_w_msgback : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zb. zb. zb. exact K.
Qed.

 
Lemma su14_w_putback : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU14_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unf.
  zb. exact K.
Qed.

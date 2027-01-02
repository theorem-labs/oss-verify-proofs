(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Definition SU0_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xbc)).          
Definition SU0_RET_VER : Z := (addr! (AddrUS.f_dsl_step + 0xc0)).        
Definition SU0_RET_FLAGS : Z := (addr! (AddrUS.f_dsl_step + 0xc8)).      
Definition SU0_RET_U32 : Z := (addr! (AddrUS.f_dsl_step + 0xd4)).        
Definition SU0_RET_CB : Z := (addr! (AddrUS.f_dsl_step + 0xe0)).         
Definition SU0_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0xf8)).       
Definition SU0_RET_STRLEN : Z := (addr! (AddrUS.f_dsl_step + 0x108)).    
Definition SU0_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1f50)).   
Definition SU0_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition SU0_FMT : Z := AddrUS.a_dsl_step_3.     
Definition SU0_STRV : Z := AddrUS.a_dsl_step_4.    

 
 
 
Section Arm0SegsU.

   
  Lemma su_a0_c0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_VER) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_zlibVersion) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_ENTRY) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_ENTRY, SU0_RET_VER in *. zstep. exact K. Qed.

   
  Lemma su_a0_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_FLAGS) x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_zlibCompileFlags) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_VER) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_RET_VER, SU0_RET_FLAGS in *. zstep. zstep. exact K. Qed.

   
  Lemma su_a0_c2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                          x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_dsl_u32) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_FLAGS) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_RET_FLAGS, SU0_RET_U32 in *. zstep. zstep. zstep. exact K. Qed.

   
  Lemma su_a0_c3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (u : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= u < 2^32 ->
    evt psegsUS Q (MS (mkR (wz SU0_RET_CB) x2 x3 x4 x5 x6 x7 x8 x9 (wz (u mod 1048576)) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_compressBound) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_U32) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros U K. unfold SU0_RET_U32, SU0_RET_CB in *. zstep. zstep. zstep. exact K. Qed.

   
  Lemma su_a0_c4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz SU0_FMT) x18 x10 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_CB) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_RET_CB, SU0_RET_NOTE, SU0_FMT in *. do 6 zstep. exact K. Qed.

   
  Lemma su_a0_c5 : forall (Q : machine_state -> Prop) (A : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < A < 2^64 ->
    evt psegsUS Q (MS (mkR (wz SU0_RET_STRLEN) x2 x3 x4 x5 x6 x7 x8 (wz A) (wz A) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz A) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_NOTE) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR K. unfold SU0_RET_NOTE, SU0_RET_STRLEN in *.
    zstep. first [br_t G; try clear G| if_true]. zstep. zstep. exact K.
  Qed.

  

  Lemma su_a0_c6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_REPORT) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz SU0_STRV) (wz 0) x9 x10 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_dsl_report) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_STRLEN) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_RET_STRLEN, SU0_RET_REPORT, SU0_STRV in *. do 9 zstep. exact K. Qed.

   
  Lemma su_a0_c7 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz SU0_EXIT) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_REPORT) fc None m (seg_rom psegsUS)).
  Proof. intros until x31. intros K. unfold SU0_RET_REPORT, SU0_EXIT in *. do 3 zstep. exact K. Qed.
End Arm0SegsU.

 
 
 
Section Arm0CallsU.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.

   
  Local Ltac s_ret :=
    lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
      let E := fresh "E" in
      assert (E : ret_pc (Z_to_bv 64 r) = Z_to_bv 64 r)
        by (apply ret_pc_even;
            unfold SU0_RET_VER, SU0_RET_FLAGS, SU0_RET_U32, SU0_RET_CB, SU0_RET_NOTE, SU0_RET_STRLEN;
            [lia| reflexivity]);
      rewrite E; clear E end.

  

  Lemma su_a0_h1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz SU0_RET_U32) x2 x3 x4 x5 x6 x7 x8 (wz A_ZVERSION) x8 x11 x12 x13 x14 x15 x16 x17
                          (wz ZApiMisc.zlibCompileFlags_m) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_dsl_u32) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_ENTRY) fc None m (seg_rom psegsUS)).
  Proof using zlibVersion_seg_r2 zlibCompileFlags_seg_r2.
    intros until x31. intros K.
    apply su_a0_c0. apply zlibVersion_seg_r2. s_ret.
    apply su_a0_c1. apply zlibCompileFlags_seg_r2. s_ret.
    apply su_a0_c2. exact K.
  Qed.

  

  Lemma su_a0_h2 : forall (Q : machine_state -> Prop) (u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= u < 2^32 ->
    evt psegsUS Q (MS (mkR (wz SU0_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz SU0_FMT) x18
                          (wz (Deflate.compressBound_m (u mod 1048576))) x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_U32) fc None m (seg_rom psegsUS)).
  Proof using compressBound_seg_r2.
    intros until x31. intros U K.
    apply (su_a0_c3 Q m F fc u); [exact U|].
    apply (compressBound_seg_r2 Q (u mod 1048576));
      [pose proof (Z.mod_pos_bound u 1048576 ltac:(lia)); lia|].
    intros y11 y12 y13. s_ret.
    apply su_a0_c4. exact K.
  Qed.

  

  Lemma su_a0_h3 : forall (Q : machine_state -> Prop) (A : Z) (str slack : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < A < 2^64 ->
    bytes_at psegsUS m A (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
    (- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte) (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> bytes_at psegsUS m' A (str ++ Z_to_bv 8 0 :: slack) ->
       evt psegsUS Q (MS (mkR (wz SU0_RET_REPORT) x2 x3 x4 t0 t1 t2 x8 (wz A) x8 (wz SU0_STRV) (wz 0) (wz A)
                             (wz (Z.of_nat (length str))) a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
              F (wz AddrUS.f_dsl_report) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz A) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz SU0_RET_NOTE) fc None m (seg_rom psegsUS)).
  Proof using strlen_spec_r2.
    intros until x31. intros AR BY NZ PAD MI K.
    apply (su_a0_c5 Q A m F fc); [exact AR|].
    eapply evt_cut.
    { eapply strlen_spec_r2 with (str := str) (slack := slack);
        [rewrite unsigned_lit by lia; exact BY| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI]. }
    cbv beta. intros ms' PO. unfold strlen_post_r2 in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
    rewrite unsigned_lit in BY2 by lia.
    s_ret.
    apply su_a0_c6. exact (K m2 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 MU2 WM2 MI2 BY2).
  Qed.
End Arm0CallsU.

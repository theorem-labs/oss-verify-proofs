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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU28_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1ed0)).        
Definition SU28_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1ed8)).       
Definition SU28_RET_TAKE : Z := (addr! (AddrUS.f_dsl_step + 0x1f1c)).     
Definition SU28_RET_PLAN : Z := (addr! (AddrUS.f_dsl_step + 0x1f34)).     
Definition SU28_RET_REP : Z := (addr! (AddrUS.f_dsl_step + 0x1f50)).      
Definition SU28_REP_PLAN : Z := AddrUS.a_dsl_step_54.                     

Lemma SU28_ENTRY_arm : SU28_ENTRY = SU_ARM_ENTRY 28.
Proof. vm_compute. reflexivity. Qed.

 
Fixpoint checkN28U (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | Datatypes.S k' => f (Z.of_nat k') && checkN28U k' f end.
Lemma checkN28U_sound : forall k f, checkN28U k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [cbn in Hb; lia|].
  cbn [checkN28U] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|].
  apply IH; [exact H2| lia].
Qed.



Local Ltac reg_by_check28 x n g XR :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with x => fail | context [x] => idtac | _ => fail end;
    let G := eval pattern x in e in
    lazymatch G with ?Fn x =>
      let CK := fresh "CK" in let H := fresh "H" in
      assert (CK : checkN28U n (fun y => Z.eqb (bv_unsigned (Z_to_bv 64 (Fn y))) (bv_unsigned (Z_to_bv 64 (g y)))) = true)
        by (vm_compute; reflexivity);
      pose proof (checkN28U_sound n _ CK x XR) as H; cbv beta in H; apply Z.eqb_eq in H;
      replace (Z_to_bv 64 e) with (Z_to_bv 64 (g x)) by (apply bv_eq; symmetry; exact H);
      clear CK H
    end
  end.

 
Lemma su28_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU28_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU28_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU28_ENTRY, SU28_RET_U8 in *.
  zstep. zstep. exact K.
Qed.

 
Lemma su28_s1 : forall (Q : machine_state -> Prop) (SP b : Z) (j : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= b < 256 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 j] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU28_RET_TAKE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 256)
                       (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17
                       (Z_to_bv 64 (b mod 7)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_take) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU28_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 BR MI C1 K. unfold SU28_RET_U8, SU28_RET_TAKE in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep.
   
  do 5 zstep.
  reg_by_check28 b 256%nat (fun y => y mod 7) BR.
  eapply K; eassumption.
Qed.



Lemma su28_s2 : forall (Q : machine_state -> Prop) (SP k p w : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= k < 7 -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 w)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU28_RET_PLAN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 p) (Z_to_bv 64 k)
                    (Z_to_bv 64 p) (Z_to_bv 64 w) x13 x14 x15 x16 x17
                    (Z_to_bv 64 k) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_tramp_sysm_plan) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 k) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU28_RET_TAKE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB KR CW K. unfold SU28_RET_TAKE, SU28_RET_PLAN in *.
   
  do 6 zstep.
  replace (Z.land k 255) with k by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  exact K.
Qed.

 
Lemma su28_s3 : forall (Q : machine_state -> Prop) (SP w : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 w)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU28_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU28_REP_PLAN) x18 x9
                    (Z_to_bv 64 w) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU28_RET_PLAN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB CW K. unfold SU28_RET_PLAN, SU28_RET_REP, SU28_REP_PLAN in *.
   
  do 7 zstep. exact K.
Qed.

 
Lemma su28_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU28_RET_REP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_DEPI, SU28_RET_REP in *.
  zstep. zstep. zstep. exact K.
Qed.

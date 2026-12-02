(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_P_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x19a4)).       
Definition S_P_BODY : Z := (addr! (AddrPS.f_dsl_step + 0x25c4)).        
Definition S_P_RET_TAKE : Z := (addr! (AddrPS.f_dsl_step + 0x25d4)).
Definition S_P_RET_PLAN : Z := (addr! (AddrPS.f_dsl_step + 0x25ec)).
Definition S_P_RET_REP : Z := (addr! (AddrPS.f_dsl_step + 0x3240)).
Definition S_REP_PLAN : Z := AddrPS.a_dsl_step_59.    

Lemma S_P_ENTRY_arm : S_P_ENTRY = S_ARM_ENTRY 28.
Proof. vm_compute. reflexivity. Qed.

 
Local Ltac rdbyteS28 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same28 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Fixpoint checkN28 (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | Datatypes.S k' => f (Z.of_nat k') && checkN28 k' f end.
Lemma checkN28_sound : forall k f, checkN28 k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [cbn in Hb; lia|].
  cbn [checkN28] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|].
  apply IH; [exact H2| lia].
Qed.

 
 
 
Lemma s28_choice : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 (u8_val v P mod 7)) z10 z11 z12 x13 x14 x15
                           x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_P_BODY) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_P_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold S_P_ENTRY, S_P_BODY in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_t B1. try clear B1.
    zstep.
    replace (Z_to_bv 64 0) with (Z_to_bv 64 (u8_val v P mod 7))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    eapply K.
    - unfold u8_pc. rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1). rewrite set_pc_same28. vat_close. exact V.
    - exact MI.
    - exact MU.
    - exact WM. }
  br_f B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rdbyteS28 P (mv_prog v) (mv_pc v) PB.
  

  do 6 zstep.
  do 7 zstep.
  set (bt := zbyte_at P (mv_pc v)) in *.
  assert (BTR : 0 <= bt < 256) by (unfold bt; apply zbyte_at_range).
  lazymatch goal with |- context [Z.land ?ee 255] =>
    let G := eval pattern bt in (Z.land ee 255) in
    lazymatch G with ?Fn bt =>
      assert (E7 : Fn bt = bt mod 7)
        by (apply Z.eqb_eq; refine (checkN28_sound 256 (fun x => Fn x =? x mod 7) _ bt BTR); vm_compute; reflexivity);
      cbv beta in E7; rewrite E7
    end
  end.
  replace (bt mod 7) with (u8_val v P mod 7)
    by (unfold u8_val, bt; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
  eapply K.
  - unfold u8_pc. rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1). unfold set_pc. vat_close. exact V.
  - exact MI.
  - exact MU.
  - exact WM.
Qed.

 
 
 
Lemma s28_s0 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_P_RET_TAKE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 256)
                   (Z_to_bv 64 (sp + 112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_take) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_P_BODY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH K. unfold S_P_BODY, S_P_RET_TAKE in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s28_s1 : forall (Q : machine_state -> Prop) (sp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (w : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 336 < 2^64 -> rw_cells psegsS m (sp + 112) [C8 w] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_P_RET_PLAN) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x9 x10 w x13 x14 x15 x16 x17
                   w x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_tramp_sysm_plan) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_P_RET_TAKE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SPL SPH CW K. unfold S_P_RET_TAKE, S_P_RET_PLAN in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s28_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_P_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_REP_PLAN) x9 x19 x18
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_P_RET_PLAN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_P_RET_PLAN, S_P_RET_REP, S_REP_PLAN in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma s28_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_P_RET_REP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DEPI, S_P_RET_REP in *.
  zstep. zstep. zstep. exact K.
Qed.

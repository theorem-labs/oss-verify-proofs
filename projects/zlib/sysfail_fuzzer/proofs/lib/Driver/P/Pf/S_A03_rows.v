(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S3_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xd80)).         
Definition S3_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x2478)).
Definition S3_RET_NS : Z := (addr! (AddrPS.f_dsl_step + 0x2484)).
Definition S3_RET_INIT1 : Z := (addr! (AddrPS.f_dsl_step + 0x24ac)).    
Definition S3_RET_INIT2 : Z := (addr! (AddrPS.f_dsl_step + 0x29a0)).
Definition S3_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x29a4)).
Definition S3_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x29cc)).
Definition S3_RET_MSG : Z := (addr! (AddrPS.f_dsl_step + 0x29dc)).
Definition S3_RET_HPUT : Z := (addr! (AddrPS.f_dsl_step + 0x29f4)).
Definition S3_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).         
Definition S3_FLAG : Z := AddrPS.f_dsl_flag.
Definition S3_NEW_STREAM : Z := AddrPS.f_new_stream.
Definition S3_DINIT2 : Z := AddrPS.f_deflateInit2_.
Definition S3_DSL_NOTE : Z := AddrPS.f_dsl_note.
Definition S3_NOTE_MSG : Z := AddrPS.f_note_msg.
Definition S3_HPUT : Z := AddrPS.f_dsl_hput.
Definition S3_VERSION : Z := AddrPS.d_lit_zlib_version.    
Definition S3_FMT : Z := AddrPS.a_dsl_step_65.             

 
Definition s3_byte (v : vmc) (P : list byte) (k : Z) : Z :=
  if mv_pc v + k <? mv_frame_end v then zbyte_at P (mv_pc v + k) else 0.
Definition s3_pc (v : vmc) (n : Z) : Z := Z.min (mv_pc v + n) (mv_frame_end v).
Definition s3_level (v : vmc) (P : list byte) : Z := s3_byte v P 0 mod 12 + -2.
Definition s3_ml (v : vmc) (P : list byte) : Z := s3_byte v P 1 mod 11.
Definition s3_st (v : vmc) (P : list byte) : Z := s3_byte v P 2 mod 6.
Definition s3_bs (v : vmc) (P : list byte) : Z := Z.land (s3_byte v P 3) 7.
Definition s3_wrap (v : vmc) (P : list byte) : Z := s3_byte v P 4 mod 3.
Definition s3_wb (v : vmc) (P : list byte) : Z :=
  if s3_wrap v P =? 0 then s3_bs v P + 8 else if s3_wrap v P =? 1 then -8 + - s3_bs v P else s3_bs v P + 24.

Lemma s3_byte_in : forall v P k, mv_pc v + k < mv_frame_end v -> s3_byte v P k = zbyte_at P (mv_pc v + k).
Proof.
  intros v P k H. unfold s3_byte.
  replace (mv_pc v + k <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact H). reflexivity.
Qed.
Lemma s3_byte_out : forall v P k, mv_frame_end v <= mv_pc v + k -> s3_byte v P k = 0.
Proof.
  intros v P k H. unfold s3_byte.
  replace (mv_pc v + k <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact H). reflexivity.
Qed.

 
Ltac s3_byte_fun bb BR e n :=
  let Fb := (eval pattern bb in e) in
  lazymatch Fb with
  | (fun _ => ?c) _ => fail "the term does not depend on the byte"
  | ?f _ =>
      let E := fresh "EM" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod n)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
  end.

Ltac s3_norm K :=
  rewrite ?Z.add_0_r in K; rewrite ?Zmod_0_l in K; rewrite ?Z.land_0_l in K;
  try change (0 + -2) with (-2) in K; try change (0 =? 0) with true in K; cbv iota in K;
  try change (0 + 8) with 8 in K.



Lemma s3_s0 : forall (Q : machine_state -> Prop) (VA : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m VA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre VA v P ->
  (forall (m' : word -> option byte) (z11 z12 z13 z14 : word),
     VAT psegsS m' VA (set_pc v (s3_pc v 5)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     munch [(VA + 16, VA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S3_RET_FLAG) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 VA) z11 z12 z13 z14 x15 x16 x17
                      (Z_to_bv 64 (s3_level v P)) (Z_to_bv 64 (s3_ml v P)) (Z_to_bv 64 (s3_st v P)) x21 (Z_to_bv 64 (s3_wb v P))
                      x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S3_FLAG) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K.
  unfold S3_ENTRY, S3_RET_FLAG, S3_FLAG in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(VA + 16, VA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold s3_level, s3_ml, s3_st, s3_wb, s3_bs, s3_wrap in K.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
  2: {  
    br_f B0. clear B0.
    rewrite (s3_byte_out v P 0), (s3_byte_out v P 1), (s3_byte_out v P 2), (s3_byte_out v P 3), (s3_byte_out v P 4) in K by lia.
    assert (EPC : s3_pc v 5 = mv_pc v) by (unfold s3_pc; lia). rewrite EPC in K. s3_norm K.
    zstep. zstep. zstep. br_t B1. clear B1.
    zstep. zstep. br_t B2. clear B2. zstep. zstep. br_t B3. clear B3. zstep. zstep. br_t B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
   
  br_t B0. clear B0.
  rewrite (s3_byte_in v P 0) in K by lia. rewrite Z.add_0_r in K.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (zbyte_at_range P (mv_pc v)) as BR1.
   
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
  zstep.
   
  do 9 zstep.
  rewrite <- ?ZB1. set (bb1 := zbyte_at P (mv_pc v)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -2)] => s3_byte_fun bb1 BR1 (Z.land e 255) 12 end.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT1|GE1].
  2: { br_t B1. clear B1.
    rewrite (s3_byte_out v P 1), (s3_byte_out v P 2), (s3_byte_out v P 3), (s3_byte_out v P 4) in K by lia.
    assert (EPC : s3_pc v 5 = mv_pc v + 1) by (unfold s3_pc; lia). rewrite EPC in K. s3_norm K.
    zstep. zstep. br_t B2. clear B2. zstep. zstep. br_t B3. clear B3. zstep. zstep. br_t B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
   
  br_f B1. clear B1.
  rewrite (s3_byte_in v P 1) in K by lia.
  destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
  pose proof (zbyte_at_range P (mv_pc v + 1)) as BR2.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
  zstep.
   
  do 12 zstep.
  rewrite <- ?ZB2. set (bb2 := zbyte_at P (mv_pc v + 1)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] => s3_byte_fun bb2 BR2 (Z.land e 255) 11 end.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [LT2|GE2].
  2: { br_t B2. clear B2.
    rewrite (s3_byte_out v P 2), (s3_byte_out v P 3), (s3_byte_out v P 4) in K by lia.
    assert (EPC : s3_pc v 5 = mv_pc v + 2) by (unfold s3_pc; lia). rewrite EPC in K. s3_norm K.
    zstep. zstep. br_t B3. clear B3. zstep. zstep. br_t B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
   
  br_f B2. clear B2.
  rewrite (s3_byte_in v P 2) in K by lia.
  destruct (nth_error_in P (mv_pc v + 2) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
  pose proof (zbyte_at_range P (mv_pc v + 2)) as BR3.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 2) b3 (wa (mv_prog v + (mv_pc v + 2))) PB NB3 ltac:(lia) eq_refl) as RD3.
  zstep.
   
  do 8 zstep.
  rewrite <- ?ZB3. set (bb3 := zbyte_at P (mv_pc v + 2)) in *.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] => s3_byte_fun bb3 BR3 (Z.land e 255) 6 end.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 3) (mv_frame_end v)) as [LT3|GE3].
  2: { br_t B3. clear B3.
    rewrite (s3_byte_out v P 3), (s3_byte_out v P 4) in K by lia.
    assert (EPC : s3_pc v 5 = mv_pc v + 3) by (unfold s3_pc; lia). rewrite EPC in K. s3_norm K.
    zstep. zstep. br_t B4. clear B4.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
   
  br_f B3. clear B3.
  rewrite (s3_byte_in v P 3) in K by lia.
  destruct (nth_error_in P (mv_pc v + 3) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
  pose proof (zbyte_at_range P (mv_pc v + 3)) as BR4.
  zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 3) b4 (wa (mv_prog v + (mv_pc v + 3))) PB NB4 ltac:(lia) eq_refl) as RD4.
   
  zstep. zstep.
  rewrite <- ?ZB4. set (bb4 := zbyte_at P (mv_pc v + 3)) in *.
   
  zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v + 4) (mv_frame_end v)) as [LT4|GE4].
  2: { br_t B4. clear B4.
    rewrite (s3_byte_out v P 4) in K by lia.
    assert (EPC : s3_pc v 5 = mv_pc v + 4) by (unfold s3_pc; lia). rewrite EPC in K. s3_norm K.
    zstep. zstep. zstep.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM]. }
   
  br_f B4. clear B4.
  rewrite (s3_byte_in v P 4) in K by lia.
  assert (EPC : s3_pc v 5 = mv_pc v + 5) by (unfold s3_pc; lia). rewrite EPC in K.
  destruct (nth_error_in P (mv_pc v + 4) ltac:(lia) ltac:(lia)) as (b5 & NB5 & ZB5).
  pose proof (zbyte_at_range P (mv_pc v + 4)) as BR5.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 4) b5 (wa (mv_prog v + (mv_pc v + 4))) PB NB5 ltac:(lia) eq_refl) as RD5.
  zstep.
   
  do 4 zstep.
  rewrite <- ?ZB5. set (bb5 := zbyte_at P (mv_pc v + 4)) in *.
  zstep.
  match goal with |- context [bv_eqb (Z_to_bv 64 ?e) _] => s3_byte_fun bb5 BR5 e 3 end.
  pose proof (Z.mod_pos_bound bb5 3 ltac:(lia)) as M3.
  destruct (Z.eq_dec (bb5 mod 3) 0) as [W0|WN0].
  -  
    br_t B5. clear B5.
    zstep. zstep. zstep.
    rewrite W0 in K. s3_norm K.
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
  - br_f B5. clear B5.
    replace (bb5 mod 3 =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact WN0). cbv iota in K.
     
    zstep. zstep.
    destruct (Z.eq_dec (bb5 mod 3) 1) as [W1|WN1].
    +  
      br_t B6. clear B6.
      zstep. zstep. zstep. zstep. zstep.
      rewrite W1 in K. change (1 =? 1) with true in K. cbv iota in K.
      eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
    +  
      br_f B6. clear B6.
      zstep. zstep. zstep. zstep.
      replace (bb5 mod 3 =? 1) with false in K by (symmetry; apply Z.eqb_neq; exact WN1). cbv iota in K.
      eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

 
Lemma s3_s1 : forall (Q : machine_state -> Prop) (VA : Z) (fw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S3_RET_NS) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 (Z_to_bv 64 VA) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 fw x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_NEW_STREAM) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 fw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_RET_FLAG) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S3_RET_FLAG, S3_RET_NS, S3_NEW_STREAM in *. zstep. zstep. zstep. exact K. Qed.



Lemma s3_s2 : forall (Q : machine_state -> Prop) (pv fv wb ml st0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= fv <= 1 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 ml) (Z_to_bv 64 st0) x21 (Z_to_bv 64 wb) (Z_to_bv 64 fv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S3_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 (if fv =? 0 then S3_RET_INIT2 else S3_RET_INIT1)) x2 x3 x4 x5 x6 x7 x8 x9
                      (Z_to_bv 64 pv) x18 (Z_to_bv 64 8) (Z_to_bv 64 (if fv =? 0 then wb else 15))
                      (Z_to_bv 64 (if fv =? 0 then ml else 8)) (Z_to_bv 64 (if fv =? 0 then st0 else 0))
                      (Z_to_bv 64 S3_VERSION) (Z_to_bv 64 112)
                      x18 (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 fv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S3_DINIT2) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 ml) (Z_to_bv 64 st0) x21 (Z_to_bv 64 wb) (Z_to_bv 64 fv) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_RET_NS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR FVR KZ K.
  unfold S3_RET_NS, S3_EXIT, S3_RET_INIT2, S3_RET_INIT1, S3_DINIT2, S3_VERSION in *.
   
  zstep. destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. apply KZ. reflexivity.
  - br_t B0. try clear B0. specialize (K PNZ).
     
    zstep. zstep.
    destruct (Z.eq_dec fv 0) as [FZ|FNZ].
    + subst fv. br_t B1. try clear B1.
       
      do 10 zstep. exact K.
    + assert (F1 : fv = 1) by lia. subst fv. br_f B1. try clear B1.
      

      do 6 zstep. do 7 zstep. exact K.
Qed.



Lemma s3_r : forall (Q : machine_state -> Prop) (fv wb : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rcw rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 (Z_to_bv 64 (if fv =? 0 then wb else 15)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 (Z_to_bv 64 wb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (if fv =? 0 then S3_RET_INIT2 else S3_RET_INIT1)) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. revert K. destruct (fv =? 0); intros K; unfold S3_RET_INIT2, S3_RET_INIT1, S3_NOTE in *.
  - zstep. exact K.
  - zstep. zstep. zstep. exact K.
Qed.



Lemma s3_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S3_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S3_FMT) x18 x22 x19 x20 x23 x9
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_NOTE) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S3_NOTE, S3_RET_NOTE, S3_FMT, S3_DSL_NOTE in *. do 10 zstep. exact K. Qed.

 
Lemma s3_land64_nz : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.



Lemma s3_t : forall (Q : machine_state -> Prop) (rcz wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  (rcz = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S3_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 3) x21 (Z_to_bv 64 (wb + 64))
                      x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 wb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S3_HPUT) fc None m (seg_rom psegsS))) ->
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S3_RET_MSG) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 x21 x12 x13
                      x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 wb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S3_NOTE_MSG) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 (Z_to_bv 64 wb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K0 K1. unfold S3_RET_NOTE, S3_RET_HPUT, S3_HPUT, S3_RET_MSG, S3_NOTE_MSG in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0. do 5 zstep. apply K0. reflexivity.
  - br_f_by B0 ltac:(apply (s3_land64_nz rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    do 3 zstep. apply K1. exact RNZ.
Qed.

 
Lemma s3_x0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_RET_HPUT) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S3_RET_HPUT, S3_EXIT in *. zstep. exact K. Qed.

 
Lemma s3_x1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S3_RET_MSG) fc None m (seg_rom psegsS)).
Proof. intros until x31. intros K. unfold S3_RET_MSG, S3_EXIT in *. zstep. zstep. zstep. exact K. Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_N14_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x6a4)).         
Definition S_N14_RET_FLAG1 : Z := (addr! (AddrPS.f_dsl_step + 0x2018)).    
Definition S_N14_RET_FLAG2 : Z := (addr! (AddrPS.f_dsl_step + 0x204c)).    
Definition S_N14_FLAG : Z := AddrPS.f_dsl_flag.
Definition S_N14_RET_NEW : Z := (addr! (AddrPS.f_dsl_step + 0x205c)).      
Definition S_N14_NEW : Z := AddrPS.f_new_stream.
Definition S_N14_RET_I1 : Z := (addr! (AddrPS.f_dsl_step + 0x2080)).       
Definition S_N14_I1 : Z := AddrPS.f_inflateInit_.
Definition S_N14_RET_I2 : Z := (addr! (AddrPS.f_dsl_step + 0x28e4)).       
Definition S_N14_I2 : Z := AddrPS.f_inflateInit2_.
Definition S_N14_VERSION : Z := AddrPS.d_lit_zlib_version.                
Definition S_N14_FMT : Z := AddrPS.a_dsl_step_64.                         
Definition S_N14_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2904)).     
Definition S_N14_NOTE : Z := AddrPS.f_dsl_note.
Definition S_N14_RET_MSG : Z := (addr! (AddrPS.f_dsl_step + 0x29dc)).      
Definition S_N14_MSG : Z := AddrPS.f_note_msg.
Definition S_N14_RET_HPUT : Z := (addr! (AddrPS.f_dsl_step + 0x29f4)).     
Definition S_N14_HPUT : Z := AddrPS.f_dsl_hput.

 
Definition wb14 (bs md : Z) : Z :=
  if md =? 0 then bs + 8 else if md =? 1 then -8 - bs else if md =? 2 then bs + 24 else if md =? 3 then bs + 40 else 0.

Lemma S_N14_ENTRY_arm : S_N14_ENTRY = S_ARM_ENTRY 14.
Proof. vm_compute. reflexivity. Qed.

 
Lemma land7_mod8 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma u8_at14 : forall v P p, mv_pc v = p -> p < mv_frame_end v -> u8_val v P = zbyte_at P p /\ u8_pc v = p + 1.
Proof. intros v P p E L. unfold u8_val, u8_pc. rewrite E. rewrite (proj2 (Z.ltb_lt _ _) L). split; reflexivity. Qed.
Lemma u8_end14 : forall v P p, mv_pc v = p -> mv_frame_end v <= p -> u8_val v P = 0 /\ u8_pc v = p.
Proof. intros v P p E L. unfold u8_val, u8_pc. rewrite E. rewrite (proj2 (Z.ltb_ge _ _) L). split; reflexivity. Qed.

 
Ltac rdbyteS payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.



Ltac mode5S b :=
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] =>
    let Fb := (eval pattern b in (bv_swrap 32 e)) in
    lazymatch Fb with (fun _ => ?c) _ => fail | _ => idtac end;
    lazymatch Fb with ?f _ =>
      let E := fresh "E5" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) b ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

 
Ltac at_memS k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => k mx end.

 


Lemma n14_s0 : forall (Q : machine_state -> Prop) (SP VV : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m VV v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre VV v P ->
  (forall (m' : word -> option byte) (z11 z12 : word),
     mv_pc v + 1 < mv_frame_end v ->
     VAT psegsS m' VV (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> mem_inv psegsS m' ->
     munch [(VV + 16, VV + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_FLAG1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) z11 z12
                      x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (u8_val (set_pc v (u8_pc v)) P mod 5)) (Z_to_bv 64 (u8_val v P mod 8))
                      x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_FLAG) fc None m' (seg_rom psegsS))) ->
  (forall (m' : word -> option byte) (z11 z12 : word),
     mv_frame_end v <= mv_pc v + 1 ->
     VAT psegsS m' VV (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> mem_inv psegsS m' ->
     munch [(VV + 16, VV + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_FLAG2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) z11 z12
                      x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (u8_val v P mod 8))
                      x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_FLAG) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K2 K1. unfold S_N14_ENTRY, S_N14_RET_FLAG1, S_N14_RET_FLAG2, S_N14_FLAG in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(VV + 16, VV + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
   
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_f B1. try clear B1.
    destruct (u8_end14 v P (mv_pc v) eq_refl GE1) as [E0 P1].
    destruct (u8_end14 (set_pc v (u8_pc v)) P (mv_pc v) P1 GE1) as [E1 P2].
    rewrite ?E1, ?P2, ?E0, ?P1 in K1. change (0 mod 8) with 0 in K1.
     
    zstep. zstep. zstep. br_t B2. try clear B2. zstep. zstep.
    eapply K1; [lia| vat_close; exact V| eassumption| eassumption| eassumption]. }
  br_t B1. try clear B1.
  destruct (u8_at14 v P (mv_pc v) eq_refl LT1) as [E0 P1].
   
  zstep. zstep. zstep. zstep. rdbyteS P (mv_prog v) (mv_pc v) PB. zstep. zstep.
  rewrite (land7_mod8 (zbyte_at P (mv_pc v))) by lia.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: {  
    br_t B2. try clear B2.
    destruct (u8_end14 (set_pc v (u8_pc v)) P (mv_pc v + 1) P1 GE2) as [E1 P2].
    rewrite ?E1, ?P2, ?E0, ?P1 in K1.
     
    zstep. zstep.
    eapply K1; [lia| vat_close; exact V| eassumption| eassumption| eassumption]. }
   
  br_f B2. try clear B2.
  destruct (u8_at14 (set_pc v (u8_pc v)) P (mv_pc v + 1) P1 LT2) as [E1 P2].
  rewrite ?E1, ?P2, ?E0, ?P1 in K2.
   
  zstep. zstep. zstep. zstep. rdbyteS P (mv_prog v) (mv_pc v + 1) PB.
   
  do 8 zstep.
  mode5S (zbyte_at P (mv_pc v + 1)).
  replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in K2 by lia.    
  eapply K2; [lia| vat_close; exact V| eassumption| eassumption| eassumption].
Qed.

 
Lemma bv_neg8_sub : forall bs, Z_to_bv 64 (18446744073709551608 - bs) = Z_to_bv 64 (-8 - bs).
Proof.
  intros bs. rewrite <- (Z_to_bv_mod64 (18446744073709551608 - bs)), <- (Z_to_bv_mod64 (-8 - bs)). f_equal.
  replace (18446744073709551608 - bs) with ((-8 - bs) + 1 * 18446744073709551616) by lia. apply Z_mod_plus_full.
Qed.

 
Lemma n14_s1a : forall (Q : machine_state -> Prop) (SP VV bs md : Z) (fw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= bs < 8 -> 0 <= md < 5 ->
  (forall z11 : word,
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_NEW) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) z11 x12
                      x13 x14 x15 x16 x17 fw (Z_to_bv 64 (wb14 bs md)) (Z_to_bv 64 bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_NEW) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 fw x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 md) (Z_to_bv 64 bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_FLAG1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros BS MD K. unfold S_N14_RET_FLAG1, S_N14_RET_NEW, S_N14_NEW in *.
  assert (C5 : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
   
  destruct C5 as [->|[->|[->|[->| ->]]]]; cbv [wb14 Z.eqb Pos.eqb] in K.
  - zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
     
    zstep. br_t B1. try clear B1. zstep. zstep. zstep. eapply K.
  - zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
     
    zstep. br_f B1. try clear B1. zstep. zstep. br_f B2. try clear B2. zstep. zstep. zstep. zstep. zstep.
    rewrite bv_neg8_sub. eapply K.
  - zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
     
    zstep. zstep. br_t B1. try clear B1. zstep. zstep. zstep. zstep. eapply K.
  - zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
     
    zstep. zstep. br_f B1. try clear B1. zstep. zstep. br_f B2. try clear B2. zstep. zstep. zstep. zstep. eapply K.
  - zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
     
    zstep. zstep. br_f B1. try clear B1. zstep. zstep. br_t B2. try clear B2. zstep. zstep. eapply K.
Qed.

 
Lemma n14_s1b : forall (Q : machine_state -> Prop) (SP VV bs : Z) (fw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= bs < 8 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_NEW) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 VV) x11 x12
                   x13 x14 x15 x16 x17 fw (Z_to_bv 64 (wb14 bs 0)) (Z_to_bv 64 bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_NEW) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 fw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_FLAG2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros BS K. unfold S_N14_RET_FLAG2, S_N14_RET_NEW, S_N14_NEW, wb14 in *. cbn [Z.eqb] in K.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma n14_s2 : forall (Q : machine_state -> Prop) (SP VV pv pl wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= pl < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pl) (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> pl <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_I1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 pv)
                      (Z_to_bv 64 S_N14_VERSION) (Z_to_bv 64 112) x13 x14 x15 x16 x17
                      (Z_to_bv 64 pl) (Z_to_bv 64 wb) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_I1) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> pl = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_I2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 pv)
                      (Z_to_bv 64 wb) (Z_to_bv 64 S_N14_VERSION) (Z_to_bv 64 112) x14 x15 x16 x17
                      (Z_to_bv 64 pl) (Z_to_bv 64 wb) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_I2) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pl) (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_NEW) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR PLR KS K1 K2.
  unfold S_N14_RET_NEW, S_N14_RET_I1, S_N14_I1, S_N14_RET_I2, S_N14_I2, S_N14_VERSION, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [P0|PN].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep.
    destruct (Z.eq_dec pl 0) as [L0|LN].
    + subst pl. br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep. zstep. exact (K2 PN eq_refl).
    + br_f B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep. exact (K1 PN LN).
Qed.

 
Lemma n14_s3a : forall (Q : machine_state -> Prop) (SP VV rc : Z) (plw s3w s4w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 rc) (Z_to_bv 64 VV)
                   (Z_to_bv 64 S_N14_FMT) (Z_to_bv 64 15) plw (Z_to_bv 64 rc) x15 x16 x17
                   plw (Z_to_bv 64 15) s4w x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 rc) x11 x12 x13 x14 x15 x16 x17
                   plw s3w s4w x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_I1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_N14_RET_I1, S_N14_RET_NOTE, S_N14_NOTE, S_N14_FMT in *.
   
  do 10 zstep. eapply K.
Qed.

Lemma n14_s3b : forall (Q : machine_state -> Prop) (SP VV rc wb : Z) (plw s4w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 rc) (Z_to_bv 64 VV)
                   (Z_to_bv 64 S_N14_FMT) (Z_to_bv 64 wb) plw (Z_to_bv 64 rc) x15 x16 x17
                   plw (Z_to_bv 64 wb) s4w x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) x9 (Z_to_bv 64 rc) x11 x12 x13 x14 x15 x16 x17
                   plw (Z_to_bv 64 wb) s4w x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_I2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_N14_RET_I2, S_N14_RET_NOTE, S_N14_NOTE, S_N14_FMT in *.
   
  do 8 zstep. eapply K.
Qed.

 
Lemma n14_s4 : forall (Q : machine_state -> Prop) (SP VV rc wb pv : Z) (plw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rc < 2^31 ->
  (rc = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 rc) (Z_to_bv 64 VV)
                      (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17
                      plw (Z_to_bv 64 wb) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_HPUT) fc None m (seg_rom psegsS))) ->
  (rc <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_N14_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 rc) (Z_to_bv 64 VV)
                      (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                      plw (Z_to_bv 64 wb) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_N14_MSG) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VV) (Z_to_bv 64 rc) x10 x11 x12 x13 x14 x15 x16 x17
                   plw (Z_to_bv 64 wb) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K0 K1.
  unfold S_N14_RET_NOTE, S_N14_RET_HPUT, S_N14_HPUT, S_N14_RET_MSG, S_N14_MSG in *.
   
  zstep.
  destruct (Z.eq_dec rc 0) as [R0|RN].
  - subst rc. br_t B0. try clear B0.
     
    do 6 zstep. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    do 4 zstep. exact (K1 RN).
Qed.

 
Lemma n14_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_MSG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_N14_RET_MSG, S_DEPI in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma n14_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_N14_RET_HPUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_N14_RET_HPUT, S_DEPI in *.
  zstep. exact K.
Qed.

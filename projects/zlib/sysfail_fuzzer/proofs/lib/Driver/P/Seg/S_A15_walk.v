(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_A15_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xd08)).       
Definition S_A15_RET_WI : Z := (addr! (AddrPS.f_dsl_step + 0xd18)).      
Definition S_A15_W1 : Z := (addr! (AddrPS.f_dsl_step + 0xd58)).          
Definition S_A15_RET_R0 : Z := (addr! (AddrPS.f_dsl_step + 0x2344)).     
Definition S_A15_NOTE_AT : Z := (addr! (AddrPS.f_dsl_step + 0x234c)).    
Definition S_A15_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2368)).   
Definition S_A15_R2CALL : Z := (addr! (AddrPS.f_dsl_step + 0x32c0)).     
Definition S_A15_RET_R2 : Z := (addr! (AddrPS.f_dsl_step + 0x32cc)).     
Definition S_A15_HS_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x33fc)).    
Definition S_A15_HS_MISS : Z := (addr! (AddrPS.f_dsl_step + 0x340c)).    
Definition S_A15_HS_JOIN : Z := (addr! (AddrPS.f_dsl_step + 0x37ec)).    
Definition S_A15_FMT : Z := AddrPS.a_dsl_step_55.                         

Lemma S_A15_ENTRY_arm : S_A15_ENTRY = S_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Definition u8_val (v : vmc) (payload : list byte) : Z :=
  if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition u8_pc (v : vmc) : Z :=
  if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.

Lemma u8_val_range : forall v payload, 0 <= u8_val v payload < 256.
Proof. intros v payload. unfold u8_val. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

Lemma u8_pc_mono : forall v, mv_pc v <= mv_frame_end v -> mv_pc v <= u8_pc v <= mv_frame_end v.
Proof. intros v H. unfold u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.

Lemma u8_wf : forall v, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u8_pc v)).
Proof.
  intros v WF LE. pose proof (u8_pc_mono v LE). destruct WF; split; cbn; try assumption. unfold zu64 in *. lia.
Qed.

Definition u8_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma u8_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u8_pc v)) payload.
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP). pose proof (u8_pc_mono v LE).
  split; [apply u8_wf; assumption|]. cbn. repeat split; try assumption; lia.
Qed.

 
 
 


Definition wbS (n : Z) : Z := Z.land n 255 - 64.
Definition iwbS (base : Z) (mode : N) : Z :=
  if (mode =? 0)%N then base else if (mode =? 1)%N then - base
  else if (mode =? 2)%N then base + 16 else if (mode =? 3)%N then base + 32 else 0.
 
Definition wi_wbS (v : vmc) (P : list byte) : Z :=
  iwbS (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

 
Lemma le8_Z_to_bvS : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.
Lemma rw_cells_C8_loS : forall m A v, rw_cells psegsS m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegsS m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bvS in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
 
Lemma wb_lbuS : forall hnv, bv_swrap 32 (bv_unsigned (Z_to_bv 8 hnv) + -64) = wbS hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)) as B. rewrite swrap32_id by lia. lia.
Qed.
Lemma wb_lbuSm : forall hnv, bv_swrap 32 (bv_unsigned (Z_to_bv 8 hnv) mod 18446744073709551616 + -64) = wbS hnv.
Proof.
  intros hnv. rewrite <- (wb_lbuS hnv). f_equal. f_equal. apply Z.mod_small.
  pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 hnv)) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
Lemma land1S : forall b, 0 <= b -> Z.land b 1 = b mod 2.
Proof. intros b Hb. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land7S : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
 
Lemma land64_nzS : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma mod64_nzS : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2^64). destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
 
Lemma nwb64Sl : forall x, -2^31 <= x + 64 < 2^31 -> Z_to_bv 64 (bv_swrap 32 (Z.land x 18446744073709551615 + 64)) = Z_to_bv 64 (x + 64).
Proof.
  intros x Hx. f_equal. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N N.sub].
  Z.div_mod_to_equations. lia.
Qed.
Lemma nwb64Sm : forall x, -2^31 <= x + 64 < 2^31 -> Z_to_bv 64 (bv_swrap 32 (x mod 18446744073709551616 + 64)) = Z_to_bv 64 (x + 64).
Proof.
  intros x Hx. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N N.sub].
  Z.div_mod_to_equations. lia.
Qed.
 
Lemma snez_rcSm : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (mod64_nzS r R NE) as NZ. pose proof (Z.mod_pos_bound r 18446744073709551616 ltac:(lia)) as B.
  destruct (Z.ltb_spec 0 (r mod 18446744073709551616)); [reflexivity| lia].
Qed.
Lemma snez_rcSl : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (land64_nzS r R NE). pose proof (Z.land_nonneg r 18446744073709551615).
  destruct (Z.ltb_spec 0 (Z.land r 18446744073709551615)); [reflexivity| lia].
Qed.

 
 
 
Lemma s15_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A15_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_want_inf) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold S_A15_ENTRY, S_A15_RET_WI in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
 
 
Lemma s15_s1 : forall (Q : machine_state -> Prop) (SP vA pv hnv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= vA -> 0 <= pv < 2^64 ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P -> mv_prog v + mv_prog_len v <= SP ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
   
  (forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     pv = 0 -> VAT psegsS m' vA (set_pc v (u8_pc v)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) z10 z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (z9 z11 z12 z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 0 -> VAT psegsS m' vA (set_pc v (u8_pc v)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A15_RET_R0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) z9 (Z_to_bv 64 pv) z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 (wbS hnv)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_inflateReset) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 1 -> VAT psegsS m' vA (set_pc v (u8_pc v)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 (u8_pc v)) (Z_to_bv 64 (mv_frame_end v))
                      (Z_to_bv 64 (mv_pc v)) z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 (wbS hnv)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_A15_W1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_RET_WI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPV PVR V PB MI PRE PLO HN KS K0 K1.
  unfold S_A15_RET_WI, S_A15_RET_R0, S_A15_W1, S_DEPI in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: {  
    br_f B1. try clear B1.
    assert (EU0 : u8_val v P = 0) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP0 : u8_pc v = mv_pc v) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU0 in K0, K1. rewrite EP0 in KS, K0, K1. change (0 mod 2) with 0 in K0, K1.
     
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. br_f B2. try clear B2.
       
      zstep. zstep. zstep.
      eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
    - br_t B2. try clear B2.
       
      pose proof (rw_cells_C8_loS _ _ _ HN) as HN1.
      zstep. clear HN1. zstep.
      first [ rewrite wb_lbuS | rewrite wb_lbuSm | (match goal with |- ?G => idtac "S15S1_WB0_FORM" G end; fail 1) ].
      zstep. zstep.
      eapply K0; [exact PNZ| reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption. }
   
  br_t B1. try clear B1.
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (zbyte_at_range P (mv_pc v)) as BR0.
   
  zstep. zstep. zstep.
  assert (EU : u8_val v P = zbyte_at P (mv_pc v)) by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  assert (EP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  rewrite EU in K0, K1. rewrite EP in KS, K0, K1.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B2. try clear B2.
     
    zstep. zstep.
    eapply KS; [reflexivity| | exact PB| eassumption| eassumption| exact MU| exact WM].
    vat_close. eassumption.
  - br_f B2. try clear B2.
     
    zstep.
    pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep.
    pose proof (rw_cells_C8_loS _ _ _ HN) as HN1.
    zstep. clear HN1. zstep. zstep.
    first [ rewrite wb_lbuS | rewrite wb_lbuSm | (match goal with |- ?G => idtac "S15S1_WB1_FORM" G end; fail 1) ].
    rewrite <- ?ZB.
    set (bb := zbyte_at P (mv_pc v)) in *.
    rewrite ?(land1S bb) by lia.
    pose proof (Z.mod_pos_bound bb 2 ltac:(lia)) as WR.
     
    zstep.
    destruct (Z.eq_dec (bb mod 2) 0) as [W0|W1].
    + br_f B3. try clear B3.
       
      zstep. zstep. zstep.
      eapply K0; [exact PNZ| exact W0| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
    + br_t B3. try clear B3.
      assert (W1' : bb mod 2 = 1) by lia. rewrite W1'.
      eapply K1; [exact PNZ| exact W1'| | exact PB| eassumption| eassumption| exact MU| exact WM].
      vat_close. eassumption.
Qed.

 
 
 
Lemma s15_note : forall (Q : machine_state -> Prop) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 S_A15_FMT) which wb rc x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 which x10 x11 x12 x13 x14 x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_NOTE_AT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A15_RET_NOTE, S_A15_FMT, S_A15_NOTE_AT in *.
   
  do 7 zstep. exact K.
Qed.

 
Lemma s15_r0back : forall (Q : machine_state -> Prop) (wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x8 (Z_to_bv 64 S_A15_FMT) (Z_to_bv 64 0) wb rc x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 wb x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_RET_R0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A15_RET_R0 in *.
  zstep. zstep. eapply s15_note. exact K.
Qed.

 
Lemma s15_post : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_A15_RET_NOTE, S_DEPI in *.
   
  zstep.
  first [ rewrite (snez_rcSm rcz) by lia | rewrite (snez_rcSl rcz) by lia
        | (match goal with |- ?G => idtac "S15_POST_FORM" G end; fail 1) ].
   
  zstep. exact K.
Qed.



Lemma s15_r2back : forall (Q : machine_state -> Prop) (vA nwb : Z) (wb : word) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 -> -2^31 <= nwb + 64 < 2^31 -> 0 <= vA -> vA + 648 <= 2^64 ->
  (rcz <> 0 ->
   evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 wb (Z_to_bv 64 nwb) (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 S_A15_NOTE_AT) fc None m (seg_rom psegsS))) ->
  (rcz = 0 ->
   evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (nwb + 64)) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) (Z_to_bv 64 4) x14 x15 x16 x17
                    x18 wb (Z_to_bv 64 nwb) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 S_A15_HS_LOOP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 wb (Z_to_bv 64 nwb) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_RET_R2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC NWB VA0 VAB KF KO. unfold S_A15_RET_R2, S_A15_HS_LOOP, S_A15_NOTE_AT in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. br_t B0. try clear B0.
     
    do 4 zstep.
    first [ rewrite (nwb64Sm nwb NWB) | rewrite (nwb64Sl nwb NWB)
          | (match goal with |- ?G => idtac "S15_R2BACK_FORM" G end; fail 1) ].
    apply KO. reflexivity.
  - br_f_by B0 ltac:(first [ apply (mod64_nzS rcz); [lia| exact R0| exact B0]
                           | apply (land64_nzS rcz); [lia| exact R0| exact B0] ]). all: try clear B0.
     
    zstep. zstep. zstep.
    apply KF. exact R0.
Qed.

 
Lemma s15_hsjoin : forall (Q : machine_state -> Prop) (nwbw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 nwbw nwbw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_NOTE_AT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 nwbw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_HS_JOIN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A15_HS_JOIN, S_A15_NOTE_AT in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Fixpoint hset_updS (hs : list (Z * Z * Z)) (kind old newp n : Z) : option (list (Z * Z * Z)) :=
  match hs with
  | [] => None
  | (k, p, m) :: hs' => if (k =? kind) && (p =? old) then Some ((k, newp, n) :: hs')
                       else match hset_updS hs' kind old newp n with Some t => Some ((k, p, m) :: t) | None => None end
  end.
Definition hset_vmcS (v : vmc) (kind old newp n : Z) : vmc :=
  match hset_updS (mv_h v) kind old newp n with Some hs => VmCells.set_h v hs | None => v end.

Lemma hset_updS_length : forall hs kind old newp n t, hset_updS hs kind old newp n = Some t -> length t = length hs.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t H; cbn [hset_updS] in H; [discriminate|].
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. reflexivity. }
  destruct (hset_updS hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. cbn. f_equal. eapply IH. exact E.
Qed.
Lemma hset_updS_wf : forall hs kind old newp n t, Forall h_wf hs -> zu64 newp -> zu64 n -> hset_updS hs kind old newp n = Some t -> Forall h_wf t.
Proof.
  induction hs as [|[[k p] m] hs IH]; intros kind old newp n t WF Hp Hn H; cbn [hset_updS] in H; [discriminate|].
  inversion WF as [|e l We Wl]; subst.
  destruct ((k =? kind) && (p =? old))%bool. { inversion H. constructor; [| exact Wl]. cbn in We |- *. tauto. }
  destruct (hset_updS hs kind old newp n) as [t'|] eqn:E; [|discriminate]. inversion H. constructor; [exact We|]. eapply IH; [exact Wl | exact Hp | exact Hn | exact E].
Qed.
Lemma hset_wfS : forall v kind old newp n, vmc_wf v -> zu64 newp -> zu64 n -> vmc_wf (hset_vmcS v kind old newp n).
Proof.
  intros v kind old newp n WF Hp Hn. unfold hset_vmcS. destruct (hset_updS (mv_h v) kind old newp n) as [t|] eqn:E; [|exact WF].
  pose proof (hset_updS_length _ _ _ _ _ _ E) as L. pose proof (hset_updS_wf _ _ _ _ _ _ (wf_h v WF) Hp Hn E) as W.
  destruct WF; split; cbn; try assumption. rewrite L. assumption.
Qed.
Lemma hset_updS_app_none : forall pre post kind old newp n,
  hset_updS pre kind old newp n = None ->
  hset_updS (pre ++ post) kind old newp n = match hset_updS post kind old newp n with Some t => Some (pre ++ t) | None => None end.
Proof.
  induction pre as [|[[k p] m] pre IH]; intros post kind old newp n H; cbn [hset_updS app] in *.
  - destruct (hset_updS post kind old newp n); reflexivity.
  - destruct ((k =? kind) && (p =? old))%bool; [discriminate|].
    destruct (hset_updS pre kind old newp n) eqn:E; [discriminate|]. rewrite (IH post kind old newp n E).
    destruct (hset_updS post kind old newp n); reflexivity.
Qed.
Lemma hset_updS_snoc_none : forall pre e kind old newp n,
  hset_updS pre kind old newp n = None -> (let '(k, p, m) := e in (k =? kind) && (p =? old))%bool = false ->
  hset_updS (pre ++ [e]) kind old newp n = None.
Proof.
  intros pre [[k p] m] kind old newp n H He. rewrite hset_updS_app_none by exact H. cbn [hset_updS]. rewrite He. reflexivity.
Qed.

Lemma hslot_openS : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat),
  vmc_wf v -> (j < 16)%nat -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) ->
  exists pre post kj pj nj, mv_h v = pre ++ (kj, pj, nj) :: post /\ length pre = j
    /\ 0 <= kj < 2^31 /\ 0 <= pj < 2^64 /\ 0 <= nj < 2^64
    /\ rw_cells psegsS m (vA + 192) (hcells pre)
    /\ rw_cells psegsS m (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kj); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pj); C8 (Z_to_bv 64 nj)]
    /\ rw_cells psegsS m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post).
Proof.
  intros m vA v j WF Hj VH. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  destruct (nth_error (mv_h v) j) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
  destruct (nth_error_split (mv_h v) j _ NE) as (pre & post & SPLIT & LPRE).
  pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH]. inversion WH as [|e' l We Wpost]; subst e' l.
  destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
  rewrite SPLIT in VH. apply (hcells_split3 psegsS) in VH. destruct VH as (VPRE & VE & VPOST). rewrite LPRE in VE, VPOST.
  unfold hcell in VE. exists pre, post, kj, pj, nj. do 2 (split; [assumption|]). do 3 (split; [lia|]). split; [exact VPRE|]. split; [exact VE| exact VPOST].
Qed.

Lemma firstn_split_atS : forall {X} (l pre post : list X) (e : X), l = pre ++ e :: post ->
  firstn (length pre) l = pre /\ firstn (S (length pre)) l = pre ++ [e].
Proof.
  intros X l pre post e ->. split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
  - rewrite firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. reflexivity.
Qed.

Lemma hslot_close_hitS : forall (m m' : word -> option BvBase.byte) (vA : Z) (v : vmc) (j : nat) (pre post : list (Z * Z * Z)) (kind old n nj : Z),
  vmc_wf v -> mv_h v = pre ++ (kind, old, nj) :: post -> length pre = j -> hset_updS pre kind old old n = None ->
  rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells pre) ->
  rw_cells psegsS m (vA + 192 + 24 * Z.of_nat j + 24) (hcells post) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
  0 < vA -> vA + VSIZE <= 2^64 ->
  munch [(vA + 192 + 24 * Z.of_nat j + 16, vA + 192 + 24 * Z.of_nat j + 24)] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' (vA + 192 + 24 * Z.of_nat j) [C4 (Z_to_bv 64 kind); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 old); C8 (Z_to_bv 64 n)] ->
  VAT psegsS m' vA (hset_vmcS v kind old old n).
Proof.
  intros m m' vA v j pre post kind old n nj WF SPLIT LPRE NONE VLO VPRE VPOST VHI VP VB MU WM VE'. subst j. unfold VSIZE in VB.
  pose proof (wf_h_len v WF) as HL.
  assert (UPD : hset_updS (mv_h v) kind old old n = Some (pre ++ (kind, old, n) :: post)).
  { rewrite SPLIT, hset_updS_app_none by exact NONE. cbn [hset_updS]. rewrite !Z.eqb_refl. reflexivity. }
  unfold hset_vmcS. rewrite UPD.
  assert (HL' : length (pre ++ (kind, old, n) :: post) = NHANDLES) by (rewrite <- HL, SPLIT, !length_app; reflexivity).
  apply (proj2 (VAT_hsplit psegsS m' vA (VmCells.set_h v (pre ++ (kind, old, n) :: post)) HL')).
  assert (LPRE : (length pre < 16)%nat) by (unfold NHANDLES in HL; rewrite SPLIT, length_app in HL; cbn in HL; lia).
  cbn [mv_h VmCells.set_h]. split; [| split].
  - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
  - apply (proj2 (hcells_split3 psegsS _ (vA + 192) pre (kind, old, n) post)). split; [| split].
    + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM | cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia].
    + unfold hcell. exact VE'.
    + eapply rw_cells_transport; [exact VPOST | exact MU | exact WM | cbn; lia].
  - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
Qed.

Lemma hslot_close_missS : forall (m : word -> option BvBase.byte) (vA : Z) (v : vmc) (kind old n : Z),
  vmc_wf v -> hset_updS (firstn 16 (mv_h v)) kind old old n = None ->
  rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
  VAT psegsS m vA (hset_vmcS v kind old old n).
Proof.
  intros m vA v kind old n WF NONE VLO VH VHI. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
  unfold hset_vmcS. rewrite <- (firstn_all2 (n:=16) (mv_h v)) by lia. rewrite NONE.
  apply (proj2 (VAT_hsplit psegsS m vA v ltac:(exact (wf_h_len v WF)))). split; [exact VLO|]. split; [exact VH| exact VHI].
Qed.

 


 
Lemma s15_hset_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updS (firstn j (mv_h v)) 4 old old n = None ->
  rw_cells psegsS m vA (vcells_lo v) -> rw_cells psegsS m (vA + 192) (hcells (mv_h v)) -> rw_cells psegsS m (vA + 576) (vcells_hi v) ->
  mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y12 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 4 old old n) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) y11 y12 (Z_to_bv 64 4) y14 x15 x16 x17
                      (Z_to_bv 64 old) x19 x20 (Z_to_bv 64 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_A15_HS_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j))
                   (Z_to_bv 64 4) x14 x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 S_A15_HS_LOOP) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
  unfold S_A15_HS_LOOP, S_A15_HS_JOIN in *. unfold VSIZE in VB.
  pose proof (wmono_refl psegsS m) as WM.
  destruct (hslot_openS m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
  destruct (firstn_split_atS (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
  remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
  replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
  pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
   
  assert (NEXT : forall x14' : word, ((kj =? 4) && (pj =? old))%bool = false ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) (Z_to_bv 64 4) x14'
                       x15 x16 x17 (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x340c))) fc None m (seg_rom psegsS))).
  { intros x14' MISS.
    pose proof (hset_updS_snoc_none pre (kj, pj, nj) 4 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
     
    zstep. zstep. zstep.
    destruct (Nat.eq_dec j 15) as [J15|JLT].
    - br_f K9. try clear K9.
       
      zstep. zstep.
      apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_missS; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
    - br_t K9. try clear K9.
      first [ replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia
            | (match goal with |- ?G => idtac "S15_HS_PTR_FORM" G end; fail 1) ].
      first [ replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia
            | replace (16 - Z.of_nat j - 1) with (16 - Z.of_nat (S j)) by lia
            | (match goal with |- ?G => idtac "S15_HS_CNT_FORM" G end; fail 1) ].
      eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
   
  zstep. rewrite (sx32_small kj) by lia.
  zstep.
  destruct (Z.eq_dec kj 4) as [EK|NK].
  2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 4) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
  br_f K1. try clear K1.
   
  zstep. zstep.
  destruct (Z.eq_dec pj old) as [EP|NP].
  2: { br_f K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
  br_t K2. try clear K2. subst kj pj.
   
  pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
  zstep. zstep.
  destruct KEEP as (VLO & VPRE & VPOST & VHI).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM' end | idtac "noWM"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI' end | idtac "noMI"]
  end.
  apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
  subst hA. eapply (hslot_close_hitS m _ vA v j pre post 4 old n nj); try eassumption.
  all: try (unfold VSIZE; lia).
  all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
Qed.

 
Lemma s15_hset : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  (forall (y11 y12 y14 : word) (m' : word -> option BvBase.byte),
     munch [(vA + 192, vA + 576)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (hset_vmcS v 4 old old n) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) y11 y12 (Z_to_bv 64 4) y14 x15 x16 x17
                      (Z_to_bv 64 old) x19 x20 (Z_to_bv 64 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_A15_HS_JOIN) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) (Z_to_bv 64 4) x14 x15 x16 x17
                   (Z_to_bv 64 old) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 S_A15_HS_LOOP) fc None m (seg_rom psegsS)).
Proof.
  intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
  destruct (proj1 (VAT_hsplit psegsS m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
  replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
  change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
  apply (s15_hset_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
Qed.

 
 
 
 
Fixpoint checkNPS (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNPS k' f end.
Lemma checkNPS_sound : forall k f, checkNPS k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNPS] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.
Lemma k8S : forall k, 0 <= k < 8 -> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7.
Proof. intros k Hk. lia. Qed.



Ltac mod5_by_brute x Rx :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?bx = true =>
    let fb := eval pattern x in bx in
    lazymatch fb with ?Fb x => exact (checkNPS_sound 256 Fb ltac:(vm_compute; reflexivity) x Rx) end
  end.

Lemma s15_r2 : forall (Q : machine_state -> Prop) (SP vA : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= vA -> 1 <= mv_pc v ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (y12 y13 y14 : word),
     VAT psegsS m' vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A15_RET_R2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x18 (Z_to_bv 64 (wi_wbS v P)) y12 y13 y14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (wi_wbS v P)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_inflateReset2) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (mv_pc v)) (Z_to_bv 64 (mv_frame_end v))
                   (Z_to_bv 64 (mv_pc v - 1)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A15_W1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPV PC1 V PB MI PRE K.
  unfold S_A15_W1 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  assert (KK : forall (mx : word -> option byte) (z10 z11 z12 z13 z14 w20 : word), w20 = Z_to_bv 64 (wi_wbS v P) ->
    VAT psegsS mx vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegsS mx (mv_prog v) P -> mem_inv psegsS mx ->
    munch [(vA + 16, vA + 24)] m mx -> wmono psegsS m mx ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 z13 z14 x15 x16 x17
                     x18 x19 w20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_A15_R2CALL) fc None mx (seg_rom psegsS))).
  { intros mx z10 z11 z12 z13 z14 w20 -> V2 PB2 MI2 MU2 WM2. unfold S_A15_R2CALL. do 3 zstep.
    eapply (K mx); [exact V2| exact PB2| exact MI2| exact MU2| exact WM2]. }
  vat_open V.
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep. zstep.
    try replace (mv_pc v - 1 + 2) with (mv_pc v + 1) in * by lia.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
     
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    zstep. zstep. zstep.
    assert (U0 : u8_val v P = bv_unsigned b0) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB0).
    assert (UP0 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    rewrite ?(land7S (bv_unsigned b0)) by lia.
    pose proof (Z.mod_pos_bound (bv_unsigned b0) 8 ltac:(lia)) as K8.
     
    zstep.
    destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
    + br_f B2. try clear B2.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      try replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
      destruct (nth_error_in P (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
       
      zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
      zstep. zstep. zstep. zstep.
      lazymatch goal with |- context [Z_to_bv 64 (?A mod 18446744073709551616 - ?B mod 18446744073709551616)] =>
        assert (HE : A mod 18446744073709551616 - B mod 18446744073709551616 = bv_unsigned b1 mod 5)
          by (clear - RB1; generalize dependent (bv_unsigned b1); intros x Rx; mod5_by_brute x Rx);
        rewrite HE
      end.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = bv_unsigned b1).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). exact ZB1. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 2).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_lt _ _) LT2). lia. }
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 5 ltac:(lia)) as MR.
      assert (V2 : forall mx, VAT psegsS mx vA (set_pc (set_pc v (mv_pc v + 1)) (mv_pc v + 2)) ->
                     VAT psegsS mx vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))))) by (intros mx H; rewrite UP1, UP0; exact H).
      set (md := bv_unsigned b1 mod 5) in *.
      set (k := bv_unsigned b0 mod 8) in *.
      assert (EW : wi_wbS v P = iwbS (8 + k) (Z.to_N md)) by (unfold wi_wbS; rewrite U0, U1; reflexivity).
      clearbody k md.
       
      zstep. zstep.
      destruct (Z.eq_dec md 2) as [E2|N2].
      * br_t B3. try clear B3.
         
        zstep. zstep.
        eapply KK; [rewrite EW, E2; apply bv_eq; destruct (k8S k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity
                   | apply V2; vat_close; eassumption| eassumption ..].
      * br_f B3. try clear B3.
         
        zstep. zstep.
        destruct (Z.eq_dec md 1) as [E1|N1].
        -- br_t B4. try clear B4.
            
           zstep. zstep. zstep.
           eapply KK; [rewrite EW, E1; apply bv_eq; destruct (k8S k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity
                      | apply V2; vat_close; eassumption| eassumption ..].
        -- br_f B4. try clear B4.
            
           zstep.
           destruct (Z.eq_dec md 0) as [E0|N0].
           ++ br_f B5. try clear B5.
               
              zstep.
              eapply KK; [rewrite EW, E0; apply bv_eq; destruct (k8S k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity
                         | apply V2; vat_close; eassumption| eassumption ..].
           ++ br_t B5. try clear B5.
               
              do 6 zstep.
              assert (E34 : md = 3 \/ md = 4) by lia.
              eapply KK; [rewrite EW; apply bv_eq; destruct E34 as [-> | ->];
                          destruct (k8S k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity
                         | apply V2; vat_close; eassumption| eassumption ..].
    + br_t B2. try clear B2.
       
      zstep.
      assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
      { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v + 1).
      { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE2). reflexivity. }
      set (k := bv_unsigned b0 mod 8) in *.
      assert (EW : wi_wbS v P = iwbS (8 + k) 0%N) by (unfold wi_wbS; rewrite U0, U1; reflexivity).
      clearbody k.
      eapply KK; [rewrite EW; apply bv_eq; destruct (k8S k K8) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; reflexivity
                 | rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
  - br_f B1. try clear B1.
     
    zstep. zstep. zstep. br_t B2. try clear B2. zstep.
    assert (U0 : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (UP0 : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (U1 : u8_val (set_pc v (u8_pc v)) P = 0).
    { rewrite UP0. unfold u8_val. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (UP1 : u8_pc (set_pc v (u8_pc v)) = mv_pc v).
    { rewrite UP0. unfold u8_pc. vmcbn. rewrite (proj2 (Z.ltb_ge _ _) GE). reflexivity. }
    assert (EW : wi_wbS v P = 8) by (unfold wi_wbS; rewrite U0, U1; reflexivity).
    eapply KK; [rewrite EW; apply bv_eq; vm_compute; reflexivity| rewrite UP1, UP0; vat_close; eassumption| eassumption ..].
Qed.

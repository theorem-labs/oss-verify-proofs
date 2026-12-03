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

 
 
 
Definition S_A20_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xfe0)).       
Definition S_A20_RET_WI : Z := (addr! (AddrPS.f_dsl_step + 0xff0)).      
Definition S_A20_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x1030)).  
Definition S_A20_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x103c)).    
Definition S_A20_ZS : Z := (addr! (AddrPS.f_dsl_step + 0x2730)).         
Definition S_A20_RET_INF : Z := (addr! (AddrPS.f_dsl_step + 0x2768)).    
Definition S_A20_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x27a8)).   
Definition S_A20_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0x27c4)).  
Definition S_A20_RET_CNT : Z := (addr! (AddrPS.f_dsl_step + 0x27e4)).    
Definition S_A20_RET_MSG : Z := (addr! (AddrPS.f_dsl_step + 0x27f0)).    
Definition S_A20_RET_RIH : Z := (addr! (AddrPS.f_dsl_step + 0x27f8)).    
Definition S_A20_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x280c)).   
Definition S_A20_FMT_PUSH : Z := AddrPS.a_dsl_step_61.                    
Definition S_A20_STR_PUSH : Z := AddrPS.a_dsl_step_62.                    
Definition S_A20_FMT_CNT : Z := AddrPS.a_dsl_step_63.                     
Definition S_A20_FLUSHES : Z := AddrPS.d_dsl_step__flushes__62.           

Lemma S_A20_ENTRY_arm : S_A20_ENTRY = S_ARM_ENTRY 20.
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

 
 
 
Lemma land_ones64S : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.

 
Lemma clamp_qS : forall vv, 0 <= vv < 65536 ->
  Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64) 18446744073709551615) 30
  = vv / 16385.
Proof.
  intros vv VR.
  rewrite (land_ones64S (Z.shiftl vv 48)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (land_ones64S (Z.shiftr (vv * 2 ^ 48 * 4294770688) 64))
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia.
  change (2 ^ 48) with 281474976710656. change (2 ^ 64 * 2 ^ 30) with 19807040628566084398385987584.
  Z.div_mod_to_equations; lia.
Qed.

 
Lemma clamp16385S : forall vv, 0 <= vv < 65536 ->
  Z.land
    (Z.land
       (vv + - Z.lor
          (Z.land
             (Z.shiftl (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64)
                                         18446744073709551615) 30) 14)
             18446744073709551615)
          (Z.shiftr (Z.land (Z.shiftr (Z.land (Z.shiftl vv 48) 18446744073709551615 * 4294770688) 64)
                            18446744073709551615) 30))
       18446744073709551615)
    65535 = vv mod 16385.
Proof.
  intros vv VR. rewrite (clamp_qS vv VR).
  assert (C : vv / 16385 = 0 \/ vv / 16385 = 1 \/ vv / 16385 = 2 \/ vv / 16385 = 3) by (Z.div_mod_to_equations; lia).
  change 65535 with (Z.ones 16). change 18446744073709551615 with (Z.ones 64).
  destruct C as [C|[C|[C|C]]]; rewrite C;
    (lazymatch goal with |- context [Z.lor ?a ?b] =>
       let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
    rewrite !Z.land_ones by lia; try change (2 ^ 64) with 18446744073709551616; try change (2 ^ 16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

 
Lemma clamp16385M : forall vv, 0 <= vv < 65536 ->
  Z.land
    ((vv - Z.lor
             (Z.shiftl (Z.shiftr (Z.shiftr ((Z.shiftl vv 48) mod 18446744073709551616 * 4294770688) 64
                                  mod 18446744073709551616) 30) 14 mod 18446744073709551616)
             (Z.shiftr (Z.shiftr ((Z.shiftl vv 48) mod 18446744073709551616 * 4294770688) 64
                        mod 18446744073709551616) 30)) mod 18446744073709551616)
    65535 = vv mod 16385.
Proof.
  intros vv VR.
  assert (QE : Z.shiftr (Z.shiftr ((Z.shiftl vv 48) mod 18446744073709551616 * 4294770688) 64 mod 18446744073709551616) 30
               = vv / 16385).
  { rewrite Z.shiftl_mul_pow2 by lia. rewrite (Z.mod_small (vv * 2 ^ 48)) by lia.
    rewrite !Z.shiftr_div_pow2 by lia.
    rewrite (Z.mod_small (vv * 2 ^ 48 * 4294770688 / 2 ^ 64))
      by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    rewrite Z.div_div by lia.
    change (2 ^ 48) with 281474976710656. change (2 ^ 64 * 2 ^ 30) with 19807040628566084398385987584.
    Z.div_mod_to_equations; lia. }
  rewrite QE.
  assert (C : vv / 16385 = 0 \/ vv / 16385 = 1 \/ vv / 16385 = 2 \/ vv / 16385 = 3) by (Z.div_mod_to_equations; lia).
  change 65535 with (Z.ones 16).
  destruct C as [C|[C|[C|C]]]; rewrite C;
    (lazymatch goal with |- context [Z.lor ?a ?b] =>
       let r := eval cbv in (Z.lor a b) in change (Z.lor a b) with r end);
    rewrite Z.land_ones by lia; change (2 ^ 16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

 
Fixpoint checkNPS (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNPS k' f end.
Lemma checkNPS_sound : forall k f, checkNPS k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNPS] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.
Ltac mod5_by_brute x Rx :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?bx = true =>
    let fb := eval pattern x in bx in
    lazymatch fb with ?Fb x => exact (checkNPS_sound 256 Fb ltac:(vm_compute; reflexivity) x Rx) end
  end.

 
Ltac s20lit := unfold PDSL_STATICS in *;
  let w := eval vm_compute in (AddrPS.d_dsl_alloc_armed + 8 + 8) in try change (AddrPS.d_dsl_alloc_armed + 8 + 8) with w in *;
  let v := eval vm_compute in (AddrPS.d_dsl_alloc_armed + 16) in try change (AddrPS.d_dsl_alloc_armed + 16) with v in *;
  let u := eval vm_compute in (AddrPS.d_dsl_alloc_armed + 8) in try change (AddrPS.d_dsl_alloc_armed + 8) with u in *;
  let t := eval vm_compute in AddrPS.d_dsl_alloc_armed in try change AddrPS.d_dsl_alloc_armed with t in *.

 
 
 
Lemma s20_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 120 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_want_inf) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold S_A20_ENTRY, S_A20_RET_WI in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 


 
Lemma s20_s1 : forall (Q : machine_state -> Prop) (pv inp outp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 < inp < 2^64 -> 0 < outp < 2^64 ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 inp); C8 (Z_to_bv 64 outp)] ->
   
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 inp) (Z_to_bv 64 0x2000)
                      (Z_to_bv 64 2) x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_WI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR INR OUR SC KN KS. unfold S_A20_RET_WI, S_A20_RET_STAGE, S_DEPI in *.
  pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 inp)] [C8 (Z_to_bv 64 outp)]) SC) as [SCI SCO].
  change (Z.of_nat (cells_size [C8 (Z_to_bv 64 inp)])) with 8 in SCO. s20lit.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. try clear B1.
     
    zstep. exact (KN eq_refl).
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep. zstep. zstep.
    br_t B2. try clear B2.
     
    zstep. zstep.
    br_t B3. try clear B3.
     
    zstep. zstep. zstep. zstep.
    exact (KS PNZ).
Qed.

 
 
 
Lemma s20_s2 : forall (Q : machine_state -> Prop) (innw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_U16) x2 x3 x4 x5 x6 x7 x8 innw x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 innw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A20_RET_STAGE, S_A20_RET_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 


 
Lemma s20_s3 : forall (Q : machine_state -> Prop) (vA vv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= vv < 65536 ->
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> u8ro psegsS m' (mv_prog v) P -> mem_inv psegsS m' ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 (u8_val v P mod 5)) z11 z12 z13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (vv mod 16385)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_A20_ZS) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros VR V PB MI PRE K. unfold S_A20_RET_U16, S_A20_ZS in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  pose proof (u8_val_range v P) as BR.
  vat_open V.
   
  do 13 zstep.
  rewrite (clamp16385M vv VR).
   
  zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_t B1. try clear B1.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ (mv_prog v) P (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
     
    zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
    do 7 zstep.
    assert (U0 : u8_val v P = bv_unsigned b0) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); exact ZB0).
    assert (UP0 : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
      assert (HE : Z.land e 255 = bv_unsigned b0 mod 5)
        by (clear - RB0; generalize dependent (bv_unsigned b0); intros x Rx; mod5_by_brute x Rx);
      rewrite HE
    end.
    rewrite U0, UP0 in K.
     
    zstep.
    eapply K; [| eassumption ..].
    vat_close. eassumption.
  - br_f B1. try clear B1.
    assert (EU0 : u8_val v P = 0)
      by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    assert (EP0 : u8_pc v = mv_pc v)
      by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EU0 in K. rewrite EP0 in K. change (0 mod 5) with 0 in K.
     
    zstep. zstep.
    eapply K; [| exact PB| eassumption| exact MU| exact WM].
    vat_close. eassumption.
Qed.

 
Definition s20_flush (i : Z) : Z := nth (Z.to_nat i) [0; 2; 4; 5; 6] 0.

 


 
Lemma s20_s4 : forall (Q : machine_state -> Prop) (pv inp outp nin oc fl : Z) (wni wai wno wao : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> (pv + 36 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) -> pv + 36 <= 2^64 ->
  0 <= inp < 2^64 -> 0 <= outp < 2^64 -> 0 <= nin < 2^64 -> 0 <= oc < 2^64 -> 0 <= fl < 5 ->
  mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 inp); C8 (Z_to_bv 64 outp)] ->
  rw_cells psegsS m pv [C8 wni] -> rw_cells psegsS m (pv + 8) [C4 wai] ->
  rw_cells psegsS m (pv + 24) [C8 wno] -> rw_cells psegsS m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' pv [C8 (Z_to_bv 64 inp)] -> rw_cells psegsS m' (pv + 8) [C4 (Z_to_bv 64 nin)] ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 outp)] -> rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 oc)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_INF) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 nin) (Z_to_bv 64 pv)
                      (Z_to_bv 64 (s20_flush fl)) x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 (Z_to_bv 64 oc) x21 (Z_to_bv 64 (s20_flush fl))
                      (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_inflate) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 nin) (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 (Z_to_bv 64 oc) x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_ZS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVP PVI PVB SIR SOR NIR OCR FLR MI SC NI AI NO AO K.
  unfold S_A20_ZS, S_A20_RET_INF in *.
  pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 inp)] [C8 (Z_to_bv 64 outp)]) SC) as [SCI SCO].
  change (Z.of_nat (cells_size [C8 (Z_to_bv 64 inp)])) with 8 in SCO. s20lit.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  assert (C5 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
  Local Ltac fin_s4 K :=
    match type of K with context [s20_flush ?i] =>
      let v := eval vm_compute in (s20_flush i) in change (s20_flush i) with v in K end;
    eapply K; eassumption.
  destruct PVI as [PVI|PVI].
  -  
    do 9 zstep.
     
    destruct C5 as [E|[E|[E|[E|E]]]]; subst fl.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
  - do 9 zstep.
    destruct C5 as [E|[E|[E|[E|E]]]]; subst fl.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
    + do 5 zstep. fin_s4 K.
Qed.

 
 
 
Definition wbS (n : Z) : Z := Z.land n 255 - 64.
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
 
Lemma wb_add64S : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = wbS hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold wbS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. lia.
Qed.
 
Lemma zx32_S : forall ain, 0 <= ain < 2^32 -> zx32 (Z_to_bv 64 ain) = Z_to_bv 64 ain.
Proof.
  intros ain H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small ain) by lia. rewrite Z.mod_small by lia.
  reflexivity.
Qed.
 
Lemma produced_S : forall oc aout, 0 <= aout <= oc -> oc < 2^31 ->
  (bv_swrap 32 (oc - bv_unsigned (sx32 (Z_to_bv 64 aout))) mod 18446744073709551616) mod 4294967296 = oc - aout.
Proof.
  intros oc aout A O. rewrite sx32_small by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small aout) by lia. rewrite swrap32_id by lia.
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
 
Lemma rc_okS : forall rcv, -2^63 <= rcv < 2^63 ->
  Z.lxor (Z.b2z (Z.land rcv 18446744073709551615 <? 2)) 1 = (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace (rcv mod 2 ^ 64 <? 2) with false.
  - replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (rcv =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1). reflexivity.
  - symmetry. apply Z.ltb_ge. Z.div_mod_to_equations. lia.
Qed.
 
Lemma rc_okM : forall rcv, -2^63 <= rcv < 2^63 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1).
Proof.
  intros rcv R.
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace (rcv mod 18446744073709551616 <? 2) with false.
  - replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    replace (rcv =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1). reflexivity.
  - symmetry. apply Z.ltb_ge. Z.div_mod_to_equations. lia.
Qed.

 


 
Lemma s20_s5 : forall (Q : machine_state -> Prop) (SP pv hnv nin oc ain aout flv : Z) (rc : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 36 <= 2^64 -> 0 <= SP -> SP + 120 <= 2^64 ->
  0 <= aout <= oc -> oc < 2^31 -> 0 <= ain < 2^32 -> 0 <= nin < 2^64 -> 0 <= flv < 2^64 ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] ->
  rw_cells psegsS m (pv + 8) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsS m (pv + 32) [C4 (Z_to_bv 64 aout)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 nin)
                   x8 (Z_to_bv 64 S_A20_FMT_PUSH) (Z_to_bv 64 (wbS hnv)) (Z_to_bv 64 flv)
                   (Z_to_bv 64 nin) (Z_to_bv 64 oc) rc (Z_to_bv 64 ain)
                   (Z_to_bv 64 pv) rc (Z_to_bv 64 oc) (Z_to_bv 64 (oc - aout)) (Z_to_bv 64 flv) x23
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 nin) rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 (Z_to_bv 64 oc) x21 (Z_to_bv 64 flv) x23 x24 x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_INF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PV0 PVB SP0 SPB AOR OCR AIR NIR FLR HN AI AO K.
  unfold S_A20_RET_INF, S_A20_RET_NOTE, S_A20_FMT_PUSH in *.
   
  zstep. zstep. zstep.
   
  pose proof (rw_cells_C8_loS _ _ _ HN) as HN1. zstep. clear HN1.
   
  do 12 zstep.
  rewrite (zx32_S ain) by lia. rewrite (produced_S oc aout) by lia. rewrite wb_add64S.
  exact K.
Qed.

 
Lemma s20_s6 : forall (Q : machine_state -> Prop) (outp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= outp < 2^64 ->
  rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 outp)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_REPORT) x2 x3 x4 x5 x6 x7 x8 x9 x8
                   (Z_to_bv 64 S_A20_STR_PUSH) x19 (Z_to_bv 64 outp) x21 x15 x16 x17
                   x18 x19 x20 x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SOR CO K. unfold S_A20_RET_NOTE, S_A20_RET_REPORT, S_A20_STR_PUSH in *. s20lit.
   
  do 7 zstep.
  exact K.
Qed.

 
Lemma s20_s7 : forall (Q : machine_state -> Prop) (pv dt : Z) (wti wto wad : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 104 <= 2^64 -> -2^31 <= dt < 2^31 ->
  rw_cells psegsS m (pv + 16) [C8 wti] -> rw_cells psegsS m (pv + 40) [C8 wto] ->
  rw_cells psegsS m (pv + 88) [C4 (Z_to_bv 64 dt)] -> rw_cells psegsS m (pv + 96) [C8 wad] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_CNT) x2 x3 x4 x5 x6 x7 x8 x9 x8
                   (Z_to_bv 64 S_A20_FMT_CNT) wti wto wad (Z_to_bv 64 dt) x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PV0 PVB DTR TI TO DT AD K. unfold S_A20_RET_REPORT, S_A20_RET_CNT, S_A20_FMT_CNT in *.
   
  do 8 zstep.
  rewrite (sx32_small dt) by lia.
  exact K.
Qed.

 
Lemma s20_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x18
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_note_msg) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_CNT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A20_RET_CNT, S_A20_RET_MSG in *.
   
  zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma s20_s9 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_RIH) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_report_ihdr) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_MSG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_A20_RET_MSG, S_A20_RET_RIH in *.
   
  zstep. zstep.
  exact K.
Qed.

 
Lemma s20_s10 : forall (Q : machine_state -> Prop) (outp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= outp < 2^64 ->
  rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 outp)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_A20_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 x9 x8
                   (Z_to_bv 64 1) (Z_to_bv 64 outp) x21 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrPS.f_keep) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 (Z_to_bv 64 PDSL_STATICS) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_RIH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SOR CO K. unfold S_A20_RET_RIH, S_A20_RET_KEEP in *. s20lit.
   
  do 5 zstep.
  exact K.
Qed.



Lemma s20_s11 : forall (Q : machine_state -> Prop) (pv rcv : Z) (wni wai wno wao : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 36 <= 2^64 -> -2^63 <= rcv < 2^63 -> mem_inv psegsS m ->
  rw_cells psegsS m pv [C8 wni] -> rw_cells psegsS m (pv + 8) [C4 wai] ->
  rw_cells psegsS m (pv + 24) [C8 wno] -> rw_cells psegsS m (pv + 32) [C4 wao] ->
  (forall (m' : word -> option byte) (z10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1)) z10
                      x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x20 x21 x22 x23 x24 x25 x26 x27
                      x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_A20_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PV0 PVB RCR MI NI AI NO AO K. unfold S_A20_RET_KEEP, S_DEPI in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 7 zstep.
  rewrite (rc_okM rcv) by lia.
  eapply K; eassumption.
Qed.

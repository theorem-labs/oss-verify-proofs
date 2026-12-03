(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Exec Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU15_ENTRY    : Z := (addr! (AddrUS.f_dsl_step + 0xfdc)).     
Definition SU15_RET_WI   : Z := (addr! (AddrUS.f_dsl_step + 0xfec)).     
Definition SU15_RET_U8A  : Z := (addr! (AddrUS.f_dsl_step + 0xff8)).     
Definition SU15_RET_R0   : Z := (addr! (AddrUS.f_dsl_step + 0x101c)).    
Definition SU15_R2       : Z := (addr! (AddrUS.f_dsl_step + 0x2604)).    
Definition SU15_RET_U8B  : Z := (addr! (AddrUS.f_dsl_step + 0x260c)).    
Definition SU15_RET_U8C  : Z := (addr! (AddrUS.f_dsl_step + 0x2618)).    
Definition SU15_R2CALL   : Z := (addr! (AddrUS.f_dsl_step + 0x2f08)).    
Definition SU15_RET_R2   : Z := (addr! (AddrUS.f_dsl_step + 0x2f14)).    
Definition SU15_RET_HS   : Z := (addr! (AddrUS.f_dsl_step + 0x2f34)).    
Definition SU15_NOTE_AT  : Z := (addr! (AddrUS.f_dsl_step + 0x2f3c)).    
Definition SU15_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2f58)).    
Definition SU15_FMT : Z := AddrUS.a_dsl_step_83.                          

Lemma SU15_ENTRY_arm : SU15_ENTRY = SU_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma le8_Z_to_bvSU : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- Step.store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Mem.Z_to_le_bytes_mod 8 v 64). lia.
Qed.
Lemma rw_cells_C8_loSU : forall m A v, rw_cells psegsUS m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegsUS m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bvSU in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
 
Definition wbSU (n : Z) : Z := Z.land n 255 - 64.
Lemma wb_lbu64SU : forall hnv, Z_to_bv 64 (bv_unsigned (Z_to_bv 8 hnv) + -64) = Z_to_bv 64 (wbSU hnv).
Proof.
  intros hnv. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold wbSU. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma wb_lbu64SUm : forall hnv, Z_to_bv 64 (bv_unsigned (Z_to_bv 8 hnv) mod 18446744073709551616 + -64) = Z_to_bv 64 (wbSU hnv).
Proof.
  intros hnv. rewrite <- wb_lbu64SU. f_equal. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 hnv)) as R.
  unfold bv_modulus in R. cbn in R. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma land1_mod2SU : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land7_mod8SU : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Definition nwbSU (b0 b1 : Z) : Z :=
  let base := 8 + b0 mod 8 in
  let md := b1 mod 5 in
  if md =? 0 then base else if md =? 1 then - base else if md =? 2 then base + 16 else if md =? 3 then base + 32 else 0.
Lemma nwbSU_m0 : forall b0 b1, b1 mod 5 = 0 -> nwbSU b0 b1 = b0 mod 8 + 8.
Proof. intros b0 b1 H. unfold nwbSU. rewrite H. cbn. lia. Qed.
Lemma nwbSU_m1 : forall b0 b1, b1 mod 5 = 1 -> nwbSU b0 b1 = - (b0 mod 8 + 8).
Proof. intros b0 b1 H. unfold nwbSU. rewrite H. cbn. lia. Qed.
Lemma nwbSU_m2 : forall b0 b1, b1 mod 5 = 2 -> nwbSU b0 b1 = b0 mod 8 + 24.
Proof. intros b0 b1 H. unfold nwbSU. rewrite H. cbn. lia. Qed.
Lemma nwbSU_m3 : forall b0 b1, b1 mod 5 = 3 -> nwbSU b0 b1 = b0 mod 8 + 40.
Proof. intros b0 b1 H. unfold nwbSU. rewrite H. cbn. lia. Qed.
Lemma nwbSU_m4 : forall b0 b1, b1 mod 5 = 4 -> nwbSU b0 b1 = 0.
Proof. intros b0 b1 H. unfold nwbSU. rewrite H. cbn. reflexivity. Qed.

 
Lemma lts1_smallSU : forall md, 0 <= md < 5 -> bv_lts (Z_to_bv 64 1) (Z_to_bv 64 md) = (1 <? md).
Proof.
  intros md H. rewrite bv_lts_lxor, !unsigned_lit by lia.
  assert (C : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

 
Fixpoint checkNSU (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNSU k' f end.
Lemma checkNSU_sound : forall k f, checkNSU k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNSU] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.
Ltac mod5_by_bruteSU x Rx :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?bx = true =>
    let fb := eval pattern x in bx in
    lazymatch fb with ?Fb x => exact (checkNSU_sound 256 Fb ltac:(vm_compute; reflexivity) x Rx) end
  end.

Lemma mod64_nzSU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2^64). destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma land64_nzSU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma snez_rcSUm : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (mod64_nzSU r R NE). pose proof (Z.mod_pos_bound r 18446744073709551616 ltac:(lia)).
  destruct (Z.ltb_spec 0 (r mod 18446744073709551616)); [reflexivity| lia].
Qed.
Lemma snez_rcSUl : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (land64_nzSU r R NE). pose proof (Z.land_nonneg r 18446744073709551615).
  destruct (Z.ltb_spec 0 (Z.land r 18446744073709551615)); [reflexivity| lia].
Qed.

 
 
 
Lemma su15_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 136 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_want_inf) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold SU15_ENTRY, SU15_RET_WI in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 


 
Lemma su15_s1 : forall (Q : machine_state -> Prop) (SP vA pv hnv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 136 <= vA -> 0 <= pv < 2^64 ->
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) P -> mem_inv psegsUS m -> u8_pre vA v P ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
   
  (forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     pv = 0 -> VAT psegsUS m' vA (set_pc v (u8_pc v)) -> u8ro psegsUS m' (mv_prog v) P -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) z10 z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 0 -> VAT psegsUS m' vA (set_pc v (u8_pc v)) -> u8ro psegsUS m' (mv_prog v) P -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_R0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 0) (Z_to_bv 64 pv) z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 (wbSU hnv)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_inflateReset) fc None m' (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 1 -> VAT psegsUS m' vA (set_pc v (u8_pc v)) -> u8ro psegsUS m' (mv_prog v) P -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) z10 z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 (wbSU hnv)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU15_R2) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPV PVR V PB MI PRE HN KS K0 K1.
  unfold SU15_RET_WI, SU15_RET_U8A, SU15_RET_R0, SU15_R2, SU_DEPI in *.
   
  zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec vA v P m F fc); [exact V| exact PB| exact MI| exact PRE]. }
  intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & PB').
  rewrite ret_pc_even by lia.
  assert (HN' : rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 hnv)]).
  { eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; split; [lia| exact I]]. }
  pose proof (u8_val_range v P) as BR.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. try clear B1.
     
    zstep. zstep. zstep.
    eapply KS; [reflexivity| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
  - br_t B1. try clear B1.
     
    pose proof (rw_cells_C8_loSU _ _ _ HN') as HN1.
    zstep. clear HN1. zstep. zstep.
    first [ rewrite wb_lbu64SU | rewrite wb_lbu64SUm | (match goal with |- ?G => idtac "SU15S1_WB_FORM" G end; fail 1) ].
    rewrite ?(land1_mod2SU (u8_val v P)) by lia.
    pose proof (Z.mod_pos_bound (u8_val v P) 2 ltac:(lia)) as WR.
     
    zstep.
    destruct (Z.eq_dec (u8_val v P mod 2) 0) as [W0|W0].
    + br_t B2. try clear B2.
       
      zstep. zstep. rewrite W0.
      eapply K0; [exact PNZ| exact W0| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
    + br_f B2. try clear B2.
      assert (W1 : u8_val v P mod 2 = 1) by lia. rewrite W1.
       
      zstep.
      eapply K1; [exact PNZ| exact W1| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
Qed.

 


 
Lemma su15_r2 : forall (Q : machine_state -> Prop) (SP vA pv : Z) (wb : word) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 136 <= vA ->
  VAT psegsUS m vA v -> u8ro psegsUS m (mv_prog v) P -> mem_inv psegsUS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z12 z13 : word),
     VAT psegsUS m' vA (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegsUS m' (mv_prog v) P -> mem_inv psegsUS m' ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_R2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 pv)
                      (Z_to_bv 64 (nwbSU (u8_val v P) (u8_val (set_pc v (u8_pc v)) P))) z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) wb (Z_to_bv 64 (nwbSU (u8_val v P) (u8_val (set_pc v (u8_pc v)) P))) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_inflateReset2) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) wb x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_R2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPV V PB MI PRE K.
  unfold SU15_R2, SU15_RET_R2 in *.
   
  zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec vA v P m F fc); [exact V| exact PB| exact MI| exact PRE]. }
  intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite ret_pc_even by lia.
  pose proof (u8_val_range v P) as BR0.
  set (b0 := u8_val v P) in *.
   
  zstep. rewrite ?(land7_mod8SU b0) by lia. zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec vA (set_pc v (u8_pc v)) P m1 F fc); [exact V1| exact PB1| exact MI1| exact (u8_pre_next _ _ _ PRE)]. }
  intros ms2 (y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite ret_pc_even by lia.
  pose proof (u8_val_range (set_pc v (u8_pc v)) P) as BR1.
  set (b1 := u8_val (set_pc v (u8_pc v)) P) in *.
  assert (MU : munch [(vA + 16, vA + 24)] m m2).
  { intros x Hx. rewrite (MU2 x Hx). apply MU1. exact Hx. }
  pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM.
   
  do 8 zstep.
  lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    assert (HE : Z.land e 255 = b1 mod 5)
      by (clear - BR1; generalize dependent b1; intros x Rx; mod5_by_bruteSU x Rx);
    rewrite HE
  end.
  pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as MR. pose proof (Z.mod_pos_bound b0 8 ltac:(lia)) as BR8.
  set (md := b1 mod 5) in *.
  assert (KK : forall (w11 w12 w20 : word), w20 = Z_to_bv 64 (nwbSU b0 b1) ->
    evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 1)
                     (Z_to_bv 64 md) w11 w12 y13' x14 x15 x16 x17 (Z_to_bv 64 pv) wb w20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU15_R2CALL) fc None m2 (seg_rom psegsUS))).
  { intros w11 w12 w20 ->. unfold SU15_R2CALL. zstep. zstep. zstep.
    eapply (K m2); [exact V2| exact PB2| exact MI2| exact MU| exact WM]. }
  unfold SU15_RET_U8C in KK.
   
  zstep. zstep.
  rewrite (lts1_smallSU md) by lia.
  destruct (Z_lt_dec 1 md) as [GT|LE].
  - br_t B1. try clear B1.
     
    zstep. zstep.
    destruct (Z.eq_dec md 2) as [E2|N2].
    + br_t B2. try clear B2.
       
      zstep.
      eapply KK. rewrite (nwbSU_m2 b0 b1 E2). f_equal; lia.
    + br_f B2. try clear B2.
       
      zstep. zstep.
      destruct (Z.eq_dec md 3) as [E3|N3].
      * br_f B3. try clear B3.
         
        zstep. zstep.
        eapply KK. rewrite (nwbSU_m3 b0 b1 E3). f_equal; lia.
      * br_t B3. try clear B3.
         
        zstep. zstep.
        assert (E4 : md = 4) by lia.
        eapply KK. rewrite (nwbSU_m4 b0 b1 E4). reflexivity.
  - br_f B1. try clear B1.
     
    zstep. zstep.
    destruct (Z.eq_dec md 0) as [E0|N0].
    + br_t B2. try clear B2.
      eapply KK. rewrite (nwbSU_m0 b0 b1 E0). f_equal; lia.
    + br_f B2. try clear B2.
      assert (E1 : md = 1) by lia.
       
      zstep. zstep. br_f B3. try clear B3. zstep. zstep.
      eapply KK. rewrite (nwbSU_m1 b0 b1 E1). f_equal; lia.
Qed.

 
 
 
Lemma su15_note : forall (Q : machine_state -> Prop) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 SU15_FMT) which wb rc x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 which x10 x11 x12 x13 x14 x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_NOTE_AT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU15_RET_NOTE, SU15_FMT, SU15_NOTE_AT in *.
   
  do 7 zstep. exact K.
Qed.

 
Lemma su15_r0back : forall (Q : machine_state -> Prop) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 SU15_FMT) which wb rc x15 x16 x17
                   x18 wb x20 rc x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 which rc x11 x12 x13 x14 x15 x16 x17
                   x18 wb x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_RET_R0) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU15_RET_R0 in *.
  zstep. zstep. eapply su15_note. exact K.
Qed.



Lemma su15_r2back : forall (Q : machine_state -> Prop) (nwb : Z) (which wb pvw : word) (rcz : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  (rcz <> 0 ->
   evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 SU15_FMT) which wb (Z_to_bv 64 rcz) x15 x16 x17
                    pvw wb (Z_to_bv 64 nwb) (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> forall (w14 : word), w14 = Z_to_bv 64 (nwb + 64) ->
   evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_HS) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 4) pvw pvw w14 x15 x16 x17
                    pvw wb (Z_to_bv 64 nwb) (Z_to_bv 64 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrUS.f_dsl_hset) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 which (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   pvw wb (Z_to_bv 64 nwb) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_RET_R2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC KF KO. unfold SU15_RET_R2, SU15_RET_HS in *.
   
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. br_f B0. try clear B0.
     
    do 6 zstep.
    eapply KO; [reflexivity|].
    reflexivity.
  - br_t_by B0 ltac:(first [ apply (mod64_nzSU rcz); [lia| exact R0| exact B0]
                           | apply (land64_nzSU rcz); [lia| exact R0| exact B0] ]). all: try clear B0.
    eapply su15_note. apply KF. exact R0.
Qed.

 
Lemma su15_hsback : forall (Q : machine_state -> Prop) (which nwbw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 which x8 (Z_to_bv 64 SU15_FMT) which nwbw (Z_to_bv 64 0) x15 x16 x17
                   x18 nwbw nwbw (Z_to_bv 64 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 which x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 nwbw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_RET_HS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU15_RET_HS in *.
  zstep. zstep. eapply su15_note. exact K.
Qed.

 
Lemma su15_post : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU15_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU15_RET_NOTE, SU_DEPI in *.
   
  zstep.
  first [ rewrite (snez_rcSUm rcz) by lia | rewrite (snez_rcSUl rcz) by lia
        | (match goal with |- ?G => idtac "SU15_POST_FORM" G end; fail 1) ].
   
  zstep. exact K.
Qed.

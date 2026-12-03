(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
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

Definition S4_ENTRY_W : Z := (addr! (AddrPS.f_dsl_step + 0x994)).      
Definition S4_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x9a4)).
Definition S4_CH5 : Z := (addr! (AddrPS.f_dsl_step + 0x21b4)).
Definition S4_PB : Z := (addr! (AddrPS.f_dsl_step + 0x21f0)).
Definition S4_S1 : Z := (addr! (AddrPS.f_dsl_step + 0x21f8)).
Definition S4_HS_LOOP : Z := (addr! (AddrPS.f_dsl_step + 0x2228)).
Definition S4_HS_NEXT : Z := (addr! (AddrPS.f_dsl_step + 0x2238)).
Definition S4_BODY_W : Z := (addr! (AddrPS.f_dsl_step + 0x2d34)).
Definition S4_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).      
Definition S4_WANT_DEF : Z := AddrPS.f_want_def.
Definition S4_STATICS_W : Z := AddrPS.d_sc_out + 956.

Local Ltac rdbyteS4 payload prog pc PB :=
  let bb := fresh "bb" in let NB := fresh "NB" in let ZB := fresh "ZB" in let RD := fresh "RD" in
  destruct (nth_error_in payload pc ltac:(lia) ltac:(lia)) as (bb & NB & ZB);
  pose proof (u8ro_read psegsS _ prog payload pc bb (wa (prog + pc)) PB NB ltac:(lia) eq_refl) as RD;
  pose proof (zbyte_at_range payload pc);
  zstep; cbn beta; rewrite <- ZB; clear RD NB ZB bb.

Lemma set_pc_same4 : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v. reflexivity. Qed.

 
Definition ch11e (x : Z) : Z :=
  Z.add (Z.land (Z.modulo (bv_swrap 32 (Z.sub x (Z.modulo (Z.mul (Z.shiftr (Z.modulo (Z.add (Z.shiftr (Z.modulo (Z.shiftl
    (Z.modulo (bv_swrap 32 (Z.sub x (Z.shiftr (Z.mul x 117) 8))) 18446744073709551616) 56) 18446744073709551616) 57)
    (Z.shiftr (Z.mul x 117) 8)) 18446744073709551616) 3) 11) 18446744073709551616))) 18446744073709551616) 255) (-1).

Lemma ch11e_all : forallb (fun i => Z.eqb (ch11e (Z.of_nat i)) (Z.of_nat i mod 11 - 1)) (seq 0 256) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ch11e_ok : forall x, 0 <= x < 256 -> ch11e x = x mod 11 - 1.
Proof.
  intros x X. pose proof (proj1 (forallb_forall _ _) ch11e_all (Z.to_nat x)) as H. cbv beta in H.
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq, H. apply in_seq. lia.
Qed.

 
Lemma byte_all : forall (g : Z -> bool), forallb (fun i => g (Z.of_nat i)) (seq 0 256) = true -> forall x, 0 <= x < 256 -> g x = true.
Proof.
  intros g H x X. pose proof (proj1 (forallb_forall _ _) H (Z.to_nat x)) as H1. cbv beta in H1.
  rewrite Z2Nat.id in H1 by lia. apply H1, in_seq. lia.
Qed.

 
Local Ltac byte_val x X E R :=
  let t := eval pattern x in (Z.eqb E R) in
  lazymatch t with
  | ?g x => let H := fresh "BV" in
            pose proof (byte_all g ltac:(vm_compute; reflexivity) x X) as H; cbv beta in H; apply Z.eqb_eq in H
  end.

 
Lemma s4_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 w0] ->
  (forall m', munch [(SP + 112, SP + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 112)) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S4_WANT_DEF) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S4_ENTRY_W) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold S4_ENTRY_W, S4_WANT_DEF, S4_RET_WD in *.
  pose proof (munch_refl [(SP + 112, SP + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 112) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.



Lemma s4_ch11 : forall (Q : machine_state -> Prop) (vA pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P -> 0 <= pv < 2^64 ->
  (forall (m' : word -> option byte) (z10 z13 z14 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (u8_pc v)) z13 z14
                           x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 (u8_val v P mod 11 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S4_CH5) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S4_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE PVR K. unfold S4_RET_WD, S4_CH5 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  destruct (Z.lt_ge_cases (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  - assert (UV : u8_val v P = zbyte_at P (mv_pc v))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    pose proof (zbyte_at_range P (mv_pc v)) as ZR.
    rewrite UV, <- (ch11e_ok _ ZR) in K. rewrite UP in K.
    vat_open V.
     
    zstep. zstep. zstep. zstep. br_t B1. try clear B1.
     
    zstep. zstep. zstep. zstep. rdbyteS4 P (mv_prog v) (mv_pc v) PB.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
  - assert (UV : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    rewrite UV, UP, set_pc_same4 in K. change (0 mod 11 - 1) with (-1) in K.
    pose proof V as V0.
    vat_open V.
     
    zstep. zstep. zstep. zstep. br_f B1. try clear B1.
    zstep. zstep.
    eapply K; [exact V0| exact MI| exact MU| exact WM].
Qed.



Lemma s4_ch5 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) P -> mem_inv psegsS m -> u8_pre vA v P ->
  (forall (m' : word -> option byte) (z10 z11 z12 : word),
     VAT psegsS m' vA (set_pc v (u8_pc v)) -> mem_inv psegsS m' -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 z10 z11 z12 x13 x14
                           x15 x16 x17 x18 x19 (Z_to_bv 64 (u8_val v P mod 5)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S4_PB) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 x10 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) x13 x14
                        x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S4_CH5) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold S4_CH5, S4_PB in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
  unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  destruct (Z.lt_ge_cases (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  - assert (UV : u8_val v P = zbyte_at P (mv_pc v))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt (mv_pc v) (mv_frame_end v)) LT1); reflexivity).
    pose proof (zbyte_at_range P (mv_pc v)) as ZR.
    rewrite UV, UP in K.
    vat_open V.
     
    zstep. br_f B1. try clear B1.
     
    zstep. zstep. zstep. zstep. rdbyteS4 P (mv_prog v) (mv_pc v) PB.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ?E 255)] =>
      byte_val (zbyte_at P (mv_pc v)) ZR (Z.land E 255) (zbyte_at P (mv_pc v) mod 5) end.
    rewrite BV.
    eapply K; [unfold set_pc; vat_close; exact V| exact MI| exact MU| exact WM].
  - assert (UV : u8_val v P = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge (mv_pc v) (mv_frame_end v)) GE1); reflexivity).
    rewrite UV, UP, set_pc_same4 in K. change (0 mod 5) with 0 in K.
    pose proof V as V0.
    vat_open V.
     
    zstep. br_t B1. try clear B1.
    zstep.
    eapply K; [exact V0| exact MI| exact MU| exact WM].
Qed.

 
Lemma s4_pb : forall (Q : machine_state -> Prop) (SP : Z) (w64 w228 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 64) [C4 w64] -> rw_cells psegsS m (SP + 228) [C4 w228] ->
  (forall m', munch [(SP + 64, SP + 68); (SP + 228, SP + 232)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 64) [C4 (Z_to_bv 64 0)] -> rw_cells psegsS m' (SP + 228) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S4_S1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S4_PB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI C64 C228 K. unfold S4_PB, S4_S1 in *.
  pose proof (munch_refl [(SP + 64, SP + 68); (SP + 228, SP + 232)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 64) _ |- _ => rename H into C64' end | idtac "noC64"];
    first [lazymatch goal with H : rw_cells psegsS mx (SP + 228) _ |- _ => rename H into C228' end | idtac "noC228"];
    first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact C64'| exact C228'].
Qed.



Lemma s4_s1 : forall (Q : machine_state -> Prop) (SP VA pv scv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> SP mod 8 = 0 -> 0 <= VA -> VA + 208 < 2^64 -> 0 <= pv < 2^64 -> 0 <= scv < 2^64 ->
  0 <= hnv < 2^64 ->
  mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegsS m AddrPS.d_sc_out [C8 (Z_to_bv 64 scv)] ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S4_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> scv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 2) (Z_to_bv 64 scv) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 S4_STATICS_W) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S4_EXIT) fc None m (seg_rom psegsS))) ->
  (pv <> 0 -> scv <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 2) (Z_to_bv 64 scv)
                       (Z_to_bv 64 (VA + 208)) (Z_to_bv 64 (Z.lor hnv 256)) (Z_to_bv 64 16) (Z_to_bv 64 3) x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 S4_STATICS_W) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S4_HS_LOOP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S4_S1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP8 VA0 VAB PVR SCR HR MI HN SO K0 K1 K2.
  unfold S4_S1, S4_EXIT, S4_HS_LOOP, S4_STATICS_W in *.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec scv 0) as [SZ|SNZ].
    + subst scv. br_f B1. try clear B1.   zstep. exact (K1 PNZ eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep.
      exact (K2 PNZ SNZ).
Qed.

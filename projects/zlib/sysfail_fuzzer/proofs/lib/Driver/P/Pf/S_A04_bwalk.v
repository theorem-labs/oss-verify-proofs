(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A10_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S4_BODYw : Z := (addr! (AddrPS.f_dsl_step + 0x2d34)).       
Definition S4_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x2d48)).     
Definition S4_RET_PARAMS : Z := (addr! (AddrPS.f_dsl_step + 0x2d88)).  
Definition S4_RET_PEND : Z := (addr! (AddrPS.f_dsl_step + 0x2d9c)).    
Definition S4_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2dc0)).    
Definition S4_MSG : Z := (addr! (AddrPS.f_dsl_step + 0x2de4)).         
Definition S4_RET_MSG : Z := (addr! (AddrPS.f_dsl_step + 0x2df0)).     
Definition S4_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).        
Definition S4_FMT_PARAMS : Z := AddrPS.a_dsl_step_75.                   
Definition S4_STR_OUT : Z := AddrPS.a_dsl_step_69.                      

 
Lemma sx32_small4 : forall v, 0 <= v < 2^31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^31) with 2147483648 in Hv.
  rewrite (Z.mod_small v 18446744073709551616) by lia. rewrite (Z.mod_small (v + 2147483648) 4294967296) by lia. lia.
Qed.

 
Lemma mod16385_mach4 : forall u, 0 <= u < 2^16 ->
  Z.land
    (Z.land
       (u + - Z.lor
             (Z.land ((Z.land ((Z.land (u ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30) ≪ 14)
                18446744073709551615)
             (Z.land ((Z.land (u ≪ 48) 18446744073709551615 * 4294770688) ≫ 64) 18446744073709551615 ≫ 30))
       18446744073709551615)
    65535 = u mod 16385.
Proof.
  intros u U. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. exact (S_A10_walk.mod16385_okS u U).
Qed.

 
 
 
Lemma b_s0 : forall (Q : machine_state -> Prop) (SP V pv scv : Z) (w0 w8 w24 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> 0 <= scv < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m pv [C8 w0] -> rw_cells psegsS m (pv + 8) [C4 w8] -> rw_cells psegsS m (pv + 24) [C8 w24] ->
  (forall (m' : word -> option byte),
     munch [(pv, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 scv)] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V)
                           x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 scv)
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_BODYw) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB SCR MI C0 C8' C24 K. unfold S4_BODYw, S4_RET_U16 in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 32)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 5 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegsS mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24].
Qed.

 
 
 
Lemma b_s1 : forall (Q : machine_state -> Prop) (SP V pv u : Z) (w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 2^16 -> 0 < pv -> pv + 40 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte),
     munch [(pv + 32, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 (u mod 16385))] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_PARAMS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x19 x20
                           x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 (Z_to_bv 64 (u mod 16385))
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_deflateParams) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 u)
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR P0 PB MI C32 K. unfold S4_RET_U16, S4_RET_PARAMS in *.
  pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 11 zstep.
  rewrite (mod16385_mach4 u UR).
   
  do 5 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D32].
Qed.

 
 
 
Lemma b_s2 : forall (Q : machine_state -> Prop) (SP V pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw (Z_to_bv 64 pv)
                        (Z_to_bv 64 (SP + 64)) (Z_to_bv 64 (SP + 228)) x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_deflatePending) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 rcw
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_RET_PARAMS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S4_RET_PARAMS, S4_RET_PEND in *.
   
  do 5 zstep. exact K.
Qed.

 


 
Lemma b_s3 : forall (Q : machine_state -> Prop) (SP V pv pend bits : Z) (rcw lvw stw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 64) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsS m (SP + 228) [C4 (Z_to_bv 64 bits)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw
                        (Z_to_bv 64 V) (Z_to_bv 64 S4_FMT_PARAMS) lvw stw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits)) x17
                        (Z_to_bv 64 pv) lvw stw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw x10
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) lvw stw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_RET_PEND) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI FP FB K. unfold S4_RET_PEND, S4_RET_NOTE, S4_FMT_PARAMS in *.
   
  do 9 zstep. exact K.
Qed.

 


 
Lemma b_s4 : forall (Q : machine_state -> Prop) (SP V pv cap ao scv : Z) (rcw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= ao <= cap -> cap < 2^31 -> 0 <= scv < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegsS m AddrPS.d_sc_out [C8 (Z_to_bv 64 scv)] ->
  (cap <= ao -> forall (y10 : word),
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw y10
                           x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 (AddrPS.d_sc_out + 956)) (Z_to_bv 64 cap)
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S4_MSG) fc None m (seg_rom psegsS))) ->
  (ao < cap ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S4_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw
                           (Z_to_bv 64 V) (Z_to_bv 64 S4_STR_OUT) rcw (Z_to_bv 64 scv) (Z_to_bv 64 (cap - ao)) x15 x16 x17
                           (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 (AddrPS.d_sc_out + 956)) (Z_to_bv 64 cap)
                           x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) rcw x10
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 (Z_to_bv 64 (AddrPS.d_sc_out + 956)) (Z_to_bv 64 cap)
                        x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros AOR CB SCR MI C32 SO KS KR. unfold S4_RET_NOTE, S4_MSG, S4_STR_OUT in *.
   
  zstep.
  rewrite (sx32_small4 ao) by lia.
   
  zstep.
  destruct (Z.leb_spec cap ao) as [GE|LT].
  - br_t B. try clear B. eapply KS; exact GE.
  - br_f B. try clear B.
     
    do 7 zstep.
    replace (bv_swrap 32 (cap - ao)) with (cap - ao).
    + exact (KR LT).
    + unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
      change (Z.div 4294967296 2) with 2147483648. change (2^31) with 2147483648 in CB.
      rewrite Z.mod_small by lia. lia.
Qed.

 
 
 
Lemma b_s5 : forall (Q : machine_state -> Prop) (SP V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S4_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 pv)
                        x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_note_msg) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_MSG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S4_MSG, S4_RET_MSG in *.
   
  do 3 zstep. exact K.
Qed.

 
 
 
Lemma b_s6 : forall (Q : machine_state -> Prop) (SP V pv rcz : Z) (w24 w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (pv + 24) [C8 w24] -> rw_cells psegsS m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte),
     munch [(pv + 24, pv + 36)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10
                           x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S4_EXIT) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) x10
                        x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S4_RET_MSG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB RCR MI C24 C32 K. unfold S4_RET_MSG, S4_EXIT in *.
  pose proof (munch_refl [(pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 4 zstep.
  match goal with |- context [Z.b2z (0 <? ?t)] => replace (Z.b2z (0 <? t)) with (if rcz =? 0 then 0 else 1) end.
  2: { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616.
       destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
       assert (POS : 0 < rcz mod 18446744073709551616).
       { destruct (Z.lt_ge_cases rcz 0).
         - rewrite <- (Z.mod_add rcz 1 18446744073709551616) by lia. rewrite Z.mod_small by lia. lia.
         - rewrite Z.mod_small by lia. lia. }
       destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia]. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegsS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D24| exact D32].
Qed.

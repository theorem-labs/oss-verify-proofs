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

Definition SU4_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xb04)).
Definition SU4_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0xb14)).
Definition SU4_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0xb20)).
Definition SU4_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0xb2c)).
Definition SU4_NN : Z := (addr! (AddrUS.f_dsl_step + 0xb40)).
Definition SU4_SO : Z := (addr! (AddrUS.f_dsl_step + 0xb54)).
Definition SU4_RET_HSET : Z := (addr! (AddrUS.f_dsl_step + 0xb70)).
Definition SU4_RET_B : Z := (addr! (AddrUS.f_dsl_step + 0xbf0)).
Definition SU4_RET_PAR : Z := (addr! (AddrUS.f_dsl_step + 0xc0c)).
Definition SU4_RET_PEND : Z := (addr! (AddrUS.f_dsl_step + 0xc20)).
Definition SU4_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0xc44)).
Definition SU4_MSG : Z := (addr! (AddrUS.f_dsl_step + 0xc68)).
Definition SU4_RET_MSG : Z := (addr! (AddrUS.f_dsl_step + 0xc74)).
Definition SU4_WANT_DEF : Z := AddrUS.f_want_def.
Definition SU4_U8 : Z := AddrUS.f_dsl_u8.
Definition SU4_HSET : Z := AddrUS.f_dsl_hset.
Definition SU4_BOUNDED : Z := AddrUS.f_dsl_bounded.
Definition SU4_PARAMS : Z := AddrUS.f_deflateParams.
Definition SU4_PENDING : Z := AddrUS.f_deflatePending.
Definition SU4_NOTE : Z := AddrUS.f_dsl_note.
Definition SU4_REPORT : Z := AddrUS.f_dsl_report.
Definition SU4_NMSG : Z := AddrUS.f_note_msg.
Definition SU4_FMT : Z := AddrUS.a_dsl_step_22.      
Definition SU4_RFMT : Z := AddrUS.a_dsl_step_23.     
Definition SU4_SCOUT : Z := AddrUS.d_sc_out.          

Lemma su4_entry_arm : SU4_ENTRY = SU_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su4_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_WANT_DEF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU4_ENTRY, SU4_WANT_DEF, SU4_RET_WD in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma su4_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU4_RET_WD, SU4_RET_U8A, SU4_U8 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su4_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU4_RET_U8A, SU4_RET_U8B, SU4_U8 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su4_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (j80 j244 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> 0 <= pv < 2^64 ->
  rw_cells psegsUS m (SP + 80) [C4 j80] -> rw_cells psegsUS m (SP + 244) [C4 j244] ->
  (forall m', munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     (pv = 0 ->
        evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS)))
     /\ (pv <> 0 ->
        evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 SU4_NN) fc None m' (seg_rom psegsUS)))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI PVR C80 C244 K. unfold SU4_RET_U8B, SU4_NN, SU_DEPI in *.
  pose proof (munch_refl [(SP + 80, SP + 84); (SP + 244, SP + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 80) _ |- _ => rename H into D80 end | idtac "no80"];
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 244) _ |- _ => rename H into D244 end | idtac "no244"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  destruct (K _ MU1 WM1 MI1 D80 D244) as [K0 K1].
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. exact (K1 PNZ).
Qed.

 
Lemma su4_s4 : forall (Q : machine_state -> Prop) (so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> 0 <= so < 2^64 -> rw_cells psegsUS m SU4_SCOUT [C8 (Z_to_bv 64 so)] ->
  (so = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 so) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x10 x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (so <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 so) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x10 x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_SO) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_NN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI SOR SOC K0 K1. unfold SU4_NN, SU4_SO, SU4_SCOUT, SU_DEPI in *.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec so 0) as [SZ|SNZ].
  - subst so. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. exact (K1 SNZ).
Qed.

 
Lemma su4_s5 : forall (Q : machine_state -> Prop) (SP hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> 0 <= hnv < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 3) x18 x18
                    (Z_to_bv 64 (Z.lor hnv 256)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_HSET) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_SO) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI HNR HN K. unfold SU4_SO, SU4_RET_HSET, SU4_HSET in *.
   
  do 7 zstep.
  exact K.
Qed.

 
Lemma byte_eq_check4 : forall (f g : Z -> Z),
  forallb (fun i => Z.eqb (f (Z.of_nat i)) (g (Z.of_nat i))) (seq 0 256) = true -> forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b Hb. rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.



Lemma su4_s6 : forall (Q : machine_state -> Prop) (pv b0 b1 so : Z) (j0 j8 j24 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= so < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m pv [C8 j0] -> rw_cells psegsUS m (pv + 8) [C4 j8] -> rw_cells psegsUS m (pv + 24) [C8 j24] ->
  rw_cells psegsUS m SU4_SCOUT [C8 (Z_to_bv 64 so)] -> (pv + 40 <= SU4_SCOUT \/ SU4_SCOUT + 8 <= pv) ->
  (forall m', munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegsUS m' (pv + 24) [C8 (Z_to_bv 64 so)] -> rw_cells psegsUS m' SU4_SCOUT [C8 (Z_to_bv 64 so)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_B) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 16384) (Z_to_bv 64 (b1 mod 5)) x13 x14 x15
                       x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 b0) (Z_to_bv 64 (b1 mod 5)) (Z_to_bv 64 (b0 mod 11 - 1))
                       (Z_to_bv 64 (SU4_SCOUT - 1832)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_BOUNDED) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 b0) (Z_to_bv 64 b1) x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_HSET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB P8 B0 B1 SOR MI C0 C8 C24 CSO APT K.
  unfold SU4_RET_HSET, SU4_RET_B, SU4_BOUNDED, SU4_SCOUT in *.
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. rewrite (land7_mod8 pv) by lia. br_t BB. try clear BB.
   
  do 15 zstep.
  do 14 zstep.
  lazymatch goal with |- context [Z_to_bv 64 (Z.land (bv_swrap 32 ?E mod 18446744073709551616) 255 + -1)] =>
    let f := lazymatch eval pattern b0 in E with ?f b0 => f end in
    pose proof (byte_eq_check4 (fun x => Z.land (bv_swrap 32 (f x) mod 18446744073709551616) 255 + -1) (fun x => x mod 11 - 1)
                  ltac:(vm_compute; reflexivity) b0 B0) as HL;
    cbv beta in HL; rewrite HL; clear HL
  end.
  lazymatch goal with |- context [Z_to_bv 64 (Z.land (bv_swrap 32 ?E mod 18446744073709551616) 255)] =>
    let f := lazymatch eval pattern b1 in E with ?f b1 => f end in
    pose proof (byte_eq_check4 (fun x => Z.land (bv_swrap 32 (f x) mod 18446744073709551616) 255) (fun x => x mod 5)
                  ltac:(vm_compute; reflexivity) b1 B1) as HS;
    pose proof (byte_eq_check4 (fun x => bv_swrap 32 (f x)) (fun x => x mod 5) ltac:(vm_compute; reflexivity) b1 B1) as HS2;
    cbv beta in HS, HS2; rewrite HS, HS2; clear HS HS2
  end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx pv _ |- _ => rename H into D0 end | idtac "no0"];
    first [lazymatch goal with H : rw_cells psegsUS mx (pv + 8) _ |- _ => rename H into D8 end | idtac "no8"];
    first [lazymatch goal with H : rw_cells psegsUS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "no24"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| eassumption].
Qed.

Lemma sw32_add0_4 : forall z, 0 <= z < 2^31 -> bv_swrap 32 (z + 0) = z.
Proof.
  intros z Hz. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma su4_s7 : forall (Q : machine_state -> Prop) (pv oc : Z) (j32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= oc <= 16384 -> mem_inv psegsUS m -> rw_cells psegsUS m (pv + 32) [C4 j32] ->
  (forall m', munch [(pv + 32, pv + 36)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (pv + 32) [C4 (Z_to_bv 64 oc)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_PAR) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x21 x20 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 oc) x20 x21 x22 (Z_to_bv 64 oc) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_PARAMS) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 oc) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB P8 OC MI C32 K. unfold SU4_RET_B, SU4_RET_PAR, SU4_PARAMS in *.
  pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  do 7 zstep.
  rewrite (sw32_add0_4 oc) by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "no32"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D32].
Qed.

 
Lemma su4_s8 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 x18 (Z_to_bv 64 (SP + 80)) (Z_to_bv 64 (SP + 244))
                    x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_PENDING) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_PAR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU4_RET_PAR, SU4_RET_PEND, SU4_PENDING in *.
   
  do 5 zstep. exact K.
Qed.

 
Lemma su4_s9 : forall (Q : machine_state -> Prop) (SP pend bits : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsUS m (SP + 244) [C4 (Z_to_bv 64 bits)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU4_FMT) x21 x20 x9
                    (sx32 (Z_to_bv 64 pend)) (Z_to_bv 64 bits) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_PEND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI PR BR C80 C244 K. unfold SU4_RET_PEND, SU4_RET_NOTE, SU4_NOTE, SU4_FMT in *.
   
  do 9 zstep.
  rewrite (sx32_small bits) by lia.
  exact K.
Qed.

Lemma bv_ltu_lit4 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

 
Lemma su4_s10 : forall (Q : machine_state -> Prop) (pv ao oc so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= ao <= 16384 -> 0 <= oc <= 16384 -> mem_inv psegsUS m ->
  0 <= so < 2^64 -> rw_cells psegsUS m (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegsUS m SU4_SCOUT [C8 (Z_to_bv 64 so)] ->
  (oc <= ao ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 oc) x20 x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) (Z_to_bv 64 oc) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_MSG) fc None m (seg_rom psegsUS))) ->
  (ao < oc ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU4_RFMT) x9 (Z_to_bv 64 so) (Z_to_bv 64 (oc - ao))
                       x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 oc) x20 x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) (Z_to_bv 64 oc)
                       x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU4_REPORT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 oc) x20 x21 (Z_to_bv 64 (SU4_SCOUT - 1832)) (Z_to_bv 64 oc) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB P8 AO OC MI SOR C32 CSO K0 K1.
  unfold SU4_RET_NOTE, SU4_MSG, SU4_REPORT, SU4_RFMT, SU4_SCOUT in *.
   
  do 2 zstep.
  rewrite (sx32_small ao) by lia. rewrite (bv_ltu_lit4 ao oc) by lia.
  destruct (Z.ltb_spec ao oc) as [LT|GE].
  - cbn [negb].
     
    do 7 zstep.
    try rewrite (unsigned_lit ao) by lia.
    replace (bv_swrap 32 (oc - ao)) with (oc - ao)
      by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
          change (4294967296 `div` 2) with 2147483648; rewrite Z.mod_small by lia; lia).
    exact (K1 LT).
  - cbn [negb]. exact (K0 GE).
Qed.

 
Lemma su4_s11 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU4_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x18 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_NMSG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU4_MSG, SU4_RET_MSG, SU4_NMSG in *.
   
  do 3 zstep. exact K.
Qed.

Lemma snez_rc4 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  replace (0 <? rcz mod 18446744073709551616) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. clear - R NZ. Z.div_mod_to_equations. lia.
Qed.

 
Lemma su4_s12 : forall (Q : machine_state -> Prop) (pv rcz : Z) (j24 j32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> -2^31 <= rcz < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (pv + 24) [C8 j24] -> rw_cells psegsUS m (pv + 32) [C4 j32] ->
  (forall m', munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU4_RET_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB P8 RC MI C24 C32 K. unfold SU4_RET_MSG, SU_DEPI in *.
  pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  do 5 zstep.
  rewrite (snez_rc4 rcz RC).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (pv + 24) _ |- _ => rename H into D24 end | idtac "no24"];
    first [lazymatch goal with H : rw_cells psegsUS mx (pv + 32) _ |- _ => rename H into D32 end | idtac "no32"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact D24| exact D32].
Qed.

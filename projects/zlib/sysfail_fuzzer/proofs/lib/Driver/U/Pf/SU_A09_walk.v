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

Definition SU9_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xd50)).
Definition SU9_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0xd60)).
Definition SU9_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0xd6c)).
Definition SU9_RET_U16 : Z := (addr! (AddrUS.f_dsl_step + 0xd78)).
Definition SU9_RET_PEND : Z := (addr! (AddrUS.f_dsl_step + 0xda0)).
Definition SU9_RET_RESET : Z := (addr! (AddrUS.f_dsl_step + 0xdbc)).
Definition SU9_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0xde0)).        
Definition SU9_RET_PRIME : Z := (addr! (AddrUS.f_dsl_step + 0xe18)).
Definition SU9_RET_PEND2 : Z := (addr! (AddrUS.f_dsl_step + 0xe2c)).
Definition SU9_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0xe50)).
Definition SU9_WANT_DEF : Z := AddrUS.f_want_def.
Definition SU9_U8 : Z := AddrUS.f_dsl_u8.
Definition SU9_U16 : Z := AddrUS.f_dsl_u16.
Definition SU9_PENDING : Z := AddrUS.f_deflatePending.
Definition SU9_RESET : Z := AddrUS.f_deflateReset.
Definition SU9_HSET : Z := AddrUS.f_dsl_hset.
Definition SU9_PRIME : Z := AddrUS.f_deflatePrime.
Definition SU9_NOTE : Z := AddrUS.f_dsl_note.
Definition SU9_FMT : Z := AddrUS.a_dsl_step_25.    

Lemma su9_entry_arm : SU9_ENTRY = SU_ARM_ENTRY 9.
Proof. vm_compute. reflexivity. Qed.

 
Lemma bit8_byte1P9 : forall h, 0 <= h ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr h 8))) 1 = (if Z.land h 256 =? 0 then 0 else 1).
Proof.
  intros h Hh. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite (Z.mod_mod_divide (Z.shiftr h 8) 256 2) by (exists 128; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. rewrite <- (Z.testbit_spec' h 8) by lia.
  destruct (Z.testbit h 8) eqn:T; cbn [Z.b2z].
  - replace (Z.land h 256 =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros E.
    assert (X : Z.testbit (Z.land h 256) 8 = true) by (rewrite Z.land_spec, T; reflexivity). rewrite E in X. discriminate X.
  - replace (Z.land h 256 =? 0) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. change 256 with (2^8). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 8 n) as [<-|NE]; [rewrite T; reflexivity| apply andb_false_r].
Qed.

 
Lemma sx32_eqb0P9 : forall p, 0 <= p < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0) = bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0).
Proof.
  intros p Hp. destruct (Z.eq_dec p 0) as [->|NZ]; [rewrite (sx32_small 0) by lia; reflexivity|].
  assert (F1 : bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false).
  { destruct (bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  rewrite F1. clear F1. destruct (bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
  unfold sx32 in E. rewrite (unsigned_lit 0) in E by lia. rewrite !Z_to_bv_unsigned in E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in E. change (2 ^ Z.of_N 32) with 4294967296 in E.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in E. change (Z.div 4294967296 2) with 2147483648 in E.
  Z.div_mod_to_equations. lia.
Qed.

Lemma land_m257U9 : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

 
Lemma lbu1_le8U9 : forall h, 0 <= h < 2^64 ->
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (le8 (Z_to_bv 64 h))))))) = bv_unsigned (Z_to_bv 8 (Z.shiftr h 8)).
Proof.
  intros h Hh. unfold le8, word_to_le_bytes. rewrite (unsigned_lit h) by lia.
  cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr h 8))) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.
Lemma bit8_byte1U9 : forall h, 0 <= h < 2^64 ->
  Z.land (bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (le8 (Z_to_bv 64 h)))))))) 1
  = (if Z.land h 256 =? 0 then 0 else 1).
Proof. intros h Hh. rewrite (lbu1_le8U9 h Hh). apply bit8_byte1P9. lia. Qed.

 
Lemma mod18_u9 : forall b0, 0 <= b0 < 256 ->
  Z.land (bv_swrap 32 (b0 - (Z.shiftr ((Z.land b0 255 * 57) mod 18446744073709551616) 10 * 18) mod 18446744073709551616)
            mod 18446744073709551616) 255 = b0 mod 18.
Proof.
  intros b0 H.
  pose proof (byte_cases (fun b => Z.land (bv_swrap 32 (b - (Z.shiftr ((Z.land b 255 * 57) mod 18446744073709551616) 10 * 18)
                                                         mod 18446744073709551616) mod 18446744073709551616) 255 =? b mod 18)
                ltac:(vm_compute; reflexivity) b0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

 
Lemma snez_rcU9 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616) by (clear - R NE; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.

 
Lemma su9_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_WANT_DEF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU9_ENTRY, SU9_WANT_DEF, SU9_RET_WD in *.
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

 
Lemma su9_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_WD) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold SU9_RET_WD, SU9_RET_U8, SU9_U8 in *. zstep. zstep. zstep. exact K. Qed.

 
Lemma su9_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_U16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_U8) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold SU9_RET_U8, SU9_RET_U16, SU9_U16 in *. zstep. zstep. zstep. exact K. Qed.



Lemma su9_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C4 j1] -> rw_cells psegsUS m (SP + 244) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  (forall m', pv <> 0 -> munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2)
                       (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 80)) (Z_to_bv 64 (SP + 244)) x13 x14 x15 x16 x17
                       x10 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_PENDING) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_U16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR MI F1 F2 KS KC. unfold SU9_RET_U16, SU9_RET_PEND, SU9_PENDING, SU_DEPI in *.
  pose proof (munch_refl [(SP + 80, SP + 84); (SP + 244, SP + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.



Lemma su9_s4 : forall (Q : machine_state -> Prop) (SP pv hnv pend : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
  rw_cells psegsUS m (SP + 128) [CB 8 (le8 (Z_to_bv 64 hnv))] -> rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 pend)] ->
  let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
  (need = true ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_RESET) fc None m (seg_rom psegsUS))) ->
  (need = false -> forall y10 : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_JOIN) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_PEND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB HNR PDR C128 C80 need KR KJ. unfold SU9_RET_PEND, SU9_RET_RESET, SU9_RESET, SU9_JOIN in *.
   
  zstep. zstep. zstep.
  rewrite (bit8_byte1U9 hnv) by lia.
  destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
  - br_f B0. try clear B0.
     
    zstep. zstep. rewrite ?(sx32_eqb0P9 pend) by lia.
    destruct (Z.eq_dec pend 0) as [P0|P1].
    + subst pend. br_t B1. try clear B1.
      eapply KJ. unfold need. rewrite ?U0. reflexivity.
    + br_f B1. try clear B1. zstep. zstep.
      eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
  - br_t B0. try clear B0.
    zstep. zstep.
    eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
Qed.



Lemma su9_s5 : forall (Q : machine_state -> Prop) (SP pv rcv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= rcv < 2^64 -> 0 <= hnv < 2^64 -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  (1 <= rcv ->
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (rcv = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_JOIN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                       x8 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.land hnv (-257)))
                       x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_HSET) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_RESET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RR HR C128 K1 K0. unfold SU9_RET_RESET, SU_DEPI, SU9_JOIN, SU9_HSET in *.
   
  zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
  - subst rcv. br_t Br. try clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257U9 hnv HR). apply K0. reflexivity.
  - br_f Br. try clear Br.   zstep. apply K1. lia.
Qed.



Lemma su9_s6 : forall (Q : machine_state -> Prop) (SP pv b0 : Z) (vw w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= b0 < 256 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C4 w1] -> rw_cells psegsUS m (SP + 244) [C4 w2] ->
  (forall m', munch [(SP + 80, SP + 84); (SP + 244, SP + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C4 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (SP + 244) [C4 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_PRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b0 mod 18))
                       (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18)) vw x13 x14 x15 x16 x17
                       vw (Z_to_bv 64 pv) (Z_to_bv 64 b0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU9_PRIME) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    vw (Z_to_bv 64 pv) (Z_to_bv 64 b0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 B0R MI F1 F2 K. unfold SU9_JOIN, SU9_RET_PRIME, SU9_PRIME in *.
  pose proof (munch_refl [(SP + 80, SP + 84); (SP + 244, SP + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  do 7 zstep.
  do 7 zstep.
  rewrite (mod18_u9 b0 B0R).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 80) _ |- _ => rename H into P1 end | idtac "noP1"];
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 244) _ |- _ => rename H into P2 end | idtac "noP2"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  exact (K _ MU1 WM1 MI1 P1 P2).
Qed.

 
Lemma su9_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_PEND2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv)
                    (Z_to_bv 64 (SP + 80)) (Z_to_bv 64 (SP + 244)) x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) rcw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_PENDING) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_PRIME) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU9_RET_PRIME, SU9_RET_PEND2, SU9_PENDING in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.



Lemma su9_s8 : forall (Q : machine_state -> Prop) (SP pend pbits : Z) (bw vw rcw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 pend)] -> rw_cells psegsUS m (SP + 244) [C4 (Z_to_bv 64 pbits)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU9_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw
                    x8 (Z_to_bv 64 SU9_FMT) bw vw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) x17
                    vw x19 rcw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw x10 x11 x12 x13 x14 x15 x16 x17
                    vw x19 rcw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_PEND2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB PR BR FP FB K. unfold SU9_RET_PEND2, SU9_RET_NOTE, SU9_NOTE, SU9_FMT in *.
   
  do 9 zstep. exact K.
Qed.

 
Lemma su9_s9 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU9_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_DEPI, SU9_RET_NOTE in *.
  zstep. zstep.
  rewrite (snez_rcU9 rcz RC).
  zstep. exact K.
Qed.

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

Definition SU8_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1848)).
Definition SU8_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0x1858)).
Definition SU8_RET_RESET : Z := (addr! (AddrUS.f_dsl_step + 0x188c)).
Definition SU8_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0x18b4)).       
Definition SU8_RET_HSET : Z := (addr! (AddrUS.f_dsl_step + 0x18b0)).   
Definition SU8_RET_ZA1 : Z := (addr! (AddrUS.f_dsl_step + 0x18c0)).    
Definition SU8_RET_FL1 : Z := (addr! (AddrUS.f_dsl_step + 0x18d4)).    
Definition SU8_RET_U32 : Z := (addr! (AddrUS.f_dsl_step + 0x18ec)).    
Definition SU8_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0x18f8)).    
Definition SU8_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0x1904)).    
Definition SU8_RET_FL2 : Z := (addr! (AddrUS.f_dsl_step + 0x1910)).    
Definition SU8_RET_FL3 : Z := (addr! (AddrUS.f_dsl_step + 0x191c)).    
Definition SU8_RET_TAKE : Z := (addr! (AddrUS.f_dsl_step + 0x1934)).   
Definition SU8_RET_ZA2 : Z := (addr! (AddrUS.f_dsl_step + 0x1950)).    
Definition SU8_EXDONE : Z := (addr! (AddrUS.f_dsl_step + 0x196c)).     
Definition SU8_NAME : Z := (addr! (AddrUS.f_dsl_step + 0x1978)).       
Definition SU8_RET_FL4 : Z := (addr! (AddrUS.f_dsl_step + 0x1980)).    
Definition SU8_RET_CS1 : Z := (addr! (AddrUS.f_dsl_step + 0x1990)).    
Definition SU8_COMM : Z := (addr! (AddrUS.f_dsl_step + 0x1994)).       
Definition SU8_RET_FL5 : Z := (addr! (AddrUS.f_dsl_step + 0x199c)).    
Definition SU8_RET_CS2 : Z := (addr! (AddrUS.f_dsl_step + 0x19ac)).    
Definition SU8_SETH : Z := (addr! (AddrUS.f_dsl_step + 0x19b0)).       
Definition SU8_RET_SETH : Z := (addr! (AddrUS.f_dsl_step + 0x19bc)).   
Definition SU8_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x19f8)).   
Definition SU8_CSTR : Z := AddrUS.f_dsl_cstr.
Definition SU8_SETHDR : Z := AddrUS.f_deflateSetHeader.
Definition SU8_NOTE : Z := AddrUS.f_dsl_note.
Definition SU8_FMT : Z := AddrUS.a_dsl_step_41.    
Definition SU8_TAKE : Z := AddrUS.f_dsl_take.
Definition SU8_MEMCPY : Z := AddrUS.f_memcpy.
Definition SU8_WANT_DEF : Z := AddrUS.f_want_def.
Definition SU8_RESET : Z := AddrUS.f_deflateReset.
Definition SU8_HSET : Z := AddrUS.f_dsl_hset.
Definition SU8_ZALLOC : Z := AddrUS.f_dsl_zalloc.
Definition SU8_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU8_U32 : Z := AddrUS.f_dsl_u32.
Definition SU8_U8 : Z := AddrUS.f_dsl_u8.

Lemma su8_entry_arm : SU8_ENTRY = SU_ARM_ENTRY 8.
Proof. vm_compute. reflexivity. Qed.

 
Lemma land_lt_pow2U8 : forall a c k, 0 <= a -> 0 <= c < 2^k -> 0 <= k -> 0 <= Z.land a c < 2^k.
Proof.
  intros a c k Ha Hc Hk. split; [apply Z.land_nonneg; lia|].
  assert (E : c = Z.land c (Z.ones k)) by (rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite E, Z.land_assoc, Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

 
Lemma su8_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_WANT_DEF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU8_ENTRY, SU8_WANT_DEF, SU8_RET_WD in *.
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



Lemma su8_s1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= hnv < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> (Z.land hnv 256 = 0 \/ Z.land hnv 240 < 80) -> forall y10 y11 : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) y10 y11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 0) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_JOIN) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> Z.land hnv 256 <> 0 -> 80 <= Z.land hnv 240 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv)
                       (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 0) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_RESET) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB PVR HNR C128 KS KJ KR. unfold SU8_RET_WD, SU8_RET_RESET, SU8_RESET, SU8_JOIN, SU_DEPI in *.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep.
    pose proof (land_lt_pow2U8 hnv 256 9 ltac:(lia) ltac:(lia) ltac:(lia)) as L256.
    destruct (Z.eq_dec (Z.land hnv 256) 0) as [U0|U1].
    + br_t B1. try clear B1. exact (KJ PNZ (or_introl U0) _ _).
    + br_f B1. try clear B1.
       
      zstep. zstep. zstep.
      pose proof (land_lt_pow2U8 hnv 240 8 ltac:(lia) ltac:(lia) ltac:(lia)) as L240.
      destruct (Z_lt_le_dec (Z.land hnv 240) 80) as [W1|W2].
      * br_t B2. try clear B2. exact (KJ PNZ (or_intror W1) _ _).
      * br_f B2. try clear B2.
         
        zstep. zstep. exact (KR PNZ U1 W2).
Qed.

 
Lemma land_m257U8 : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

 
Lemma c8_cb8U8 : forall m A (w : word), rw_cells psegsUS m A [C8 w] -> rw_cells psegsUS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.



Lemma lbu0_le8U8 : forall h, 0 <= h < 2^64 ->
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (Z_to_bv 64 h))))))) = h mod 256.
Proof.
  intros h Hh. unfold le8, word_to_le_bytes. rewrite (unsigned_lit h) by lia.
  cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  assert (R : 0 <= bv_unsigned (Z_to_bv 8 h) < 18446744073709551616).
  { pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 h)) as R. unfold bv_modulus in R. cbn in R. lia. }
  rewrite (Z.mod_small _ _ R).
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. reflexivity.
Qed.

 
Lemma snez_wU8 : forall w : word, Z.b2z (0 <? bv_unsigned w) = if bv_unsigned w =? 0 then 0 else 1.
Proof.
  intros w. pose proof (bv_unsigned_in_range 64 w) as R.
  destruct (Z.eqb_spec (bv_unsigned w) 0) as [E|NE].
  - rewrite E. reflexivity.
  - destruct (Z.ltb_spec 0 (bv_unsigned w)); [reflexivity| lia].
Qed.

 
Lemma snez_rcU8 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616) by (clear - R NE; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.



Lemma su8_s2 : forall (Q : machine_state -> Prop) (SP pv rcv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= rcv < 2^64 -> 0 <= hnv < 2^64 -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  (1 <= rcv ->
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (rcv = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                       x8 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.land hnv (-257)))
                       x15 x16 x17 x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_HSET) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_RESET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RR HR C128 K1 K0. unfold SU8_RET_RESET, SU_DEPI, SU8_RET_HSET, SU8_HSET in *.
   
  zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
  - subst rcv. br_t Br. try clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257U8 hnv HR). apply K0. reflexivity.
  - br_f Br. try clear Br.   zstep. apply K1. lia.
Qed.

 
Lemma su8_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 1) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_JOIN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_HSET) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold SU8_RET_HSET, SU8_JOIN in *. zstep. exact K. Qed.

 
Lemma su8_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_ZA1) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_ZALLOC) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_JOIN) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold SU8_JOIN, SU8_RET_ZA1, SU8_ZALLOC in *. zstep. zstep. zstep. exact K. Qed.



Lemma su8_s5 : forall (Q : machine_state -> Prop) (hb0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 < 2^64 ->
  (hb0 = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hb0) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (hb0 <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_FL1) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_FLAG) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hb0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_ZA1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros HR K0 K1. unfold SU8_RET_ZA1, SU_DEPI, SU8_RET_FL1, SU8_FLAG in *.
   
  zstep. destruct (Z.eq_dec hb0 0) as [H0|H1].
  - subst hb0. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 H1).
Qed.



Lemma su8_s6 : forall (Q : machine_state -> Prop) (hb0 : Z) (j0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m hb0 [C4 j0] ->
  (forall m', munch [(hb0, hb0 + 4)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' hb0 [C4 x10] -> forall y11 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x8 y11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_U32) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_FL1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C0 K. unfold SU8_RET_FL1, SU8_RET_U32, SU8_U32 in *.
  pose proof (munch_refl [(hb0, hb0 + 4)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  rewrite (land7_mod8 hb0) by lia.
  br_t B0. try clear B0.
   
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

 
Lemma su8_s7 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 8) [C8 j1] ->
  (forall m', munch [(hb0 + 8, hb0 + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 8) [C8 x10] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_U8) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_U32) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_U32, SU8_RET_U8A, SU8_U8 in *.
  pose proof (munch_refl [(hb0 + 8, hb0 + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s8 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 20) [C4 j1] ->
  (forall m', munch [(hb0 + 20, hb0 + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 20) [C4 x10] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_U8) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_U8A, SU8_RET_U8B, SU8_U8 in *.
  pose proof (munch_refl [(hb0 + 20, hb0 + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s9 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 16) [C4 j1] ->
  (forall m', munch [(hb0 + 16, hb0 + 20)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 16) [C4 x10] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_FL2) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_FLAG) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_U8B, SU8_RET_FL2, SU8_FLAG in *.
  pose proof (munch_refl [(hb0 + 16, hb0 + 20)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s10 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 68) [C4 j1] ->
  (forall m', munch [(hb0 + 68, hb0 + 72)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 68) [C4 x10] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_FL3) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_FLAG) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_FL2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_FL2, SU8_RET_FL3, SU8_FLAG in *.
  pose proof (munch_refl [(hb0 + 68, hb0 + 72)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.



Lemma su8_s11 : forall (Q : machine_state -> Prop) (SP fe : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= fe < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C8 j1] ->
  (fe = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_NAME) fc None m (seg_rom psegsUS))) ->
  (fe <> 0 -> forall m', munch [(SP + 80, SP + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 80) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_TAKE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 256)
                       (Z_to_bv 64 (SP + 80)) x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_TAKE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_FL3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 FER MI C1 K0 K1. unfold SU8_RET_FL3, SU8_NAME, SU8_RET_TAKE, SU8_TAKE in *.
   
  zstep. destruct (Z.eq_dec fe 0) as [E0|E1].
  - subst fe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    pose proof (munch_refl [(SP + 80, SP + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. eapply K1; [exact E1| eassumption ..].
Qed.



Lemma su8_s12 : forall (Q : machine_state -> Prop) (SP n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= n < 2^64 -> rw_cells psegsUS m (SP + 80) [C8 (Z_to_bv 64 n)] ->
  (65536 < n -> forall y11 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x10 y11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_NAME) fc None m (seg_rom psegsUS))) ->
  (n <= 65536 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_ZA2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 (Z_to_bv 64 n)
                       x12 x13 x14 x15 x16 x17 x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_ZALLOC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_TAKE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB NR C80 KN KZ. unfold SU8_RET_TAKE, SU8_NAME, SU8_RET_ZA2, SU8_ZALLOC in *.
   
  zstep. zstep. zstep.
  destruct (Z_lt_le_dec 65536 n) as [N1|N2].
  - br_t B0. try clear B0. exact (KN N1 _).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (KZ N2).
Qed.



Lemma su8_s13 : forall (Q : machine_state -> Prop) (eb n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= eb < 2^64 -> 0 <= n < 2^64 ->
  (eb = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 eb) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_NAME) fc None m (seg_rom psegsUS))) ->
  (eb <> 0 -> n = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 eb) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 (Z_to_bv 64 eb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_EXDONE) fc None m (seg_rom psegsUS))) ->
  (eb <> 0 -> n <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_EXDONE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 eb) x21 (Z_to_bv 64 n)
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 eb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_MEMCPY) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 eb) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_ZA2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros EBR NR K0 K1 K2. unfold SU8_RET_ZA2, SU8_NAME, SU8_EXDONE, SU8_MEMCPY in *.
   
  zstep. destruct (Z.eq_dec eb 0) as [E0|E1].
  - subst eb. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. destruct (Z.eq_dec n 0) as [N0|N1].
    + subst n. br_t B1. try clear B1. exact (K1 E1 eq_refl).
    + br_f B1. try clear B1.
       
      zstep. zstep. zstep. zstep. exact (K2 E1 N1).
Qed.



Lemma su8_s14 : forall (Q : machine_state -> Prop) (SP hb0 n : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= n < 2^64 -> 0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C8 (Z_to_bv 64 n)] ->
  rw_cells psegsUS m (hb0 + 24) [C8 j1] -> rw_cells psegsUS m (hb0 + 32) [C4 j2] ->
  (forall m', munch [(hb0 + 24, hb0 + 32); (hb0 + 32, hb0 + 36)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 24) [C8 x22] -> rw_cells psegsUS m' (hb0 + 32) [C4 (Z_to_bv 64 n)] ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_NAME) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_EXDONE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB NR H0 HB H8 MI C80 C24 C32 K. unfold SU8_EXDONE, SU8_NAME in *.
  pose proof (munch_refl [(hb0 + 24, hb0 + 32); (hb0 + 32, hb0 + 36)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s15 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_FL4) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_FLAG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_NAME) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU8_NAME, SU8_RET_FL4, SU8_FLAG in *.
   
  zstep. zstep. exact K.
Qed.

 
Lemma su8_s16 : forall (Q : machine_state -> Prop) (fe : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fe < 2^64 ->
  (fe = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_COMM) fc None m (seg_rom psegsUS))) ->
  (fe <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_CS1) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_CSTR) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_FL4) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FER K0 K1. unfold SU8_RET_FL4, SU8_COMM, SU8_RET_CS1, SU8_CSTR in *.
   
  zstep. destruct (Z.eq_dec fe 0) as [E0|E1].
  - subst fe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 E1).
Qed.

 
Lemma su8_s17 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 40) [C8 j1] ->
  (forall m', munch [(hb0 + 40, hb0 + 48)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 40) [C8 x10] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_COMM) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_CS1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_CS1, SU8_COMM in *.
  pose proof (munch_refl [(hb0 + 40, hb0 + 48)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s18 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_FL5) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_FLAG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_COMM) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU8_COMM, SU8_RET_FL5, SU8_FLAG in *.
   
  zstep. zstep. exact K.
Qed.

 
Lemma su8_s19 : forall (Q : machine_state -> Prop) (fe : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fe < 2^64 ->
  (fe = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_SETH) fc None m (seg_rom psegsUS))) ->
  (fe <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_CS2) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_CSTR) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_FL5) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FER K0 K1. unfold SU8_RET_FL5, SU8_SETH, SU8_RET_CS2, SU8_CSTR in *.
   
  zstep. destruct (Z.eq_dec fe 0) as [E0|E1].
  - subst fe. br_t B0. try clear B0. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 E1).
Qed.

 
Lemma su8_s20 : forall (Q : machine_state -> Prop) (hb0 : Z) (j1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (hb0 + 56) [C8 j1] ->
  (forall m', munch [(hb0 + 56, hb0 + 64)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 56) [C8 x10] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_SETH) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_CS2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI C1 K. unfold SU8_RET_CS2, SU8_SETH in *.
  pose proof (munch_refl [(hb0 + 56, hb0 + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. eapply K; eassumption.
Qed.

 
Lemma su8_s21 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_SETH) x2 x3 x4 x5 x6 x7 x8 x9 x19 x20 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_SETHDR) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_SETH) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU8_SETH, SU8_RET_SETH, SU8_SETHDR in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma su8_s22 : forall (Q : machine_state -> Prop) (SP hb0 hnv rcz : Z) (j0 w32 wn wc wh : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= hnv < 2^64 -> -2^31 <= rcz < 2^31 ->
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegsUS m SP [C8 j0] ->
  rw_cells psegsUS m (hb0 + 32) [C4 w32] -> rw_cells psegsUS m (hb0 + 40) [C8 wn] ->
  rw_cells psegsUS m (hb0 + 56) [C8 wc] -> rw_cells psegsUS m (hb0 + 68) [C4 wh] ->
  (forall m', munch [(SP, SP + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' SP [C8 (Z_to_bv 64 rcz)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU8_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz)
                       x8 (Z_to_bv 64 SU8_FMT) (Z_to_bv 64 (hnv mod 256 + -64)) (sx32 w32)
                       (Z_to_bv 64 (if bv_unsigned wn =? 0 then 0 else 1))
                       (Z_to_bv 64 (if bv_unsigned wc =? 0 then 0 else 1)) (sx32 wh) x18
                       x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU8_NOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 hb0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_SETH) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 HNR RC H0 HB H8 MI CH C0 C32 C40 C56 C68 K.
  unfold SU8_RET_SETH, SU8_RET_NOTE, SU8_NOTE, SU8_FMT in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  apply c8_cb8U8 in CH.
  

  do 15 zstep.
  rewrite (lbu0_le8U8 hnv HNR), !snez_wU8.
  eapply K; eassumption.
Qed.

 
Lemma su8_s23 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU8_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_DEPI, SU8_RET_NOTE in *.
   
  zstep.
  rewrite (snez_rcU8 rcz RC).
   
  zstep. exact K.
Qed.

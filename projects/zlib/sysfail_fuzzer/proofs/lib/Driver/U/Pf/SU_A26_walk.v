(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import CkCallDP_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU26_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x2050)).        
Definition SU26_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x206c)).    
Definition SU26_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0x207c)).      
Definition SU26_AGREE : Z := (addr! (AddrUS.f_dsl_step + 0x2214)).        
Definition SU26_RET_N1 : Z := (addr! (AddrUS.f_dsl_step + 0x2264)).       
Definition SU26_RET_N2 : Z := (addr! (AddrUS.f_dsl_step + 0x2284)).       
Definition SU26_RET_N3 : Z := (addr! (AddrUS.f_dsl_step + 0x22ac)).       
Definition SU26_DEPI : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition SU26_S4 : Z := AddrUS.d_sc_in - 532.                           
Definition SU26_FMT1 : Z := AddrUS.a_dsl_step_56.    
Definition SU26_FMT2 : Z := AddrUS.a_dsl_step_57.    
Definition SU26_FMT3 : Z := AddrUS.a_dsl_step_58.    

 
Lemma su26_s0 : forall (Q : machine_state -> Prop) (D : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 D)] ->
  (D = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 D) x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 SU26_S4) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU26_DEPI) fc None m (seg_rom psegsUS))) ->
  (D <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU26_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 D) (Z_to_bv 64 8192) (Z_to_bv 64 1)
                      x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU26_S4) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros DR MI SC KS KC.
  unfold SU26_ENTRY, SU26_RET_STAGE, SU26_S4, SU26_DEPI in *.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec D 0) as [DZ|DNZ].
  - subst D. br_t B0. try clear B0. exact (KS eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (KC DNZ).
Qed.

 
Lemma su26_s1 : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU26_RET_BND) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU26_RET_STAGE, SU26_RET_BND in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma bytes_map_unsignedSU26 : forall (l : list byte), bytes (map bv_unsigned l).
Proof.
  intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

 
Lemma crc32_combine_evtRSU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine crc1 crc2 len2 ->
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegsUS)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine CK). Qed.

Lemma crc32_combine_gen_evtRSU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp len2 lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine_gen len2 ->
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegsUS)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine_gen CK). Qed.

Lemma crc32_combine_op_evtRSU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine_op crc1 crc2 op ->
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegsUS)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine_op CK). Qed.

Section CallsSU26.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Hypothesis CK : ck_callDP_r2.
  Variables (SP lo pin n : Z) (staged : list byte) (cut : Z).

  #[local] Notation vA := (adler32_z_model 1 (map bv_unsigned staged)).
  #[local] Notation vC := (crc32_z_model pin 0 (map bv_unsigned staged)).
  #[local] Notation vA1 := (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged))).
  #[local] Notation vA2 := (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged))).
  #[local] Notation vC1 := (crc32_z_model pin 0 (map bv_unsigned (firstn (Z.to_nat cut) staged))).
  #[local] Notation vC2 := (crc32_z_model (pin + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged))).
  #[local] Notation vAC := (adler32_combine_model vA1 vA2 (n - cut)).

   
  Definition ck_wordsSU26 (m : word -> option byte) : Prop :=
    rw_cells psegsUS m (SP + 40) [C8 (Z_to_bv 64 vA2); C8 (Z_to_bv 64 vC); C8 (Z_to_bv 64 vC); C8 (Z_to_bv 64 vA); C8 (Z_to_bv 64 vA)].

  Lemma su26_calls :
    Z.of_nat (length staged) = n -> AddrUS.img_hi <= lo -> lo + 128 <= SP -> SP + 352 <= 2^47 -> 1 <= pin ->
    pin + 8192 <= lo ->         
    n <= 8192 -> 0 <= cut <= n ->
    forall (Q : machine_state -> Prop) (m : word -> option byte) (jf : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo SP -> mem_inv psegsUS m ->
    rw_cells psegsUS m (SP + 40) [CB 40 jf] ->
    rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 pin)] ->
    bytes_at psegsUS m pin staged ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (vcc vgen vcg : Z),
       vcc = crc32_combine vC1 vC2 (n - cut) -> vgen = crc32_combine_gen (n - cut) -> vcg = crc32_combine_op vC1 vC2 vgen ->
       stk psegsUS m' lo SP -> mem_inv psegsUS m' -> munch [(lo, SP); (SP + 40, SP + 80)] m m' -> wmono psegsUS m m' ->
       ck_wordsSU26 m' ->
       rw_cells psegsUS m' AddrUS.d_sc_in [C8 (Z_to_bv 64 pin)] -> bytes_at psegsUS m' pin staged ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2210))) (Z_to_bv 64 SP) x3 x4 y5 y6 y7
                        x8 (Z_to_bv 64 n) y10 y11 y12 y13 y14 y15 y16 y17
                        (Z_to_bv 64 cut) x19 (Z_to_bv 64 vAC) (Z_to_bv 64 vcc) (Z_to_bv 64 vA1) (Z_to_bv 64 vcg) x24
                        (Z_to_bv 64 vC1) (Z_to_bv 64 vC2) (Z_to_bv 64 vgen) y28 y29 y30 y31)
             F (Z_to_bv 64 SU26_AGREE) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 cut) x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 SU26_S4) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU26_RET_BND) fc None m (seg_rom psegsUS)).
  Proof.
    intros LEN LO LOSP SPHI PIN1 PINB NB CUT.
    intros until x31. intros ST MI FR SC BY K.
    unfold SU26_RET_BND, SU26_AGREE, SU26_S4, ck_wordsSU26 in *.
    assert (Ra : 0 <= vA < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Rc : 0 <= vC < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Ra1 : 0 <= vA1 < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Ra2 : 0 <= vA2 < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Rc1 : 0 <= vC1 < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Rc2 : 0 <= vC2 < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedSU26).
    assert (Rg : 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0).
    { unfold crc32_combine_gen, crc32_combine_gen64. replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [apply x2nmodp_range_any|]. apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia. }
    destruct Rg as [Rg Gnz].
    pose proof (munch_refl [(lo, SP); (SP + 40, SP + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (BYS : forall mx, bytes_at psegsUS mx pin staged ->
              bytes_at psegsUS mx pin (firstn (Z.to_nat cut) staged) /\ bytes_at psegsUS mx (pin + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
     
    pose proof (rw_cells_split_CB psegsUS m (SP + 40) [] 40 jf [] [8; 8; 8; 8; 8]%nat FR ltac:(reflexivity)) as FR5.
    cbn [mk_CB_cells app] in FR5. clear FR.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2090))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_id n) by lia. zstep. zstep.
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20a0))) SP 1 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_z_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20b4))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep.
    call ((ckc_adler32_z CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20c0))) SP 1 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20d4))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep.
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20e0))) SP 0 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_z_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x20f4))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep.
    call ((ckc_crc32_z CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2100))) SP 0 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2114))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2120))) SP 1 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2134))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. br_t G1. clear G1.
     
    zstep. zstep. zstep.
    first [ rewrite (ptr_guard_xor pin (cut + pin)) by lia | rewrite (ptr_guard_xor pin (pin + cut)) by lia ].
    zstep. br_t G2. clear G2.
     
    zstep. rewrite ?(swrap32_id (n - cut)) by lia. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    replace (cut + pin) with (pin + cut) by lia.
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2160))) SP 1 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2174))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2180))) SP 0 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2194))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
     
    zstep. zstep. zstep. br_t G3. clear G3.
    zstep. zstep. zstep.
    first [ rewrite (ptr_guard_xor pin (cut + pin)) by lia | rewrite (ptr_guard_xor pin (pin + cut)) by lia ].
    zstep. br_t G4. clear G4.
     
    zstep. zstep. rewrite ?Z.add_0_r, ?(Z.mod_small (n - cut) 18446744073709551616), ?(swrap32_id (n - cut)) by lia. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    replace (cut + pin) with (pin + cut) by lia.
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x21c4))) SP 0 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
     
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_combine CK) F fc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x21d8))) SP vA1 vA2 (n - cut) lo);
      [lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine vC1 vC2 (n - cut)) as [vcc Ecc] by (eexists; reflexivity).
    call (crc32_combine_evtRSU CK F fc vcc (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x21ec))) SP vC1 vC2 (n - cut) lo);
      [exact Ecc | lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_gen (n - cut)) as [vgen Egen] by (eexists; reflexivity).
    assert (RG : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen; split; [exact Rg| exact Gnz]).
    call (crc32_combine_gen_evtRSU CK F fc vgen (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x21fc))) SP (n - cut) lo);
      [exact Egen | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_op vC1 vC2 vgen) as [vcg Ecg] by (eexists; reflexivity).
    call (crc32_combine_op_evtRSU CK F fc vcg (Z_to_bv 64 (addr! (AddrUS.f_dsl_step + 0x2210))) SP vC1 vC2 vgen lo);
      [exact Ecg | lia | lia | lia | exact (proj2 RG) | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
     
    zstep.
    eapply K; [exact Ecc| exact Egen| exact Ecg| exact ST| exact MI| exact MU| exact WM| eassumption| eassumption| exact BY].
  Qed.
End CallsSU26.

 
Lemma agree26U_flag : forall a az c cz ac cc cg, 0 <= a -> 0 <= az -> 0 <= c -> 0 <= cz -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lxor c cc)) (Z.lxor c cg) <? 1)
  = if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0.
Proof.
  intros a az c cz ac cc cg H1 H2 H3 H4 H5 H6 H7.
  assert (N : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lxor x y) by (intros x y Hx Hy; apply Z.lxor_nonneg; tauto).
  assert (M : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lor x y) by (intros x y Hx Hy; apply Z.lor_nonneg; tauto).
  remember (Z.lor (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lxor c cc)) (Z.lxor c cg)) as X eqn:EX.
  assert (XN : 0 <= X) by (subst X; repeat first [apply M | apply N | assumption]).
  destruct ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool eqn:AG.
  - rewrite !Bool.andb_true_iff in AG. destruct AG as [[[[E1 E2] E3] E4] E5].
    apply Z.eqb_eq in E1, E2, E3, E4, E5. rewrite <- E1, <- E2, <- E3, <- E4, <- E5 in EX.
    rewrite !Z.lxor_nilpotent in EX. cbn in EX. subst X. reflexivity.
  - assert (XNZ : X <> 0).
    { intros X0. rewrite EX in X0.
      apply Z.lor_eq_0_iff in X0. destruct X0 as [X0 E5].
      apply Z.lor_eq_0_iff in X0. destruct X0 as [X0 E4].
      apply Z.lor_eq_0_iff in X0. destruct X0 as [X0 E3].
      apply Z.lor_eq_0_iff in X0. destruct X0 as [E1 E2].
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E1. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E2.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E3. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E4.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E5.
      assert (T : (a =? az) = true /\ (c =? cz) = true /\ (a =? ac) = true /\ (c =? cc) = true /\ (c =? cg) = true)
        by (repeat split; apply Z.eqb_eq; assumption).
      destruct T as (T1 & T2 & T3 & T4 & T5). rewrite T1, T2, T3, T4, T5 in AG. discriminate. }
    rewrite (proj2 (Z.ltb_ge X 1)) by lia. reflexivity.
Qed.

 
Lemma su26_n1 : forall (Q : machine_state -> Prop) (SP n cut a az c cz ac cc cg : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 48) [C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 cz); C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 az)] ->
  0 <= a < 2^64 -> 0 <= az < 2^64 -> 0 <= c < 2^64 -> 0 <= cz < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
  (evt psegsUS Q (MS (mkR (Z_to_bv 64 SU26_RET_N1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 (Z_to_bv 64 SU26_FMT1)
                      (Z_to_bv 64 n) (Z_to_bv 64 cut) (Z_to_bv 64 a) (Z_to_bv 64 c)
                      (Z_to_bv 64 (if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0)) x17
                      (Z_to_bv 64 cut) (Z_to_bv 64 az) (Z_to_bv 64 ac) (Z_to_bv 64 cc) x22 (Z_to_bv 64 cg) (Z_to_bv 64 cz)
                      x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) x19 (Z_to_bv 64 ac) (Z_to_bv 64 cc) x22 (Z_to_bv 64 cg) x24
                   x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_AGREE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB MI FR AR AZR CR CZR ACR CCR CGR K. unfold SU26_AGREE, SU26_RET_N1, SU26_FMT1 in *.
  

  do 14 zstep.
  rewrite (agree26U_flag a az c cz ac cc cg) by lia.
   
  do 6 zstep. exact K.
Qed.

 
Lemma su26_n2 : forall (Q : machine_state -> Prop) (SP : Z) (w40 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 40) [C8 w40] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU26_RET_N2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU26_FMT2)
                   x19 x22 w40 x20 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_RET_N1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB MI R40 K. unfold SU26_RET_N1, SU26_RET_N2, SU26_FMT2 in *.
   
  do 8 zstep. exact K.
Qed.

 
Lemma su26_n3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU26_RET_N3) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU26_FMT3)
                   x24 x25 x26 x21 x27 x23 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_RET_N2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU26_RET_N2, SU26_RET_N3, SU26_FMT3 in *.
   
  do 10 zstep. exact K.
Qed.

 
Lemma su26_t : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU26_RET_N3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU26_RET_N3, SU26_DEPI in *.
   
  do 3 zstep. exact K.
Qed.

(*                       ARM 26 (OP_CHECKSUM) of the r2 UBSAN pin, machine piece 2: the twenty checksum calls,
   target_run+0x1a10 .. +0x1ba4.                 11-15                            (calls26O l.263-445, the result-as-variable
   leaves l.230-261) with the r2 UBSan code (            , symbol + offset):
     +0x1a10 adler32(0,0,0) ; +0x1a20 adler32(1, sc_in, sext.w n) -> 88(sp) ; adler32_z(0,0,0) ; adler32_z(1, sc_in, n) -> 80(sp) ;
     crc32(0,0,0) ; crc32(0, sc_in, n) -> s0 ; crc32_z(0,0,0) ; crc32_z(0, sc_in, n) -> 72(sp) ; adler32(0,0,0) ;
     adler32(1, sc_in, cut) -> s7 ; adler32(0,0,0) ; +0x1ac4 the UBSan pointer-overflow guard on sc_in + cut (to the trap
     +0x2c80 when it fails: not taken) ; adler32(1, sc_in + cut, subw n - cut) -> s3 ; crc32(0,0,0) ; crc32(0, sc_in, cut) -> s2 ;
     crc32(0,0,0) ; +0x1b24 the same guard ; crc32(0, sc_in + cut, n - cut) -> s6 ; adler32_combine(a1, a2, n - cut) -> s10 ;
     crc32_combine(c1, c2, n - cut) ; 64(sp) := a1 ; -> s7 ; crc32_combine_gen(n - cut) -> s5 ; crc32_combine_op(c1, c2, gen) -> s8.
   The callees through the ONE site hypothesis CK : ck_callDP_r2 (                              , the UBSan twin of          's
   site; 11-15 hypothesis CK of D17b/DP/Sp/P_cksumO.v:147). The values are the cks models (image free) over the staged bytes,
   written out (the 11-15 PA_a26.vA26_* abbreviations are in an image-dependent module). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import CkCallDP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U26_CALLS2 : Z := (addr! (AddrU.f_target_run + 0x1a10)).   (** = U26W1.U26_CALLS *)
Definition U26_AGREE2 : Z := (addr! (AddrU.f_target_run + 0x1ba4)).   (** = U26W1.U26_AGREE *)

Ltac u26c_probe tag :=
  idtac "U26C-PROBE"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** every byte list read as numbers is a list of bytes (cks's [bytes]) *)
Lemma bytes_map_unsignedU26 : forall (l : list byte), bytes (map bv_unsigned l).
Proof.
  intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(** the three leaves with the RESULT as a variable (11-15 P_cksumO_head.v l.230-261): the combine models never stand unfolded
    next to the machine state *)
Lemma crc32_combine_evtRU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine crc1 crc2 len2 ->
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegs)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine CK). Qed.

Lemma crc32_combine_gen_evtRU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp len2 lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine_gen len2 ->
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine_gen CK). Qed.

Lemma crc32_combine_op_evtRU : ck_callDP_r2 -> forall (F : bvmap 5 word) (fc : bv 32)
    (res : Z) (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
    (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  res = crc32_combine_op crc1 crc2 op ->
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrU.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).
Proof. intros CK F fc res. intros until t6. intros ->. apply (ckc_crc32_combine_op CK). Qed.

Section CallsU26.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Hypothesis CK : ck_callDP_r2.
  Variables (SP lo pin n : Z) (staged : list byte) (cut : Z).
  (* the eight range facts of the call segment are explicit premises of u26_calls (LEN LO LOSP SPHI PIN1 PINB NB CUT, in this
     order; 11-15 calls26O had them as Section hypotheses), discharged by the arm's proof at its use site *)

  #[local] Notation vA := (adler32_z_model 1 (map bv_unsigned staged)).
  #[local] Notation vC := (crc32_z_model pin 0 (map bv_unsigned staged)).
  #[local] Notation vA1 := (adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged))).
  #[local] Notation vA2 := (adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged))).
  #[local] Notation vC1 := (crc32_z_model pin 0 (map bv_unsigned (firstn (Z.to_nat cut) staged))).
  #[local] Notation vC2 := (crc32_z_model (pin + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged))).
  #[local] Notation vAC := (adler32_combine_model vA1 vA2 (n - cut)).

  (** the frame words the calls leave at 64 .. 88(sp): a1, c (crc32_z's), a (adler32_z's), a (adler32's) *)
  Definition ck_wordsU26 (m : word -> option byte) : Prop :=
    rw_cells psegs m (SP + 64) [C8 (Z_to_bv 64 vA1); C8 (Z_to_bv 64 vC); C8 (Z_to_bv 64 vA); C8 (Z_to_bv 64 vA)].

  Lemma u26_calls :
    Z.of_nat (length staged) = n -> AddrU.img_hi <= lo -> lo + 128 <= SP -> SP + 1312 <= 2^47 -> 1 <= pin ->
    pin + 8192 <= lo ->        (* the sc_in block is a heap block: below the stack *)
    n <= 8192 -> 0 <= cut <= n ->
    forall (Q : machine_state -> Prop) (m : word -> option byte) (jf : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo SP -> mem_inv psegs m ->
    rw_cells psegs m (SP + 64) [CB 32 jf] ->
    rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] ->
    bytes_at psegs m pin staged ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (vcc vgen vcg : Z),
       vcc = crc32_combine vC1 vC2 (n - cut) -> vgen = crc32_combine_gen (n - cut) -> vcg = crc32_combine_op vC1 vC2 vgen ->
       stk psegs m' lo SP -> mem_inv psegs m' -> munch [(lo, SP); (SP + 64, SP + 96)] m m' -> wmono psegs m m' ->
       ck_wordsU26 m' ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 pin)] -> bytes_at psegs m' pin staged ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1ba0))) (Z_to_bv 64 SP) x3 x4 y5 y6 y7
                        (Z_to_bv 64 vC) (Z_to_bv 64 n) y10 y11 y12 y13 y14 y15 y16 y17
                        (Z_to_bv 64 vC1) (Z_to_bv 64 vA2) (Z_to_bv 64 cut) (Z_to_bv 64 vgen) (Z_to_bv 64 vC2) (Z_to_bv 64 vcc)
                        (Z_to_bv 64 vcg) x25 (Z_to_bv 64 vAC) x27 y28 y29 y30 y31)
             F (Z_to_bv 64 U26_AGREE2) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 cut) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U26_CALLS2) fc None m (seg_rom psegs)).
  Proof.
    intros LEN LO LOSP SPHI PIN1 PINB NB CUT.
    intros until x31. intros ST MI FR SC BY K.
    unfold U26_CALLS2, U26_AGREE2, ck_wordsU26 in *.
    assert (Ra : 0 <= vA < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc : 0 <= vC < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Ra1 : 0 <= vA1 < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Ra2 : 0 <= vA2 < 2^32) by (apply adler32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc1 : 0 <= vC1 < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rc2 : 0 <= vC2 < 2^32) by (apply crc32_z_model_range; apply bytes_map_unsignedU26).
    assert (Rg : 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0).
    { unfold crc32_combine_gen, crc32_combine_gen64. replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [apply x2nmodp_range_any|]. apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia. }
    destruct Rg as [Rg Gnz].
    pose proof (munch_refl [(lo, SP); (SP + 64, SP + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the payload facts for the calls *)
    assert (BYS : forall mx, bytes_at psegs mx pin staged ->
              bytes_at psegs mx pin (firstn (Z.to_nat cut) staged) /\ bytes_at psegs mx (pin + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
    (* the four frame words, the statics' pointer cell *)
    pose proof (rw_cells_split_CB psegs m (SP + 64) [] 32 jf [] [8; 8; 8; 8]%nat FR ltac:(reflexivity)) as FR4.
    cbn [mk_CB_cells app] in FR4. clear FR.
    unfold PDSL_STATICS in *.
    let t := eval vm_compute in (AddrU.d_dsl_alloc_armed + 8) in change (AddrU.d_dsl_alloc_armed + 8) with t in *.
    (* 1: adler32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a20))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 2: adler32(1, sc_in, n): ld a1,8(s8) ; sext.w s0,s1 ; mv a2,s0 ; jal *)
    zstep. zstep. rewrite ?Z.add_0_r, ?(swrap32_id n) by lia. zstep. zstep.
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a30))) SP 1 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* sd a0,88(sp) ; 3: adler32_z(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_z_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a44))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 4: adler32_z(1, sc_in, n): ld a1,8(s8) ; mv a2,s1 ; jal *)
    zstep. zstep. zstep.
    call ((ckc_adler32_z CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a50))) SP 1 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* sd a0,80(sp) ; 5: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a64))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 6: crc32(0, sc_in, n): ld a1,8(s8) ; mv a2,s0 ; jal *)
    zstep. zstep. zstep.
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a70))) SP 0 pin n n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* mv s0,a0 ; 7: crc32_z(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_z_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a84))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 8: crc32_z(0, sc_in, n): ld a1,8(s8) ; mv a2,s1 ; jal *)
    zstep. zstep. zstep.
    call ((ckc_crc32_z CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1a90))) SP 0 pin n lo staged);
      [exact BY | exact LEN | exact PIN1 | lia | lia | exact ST | exact LO | lia | lia | intros; lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* sd a0,72(sp) ; 9: adler32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1aa4))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 10: adler32(1, sc_in, cut): ld a1,8(s8) ; mv a2,s4 ; jal *)
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1ab0))) SP 1 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
    (* mv s7,a0 ; 11: adler32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1ac4))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* +0x1ac4: ld a2,8(s8) ; add a1,a2,s4 ; bgeu a1,a2 (taken: no wrap) *)
    zstep. zstep. zstep. br_t G1. clear G1.
    (* snez a2,a2 ; seqz a3,a1 ; xor a2,a2,a3 ; bnez a2 (taken: sc_in <> 0 and sc_in + cut <> 0) *)
    zstep. zstep. zstep.
    first [ rewrite (ptr_guard_xor pin (pin + cut)) by lia | u26c_probe 1 ].
    zstep. br_t G2. clear G2.
    (* 12: adler32(1, sc_in + cut, n - cut): subw a2,s1,s4 ; jal *)
    zstep. rewrite ?(swrap32_id (n - cut)) by lia. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_adler32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1af0))) SP 1 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
    (* mv s3,a0 ; 13: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b04))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* 14: crc32(0, sc_in, cut): ld a1,8(s8) ; mv a2,s4 ; jal *)
    zstep. zstep. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b10))) SP 0 pin cut cut lo (firstn (Z.to_nat cut) staged));
      [exact BYa | exact L1 | exact PIN1 | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
    (* mv s2,a0 ; 15: crc32(0, NULL, 0) *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_crc32_null CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b24))) SP lo);
      [exact ST | exact LO | lia | lia | exact MI | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI.
    (* +0x1b24: the guard again *)
    zstep. zstep. zstep. br_t G3. clear G3.
    zstep. zstep. zstep.
    first [ rewrite (ptr_guard_xor pin (pin + cut)) by lia | u26c_probe 2 ].
    zstep. br_t G4. clear G4.
    (* 16: crc32(0, sc_in + cut, n - cut): sub s5,s1,s4 ; sext.w a2,s5 ; jal *)
    zstep. zstep. rewrite ?Z.add_0_r, ?(Z.mod_small (n - cut) 18446744073709551616), ?(swrap32_id (n - cut)) by lia. zstep.
    destruct (BYS _ BY) as (BYa & BYb).
    call ((ckc_crc32 CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b54))) SP 0 (pin + cut) (n - cut) (n - cut) lo (skipn (Z.to_nat cut) staged));
      [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | exact ST | exact LO | lia | lia | intros; lia | exact MI
      | vm_compute; reflexivity |].
    rename POST into ST. rename MI0 into MI. try clear BYa. try clear BYb.
    (* mv s6,a0 ; 17: adler32_combine(a1, a2, n - cut): mv a0,s7 ; mv a1,s3 ; mv a2,s5 ; jal *)
    zstep. zstep. zstep. zstep. zstep.
    call ((ckc_adler32_combine CK) F fc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b68))) SP vA1 vA2 (n - cut) lo);
      [lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s10,a0 ; 18: crc32_combine(c1, c2, n - cut): mv a0,s2 ; mv a1,s6 ; mv a2,s5 ; jal *)
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine vC1 vC2 (n - cut)) as [vcc Ecc] by (eexists; reflexivity).
    call (crc32_combine_evtRU CK F fc vcc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b7c))) SP vC1 vC2 (n - cut) lo);
      [exact Ecc | lia | lia | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* sd s7,64(sp) ; mv s7,a0 ; 19: crc32_combine_gen(n - cut): mv a0,s5 ; jal *)
    zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_gen (n - cut)) as [vgen Egen] by (eexists; reflexivity).
    assert (RG : 0 <= vgen < 2^32 /\ vgen mod 2^32 <> 0) by (rewrite Egen; split; [exact Rg| exact Gnz]).
    call (crc32_combine_gen_evtRU CK F fc vgen (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1b8c))) SP (n - cut) lo);
      [exact Egen | lia | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s5,a0 ; 20: crc32_combine_op(c1, c2, gen): mv a0,s2 ; mv a1,s6 ; mv a2,s5 ; jal *)
    zstep. zstep. zstep. zstep. zstep.
    assert (exists v, v = crc32_combine_op vC1 vC2 vgen) as [vcg Ecg] by (eexists; reflexivity).
    call (crc32_combine_op_evtRU CK F fc vcg (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1ba0))) SP vC1 vC2 vgen lo);
      [exact Ecg | lia | lia | lia | exact (proj2 RG) | exact MI | vm_compute; reflexivity | lia | exact ST | exact LO | lia |].
    clear POST. rename MI0 into MI.
    (* mv s8,a0 *)
    zstep.
    eapply K; [exact Ecc| exact Egen| exact Ecg| exact ST| exact MI| exact MU| exact WM| eassumption| eassumption| exact BY].
  Qed.
End CallsU26.

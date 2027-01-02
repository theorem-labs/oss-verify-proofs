(*                       arm 27 (mutate) on r2 PLAIN, walk part 2.                                       (w2 source) rd5 /
   mask_of / rd5_range / obyte_out / obyte_in / rdbyte (l.240-272), tr_M2a (l.274), newn_of / remu_lit (l.357-365), tr_M2b
   (l.367), with the r2 offsets: operand reads target_run+0x1240..+0x2934 (b3 in s1, not s4), M2b target_run+0x2938, caps,
   the three saves at SPF+56/64/72 (11-15: +72/80/88), [jal tramp_alloc_raw_malloc] at +0x2988 (ra +0x298c), whose one
   instruction is [j malloc]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P27_M2B : Z := (addr! (AddrP.f_target_run + 0x2938)).        (** after the five operand reads *)
Definition P27_RA_MALLOC : Z := (addr! (AddrP.f_target_run + 0x298c)).  (** ra of [jal tramp_alloc_raw_malloc] *)

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P27_SKIP, P27_CONT, P27_M2B, P27_RA_MALLOC, RMALLOC_SYM in *.

(** rd5, mask_of, rd5_range, shl8_256, obyte_out, obyte_in, rdbyte, newn_of, remu_lit:          's       Tr2/Sp/P_tr_M (   ) *)
Lemma land255_small : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.


(* ====================================================================== *)
(** ** M2a: target_run+0x1240 -> +0x2938: src := a0 (s10), the five operand bytes u16 (off) / u16 (len) / choice(255) (mask) *)
(* ====================================================================== *)
Lemma tr_M2a_r2 : forall (Q : machine_state -> Prop) (SPF cfg kf kind p sn mode : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  0 <= kf < 256 -> 0 <= kind < 256 -> 0 <= p < 2^64 -> 0 <= sn < 2^64 -> 0 <= mode < 256 ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     let '(b0, b1, b2, b3, b4, p8) := rd5 (mv_frame_end v) payload (mv_pc v) in
     VAT psegs m' (SPF + 520) (set_pc v p8) -> munch [(SPF + 536, SPF + 544)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 b0) y11 y12 (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 1)
                          (Z_to_bv 64 (mask_of b4)) (Z_to_bv 64 b2) x17 x18
                          (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_M2B) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17 x18
                       (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                       x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_CONT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL KFR KIR PR SNR MR K. unf.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5. unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SPF + 536, SPF + 544)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold rd5 in K.
  vat_open V.
  (* mv s10,a0 ; ld pc ; ld fe ; bgeu pc,fe *)
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [L0|G0].
  2:{ (* E0: +0x1f9c li a0,0 ; bgeu (taken) ; +0x1268 li a3,0 ; bltu (no) ; li a6,0 ; bltu (no) ; li s1,0 ; j ; +0x1ff0 li ; li ; bgeu (taken) *)
      br_t Br. clear Br. zstep. zstep. br_t Br. clear Br. zstep. zstep. br_f Br. clear Br. zstep. zstep. br_f Br. clear Br. zstep. zstep.
      zstep. zstep. zstep. br_t Br. clear Br.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v)) in K by lia. rewrite !Z.mul_0_r in K. change (mask_of 0) with 1 in K.
      eapply K; [| exact MU| exact WM| exact MI]. replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V. }
  br_f Br. clear Br. zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v)) in K by lia.
  (* bltu pc+1,fe -> +0x1fa4 *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [L1|G1].
  2:{ br_f Br. clear Br. (* +0x1268: li a3,0 ; bltu (no) ; li a6,0 ; bltu (no) ; li s1,0 ; j ; li ; li ; bgeu (taken) *)
      zstep. zstep. br_f Br. clear Br. zstep. zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. rewrite !Z.mul_0_r in K. change (mask_of 0) with 1 in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br. (* +0x1fa4: ld ; add ; addi ; sd ; lbu a3 ; slli 8 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 1) PB. zstep. rewrite shl8_256.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 1)) in K by lia. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in * by lia.
  (* bgeu pc+2,fe -> +0x1270 *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 2) (mv_frame_end v)) as [L2|G2].
  2:{ br_t Br. clear Br. (* +0x1270: li a6,0 ; bltu (no) ; li s1,0 ; j ; li ; li ; bgeu (taken) *)
      zstep. zstep. br_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. rewrite !Z.mul_0_r in K. change (mask_of 0) with 1 in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br. (* +0x1fc0: ld ; add ; addi ; sd ; lbu a6 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 2) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 2)) in K by lia. replace (mv_pc v + 2 + 1) with (mv_pc v + 3) in * by lia.
  (* bgeu pc+3,fe -> +0x1278 *)
  zstep. destruct (Z.ltb_spec (mv_pc v + 3) (mv_frame_end v)) as [L3|G3].
  2:{ br_t Br. clear Br. (* +0x1278: li s1,0 ; j ; li ; li ; bgeu (taken) *)
      zstep. zstep. zstep. zstep. zstep. br_t Br. clear Br.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 3)) in K by lia. rewrite !Z.mul_0_r in K. change (mask_of 0) with 1 in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br. (* +0x1fd8: ld ; add ; addi ; sd ; lbu s1 ; slli 8 ; +0x1ff0: li ; li ; bgeu pc+4,fe *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 3) PB. zstep. rewrite shl8_256.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 3)) in K by lia. replace (mv_pc v + 3 + 1) with (mv_pc v + 4) in * by lia.
  zstep. zstep. zstep. destruct (Z.ltb_spec (mv_pc v + 4) (mv_frame_end v)) as [L4|G4].
  2:{ br_t Br. clear Br.
      rewrite !(obyte_out (mv_frame_end v) payload (mv_pc v + 4)) in K by lia. change (mask_of 0) with 1 in K.
      eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br. (* ld prog ; addi a5 = pc+5 ; sd a5 ; add ; lbu a1 ; zext.b ; li 255 ; bne a1,255 *)
  zstep. zstep. zstep. zstep. rdbyte payload (mv_prog v) (mv_pc v + 4) PB.
  rewrite (obyte_in (mv_frame_end v) payload (mv_pc v + 4)) in K by lia. replace (mv_pc v + 4 + 1) with (mv_pc v + 5) in * by lia.
  zstep. rewrite ?(land255_small (zbyte_at payload (mv_pc v + 4))) by lia.
  zstep. zstep. unfold mask_of in K.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v + 4)) 255) as [E255|N255].
  - br_f Br. clear Br. (* li a5,1 ; j *) zstep. zstep.
    eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
  - br_t Br. clear Br. (* +0x2934: addi a5 = a1 + 1 *) zstep.
    eapply K; [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(* ====================================================================== *)
(** ** M2b: target_run+0x2938 -> the caps -> the reload block | saves + tramp_alloc_raw_malloc -> malloc(newn + 16) *)
(* ====================================================================== *)

Lemma tr_M2b_r2 : forall (Q : machine_state -> Prop) (SPF cfg kf kind p sn mode b0 b1 b2 b3 mask : Z) (v : vmc) (w1 w2 w3 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x17 x18 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + 56) [C8 w1; C8 w2; C8 w3] ->
  0 <= kf < 256 -> 0 <= kind < 256 -> 0 <= p < 2^64 -> 0 < sn < 2^64 -> 0 <= mode < 256 ->
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= mask <= 256 -> mv_live v <= 4194304 ->
  let off := (b0 + 256 * b1) mod sn in let newn := newn_of mode off sn in
  (* exit A: a cap refuses: the reload block, s11 = x27 still *)
  (forall (y10 y11 y18 y21 : word), (65536 < newn \/ 4194304 < mv_live v + (newn + 16)) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) y10 y11 x12 (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 1)
                          (Z_to_bv 64 mask) (Z_to_bv 64 b2) x17 y18
                          (Z_to_bv 64 kind) (Z_to_bv 64 sn) y21 (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs))) ->
  (* exit B: at malloc's entry with a0 = newn + 16, ra = target_run+0x298c, the three saves done *)
  (forall (m' : word -> option byte) (y11 : word), newn <= 65536 -> mv_live v + (newn + 16) <= 4194304 ->
     rw_cells psegs m' (SPF + 56) [C8 (Z_to_bv 64 b2); C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
     munch [(SPF + 56, SPF + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_MALLOC) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 (newn + 16)) y11 x12
                          (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 1) (Z_to_bv 64 mask) (Z_to_bv 64 b2) x17 (Z_to_bv 64 newn)
                          (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (newn + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 RMALLOC_SYM) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 b0) x11 x12 (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 1)
                       (Z_to_bv 64 mask) (Z_to_bv 64 b2) x17 x18
                       (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 1) (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                       (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_M2B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SV KFR KIR PR SNR MR B0 B1 B2 B3 MK LIVE. cbv zeta. intros KA KB. unf.
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  pose proof (munch_refl [(SPF + 56, SPF + 80)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* or a0 = o16 ; remu s6 = off *)
  zstep. rewrite (Z.mul_comm 256 b1). change 256 with (2 ^ 8) at 1. rewrite (lor_pow2 8 b0 b1) by lia.
  replace (b0 + b1 * 2 ^ 8) with (b0 + 256 * b1) by lia. rewrite ?(Z.mul_comm b1 256).
  pose proof (Z.mod_pos_bound (b0 + 256 * b1) sn ltac:(lia)) as OFR.
  zstep. rewrite remu_lit by lia. set (off := (b0 + 256 * b1) mod sn) in *.
  (* beq mode,1 *)
  zstep.
  assert (JN : forall y18v : Z, y18v = newn_of mode off sn ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (256 * b3)) (Z_to_bv 64 (b0 + 256 * b1)) x11 x12 (Z_to_bv 64 (256 * b1)) (Z_to_bv 64 1)
                       (Z_to_bv 64 mask) (Z_to_bv 64 b2) x17 (Z_to_bv 64 y18v)
                       (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 1) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 mode) (Z_to_bv 64 P_FNV_BASIS)
                       (Z_to_bv 64 p) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x2954))) fc None m (seg_rom psegs))).
  2:{ destruct (Z.eq_dec mode 1) as [M1|MN1].
      - br_t Br. clear Br. (* seqz ; add *) zstep. zstep. apply JN. unfold newn_of. rewrite M1, Z.eqb_refl.
        destruct (Z.eqb_spec off 0) as [O0|ON0]; destruct (Z.ltb_spec off 1); cbn [Z.b2z]; lia.
      - br_f Br. clear Br. (* mv s2,s4 ; j *) zstep. zstep. apply JN. unfold newn_of. rewrite (proj2 (Z.eqb_neq mode 1) MN1). reflexivity. }
  intros newn EN.
  assert (NR : 0 <= newn < 2^64) by (rewrite EN; unfold newn_of; destruct (mode =? 1); [destruct (off =? 0)|]; lia).
  rewrite <- EN in KA, KB.
  (* lui 0x10 ;           ,newn -> +0x2960 | j SKIP *)
  zstep. zstep. destruct (Z.lt_ge_cases 65536 newn) as [C1|C1].
  { br_f Br. clear Br. zstep. eapply KA. left. exact C1. }
  br_t Br. clear Br.
  (* ld live ; addi s5 = newn+16 ; add ; lui 0x400 ; bgeu -> +0x2978 | j SKIP *)
  vat_open V. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases 4194304 (mv_live v + (newn + 16))) as [C2|C2].
  { br_f Br. clear Br. zstep. eapply KA. right. exact C2. }
  br_t Br. clear Br.
  (* sd a6,56 ; sd a5,64 ; sd s8,72 ; mv a0,s5 ; jal tramp ; j malloc *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply KB; [exact C1| exact C2| exact SV| exact MU| exact WM| exact MI].
Qed.

(*                       r2 PLAIN ARM 8 (OP_DEF_HEADER), the MACHINE PIECES of the arm's head,                 11-15 texts
   D17b/DP/Sp/P_dhdrO_head.v (dh_s0, dh_s1, dh_land), P_dhdrO_scan.v (dh_s2) and P_dhdrO_grant.v (dh_s3, dh_s4) (w2 plain
   sources,       ) to the frozen r2 pin (api r2         ,             plain         ), symbol plus offset only.
   r2 listing (                            ):
     +0xf30 sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def                                   (dh_s0)
     +0xf40 li s11,2 ; bnez a0 ; NULL: j +0x3ac4 ; mv s4,a0 ; ld a0,280(sp) ; and a1,a0,256 ; li s8,0 ; bnez a1 ;
            clear: j +0x3278 ; and a0,a0,240 ; li a1,80 ; bgeu a0,a1 ; below: j +0x3278 ; mv a0,s4 ; jal deflateReset  (dh_s1)
     +0xf7c beqz a0 ; rc <> 0: j +0x3ac4 ; ld a0,280(sp) ; and a0,a0,-257 ; li a2,16 ; add a1,sp,728 ; (+0xf94 loop)   (dh_s2)
     +0x3ac4 ld s8,256(sp) (the band's PDSL_STATICS) ; add s4,sp,712 ; on to P_ACCT (+0x3acc)                     (dh_land)
     +0x3278 ld a0,704(sp) (live) ; lui a1,        ; ld a2,200(sp) (ZCAP_80) ; add a0,a2,a0 ; add a0,a0,-32 ;
             addw a1,a1,-1 ; bltu a0,a1 -> +0x3ac4 ; li a0,96 ; li s1,96 ; jal tramp_alloc_raw_malloc            (dh_s3)
     +0x32a0 beqz a0 -> +0x3ac4 ; mv s0,a0 ; li a2,96 ; li a1,0 ; jal memset ;
     +0x32b4 ld a0,696(sp) ; sd s1,8(s0) ; sd a0,0(s0) ; ld a0,704(sp) ; lw a2,1100(sp) ; add a0,a0,96 ;
             sd s0,696(sp) ; sd a0,704(sp) ; (+0x32d4 the first reader)                                          (dh_s4)
     tramp_alloc_raw_malloc+0x0 j malloc                                                                          (dh_tramp)
   r2 register roles (11-15 in brackets): the stream s4 [s5], rewound s8 [s4], the block s0 [s8], 96 in s1 [s0]; hn at
   SPF+280 [296]; V at SPF+520 [536]; the landing +0x3ac4 reloads s8 / s4 from the band / sp [li s8,1 ; add s5,sp,728].
   RAW MACHINE LEVEL: closed lemmas, no Section, no hypothesis. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P8_ENTRY : Z := (addr! (AddrP.f_target_run + 0xf30)).     (** = P_ARM_ENTRY 8 *)
Definition P8_RET_WD : Z := (addr! (AddrP.f_target_run + 0xf40)).    (** ra of the jal want_def *)
Definition P8_RET_RS : Z := (addr! (AddrP.f_target_run + 0xf7c)).    (** ra of the jal deflateReset *)
Definition P8_LOOP : Z := (addr! (AddrP.f_target_run + 0xf94)).      (** the inlined dsl_hset (K_DEF) loop head *)
Definition P8_GRANT : Z := (addr! (AddrP.f_target_run + 0x3278)).    (** the header's grant: the live-cap compare *)
Definition P8_LAND : Z := (addr! (AddrP.f_target_run + 0x3ac4)).     (** the landing: ld s8,256(sp) ; add s4,sp,712 *)
Definition P8_RET_MAL : Z := (addr! (AddrP.f_target_run + 0x32a0)).  (** ra of the jal tramp_alloc_raw_malloc *)
Definition P8_RET_MS : Z := (addr! (AddrP.f_target_run + 0x32b4)).   (** ra of the jal memset *)
Definition P8_RD0 : Z := (addr! (AddrP.f_target_run + 0x32d4)).      (** the first operand's reader *)

Lemma P8_ENTRY_arm : P8_ENTRY = P_ARM_ENTRY 8.
Proof. vm_compute. reflexivity. Qed.

(** +0xf30: n := 0 at sp + 280 ; want_def(V, &n) *)
Lemma dh_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P8_ENTRY, P8_RET_WD in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xf40: back from want_def (a0 = the stream word pv; hn at sp + 280): s11 := 2 ; the NULL test ; s4 := pv ; the
    DEF_USED bit (0x100) and the window nibble (hn & 0xf0 against 80) ; s8 := 0 ; the dispatch: the landing (NULL), the
    grant (no reset), or deflateReset(pv). No memory is written. *)
Lemma dh_s1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (* NULL: s11 = 2, the landing *)
  (pv = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
         F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs))) ->
  (* no reset: the grant, s8 = 0, s4 = the stream *)
  (forall (z10 z11 : word),
     pv <> 0 -> (Z.land hnv 256 = 0 \/ Z.land hnv 240 < 80) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pv) x21 x22 x23 (Z_to_bv 64 0) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P8_GRANT) fc None m (seg_rom psegs))) ->
  (* the reset: deflateReset(pv), s8 = 0, s4 = the stream *)
  (forall (z11 : word),
     pv <> 0 -> Z.land hnv 256 <> 0 -> 80 <= Z.land hnv 240 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_RS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) z11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pv) x21 x22 x23 (Z_to_bv 64 0) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_deflateReset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR HNR MI HN KS KG KR.
  unfold P8_RET_WD, P8_RET_RS, P8_GRANT, P8_LAND in *.
  pose proof (zr_land_lit hnv 256 ltac:(lia)) as R1. pose proof (zr_land_lit hnv 240 ltac:(lia)) as R2.
  unfold inr64 in R1, R2.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. clear B1.
    (* j +0x3ac4 *)
    zstep.
    apply KS. reflexivity.
  - br_t B1. clear B1.
    (* mv s4,a0 ; ld a0,280(sp) ; and a1,a0,256 ; li s8,0 ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (Z.land hnv 256) 0) as [U0|U1].
    + br_f B2. clear B2.
      (* j +0x3278 *)
      zstep.
      eapply KG; [exact PNZ | left; exact U0].
    + br_t B2. clear B2.
      (* and a0,a0,240 ; li a1,80 ; bgeu a0,a1 *)
      zstep. zstep. zstep.
      destruct (Z_lt_le_dec (Z.land hnv 240) 80) as [W0|W1].
      * br_f B3. clear B3.
        (* j +0x3278 *)
        zstep.
        eapply KG; [exact PNZ | right; exact W0].
      * br_t B3. clear B3.
        (* mv a0,s4 ; jal deflateReset *)
        zstep. zstep.
        eapply KR; [exact PNZ | exact U1 | exact W1].
Qed.

(** (P_dhdrO_scan.land64_nz8) *)
Lemma land64_nz8 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** (P_dhdrO_scan.land_m257) the machine's mask (the 64-bit word of -257) and the model's (Z.lnot DEF_USED) agree *)
Lemma land_m257 : forall h, 0 <= h < 2^64 -> Z.land h 18446744073709551359 = Z.land h (-257).
Proof.
  intros h H.
  assert (E : Z.land h (Z.ones 64) = h) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- E at 2. rewrite <- Z.land_assoc.
  change (Z.land (Z.ones 64) (-257)) with 18446744073709551359. reflexivity.
Qed.

(** +0xf7c: back from deflateReset (a0 = rc): rc <> 0: the landing ; rc = 0: n' := hn & ~0x100 in a0, the scan's
    registers, on to the loop head. No memory is written. *)
Lemma dh_s2 : forall (Q : machine_state -> Prop) (SP rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C8 (Z_to_bv 64 hnv)] ->
  (* the reset failed: the landing *)
  (rcz <> 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs))) ->
  (* rc = 0: the scan's loop head *)
  (rcz = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.land hnv (-257))) (Z_to_bv 64 (SP + 728))
                    (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 P8_LOOP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_RS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HNR MI HN K1 K0.
  unfold P8_RET_RS, P8_LAND, P8_LOOP in *.
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B1. clear B1.
    (* ld a0,280(sp) ; and a0,a0,-257 ; li a2,16 ; add a1,sp,728 *)
    zstep. zstep. zstep. zstep.
    rewrite ?land_m257 by lia.
    apply K0. reflexivity.
  - pose proof (land64_nz8 rcz ltac:(lia) RNZ) as LNZ. pose proof (Z.land_nonneg rcz 18446744073709551615) as LNN.
    br_f B1. clear B1.
    (* j +0x3ac4 *)
    zstep.
    apply K1. exact RNZ.
Qed.

(** +0x3ac4: the landing of every way out of arm 8: s8 := the band's PDSL_STATICS (SPF+256) ; s4 := sp + 712 ; on to the
    shared accounting tail P_ACCT (+0x3acc) *)
Lemma dh_land : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> PCONSTS m SP k af rep ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 (SP + P_VH_OFF)) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI BD K. unfold P8_LAND, P_ACCT, P_VH_OFF in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in BD. destruct BD as [BD BP].
  zstep. zstep.
  exact K.
Qed.

(** (P_dhdrO_grant.zero_block_split80h) the fresh zeroed 96-byte block as two header words + the 80-byte payload *)
Lemma zero_block_split80h : forall m A,
  rw_cells psegs m A [CB 96 (repeat (Z_to_bv 8 0) 96)] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB 80 (repeat (Z_to_bv 8 0) 80)].
Proof.
  intros m A H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB 80 (repeat (Z_to_bv 8 0) 80)])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; reflexivity.
    - reflexivity.
    - reflexivity. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** +0x3278: the live-cap compare of the inlined dsl_zalloc (96 = 80 + 16) ; a0 := 96 ; s1 := 96 ; the call of
    tramp_alloc_raw_malloc. The cap's refusal goes to the arm's landing. *)
Lemma dh_s3 : forall (Q : machine_state -> Prop) (SP af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> PCONSTS m SP k af rep -> mv_live v <= 4194304 ->
  (* exit R: the live cap refuses: the arm's landing *)
  (forall (y10 y11 y12 : word), 4194304 < mv_live v + 96 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs))) ->
  (* exit M: at tramp_alloc_raw_malloc's entry with a0 = 96, s1 = 96 *)
  (forall (y11 y12 : word), mv_live v + 96 <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_MAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 96) (Z_to_bv 64 96) y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_GRANT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF BD LIVE KR KM.
  unfold P8_GRANT, P8_RET_MAL, P8_LAND in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, ZCAP_80, ZCAP_CMP in BD. destruct BD as [BD BP].
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  (* ld a0,704(sp) ; lui a1 ; ld a2,200(sp) ; add a0,a2,a0 ; add a0,a0,-32 ; addw a1,a1,-1 ; bltu a0,a1 *)
  vat_open V. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  if_cases B1; zify_cond B1; change 18446744073709551615 with (Z.ones 64) in B1; rewrite ?Z.land_ones in B1 by lia.
  - assert (C : 4194304 < mv_live v + 96) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    eapply KR. exact C.
  - assert (C : mv_live v + 96 <= 4194304) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    (* li a0,96 ; li s1,96 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep.
    eapply KM. exact C.
Qed.

(** tramp_alloc_raw_malloc+0x0: j malloc (the 4-byte trampoline) *)
Lemma dh_tramp : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_malloc) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI K.
  zstep.
  exact K.
Qed.

Definition P_MEMSET : Z := AddrP.f_memset.

(** (P_libwrap.memset_postZ / memset_specZ, restated over the r2-built F_memset.memset_spec) *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 P_MEMSET) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** +0x32a0: back from malloc (a0 = the block A, or 0): the NULL test ; memset(A, 0, 96) ; the block's two header words
    and V's arena / live ; a2 := nbits (the first reader's test). The NULL way out goes to the arm's landing. *)
Lemma dh_s4 : forall (Q : machine_state -> Prop) (SP A : Z) (v : vmc) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= A < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> flag_ok v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB 96 junk] /\ A + 96 <= SP) ->
  (* exit G: no grant: the arm's landing, every register as it came *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_MAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 96) (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_LAND) fc None m (seg_rom psegs))) ->
  (* exit H: at the first reader: s0 = the block A (the header is A + 16, zeroed), a2 = nbits *)
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + 96)) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 96); CB 80 (repeat (Z_to_bv 8 0) 80)] ->
     munch [(A, A + 96); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_MS) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 96) (Z_to_bv 64 (mv_live v + 96)) y11
                      (Z_to_bv 64 (mv_nbits v)) y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P8_RD0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P8_RET_MAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 96) (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RET_MAL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AR V WF FOK MI BLK KG KH.
  unfold P8_RET_MAL, P8_RET_MS, P8_RD0, P8_LAND, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA. destruct FOK as [Rb Rn].
  (* beqz a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. br_t B0. clear B0. apply KG. reflexivity. }
  br_f B0. clear B0.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + 96); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s0,a0 ; li a2,96 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 96); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_split80h _ A POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s1,8(s0) ; sd a0,0(s0) ; ld a0,704(sp) ; lw a2,1100(sp) ; add a0,a0,96 ; sd s0,696(sp) ; sd a0,704(sp) *)
  zstep. zstep. zstep. zstep. zstep. rewrite (sx32_small (mv_nbits v)) by lia. zstep. zstep. zstep.
  eapply KH; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 96)] [CB 80 (repeat (Z_to_bv 8 0) 80)])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption.
Qed.

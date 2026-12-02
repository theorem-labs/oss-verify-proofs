(*                      (api r2          UBSAN, pin                     , lps         ): THE MACHINE SEGMENTS of r2 UBSan
   arm 8 [def_header], target_run+0x164c .. target_run+0x1808, between its calls (want_def, deflateReset, dsl_hset,
   dsl_zalloc x2, dsl_flag x6, dsl_u32, dsl_u8 x2, dsl_take, memcpy, dsl_cstr x2, deflateSetHeader, dsl_note), each from a
   cut point (the entry, or a call's return address) to the next call or to the jump target_run+0x256c into the accounting
   tail (SegUA08.U_A08_tail.tail_fromJ).                 11-15 plain segments                           (dh_s0, dh_s1),
   P_dhdrO_scan.v (dh_s2), P_dhdrO_xtr.v (dh_x0..dh_x3), P_dhdrO_nm.v (dh_n0, dh_n1, dh_c0, dh_c1, dh_j0, dh_j1) with the
   r2 UBSan frame (hn at SPF+264, V at SPF+504, n at SPF+1152, s10 = rc, s7 = the stream, s0 = the gz_header) and the
   UBSan shape (the readers are calls; the UBSan alignment guard on the header pointer, target_run+0x16d8, is not taken
   for an 8-aligned header: its trap target target_run+0x2c80 is never reached).
   RAW MACHINE LEVEL: no model, no invariant, no Section hypothesis. Helper lemmas copied under RULING     (sources named). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_tail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** cut points (symbol plus offset)                                   *)
(* ===================================================================== *)
Definition U8_ENTRY   : Z := (addr! (AddrU.f_target_run + 0x164c)).   (** op-table word 8 *)
Definition U8_RET_WD  : Z := (addr! (AddrU.f_target_run + 0x165c)).   (** ra of jal want_def *)
Definition U8_RET_RS  : Z := (addr! (AddrU.f_target_run + 0x1690)).   (** ra of jal deflateReset *)
Definition U8_RET_HS  : Z := (addr! (AddrU.f_target_run + 0x16b4)).   (** ra of jal dsl_hset *)
Definition U8_GRANT   : Z := (addr! (AddrU.f_target_run + 0x16b8)).   (** the header's grant *)
Definition U8_RET_Z1  : Z := (addr! (AddrU.f_target_run + 0x16c4)).   (** ra of the grant's jal dsl_zalloc *)
Definition U8_RET_F1  : Z := (addr! (AddrU.f_target_run + 0x16d8)).   (** ra of jal dsl_flag (text) *)
Definition U8_RET_U32 : Z := (addr! (AddrU.f_target_run + 0x16f0)).   (** ra of jal dsl_u32 (time) *)
Definition U8_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x16fc)).   (** ra of jal dsl_u8 (os) *)
Definition U8_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x1708)).   (** ra of jal dsl_u8 (xflags) *)
Definition U8_RET_F2  : Z := (addr! (AddrU.f_target_run + 0x1714)).   (** ra of jal dsl_flag (hcrc) *)
Definition U8_RET_F3  : Z := (addr! (AddrU.f_target_run + 0x1720)).   (** ra of jal dsl_flag (the extra's flag) *)
Definition U8_RET_TK  : Z := (addr! (AddrU.f_target_run + 0x1738)).   (** ra of jal dsl_take *)
Definition U8_RET_Z2  : Z := (addr! (AddrU.f_target_run + 0x1754)).   (** ra of the extra's jal dsl_zalloc (dsl_dup inlined) *)
Definition U8_RET_MC  : Z := (addr! (AddrU.f_target_run + 0x1770)).   (** ra of jal memcpy (also the n = 0 join) *)
Definition U8_NMF     : Z := (addr! (AddrU.f_target_run + 0x177c)).   (** the name's flag *)
Definition U8_RET_F4  : Z := (addr! (AddrU.f_target_run + 0x1784)).   (** ra of jal dsl_flag (name) *)
Definition U8_RET_C1  : Z := (addr! (AddrU.f_target_run + 0x1790)).   (** ra of the name's jal dsl_cstr *)
Definition U8_CMF     : Z := (addr! (AddrU.f_target_run + 0x1794)).   (** the comment's flag *)
Definition U8_RET_F5  : Z := (addr! (AddrU.f_target_run + 0x179c)).   (** ra of jal dsl_flag (comment) *)
Definition U8_RET_C2  : Z := (addr! (AddrU.f_target_run + 0x17b4)).   (** ra of the comment's jal dsl_cstr *)
Definition U8_SETH    : Z := (addr! (AddrU.f_target_run + 0x17b8)).   (** the call of deflateSetHeader *)
Definition U8_RET_SH  : Z := (addr! (AddrU.f_target_run + 0x17c4)).   (** ra of jal deflateSetHeader *)
Definition U8_RET_NT  : Z := (addr! (AddrU.f_target_run + 0x1800)).   (** ra of jal dsl_note *)
Definition U8_FMT     : Z := AddrU.a_target_run_43.                   (** "def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d\n" *)

(* ===================================================================== *)
(** ** pure facts (RULING      copied under their 11-15 names)           *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_resetO_head.v:44 *)
Lemma rw_cells_C8_lo : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (Z.shiftr v 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite CellBridge.le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
(** 11-15 D17b/DP/Sp/P_resetO_head.v:392 *)
Lemma land64_nz15 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
(** 11-15 D17b/DP/Sp/P_dhdrO_nm.v:28 *)
Lemma wb_of_lbu64 : forall hnv, bv_unsigned (Z_to_bv 8 hnv) + -64 = DslZlib.WB_OF hnv.
Proof.
  intros hnv. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  lia.
Qed.
(** 11-15 D17b/DP/Sp/P_dhdrO_nm.v:36, :41 *)
Lemma snez_ptrO : forall q, 0 <= q < 2^64 -> Z.b2z (0 <? Z.land q 18446744073709551615) = (if q =? 0 then 0 else 1).
Proof.
  intros q Hq. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  destruct (Z.eqb_spec q 0) as [->|NE]; [reflexivity|]. destruct (Z.ltb_spec 0 q); [reflexivity| lia].
Qed.
Lemma snez_ptrO2 : forall q, 0 <= q < 2^64 -> Z.b2z (0 <? q) = (if q =? 0 then 0 else 1).
Proof.
  intros q Hq. destruct (Z.eqb_spec q 0) as [->|NE]; [reflexivity|]. destruct (Z.ltb_spec 0 q); [reflexivity| lia].
Qed.
(** 11-15 D17b/DP/Sp/P_dhdrO_mem.v:26: the struct's 44 middle bytes (at h + 24) as typed cells *)
Definition midT (ex xl nm cm : Z) : list cell :=
  [C8 (Z_to_bv 64 ex); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 nm); C4 (Z_to_bv 64 0);
   CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 cm); C4 (Z_to_bv 64 0)].

(** dsl.c's [hn & ~(size_t)DEF_USED] as the stepper leaves it ([and a4,a0,-257]) *)
Lemma land_not256 : forall h, 0 <= h < 2^64 -> Z.land h 18446744073709551359 = Z.land h (Z.lnot 256).
Proof.
  intros h Hh. assert (E : 18446744073709551359 = Z.land (Z.ones 64) (Z.lnot 256)) by reflexivity.
  rewrite E, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(** a branch whose side lia decides (11-15 P_dhdrO_nm.v auto_br) *)
Local Ltac auto_br := let B := fresh "B" in first [br_t B; clear B | br_f B; clear B].

(* ===================================================================== *)
(** ** the head: hn := 0 ; want_def(V, &hn)                              *)
(* ===================================================================== *)
(** +0x164c: [sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def] *)
Lemma us0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U8_ENTRY, U8_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x165c: back from want_def (a0 = the stream word pv; hn at sp + 264): [li s10,2 ; bnez a0] ; NULL: [j +0x256c] ;
    else [mv s7,a0 ; ld a0,264(sp) ; and a1,a0,256 ; li s4,0 ; beqz a1 -> grant ; and a0,a0,240 ; li a1,80 ;
    bltu a0,a1 -> grant ; mv a0,s7 ; jal deflateReset]. No memory is written. *)
Lemma us1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (pv = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs))) ->
  (forall (z10 z11 : word),
     pv <> 0 -> (Z.land hnv 256 = 0 \/ Z.land hnv 240 < 80) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 z10 z11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 0) x21 x22 (Z_to_bv 64 pv) x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U8_GRANT) fc None m (seg_rom psegs))) ->
  (forall (z11 : word),
     pv <> 0 -> Z.land hnv 256 <> 0 -> 80 <= Z.land hnv 240 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_RS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) z11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 0) x21 x22 (Z_to_bv 64 pv) x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateReset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR HNR MI HN KS KG KR.
  unfold U8_RET_WD, U8_RET_RS, U8_GRANT, U_TAILJ in *.
  pose proof (zr_land_lit hnv 256 ltac:(lia)) as R1. pose proof (zr_land_lit hnv 240 ltac:(lia)) as R2.
  unfold inr64 in R1, R2.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. clear B1.
    zstep.   (* j +0x256c *)
    apply KS. reflexivity.
  - br_t B1. clear B1.
    (* mv s7,a0 ; ld a0,264(sp) ; and a1,a0,256 ; li s4,0 ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (Z.land hnv 256) 0) as [U0|U1].
    + br_t B2. clear B2.
      eapply KG; [exact PNZ | left; exact U0].
    + br_f B2. clear B2.
      (* and a0,a0,240 ; li a1,80 ; bltu a0,a1 *)
      zstep. zstep. zstep.
      destruct (Z_lt_le_dec (Z.land hnv 240) 80) as [W0|W1].
      * br_t B3. clear B3.
        eapply KG; [exact PNZ | right; exact W0].
      * br_f B3. clear B3.
        (* mv a0,s7 ; jal deflateReset *)
        zstep. zstep.
        eapply KR; [exact PNZ | exact U1 | exact W1].
Qed.

(** +0x1690: back from deflateReset (a0 = rc): [beqz a0 -> +0x1698 ; j +0x256c] ; +0x1698: [ld a0,264(sp) ;
    and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s7 ; mv a3,s7 ; jal dsl_hset] *)
Lemma us2 : forall (Q : machine_state -> Prop) (SP rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_HS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3) x23 x23
                    (Z_to_bv 64 (Z.land hnv (Z.lnot 256))) x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_hset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_RS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RCR HNR MI HN KS KH.
  unfold U8_RET_RS, U8_RET_HS, U_TAILJ in *.
  zstep.   (* beqz a0 *)
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. auto_br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_not256 hnv HNR).
    first [ apply KH; reflexivity
          | lazymatch goal with |- ?G => fail 1 "us2: the hset call state is" G end ].
  - auto_br.
    zstep.   (* j +0x256c *)
    apply KS. exact RNZ.
Qed.

(** +0x16b4: back from dsl_hset: [li s4,1] ; on to the grant *)
Lemma us3 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_GRANT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_HS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U8_RET_HS, U8_GRANT in *.
  zstep. exact K.
Qed.

(** +0x16b8: the grant: [add a0,sp,504 ; li a1,80 ; jal dsl_zalloc] *)
Lemma us4 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_Z1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 80)
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_GRANT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U8_GRANT, U8_RET_Z1 in *.
  zstep. zstep. zstep. exact K.
Qed.

(** +0x16c4: back from the grant's dsl_zalloc (a0 = h): [bnez a0 -> +0x16cc ; j +0x256c] ; +0x16cc: [mv s0,a0 ;
    add a0,sp,504 ; jal dsl_flag] *)
Lemma us5 : forall (Q : machine_state -> Prop) (SP h : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= h < 2^64 ->
  (h = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs))) ->
  (h <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_F1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) x11
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 h) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_Z1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR KS KF. unfold U8_RET_Z1, U8_RET_F1, U_TAILJ in *.
  zstep.   (* bnez a0 *)
  destruct (Z.eq_dec h 0) as [HZ|HNZ].
  - subst h. auto_br. zstep. apply KS. reflexivity.
  - auto_br. zstep. zstep. zstep. apply KF. exact HNZ.
Qed.

(* ===================================================================== *)
(** ** the five header fields: text, time, os, xflags, hcrc               *)
(* ===================================================================== *)
(** +0x16d8: back from dsl_flag (a0 = text): [and a1,s0,7 ; beqz a1 -> +0x16e4 ; j <UBSan trap>] ; +0x16e4:
    [sw a0,0(s0) ; add a0,sp,504 ; jal dsl_u32] *)
Lemma us6 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> h mod 8 = 0 -> mem_inv psegs m ->
  rw_cells psegs m h [C4 w] ->
  (forall (m' : word -> option byte) (y11 : word),
     rw_cells psegs m' h [C4 y] -> munch [(h, h + 4)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_U32) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) y11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u32) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_F1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB HA MI W K. unfold U8_RET_F1, U8_RET_U32 in *.
  pose proof (munch_refl [(h, h + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land7_mod8 h ltac:(lia) HA) as L7.
  zstep. zstep. rewrite ?L7. auto_br.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x16f0: back from dsl_u32 (a0 = time): [sd a0,8(s0) ; add a0,sp,504 ; jal dsl_u8] *)
Lemma us7 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (h + 8) [C8 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 8) [C8 y] -> munch [(h + 8, h + 16)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_U32) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB MI W K. unfold U8_RET_U32, U8_RET_U8A in *.
  pose proof (munch_refl [(h + 8, h + 16)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x16fc: back from dsl_u8 (a0 = os): [sw a0,20(s0) ; add a0,sp,504 ; jal dsl_u8] *)
Lemma us8 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (h + 20) [C4 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 20) [C4 y] -> munch [(h + 20, h + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_U8A) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB MI W K. unfold U8_RET_U8A, U8_RET_U8B in *.
  pose proof (munch_refl [(h + 20, h + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1708: back from dsl_u8 (a0 = xflags): [sw a0,16(s0) ; add a0,sp,504 ; jal dsl_flag] *)
Lemma us9 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (h + 16) [C4 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 16) [C4 y] -> munch [(h + 16, h + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_F2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_U8B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB MI W K. unfold U8_RET_U8B, U8_RET_F2 in *.
  pose proof (munch_refl [(h + 16, h + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1714: back from dsl_flag (a0 = hcrc): [sw a0,68(s0) ; add a0,sp,504 ; jal dsl_flag] *)
Lemma us10 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (h + 68) [C4 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 68) [C4 y] -> munch [(h + 68, h + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_F3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 (SP + 504)) x11
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_F2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB MI W K. unfold U8_RET_F2, U8_RET_F3 in *.
  pose proof (munch_refl [(h + 68, h + 72)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** the extra field: take, dup (inlined: cap test, dsl_zalloc, memcpy) *)
(* ===================================================================== *)
(** +0x1720: back from dsl_flag (a0 = the extra's flag fe): [beqz a0 -> +0x177c] ; else [sd zero,1152(sp) ; add a0,sp,504 ;
    li a1,256 ; add a2,sp,1152 ; jal dsl_take] *)
Lemma us11 : forall (Q : machine_state -> Prop) (SP fe : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= fe < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C8 w0] ->
  (fe = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U8_NMF) fc None m (seg_rom psegs))) ->
  (forall (m' : word -> option byte),
     fe <> 0 -> rw_cells psegs m' (SP + 1152) [C8 (Z_to_bv 64 0)] -> munch [(SP + 1152, SP + 1160)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_TK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 256)
                      (Z_to_bv 64 (SP + 1152)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_take) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fe) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_F3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR MI W0 KN KT. unfold U8_RET_F3, U8_RET_TK, U8_NMF in *.
  pose proof (munch_refl [(SP + 1152, SP + 1160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep.   (* beqz a0 *)
  destruct (Z.eq_dec fe 0) as [FZ|FNZ].
  - subst fe. auto_br. apply KN. reflexivity.
  - auto_br. zstep. zstep. zstep. zstep. zstep.
    eapply KT; eassumption.
Qed.

(** +0x1738: back from dsl_take (a0 = lit; n at sp + 1152): [ld s1,1152(sp) ; lui a1,0x10 ; bltu a1,s1 -> +0x177c ;
    mv s2,a0 ; add a0,sp,504 ; mv a1,s1 ; jal dsl_zalloc] *)
Lemma us12 : forall (Q : machine_state -> Prop) (SP n : Z) (lit : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C8 (Z_to_bv 64 n)] ->
  (forall (z11 : word), 65536 < n ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) lit z11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U8_NMF) fc None m (seg_rom psegs))) ->
  (n <= 65536 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_Z2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 n)
                    x12 x13 x14 x15 x16 x17 lit x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 lit x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_TK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR MI W KX KZ. unfold U8_RET_TK, U8_RET_Z2, U8_NMF in *.
  zstep. zstep. zstep.   (* ld s1 ; lui a1 ; bltu a1,s1 *)
  destruct (Z_lt_le_dec 65536 n) as [BIG|SM].
  - auto_br. eapply KX. exact BIG.
  - auto_br. zstep. zstep. zstep. zstep. apply KZ. exact SM.
Qed.

(** +0x1754: back from the extra's dsl_zalloc (a0 = q; s1 = n; s2 = lit): [beqz a0 -> +0x177c ; mv s3,a0 ;
    beqz s1 -> +0x1770 ; mv a0,s3 ; mv a1,s2 ; mv a2,s1 ; jal memcpy] *)
Lemma us13 : forall (Q : machine_state -> Prop) (SP q n : Z) (lit : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= q < 2^64 -> 0 <= n < 2^64 ->
  (q = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    lit x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U8_NMF) fc None m (seg_rom psegs))) ->
  (q <> 0 -> n = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                    lit (Z_to_bv 64 q) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U8_RET_MC) fc None m (seg_rom psegs))) ->
  (q <> 0 -> n <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_MC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 q) lit (Z_to_bv 64 n)
                    x13 x14 x15 x16 x17 lit (Z_to_bv 64 q) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   lit x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_Z2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros QR NR K0 KN KM. unfold U8_RET_Z2, U8_RET_MC, U8_NMF in *.
  zstep.   (* beqz a0 *)
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  - subst q. auto_br. apply K0. reflexivity.
  - auto_br. zstep. zstep.   (* mv s3,a0 ; beqz s1 *)
    destruct (Z.eq_dec n 0) as [NZ|NNZ].
    + subst n. auto_br. apply KN; [exact QNZ| reflexivity].
    + auto_br. zstep. zstep. zstep. zstep. apply KM; [exact QNZ| exact NNZ].
Qed.

(** +0x1770: [ld a0,1152(sp) ; sd s3,24(s0) ; sw a0,32(s0)] ; on to the name's flag *)
Lemma us14 : forall (Q : machine_state -> Prop) (SP h n : Z) (s3 w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m (h + 24) [C8 w1; C4 w2] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 24) [C8 s3; C4 (Z_to_bv 64 n)] -> munch [(h + 24, h + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                      x18 s3 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U8_NMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 s3 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_MC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HB NR MI WN W K. unfold U8_RET_MC, U8_NMF in *.
  pose proof (munch_refl [(h + 24, h + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** the name and the comment                                          *)
(* ===================================================================== *)
(** +0x177c: [add a0,sp,504 ; jal dsl_flag] *)
Lemma us15 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_F4) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_NMF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U8_NMF, U8_RET_F4 in *.
  zstep. zstep. exact K.
Qed.

(** +0x1784: back from dsl_flag (a0 = fn): [beqz a0 -> +0x1794 ; add a0,sp,504 ; jal dsl_cstr] *)
Lemma us16 : forall (Q : machine_state -> Prop) (SP f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= f < 2^64 ->
  (f = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U8_CMF) fc None m (seg_rom psegs))) ->
  (f <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_C1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_cstr) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_F4) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR K0 KC. unfold U8_RET_F4, U8_RET_C1, U8_CMF in *.
  zstep.
  destruct (Z.eq_dec f 0) as [FZ|FNZ].
  - subst f. auto_br. apply K0. reflexivity.
  - auto_br. zstep. zstep. apply KC. exact FNZ.
Qed.

(** +0x1790: back from the name's dsl_cstr (a0 = the name): [sd a0,40(s0)] ; on to the comment's flag *)
Lemma us17 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < h -> h + 80 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (h + 40) [C8 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 40) [C8 y] -> munch [(h + 40, h + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U8_CMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_C1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros H0 HB MI W K. unfold U8_RET_C1, U8_CMF in *.
  pose proof (munch_refl [(h + 40, h + 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep.
  eapply K; eassumption.
Qed.

(** +0x1794: [add a0,sp,504 ; jal dsl_flag] *)
Lemma us18 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_F5) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_CMF) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U8_CMF, U8_RET_F5 in *.
  zstep. zstep. exact K.
Qed.

(** +0x179c: back from dsl_flag (a0 = fc): [li s11,1 ; add s6,sp,696 ; ld s3,224(sp) ; beqz a0 -> +0x17b8 ;
    add a0,sp,504 ; jal dsl_cstr] (s3, s6, s11 re-established: the basis from band B at SPF + 224) *)
Lemma us19 : forall (Q : machine_state -> Prop) (SP f basis : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= f < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 basis)] ->
  (f = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 basis) x20 x21 (Z_to_bv 64 (SP + 696)) x23 x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
         F (Z_to_bv 64 U8_SETH) fc None m (seg_rom psegs))) ->
  (f <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11
                    x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 basis) x20 x21 (Z_to_bv 64 (SP + 696)) x23 x24 x25 x26 (Z_to_bv 64 1)
                    x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_cstr) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_F5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR MI WB K0 KC. unfold U8_RET_F5, U8_RET_C2, U8_SETH in *.
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec f 0) as [FZ|FNZ].
  - subst f. auto_br. apply K0. reflexivity.
  - auto_br. zstep. zstep. apply KC. exact FNZ.
Qed.

(** +0x17b4: back from the comment's dsl_cstr (a0 = the comment): [sd a0,56(s0)] ; on to deflateSetHeader *)
Lemma us20 : forall (Q : machine_state -> Prop) (SP h : Z) (y w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < h -> h + 80 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (h + 56) [C8 w] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (h + 56) [C8 y] -> munch [(h + 56, h + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U8_SETH) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 y x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros H0 HB MI W K. unfold U8_RET_C2, U8_SETH in *.
  pose proof (munch_refl [(h + 56, h + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** deflateSetHeader, the note, the landing                           *)
(* ===================================================================== *)
(** +0x17b8: [mv a0,s7 ; mv a1,s0 ; jal deflateSetHeader] *)
Lemma us21 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_SH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x23 x8
                   x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_deflateSetHeader) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_SETH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U8_SETH, U8_RET_SH in *.
  zstep. zstep. zstep. exact K.
Qed.

(** +0x17c4: back from deflateSetHeader (a0 = rc): [mv s1,a0 ; lbu a0,264(sp) ; lw a3,32(s0) ; ld a1,40(s0) ; ld a5,56(s0) ;
    lw a6,68(s0) ; add a2,a0,-64 ; snez a4,a1 ; snez a5,a5 ; auipc a0 ; add a1,a0,<the format> ; add a0,sp,504 ;
    sd s1,0(sp) ; mv a7,s4 ; jal dsl_note] (11-15 P_dhdrO_nm.dh_j0) *)
Lemma us22 : forall (Q : machine_state -> Prop) (SP h rcz hnv ex xl nm cm hc : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < h -> h + 80 <= SP ->
  -2^31 <= rcz < 2^31 -> 0 <= xl < 2^31 -> 0 <= hc < 2^31 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] -> rw_cells psegs m SP [C8 w0] ->
  rw_cells psegs m (h + 24) (midT ex xl nm cm) -> rw_cells psegs m (h + 68) [C4 (Z_to_bv 64 hc)] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' SP [C8 (Z_to_bv 64 rcz)] -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
     rw_cells psegs m' (h + 24) (midT ex xl nm cm) -> rw_cells psegs m' (h + 68) [C4 (Z_to_bv 64 hc)] ->
     mem_inv psegs m' -> munch [(SP, SP + 8)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U8_RET_NT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) (Z_to_bv 64 rcz)
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U8_FMT) (Z_to_bv 64 (DslZlib.WB_OF hnv)) (Z_to_bv 64 xl)
                      (Z_to_bv 64 (if nm =? 0 then 0 else 1)) (Z_to_bv 64 (if cm =? 0 then 0 else 1)) (Z_to_bv 64 hc) x20
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 h) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_SH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB H0 HSP RC XLR HCR NMR CMR MI HN W0 HC HH K.
  unfold U8_RET_SH, U8_RET_NT, U8_FMT, midT in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; lbu a0,264(sp) *)
  zstep.
  pose proof (rw_cells_C8_lo _ _ _ HN) as HN1.
  zstep. clear HN1.
  (* lw a3,32(s0) ; ld a1,40(s0) ; ld a5,56(s0) ; lw a6,68(s0) *)
  zstep. rewrite (sx32_small xl) by lia. zstep. zstep. zstep. rewrite (sx32_small hc) by lia.
  (* add a2,a0,-64 ; snez a4,a1 ; snez a5,a5 *)
  zstep. rewrite ?wb_of_lbu64. zstep. zstep.
  rewrite ?(snez_ptrO nm NMR), ?(snez_ptrO cm CMR), ?(snez_ptrO2 nm NMR), ?(snez_ptrO2 cm CMR).
  (* auipc a0 ; add a1 = the format ; add a0,sp,504 ; sd s1,0(sp) ; mv a7,s4 ; jal dsl_note *)
  do 6 zstep.
  eapply K; [eassumption| exact HN| exact HC| exact HH| eassumption| exact MU| exact WM].
Qed.

(** +0x1800: back from dsl_note: [snez s10,s1 ; ld s8,136(sp) ; j +0x256c] (s8 = the statics, band A at SPF + 136) *)
Lemma us23 : forall (Q : machine_state -> Prop) (SP rcz sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 sv)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 sv) x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U8_RET_NT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC MI WS K. unfold U8_RET_NT, U_TAILJ in *.
  (* snez s10,s1 *)
  zstep.
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    assert (P : 0 < rcz mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.

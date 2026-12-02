(*                       ARM 22 (OP_INF_SYNC) of the r2 UBSAN target_run (api r2         , pin                     , lps         ):
   the row U_A22 statement D17b/DU/Tr2/Seg/U_A22.U_A22_stmt = arm_stmtPxB 22 over D17b/DU/Tr2/ArmStmtP, entry
   target_run+0x180c, exit P_ARM_EXIT = target_run+0x29a0 (through the shared accounting tail target_run+0x2944).
   Route (RULING R1,         UBSan section): the 11-15 plain proof w2 D17b/DP/Sp/P_syncO.v (sync_O) with its machine pieces
   P_syncO_head.v, ported by symbol + offset to the r2 UBSan values (the UBSan dsl_step is inlined in r2, so the arm has the plain
   shape). Every library fact the 11-15 proof took from the concrete librepP or from an unbuilt 11-15 lemma is a Section
   Hypothesis naming a published site (           , R3, R7,    ,    ); the list with 11-15 sources is at the Section below.
   Local helper lemmas:     (small pure lemmas of an unbuilt 11-15 module, same names where they have one).
   The machine walk (us22_s0 .. us22_s6; read off                        ubsan target_run, 46 own instructions; exits the shared
   accounting tail target_run+0x2944 with rc in s10 and op in s5, and an unimp trap at target_run+0x2c80 behind the stream word's
   8-alignment check, never taken):
     +0x180c add a0,sp,504 ; li a1,0 ; jal want_inf                                                        (us22_s0)
     +0x1818 li s10,2 ; bnez a0 ; [j +0x2944] ; ld a1,8(s8) ; bnez a1 ; [j +0x2944] ; mv s0,a0 ;
             add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                         (us22_s1)
     +0x1844 and a1,s0,7 ; beqz a1 ; [j +0x2c80] ; mv s1,a0 ; ld s8,136(sp) ; ld a0,8(s8) ; sw s1,8(s0) ;
             sd a0,0(s0) ; mv a0,s0 ; jal inflateSync                                                       (us22_s2)
     +0x186c lwu a4,8(s0) ; ld a5,16(s0) ; mv s2,a0 ; fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note (us22_s34)
     +0x1890 add a0,sp,504 ; mv a1,s0 ; jal note_msg                                                       (us22_s5)
     +0x189c sd zero,0(s0) ; sw zero,8(s0) ; snez s10,s2 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ;
             ld s3,224(sp) ; j +0x2944                                                                      (us22_s6)
   Against the r2 plain arm 22 (          P_A22_walk): no op-word spill (the UBSan tail folds the op from s5), the skip exits go
   straight to the tail with rc 2 in s10, s8 (statics) is live at entry and reloaded from band A @136 after stage_bytes, the
   alignment check, and s3 s4 s6 s7 s11 re-set before the tail. The note format is AddrU.a_target_run_44. *)
(* ==================================================================================================================== *)
(** ** Part 1: the machine walk, in its own import environment *)
(* ==================================================================================================================== *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_SY_ENTRY : Z := (addr! (AddrU.f_target_run + 0x180c)).       (** = P_ARM_ENTRY 22 *)
Definition U_SY_RET_WI : Z := (addr! (AddrU.f_target_run + 0x1818)).      (** ra of the jal want_inf *)
Definition U_SY_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x1844)).   (** ra of the jal stage_bytes *)
Definition U_SY_RET_SYNC : Z := (addr! (AddrU.f_target_run + 0x186c)).    (** ra of the jal inflateSync *)
Definition U_SY_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x1890)).    (** ra of the jal dsl_note *)
Definition U_SY_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x189c)).     (** ra of the jal note_msg *)
Definition U_SY_FMT : Z := AddrU.a_target_run_44.                          (** "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" *)

Lemma U_SY_ENTRY_arm : U_SY_ENTRY = P_ARM_ENTRY 22.
Proof. vm_compute. reflexivity. Qed.

(** +0x180c: want_inf(V, NULL) *)
Lemma us22_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_SY_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_want_inf) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_SY_ENTRY, U_SY_RET_WI, P_TR_FRAME in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1818: back from want_inf (a0 = the stream word): rc 2 into s10, the two NULL tests (s, sc_in), stage_bytes(V, sc_in, 8192,
    K_ZBUF) *)
Lemma us22_s1 : forall (Q : machine_state -> Prop) (SP pv scin : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= pv < 2^64 -> 0 <= scin < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 scin)] ->
  (* s = NULL: the accounting tail with rc 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_in = NULL: the accounting tail with rc 2 *)
  (pv <> 0 -> scin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 scin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> scin <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_SY_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 scin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2)
                      x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SCR MI SC KS0 KS1 KC.
  unfold U_SY_RET_WI, U_SY_RET_STAGE, P_ACCT, PDSL_STATICS, P_TR_FRAME in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SC by reflexivity.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2944 *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,8(s8) ; bnez a1 *)
    zstep. zstep.
    destruct (Z.eq_dec scin 0) as [DZ|DNZ].
    + subst scin. br_f B1. try clear B1. (* j +0x2944 *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* mv s0,a0 ; add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

(** +0x1844: back from stage_bytes (n in a0): the alignment check of s (never fails), s1 := n ; s8 := statics (band A) ;
    avail_in := n, next_in := sc_in ; jal inflateSync(s) *)
Lemma us22_s2 : forall (Q : machine_state -> Prop) (SP pv scin n : Z) (k : pconst) (af rp : Z) (ni ai : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 < pv -> pv + 16 <= 2^64 -> pv mod 8 = 0 -> 0 < scin < 2^64 -> 0 <= n < 2^32 ->
  mem_inv psegs m -> PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 scin)] ->
  rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' pv [C8 (Z_to_bv 64 scin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     munch [(pv + 8, pv + 12); (pv, pv + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_SY_RET_SYNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 0)
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateSync) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVH PV8 SCR NR MI ST SC NI AI K.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in ST. destruct ST as (STc & STa & STb).
  unfold U_SY_RET_STAGE, U_SY_RET_SYNC, PDSL_STATICS, P_TR_FRAME in *.
  pose proof (munch_refl [(pv + 8, pv + 12); (pv, pv + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SC by reflexivity.
  (* and a1,s0,7 ; beqz a1 *)
  zstep. zstep. rewrite (land7_mod8 pv) by lia. br_t B0. try clear B0.
  (* mv s1,a0 ; ld s8,136(sp) ; ld a0,8(s8) ; sw s1,8(s0) ; sd a0,0(s0) ; mv a0,s0 ; jal inflateSync *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact MU| exact WM|]; assumption.
Qed.

(** +0x186c: back from inflateSync (rc in a0): avail_in and total_in read back ; s2 := rc ; dsl_note(V, fmt, n, rc, left, tin) *)
Lemma us22_s34 : forall (Q : machine_state -> Prop) (SP pv left tin : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  0 < pv -> pv + 24 <= 2^64 -> 0 <= left < 2^32 -> 0 <= tin < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 left)] -> rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 tin)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_SY_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_SY_FMT)
                   n rc (Z_to_bv 64 left) (Z_to_bv 64 tin) x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_RET_SYNC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVH LR TR MI LC TC K. unfold U_SY_RET_SYNC, U_SY_RET_NOTE, U_SY_FMT, P_TR_FRAME in *.
  (* lwu a4,8(s0) *)
  zstep.
  replace (zx32 (Z_to_bv 64 left)) with (Z_to_bv 64 left) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  (* ld a5,16(s0) ; mv s2,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** +0x1890: back from the note: note_msg(V, s) *)
Lemma us22_s5 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_SY_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv) x12 x13 x14
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_SY_RET_NOTE, U_SY_RET_MSG, P_TR_FRAME in *.
  (* add a0,sp,504 ; mv a1,s0 ; jal note_msg *)
  do 3 zstep. exact K.
Qed.

Lemma snez_rc : forall rcz, -2^31 <= rcz < 2^31 -> Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  change 18446744073709551616 with (2 ^ 64).
  assert (0 < rcz mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcz 0).
    - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** +0x189c: back from note_msg: next_in := 0, avail_in := 0 ; s10 := (rc != 0) ; the loop registers s11 s6 s7 s4 s3 re-set (s3 from
    band B @224) ; j +0x2944 *)
Lemma us22_s6 : forall (Q : machine_state -> Prop) (SP pv rcz : Z) (k : pconst) (af rp : Z) (ni ai : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 ->
  0 < pv -> pv + 16 <= SP -> -2^31 <= rcz < 2^31 -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     munch [(pv, pv + 8); (pv + 8, pv + 12)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> PCONSTS m' SP k af rp ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 rcz) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25
                      (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U_SY_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVH RC MI ST NI AI K. unfold U_SY_RET_MSG, P_ACCT, P_VH_OFF, P_TR_FRAME in *.
  pose proof ST as ST0.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in ST. destruct ST as (STc & STa & STb).
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s0) ; sw zero,8(s0) ; snez s10,s2 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (snez_rc rcz RC).
  (* j +0x2944 *)
  zstep. eapply K; [| | exact MU| exact WM| |]; try assumption.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_VH_OFF. split; [| split]; assumption.
Qed.

(* ==================================================================================================================== *)
(** ** Part 2: the arm (imports of the relation level, then helpers and the Section) *)
(* ==================================================================================================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit Keeps F_fmt_fp_lib SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A22.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2 inflateSync_site_r2
     note_siteG_r2 note_msg_siteO_r2 LibRepCur_r2 LibRepMsg_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op22_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ==================================================================================================================== *)
(** ** Local helpers (   ) *)
(* ==================================================================================================================== *)

(** 11-15 D17b/DP/Sp/PA_sites.v:143 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

Section Frame.
  Context {rc : runConstT}.

  (** 11-15 D17b/DP/Sp/PA_hnO.v:42 *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v:67 *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** the five scratch bands lie outside V: they ride across a [presP F (winVP F)] (11-15 P_infO_lib.pscratch_W17's pattern) *)
  Lemma pscratch_winVP : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [| split; [| split; [| split]]].
    - exists scr. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S0| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
    - exists sc2. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S1| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
    - exists sc3. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S2| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
    - exists hl. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S3| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
    - exists loc. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S4| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
  Qed.

  (** a write inside a NON-SCRATCH arena block keeps every [presP]: the block is in the heap (below the stack floor, outside the
      image data, apart from the caller's blocks). The 11-15 proof made the same point through rpres_of_munch / presP_supd over
      the concrete slot block (P_syncO.v l.632-651, l.864-867, l.932). *)
  Lemma presP_heap_strmO : forall F st (LA LBL : list block) m m' (W : Z -> Prop) b l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In b (lib_arena LA) -> blk_addr b <= l -> h <= blk_addr b + blk_size b ->
    munch [(l, h)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st LA LBL m m' W b l h HP AOK Hb L1 H1 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P in ALO.
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient in HC. destruct HC as [[HS _]|[HC|[HC _]]].
    - lia.
    - destruct HC as (b' & Hb' & Hr).
      assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb').
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
      assert (NE : blk_id b' <> blk_id b).
      { exact (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; apply In_lib_arena; exact Hb)). }
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b' b HP Hb'L INb NE); lia.
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
  Qed.
End Frame.

(** a word cell determines its value (11-15 D17b/DP/Sp/A_stageO.v:61, :77) *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** the model's D-state steps (     11-15 D17b/DslSpec/ArmGrowP.v:38, :48; the segment-local 11-15 P_syncO.v l.196-215; and the
    11-15 PA_model.v:172, :183 / P_infO_lib.v:119 facts over the published note site's [vnote_d_r2]) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma forall_blk_remove_R0 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
Proof.
  intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
Qed.
(** (11-15 used LibRepP.brem_remove / NoDup_brem, which live in the concrete representation's module; proved here directly) *)
Lemma blk_remove_sub : forall b (bl : list (N * (bptr * Z))) x, In x (blk_remove b bl) -> In x bl.
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; intros x H; cbn in H; [exact H|].
  destruct (i =? b)%N; [right; exact H|]. destruct H as [<-|H]; [left; reflexivity| right; apply IH; exact H].
Qed.
Lemma nodup_blk_remove : forall b (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (blk_remove b bl)).
Proof.
  intros b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'|]. cbn. constructor; [| apply IH; exact H'].
  intros Hin. apply Hx. apply in_map_iff in Hin. destruct Hin as (y & Ey & Hy). rewrite <- Ey. apply in_map. exact (blk_remove_sub _ _ _ Hy).
Qed.
Lemma ids_ok_blk_remove_R0 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
Proof.
  intros b bl n [FA ND]. split; [apply forall_blk_remove_R0; exact FA|]. apply nodup_blk_remove. exact ND.
Qed.
Lemma ids_ok_fold_R0 : forall fr (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (fold_right blk_remove bl fr) n.
Proof. induction fr as [|b fr IH]; intros bl n H; cbn [fold_right]; [exact H| apply ids_ok_blk_remove_R0; apply IH; exact H]. Qed.
Lemma dinv_hook_R0 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hook_R0 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma vnote_d_r2_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_r2_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.
Lemma vnote_d_r2_pcfe : forall fold l (d : DS),
  d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l
  /\ d_h (vnote_d_r2 fold l d) = d_h d.
Proof. intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; cbn; repeat split; reflexivity. Qed.
Lemma pws_vnote_r2 : forall fold l v n e, pws (vnote_vmc_f_r2 fold l v n e) = pws v.
Proof. intros fold l v n e. unfold pws, vnote_vmc_f_r2, set_out. destruct v; reflexivity. Qed.

(** the r2 note line of arm 22 (dsl.c fa6ddf48 l.1413-1415; Op22_r2.op_inf_sync_r2): "inf_sync in=%lu rc=%d left=%lu tin=%lu\n",
    the 11-15 Printf_zfmts.ZF_inf_sync_in without " syncpt=%d" (r2 dropped inflateSyncPoint) *)
Definition ZF_inf_sync_in_r2 : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu" ++ [10] ++ [0].
Lemma zline_inf_sync_r2 : forall n rc left tin,
  0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= left < 2^64 -> 0 <= tin < 2^64 ->
  renders ZF_inf_sync_in_r2 [PA_lu n; PA_i rc; PA_lu left; PA_lu tin]
          (s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

Definition sync_line_r2 (n rc left tin : Z) : list Z :=
  s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ nl.
Lemma sync_line_r2_len : forall a b c d, 1 <= zlength (sync_line_r2 a b c d) <= 239.
Proof.
  intros a b c d. unfold sync_line_r2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (udecZ_length c) as L3. pose proof (udecZ_length d) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (sdecZ b). generalize dependent (udecZ c). generalize dependent (udecZ d). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sync_line_r2_bytes : forall a b c d, Forall (fun ch => 0 <= ch < 256) (sync_line_r2 a b c d).
Proof.
  intros. unfold sync_line_r2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
(** an empty frame's cells (11-15 D17b/DP/Sp/P_infO_lib.v:111 rw_cells_nil17, over the UBSan image) *)
Lemma rw_cells_nil_u : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** a %d slot: the low 32 bits of the word (11-15 P_syncO.v l.273 mod64_mod32_sO, through Z_to_bv) *)
Lemma bv64_mod32 : forall r, bv_unsigned (Z_to_bv 64 r) mod 2^32 = r mod 2^32.
Proof.
  intros r. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.
Lemma nm_line_r2_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(* ==================================================================================================================== *)
(** ** The arm *)
(* ==================================================================================================================== *)
Section ArmU22.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields the 11-15 proof used through LibRepP (LR_FRAME l.129 and LR_VM l.130 from srep_*_frame,
      trep_frame, trep_fp l.96-106; LR_ZSTRM: the slot's z_stream inside a non-scratch arena block, 11-15 l.455-461 through
      srep_*_map l.100-102 and LibRepP.slot_rep) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (** 11-15 l.112 *)
  Hypothesis TW : towrite_stmt.
  (** R3 / R7 sites (sites/du,    ) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.   (* 11-15 WI l.114 *)
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.                 (* 11-15 STAGE l.125 *)
  Hypothesis inflateSync_site_r2 : inflateSync_site_r2_stmt librep hp.         (* 11-15 ZSYNC l.126, ZI l.113, SREP_INF_TIN_P l.123 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                               (* 11-15 A_noteGO.note_siteG, used l.761 *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.                       (* 11-15 PA_notemsg.note_msg_siteO, used l.808 *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.       (* 11-15 ACCT l.131 + tail_3788 l.963 *)
  (**     theme facts *)
  Hypothesis LibRepCur_inf_cells_r2 : LibRepCur_inf_cells_r2_stmt librep hp.   (* 11-15 SREP_INF_CUR l.117 *)
  Hypothesis LibRepCur_inf_frame_r2 : LibRepCur_inf_frame_r2_stmt librep hp.   (* 11-15 SREP_INF_CUR_FRAME l.118 *)
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.                              (* 11-15 SREP_INF_MSG_P l.121, PV8 l.461; du 8f1cf019 *)
  (** R4: the r2 model of op 22 (sites/ops/Op22_r2.v) *)
  Hypothesis Z22 : zstepD 22%N = op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps.   (* 11-15 Z22 l.127 *)
  (**      the budget lift *)
  Hypothesis BK22 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.
  Hypothesis BKK22 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.

  Theorem U_A22_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 22%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 22%N d) with (zstepD 22%N d).
    rewrite Z22. unfold op_inf_sync_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U_SY_ENTRY_arm.
    (* ==== target_run+0x180c: want_inf(V, NULL) ==== *)
    apply implM_prefix'.
    eapply (us22_s0 _ (ac_sp F) m FR fc); [unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U_SY_RET_WI) by (unfold U_SY_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (winVP F) m m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    (* the statics' sc_in cell *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== target_run+0x1818: rc 2, the NULL tests ; stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    apply implM_prefix'.
    eapply (us22_s1 _ (ac_sp F) pv (A1 + 16) m2 FR2 fc2); [unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact SI8| | |].
    - (* ===== want_inf gave NULL: SKIP, straight to the accounting tail with rc 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSCR2 : pscratch F m2) by exact (pscratch_winVP F m m2 AOK PSCR PR02).
      assert (PRA2 : presP F (winArmP F) m m2).
      { eapply presP_weakenO; [| exact PR02]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      change (Z_to_bv 64 2) with (wz DSL_SKIP).
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 22%N d d2 m m2 st2 c2 DSL_SKIP).
      unfold acct_pre.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSCR2 (conj PRA2 (conj DI2 (conj AF2 FRM2)))))))))));
        [unfold DSL_SKIP; lia| lia].
    - (* sc_in = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T1. cbn [negb].
      (* ==== d <- stage SC_IN K_ZBUF (sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI8
          | clear - Y1 Y4 AH; lia | right; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even U_SY_RET_STAGE) by (unfold U_SY_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 8192) by (subst nst; pose proof (zlength_nonneg' inb); zlen; lia).
      (* ---- re-open at m3: the slot's stream ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (HPI3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH3; reflexivity).
      destruct (LR_INF_MSG m3 d3 (pws c3) LA3 LBL3 slot z ist hnv st2 (ac_lb F) LR3 HP3 SLT NTH3) as (ma3 & _ & _ & PV8). rewrite PWSL3 in PV8.
      destruct (LR_ZSTRM m3 d3 (pws c3) LA3 LBL3 slot (ZO_inf z ist) LR3 SLT HPI3 eq_refl) as (sp3 & SA3 & bt3 & INS3 & SLO3 & SHI3).
      rewrite PWSL3 in SLO3, SHI3.
      assert (INS3L : In (sp3, SA3, bt3) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arena _ _ INS3)).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INS3L) as (SB1 & SB2 & SB3 & SB4 & SB5). cbn in SB1, SB2, SB3, SB4, SB5.
      destruct (LibRepCur_inf_cells_r2 F d3 st2 m3 c3 slot z ist AOK MC3 SLT HPI3) as (_ & PVA & ni & ai & CNI & CAI).
      rewrite PWSL3 in CNI, CAI, PVA. rewrite Z.add_0_r in CNI.
      (* the statics' sc_in cell at m3, and sc_in's block in the scratch tail of LA3 *)
      assert (SIm3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI8| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS, STAGE_DEPTHP. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI8' _].
      assert (IN1L' : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; right; right; right; left; reflexivity).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIm3 SI8' ltac:(clear - Y1 Y4 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EA. lia. }
      subst A1'. clear SI8'.
      assert (TL1 : In (p1', A1, 8208) (scr_tail LA3)).
      { unfold scr_tail. rewrite ELA3, length_app. cbn [length]. replace (length LA0' + 4 - 3)%nat with (length LA0' + 1)%nat by lia.
        rewrite skipn_app, skipn_all2 by lia. replace (length LA0' + 1 - length LA0')%nat with 1%nat by lia. cbn [app skipn].
        right. right. left. reflexivity. }
      pose proof (scr_facts_of st2 (ac_lb F) LA3 LBL3 [(A1 + 16, A1 + 8208)] m3 HP3
                    ltac:(intros iv [<-|[]]; exists (p1', A1, 8208); split; [exact TL1| cbn; clear - Z1 Z4; lia])) as SF.
      pose proof (sf_blk _ _ _ SF (A1 + 16, A1 + 8208) (sp3, SA3, bt3) (or_introl eq_refl) INS3L (lib_arena_not_tail st2 (ac_lb F) LA3 LBL3 m3 _ HP3 INS3))
        as SAP.
      cbn [fst snd blk_addr blk_size] in SAP.
      (* ==== target_run+0x1844: the alignment check ; s1 := n ; s8 := statics ; next_in := sc_in, avail_in := n ; jal inflateSync ==== *)
      apply implM_prefix'.
      pose proof BAND3 as (af3 & rp3 & PC3').
      eapply (us22_s2 _ (ac_sp F) pv (A1 + 16) nst (ac_k F) af3 rp3 ni ai m3 FR2 fc2);
        [ unfold P_TR_FRAME; lia | unfold P_TR_FRAME; lia | lia | clear - SHI3 SB4 AH; lia | exact PV8 | clear - Y1 Y4 AH; lia | lia
        | exact MEMI3 | exact PC3' | exact SIm3 | exact CNI | exact CAI | ].
      intros m4 CNI4 CAI4 MU34 WM34 MEMI4.
      (* ---- m4: the relation across the two cursor stores (LibRepCur_inf_frame_r2) ---- *)
      assert (MU34' : munch [(pv, pv + 12)] m3 m4).
      { eapply munch_weaken; [| exact MU34]. intros x [Hx _]. cbn. split; [lia| split; [lia| exact I]]. }
      assert (MC4 : MemInvPc librep hp F d3 st2 m4 c3).
      { eapply (LibRepCur_inf_frame_r2 F d3 st2 m3 m4 c3 slot z ist (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 nst) AOK MC3 SLT HPI3).
        - rewrite PWSL3. exact MU34'.
        - exact WM34.
        - exact MEMI4.
        - rewrite PWSL3, Z.add_0_r. exact CNI4.
        - rewrite PWSL3. exact CAI4. }
      assert (PR34 : presP F (winVP F) m3 m4).
      { exact (presP_heap_strmO F st2 LA3 LBL3 m3 m4 (winVP F) (sp3, SA3, bt3) pv (pv + 12) HP3 AOK INS3 ltac:(cbn; lia) ltac:(cbn; lia) MU34' WM34). }
      assert (SIm4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIm3| exact MU34'| exact WM34|]. unfold PDSL_STATICS. cbn. clear - SB1 SB4 SB5 SLO3 SHI3 AH. lia. }
      assert (LN : Z.of_nat (length (to_bytes inb)) = nst) by (subst nst; zlen; unfold to_bytes; rewrite length_map; reflexivity).
      assert (INBA4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact DICTB3| exact MU34'|]. rewrite LN. cbn. clear - SAP SLO3 SHI3 NR. lia. }
      (* ==== inflateSync (the R7 site), at sp = SPF ==== *)
      apply evt_done.
      rewrite <- PWSL3.
      eapply implMD_bind.
      { eapply (inflateSync_site_r2 F d3 st2 m4 c3 slot hnv z ist (A1 + 16) inb);
          [ exact AOK | exact MC4 | exact DI3 | exact SLT | exact NTH3 | exact SIm4 | exact INBA4 | exact IBY | lia
          | rewrite PWSL3, Z.add_0_r; exact CNI4 | rewrite PWSL3; exact CAI4
          | unfold ZIS_TICKS_r2; rewrite J3N; pose proof (mf_alloc_n _ _ _ MF2); lia
          | unfold U_SY_RET_SYNC; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FRM2 ]. }
      cbv beta. intros [ist' zr] d5 st5 ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & fr & -> & FRM5 & RCR & ED5 & AN5 & LFR
                       & MC5 & PR45 & CONS & AI5 & TIN5 & TINR).
      rewrite PWSL3 in AI5, TIN5. rewrite PWSL3. fold nst in CONS, AI5.
      rewrite (ret_pc_even U_SY_RET_SYNC) by (unfold U_SY_RET_SYNC; cbn; lia).
      (* ==== the model re-files the slot (ZArmsGen.hstore) ==== *)
      cbv beta iota zeta.
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5a := sd_h d5 (set_nthN slot (d_h d5) e1)) in *.
      assert (EH5 : d_h d5 = d_h d3) by (rewrite ED5; reflexivity).
      assert (LH3 : length (d_h d3) = 16%nat) by exact (vw_h_len _ (di_wf _ DI3)).
      assert (NTH5a : nthN slot (d_h d5a) h_empty = e1).
      { subst d5a. cbn. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. rewrite EH5, LH3. lia. }
      (* ---- the D-states after the call (d5) and after the re-file (d5a) ---- *)
      assert (DI5 : dinv d5).
      { rewrite ED5. apply dinv_hook_R0; [exact DI3| |].
        - apply ids_ok_fold_R0. eapply ids_ok_mono; [exact (di_ids _ DI3)| lia].
        - pose proof (vw_alloc_n _ WF3) as VA. unfold ZIS_TICKS_r2 in AN5. rewrite J3N in AN5 |- *. pose proof (mf_alloc_n _ _ _ MF2). lia. }
      assert (MF35 : mf 2 d3 d5) by (rewrite ED5; apply mf_hook_R0; [lia| exact PC3| unfold ZIS_TICKS_r2 in AN5; lia]).
      assert (DI5a : dinv d5a) by (subst d5a e1; apply hstore_dinv; [exact DI5| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF05 : mf 3 d d5a).
      { replace 3 with (1 + 0 + 2 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF35| lia| lia]| subst d5a; eapply hstore_mf0; exact MF35| lia| lia]. }
      assert (PC5 : d_pc d5a <= d_fe d5a) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5a + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      (* ==== target_run+0x186c: avail_in and total_in read back ; s2 := rc ; dsl_note(V, fmt, n, rc, left, tin) ==== *)
      apply implM_prefix'.
      eapply (us22_s34 _ (ac_sp F) pv (nst - zr_consumed zr) (zs_total_in (zr_strm zr)) (Z_to_bv 64 nst) (wz (zr_rc zr)) m5 FR5 fc5);
        [ unfold P_TR_FRAME; lia | unfold P_TR_FRAME; lia | lia | clear - SHI3 SB4 AH; lia | clear - CONS NR; lia | exact TINR | exact MEMI5
        | exact AI5 | exact TIN5 | ].
      apply evt_done.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5a st5 m5 c3 ZF_inf_sync_in_r2 _
                  [PA_lu nst; PA_i (zr_rc zr); PA_lu (nst - zr_consumed zr); PA_lu (zs_total_in (zr_strm zr))] U_SY_FMT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil_u; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; refine (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) (conj (conj _ _) I))))
          | unfold nl; apply zline_inf_sync_r2; [clear - NR; lia| exact RCR| clear - CONS NR; lia| exact TINR]
          | vm_compute; reflexivity
          | exact (sync_line_r2_len _ _ _ _)
          | exact (sync_line_r2_bytes _ _ _ _)
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM5 ];
          first [ (clear - NR; lia) | (apply unsigned_lit; clear - NR; lia) | exact RCR | apply bv64_mod32
                | (clear - CONS NR; lia) | (apply unsigned_lit; clear - CONS NR; lia) | exact TINR | (apply unsigned_lit; exact TINR) ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR57 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l1 := s"inf_sync in=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; exact (sync_line_r2_len _ _ _ _)).
      pose proof (vnote_d_r2_pcfe true l1 d5a) as (P6 & F6 & O6 & H6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5a)) by (apply vnote_d_r2_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5a]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5a)).
      { replace 4 with (3 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_r2_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5a) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      assert (PWS6 : pws c6 = pws c3) by (subst c6; apply pws_vnote_r2).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB5 LL1; lia).
      rewrite (ret_pc_even U_SY_RET_NOTE) by (unfold U_SY_RET_NOTE; cbn; lia).
      (* ---- the msg cell of the stream at m7 (LR_INF_MSG) ---- *)
      pose proof MC7 as (LA7 & LBL7 & errv7 & _ & _ & _ & _ & _ & _ & HP7 & LR7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1) by (subst d6; rewrite H6; exact NTH5a).
      destruct (LR_INF_MSG m7 d6 (pws c6) LA7 LBL7 slot (zr_strm zr) ist' hnv st7 (ac_lb F) LR7 HP7 SLT NTH6) as (ma7 & ZM7 & MSG7 & _).
      rewrite PWS6, PWSL3 in MSG7.
      (* ==== target_run+0x1890: note_msg(V, s) ==== *)
      apply implM_prefix'.
      eapply (us22_s5 _ (ac_sp F) pv m7 FR7 fc7); [unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d6 st7 m7 c6 (zr_strm zr) pv ma7);
          [ exact AOK | exact MC7 | exact ZM7 | exact MSG7 | exact PV8 | lia | clear - SHI3 SB4 CE; lia | exact OB6 | exact FRM7 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8 & Ed8 & MC8 & FRc8 & PR78 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
      set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_line_r2_len).
      pose proof (vnote_d_r2_pcfe true l2 d6) as (P8 & F8 & O8 & H8).
      assert (DI8 : dinv (vnote_d_r2 true l2 d6)) by (apply vnote_d_r2_dinv; [exact LL2| exact OB6| exact DI6]).
      assert (MF08 : mf 5 d (vnote_d_r2 true l2 d6)).
      { replace 5 with (4 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_r2_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC5]| lia| lia]. }
      set (d8 := vnote_d_r2 true l2 d6) in *.
      set (c8 := vnote_vmc_f_r2 true l2 c6 (zlength l2) (vnote_emitted_r2 c6 (zlength l2))) in *.
      assert (PWS8 : pws c8 = pws c3) by (rewrite <- PWS6; subst c8; apply pws_vnote_r2).
      rewrite (ret_pc_even U_SY_RET_MSG) by (unfold U_SY_RET_MSG; cbn; lia).
      (* ==== ret (rc_okZ rc): the cursor clears (target_run+0x189c), then the accounting ==== *)
      apply implMD_ret.
      pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
      assert (NTH8 : nthN slot (d_h d8) h_empty = e1) by (subst d8; rewrite H8; exact NTH6).
      assert (HPI8 : h_p (nthN slot (d_h d8) h_empty) = Some (ZO_inf (zr_strm zr) ist')) by (rewrite NTH8; reflexivity).
      assert (PWSL8 : nthN slot (pws c8) 0 = pv) by (rewrite PWS8; exact PWSL3).
      destruct (LibRepCur_inf_cells_r2 F d8 st8 m8 c8 slot (zr_strm zr) ist' AOK MC8 SLT HPI8) as (_ & _ & ni8 & ai8 & CNI8 & CAI8).
      rewrite PWSL8 in CNI8, CAI8. rewrite Z.add_0_r in CNI8.
      destruct (LR_ZSTRM m8 d8 (pws c8) LA8 LBL8 slot (ZO_inf (zr_strm zr) ist') LR8 SLT HPI8 eq_refl) as (sp8 & SA8 & bt8 & INS8 & SLO8 & SHI8).
      rewrite PWSL8 in SLO8, SHI8.
      pose proof BAND8 as (af8 & rp8 & PC8').
      eapply (us22_s6 _ (ac_sp F) pv (zr_rc zr) (ac_k F) af8 rp8 ni8 ai8 m8 FR8 fc8);
        [ unfold P_TR_FRAME; lia | unfold P_TR_FRAME; lia | lia | clear - SHI3 SB4 CE ALO; lia | exact RCR | exact MEMI8 | exact PC8'
        | exact CNI8 | exact CAI8 | ].
      intros m9 CNI9 CAI9 MU89 WM89 MEMI9 PC9.
      assert (MU89' : munch [(pv, pv + 12)] m8 m9).
      { eapply munch_weaken; [| exact MU89]. intros x [Hx _]. cbn. split; [lia| split; [lia| exact I]]. }
      assert (MC9 : MemInvPc librep hp F d8 st8 m9 c8).
      { eapply (LibRepCur_inf_frame_r2 F d8 st8 m8 m9 c8 slot (zr_strm zr) ist' (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MC8 SLT HPI8).
        - rewrite PWSL8. exact MU89'.
        - exact WM89.
        - exact MEMI9.
        - rewrite PWSL8, Z.add_0_r. exact CNI9.
        - rewrite PWSL8. exact CAI9. }
      assert (PR89 : presP F (winVP F) m8 m9).
      { exact (presP_heap_strmO F st8 LA8 LBL8 m8 m9 (winVP F) (sp8, SA8, bt8) pv (pv + 12) HP8 AOK INS8 ltac:(cbn; lia) ltac:(cbn; lia) MU89' WM89). }
      (* the window from the entry *)
      assert (PR09 : presP F (winVP F) m m9).
      { eapply presP_trans; [exact PR02|]. eapply presP_trans; [exact PR23|]. eapply presP_trans; [exact PR34|].
        eapply presP_trans; [exact PR45|]. eapply presP_trans; [exact PR57|]. eapply presP_trans; [exact PR78| exact PR89]. }
      pose proof (pscratch_winVP F m m9 AOK PSCR PR09) as PSCR9.
      assert (PRA9 : presP F (winArmP F) m m9).
      { eapply presP_weakenO; [| exact PR09]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      assert (AF9 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      set (rcv := zr_rc zr) in *.
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      (* ==== the accounting; target_run+0x2944 the shared tail (acct_post_generic_r2) ==== *)
      apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 22%N d d8 m m9 st8 c8 (rc_okZ rcv)).
      unfold acct_pre.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC9 (conj PSCR9 (conj PRA9 (conj DI8 (conj AF9 FRM8))))))))))).
      lia.
  Qed.

  (** the row's statement: the xB form by the shared budget lift (   , sites/du/ArmBud_r2) *)
  Theorem U_A22_proof : U_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A22_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 22%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 22%N U_A22_core) BK22 BKK22).
  Qed.
End ArmU22.

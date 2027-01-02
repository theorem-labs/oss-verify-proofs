(*                       target_run segment U_A19 = ARM 19 (inf_prime) on the frozen r2 build          (UBSAN pin            
           , lps         ): proof of D17b/DU/Tr2/Seg/U_A19.U_A19_stmt (arm_stmtPxB 19 over D17b/DU/Tr2/ArmStmtP).
   Route (        UBSan section: dsl_step is INLINED in the r2 UBSan target_run, so the walk has the PLAIN shape): the 11-15 plain
   proof         D17b/DP/Sp/P_primeO.v (Section Arm19O, prime_O; plain-tactic source in w2, same text), with the r2 UBSan
   offsets, frame (V = SPF + 504) and register roles (op in s5, rc in s10); the machine pieces are Part 1 below (u19_s0 .. u19_s6,
   the three dsl_u8 calls composed through the built D17b/DU/Sp/U_u8.dsl_u8_spec,    ). Read off the r2 UBSan listing
   (objdump of the frozen ubsan pin, function-relative, symbol + offset):
     target_run+0x18c0  add a0,sp,504 ; li a1,0 ; jal want_inf                                         (u19_s0)
     target_run+0x18cc  mv s0,a0 ; add a0,sp,504 ; jal dsl_u8                                        (u19_s1)
     target_run+0x18d8  mv s1,a0 ; add a0,sp,504 ; jal dsl_u8                                        (u19_s2)
     target_run+0x18e4  mv s2,a0 ; add a0,sp,504 ; jal dsl_u8                                        (u19_s3)
     target_run+0x18f0  beqz s0 -> target_run+0x2178 (li s10,2 ; j +0x2944) | the bits (b mod 19 by clang's reciprocal,
                        then - 1, into s2), the value ((hi << 8) | lo, into s1) ; mv a0,s0 ; mv a1,s2 ; mv a2,s1 ;
                        jal inflatePrime                                                              (u19_s4)
     target_run+0x1930  mv s0,a0 ; the fmt (AddrU.a_target_run_45) ; add a0,sp,504 ; mv a2,s2 ; mv a3,s1 ; mv a4,s0 ;
                        jal dsl_note                                                                  (u19_s5)
     target_run+0x1950  snez s10,s0 ; j target_run+0x2944 (the accounting tail P_ACCT)                (u19_s6)
   11-15 -> r2 UBSan: V SPF+536 -> SPF+504; inline bytes -> dsl_u8 calls; op word SPF+288 -> none (op in s5); no s6 reload
   (R6: no PK_CFG); SKIP +0x26c0 -> +0x2178 (s10 := 2, then P_ACCT); generic +0x3788 -> P_ACCT with s10 = (rc != 0).
   The op model: dsl.c fa6ddf48 l.1330-1339 (OP_INF_PRIME) = ZArmsGen.op_inf_prime (R4: same behaviour, Z19 kept).
   Step map 11-15 -> here: want_inf (WI) -> want_inf_site_stmtO_r2 (DU); op19_s1 (bytes inline) -> u19_reads + u19_s4 (dsl_u8 x3);
   minvc_reframe (PA_fr_lib) -> D17b/DU/Tr2/Sp/PA_fr_lib.minvc_reframe (built r2 module,        ); zi_prime + lu_same +
   minvc_close_supd -> inflatePrime_siteP_r2 (DU); note_siteG -> note_siteG_r2 (DU); og_t3788 + tail_generic + acct_from_tailK
   (ACCT) -> acct_post_generic_r2 (DU); SKIP og_t26c0 + tail_rc2 -> u19_s4's +0x2178 branch + acct_post_generic_r2.
   The arm_stmtP core is lifted to arm_stmtPxB by sites/du/ArmBud_r2.arm_stmtPxB_of0 (RULING    ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* the walk part (as          's walk) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts ArmKitP ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflatePrime_siteP_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A19.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ##################################################################### *)
(** * Part 1: the machine pieces (          src/U_A19_walk.v, merged verbatim)  *)
(* ##################################################################### *)

(* ===================================================================== *)
(** ** r2 UBSan code points of arm 19 (symbol + offset)                   *)
(* ===================================================================== *)
Definition U19_ENTRY : Z := (addr! (AddrU.f_target_run + 0x18c0)).        (** = P_ARM_ENTRY 19 *)
Definition U19_RET_WI : Z := (addr! (AddrU.f_target_run + 0x18cc)).       (** ra of the jal want_inf *)
Definition U19_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x18d8)).      (** ra of the 1st jal dsl_u8 (the bits byte) *)
Definition U19_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x18e4)).      (** ra of the 2nd jal dsl_u8 (the value's low byte) *)
Definition U19_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x18f0)).      (** ra of the 3rd jal dsl_u8 (the value's high byte) *)
Definition U19_RET_IPRIME : Z := (addr! (AddrU.f_target_run + 0x1930)).   (** ra of the jal inflatePrime *)
Definition U19_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x1950)).     (** ra of the jal dsl_note *)
Definition U19_WANT_INF : Z := AddrU.f_want_inf.
Definition U19_INFLATEPRIME : Z := AddrU.f_inflatePrime.
Definition U19_NOTE : Z := AddrU.f_dsl_note.
Definition U19_FMT : Z := AddrU.a_target_run_45.   (** .rodata "inf_prime bits=%d val=%d rc=%d\n" *)

Lemma U19_ENTRY_arm : U19_ENTRY = P_ARM_ENTRY 19.
Proof. vm_compute. reflexivity. Qed.

(** the three cursor steps of the three dsl_u8 calls *)
Definition u19_v1 (v : vmc) : vmc := set_pc v (u8_pc v).
Definition u19_v2 (v : vmc) : vmc := u19_v1 (u19_v1 v).
Definition u19_v3 (v : vmc) : vmc := u19_v1 (u19_v2 v).
(** the model's bits: -1 + dsl_choice(V, 19) = (the byte mod 19) - 1 (u8_val reads 0 past the frame end) *)
Definition u19_bits (v : vmc) (P : list byte) : Z := u8_val v P mod 19 - 1.
(** the model's value: dsl_u16(V) = lo + 256 hi *)
Definition u19_val (v : vmc) (P : list byte) : Z := u8_val (u19_v1 v) P + 256 * u8_val (u19_v2 v) P.

Lemma u19_bits_range : forall v P, -1 <= u19_bits v P <= 17.
Proof. intros v P. unfold u19_bits. pose proof (Z.mod_pos_bound (u8_val v P) 19 ltac:(lia)). lia. Qed.
Lemma u19_val_range : forall v P, 0 <= u19_val v P < 2^16.
Proof.
  intros v P. unfold u19_val. pose proof (u8_val_range (u19_v1 v) P). pose proof (u8_val_range (u19_v2 v) P). lia.
Qed.

(** a nonzero rc read as a u64 is nonzero (11-15 P_primeO_head.land64_nz19) *)
Lemma u19_land64_nz : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(* ===================================================================== *)
(** ** the machine pieces                                                 *)
(* ===================================================================== *)

(** target_run+0x18c0: want_inf(V, NULL) *)
Lemma u19_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_WANT_INF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U19_ENTRY, U19_WANT_INF, U19_RET_WI in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x18cc: back from want_inf (a0 = the stream word): s0 := it ; dsl_u8(V) *)
Lemma u19_s1 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 w x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 w x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U19_RET_WI, U19_RET_U8A, U_DSL_U8 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x18d8: back from the 1st dsl_u8 (a0 = the bits byte): s1 := it ; dsl_u8(V) *)
Lemma u19_s2 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 w (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 w x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_U8A) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U19_RET_U8A, U19_RET_U8B, U_DSL_U8 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x18e4: back from the 2nd dsl_u8 (a0 = the value's low byte): s2 := it ; dsl_u8(V) *)
Lemma u19_s3 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   w x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 w x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_U8B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U19_RET_U8B, U19_RET_U8C, U_DSL_U8 in *.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** [sllw a0,a0,8] then [or s1,a0,s2] on two bytes, as zstep leaves it (a land with the all-ones mask; USpTac.u16_of_bytes
    in that form) *)
Lemma u19_lor_bytes : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl hi 8)) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply u16_of_bytes; assumption.
Qed.

(** target_run+0x18f0: back from the 3rd dsl_u8 (a0 = the value's high byte): the NULL test; the bits and the value;
    inflatePrime's arguments *)
Lemma u19_s4 : forall (Q : machine_state -> Prop) (SP pv b lo hi : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 -> 0 <= lo < 256 -> 0 <= hi < 256 ->
  (* s = NULL: target_run+0x2178, s10 := 2, then the accounting tail *)
  (pv = 0 ->
   evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b) (Z_to_bv 64 hi) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 lo) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
         F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* s <> NULL: at inflatePrime's entry, a0 = s, a1 = bits, a2 = value (also in s2 and s1) *)
  (pv <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_IPRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (lo + 256 * hi))
                    (Z_to_bv 64 pv) (Z_to_bv 64 (b mod 19 - 1)) (Z_to_bv 64 (lo + 256 * hi)) x13 x14 x15 x16 x17
                    (Z_to_bv 64 (b mod 19 - 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 U19_INFLATEPRIME) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b) (Z_to_bv 64 hi) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 lo) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR BR LR HR KS KC. unfold U19_RET_U8C, U19_RET_IPRIME, U19_INFLATEPRIME, P_ACCT in *.
  (* beqz s0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.
    (* +0x2178: li s10,2 ; j +0x2944 *)
    zstep. zstep. apply KS. reflexivity.
  - br_f B0. try clear B0.
    (* zext.b a1,s1 ; li a2,27 ; mul ; li a2,19 ; sllw a0,a0,8 ; srl a1,a1,9 ; mul ; subw a1,s1,a1 ; or s1,a0,s2 ;
       zext.b s2,a1 ; add s2,s2,-1 ; mv a0,s0 ; mv a1,s2 ; mv a2,s1 ; jal inflatePrime *)
    do 15 zstep.
    (* b mod 19: clang's reciprocal division of a byte by 19, checked on all 256 values *)
    match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
      let Fb := (eval pattern b in (Z.land e 255)) in
      lazymatch Fb with ?f _ =>
        pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 19)) ltac:(vm_compute; reflexivity) b BR) as E19;
        cbv beta in E19; apply Z.eqb_eq in E19; rewrite E19
      end
    end.
    rewrite (u19_lor_bytes lo hi) by lia.
    replace (b mod 19 + -1) with (b mod 19 - 1) by lia.
    apply KC. exact PNZ.
Qed.

(** target_run+0x1930: back from inflatePrime (a0 = rc): s0 := rc; the note's arguments (a1 = fmt, a2 = bits, a3 = value,
    a4 = rc) *)
Lemma u19_s5 : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U19_FMT)
                   x18 x9 rc x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_IPRIME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U19_RET_IPRIME, U19_RET_NOTE, U19_NOTE, U19_FMT in *.
  (* mv s0,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s2 ; mv a3,s1 ; mv a4,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** target_run+0x1950: s10 := (s0 != 0), then j +0x2944 *)
Lemma u19_s6 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_ACCT, U19_RET_NOTE in *.
  (* sltu x26,x0,x8 ; j +0x2944 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (u19_land64_nz rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** ** the three operand reads, composed (target_run+0x18cc .. +0x18f0)   *)
(* ===================================================================== *)
Lemma u19_reads : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     VAT psegs m' (SP + 504) (u19_v3 v) -> u8ro psegs m' (mv_prog v) P ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U19_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (u8_val v P))
                      (Z_to_bv 64 (u8_val (u19_v2 v) P)) z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (u19_v1 v) P)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U19_RET_U8C) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U19_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE K.
  (* 1st read: the bits byte *)
  eapply u19_s1; [exact SP0| exact SPB|].
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (a11 & a12 & a13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U19_RET_U8A) by (unfold U19_RET_U8A; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* 2nd read: the value's low byte *)
  eapply u19_s2; [exact SP0| exact SPB|].
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (u19_v1 v) P m1 F fc); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (b11 & b12 & b13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U19_RET_U8B) by (unfold U19_RET_U8B; cbn; lia).
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  (* 3rd read: the value's high byte *)
  eapply u19_s3; [exact SP0| exact SPB|].
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (u19_v2 v) P m2 F fc); [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (c11 & c12 & c13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U19_RET_U8C) by (unfold U19_RET_U8C; cbn; lia).
  eapply K; [eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3]
            | eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]
            | exact MI3| exact V3| exact PB3].
Qed.

(* ##################################################################### *)
(** * Part 2: the model side and the arm                                   *)
(* ##################################################################### *)
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas restated (RULING    ; each names its 11-15 source) *)
(* ===================================================================== *)
Section Local.
  Context {rc : runConstT}.

  (** (11-15 D17b/DP/Sp/P_arm_lib.v l.76 implMD_bind_cps) a D-bind in continuation-passing form *)
  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

  (** (11-15 D17b/DP/Sp/PA_lib.v l.49 implMD_run_bind) D-monad stepping by a run equation *)
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.

  (** (11-15 D17b/DslSpec/ArmGrowP.v l.38 hstore_dinv) the dinv half of an hstore of a library payload *)
  Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.

  (** (11-15 D17b/DslSpec/ArmGrowP.v l.48 hstore_mf0) the frame half of an hstore *)
  Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
  Proof.
    intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** (11-15 D17b/DP/Sp/PA_model.v l.172 vnote_d_mf, over the site's vnote_d_r2, the same body) *)
  Lemma vnote_d_r2_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
  Proof.
    intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
    unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
    destruct d_terse; cbn -[Z.add fnv_fold zlength].
    - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
      + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
      + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
  Qed.

  (** (11-15 D17b/DP/Sp/PA_model.v l.183 vnote_d_dinv, over the site's vnote_d_r2, the same body) *)
  Lemma vnote_d_r2_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

  (** (11-15 D17b/DU/Sp/U_fr_note.v, as D17b/DP/Sp/PA_model.v l.70-82: udigits_aux_length, udecZ_length, sdecZ_length) *)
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

  (** (11-15 D17b/DP/Sp/P_primeO.v l.64-77 prime_lineO and its two facts) the note's line *)
  Definition prime_lineO (bits value rc : Z) : list Z :=
    s"inf_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ nl.
  Lemma prime_lineO_len : forall b v r, 1 <= zlength (prime_lineO b v r) <= 239.
  Proof.
    intros b v r. unfold prime_lineO, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (sdecZ_length b) as L1. pose proof (sdecZ_length v) as L2. pose proof (sdecZ_length r) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
    generalize dependent (sdecZ b). generalize dependent (sdecZ v). generalize dependent (sdecZ r). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.
  Lemma prime_lineO_bytes : forall b v r, Forall (fun ch => 0 <= ch < 256) (prime_lineO b v r).
  Proof.
    intros b v r. unfold prime_lineO, nl.
    repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
  Qed.

  (** (11-15 D17b/DP/Sp/P_primeO.v l.91 snez_rc_okZ) s10 = (rc != 0) is the accounting's rc *)
  Lemma snez_rc_okZ : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
  Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (r =? 0); reflexivity. Qed.

  (** (11-15 D17b/DP/Sp/PA_hnO.v l.67 rw_cells_presP_keepO) cells at / above SPF outside the window ride a presP *)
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

  (** (11-15 D17b/DP/Sp/PA_hnO.v l.42 presP_weakenO) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' WW PR a Ha HC. apply PR; [exact Ha|].
    unfold pclient in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, WW, X]| right; exact HC].
  Qed.

  (** the arm-19 pieces write nothing at / above SPF but V: V is inside the arm window *)
  Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

  (** the five scratch bands ride a presP over V alone (all five lie at / above SPF, outside V) *)
  Lemma pscratch_keepV : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    unfold pscratch, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| cbn; lia| cbn; lia| intros a Ha; unfold winVP, P_V_OFF; cbn in Ha; lia]).
  Qed.

  (** a %d argument held as a 64-bit word of an int (the 11-15 li17 step) *)
  Lemma li_arg : forall i, -2^31 <= i < 2^31 -> arg_static_r2 (Z_to_bv 64 i) (PA_i i).
  Proof.
    intros i Hi. cbn [arg_static_r2]. split; [exact Hi|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    replace (bv_modulus 64) with (2^64) by reflexivity.
    Z.div_mod_to_equations. lia.
  Qed.

  (** a frame of no cells *)
  Lemma rw_cells_nil19 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split; [split; [constructor| apply bytes_at_nil; lia]|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  Qed.
End Local.

(* ===================================================================== *)
(** ** the operand reads on the model side, one dsl_u8 step                 *)
(* ===================================================================== *)
Section Reads.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** (11-15 D17b/DP/Sp/PA_lib.v l.73 u8_pre_ofA, over the r2 UBSan vocabulary) the operand-read precondition from the
      opened invariant *)
  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.

  (** the model's u8D in its two cases *)
  Lemma u8D_cases : forall (d : DS),
    (d_fe d <= d_pc d /\ u8D d = (0, d)) \/ (d_pc d < d_fe d /\ u8D d = (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).
  Proof. intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); [left| right]; split; auto; lia. Qed.

  (** vm_rel across a cursor move on both sides *)
  Lemma vm_rel_pc : forall PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
  Proof.
    intros PAY CFG d c x R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc
         d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr
         d_last_rc d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_rng d_live d_h d_bits d_nbits sd_pc].
    repeat split; assumption.
  Qed.

  Lemma vm_rel_pc0 : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG d (set_pc c (d_pc d)).
  Proof.
    intros PAY CFG d c R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc].
    repeat split; assumption || reflexivity.
  Qed.

  (** one dsl_u8 on the model side against V's cell record: the byte, the relation, dinv, the graded frame, the kept fields *)
  Lemma u8_step : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> dinv d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (u8D d)) (u19_v1 c) /\ dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d))
    /\ d_arena (snd (u8D d)) = d_arena d /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d
    /\ d_blocks (snd (u8D d)) = d_blocks d /\ d_prog (snd (u8D d)) = d_prog d /\ d_cfg (snd (u8D d)) = d_cfg d
    /\ d_sched32 (snd (u8D d)) = d_sched32 d /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d.
  Proof.
    intros PAY CFG d c R DI. pose proof (di_wf _ DI) as W. pose proof (vw_cur _ W) as CUR. pose proof (vw_prog _ W) as FB.
    pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    unfold u19_v1, u8_val, u8_pc. rewrite E3, E5.
    destruct (u8D_cases d) as [[LE EU]|[LT EU]]; rewrite EU; cbn [fst snd].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [apply vm_rel_pc0; exact R|]. split; [exact DI|]. split; [apply mf_refl; lia|].
      repeat split; reflexivity.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|]. split; [apply vm_rel_pc; exact R|].
      split.
      { destruct DI as [W' L A H00 HB HI]. destruct W'. destruct d; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; lia. }
      split; [destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity|].
      repeat split; reflexivity.
  Qed.
End Reads.

(* ===================================================================== *)
(** ** ARM 19 (inf_prime) on the r2 UBSan build                             *)
(* ===================================================================== *)
Section ArmU19.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the librep laws the 11-15 proof used (P_primeO.v l.157-158 LR_FRAME, LR_VM), in the shape of the D17b/DU/Tr2/ArmStmtP
      arm_machP fields lr_frame / lr_vm over the free librep (RULING    ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** rl's stdio (__towrite) for the note (P_primeO.v l.149 TW; RULING    ) *)
  Hypothesis TW : towrite_stmt.
  (** the want_inf site (P_primeO.v l.153 WI) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  (** inflatePrime at a K_INF slot (P_primeO.v l.151 ZI with l.400-465's re-file; RULING R7) *)
  Hypothesis inflatePrime_siteP_r2 : inflatePrime_siteP_r2_stmt librep hp.
  (** the note (P_primeO.v l.472 A_noteGO.note_siteG) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (** the accounting tail (P_primeO.v l.159 ACCT = P_infO_lib.acct_from_tailK, with og_t3788 / tail_generic l.513-518) *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  (** the arm family has gs's op_inf_prime at index 19 (P_primeO.v l.155 Z19; dsl.c fa6ddf48 l.1330-1339 unchanged, R4) *)
  Hypothesis Z19 : zstepD 19%N = ZArmsGen.op_inf_prime raw_malloc raw_free ps_so set_so_ps.
  (** the budget lift (RULING    ) *)
  Hypothesis BK19 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.
  Hypothesis BKK19 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 19%N.

  Theorem U_A19_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 19%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    (* ---- the model: split off the accounting; the arm's own step is op_inf_prime ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 19%N d) with (zstepD 19%N d).
    rewrite Z19. unfold ZArmsGen.op_inf_prime.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U19_ENTRY_arm. unfold wz in *.
    (* ==== target_run+0x18c0: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (u19_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U19_RET_WI) by (unfold U19_RET_WI; cbn; lia).
    (* ---- open the invariant at m2 ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PAYP2 & PTOP2).
    pose proof REL2 as (F1 & _).
    pose proof (mf_prog _ _ _ MF2) as EP2.
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (unfold u8ro; rewrite F1; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PR02 : presP F (winVP F) m m2).
    { eapply presP_weakenO; [| exact PR2]. intros a [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    (* ==== the model's reads: b <- dsl_choice 19 ;; value <- dsl_u16 ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 19) (choiceD 19)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d2 c2 REL2 DI2) as S1.
    unfold choiceD. destruct (u8D d2) as [b0 d3] eqn:EU3. cbn [fst snd N.eqb] in S1 |- *.
    destruct S1 as (U3 & R3 & D3 & M3 & E3a & E3h & E3t & E3b & E3p & E3c & E3s & E3n & E3o).
    eapply (implMD_run_bind DslPrimD.dsl_u16 u16D); [intros st0; apply dsl_u16_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d3 (u19_v1 c2) R3 D3) as S2.
    unfold u16D. destruct (u8D d3) as [lo d3'] eqn:EU4. cbn [fst snd] in S2.
    destruct S2 as (U4 & R4 & D4 & M4 & E4a & E4h & E4t & E4b & E4p & E4c & E4s & E4n & E4o).
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d3' (u19_v1 (u19_v1 c2)) R4 D4) as S3.
    destruct (u8D d3') as [hi d4] eqn:EU5. cbn [fst snd] in S3 |- *.
    destruct S3 as (U5 & R5 & D5 & M5 & E5a & E5h & E5t & E5b & E5p & E5c & E5s & E5n & E5o).
    rewrite E3p in U4. rewrite E4p, E3p in U5. fold P in U3, U4, U5.
    assert (MF24 : mf 0 d2 d4).
    { replace 0 with (0 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact M3| exact M4| lia| lia]| exact M5| lia| lia]. }
    assert (MF04 : mf 1 d d4) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF24| lia| lia]).
    pose proof (mf_pc _ _ _ MF04) as PC4. pose proof (mf_fe _ _ _ MF04) as FE4. pose proof (mf_fe _ _ _ MF2) as FE2.
    (* ==== target_run+0x18cc .. +0x18f0: the three dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (u19_reads _ (ac_sp F) pv c2 P m2 FR2 fc2); [lia| lia| exact V2| exact PB2| exact MEMI2| exact PRE2|].
    intros m3 z11 z12 z13 MU23 WM23 MI3 V3 PB3.
    (* the invariant at m3 for d4 (the reads wrote V's pc only) *)
    assert (WV : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF) [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)]).
    { repeat constructor; cbn; unfold P_LOCALS_OFF; lia. }
    assert (BAND3 : PCONSTS_any F m3).
    { eapply pconsts_transport; [exact BAND2| exact MU23| exact WM23| | |]; cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; repeat split; lia. }
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU23| exact WM23| cbn; lia]).
    assert (MC4 : MemInvPc librep hp F d4 st2 m3 (u19_v3 c2)).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m3 _ c2 (u19_v3 c2) LA2 LBL2 errv2);
        try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
                  | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND3| exact MU23
                  | exact WM23| exact WV| exact MI3| exact ST3| exact V3| exact R5| exact (di_wf _ D5)| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH2).
      all: try congruence.
      all: unfold zlength in *; lia. }
    assert (PR23 : presP F (winVP F) m2 m3).
    { eapply (presP_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU23| exact WM23| | intros iv []].
      constructor; [right; left; cbn; unfold P_V_OFF; lia| constructor]. }
    assert (PR03 : presP F (winVP F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
    (* ==== target_run+0x18f0: the NULL test; the bits and the value ==== *)
    eapply (u19_s4 _ (ac_sp F) pv (u8_val c2 P) (u8_val (u19_v1 c2) P) (u8_val (u19_v2 c2) P) m3 FR2 fc2);
      [exact PVR| apply u8_val_range| apply u8_val_range| apply u8_val_range| |].
    - (* ===== want_inf gave NULL: SKIP (target_run+0x2178: s10 := 2, then the accounting tail) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      pose proof (pscratch_keepV F m m3 AOK PSCR PR03) as PSCR3.
      assert (PRA3 : presP F (winArmP F) m m3) by (eapply presP_weakenO; [exact (winVP_arm F)| exact PR03]).
      assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 19%N d d4 m m3 st2 (u19_v3 c2) DSL_SKIP).
      unfold acct_pre.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC4 (conj PSCR3 (conj PRA3 (conj D5 (conj AF4 FRM2)))))))))));
        [unfold DSL_SKIP; lia| cbn; lia].
    - (* ===== want_inf gave the stream at pv: inflatePrime ===== *)
      intros PNZ.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      (* the model's operands are the machine's *)
      pose proof (u8_val_range c2 P) as BR. rewrite <- U3 in BR.
      assert (EB : u8_val c2 P mod 19 - 1 = -1 + Z.of_N (Z.to_N b0 mod 19)).
      { rewrite <- U3. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 19) with 19. lia. }
      assert (EV : u8_val (u19_v1 c2) P + 256 * u8_val (u19_v2 c2) P = lo + 256 * hi) by (rewrite U4, U5; reflexivity).
      rewrite EB, EV.
      assert (BTR : -2^31 <= -1 + Z.of_N (Z.to_N b0 mod 19) < 2^31).
      { rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 19) with 19. pose proof (Z.mod_pos_bound b0 19 ltac:(lia)). lia. }
      assert (VR : -2^31 <= lo + 256 * hi < 2^31).
      { rewrite U4, U5. pose proof (u8_val_range (u19_v1 c2) P). pose proof (u8_val_range (u19_v1 (u19_v1 c2)) P). lia. }
      remember (-1 + Z.of_N (Z.to_N b0 mod 19)) as bits eqn:EBITS.
      remember (lo + 256 * hi) as value eqn:EVAL.
      destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv] eqn:EPR. cbn beta iota zeta.
      (* hstore: the model re-files the slot *)
      apply implMD_modify_bind.
      set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |}) in *.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e')) in *.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}).
      { rewrite E5h, E4h, E3h. exact NTH. }
      rewrite <- PWSL.
      (* ==== target_run+0x192c: inflatePrime (the DU site, sp = SPF) ==== *)
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (inflatePrime_siteP_r2 F d4 st2 m3 (u19_v3 c2) slot hnv z ist bits value);
          [exact AOK| exact MC4| exact D5| exact SLT| exact NTH4| exact BTR| exact VR| unfold U19_RET_IPRIME; vm_compute; reflexivity| exact FRM2]. }
      cbv beta. intros ms5 PO5. rewrite EPR in PO5.
      destruct PO5 as (u0' & u1' & u2' & p1' & p2' & p3' & p4' & p5' & p6' & p7' & u3' & u4' & u5' & u6' & FR5 & fc5 & m5 & -> & FRM5 & RC5 & MC5 & PR35).
      fold e' d5 in MC5.
      rewrite (ret_pc_even U19_RET_IPRIME) by (unfold U19_RET_IPRIME; cbn; lia).
      (* the new D-state keeps the invariants *)
      assert (DI5 : dinv d5) by (unfold d5, e'; apply hstore_dinv; [exact D5| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF45 : mf 0 d4 d5) by (unfold d5; eapply hstore_mf0; exact MF04).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63).
      { unfold d5. cbn [d_out_bytes sd_h]. rewrite E5o, E4o, E3o. pose proof (mf_out_bytes _ _ _ MF2) as OBX. clear -OBX RM3. lia. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (unfold d5; cbn [d_pc d_fe sd_h]; lia).
      assert (PR05 : presP F (winVP F) m m5) by (eapply presP_trans; [exact PR03| exact PR35]).
      (* ==== target_run+0x1930: s0 = rc; the note's arguments ==== *)
      eapply (u19_s5 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR5 fc5); [lia| lia|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m5 (u19_v3 c2) ZF_inf_prime_bits _
                  [PA_i bits; PA_i value; PA_i rcv] U19_FMT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil19; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [app args_static_r2]; split; [apply li_arg; exact BTR|]; split; [apply li_arg; exact VR|]; split; [apply li_arg; exact RC5| exact I]
          | unfold nl; apply U_zlines.zline_inf_prime; [exact BTR| exact VR| exact RC5]
          | vm_compute; reflexivity
          | apply prime_lineO_len
          | apply prime_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB5
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"inf_prime bits=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply prime_lineO_len).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_r2_dinv; [clear - LL1; lia| exact OB5| exact DI5]).
      assert (MF06 : mf 2 d (vnote_d_r2 true l1 d5)).
      { replace 2 with (1 + 0 + 1) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF04| exact MF45| lia| lia]| apply vnote_d_r2_mf; [clear -LL1; lia| exact PC5]| lia| lia]. }
      rewrite (ret_pc_even U19_RET_NOTE) by (unfold U19_RET_NOTE; cbn; lia).
      assert (PR06 : presP F (winVP F) m m6) by (eapply presP_trans; [exact PR05| exact PR56]).
      pose proof (pscratch_keepV F m m6 AOK PSCR PR06) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (winVP_arm F)| exact PR06]).
      assert (AF6 : arm_frame d (vnote_d_r2 true l1 d5)) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rcv), the accounting: target_run+0x1950 snez s10,s0 ; the tail target_run+0x2944 ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u19_s6 _ rcv m6 FR6 fc6); [exact RC5|].
      rewrite snez_rc_okZ.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 19%N d (vnote_d_r2 true l1 d5) m m6 st6 _ (rc_okZ rcv)).
      unfold acct_pre.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC6 (conj PSCR6 (conj PRA6 (conj DI6 (conj AF6 FRM6)))))))))));
        cbn; lia.
  Qed.

  (** the fixed statement U_A19_stmt (D17b/DU/Tr2/Seg/U_A19.v): arm_stmtPxB 19, by the budget lift of sites/du/ArmBud_r2 *)
  Theorem U_A19_proof : U_A19_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A19_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 19%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 19%N U_A19_core) BK19 BKK19).
  Qed.
End ArmU19.

(*           (               ),             the r2 MACHINE WALK of ARM 24 (OP_INF_BACK) inlined in target_run on the r2
   UBSAN pin (                    , api r2         , lps         ). Ported piece for piece from the 11-15 plain
   D17b/DP/Sp/P_ibackO_head.v (ib_s1 .. ib_s8;         UBSan section: in the r2 UBSan pin dsl_step is inlined, so the
   UBSan arm has the plain shape), with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame) and registers. Compiled against
   the r2 vocabulary in                    (AddrU, DUImg, F_memset, Tr2/PSpFrame, Sp/U_u8: all built for r2 UBSan).
   Symbol plus offset only.
   r2 UBSan changes against the 11-15 plain pieces (read off the r2 UBSan listing dis/target_run_u.dis, reach from
   target_run+0xb1c to target_run+0x29a0):
     - entry target_run+0xb1c (= Tr2/PSpFrame.P_ARM_ENTRY 24); V at sp + 504; the z_stream at sp + 264 (the        band);
       the ib_ctx at sp + 1152 (P_LOCALS_OFF); the statics pointer is s8; the arm's rc is s10 (UBSan arm_regsP: s10 free,
       s11 = 1 fixed); the op index stays in s5 (never touched);
     - the choice byte and the flag are CALLS here: [jal dsl_u8] (target_run+0xb20; D17b/DU/Sp/U_u8.dsl_u8_spec, built for
       r2) and [jal dsl_flag] (target_run+0xb2c; the 11-15 UBSan D17b/DU/Sp/H_flag.dsl_flag_spec: a site, not walked here);
       the flag's reservoir words (V + 576 / V + 580) are dsl_flag's writes, not the arm's;
     - s1 = the choice byte, then wb = (b & 7) + 8; s0 = the flag; s3 = in_n; s2 = inflateBack's rc;
     - both exits reload s3 from SPF + 224 (band B word 9 = P_FNV_BASIS: PCONSTS) at target_run+0x18b8 and go to the shared
       accounting tail target_run+0x2944 (P_ACCT) with s10 = rc: the init-failure path [j +0x21c8 ; li s10,1 ; j +0x18b8]
       after its dsl_note, the success path [add s2,s2,-1 ; snez s10,s2 ; j +0x18b8]; the ctx's h is read from SPF + 224 too;
     - the version string is AddrU.a_target_run_24 (".rodata 1.4"), the three note formats AddrU.a_target_run_25 / _81 / _82.
   Every proof ends in Qed; no assumption beyond the Section-free statements above. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the r2 UBSan labels of arm 24                                     *)
(* ===================================================================== *)
Definition U_IB_ENTRY : Z := (addr! (AddrU.f_target_run + 0xb1c)).        (** = P_ARM_ENTRY 24 *)
Definition U_IB_RET_U8 : Z := (addr! (AddrU.f_target_run + 0xb24)).       (** ra of the jal dsl_u8 *)
Definition U_IB_RET_FLAG : Z := (addr! (AddrU.f_target_run + 0xb30)).     (** ra of the jal dsl_flag *)
Definition U_IB_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xb68)).    (** ra of the jal stage_bytes *)
Definition U_IB_RET_MEMSET : Z := (addr! (AddrU.f_target_run + 0xb7c)).   (** ra of the jal memset *)
Definition U_IB_RET_INIT : Z := (addr! (AddrU.f_target_run + 0xbc0)).     (** ra of the jal inflateBackInit_ *)
Definition U_IB_RET_NOTE0 : Z := (addr! (AddrU.f_target_run + 0xbe0)).    (** ra of the init failure's jal dsl_note *)
Definition U_IB_OK : Z := (addr! (AddrU.f_target_run + 0x21ec)).          (** inflateBackInit_ returned 0 *)
Definition U_IB_RET_BACK : Z := (addr! (AddrU.f_target_run + 0x27b0)).    (** ra of the jal inflateBack *)
Definition U_IB_RET_END : Z := (addr! (AddrU.f_target_run + 0x27bc)).     (** ra of the jal inflateBackEnd *)
Definition U_IB_RET_NOTE1 : Z := (addr! (AddrU.f_target_run + 0x27e0)).   (** ra of the first jal dsl_note *)
Definition U_IB_RET_NOTE2 : Z := (addr! (AddrU.f_target_run + 0x2800)).   (** ra of the second jal dsl_note *)
Definition U_IB_X : Z := (addr! (AddrU.f_target_run + 0x18b8)).           (** the shared exit: ld s3,224(sp) ; j P_ACCT *)
Definition U_FMT_IB_INIT : Z := AddrU.a_target_run_25.   (** "inf_back init wb=%d rc=%d\n" *)
Definition U_FMT_IB_WB : Z := AddrU.a_target_run_81.     (** "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n" *)
Definition U_FMT_IB_OUTN : Z := AddrU.a_target_run_82.   (** "  outn=%lu calls=%lu stopped=%d h=%016llx\n" *)
Definition U_IB_VERSION : Z := AddrU.a_target_run_24.    (** the version string dsl.c passes ("1.4") *)
Definition U_IB_FA_READY : Z := (addr! (AddrU.d_dsl_alloc_armed + 4)).   (** the statics' fa_ready byte: 4(s8) *)

Lemma U_IB_ENTRY_arm : U_IB_ENTRY = P_ARM_ENTRY 24.
Proof. vm_compute. reflexivity. Qed.

Lemma P_ACCT_lit : P_ACCT = (addr! (AddrU.f_target_run + 0x2944)).
Proof. reflexivity. Qed.

(** a nonzero int stays nonzero through the 64-bit mask (11-15 P_ibackO_head.ib_land64_nzO) *)
Lemma ub_land64_nz : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** memset (r2 UBSan, D17b/DU/F_memset.memset_spec) at literal arguments (11-15 P_libwrap.memset_specZ, restated) *)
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
        F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(* ===================================================================== *)
(** ** + 0xb1c: dsl_u8 (the choice byte, U_u8.dsl_u8_spec) -> dsl_flag's entry *)
(* ===================================================================== *)
Lemma ub_s1 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     VAT psegs m' (SP + 504) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u8_val v P))
                      (Z_to_bv 64 (SP + 504)) z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE K.
  unfold U_IB_ENTRY, U_IB_RET_FLAG in *.
  (* add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m F fc); [exact V| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 PO1. unfold dsl_u8_post in PO1.
  destruct PO1 as (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xb24))) by (cbn; lia).
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep.
  eapply K; [exact V1| exact PB1| exact MI1| exact MU1| exact WM1].
Qed.

(* ===================================================================== *)
(** ** + 0xb30: back from dsl_flag (a0 = the flag): the scratch pointers' NULL tests (not NULL: premises) ; s10 := 2 ;
       wb := (b & 7) + 8 ; stage_bytes(V, sc_in, 8192, K_ZBUF)'s entry *)
(* ===================================================================== *)
Lemma ub_s2 : forall (Q : machine_state -> Prop) (SP Din Dwin b fv : Z) (y1 y2 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < Din < 2^64 -> 0 < Dwin < 2^64 -> 0 <= b < 256 -> 0 <= fv < 2^64 ->
  rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fv) (Z_to_bv 64 (Z.land b 7 + 8))
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 Din) (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 b) (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_FLAG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DIN DWIN BR FVR STC K.
  unfold U_IB_RET_FLAG, U_IB_RET_STAGE, PDSL_STATICS in *.
  (* ld a1,8(s8) ; li s10,2 ; bnez a1 (taken) *)
  zstep. zstep. zstep. br_t B0. try clear B0.
  (* mv s0,a0 ; ld a0,32(s8) ; bnez a0 (taken) *)
  zstep. zstep. zstep. br_t B1. try clear B1.
  (* and s1,s1,7 ; add s1,s1,8 ; add a0,sp,504 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** + 0xb68: back from stage_bytes (a0 = in_n) -> s3 := in_n ; memset(&st, 0, 112) -> zalloc / zfree = the hooks
       (masked by fa_ready) -> inflateBackInit_(&st, wb, sc_win, version, 112)'s entry *)
(* ===================================================================== *)
(** the z_stream after dsl.c's memset and the two hook stores *)
Definition ub_fresh_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

Lemma ub_s3 : forall (Q : machine_state -> Prop) (SP wb inn Din Dwin : Z) (y1 y2 : word) (zj : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= inn < 2^64 -> 0 <= wb < 2^64 ->
  mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [CB 112 zj] ->
  rw_cells psegs m U_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (forall (m' : word -> option byte) (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : word),
     mem_inv psegs m' -> munch [(SP + 264, SP + 376)] m m' -> wmono psegs m m' ->
     rw_cells psegs m' (SP + 264) ub_fresh_cells ->
     rw_cells psegs m' U_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
     rw_cells psegs m' AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_INIT) (Z_to_bv 64 SP) x3 x4 w5 w6 w7 x8 (Z_to_bv 64 wb)
                      (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 wb) (Z_to_bv 64 Dwin) (Z_to_bv 64 U_IB_VERSION) (Z_to_bv 64 112)
                      w15 w16 w17 x18 (Z_to_bv 64 inn) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 w28 w29 w30 w31)
           F (Z_to_bv 64 AddrU.f_inflateBackInit_) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) (Z_to_bv 64 inn) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB INR WBR MI ZJ FA STC K.
  unfold U_IB_RET_STAGE, U_IB_RET_INIT, U_IB_VERSION, U_IB_FA_READY in *. unfold PDSL_STATICS in *.
  (* mv s3,a0 ; add a0,sp,264 ; li a2,112 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut; [eapply (memset_specZ (SP + 264) 0 112) with (F := F) (fc := fc) (m := m) (junk := zj); [lia| lia| lia| lia| exact ZJ| exact MI]|].
  cbv beta. intros ms1 PO1. unfold memset_postZ in PO1.
  destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & Z1).
  replace (SP + 264 + 112) with (SP + 376) in MU1 by lia.
  change (0 mod 256) with 0 in Z1. change (Z.to_nat 112) with 112%nat in Z1.
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0xb7c))) by (cbn; lia).
  assert (FA1 : rw_cells psegs m1 (addr! (AddrU.d_dsl_alloc_armed + 4)) [CB 1 [Z_to_bv 8 1]])
    by (eapply rw_cells_transport; [exact FA| exact MU1| exact WM1| cbn; lia]).
  assert (STC1 : rw_cells psegs m1 AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)])
    by (eapply rw_cells_transport; [exact STC| exact MU1| exact WM1| cbn; lia]).
  clear FA STC.
  (* the zeroed z_stream as the cells the two hook stores hit *)
  apply (rw_cells_split_CB psegs m1 (SP + 264) [] 112 _ [] [64; 8; 8; 8; 24]%nat) in Z1; [| reflexivity].
  cbn [mk_CB_cells app] in Z1.
  (* auipc ; auipc ; lbu a3,4(s8) ; ld a2,32(s8) ; add a0 ; add a1 ; neg a3 ; and a0 ; and a1 ; sd a0,328(sp) ; sd a1,336(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* auipc a1 ; add a0,sp,264 ; add a3 (version) ; li a4,112 ; mv a1,s1 ; jal inflateBackInit_ *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (ZF : rw_cells psegs m1 (SP + 264) ub_fresh_cells).
  { eapply (Stdio_pure.rw_cells_recast psegs); [exact Z1| cbn; repeat split; reflexivity| vm_compute; reflexivity| reflexivity]. }
  eapply (K m1 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6'); [exact MI1| exact MU1| exact WM1| exact ZF| exact FA1| exact STC1].
Qed.

(* ===================================================================== *)
(** ** + 0xbc0: back from inflateBackInit_ (a0 = rc). rc != 0: the init note's call. rc = 0 (+ 0x21ec): the ib_ctx
       (in = sc_in, in_n, served = pre, the counters 0, h = 224(sp)), next_in / avail_in = (sc_in, in_n) or (NULL, 0)
       (+ 0x2788), and inflateBack(&st, ib_in, &c, ib_out, &c)'s entry *)
(* ===================================================================== *)
(** the ib_ctx as dsl.c fills it *)
Definition ub_ctx0_cells (Din inn pre : Z) (hw : word) : list cell :=
  [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 inn); C4 (Z_to_bv 64 pre); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 0); C8 hw].
(** the z_stream's first 12 bytes as dsl.c sets them (the rest as inflateBackInit_ left it) *)
Definition ub_zst_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook);
   C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 j2].

Lemma ub_s4 : forall (Q : machine_state -> Prop) (SP wb inn pre rc Din Dwin S : Z) (y1 y2 hw : word) (cj j1 j2 : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= inn < 2^32 -> (pre = 0 \/ pre = 1) ->
  -2^31 <= rc < 2^31 -> 0 <= wb < 2^64 -> 0 <= Din < 2^64 -> length j1 = 56%nat ->
  mem_inv psegs m ->
  rw_cells psegs m AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  rw_cells psegs m (SP + 224) [C8 hw] ->
  (* rc != 0: dsl_note(V, "inf_back init wb=%d rc=%d\n", wb, rc) *)
  (rc <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_NOTE0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pre) (Z_to_bv 64 wb)
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_FMT_IB_INIT) (Z_to_bv 64 wb) (Z_to_bv 64 rc) x14 x15 x16 x17
                      x18 (Z_to_bv 64 inn) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = 0: the ctx and the z_stream's next_in / avail_in, then inflateBack *)
  (rc = 0 -> rw_cells psegs m (SP + 1152) [CB 48 cj]) ->
  (rc = 0 -> rw_cells psegs m (SP + 264) [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
                                          C8 (Z_to_bv 64 0); CB 24 j2]) ->
  (rc = 0 ->
     forall (m' : word -> option byte),
       mem_inv psegs m' -> munch [(SP + 264, SP + 376); (SP + 1152, SP + 1200)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (SP + 1152) (ub_ctx0_cells Din inn pre hw) ->
       rw_cells psegs m' (SP + 264) (ub_zst_cells (if pre =? 1 then Din else 0) (if pre =? 1 then inn else 0) (firstn 44 (skipn 4 (skipn 8 j1))) S j2) ->
       rw_cells psegs m' AddrU.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
       rw_cells psegs m' (SP + 224) [C8 hw] ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_BACK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pre) (Z_to_bv 64 wb)
                        (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 AddrU.f_ib_in) (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 AddrU.f_ib_out)
                        (Z_to_bv 64 (SP + 1152)) x15 x16 x17
                        x18 (Z_to_bv 64 inn) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_inflateBack) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pre) (Z_to_bv 64 wb) (Z_to_bv 64 rc) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 inn) x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_INIT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB INR PRE RCR WBR DIN LJ1 MI STC HW KF CTX0 ZST0 KS.
  unfold U_IB_RET_INIT, U_IB_RET_NOTE0, U_IB_RET_BACK, U_FMT_IB_INIT in *. unfold PDSL_STATICS in *.
  zstep.   (* bnez a0 *)
  destruct (Z.eq_dec rc 0) as [RZ|RNZ].
  - subst rc. br_f B0. clear B0.
    specialize (KS eq_refl). specialize (CTX0 eq_refl). specialize (ZST0 eq_refl).
    pose proof (munch_refl [(SP + 264, SP + 376); (SP + 1152, SP + 1200)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    apply (rw_cells_split_CB psegs m (SP + 1152) [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in CTX0; [| reflexivity]. cbn [mk_CB_cells app] in CTX0.
    apply (rw_cells_split_CB psegs m (SP + 264) [] 56 _ _ [8; 4; 44]%nat) in ZST0; [| reflexivity]. cbn [mk_CB_cells app] in ZST0.
    (* j + 0x21ec ; ld a0,8(s8) ; add a1,sp,1160 ; sd zero,0(a1) ; sd zero,8(a1) ; sd zero,16(a1) ; sd zero,24(a1) ; sd a0,1152(sp) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* in_n and served are two 4-byte fields of the 8 bytes just zeroed, stopped and pad likewise *)
    name_mem mc.
    lazymatch type of CTX0 with rw_cells _ _ _ [_; _; _; _; _; CB 8 ?c5] =>
      assert (CTX1 : rw_cells psegs mc (SP + 1152) [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                                    C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 c5])
        by (eapply (Stdio_pure.rw_cells_recast psegs); [exact CTX0| | reflexivity| reflexivity];
            pose proof CTX0 as [[CW _] _]; cbn in CW |- *; tauto)
    end.
    clear CTX0.
    (* sw s3,1160(sp) ; ld a1,224(sp) ; sd a1,1192(sp) ; beqz s0 *)
    zstep. zstep. zstep. zstep.
    destruct PRE as [-> | ->].
    + (* prefeed = 0 (+ 0x2780): next_in = NULL, avail_in = 0 *)
      br_t B1. clear B1.
      zstep. zstep.   (* li a0,0 ; li a1,0 *)
      zstep. zstep.   (* sd a0,264(sp) ; sw a1,272(sp) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC| exact HW].
    + (* prefeed = 1: served = 1, next_in = sc_in, avail_in = in_n *)
      br_f B1. clear B1.
      zstep. zstep. zstep. zstep.   (* li a1,1 ; sw a1,1164(sp) ; mv a1,s3 ; j + 0x2788 *)
      zstep. zstep.   (* sd a0,264(sp) ; sw a1,272(sp) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC| exact HW].
  - lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B0 end.
    + zify_cond B0. clear B0.
      (* mv a3,a0 ; auipc ; add a1 (fmt) ; add a0,sp,504 ; mv a2,s1 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply KF. exact RNZ.
    + exfalso. zify_cond B0. apply (ub_land64_nz rc); [lia| exact RNZ| exact B0].
Qed.

(* ===================================================================== *)
(** ** + 0xbe0: back from the init failure's note: s10 := 1 (DSL_LIBERR) ; s3 := 224(sp) -> the accounting tail *)
(* ===================================================================== *)
Lemma ub_s4f : forall (Q : machine_state -> Prop) (SP : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  rw_cells psegs m (SP + 224) [C8 hw] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 hw x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_NOTE0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HW K. unfold U_IB_RET_NOTE0, P_ACCT in *.
  (* j + 0x21c8 ; li s10,1 ; j + 0x18b8 ; ld s3,224(sp) ; j + 0x2944 *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x27b0: back from inflateBack (a0 = rc) -> s2 := rc -> inflateBackEnd(&st)'s entry *)
(* ===================================================================== *)
Lemma ub_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_END) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 264)) x11 x12 x13 x14 x15 x16 x17
                   x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_inflateBackEnd) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_BACK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IB_RET_BACK, U_IB_RET_END in *.
  (* mv s2,a0 ; add a0,sp,264 ; jal inflateBackEnd *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x27bc: back from inflateBackEnd (a0 = end) -> dsl_note(V, "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n", ..) *)
(* ===================================================================== *)
Lemma ub_s6 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_NOTE1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_FMT_IB_WB) x9 x19 x8 x18 x10 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_END) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_IB_RET_END, U_IB_RET_NOTE1, U_FMT_IB_WB in *.
  (* mv a6,a0 ; auipc ; add a1 (fmt) ; add a0,sp,504 ; mv a2,s1 ; mv a3,s3 ; mv a4,s0 ; mv a5,s2 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x27e0: back from the first note -> the ctx's total / calls / stopped / h ->
       dsl_note(V, "  outn=%lu calls=%lu stopped=%d h=%016llx\n", ..) *)
(* ===================================================================== *)
Lemma ub_s7 : forall (Q : machine_state -> Prop) (SP c0 c1 c2 tot cal sto h : Z) (pad : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= sto < 2^31 ->
  rw_cells psegs m (SP + 1152) [C8 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 cal);
                                C4 (Z_to_bv 64 sto); C4 pad; C8 (Z_to_bv 64 h)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_IB_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_FMT_IB_OUTN) (Z_to_bv 64 tot) (Z_to_bv 64 cal) (Z_to_bv 64 sto) (Z_to_bv 64 h) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_NOTE1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB STO CTX K. unfold U_IB_RET_NOTE1, U_IB_RET_NOTE2, U_FMT_IB_OUTN in *.
  (* ld a2,1168(sp) ; ld a3,1176(sp) ; lw a4,1184(sp) ; ld a5,1192(sp) ; auipc ; add a1 (fmt) ; add a0,sp,504 ; jal dsl_note *)
  do 8 zstep.
  rewrite (sx32_small sto) by exact STO.
  exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2800: back from the second note: s10 := (rc != Z_STREAM_END) ; s3 := 224(sp) -> the accounting tail *)
(* ===================================================================== *)
Lemma ub_s8 : forall (Q : machine_state -> Prop) (SP rc : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rc < 2^31 ->
  rw_cells psegs m (SP + 224) [C8 hw] ->
  (forall x18 : word,
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 hw x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rc =? 1 then 0 else 1)) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rc) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IB_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HW K. unfold U_IB_RET_NOTE2, P_ACCT in *.
  (* add s2,s2,-1 ; snez s10,s2 ; j + 0x18b8 ; ld s3,224(sp) ; j + 0x2944 *)
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.b2z (0 <? Z.land (rc + -1) 18446744073709551615)) with (if rc =? 1 then 0 else 1); [exact (K (Z_to_bv 64 (rc + -1)))|].
  destruct (Z.eqb_spec rc 1) as [->|NE]; [reflexivity|].
  assert (P : 0 < Z.land (rc + -1) 18446744073709551615).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    destruct (Z.lt_ge_cases (rc + -1) 0).
    - rewrite <- (Z.mod_add (rc + -1) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  apply Z.ltb_lt in P. rewrite P. reflexivity.
Qed.

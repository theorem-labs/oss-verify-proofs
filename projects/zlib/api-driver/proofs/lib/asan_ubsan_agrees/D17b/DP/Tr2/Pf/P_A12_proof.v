(*                      (api r2          PLAIN, pin            , lps         ): THE PROOF OF SEGMENT P_A12 = ARM 12 (def_copy),
   D17b/DP/Tr2/Seg/P_A12.P_A12_stmt (= Tr2/ArmStmtP.arm_stmtPxB .. 12). The 11-15 route, carried to r2:
     11-15 w2 plain source D17b/DP/Sp/P_dcopyO.v (dcopy_O, zinl12_site, dcopy_exit;        r2), its machine pieces
     P_dcopyO_head.v / P_cpputO.v (this seat's SegA12.P_A12_walk, r2 offsets), the lift ArmBudP.arm_stmtPxB_of0 (    
                              ).
   Premises (        R1,    , R3,    ,    ,    ): the Section hypotheses below, each named with its 11-15 source. Small pure
   lemmas without a built r2 twin are proved here under their 11-15 names (   ), each citing its source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 acct_tailK_r2 acct_post_r2
     note_siteG_r2 PendRep_r2 ArmBud_r2 want_def_site_stmtO_r2 dcopy_call_site_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A12.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).


(* ===================================================================== *)
(** ** THE MACHINE PIECES OF ARM 12 (r2 offsets): the walk (was SegA12.P_A12_walk; its header follows) *)
(* ===================================================================== *)
(*                      (api r2          PLAIN, pin            , lps         ): THE MACHINE PIECES OF ARM 12 (OP_DEF_COPY) on r2,
   the 11-15 texts carried to r2 offsets and the r2 frame (D17b/DP/Tr2/PSpFrame: V @520, hn out-cell @280 = P_S_OFF, frame 1328):
     11-15 D17b/DP/Sp/P_dcopyO_head.v (w2 plain source): zero_block_split112d, dc12_s0 .. dc12_s4;
     11-15 D17b/DP/Sp/P_cpputO.v (w2 plain source): cpput_s0, cpput_s1, cpfail_s (the put piece and the LIBERR exit);
     11-15 D17b/DP/Sp/P_libwrap.v: memset_specZ (from the built D17b/DP/F_memset.memset_spec).
   r2 listing (             plain target_run 0x0 0x4000; symbol + offset only):
     +0x7c4 sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280 ; jal want_def                                   (dc12_s0)
     +0x7d4 li s11,2 ; bnez a0 (else j +0x3acc) ; mv s0,a0 ;
            ld a0,704(sp) ; lui a1,        ; ld a2,200(sp) ; add a0,a0,a2 ; addw a1,a1,-1 ; bgeu a0,a1 (else j +0x3acc) ;
            li a0,128 ; li s2,128 ; jal tramp_alloc_raw_malloc                                                  (dc12_s1)
     +0x80c bnez a0 (else j +0x3acc) ; mv s1,a0 ; li a2,128 ; li a1,0 ; jal memset ;
            ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; add a0,a0,128 ; sd s1,696(sp) ; sd a0,704(sp) ;
            add s1,s1,16 ; mv a0,s1 ; mv a1,s0 ; jal deflateCopy                                                (dc12_s2)
     +0x850 mv s0,a0 ; a1 = "def_copy rc=%d\n" ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note                        (dc12_s3)
     +0x868 bnez s0 (to +0x1730) ; ld a3,280(sp) ; add a0,sp,520 ; li a1,3 ; j +0x1160                         (dc12_s4)
     +0x1160 mv a2,s1 ; jal dsl_hput                                                                            (cpput_s0)
     +0x1168 li s11,0 ; j +0x3acc                                                                               (cpput_s1)
     +0x1730 li s11,1 ; j +0x3acc                                                                               (cpfail_s)
   r2 changes from 11-15: offsets; V @520 (was 536), hn @280 (was 296), frame 1328 (was 1344); the cap constant at SPF+200
   (was 232); the allocator entry is tramp_alloc_raw_malloc (11-15                     , an AddrP alias of it on r2); every
   exit to the accounting tail goes to P_ACCT = +0x3acc (11-15 P_TAIL_GENERIC = +0x3c88); the two-flag constant band (PCONSTS
   takes any_failed and rep, r2 has no status word). RAW MACHINE LEVEL: no model, no invariant, no hypothesis. *)
Definition P_DC_ENTRY : Z := (addr! (AddrP.f_target_run + 0x7c4)).        (** = P_ARM_ENTRY 12 *)
Definition P_DC_RET_WD : Z := (addr! (AddrP.f_target_run + 0x7d4)).       (** ra of the jal want_def *)
Definition P_DC_RET_MALLOC : Z := (addr! (AddrP.f_target_run + 0x80c)).   (** ra of the jal tramp_alloc_raw_malloc *)
Definition P_DC_RET_COPY : Z := (addr! (AddrP.f_target_run + 0x850)).     (** ra of the jal deflateCopy *)
Definition P_DC_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x868)).     (** ra of the jal dsl_note *)
Definition P_CP_PUT : Z := (addr! (AddrP.f_target_run + 0x1160)).         (** the put piece (arms 12 and 23) *)
Definition P_CP_RET_HPUT : Z := (addr! (AddrP.f_target_run + 0x1168)).    (** ra of its jal dsl_hput *)
Definition P_CP_FAIL : Z := (addr! (AddrP.f_target_run + 0x1730)).        (** the LIBERR exit (li s11,1 ; j +0x3acc) *)
Definition P_MEMSET : Z := AddrP.f_memset.

Lemma P_DC_ENTRY_arm : P_DC_ENTRY = P_ARM_ENTRY 12.
Proof. vm_compute. reflexivity. Qed.

(** P_libwrap.memset_specZ (11-15), over the built r2 F_memset.memset_spec *)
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

(** the fresh zeroed 128-byte block as two header words + the 112-byte payload *)
Lemma zero_block_split112d : forall m A,
  rw_cells psegs m A [CB 128 (repeat (Z_to_bv 8 0) 128)] ->
  rw_cells psegs m A [CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)]
  /\ rw_cells psegs m (A + 16) [CB 112 (repeat (Z_to_bv 8 0) 112)].
Proof.
  intros m A H0.
  assert (R : rw_cells psegs m A ([CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8)] ++ [CB 112 (repeat (Z_to_bv 8 0) 112)])).
  { eapply rw_cells_recast; [exact H0| | |].
    - cbn. repeat split; reflexivity.
    - reflexivity.
    - reflexivity. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2]. split; [exact R1|].
  cbn [cells_size csize Nat.add] in R2. replace (A + Z.of_nat 16) with (A + 16) in R2 by lia. exact R2.
Qed.

(** +0x7c4: hn := 0 ; want_def(V, &hn) *)
Lemma dc12_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 280) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 280) [C8 (Z_to_bv 64 0)] -> munch [(SP + 280, SP + 288)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 (SP + 280)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DC_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_DC_ENTRY, P_DC_RET_WD in *.
  pose proof (munch_refl [(SP + 280, SP + 288)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x7d4: s11 := 2 ; the NULL test ; s0 := the source stream ; the live-cap compare of the inlined dsl_zalloc (128 = 112 + 16) ;
    a0 := 128 ; s2 := 128 ; the call of tramp_alloc_raw_malloc (to its entry) *)
Lemma dc12_s1 : forall (Q : machine_state -> Prop) (SP pv af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> PCONSTS m SP k af rep -> mv_live v <= 4194304 ->
  (* exit N: want_def gave NULL: the accounting tail with s11 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit R: the live cap refuses: the accounting tail with s11 = 2 *)
  (forall (y10 y11 y12 : word), pv <> 0 -> 4194304 < mv_live v + 128 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit M: at tramp_alloc_raw_malloc's entry with a0 = 128 *)
  (forall (y11 y12 : word), pv <> 0 -> mv_live v + 128 <= 4194304 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 128) y11 y12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DC_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V WF BD LIVE KN KR KM.
  unfold P_DC_RET_WD, P_DC_RET_MALLOC, P_ACCT in *.
  unfold PCONSTS, const_cells, ZCAP_80, ZCAP_CMP, PDSL_STATICS, P_BAND_OFF, P_PRIME_OFF in BD.
  destruct BD as [BD BDP].
  pose proof (wf_live v WF) as RL. unfold zu64 in RL.
  (* li s11,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. br_f B0. clear B0. zstep. apply KN. reflexivity. }
  br_t B0. clear B0.
  (* mv s0,a0 ; ld a0,704(sp) ; lui a1 ; ld a2,200(sp) ; add ; addw ; bgeu *)
  vat_open V. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* the compare is on (live + ZCAP_80) mod 2^64 against ZCAP_CMP: taken <-> live + 128 <= 4 MiB *)
  if_cases B1; zify_cond B1; change 18446744073709551615 with (Z.ones 64) in B1; rewrite Z.land_ones in B1 by lia.
  - assert (C : mv_live v + 128 <= 4194304) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    (* li a0,128 ; li s2,128 ; jal tramp_alloc_raw_malloc *)
    zstep. zstep. zstep.
    eapply KM; [exact PNZ| exact C].
  - assert (C : 4194304 < mv_live v + 128) by (clear -B1 RL LIVE; Z.div_mod_to_equations; lia).
    zstep. eapply KR; [exact PNZ| exact C].
Qed.

(** +0x80c: back from the allocator (a0 = the block A, or 0): the NULL test ; memset(A, 0, 128) ; the header words and V's
    arena / live ; s1 := A + 16 ; deflateCopy(A + 16, the source) *)
Lemma dc12_s2 : forall (Q : machine_state -> Prop) (SP pv A : Z) (v : vmc) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= A < 2^64 ->
  VAT psegs m (SP + 520) v -> vmc_wf v -> mem_inv psegs m ->
  (A <> 0 -> rw_cells psegs m A [CB 128 junk] /\ A + 128 <= SP) ->
  (* exit G: no grant: the accounting tail, s11 as it came *)
  (A = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit C: at deflateCopy's entry: a0 = A + 16 (the zeroed 112 bytes), a1 = the source *)
  (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word), A <> 0 ->
     VAT psegs m' (SP + 520) (set_arena v A (mv_live v + 128)) ->
     rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128); CB 112 (repeat (Z_to_bv 8 0) 112)] ->
     munch [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_COPY) (Z_to_bv 64 SP) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 pv)
                      y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 AddrP.f_deflateCopy) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_MALLOC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 128) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DC_RET_MALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR AR V WF MI BLK KG KC.
  unfold P_DC_RET_MALLOC, P_DC_RET_COPY, P_ACCT, P_MEMSET in *.
  pose proof (wf_live v WF) as RL. pose proof (wf_arena v WF) as RA. unfold zu64 in RL, RA.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec A 0) as [AZ|ANZ].
  { subst A. br_f B0. clear B0. zstep. apply KG. reflexivity. }
  br_t B0. clear B0.
  destruct (BLK ANZ) as [BK ASP]. clear BLK.
  pose proof (munch_refl [(A, A + 128); (SP + 520 + 176, SP + 520 + 192)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; li a2,128 ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep.
  vat_open V.
  call (memset_specZ A 0 128); [lia| lia| lia| lia| exact BK| exact MI|].
  rename MI0 into MI.
  change (0 mod 256) with 0 in POST.
  pose proof (zero_block_split112d _ A POST) as [BH BP]. clear POST.
  (* ld a0,696(sp) ; sd s2,8(s1) ; sd a0,0(s1) ; ld a0,704(sp) ; add a0,a0,128 ; sd s1,696(sp) ; sd a0,704(sp) ; add s1,s1,16 ;
     mv a0,s1 ; mv a1,s0 ; jal deflateCopy *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply KC; [exact ANZ| unfold set_arena; vat_close; exact V| | exact MU| exact WM| exact MI].
  apply (proj2 (rw_cells_app psegs _ A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 128)] [CB 112 (repeat (Z_to_bv 8 0) 112)])).
  split; [exact BH|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 16) with (A + 16) by lia. assumption.
Qed.

(** +0x850: back from deflateCopy: s0 := rc ; dsl_note(V, "def_copy rc=%d\n", rc) *)
Lemma dc12_s3 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_DC_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 r x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 AddrP.a_target_run_15) r x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DC_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_DC_RET_COPY, P_DC_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x868: back from dsl_note: rc <> 0 -> +0x1730 ; else a3 := hn ; a0 := V ; a1 := 3 (K_DEF) ; j +0x1160, the put piece *)
Lemma dc12_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (SP + 280) [C8 hw] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_CP_FAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 3) x12 hw x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_CP_PUT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DC_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HW KF KP. unfold P_DC_RET_NOTE, P_CP_FAIL, P_CP_PUT in *.
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. clear B0. zstep. zstep. zstep. zstep. apply KP. reflexivity.
  - if_cases B0; [apply KF; exact RNZ|]. exfalso. zify_cond B0.
    change 18446744073709551615 with (Z.ones 64) in B0. rewrite Z.land_ones in B0 by lia.
    clear -B0 RC RNZ. Z.div_mod_to_equations. lia.
Qed.

(** +0x1160: a2 := s1 (the pending stream's word) ; jal dsl_hput. The caller has a0 = V, a1 = the kind, a3 = n *)
Lemma cpput_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_CP_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x9 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_hput) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_CP_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_CP_PUT, P_CP_RET_HPUT in *.
  zstep. zstep. exact K.
Qed.

(** +0x1168: back from dsl_hput: s11 := 0 ; j +0x3acc *)
Lemma cpput_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 0) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_CP_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_CP_RET_HPUT, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

(** +0x1730: the LIBERR exit: s11 := 1 ; j +0x3acc *)
Lemma cpfail_s : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_CP_FAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_CP_FAIL, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** Small pure lemmas without a built r2 twin (          )            *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v:105 *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

Section PresO.
  Context {rc : runConstT}.
  (** 11-15 D17b/DP/Sp/PA_hnO.v:42 *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** 11-15 D17b/DP/Sp/PA_hnO.v:50 (r2: pactx_ok of Tr2/ArmStmtP) *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
    presP F W m m'.
  Proof.
    intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - exact (H2 (HW a Hin)).
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
    - lia.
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

  (** 11-15 D17b/DP/Sp/P_dcopyO.v:210 band_presO, r2: the two band parts (band A at SPF + P_BAND_OFF, 184 bytes; the prime at
      SPF + P_PRIME_OFF, 8 bytes) *)
  Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + P_BAND_OFF <= a < ac_sp F + P_PRIME_OFF + 8 -> ~ W a) -> PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PC1 & PC2) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_BAND_OFF, P_PRIME_OFF in *.
    exists af, rp. unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF. split.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PC1| exact PR| lia| rewrite const_cells_size; change (Z.of_nat 184) with 184; lia|].
      rewrite const_cells_size. change (Z.of_nat 184) with 184. intros a Ha. apply NW. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PC2| exact PR| lia| cbn; lia|].
      cbn. intros a Ha. apply NW. lia.
  Qed.
End PresO.

(** 11-15 D17b/DP/Sp/P_zinlO.v:157 zinl_refusedO (the model's step alone: no machine step, no memory) *)
Lemma zinl_refusedO :
  forall (d : DS) (st : PState) (n : Z) (Q : bool * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
    evt psegs (Q (false, d) st) ms ->
    implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st Q ms.
Proof.
  intros d st n Q ms NR LV0 BIG K.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
  change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
  change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
  apply implM_getD. cbv beta zeta.
  destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
  { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
  destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
  - apply implMD_ret. exact K.
  - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v:66 dvcbn (the D-state / cell record reduction whitelist) *)
Local Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].

(** 11-15 D17b/DP/Sp/PA_zsite.v:68 (over sites/zinl_mallocO_r2.zgrant) *)
Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

(** 11-15 D17b/DP/Sp/PA_zsite.v:78 *)
Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** 11-15 D17b/DP/Sp/P_dcopyO.v:107 *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:67, :72, :78 *)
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

(** 11-15 D17b/DP/Sp/P_dcopyO.v:111, :115 *)
Lemma copy_line_lenO : forall tag rc, zlength tag <= 200 -> 1 <= zlength (copy_line tag rc) <= 239.
Proof.
  intros tag rc LT. unfold copy_line, zlength, DslZlib.nl in *. cbv delta [DslBytes.byte] in *.
  pose proof (sdecZ_length rc) as L1. cbv delta [DslBytes.byte] in L1. generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length]. lia.
Qed.
Lemma copy_line_bytesO : forall tag rc, Forall (fun ch => 0 <= ch < 256) tag -> Forall (fun ch => 0 <= ch < 256) (copy_line tag rc).
Proof.
  intros tag rc BT. unfold copy_line, DslZlib.nl.
  repeat first [exact BT| apply bytes_ok_sdecZ| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v:101, :111 *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:139-162, over sites/PendRep_r2.u8D_r2 (the 11-15 u8D body) *)
Definition upd_pr (d : DS) (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.
Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).
Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma u8D_prstep : forall d, prstep d (snd (u8D_r2 d)).
Proof.
  intros d. unfold u8D_r2. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.
Lemma prstep_mf : forall d d', prstep d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_dcopyO.v:119, over u8D_r2 *)
Lemma mf0_hput_shapeO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:172, :183, over sites/note_siteG_r2.vnote_d_r2 (the 11-15 vnote_d body) *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(** arm 12 from deflateCopy's call on (11-15 D17b/DP/Sp/P_dcopyO.v:85 c12_kO, the patched A12P.c12_kP restated) *)
#[local] Abbreviation KILLDP := (z_killD (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free) : Z -> option DslZlib.zobj -> Z -> MD PState bptr DslZlib.zt DslZlib.zobj unit).
Definition c12_kO (z : zstrm) (ds : deflate_state) (hn : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) ;;
  let '(od, rc) := r in
  znote ps_so set_so_ps (copy_line (s"def_copy rc=") rc) ;;;
  match od with
  | Some dd => if rc =? Z_OK
               then (_ <- DslPrimD.dsl_hput DslZlib.Lz KILLDP K_DEF (Some (ZO_def z dd)) hn ;; ret DSL_OK)
               else ret DSL_LIBERR
  | None => ret DSL_LIBERR
  end.

(** 11-15 D17b/DP/Sp/P_dcopyO.v:96 *)
Lemma op_def_copy_unfoldO : ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps =
  (w <- want_def_mP_r2 ;;
   match w with
   | None => ret DSL_SKIP
   | Some (slot, hn, z, st) =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then ret DSL_SKIP else c12_kO z st hn
   end).
Proof. reflexivity. Qed.

(** the arm's window at / above SPF: V and the hn word at SPF + P_S_OFF (11-15 P_dcopyO.v:124 W12, there through
    A_wantdefO_stmt.hnWinO with hn passed) *)
Definition W12 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 8).

Section Arm12.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** LAWS of the free representation (     Tr2/ArmStmtP.arm_machP field shapes), replacing the 11-15 laws of the concrete
      librepP (P_dcopyO.v:138-146: srep_def_frame, srep_inf_frame, trep_frame, trep_fp, trep_arena) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** the sites (R3) *)
  Hypothesis TW : towrite_stmt.                                         (* P_dcopyO.v:152 *)
  Hypothesis MALLOC : rmalloc_stmt.                                     (* P_dcopyO.v:203 *)
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.                    (* P_zinlO.v:95, used at P_dcopyO.v:273 *)
  Hypothesis zinl_grantO_r2 : zinl_grantO_r2_stmt librep hp.           (* P_zinlO.v:222, used at P_dcopyO.v:291 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                        (* A_noteGO.v:74, used at P_dcopyO.v:607, 663 *)
  Hypothesis HPUT : hput_siteL_stmt_r2 librep hp.                       (* P_dcopyO.v:155 (A_hputLP.v:101) *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp. (* P_infO_lib.acct_from_tailK + P_tails.tail_generic,
                                                                            P_dcopyO.v:207, 340-343 *)
  Hypothesis WD : want_def_site_stmtO_r2_stmt librep hp.               (* P_dcopyO.v:154 (A_wantdefO_stmt.v:142) *)
  Hypothesis dcopy_call_site_r2 : dcopy_call_site_r2_stmt librep hp.   (* P_dcopyO.v:153 ZD_COPY (ZdStmt2DP.v:370) with the
                                                                          LibRepP steps around it, P_dcopyO.v:440-606, 654-660 (R7,    ) *)
  Hypothesis Z12 : zstepD 12%N = ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps.   (* P_dcopyO.v:156 *)
  Hypothesis BK12 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.    (*     (11-15 ArmBudP.v:68-99) *)
  Hypothesis BKK12 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.            

  (** the opened relation gives the cell record's well-formedness (11-15 PA_lib.u8_pre_ofA's first conjunct, from
      Tr2/Pf/P_fr_lib.vm_rel_wf) *)
  Lemma wfc_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F -> VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_hi as AH.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & _ & R3 & R4 & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
    unfold zlength in *.
    eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF).
    all: try (unfold zlength in *; lia).
    - eapply (arena_head_range st (ac_lb F ++ LA ++ LBL) m (mv_arena c) (d_arena d) LA CH HP).
      intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
    - exact (proj1 (VAT_lengths m _ c V)).
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** EVERY EXIT: at the accounting tail with s11 = rcv (11-15 P_dcopyO.v:310 dcopy_exit), through acct_post_generic_r2 *)
  (* ------------------------------------------------------------------- *)
  Lemma dcopy_exit : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (wn : word)
      (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    pscratch F m -> presP F (W12 F) m mn -> rw_cells psegs mn (ac_sp F + P_S_OFF) [C8 wn] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 12%N d m (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N 12%N) rcv dn) stn)
      (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 12) (wz rcv) t3 t4 t5 t6)
          FRn (wz P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn PSCR PRn HNn FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct PSCR as ((scr & SB0) & (hb & SBH) & (hl & SBL) & (loc & SBC)).
    unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
    assert (NWs : forall a, ac_sp F <= a < ac_sp F + 280 -> ~ W12 F a).
    { intros a Ha [X|X]; unfold winVP, P_V_OFF, P_S_OFF in X; lia. }
    assert (SB0n : rw_cells psegs mn (ac_sp F) [CB 80 scr]).
    { eapply (rw_cells_presP_keepO F (W12 F) m mn); [exact SB0| exact PRn| lia| cbn; lia|]. cbn. intros a Ha. apply NWs. lia. }
    assert (SBHn : rw_cells psegs mn (ac_sp F + 264) [CB 8 hb]).
    { eapply (rw_cells_presP_keepO F (W12 F) m mn); [exact SBH| exact PRn| lia| cbn; lia|]. cbn. intros a Ha. apply NWs. lia. }
    assert (SBCn : rw_cells psegs mn (ac_sp F + 1168) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F (W12 F) m mn); [exact SBC| exact PRn| lia| cbn; lia|].
      cbn. intros a Ha [X|X]; unfold winVP, P_V_OFF, P_S_OFF in X; lia. }
    (* the line band: its first word is the hn word (given at mn), the other 232 bytes ride across *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SBL ltac:(reflexivity)) as SLs.
    cbn [mk_CB_cells app] in SLs.
    lazymatch type of SLs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SLs; set (h2 := b) in SLs end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SLs) as [_ SL2]. cbn [cells_size csize Nat.add] in SL2. change (Z.of_nat 8) with 8 in SL2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SL2 by lia.
    assert (SL2n : rw_cells psegs mn (ac_sp F + 288) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (W12 F) m mn); [exact SL2| exact PRn| lia| cbn; lia|].
      cbn. intros a Ha [X|X]; unfold winVP, P_V_OFF, P_S_OFF in X; lia. }
    assert (HLn : exists hl', rw_cells psegs mn (ac_sp F + 280) [CB 240 hl']).
    { assert (X : rw_cells psegs mn (ac_sp F + 280) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia. exact SL2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PSCRn : pscratch F mn).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact SB0n|]. split; [exists hb; exact SBHn|].
      split; [exact HLn| exists loc; exact SBCn]. }
    assert (PRAn : presP F (winArmP F) m mn).
    { eapply presP_weakenO; [| exact PRn]. intros a [X|X]; unfold winArmP, winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; lia. }
    unfold P_ACCT. change (addr! (AddrP.f_target_run + 0x3acc)) with P_TAIL_GENERIC.
    change (wz 12) with (wz (Z.of_N 12%N)).
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 12%N d dn m mn stn cn rcv).
    unfold acct_pre.
    split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
    split; [cbn; lia|]. split; [exact MCn|]. split; [exact PSCRn|]. split; [exact PRAn|]. split; [exact DIn|].
    split; [exact AFn| exact FRMn].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** THE INLINED dsl_zalloc COPY OF ARM 12 AS ONE SITE (11-15 P_dcopyO.v:158-222 zinl12_post / zinl12_site_stmt /
      zinl12_site): from the return of want_def (a0 = the source stream pv, not NULL) through [li s11,2], the NULL test,
      [mv s0,a0] and the copy's instructions (target_run+0x7e0 .. +0x84c) to EITHER the accounting tail with s11 = 2 OR
      deflateCopy's entry; the arm's own stitch of dc12_s1 / dc12_s2 around zinl_mallocO_r2 / zinl_grantO_r2 *)
  (* ------------------------------------------------------------------- *)
  Definition zinl12_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (pv : Z)
      (x1 x19 x20 x21 x22 x23 x24 x25 x26 : word) : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word),
      frm0 fc'
      /\ match r with
         | (false, d') =>
             zsite_common F st st' d LA LBL (ac_sp F) m m' errv'
             /\ (exists y9 y10 y11 y18 : word,
                ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz pv) y9 y10 y11 a2 a3 a4 a5 a6 a7
                              y18 x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) t3 t4 t5 t6) FR' (wz P_ACCT) fc' None m' (seg_rom psegs))
             /\ d' = d /\ VAT psegs m' (ac_sp F + P_V_OFF) c /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA
             /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             ms' = MS (mkR (wz P_DC_RET_COPY) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz pv) (wz (A + 16)) (wz (A + 16)) (wz pv) a2 a3 a4 a5 a6 a7
                           (wz 128) x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) t3 t4 t5 t6) FR' (wz AddrP.f_deflateCopy) fc' None m' (seg_rom psegs)
             /\ d' = zgrant d p (16 + 112)
             /\ zinl_grantP librep hp F d st c LA LBL m (ac_sp F) 112 st' m' errv' p A
         end.

  Definition zinl12_site_stmt : Prop :=
    forall F (d : DS) st m c LA LBL errv (pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    dinv d -> 0 < pv < 2^64 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream d) st
      (zinl12_post F d st c LA LBL m pv x1 x19 x20 x21 x22 x23 x24 x25 x26)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DC_RET_WD) fc None m (seg_rom psegs)).

  Lemma zinl12_site : zinl12_site_stmt.
  Proof.
    unfold zinl12_site_stmt.
    intros F d st m c LA LBL errv pv FR fc x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PVP FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (wfc_ofA F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as WFC.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof (vw_live _ WF) as RLV.
    pose proof BAND as (af & rp & PC).
    change SIZEOF_z_stream with (Z.to_N 112).
    unfold wz.
    apply implM_prefix'.
    eapply (dc12_s1 _ (ac_sp F) pv af rp (ac_k F) c m FR fc); [lia| lia| lia| unfold P_V_OFF in V; exact V| exact WFC| exact PC| lia| | |].
    - intros X. exfalso. lia.
    - (* ---- the live cap refuses: the model's step returns false; the machine is at the accounting tail ---- *)
      intros y10 y11 y12 _ C. apply evt_done.
      eapply (zinl_refusedO d st 112); [lia| lia| lia|].
      apply evt_done. unfold zinl12_post.
      exists x5, x6, x7, y12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m, errv.
      split; [exact FRM|]. cbv iota. split.
      { unfold zsite_common. split; [exact MEMI|]. split; [exact ST|]. split; [exact ERR|]. split; [exact AUX|]. split; [reflexivity|].
        split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|]. split; [exact UP|]. split; [exact UR|].
        split; [intros A0 cs H0 _ _; exact H0|].
        split; [intros a _ _; split; [reflexivity| intros X; exact X]|].
        unfold rpres. intros a _ _ _. split; [reflexivity| intros X; exact X]. }
      split; [exists x9, y10, y11, x18; reflexivity|].
      split; [reflexivity|]. split; [exact V|]. split; [exact CH|]. split; [exact SCR|]. split; [exact HP| exact LR].
    - (* ---- the cap passes: the call (zinl_mallocO_r2), then memset and the link (dc12_s2), then the grant (zinl_grantO_r2) ---- *)
      intros y11 y12 _ C. apply evt_done.
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 112 d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_DC_RET_MALLOC) by (unfold P_DC_RET_MALLOC; cbn; lia).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (dc12_s2 _ (ac_sp F) pv A c junk m2 FR fc); [lia| lia| lia| lia| unfold P_V_OFF in V2; exact V2| exact WFC| exact MI2| | |].
      + intros _. split; [exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z12 z13 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' MU' WM' MI'. apply evt_done.
        assert (GP : zinl_grantP librep hp F d st c LA LBL m (ac_sp F) 112 st' m' errv2 p A).
        { eapply (zinl_grantO_r2 LR_FRAME LR_ARENA F d st st' m m2 m' c LA LBL errv errv2 (ac_sp F) 112 p A);
            first [exact AOK| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact MU'| exact WM'| exact MI'| exact BLK'| exact V'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        unfold zinl12_post.
        exists y5, y6, y7, z12, z13, z14, z15, z16, z17, y28, y29, y30, y31, FR, fc, m', errv2.
        split; [exact FRM|]. cbv iota.
        exists p, A. split; [reflexivity|]. split; [reflexivity| exact GP].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** THE ARM (11-15 P_dcopyO.v:346 dcopy_O, carried to r2): arm_stmtP 12; the budget lift is below (   ) *)
  (* ------------------------------------------------------------------- *)
  Theorem dcopy_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 12%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    (* the hn cell SPF + 280 = the first word of the line band *)
    pose proof PSCR as (_ & _ & (hl & SBL) & _). unfold P_S_OFF in SBL.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SBL ltac:(reflexivity)) as SLs.
    cbn [mk_CB_cells app] in SLs.
    lazymatch type of SLs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SLs; set (h2 := b) in SLs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h1 [CB 232 h2] SLs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 _].
    clear SHw SLs.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 12%N d) with (zstepD 12%N d).
    rewrite Z12, op_def_copy_unfoldO.
    unfold arm_regsP. rewrite <- P_DC_ENTRY_arm. unfold wz in *.
    (* ==== +0x7c4: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (dc12_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af & rp & BA1 & BA2). exists af, rp. unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF in *. split.
      - eapply rw_cells_transport; [exact BA1| exact MU1| exact WM1| rewrite const_cells_size; cbn; lia].
      - eapply rw_cells_transport; [exact BA2| exact MU1| exact WM1| cbn; lia]. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W12 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 280) (ac_sp F + 288)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. unfold P_S_OFF. lia. }
    destruct MC1 as (c1 & LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                     & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_def ==== *)
    eapply implMD_bind.
    { pose proof WD as WDs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF, P_WANT_DEF_r2, wz in WDs.
      eapply (WDs F d st m1 c1 LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_DC_RET_WD) by (unfold P_DC_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (wfc_ofA F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as WFC2.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (W12 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_weakenO; [| exact PR2].
      intros a [X|[_ X]]; [left; exact X| right; unfold P_S_OFF; lia]. }
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 6); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV2 & _).
    pose proof (vw_live _ WF2) as RLV2.
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: SKIP (+0x7d8 -> the accounting tail with s11 = 2) ===== *)
      subst pv.
      pose proof BAND2 as (af2 & rp2 & PC2').
      apply implM_prefix'.
      eapply (dc12_s1 _ (ac_sp F) 0 af2 rp2 (ac_k F) c2 m2 FR2 fc2);
        [lia| lia| lia| unfold P_V_OFF in V2; exact V2| exact WFC2| exact PC2'| lia| | |].
      - intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (dcopy_exit F d d2 m m2 st2 c2 DSL_SKIP w2);
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact PSCR| exact PR02| exact HN2| exact FRM2].
      - intros y10 y11 y12 X. exfalso. apply X. reflexivity.
      - intros y11 y12 X. exfalso. apply X. reflexivity. }
    (* ===== the source stream at pv: the inlined dsl_zalloc(V, 112) (zinl12_site) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    eapply implMD_bind.
    { eapply (zinl12_site F d2 st2 m2 c2 LA2 LBL2 errv2 pv FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact BAND2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact DI2| exact PVP| exact FRM2 ]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & FR4 & fc4 & m4 & errv4 & FRM4 & CASE).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; the site left the machine at the accounting tail ======== *)
      destruct CASE as (ZC & (y9 & y10 & y11 & y18 & ->) & Edz & V4 & CH4 & SCR4 & HP4 & LR4). subst dz. cbn [negb].
      pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
      assert (PR04 : presP F (W12 F) m m4).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a H. left. exact H. }
      assert (BAND4 : PCONSTS_any F m4).
      { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|].
        intros a Ha X. unfold winVP, P_V_OFF, P_BAND_OFF, P_PRIME_OFF in *. lia. }
      assert (HN4 : rw_cells psegs m4 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
      { unfold P_S_OFF. apply (FRK4 _ _ HN2); [lia| cbn; unfold P_V_OFF; lia]. }
      assert (MC4 : MemInvPc librep hp F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (dcopy_exit F d d2 m m4 st4 c2 DSL_SKIP (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact PSCR| exact PR04| exact HN4| exact FRM4]. }
    (* ======== granted: the fresh zeroed 128-byte block (p, A) heads the arena; the machine is at deflateCopy's entry ======== *)
    destruct CASE as (p & A & -> & Edz & GP). subst dz. cbn [negb].
    pose proof GP as (ZC & BR' & LV' & VG & RELG & WFG & CHG & SCRG & HPG & LRG & QCG).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    assert (PR04 : presP F (W12 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a H. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|].
      intros a Ha X. unfold winVP, P_V_OFF, P_BAND_OFF, P_PRIME_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
    { unfold P_S_OFF. apply (FRK4 _ _ HN2); [lia| cbn; unfold P_V_OFF; lia]. }
    set (cg := zgrow_c c2 A (16 + 112)) in *.
    set (dg := zgrant d2 p (16 + 112)) in *.
    assert (DIg : dinv dg) by (subst dg; apply zgrant_dinv; [exact DI2| clear; lia| exact LV']).
    assert (MFg : mf 6 d dg).
    { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF2| subst dg; apply zgrant_mf0O; exact PC2| clear; lia| clear; lia]. }
    assert (PCg : d_pc dg <= d_fe dg) by (pose proof (mf_pc _ _ _ MFg); pose proof (mf_fe _ _ _ MFg); lia).
    (* ==== the copy call (dcopy_call_site_r2), sp = SPF, ra = target_run+0x850 ==== *)
    unfold c12_kO.
    eapply implMD_bind.
    { pose proof dcopy_call_site_r2 as DCs. unfold dcopy_call_site_r2_stmt, P_DEFLATECOPY in DCs.
      eapply (DCs F d2 st2 st4 m2 m4 c2 LA2 LBL2 errv4 p A pv hnv slot z ds);
        [ exact AOK| exact GP| exact BAND4| exact IB12| exact IB22| exact IB32| exact DI2| exact PC2
        | (pose proof (mf_alloc_n _ _ _ MF2); unfold ZD_TICKS; lia)| exact SLT| exact NTH| exact PWSL| exact PVP| exact HNR
        | (unfold wz; rewrite unsigned_lit by (unfold P_DC_RET_COPY; cbn; lia); unfold P_DC_RET_COPY; vm_compute; reflexivity)
        | exact FRM4 ]. }
    cbv beta. intros [od rcv] d1 st1 ms1 PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m5
                    & -> & FRM5 & RCR & DI1 & MF1 & PR45 & FRK5 & OD).
    unfold wz in *.
    rewrite (ret_pc_even P_DC_RET_COPY) by (unfold P_DC_RET_COPY; cbn; lia).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
    { unfold P_S_OFF in *. apply (FRK5 _ _ HN4); [lia| cbn; unfold P_V_OFF; lia]. }
    assert (PR05 : presP F (W12 F) m m5).
    { eapply presP_trans; [exact PR04|]. eapply presP_weakenO; [| exact PR45]. intros a H. left. exact H. }
    assert (MF01 : mf 11 d d1).
    { replace 11 with (6 + ZD_TICKS) by reflexivity. eapply mf_trans; [exact MFg| exact MF1| clear; lia| unfold ZD_TICKS; clear; lia]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF01); lia).
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ MF01); pose proof (mf_fe _ _ _ MF01); lia).
    assert (TAGL : zlength (s"def_copy rc=") <= 200) by (vm_compute; discriminate).
    assert (TAGB : Forall (fun ch => 0 <= ch < 256) (s"def_copy rc=")) by (apply bytes_ok_s).
    pose proof (copy_line_lenO (s"def_copy rc=") rcv TAGL) as LL1. pose proof (copy_line_bytesO (s"def_copy rc=") rcv TAGB) as LB1.
    set (l1 := copy_line (s"def_copy rc=") rcv) in *.
    assert (MFn : forall (dn : DS), mf 1 d1 dn -> mf 12 d dn).
    { intros dn M. replace 12 with (11 + 1) by reflexivity. eapply mf_trans; [exact MF01| exact M| clear; lia| clear; lia]. }
    (* ==== +0x850: rc into s0 ; the note's arguments ==== *)
    apply implM_prefix'. eapply (dc12_s3 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR1 fc1); [lia| lia|]. apply evt_done.
    cbv beta iota.
    destruct od as [dd|].
    + (* ======== Z_OK: the copy is pending (   ), the note, then filed ======== *)
      destruct OD as (RC0 & P & nb & PL & MP5).
      eapply implMD_bind.
      { pose proof (note_siteG_r2 P hp (pl_frame _ _ _ _ _ _ _ _ PL) (pl_vm _ _ _ _ _ _ _ _ PL) TW) as NS.
        unfold note_siteG_r2_body, P_V_OFF, P_DSL_NOTE_r2 in NS.
        eapply (NS F (ac_sp F) d1 st1 m5 cg ZF_def_copy_rc l1 [PA_i rcv] AddrP.a_target_run_15 [] []);
          [ exact AOK | exact MP5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_def_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MP6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 12 d (vnote_d_r2 true l1 d1)) by (apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_DC_RET_NOTE) by (unfold P_DC_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
      (* ==== rc = 0: a3 := hn ; a0 := V ; a1 := 3 ; the put piece ; dsl_hput(V, K_DEF, the copy, n) ==== *)
      subst rcv. change (Z_OK =? Z_OK) with true. cbv iota.
      apply implM_prefix'.
      eapply (dc12_s4 _ (ac_sp F) Z_OK (Z_to_bv 64 hnv) m6 FR6 fc6);
        [lia| lia| unfold Z_OK; lia| unfold P_S_OFF in HN6; exact HN6| intros X; exfalso; apply X; reflexivity| intros _].
      eapply cpput_s0. apply evt_done.
      eapply implMD_bind.
      { pose proof HPUT as HPs. unfold hput_siteL_stmt_r2, P_V_OFF, P_DSL_HPUT_r2 in HPs.
        eapply (HPs P F (vnote_d_r2 true l1 d1) st6 m6 _ K_DEF (ZO_def z dd) (A + 16) hnv nb (ac_sp F) []);
          [ exact PL| exact AOK| exact MP6| exact DI6| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
          | left; split; [reflexivity| exists z, dd; reflexivity]| exact HNR
          | rewrite unsigned_lit by (unfold P_CP_RET_HPUT; cbn; lia); unfold P_CP_RET_HPUT; vm_compute; reflexivity
          | exact FRM6 ]. }
      cbv beta. intros slot7 d7 st7 ms7 PO7. unfold hputL_post_r2 in PO7.
      destruct PO7 as (ra7 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & dk & c7' & -> & FRM7 & MC7 & FRc7 & PR67
                       & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      assert (MF7 : mf 12 d d7).
      { rewrite Ed7. replace 12 with (12 + 0) by lia. eapply mf_trans; [exact MF06| eapply mf0_hput_shapeO; [exact KF7|]| lia| lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
      assert (HN7 : rw_cells psegs m7 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact HN6| exact PR67| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
      assert (PR07 : presP F (W12 F) m m7).
      { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [intros a H; left; exact H|]. eapply presP_trans; [exact PR56| exact PR67]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      rewrite (ret_pc_even P_CP_RET_HPUT) by (unfold P_CP_RET_HPUT; cbn; lia).
      eapply cpput_s1.
      eapply (dcopy_exit F d d7 m m7 st7 c7' DSL_OK (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; lia| exact MC7| exact DI7
        | eapply (mf_arm_frame 12); [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact PSCR| exact PR07| exact HN7| exact FRM7].
    + (* ======== the copy failed: no grant; the note; DSL_LIBERR through +0x1730 ======== *)
      destruct OD as (RCN & MC5).
      eapply implMD_bind.
      { pose proof (note_siteG_r2 librep hp LR_FRAME LR_VM TW) as NS.
        unfold note_siteG_r2_body, P_V_OFF, P_DSL_NOTE_r2 in NS.
        eapply (NS F (ac_sp F) d1 st1 m5 cg ZF_def_copy_rc l1 [PA_i rcv] AddrP.a_target_run_15 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_def_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 12 d (vnote_d_r2 true l1 d1)) by (apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_DC_RET_NOTE) by (unfold P_DC_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
      assert (PR06 : presP F (W12 F) m m6).
      { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [intros a H; left; exact H| exact PR56]. }
      cbv beta iota.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (dc12_s4 _ (ac_sp F) rcv (Z_to_bv 64 hnv) m6 FR6 fc6);
        [lia| lia| exact RCR| unfold P_S_OFF in HN6; exact HN6| intros _| intros X; exfalso; apply RCN; rewrite X; reflexivity].
      eapply cpfail_s.
      eapply (dcopy_exit F d (vnote_d_r2 true l1 d1) m m6 st6 _ DSL_LIBERR (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; lia| exact MC6| exact DI6
        | eapply (mf_arm_frame 12); [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact PSCR| exact PR06| exact HN6| exact FRM6].
  Qed.

  (** THE SEGMENT: the budget lift of the core (   ,                          ) *)
  Theorem P_A12_proof : P_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A12_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 12%N); [| exact BK12| exact BKK12].
    apply arm_stmtPx_of. exact dcopy_core.
  Qed.
End Arm12.

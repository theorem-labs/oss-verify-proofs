(*                           SITE acct_tailK_r2, UBSan (DU) twin (        R3,    ; row P_H1_ACCT), from 11-15
   D17b/DP/Sp/P_tails.v l.27-176 and D17b/DP/Sp/P_infO_lib.v l.185-261 (the plain 11-15 texts: in the r2 UBSan pin dsl_step is
   INLINED in target_run, so the UBSan tail has the plain shape,         UBSan section), carried to the r2 UBSan pin (api r2
           ,             api-driver.ubsan; vocabulary             {PSpFrame, ArmStmtP}). Same names and shapes as the plain twin
                                 (md5         ); only the UBSan code differs. Tree path: D17b/DU/Tr2/Sites/acct_tailK_r2.v.
   Proofs (      ): D17b/DU/Tr2/Sp/P_tails.v, D17b/DU/Tr2/Sp/P_infO_lib.v.
   USE: Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
        Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.   (in a Section with Context {rc : runConstT})
   r2 UBSan code (symbol + offset):
   - the accounting tail target_run+0x2944 .. +0x299c (exit P_ARM_EXIT = +0x29a0, [li s10,16]): op in s5 (x21), rc in s10 (x26)
     (the UBSan loop register file: plregs fixes s3 s4 s6 s7 s8 s9 s11, s5 and s10 free); the digest is folded in a1, the prime is
     LOADED from SPF+256 (band B's last word, prime_cell); clobbers a0, a1, a2. V = SPF+504: digest @V+160, last_rc @V+116,
     n_ok @V+88, n_liberr @V+96, n_skip @V+104, saw_liberr @V+112.
     Counter blocks (reached only from the tail's own branches): +0x2970 (rc 0), +0x2980 (rc 1), +0x2994 (rc 2).
   - the register reload block in front of it (the UBSan analogue of 11-15 og_t3788): +0x2928 ld s8,136(sp) (statics, band A);
     +0x292c li s11,1; +0x2930 add s6,sp,696; +0x2934 li s7,255; +0x2938 li s4,8; +0x293c ld s3,224(sp) (basis, band B);
     +0x2940 ld s5,144(sp) (the op spill word SPF+144); then +0x2944. Four entries are jump targets: og_t3788 (+0x2928),
     og_t292c (+0x292c), og_t2930 (+0x2930), og_t2934 (+0x2934).
   - The r2 UBSan pin has no rc-specialised tails (no analogue of plain tail_rc0/1/2, og_t26c0): no statements for them here.
   - acct_from_tailK: over the FREE librep / hp, the lr_frame and lr_vm law shapes as premises, as the plain twin. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** ** r2 UBSan entry points (symbol + offset) *)
Definition P_TAIL_GENERIC : Z := (addr! (AddrU.f_target_run + 0x2944)).   (** = PSpFrame.P_ACCT *)
Definition P_CNT_OK : Z := (addr! (AddrU.f_target_run + 0x2970)).
Definition P_CNT_LIBERR : Z := (addr! (AddrU.f_target_run + 0x2980)).
Definition P_CNT_SKIP : Z := (addr! (AddrU.f_target_run + 0x2994)).
Definition P_T3788 : Z := (addr! (AddrU.f_target_run + 0x2928)).    (** ld s8,136; li s11,1; add s6,sp,696; li s7,255; li s4,8; ld s3,224; ld s5,144 *)
Definition P_T292C : Z := (addr! (AddrU.f_target_run + 0x292c)).    (** from li s11,1 *)
Definition P_T2930 : Z := (addr! (AddrU.f_target_run + 0x2930)).    (** from add s6,sp,696 *)
Definition P_T2934 : Z := (addr! (AddrU.f_target_run + 0x2934)).    (** from li s7,255 *)
(** the arms' op spill word (pscratch's third band [SPF+144, SPF+152)) and the prime's word (band B, last word) *)
Definition P_OP_SPILL : Z := 144.
Definition P_PRIME_OFF : Z := P_BANDB_OFF + 104.

(** the V bytes a tail may write: n_ok .. last_rc ([V+88, V+120)) and digest ([V+160, V+168)) *)
Definition tail_fp (SPF : Z) : list (Z * Z) :=
  [(SPF + P_V_OFF + 88, SPF + P_V_OFF + 120); (SPF + P_V_OFF + 160, SPF + P_V_OFF + 168)].

(** the common continuation: at P_ARM_EXIT with V accounted, the loop registers in place (plregs), a0 / a1 / a2 clobbered *)
Definition tailK (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (op rc : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) : Prop :=
  forall (m' : word -> option byte) (y10 y11 y12 : word),
    VAT psegs m' (SPF + P_V_OFF) (acct_vmc v op rc) -> munch (tail_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs)).

(** the FNV prime cell of the r2 UBSan frame (band B's last word, SPF+256) *)
Definition prime_cell (m : word -> option byte) (SPF : Z) : Prop :=
  rw_cells psegs m (SPF + P_PRIME_OFF) [C8 (Z_to_bv 64 P_FNV_PRIME)].

(** *** the three counter blocks, entered with digest and last_rc already stored ([set_digest_rc]) *)
Definition cnt_ok_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 0) 0) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_OK) fc None m (seg_rom psegs)).

(** the UBSan liberr block stores saw_liberr from a0, which the generic tail set to 1 ([li a0,1] at +0x294c) *)
Definition cnt_liberr_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 1) 1) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 1 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_LIBERR) fc None m (seg_rom psegs)).

Definition cnt_skip_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 2 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_SKIP) fc None m (seg_rom psegs)).

(** *** tail_generic +0x2944: the full fold from V.digest with s5 = op and s10 = rc, then the 3-way branch to the counters *)
Definition tail_generic_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op rc : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    0 <= op < 256 -> 0 <= rc <= 2 -> VAT psegs m (SPF + P_V_OFF) v -> prime_cell m SPF -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op rc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) (Z_to_bv 64 rc)
          x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) (Z_to_bv 64 rc)
                            x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)).

(** *** og_t3788 (UBSan +0x2928): s8 from band A, s11 = 1, s6 = SPF+696, s7 = 255, s4 = 8, s3 = basis from band B, s5 = the op
    word SPF+144, then P_TAIL_GENERIC *)
Definition og_t3788_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3788) fc None m (seg_rom psegs)).

(** entry +0x292c (s8 in place) *)
Definition og_t292c_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T292C) fc None m (seg_rom psegs)).

(** entry +0x2930 (s8, s11 in place) *)
Definition og_t2930_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2930) fc None m (seg_rom psegs)).

(** entry +0x2934 (s6, s8, s11 in place) *)
Definition og_t2934_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) x22 (Z_to_bv 64 255)
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2934) fc None m (seg_rom psegs)).

(** *** acct_from_tailK: the arm's post from a tail's entry facts, over ANY arm k and the FREE librep / hp (as the plain twin) *)
Definition acct_from_tailK_r2_stmt {rc : runConstT} (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option zobj -> Z -> Prop) : Prop :=
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
  forall F (k : N) (d d4 : DS) (m0 m4 : word -> option byte) (st : PState) (c : vmc) (rcv : Z),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d4 st m4 c -> pscratch F m4 -> presP F (winArmP F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    vmc_wf c /\ VAT psegs m4 (ac_sp F + P_V_OFF) c /\ mem_inv psegs m4 /\ AddrU.img_hi <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^64
    /\ prime_cell m4 (ac_sp F)
    /\ forall (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
         frm0 fc ->
         tailK (arm_postP librep hp F k d m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N k) rcv d4) st)
               (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc m4 (Z.of_N k) rcv
               x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31.

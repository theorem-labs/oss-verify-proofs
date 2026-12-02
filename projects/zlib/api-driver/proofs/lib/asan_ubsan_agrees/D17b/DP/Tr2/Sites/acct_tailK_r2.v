(*                           SITE acct_tailK_r2 (RULING R3; row P_H1_ACCT, RULING R5), from 11-15 D17b/DP/Sp/P_tails.v
   l.27-176 (tail_fp, tailK, cnt_ok, cnt_skip, cnt_liberr, tail_rc0, tail_rc1, tail_rc2, tail_generic) and
   D17b/DP/Sp/P_infO_lib.v l.185-261 (og_t3788, og_t26c0, acct_from_tailK), carried to r2 (api r2         , PLAIN pin
              , vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP}). Tree path: D17b/DP/Tr2/Sites/acct_tailK_r2.v. Proofs (      ):
   D17b/DP/Tr2/Sp/P_tails.v and D17b/DP/Tr2/Sp/P_infO_lib.v (RULING      same module and lemma names).
   USE: as Section hypotheses named <name>_r2 : <name>_r2_stmt, e.g.
     Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
     Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.   (in a Section with Context {rc : runConstT})
   Compiled rc 0 in          over w2 (lps         ), 1.3 s. *)
(*
   r2 code (symbol + offset), what changed from 11-15:
   - the accounting tail target_run+0x3acc .. +0x3b28 (exit P_ARM_EXIT = +0x3b2c): op in s3, rc in s11 (as 11-15); the FNV prime
     is LOADED from SPF+272 (P_PRIME_OFF; 11-15: register s4), so the generic tail also clobbers a2 (x12) and needs the prime cell;
     V = SPF+520: digest @V+160, last_rc @V+116, n_ok @V+88, n_liberr @V+96, n_skip @V+104, saw_liberr @V+112.
     Counter entries (digest and last_rc already stored): +0x3af8 (rc 0), +0x3b08 (rc 2), +0x3b18 (rc 1).
   - plregs (Tr2/PSpFrame) fixes s4..s10 (s6 = cfg, s10 = cfg_len): s10 (x26) is no longer a binder; a2 (x12) is clobbered.
   - rc-specialised pieces: tail_rc0 +0x1f90 (a0 = final digest), tail_rc1 +0x2a6c (a0 = digest ^ op; prime from SPF+272),
     tail_rc2 +0x247c (a0 = digest ^ op; s4, s5, s8 re-set: s4 = SPF+712, s5 = 1, s8 = ld SPF+256).
   - og_t26c0 (11-15 +0x26c0) is r2 +0x2470: op from the spill word SPF+264 (P_HN_OFF; 11-15: SPF+288), then +0x247c.
   - og_t3788 (11-15 +0x3788) is r2 +0x3958: s10 = ld SPF+80, s6 = ld SPF+208, s8 = ld SPF+256, s5 = 1, s4 = SPF+712,
     s3 = ld SPF+264, then +0x3acc; r2 has two more entries into it: +0x3960 (s8 on) and +0x3964 (s5 on).
   - NEW r2 shared pieces with no 11-15 lemma: tail_rc0_s3 +0x1f70 (a0 = digest ^ s3, times prime^2 mod 2^64 as one constant,
     then +0x1f90) and tail_rc1_hn +0x2a60 (the return point of the note_msg call at +0x2a5c: op from SPF+264, then +0x2a6c).
   - acct_from_tailK: over the FREE librep / hp (        R1,    , R7), with the two laws its 11-15 proof used
     (P_arm_lib.acct_postL's LR_FRAME, LR_VM = the arm_machP fields lr_frame, lr_vm) as explicit premises; the conclusion adds the
     prime cell (the r2 tail reads it) to the 11-15 conjuncts. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** ** r2 entry points (symbol + offset) *)
Definition P_TAIL_GENERIC : Z := (addr! (AddrP.f_target_run + 0x3acc)).   (** = PSpFrame.P_ACCT *)
Definition P_CNT_OK : Z := (addr! (AddrP.f_target_run + 0x3af8)).
Definition P_CNT_SKIP : Z := (addr! (AddrP.f_target_run + 0x3b08)).
Definition P_CNT_LIBERR : Z := (addr! (AddrP.f_target_run + 0x3b18)).
Definition P_TAIL_RC0 : Z := (addr! (AddrP.f_target_run + 0x1f90)).      (** sw zero,636(sp); sd a0,680(sp); j +0x3af8 *)
Definition P_TAIL_RC0_S3 : Z := (addr! (AddrP.f_target_run + 0x1f70)).   (** NEW: ld a0,680(sp); xor a0,a0,s3; a1 = prime^2; mul; then +0x1f90 *)
Definition P_TAIL_RC1 : Z := (addr! (AddrP.f_target_run + 0x2a6c)).      (** li a1,1; ld a2,272(sp); mul; xor 1; mul; sw a1,636; sd a0,680; j +0x3b18 *)
Definition P_TAIL_RC1_HN : Z := (addr! (AddrP.f_target_run + 0x2a60)).   (** NEW: ld a0,680(sp); ld a1,264(sp); xor a0,a0,a1; then +0x2a6c *)
Definition P_TAIL_RC2 : Z := (addr! (AddrP.f_target_run + 0x247c)).      (** li a1,2; ld a2,272; mul; xor 2; mul; sw; sd; ld s8,256; li s5,1; add s4,sp,712; j +0x3b08 *)
Definition P_T26C0 : Z := (addr! (AddrP.f_target_run + 0x2470)).         (** ld a0,680(sp); ld a1,264(sp); xor a0,a0,a1; then +0x247c *)
Definition P_T3788 : Z := (addr! (AddrP.f_target_run + 0x3958)).         (** ld s10,80; ld s6,208; ld s8,256; li s5,1; add s4,sp,712; ld s3,264; j +0x3acc *)
Definition P_T3788B : Z := (addr! (AddrP.f_target_run + 0x3960)).        (** ld s8,256; li s5,1; add s4,sp,712; ld s3,264; j +0x3acc *)
Definition P_T3788C : Z := (addr! (AddrP.f_target_run + 0x3964)).        (** li s5,1; add s4,sp,712; ld s3,264; j +0x3acc *)

(** the V bytes a tail may write: n_ok .. last_rc ([V+88, V+120)) and digest ([V+160, V+168)) *)
Definition tail_fp (SPF : Z) : list (Z * Z) :=
  [(SPF + P_V_OFF + 88, SPF + P_V_OFF + 120); (SPF + P_V_OFF + 160, SPF + P_V_OFF + 168)].

(** the common continuation: at P_ARM_EXIT with V accounted, s4..s10 in place (plregs), a0 / a1 / a2 clobbered *)
Definition tailK (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (op rc : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) : Prop :=
  forall (m' : word -> option byte) (y10 y11 y12 : word),
    VAT psegs m' (SPF + P_V_OFF) (acct_vmc v op rc) -> munch (tail_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs)).

(** the FNV prime cell of the r2 frame (band B) *)
Definition prime_cell (m : word -> option byte) (SPF : Z) : Prop :=
  rw_cells psegs m (SPF + P_PRIME_OFF) [C8 (Z_to_bv 64 P_FNV_PRIME)].

(** *** the three counter blocks, entered with digest and last_rc already stored ([set_digest_rc]) *)
Definition cnt_ok_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 0) 0) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_OK) fc None m (seg_rom psegs)).

Definition cnt_skip_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 2 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_SKIP) fc None m (seg_rom psegs)).

Definition cnt_liberr_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 1) 1) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 1 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_LIBERR) fc None m (seg_rom psegs)).

(** *** tail_rc0 +0x1f90: [sw zero,last_rc; sd a0,digest; j +0x3af8] with a0 = the final digest *)
Definition tail_rc0_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    VAT psegs m (SPF + P_V_OFF) v -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (acct_digest (mv_digest v) op 0)) x11 x12 x13 x14 x15 x16 x17 x18 x19
                            x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_RC0) fc None m (seg_rom psegs)).

(** *** NEW r2: tail_rc0_s3 +0x1f70: the digest folded from V.digest with s3 = op and rc = 0, then tail_rc0 *)
Definition tail_rc0_s3_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    0 <= op < 256 -> VAT psegs m (SPF + P_V_OFF) v -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_RC0_S3) fc None m (seg_rom psegs)).

(** *** tail_rc1 +0x2a6c: [li a1,1; ld a2,prime; mul; xori 1; mul; sw a1,last_rc; sd a0,digest; j +0x3b18] with a0 = digest ^ op *)
Definition tail_rc1_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
    0 <= op < 256 -> VAT psegs m (SPF + P_V_OFF) v -> prime_cell m SPF -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op 1 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.lxor (mv_digest v) op)) x11 x12 x13 x14 x15 x16 x17 x18 x19
                            x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_RC1) fc None m (seg_rom psegs)).

(** *** tail_rc2 +0x247c: [li a1,2; ld a2,prime; mul; xori 2; mul; sw; sd; ld s8,256(sp); li s5,1; add s4,sp,712; j +0x3b08]
    with a0 = digest ^ op; s4 / s5 / s8 are RE-ESTABLISHED here (s8 from the constant band), so they are free at entry *)
Definition tail_rc2_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z) (k : pconst) (af rep : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x27 x28 x29 x30 x31 : word),
    0 <= op < 256 -> VAT psegs m (SPF + P_V_OFF) v -> PCONSTS m SPF k af rep -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op 2 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.lxor (mv_digest v) op)) x11 x12 x13 x14 x15 x16 x17 x18 x19
                         x20 x21 (Z_to_bv 64 cfg) (Z_to_bv 64 (SPF + P_VH_END)) x24 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 cfg_len)
                         x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_RC2) fc None m (seg_rom psegs)).

(** *** tail_generic +0x3acc: the full fold from V.digest with s3 = op and s11 = rc, then the 3-way branch to the counters *)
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

(** *** og_t3788 (r2 +0x3958): s10 / s6 / s8 again from the constant band, s5 = 1, s4 = SPF+712, s3 from the spill word
    SPF+264, then P_TAIL_GENERIC *)
Definition og_t3788_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg k)) x23 (Z_to_bv 64 PDSL_STATICS) x25
                   (Z_to_bv 64 (pk_cfg_len k)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3788) fc None m (seg_rom psegs)).

(** NEW r2 entry +0x3960 into the same block (s6, s10 not reloaded) *)
Definition og_t3788b_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3788B) fc None m (seg_rom psegs)).

(** NEW r2 entry +0x3964 into the same block (s6, s8, s10 not reloaded) *)
Definition og_t3788c_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3788C) fc None m (seg_rom psegs)).

(** *** og_t26c0 (r2 +0x2470): a0 = V.digest ^ op (op from the spill word SPF+264), a1 = op, then P_TAIL_RC2 *)
Definition og_t26c0_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + P_V_OFF) v -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.lxor (mv_digest v) op)) (Z_to_bv 64 op) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_RC2) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T26C0) fc None m (seg_rom psegs)).

(** *** NEW r2: tail_rc1_hn +0x2a60 (after note_msg): a0 = V.digest ^ op (op from SPF+264), a1 = op, then P_TAIL_RC1 *)
Definition tail_rc1_hn_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + P_V_OFF) v -> rw_cells psegs m (SP + P_HN_OFF) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.lxor (mv_digest v) op)) (Z_to_bv 64 op) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_RC1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_RC1_HN) fc None m (seg_rom psegs)).

(** *** acct_from_tailK: the arm's post from a tail's entry facts, over ANY arm k and the FREE librep / hp.  The two premises
    are the arm_machP fields lr_frame and lr_vm (Tr2/ArmStmtP), the laws 11-15 P_arm_lib.acct_postL took as LR_FRAME, LR_VM. *)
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
    vmc_wf c /\ VAT psegs m4 (ac_sp F + P_V_OFF) c /\ mem_inv psegs m4 /\ AddrP.img_hi <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^64
    /\ prime_cell m4 (ac_sp F)
    /\ forall (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
         frm0 fc ->
         tailK (arm_postP librep hp F k d m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N k) rcv d4) st)
               (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc m4 (Z.of_N k) rcv
               x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31.

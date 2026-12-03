(*                                 SITE acct_tailK_r2, the ASan+UBSan (AU) twin (        R3,    ,    ,     ; row AU_H1_ACCT,
                    ;            's word        /       ) of                                  (      , md5         ), carried to the
   r2 ASan+UBSan pin (api r2         ,             api-driver.asan-ubsan 82286177, lps         ) and the AU vocabulary
   D17b/DUAU/Tr2/{ArmStmtA, ASpFrame}. Tree path: D17b/DUAU/Tr2/Sites/acct_tailK_r2.v. Proof: sites/au/acct_tailK_r2_proof.v.
   USE (an AU arm row): Hypothesis tail_clamp_r2 : tail_clamp_r2_stmt. (or tail_rc2_r2 / tail_generic_r2, by the entry it jumps to)
   r2 AU code (symbol + offset;              au_a13/dis/target_run.dis):
   - entries: +0x35e4 [li a0,2 ; bltu s4,a0 -> +0x35f0] (the rc clamp; 23 jumps), +0x35ec [li s4,2] (5 jumps), +0x35f0 (the
     fold; the other jumps). The fold +0x35f0 .. +0x3610: [ld a0,160(s10) ; xor a1,a0,s6 ; li a0,1 ; ld a2,464(s1) ; mul ; xor s4 ;
     mul ; sw s4,116(s10) ; sd a1,160(s10)]: op in s6, rc in s4, the prime LOADED from slot s1+464 (ASpFrame.ta_fnvp).
   - the 3-way branch +0x3614 / +0x3618 [beq s4,a0 -> +0x3624 ; bnez s4 -> +0x3638] and the counter blocks, reached only from it:
     +0x361c (rc 0: ld a1,352(s1) = &V.n_ok ; j +0x363c), +0x3624 (rc 1: ld/add/sd V.n_liberr ; sw a0,112(s10) = saw_liberr := 1 ;
     j the join), +0x3638 (rc 2: ld a1,344(s1) = &V.n_skip), +0x363c (ld a0,0(a1) ; add 1 ; sd), then the join +0x3648
     (ArmStmtA.A_ARM_EXIT). Clobbers a0, a1, a2 (and s4 at the clamp).
   - V = V_A F = ac_fr F + 480 (ArmStmtA): n_ok @V+88, n_liberr @V+96, n_skip @V+104, saw_liberr @V+112, last_rc @V+116,
     digest @V+160, as the DU twin; the vmc record and its accounting update are the DU vocabulary's (PSpFrame.acct_vmc,
     set_digest_rc, acct_digest;                     qualified, no copy).
   - Premises: the arm's own (                  ,       ): actx_okA F, ac_s1 F = ac_sp F and ac_s1 F + 536 <= al_top (ac_L F)
     (ArmStmtA f41febea's two new arm premises: V's fake frame lies below ATOP < s1, so V and the slots are apart; the slot area
     is inside fpA's stack range), fpA F RNG, pslotsA F m; with VAT, vmc_wf, mem_inv as DU.
   - Differences against the DU twin, all forced by the AU code: the register file is ArmStmtA.arm_regsA (rc in s4, op in s6;
     DU: plregs, rc in s10, op in s5); the walk form is LibA/ExecF.evtF over the footprint RNG (DU: evt); the rc clamp +0x35e4 and
     the rc-2 entry +0x35ec are AU entries (DU has none); the reload block og_t* has no AU analogue (AU arms re-set s5 / s8
     themselves, e.g. +0x34ec), so no og_t statement here. acct_from_tailK's AU twin is not in this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.   (* qualified: acct_vmc, set_digest_rc, acct_digest *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation psegsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

(** ** r2 AU entry points (symbol + offset) *)
Definition A_TAIL_CLAMP : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35e4)).   (** li a0,2 ; bltu s4,a0 *)
Definition A_TAIL_RC2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35ec)).     (** li s4,2 *)
Definition A_TAIL_GENERIC : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35f0)). (** the fold *)
Definition A_CNT_OK : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x361c)).
Definition A_CNT_LIBERR : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3624)).
Definition A_CNT_SKIP : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3638)).

(** the V bytes a tail may write: n_ok .. last_rc ([V+88, V+120)) and digest ([V+160, V+168)) *)
Definition tail_fpA (F : actxA) : list (Z * Z) :=
  [(V_A F + 88, V_A F + 120); (V_A F + 160, V_A F + 168)].

Section TailA.
  Context {rcT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.   (* named rcT: rc is the return code below *)

(** the context every tail statement takes: the arm's own premises (                   /       ; ArmStmtA         's two new
    arm premises after actx_okA: s1 = sp, and the slot area [s1, s1+536) below the stack top, so fpA covers the slot loads) *)
Definition tail_ctxA (F : actxA) (RNG : footprint) (m : mem) : Prop :=
  actx_okA F /\ ac_s1 F = ac_sp F /\ ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
  /\ fpA F RNG /\ pslotsA F m.

(** the common continuation: at the join with V accounted, the loop file in place (arm_regsA, rc in s4, op in s6),
    a0 / a1 / a2 clobbered *)
Definition tailKA (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32)
    (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) : Prop :=
  forall (m' : mem) (y10 y11 y12 : word),
    VAT psegsA m' (V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_vmc v op rc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (tail_fpA F) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegsA m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m' ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_ARM_EXIT) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

(** "digest and last_rc already stored" *)
Local Notation SDR v op rc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.set_digest_rc v
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.acct_digest (mv_digest v) op rc) rc).

(** *** the three counter blocks, entered with digest and last_rc already stored *)
Definition cnt_ok_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 0 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 0) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_OK) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

(** the liberr block stores saw_liberr from a0, which the fold set to 1 ([li a0,1] at +0x35f8) *)
Definition cnt_liberr_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 1 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 1) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_LIBERR) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

Definition cnt_skip_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (m0 : mem),
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) (SDR v op 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (tail_fpA F) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegsA m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m0 op 2 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 2) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_CNT_SKIP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

(** *** tail_generic +0x35f0: the fold from V.digest with s6 = op and s4 = rc, then the 3-way branch to the counters *)
Definition tail_generic_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 -> 0 <= rc <= 2 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op rc ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_GENERIC) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

(** *** tail_rc2 +0x35ec: [li s4,2], then the fold with rc = 2 (s4 any word on entry) *)
Definition tail_rc2_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op 2 ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_RC2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).

(** *** tail_clamp +0x35e4: [li a0,2 ; bltu s4,a0 -> +0x35f0 ; li s4,2]: rc := min rc 2 (s4 = rc, any u64), then the fold *)
Definition tail_clamp_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (F : actxA) (RNG : footprint) (v : vmc) (FR : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : mem) (op rc : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    0 <= op < 256 -> 0 <= rc < 2 ^ 64 ->
    tail_ctxA F RNG m -> VAT psegsA m (V_A F) v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegsA m ->
    tailKA Q F RNG v FR fc m op (Z.min rc 2) ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 ->
    evtF psegsA RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rc) (wz op) s9 t3 t4 t5 t6)
                        FR (wz A_TAIL_CLAMP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegsA)).
End TailA.

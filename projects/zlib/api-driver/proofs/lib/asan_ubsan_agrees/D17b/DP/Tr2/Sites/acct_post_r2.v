(*                           SITE acct_post_r2 (RULING R3; row P_H1_ACCT), the arm-level corollaries of sites/acct_tailK_r2.v
   (asked by          ,          ,          ): each takes an arm from one of the r2 accounting-tail entries straight to its
   post [arm_postP librep hp F k d m0 gp tp (tt, account_fun (Z.of_N k) rcv d4) st], from the 11-15 acct_from_tailK premises
   (D17b/DP/Sp/P_infO_lib.v l.243-245) and the tail's own entry facts. 11-15 sources: acct_from_tailK + P_tails.tail_generic /
   cnt_* / og_t3788 / og_t26c0 / tail_rc*, composed as every 11-15 arm composed them (e.g. D17b/DP/Sp/P_getdict.v l.222-225).
   Tree path: D17b/DP/Tr2/Sites/acct_post_r2.v. Proofs (      ): D17b/DP/Tr2/Sp/P_infO_lib.v (same names without _stmt).
   USE (in a Section with Context {rc : runConstT}): Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
   Entries (symbol + offset):
     acct_post_generic  target_run+0x3acc  s3 = k, s11 = rcv, arm_regsP otherwise
     acct_post_cnt      target_run+0x3af8 / +0x3b18 / +0x3b08 (rcv = 0 / 1 / 2), V already holds digest and last_rc
     acct_post_rc0      target_run+0x1f70  s3 = k, rcv = 0
     acct_post_rc1hn    target_run+0x2a60  (return point of the note_msg call at +0x2a5c) op word at SPF+264 = k, rcv = 1
     acct_post_t26c0    target_run+0x2470  op word at SPF+264 = k, rcv = 2; s4, s5, s8 free (re-set at +0x2498..+0x24a0)
     acct_post_t3788    target_run+0x3958  op word at SPF+264 = k, s11 = rcv; s4, s5, s6, s8, s10 free (reloaded)
   r2 (      , md5 of r1         ): acct_post_t3788 lost its PK_CFG premise (now pactx_ok's 7th conjunct,            C1).
     acct_post_t3788b   target_run+0x3960  as t3788 with s6 = cfg and s10 = cfg_len in place; s4, s5, s8 free
     acct_post_t3788c   target_run+0x3964  as t3788 with s6, s8, s10 in place; s4, s5 free
   The law premises are the arm_machP fields lr_frame and lr_vm (Tr2/ArmStmtP), as in acct_from_tailK_r2_stmt. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MEM := (word -> option byte).

(** the counter block of an rc ([norm_rc] cases 0 / 1 / 2) *)
Definition P_CNT (rcv : Z) : Z := if rcv =? 0 then P_CNT_OK else if rcv =? 1 then P_CNT_LIBERR else P_CNT_SKIP.

Section AcctPost.
  Context {rc : runConstT}.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.

  (** the two law shapes (Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm) *)
  Definition lr_frame_law : Prop :=
    forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Definition lr_vm_law : Prop :=
    forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.

  (** the 11-15 acct_from_tailK premises at a tail entry, plus the op range and frm0 *)
  Definition acct_pre (F : actxP) (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z) (fc : bv 32) : Prop :=
    pactx_ok F /\ d_n_ok d < d_budget d /\ d_n_liberr d < d_budget d /\ d_n_skip d < d_budget d /\ 0 <= rcv <= 2
    /\ Z.of_N k < 256
    /\ MemInvPc librep hp F d4 st m4 c /\ pscratch F m4 /\ presP F (winArmP F) m0 m4 /\ dinv d4 /\ arm_frame d d4 /\ frm0 fc.

  (** the arm's post as the target of a tail entry *)
  Definition acct_goal (F : actxP) (k : N) (d d4 : DS) (m0 : MEM) (st : PState) (rcv : Z) : machine_state -> Prop :=
    arm_postP librep hp F k d m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N k) rcv d4) st.

  Definition acct_post_generic_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (Z.of_N k)) (wz rcv) t3 t4 t5 t6)
              FR (wz P_TAIL_GENERIC) fc None m4 (seg_rom psegs)).

  (** at a counter block: [m] is [m4] with V's digest and last_rc already stored (the bytes of [tail_fp] only) *)
  Definition acct_post_cnt_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 m : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      VAT psegs m (ac_sp F + P_V_OFF) (set_digest_rc c (acct_digest (mv_digest c) (Z.of_N k) rcv) rcv) ->
      munch (tail_fp (ac_sp F)) m4 m -> wmono psegs m4 m -> mem_inv psegs m ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6)
              FR (wz (P_CNT rcv)) fc None m (seg_rom psegs)).

  Definition acct_post_rc0_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c 0 fc ->
      evt psegs (acct_goal F k d d4 m0 st 0)
          (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (Z.of_N k)) s11 t3 t4 t5 t6)
              FR (wz P_TAIL_RC0_S3) fc None m4 (seg_rom psegs)).

  Definition acct_post_rc1hn_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c 1 fc ->
      rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st 1)
          (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6)
              FR (wz P_TAIL_RC1_HN) fc None m4 (seg_rom psegs)).

  Definition acct_post_t26c0_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c 2 fc ->
      rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st 2)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                   s4 s5 (wz (ac_cfg F)) (wz (ac_sp F + P_VH_END)) s8 (wz P_FNV_BASIS) (wz (pk_cfg_len (ac_k F))) s11 t3 t4 t5 t6)
              FR (wz P_T26C0) fc None m4 (seg_rom psegs)).

  (** +0x3958 reloads s6 from SPF+208 = pk_cfg (ac_k F); arm_postP wants s6 = ac_cfg F: pactx_ok's 7th conjunct (R6,
                         C1) links them *)
  Definition acct_post_t3788_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                   s4 s5 s6 (wz (ac_sp F + P_VH_END)) s8 (wz P_FNV_BASIS) s10 (wz rcv) t3 t4 t5 t6)
              FR (wz P_T3788) fc None m4 (seg_rom psegs)).

  Definition acct_post_t3788b_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                   s4 s5 (wz (ac_cfg F)) (wz (ac_sp F + P_VH_END)) s8 (wz P_FNV_BASIS) (wz (pk_cfg_len (ac_k F))) (wz rcv) t3 t4 t5 t6)
              FR (wz P_T3788B) fc None m4 (seg_rom psegs)).

  Definition acct_post_t3788c_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                   s4 s5 (wz (ac_cfg F)) (wz (ac_sp F + P_VH_END)) (wz PDSL_STATICS) (wz P_FNV_BASIS) (wz (pk_cfg_len (ac_k F))) (wz rcv)
                   t3 t4 t5 t6)
              FR (wz P_T3788C) fc None m4 (seg_rom psegs)).
End AcctPost.

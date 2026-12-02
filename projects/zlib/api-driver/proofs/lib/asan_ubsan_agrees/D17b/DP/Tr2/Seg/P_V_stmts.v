(*                        target_run VM-frame sub-segments P_V1..P_V6 (api r2          PLAIN, pin            , lps         ),
   FIXED STATEMENTS. The 11-15 shapes of D17b/DP/Sp/P_fr_vop.v (V_check_stmt, V_snap_stmt, vpost, chk_mid) over the r2
   vocabulary, with the r2 entry points (read off the r2 code: the VM sub-op table words, the      / allocs / unknown /
   fetch / check-dispatch / fail-tail labels). r2 changes: the entries; x26 (s10 = cfg_len) is a loop role, so it left the
   binders; V_snap_stmt's pre fixes NO a-register (two paths reach the       after a fetched sub 0, and the clamped
   fetch at pc >= frame_end, which sets nothing; the      code reads none of them).
   Who proves what (       ): P_V2_SUB0 = V_check_stmt 1 (digest); P_V3_SUB23 = V_check_stmt 3 (last) and 4 (live);
   P_V4_SUB14 = V_check_stmt 2 (count) and 5 (slot); P_V5_SUB5 = V_check_stmt 6 (obj); P_V6_SUB6 = V_check_stmt 7 (alloc);
   P_V1_HEAD = V_snap_stmt; P_S06_VOP = frag_VOP_stmtP from these (the head walk: short frame, fetch, allocs, unknown
   sub, check dispatch, inside that proof, as 11-15's frag_VOP_proof with Hypotheses HCHK / HSNAP).
   Prove each in its own *_proof.v; never edit this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** The r2 VM-frame labels (target_run + offset) *)
Definition P_V_SNAP : Z := (addr! (AddrP.f_target_run + 0x4cc)).     Definition P_V_ALLOCS : Z := (addr! (AddrP.f_target_run + 0x5c4)).
Definition P_V_UNKNOWN : Z := (addr! (AddrP.f_target_run + 0x1eec)).
Definition P_V_DIGEST : Z := (addr! (AddrP.f_target_run + 0x61c)).   Definition P_V_COUNT : Z := (addr! (AddrP.f_target_run + 0x1ef8)).
Definition P_V_LAST : Z := (addr! (AddrP.f_target_run + 0x1ec8)).    Definition P_V_LIVE : Z := (addr! (AddrP.f_target_run + 0x1ed8)).
Definition P_V_SLOT : Z := (addr! (AddrP.f_target_run + 0x1eb4)).    Definition P_V_OBJ : Z := (addr! (AddrP.f_target_run + 0x1f10)).
Definition P_V_ALLOC : Z := (addr! (AddrP.f_target_run + 0x1f28)).
(** the check arm of sub 1..7 (the VM sub-op table word sub - 1) *)
Definition P_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then P_V_DIGEST else if sub =? 2 then P_V_COUNT else if sub =? 3 then P_V_LAST else if sub =? 4 then P_V_LIVE
  else if sub =? 5 then P_V_SLOT else if sub =? 6 then P_V_OBJ else P_V_ALLOC.
Definition P_V_FETCH : Z := (addr! (AddrP.f_target_run + 0x4a8)).    Definition P_V_CHK : Z := (addr! (AddrP.f_target_run + 0x5e4)).
Definition P_T_FAIL : Z := (addr! (AddrP.f_target_run + 0x3414)).    (** n_fail++, failed = 1, then the join *)
Definition P_T_NOTE_FAIL : Z := (addr! (AddrP.f_target_run + 0x1f48)).   (** dsl_vnote(V, a1, ...) then P_T_FAIL *)

(** the D-state after the fetch of [sub] and the CHECK arms' "n_chk++" *)
Definition vchk_d (d : DS) : DS := sd_n_chk (sd_pc d (d_pc d + 1)) (d_n_chk d + 1).
(** numeric headroom the arms need (17 lines of <= 239 bytes, one n_fail bump) *)
Definition aroom (d : DS) : Prop := d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.

Section VStmts.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the common POST of every arm: at the join, under [MemInvP] of the arm's final D-state *)
  Definition vpost (F : actxP) (s : pslots) (sv : svregs) (m : mem) (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31) FR' (wz P_JOIN) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'.

  (** a CHECK arm (sub in 1..7), entered from the VM sub-op table with the fetch and n_chk++ done ([d] = that state):
      x10 = prog, x11 = frame_end, x13 = pc, x14 = pc - 1 *)
  Definition V_check_stmt (sub : Z) : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      x10 = wz (ac_pay F) -> x11 = wz (d_fe d) -> x13 = wz (d_pc d) -> x14 = wz (d_pc d - 1) ->
      implM psegs ((ok <- vop_checkD ps_so set_so_ps TGT sub ;; if ok then ret tt else chk_fail) d) st (vpost F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x19 x28 x29 x30 x31)
            FR (wz (P_V_ENTRY sub)) fc None m (seg_rom psegs)).

  (** the      (sub 0, or the clamped fetch at pc >= frame_end), entered at P_V_SNAP; no a-register fixed *)
  Definition V_snap_stmt : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      implM psegs (dsl_snapD ps_so set_so_ps TGT d) st (vpost F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31)
            FR (wz P_V_SNAP) fc None m (seg_rom psegs)).

  (** the CHECK arms' common midpoint: the arm's own code is done ([ok] computed, the line written); the machine sits at the join
      (ok) or at P_T_FAIL (not ok) with s0/s1 arbitrary *)
  Definition chk_mid (F : actxP) (s : pslots) (sv : svregs) (m0 : mem) (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y19 t3 t4 t5 t6) FR' (wz (if fst r then P_JOIN else P_T_FAIL)) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ d_n_fail (snd r) + 2 < 2^63.
End VStmts.

(*                        target_run VM-frame sub-segments U_V1..U_V6 (api r2          UBSAN, pin            , lps         ),
   FIXED STATEMENTS = the r2 plain D17b/DP/Tr2/Seg/P_V_stmts.v over the UBSan vocabulary (                ): the r2 UBSan
   labels (VM sub-op table words,      +0x3ac, allocs +0x49c, unknown +0x1c98, fetch +0x394 (dsl_u8 is a call here),
   check dispatch +0x4b8, fail tail +0x1f3c, note-then-fail +0x1f38); V_check_stmt fixes no a-register (the UBSan check
   arms reload pc and frame_end from V); the s5 slot of lregsP is x21. Same split as plain (       ). Prove each in its
   own *_proof.v; never edit this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** The r2 VM-frame labels (target_run + offset) *)
Definition P_V_SNAP : Z := (addr! (AddrU.f_target_run + 0x3ac)).     Definition P_V_ALLOCS : Z := (addr! (AddrU.f_target_run + 0x49c)).
Definition P_V_UNKNOWN : Z := (addr! (AddrU.f_target_run + 0x1c98)).
Definition P_V_DIGEST : Z := (addr! (AddrU.f_target_run + 0x4f0)).   Definition P_V_COUNT : Z := (addr! (AddrU.f_target_run + 0x1ca8)).
Definition P_V_LAST : Z := (addr! (AddrU.f_target_run + 0x1c64)).    Definition P_V_LIVE : Z := (addr! (AddrU.f_target_run + 0x1c7c)).
Definition P_V_SLOT : Z := (addr! (AddrU.f_target_run + 0x1c48)).    Definition P_V_OBJ : Z := (addr! (AddrU.f_target_run + 0x1cc8)).
Definition P_V_ALLOC : Z := (addr! (AddrU.f_target_run + 0x1ce8)).
(** the check arm of sub 1..7 (the VM sub-op table word sub - 1) *)
Definition P_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then P_V_DIGEST else if sub =? 2 then P_V_COUNT else if sub =? 3 then P_V_LAST else if sub =? 4 then P_V_LIVE
  else if sub =? 5 then P_V_SLOT else if sub =? 6 then P_V_OBJ else P_V_ALLOC.
Definition P_V_FETCH : Z := (addr! (AddrU.f_target_run + 0x394)).    Definition P_V_CHK : Z := (addr! (AddrU.f_target_run + 0x4b8)).
Definition P_T_FAIL : Z := (addr! (AddrU.f_target_run + 0x1f3c)).    (** n_fail++, failed = 1, then the join *)
Definition P_T_NOTE_FAIL : Z := (addr! (AddrU.f_target_run + 0x1f38)).   (** dsl_vnote(V, a1, ...) then P_T_FAIL *)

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
    exists (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y28 y29 y30 y31) FR' (wz P_JOIN) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'.

  (** a CHECK arm (sub in 1..7), entered from the VM sub-op table with the fetch and n_chk++ done ([d] = that state); UBSan: no
      a-register fixed *)
  Definition V_check_stmt (sub : Z) : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      implM psegs ((ok <- vop_checkD ps_so set_so_ps TGT sub ;; if ok then ret tt else chk_fail) d) st (vpost F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31)
            FR (wz (P_V_ENTRY sub)) fc None m (seg_rom psegs)).

  (** the      (sub 0, or the clamped fetch at pc >= frame_end), entered at P_V_SNAP; no a-register fixed *)
  Definition V_snap_stmt : Prop :=
    forall (F : actxP) (K : spconst) (d : DS) (st : PState) (m : mem) (s : pslots) (sv : svregs)
           (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_ok F K -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> dconst K d -> dinv d -> aroom d -> frm0 fc ->
      implM psegs (dsl_snapD ps_so set_so_ps TGT d) st (vpost F s sv m)
        (MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31)
            FR (wz P_V_SNAP) fc None m (seg_rom psegs)).

  (** the CHECK arms' common midpoint: the arm's own code is done ([ok] computed, the line written); the machine sits at the join
      (ok) or at P_T_FAIL (not ok) with s0/s1 arbitrary *)
  Definition chk_mid (F : actxP) (s : pslots) (sv : svregs) (m0 : mem) (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y21 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsP F y1 t0 t1 t2 y8 y9 a0 a1 a2 a3 a4 a5 a6 a7 y18 y21 t3 t4 t5 t6) FR' (wz (if fst r then P_JOIN else P_T_FAIL)) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ d_n_fail (snd r) + 2 < 2^63.
End VStmts.

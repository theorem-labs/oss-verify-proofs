(*                              UBSan (DU) TWIN (        R3,    ,    ) of                                         (         ,
   md5         ), module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflatePending_siteO_r2. EDITION 2: follows the plain
   change asked by        (relayed by                 ): dpd_postO gains ONE conjunct, LAST, the munch / wmono of 11-15
   ZdStmtDP.v l.182 (deflatePending_stmtP's own post at sp = SPF). Edition 1 (md5         ) is set aside in
                                                              The text below is the plain twin's with only D17b.DP -> D17b.DU
   (vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}: V at SPF + 504), AddrP -> AddrU, DPImg -> DUImg and the two cell offsets of the
   r2 UBSan pin: every UBSan deflatePending call (target_run+0x720, +0x8c8, +0x9f8, +0xa8c) passes [add a1,sp,1152 ;
   add a2,sp,1204], i.e. P_LOCALS_OFF and P_LOCALS_OFF + 52 as on plain, so P_PEND_OFF_r2 = 1152 and P_BITS_OFF_r2 = 1204.
   The plain header that follows is the source record (its offsets are the plain pin's). Proof owner:        (   ). *)
(*                              SITE deflatePending_siteO_r2 (        R3, R7,    ,    ), a DERIVED call site: the 11-15 proof of
   arm 11 called deflatePending through ZD's field D17b/DP/Zd/ZdStmtDP.v l.166-189 (deflatePending_stmtP) at a K_DEF slot of
   the concrete librepP: D17b/DP/Sp/P_dquery.v l.531-561 (the slot's srep_def and footprint from def_slot_low11 l.313-333 =
   LibRepP.lux_slot_rep and RHEAP's block ranges; the outputs above the heap; srep_def_frame / trep_frame and the re-frame of
   the relation after the call). With librep FREE (R7) that step is ONE shared site over the free librep / hp, carried to r2,
   in the shape of          's deflateGetDictionary_siteO_r2: the call is made from an inlined arm at sp = SPF; the two
   outputs are the locals target_run passes on r2 at every deflatePending call (target_run+0x13e0, +0x1550, +0x1594,
   +0x2628: add a1,sp,1168 ; add a2,sp,1220): pend @ SPF + P_LOCALS_OFF, bits @ SPF + P_LOCALS_OFF + 52.
   POST: deflatePending_stmtP's (callee-saved registers, sp, gp, tp, F kept; a0 = rc; the C-type ranges of the outputs; each
   cell the model's value unless rc = Z_STREAM_ERROR) with the relation re-packaged at the SAME D-state and cell record (the
   call is pure in the model), and nothing at or above SPF changed but the two cells.
   Proof owner:        (from ZdStmtDP.deflatePending_stmtP, LibRepP at the concrete instance).
   Use as a Section Hypothesis named  deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp. STATEMENT ONLY.
   r2 (                 ,          's ask,       's approval          ): dpd_postO gains ONE conjunct, LAST, carried from
   11-15 ZdStmtDP.v l.182 (deflatePending_stmtP's own post at sp = SPF): the write set [the two cells; (lo, SPF)] as a munch
   and wmono (arm 4 reads the stream's avail_out right after the call, target_run+0x265c). r1 117d577e is in sites/attic/. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEPENDING_r2 : Z := AddrU.f_deflatePending.
(** the two out-cells target_run passes (r2: add a1,sp,1168 ; add a2,sp,1220) *)
Definition P_PEND_OFF_r2 : Z := 1152.   (** = P_LOCALS_OFF *)
Definition P_BITS_OFF_r2 : Z := 1204.   (** = P_LOCALS_OFF + 52 *)

Section DpdSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post: deflatePending_stmtP's at ra = x1 with a0 = rc, the relation at the same (d, st, c), the two cells *)
  Definition dpd_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (ds : deflate_state) (jp jb : word)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, pending, bits) := deflatePending14_m ds in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
      /\ MemInvPc librep hp F d st m' c
      /\ rw_cells psegs m' (ac_sp F + P_PEND_OFF_r2) [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
      /\ rw_cells psegs m' (ac_sp F + P_BITS_OFF_r2) [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)]
      /\ presP F (fun a => ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4
                           \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) m m'
      /\ munch [(ac_sp F + P_PEND_OFF_r2, ac_sp F + P_PEND_OFF_r2 + 4); (ac_sp F + P_BITS_OFF_r2, ac_sp F + P_BITS_OFF_r2 + 4);
                (ac_lo F, ac_sp F)] m m' /\ wmono psegs m m'.

  (** THE SITE: deflatePending(strm = slot's z_stream, &pend = SPF + 1168, &bits = SPF + 1220) from an inlined arm at sp = SPF,
      the relation opened at [m] with V's cell record [c], slot [slot] a K_DEF stream *)
  Definition deflatePending_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z)
           (jp jb : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      rw_cells psegs m (ac_sp F + P_PEND_OFF_r2) [C4 jp] -> rw_cells psegs m (ac_sp F + P_BITS_OFF_r2) [C4 jb] ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dpd_postO F d st m c ds jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz (ac_sp F + P_PEND_OFF_r2)) (wz (ac_sp F + P_BITS_OFF_r2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEPENDING_r2) fc None m (seg_rom psegs)).
End DpdSiteO.

(*                              SITE deflateTune_siteO_r2 (        R3, R7,    ,    ,    ), a DERIVED call site: the 11-15
   proof of arm 5 called deflateTune through ZD2's field D17b/DP/Zd/ZdStmt2DP.v l.227-241 (deflateTune_stmtP, zd2_tune) at a
   K_DEF slot of the concrete librepP and re-filed the slot: D17b/DP/Sp/A5PO.v l.528-702 (A5PO.def_slot_lowO l.209 =
   LibRepP.lux_slot_rep for the slot's srep_def and footprint; zd2_tune l.571; the model facts A5PO.dtune_blksO l.254,
   ZdHdrpApiU.hpk_tune l.534, ZtKeepU.dtune_gzhead l.681, ZdRdiSymLoU.blk_tune l.686; the re-file LibRepP.lu_same l.667; the
   relation closed by PA_supd.minvc_close_supd l.698 and presP_supd l.707). With librep FREE (R7) that step is ONE shared
   site over the free librep / hp, carried to r2: the call is made from the inlined arm 5 at sp = SPF (target_run+0x1b54,
   ra target_run+0x1b58), a0 = the slot's address word, a1..a4 = good, lazy, nice, chain.
   PRE: deflateTune_stmtP's argument ranges (the four int ranges and the tuning ranges DeflateInv.cfg_ok asks).
   POST: deflateTune_stmtP's zd_ret (callee-saved registers, sp, gp, tp and F kept; a0 = rc) with the relation re-packaged at
   the D-state whose slot holds the model's tuned stream (z, ds') at the SAME n (ZArmsGen.op_def_tune's hstore), the SAME cell
   record c (V untouched), dinv kept, and nothing at or above SPF changed but V's window (presP_supd's form, A5PO.v:707).
   The shape is deflateReset_siteO_r2's (         ) with deflateTune_m for deflateReset14_m; def_slot_set is
   LibRepDef_r2's. Proof owner:        (ZdStmt2DP.deflateTune_stmtP + LibRepP at the concrete instance).
   Use as a Section Hypothesis named deflateTune_siteO_r2 : deflateTune_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATETUNE_r2 : Z := AddrP.f_deflateTune.

Section DtuneSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition dtune_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z)
      (good lazy nice chain : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', rcv) := deflateTune_m ds good lazy nice chain in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvPc librep hp F (def_slot_set d slot z ds' hnv) st m' c
      /\ dinv (def_slot_set d slot z ds' hnv)
      /\ presP F (winVP F) m m'.

  (** THE SITE: deflateTune(strm = slot's z_stream, good, lazy, nice, chain) from an inlined arm at sp = SPF, the relation
      opened at [m] with V's cell record [c], slot [slot] a K_DEF stream *)
  Definition deflateTune_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z)
           (good lazy nice chain : Z)
           (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
      (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dtune_postO F d st m c slot z ds hnv good lazy nice chain FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz good) (wz lazy) (wz nice) (wz chain) x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATETUNE_r2) fc None m (seg_rom psegs)).
End DtuneSiteO.

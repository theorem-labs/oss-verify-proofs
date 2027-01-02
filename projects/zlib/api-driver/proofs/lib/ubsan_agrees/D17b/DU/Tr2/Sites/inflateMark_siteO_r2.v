(*                              SITE inflateMark_siteO_r2, UBSan (DU) twin (        R3, R7,    ,    ,    ) of the published plain
                                        (         , md5         ), a DERIVED call site. 11-15 source as the plain twin's: the call
   through ZI's field D17b/DP/Zi/ZiStmtDP.v l.221-230 (inflateMark_stmtP, zi_mark l.302; zi_pure_pre l.153, zi_pure_post l.161
   with X_none l.173) at a K_INF slot of the concrete librepP, D17b/DP/Sp/P_queryO.v l.365-396. With librep FREE (R7) that step is
   ONE shared site over the free librep / hp, carried to the r2 UBSan pin: the call is made from the inlined arm 21 at sp = SPF
   (jal inflateMark at target_run+0x1268, ra target_run+0x126c, a0 = the slot's address word as V holds it). POST: as the plain
   twin's (back at ra, callee-saved registers, sp, gp, tp and F kept; a0 = InflateApi2.inflateMark_m ist with its long range; the
   relation at the SAME D-state and cell record; nothing at / above SPF changed). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateMark_siteO_r2 (   ,    ). Proof owner:        (UBSan twin of
   ZiStmtDP.inflateMark_stmtP, LibRepP at the concrete instance). The text is the plain twin's word for word except the UBSan
   image and vocabulary (D17b/DU/AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP}),
   made by               with counted replacements. Use as a Section Hypothesis named
   inflateMark_siteO_r2 : inflateMark_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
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

Definition P_INFLATEMARK_r2 : Z := AddrU.f_inflateMark.

Section ImkSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post: the return at ra = x1 with a0 = mark (its long range), the relation at the same (d, st, c), nothing at / above SPF
      changed (11-15 zi_pure_post with X_none) *)
  Definition imk_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (ist : inflate_state)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    -2^63 <= InflateApi2.inflateMark_m ist < 2^63
    /\ exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (InflateApi2.inflateMark_m ist)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ MemInvPc librep hp F d st m' c
      /\ presP F (fun _ => False) m m'.

  (** THE SITE: inflateMark(strm = slot's z_stream) from an inlined arm at sp = SPF, the relation opened at [m] with V's cell
      record [c], slot [slot] a K_INF stream *)
  Definition inflateMark_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state) (hnv : Z)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (imk_postO F d st m c ist FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATEMARK_r2) fc None m (seg_rom psegs)).
End ImkSiteO.

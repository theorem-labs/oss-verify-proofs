(*                           SITE deflateTune_siteO_r2, UBSan (DU) TWIN (        R3, R7,    ,    ,    ,    ) of
                                        (         ,         ), from the same 11-15 route (D17b/DP/Sp/A5PO.v l.528-702: the call
   law ZdStmt2DP.zd2_tune at a K_DEF slot of the concrete librepP and the re-file of the slot), carried to the r2 UBSan pin over
   the FREE librep / hp (R7). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateTune_siteO_r2.
   The text is the plain twin's word for word except the UBSan image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles,
   DU RDriver_iface), the UBSan r2 vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}, and P_DEFLATETUNE_r2 = AddrU.f_deflateTune;
   the image-free theme file LibRepDef_r2 (def_slot_set) is imported unchanged from the plain root, as du/deflateReset_siteO_r2. No extra conjunct: the r2 UBSan arm 5 makes the call at
   target_run+0x1220 (ra target_run+0x1224, sp = SPF, a0 = the slot's address word, a1..a4 = good, lazy, nice, chain) and
   tests nothing on the stream after it (it passes a0 to dsl_note at target_run+0x1248).
   Proof owner:        (ZdStmt2DU.deflateTune_stmtU + DU LibRepP at the concrete instance).
   Use as a Section Hypothesis named deflateTune_siteO_r2 : deflateTune_siteO_r2_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set; image free, plain root *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATETUNE_r2 : Z := AddrU.f_deflateTune.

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

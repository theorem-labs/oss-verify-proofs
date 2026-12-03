(*                              UBSan (DU) TWIN (        R3,    ,    ) of                                       (         ,
   md5         ), module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateReset_siteO_r2. The text below is the plain
   twin's with only D17b.DP -> D17b.DU (vocabulary             {PSpFrame, ArmStmtP}), AddrP -> AddrU, DPImg -> DUImg; the
   plain-root image-free theme file LibRepDef_r2 (def_slot_set) is imported unchanged. r2 UBSan call sites: arm 9
   target_run+0xa14 ([mv a0,s0 ; jal deflateReset], s0 = want_def's stream word). The plain header that follows is the
   source record (its offsets are the plain pin's). Proof owner:        (the plain twin's owner,    ). *)
(*                              SITE deflateReset_siteO_r2 (        R3, R7,    ,    ), a DERIVED call site: the 11-15 arm
   proofs called deflateReset through ZD2's field D17b/DP/Zd/ZdStmt2DP.v l.293-305 (deflateReset_stmtP) at a K_DEF slot of the
   concrete librepP and re-filed the slot at the OLD n: arm 9 D17b/DP/Sp/P_dprimeO_r.v l.182-216 (PA_defslotO.def_slot_lowO
   for the slot's srep_def and footprint; zd2_reset; the model facts ZArmsDef2.def_blks_of_bk / reset_bk, A_deffU.reset_any_gzhead,
   A_deffU.dho_reset_m, ZdRdiSymLoU.blk_reset14; the re-file PA_refileOG.refile_def_out0G,       's g1: "the gzhead kept or
   cleared"), likewise arms 8 and 13 (P_dhdrO_r, P_dresetO_tail). With librep FREE (R7) that step is ONE shared site over the
   free librep / hp, carried to r2: the call is made from an inlined arm at sp = SPF (arm 9: target_run+0x1c10; arm 13:
   target_run+0xcf0's walk; arm 8: target_run+0xf30's walk), a0 = the slot's address word.
   POST: deflateReset_stmtP's zd_ret (callee-saved registers, sp, gp, tp and F kept; a0 = rc) with the relation re-packaged at
   the D-state whose slot holds the model's reset stream (zr_strm zr, ds') at the OLD n (what ZArmsGen.hstore files on the
   arms' failure branch; the inlined dsl_hset of a Z_OK reset is the arm's own walk plus LibRepDef_r2.LR_DEF_HN_CLEAR), the SAME
   cell record c (V untouched), dinv kept, and nothing at or above SPF changed but V's window (refile_def_out0G's form).
   Proof owner:        (ZdStmt2DP.deflateReset_stmtP + LibRepP + PA_refileOG at the concrete instance). Use as a Section
   Hypothesis named deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATERESET_r2 : Z := AddrU.f_deflateReset.

Section DresetSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition dreset_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvPc librep hp F (def_slot_set d slot (zr_strm zr) ds' hnv) st m' c
      /\ dinv (def_slot_set d slot (zr_strm zr) ds' hnv)
      /\ presP F (winVP F) m m'.

  (** THE SITE: deflateReset(strm = slot's z_stream) from an inlined arm at sp = SPF, the relation opened at [m] with V's cell
      record [c], slot [slot] a K_DEF stream *)
  Definition deflateReset_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv : Z)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dreset_postO F d st m c slot z ds hnv FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATERESET_r2) fc None m (seg_rom psegs)).
End DresetSiteO.

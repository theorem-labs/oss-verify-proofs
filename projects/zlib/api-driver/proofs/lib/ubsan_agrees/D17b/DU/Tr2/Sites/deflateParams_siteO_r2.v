(*                                DU SITE deflateParams_siteO_r2, REVISION 3 (   ;          's findings        /       ): the
   UBSan (DU) twin of                                        revision 3 (         , md5         ), word for word but for the
   UBSan vocabulary, as revisions 1 (ef28dcfc) and 2 (e18b2115, both in sites/attic/) were of the plain 46a75ca7 / 02136ef8.
   Revision 3's one change is the plain one: Z.land hnv DEF_USED <> 0 after the K_DEF slot premise (revision 2's
   0 <= sout < 2^64 stays). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateParams_siteO_r2. Proof owner:
          (          takes the DU proof after the plain one). Changes from the DP text, and nothing else: the r2 UBSan
   vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} and image modules (D17b/DU AddrU, DUImg, RMallocRep, RMallocTree, RMalloc_iface,
   StdioFiles, RDriver_iface); P_DEFLATEPARAMS_r2 = AddrU.f_deflateParams; zs_curwR from the DU twin                     
   (         ); LibRepDef_r2 (def_slot_set) stays the image-free DP site. The r2 UBSan call: arm 4's [jal deflateParams] at
   target_run+0x8b4. The DP text's header follows.
                                SITE deflateParams_siteO_r2 (        R3, R7,    ,    ,    ), a DERIVED call site: the 11-15
   proof of arm 4 (D17b/DP/Sp/P_dparams.v, plain text in w2; the graded package file of the same path, Section Arm4O) called
   deflateParams through ZD2's field D17b/DP/Zd/ZdStmt2DP.v l.179-225 (deflateParams_stmtP) at a K_DEF slot of the concrete
   librepP, P_dparams.v l.887-979 (w2 line numbers): the slot's srep_def, block and footprint from PA_defslotO.def_slot_lowO
   (l.822), the header table from LibRepP.lux_trep (l.824), the slot's header facts from LibRepP.lux_slot_ok (l.884), the block
   fact after the call from BlkApi.blk_params_pm (l.932), the scratch layer after the call from scratch_ok_out4 (l.956) and the
   re-file PA_refileOG.refile_def_outG (l.966; its conclusion PA_refileOG.v l.443: MINVC at the re-filed D-state with the SAME
   n, presP F (winVP F), dinv). With librep FREE (R7) that whole step is ONE shared site over the free librep / hp, carried to
   r2 in the shape of          's deflateGetDictionary_siteO_r2: the call is made from the inlined arm at sp = SPF (r2 arm 4:
   target_run+0x2620 [jal deflateParams], ra = target_run+0x2624), a0 = the slot's z_stream word, a1 = level, a2 = strategy;
   the cursors as the arm set them (next_in = 0, avail_in = 0, next_out = sc_out read from the statics' cell PDSL_STATICS + 16,
   avail_out = out_cap); the three driver-patch guards of the model (ZArmsD.dslp_params_d2, the flush's dslp_deflate_bad,
   dslp_params_c1) said no, as ZdStmt2DP.deflateParams_stmtP takes them.
   POST: deflateParams_stmtP's zd_ret (callee-saved registers, sp, gp, tp and F kept; a0 = rc) with the relation re-packaged at
   the D-state whose slot holds (zr_strm zr, ds') under the SAME n (refile_def_outG's d'), dinv there, the cursors after the call
   (next_in 0, avail_in 0, next_out advanced by |output|, avail_out = out_cap - |output|), the output's bytes at sc_out with its
   length and byte range, the statics' sc_out cell kept, and nothing at or above SPF changed but V (refile_def_outG's presP).
   Nothing stronger than the 11-15 facts at those points.
   Proof owner:        (from ZdStmt2DP.deflateParams_stmtP, LibRepP at the concrete instance, the scratch layer facts,
   PA_refileOG.refile_def_outG). Use as a Section Hypothesis named deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.deflateParams_siteO_r2.
   REVISION 2 (                           ,    , found by                 ): ONE premise added after zs_curwR,
   0 <= sout < 2^64. Revision 1 (46a75ca7) let sout + 2^64 meet every premise (sout entered only as 64-bit words) while the
   post's bytes_at needs 0 <= sout and sout + |output| <= 2^64; at the 11-15 point the address was A2' + 16 from the scratch
   layer, in range by RHEAP. Nothing else changed.
   REVISION 3 (                           ,    , found by                 ): ONE more premise after the K_DEF slot premise,
   Z.land hnv DEF_USED <> 0. The post files the slot under the SAME n; the re-file needs def_hdr_ok's third conjunct
   (Z.land n DEF_USED = 0 -> status INIT or GZIP) after a flush that can move the status on. At the 11-15 point the slot's n
   was hn' = n | DEF_USED (P_dparams.v l.688; l.975-978 A_deffU.dho_used_on with ZdHdrpApiU.used_set); the r2 model stores
   hn' before the call too (ZArmsGen.op_def_params_r2). Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateGz.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set; image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepCurDef_r2.   (* the DU twin: zs_curwR over AddrU *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEPARAMS_r2 : Z := AddrU.f_deflateParams.

Section DparSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post: zd_ret at ra = x1 with a0 = rc, the relation at the re-filed D-state (same n, same V cell record), the cursors,
      the output at sc_out, the statics cell, presP outside V *)
  Definition dpar_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
      (hnv lvl strat oc sout : Z) (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ms' : machine_state) : Prop :=
    let '(ds', zr) := DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvPc librep hp F (def_slot_set d slot (zr_strm zr) ds' hnv) st m' c
      /\ dinv (def_slot_set d slot (zr_strm zr) ds' hnv)
      /\ zs_curwR m' (nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                 (Z_to_bv 64 (sout + zlength (zr_output zr))) (Z_to_bv 64 (oc - zlength (zr_output zr)))
      /\ zlength (zr_output zr) <= oc /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ bytes_at psegs m' sout (to_bytes (zr_output zr))
      /\ rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]
      /\ presP F (winVP F) m m'.

  (** THE SITE: deflateParams(strm = slot's z_stream, level, strategy) from an inlined arm at sp = SPF, the relation opened at
      [m] with V's cell record [c], slot [slot] a K_DEF stream, the cursors set, the three guards no *)
  Definition deflateParams_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (hnv lvl strat oc sout : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      Z.land hnv DEF_USED <> 0 ->   (* revision 3 (   ): the slot's n has USED set (11-15 l.688 hn' = n | DEF_USED; l.975-978) *)
      rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
      zs_curwR m (nthN slot (pws c) 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) ->
      0 <= sout < 2^64 ->   (* revision 2 (   ): sc_out as an integer; 11-15 P_dparams.v l.871-890 had A2' + 16 from RHEAP *)
      0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
      ZArmsD.dslp_params_d2 ds lvl strat = false ->
      (ZArmsD.dslp_params_flush ds lvl strat = false
       \/ ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
      ZArmsD.dslp_params_c1 ds lvl strat = false ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dpar_postO F d st m c slot z ds hnv lvl strat oc sout FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (Z_to_bv 64 lvl) (Z_to_bv 64 strat) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEPARAMS_r2) fc None m (seg_rom psegs)).
End DparSiteO.

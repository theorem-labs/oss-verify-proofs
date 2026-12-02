(*                              SITE note_counters_siteA_r2, UBSan (DU) ONLY (        R3,    ,    ,    ,    ), from 11-15
   D17b/DU/Sp/A_notecnt.v l.39-81 (U_NOTE_COUNTERS l.39, nc_line l.42-44, note_counters_siteA l.72-81; its Section hypotheses
   LR_FRAME / LR_VM / TW l.62-67). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_counters_siteA_r2. *)
(* Why UBSan only: the r2 PLAIN target_run inlines note_counters (plain r2 arm 20 at target_run+0x2224); the r2 UBSan
   target_run CALLS it (arm 20 at target_run+0x101c, arm 10 likewise), so only the DU vocabulary needs the call site.
   Carried to r2 UBSan in the shape of the published DU twin                                      (            for       ):
   - the caller is an INLINED arm at sp = SPF (11-15: dsl_step at SPF - 320 with a 320-byte frame), so the post is
     du/note_siteG_r2's noteG_post_r2 at sp = SPF with frame [];
   - the four z_stream counter cells: du/LibRepCurDef_r2.zs_cntR (11-15: ZRepU.zsrep m pv S z, of which the site read only
     those four cells and their ranges), the stream 8-aligned (note_counters' UBSan alignment check) and below the stack floor
     (as du/note_msg_siteO_r2);
   - the line is written inline (11-15 nc_line l.42-44, word for word; RULING      no copied constant).
   r2 UBSan code check (symbol+offset;                                      , objdump of the frozen ubsan pin         ):
   note_counters+0x0 [and a2,a1,7 ; bnez -> note_counters+0x24 unimp] ; four loads total_in +16, total_out +40, data_type +88
   (lw), adler +96 ; the format (auipc +0x18) ; [j dsl_note] (a tail call: ra, sp, a0 = V unchanged).
   Proof owner:        (notes and reports,    ). Use as [Hypothesis note_counters_siteA_r2 : note_counters_siteA_r2_stmt.]
   and call it as [note_counters_siteA_r2 librep hp LR_FRAME LR_VM TW F d ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_NOTE_COUNTERS_r2 : Z := AddrU.f_note_counters.

Section NoteCountersSiteAr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** note_counters(V, s) called from an inlined arm at sp = SPF (A_notecnt.v:72): the body inside its Section *)
  Definition note_counters_siteA_r2_body : Prop :=
    forall F (d : DS) st m c (z : zstrm) (pv : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    zs_cntR m pv z -> pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= ac_lo F ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.note_counters ps_so set_so_ps z d) st
      (noteG_post_r2 librep hp F (ac_sp F) d c
         (s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
          ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl)
         m [] x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_NOTE_COUNTERS_r2) fc None m (seg_rom psegs)).
End NoteCountersSiteAr2.

(** THE SITE STATEMENT = A_notecnt.note_counters_siteA after its Section closes (LR_FRAME, LR_VM, TW), carried to r2 UBSan *)
Definition note_counters_siteA_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_counters_siteA_r2_body librep hp.

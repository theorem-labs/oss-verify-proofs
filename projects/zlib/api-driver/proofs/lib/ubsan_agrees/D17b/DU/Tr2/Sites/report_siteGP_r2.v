(* revision 2 (         ,                  ,           ,       's request): the copied _r2 helpers are now only-parsing
   Abbreviations of the DU library constants built in       (D17b/DU/Tr2/Sp/P_vnote 893b43ca, D17b/DU/Tr2/Sp/PA_model
   363bff19, D17b/DU/Pf/Pf_iface 295cad12, D17b/DU/Tr2/Sp/H_report_tr 92a3d771), as       's plain revision 2; names and statement shapes unchanged. *)
(*                              R3 site statement report_siteGP_r2, UBSan (DU) TWIN (           ,    ) of       's
                                     Tree path: D17b/DU/Tr2/Sites/report_siteGP_r2.v. 11-15 sources: w2 D17b/DP/Sp/A_reportGO.v:57
   (report_siteGP, the inlined-arm edition; Section hypotheses :48-53) and, for the UBSan code, D17b/DU/Sp/A_reportG.v:46
   (report_siteG): the r2 UBSan dsl_report (dsl_report+0x0..+0x6c, then j dsl_note) adds the UBSan pointer checks (a trap at
   dsl_report+0x70 when the byte pointer is NULL with n > 0, or wraps), so the payload pointer premise is the 11-15 UBSan one,
   0 < P (A_reportG.v:51; the plain twin has 0 <= P). Everything else is       's plain r2 text with the UBSan vocabulary
   (D17b/DU/Tr2/{ArmStmtP, PSpFrame}, D17b/DU/AddrU, the DU note site's noteG_post_r2 / str_static_r2 / P_VNOTE_DEPTH_r2).
   Proof owner:        (   ). Use as [Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.] and call it as
   [report_siteGP_r2 librep hp LR_FRAME LR_VM TW F sp ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require H_report_tr.   (* revision 2: P_DSL_REPORT's home *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Abbreviation P_DSL_REPORT_r2 := H_report_tr.P_DSL_REPORT (only parsing).   (* revision 2 *)

Section ReportSiteGPr2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** dsl_report(&V, what, rc, p, n) at ANY 16-aligned sp below SPF (A_reportGO.v:57): the body inside its Section *)
  Definition report_siteGP_r2_body : Prop :=
    forall F (sp : Z) (d : DS) st m c (what p : list Z) (W P rv : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 -> ac_lo F + P_VNOTE_DEPTH_r2 <= sp ->
    str_static_r2 W what = true -> (length what <= 64)%nat -> -2^31 <= rv < 2^31 ->
    Forall (fun b => 0 <= b < 256) p -> u8ro psegs m P (F_fmt_fp_lib.zb p) -> 0 < P -> P + zlength p < 2^64 ->   (* UBSan: 0 < P (A_reportG.v:51) *)
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (zreport ps_so set_so_ps what rv p d) st
      (noteG_post_r2 librep hp F sp d c (firstn 239 (report_line what rv p)) m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz W) (wz rv) (wz P) (wz (zlength p))
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_REPORT_r2) fc None m (seg_rom psegs)).
End ReportSiteGPr2.

(** THE SITE STATEMENT = A_reportGO.report_siteGP after its Section closes (LR_FRAME, LR_VM, TW), carried to r2 UBSan *)
Definition report_siteGP_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> report_siteGP_r2_body librep hp.

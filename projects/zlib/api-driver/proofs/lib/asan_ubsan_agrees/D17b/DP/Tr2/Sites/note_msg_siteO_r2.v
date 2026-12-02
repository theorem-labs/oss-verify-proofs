(*                         , R3 site statement note_msg_siteO_r2. 11-15                                        (note_msg_siteO;
   Section hypotheses PA_notemsg.v:80-85; nm_lineP PA_notemsg.v:89). Tree path: D17b/DP/Tr2/Sites/note_msg_siteO_r2.v.
   Carried to r2 as note_siteG_r2 (post noteG_post_r2 at sp = SPF, frame []); note_msg through w2's AddrP. The message table
   map is copied word for word with suffix _r2 from D17b/DP/Zd/ZdStmtDP.v:61 (zmsgP) and D17b/DP/ZRepP.v:57 (zlit_addrP): every
   name it uses is in w2's r2 AddrP, keyed by string content (AddrP.v:445-463, 1044-1051). r2 code check
   (                           ): note_msg+0x0..+0x6c = 11-15 shape (frame 32; s->msg at +48 = o_z_stream__msg; strlen; tail
   jumps to dsl_report "  msg" rc 0 / dsl_note "  msg none\n"); the r2 source (src-fa6ddf48 api-driver.dsl.c:535) is the
   model ZArmsGen.note_msg. Use as [Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.] and call it as
   [note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d ...].
   REVISION 2 (                        ,     /    ): the message-table copies zmsgP_r2 / zlit_addrP_r2 are now notations for
         's Tr2/Sp/ZdStmtDP.zmsgP and ZRepP.zlit_addrP (one constant). Old text:                                                  
   The statement's shape and every name are unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (*      the message table's constants, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP P_notemsg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Abbreviation P_NOTE_MSG_r2 := P_notemsg.P_NOTE_MSG (only parsing).   (* revision 3 (   ):            's Tr2/Sp/P_notemsg's constant *)

(** the message table: ONE constant (   ,       's request       ). These two names stay as notations for the library's own
    constants, so texts written against them keep compiling: ZRepP.zlit_addrP (w2 D17b/DP/ZRepP.v:57, built in      ) and
          's r2 port D17b/DP/Tr2/Sp/ZdStmtDP.zmsgP (md5         , built in      ). Until        they were word-for-word copies. *)
Abbreviation zlit_addrP_r2 := ZRepP.zlit_addrP (only parsing).
Abbreviation zmsgP_r2 := ZdStmtDP.zmsgP (only parsing).

(** the line note_msg emits (PA_notemsg.v:89) *)
Definition nm_lineP_r2 (z : zstrm) : list Z :=
  if zs_msg z =? MSG_NULL then s"  msg none" ++ nl else firstn 239 (report_line (s"  msg") 0 (zmsg (zs_msg z))).

Section NoteMsgSiteOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** note_msg(V, s) called from an inlined arm at sp = SPF (PA_notemsg.v:117): the body inside its Section *)
  Definition note_msg_siteO_r2_body : Prop :=
    forall F (d : DS) st m c (z : zstrm) (pv ma : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    zmsgP_r2 (zs_msg z) = Some ma -> rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (wz ma)] ->
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= ac_lo F ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.note_msg ps_so set_so_ps z d) st
      (noteG_post_r2 librep hp F (ac_sp F) d c (nm_lineP_r2 z) m [] x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_NOTE_MSG_r2) fc None m (seg_rom psegs)).
End NoteMsgSiteOr2.

(** THE SITE STATEMENT = PA_notemsg.note_msg_siteO after its Section closes (LR_FRAME, LR_VM, TW), carried to r2 *)
Definition note_msg_siteO_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_msg_siteO_r2_body librep hp.

(*                               for        (   ,                         ): DU SITE note_msg_siteO_r2 (R3,    ,    ), from 11-15 w2 D17b/DP/Sp/PA_notemsg.v:117 (note_msg_siteO; Section hypotheses PA_notemsg.v:80-85; nm_lineP PA_notemsg.v:89). *)
(* The DU twin of       's                                    the SAME text and definition names over the r2 UBSan image and
   vocabulary (AddrU, DUImg, D17b/DU/{..., Pf}, D17b/DU/Tr2/{PSpFrame, ArmStmtP}) and the published DU note site
                                    (         ; module ...D17b.DU.Tr2.Sites.note_siteG_r2: noteG_post_r2, LR_FRAME_law, LR_VM_law).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2. Changes from the DP text: note_msg, the
   z_stream msg offset and the message strings through AddrU; the message table keyed by string CONTENT on the UBSan image
   (AddrU's rodata comments): four inflate.c strings sit under other AddrU numbers than in AddrP: "unknown compression method"
   = a_inflate_6 (AddrP: _7), "too many length or distance symbols" = a_inflate_7 (AddrP: _6), "invalid distance code" =
   a_inflate_17 (AddrP: _16), "invalid distance too far back" = a_inflate_16 (AddrP: _17); the rest keep their numbers; the
   zError strings are AddrU.d_lit_zerr_* by content. Nothing else changed.
   r2 UBSan code check (symbol+offset;                               ): note_msg+0x0..+0x74 = the 11-15 shape (frame 32; saves
   ra, s0, s1; s->msg loaded at +0x1c from s + 48 = AddrU.o_z_stream__msg; NULL -> tail jump to dsl_note "  msg none\n" at
   +0x74; else strlen, then tail jump to dsl_report "  msg" rc 0 at +0x54) plus a UBSan alignment check on s ([and a2,a1,7] at
   +0x10, a trap (unimp) at +0x78 when s is not 8-aligned), excluded by the premise pv mod 8 = 0. Use as
   [Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.] and call it as [note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d ...].
   Proof owner:        /        (                  ).
   REVISION 2 (           ,     /    , at       's request       ): zmsgP_r2 / zlit_addrP_r2 are now notations for       's DU
   table D17b/DU/Tr2/Sp/ZRepU.zmsgU / ZRepU.zlit_addr (one constant). Old text:                                                     
   The statement's shape and every name are unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (*      the message table's constants, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_NOTE_MSG_r2 : Z := AddrU.f_note_msg.

(** the message table: ONE constant (   ;       's request       , as its DP twin's revision 2). The two names stay as
    notations for       's DU table D17b/DU/Tr2/Sp/ZRepU (md5         ; zlit_addr and zmsgU, checked row by row against the r2
    UBSan strings by content), so texts written against them keep compiling. Until revision 2 they were word-for-word copies. *)
Abbreviation zlit_addrP_r2 := ZRepU.zlit_addr (only parsing).
Abbreviation zmsgP_r2 := ZRepU.zmsgU (only parsing).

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
    zmsgP_r2 (zs_msg z) = Some ma -> rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (wz ma)] ->
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= ac_lo F ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (ZArmsGen.note_msg ps_so set_so_ps z d) st
      (noteG_post_r2 librep hp F (ac_sp F) d c (nm_lineP_r2 z) m [] x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_NOTE_MSG_r2) fc None m (seg_rom psegs)).
End NoteMsgSiteOr2.

(** THE SITE STATEMENT = PA_notemsg.note_msg_siteO after its Section closes (LR_FRAME, LR_VM, TW), carried to r2 UBSan *)
Definition note_msg_siteO_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_msg_siteO_r2_body librep hp.

(*                                ,            site statement note_siteP_r2, UBSan (DU) TWIN of             's plain
                                 (owner of the proof:       ). 11-15                                       (note_siteP: the
   spine's dsl_vnote call from target_run at sp = SPF), Section context P_fr_note.v:123-133 (AMP, TW); uses in the VM check
   arms 11-15 D17b/DP/Sp/P_fr_vchk.v:53 (NOTE abbreviation), :114, :154. Tree path: D17b/DU/Tr2/Sites/note_siteP_r2.v,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.note_siteP_r2 (   ,    ).
   Carried to r2 UBSan (nothing stronger): the plain twin's text word for word over the UBSan vocabulary
   D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, D17b/DU/Tr2/Seg/SegBase, the DU Pf ifaces, and the DU note_siteG_r2 helpers
   (fmt_static_r2, args_static_r2, vnote_d_r2, LR_FRAME_law, LR_VM_law: one constant each, from sites/du/note_siteG_r2.v).
   The only value change: the stack-word bound 8 * |stw| <= P_BANDC_OFF = 48, the r2 UBSan scratch band [SPF, SPF+48)
   below band C (plain r2: P_BAND_OFF = 80; 11-15: 96). P_DSL_VNOTE is the UBSan dsl_vnote (DU PSpFrame, AddrU).
   Use as [Hypothesis note_siteP_r2 : note_siteP_r2_stmt.] and call it as 11-15 P_fr_vchk.v:114 calls NOTE:
   [note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl F K d ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2.   (* LAST: fmt_static_r2, args_static_r2, vnote_d_r2, LR_*_law *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section NoteSitePr2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable L : dsl_limits.
  #[local] Abbreviation mem := (word -> option byte).

  (** dsl_vnote(&V, fmt, a2..a7, stack words) from target_run (sp = SPF, V = SPF + P_V_OFF, the stack words [stw] = what the caller
      stored at the bottom of the scratch band [SPF, SPF+8k)) under [MemInvP]: returns [MemInvP] of [vnote_d], the callee-saved
      registers, [spriv] and [presP] (P_fr_note.v:423, the lemma's body inside its Section) *)
  Definition note_siteP_r2_body : Prop :=
    forall F K (d : DS) st m s sv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> MemInvP librep hp F d st m -> spriv F s sv m -> dconst K d ->
    fmt_static_r2 A fmt = true -> args_static_r2 ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= P_BANDC_OFF ->   (* r2 UBSan scratch band [SPF, SPF+48) (plain r2: 80; 11-15: 96) *)
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote ps_so set_so_ps L line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MemInvP librep hp F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m m'
           /\ snd r = vnote_d_r2 false (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_VNOTE) fc None m (seg_rom psegs)).
End NoteSitePr2.

(** THE SITE STATEMENT = the 11-15 lemma P_fr_note.note_siteP after its Section closes, carried to r2 UBSan: for ANY
    representation with the frame and vm laws, under TW, for any limits record with the two fields the note reads. Use as
    [Hypothesis note_siteP_r2 : note_siteP_r2_stmt.] *)
Definition note_siteP_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt ->
    forall L : dsl_limits, DslState.DSL_LINE_MAX L = 240%N -> DslState.DSL_OUT_MAX L = 262144%N ->
    note_siteP_r2_body librep hp L.

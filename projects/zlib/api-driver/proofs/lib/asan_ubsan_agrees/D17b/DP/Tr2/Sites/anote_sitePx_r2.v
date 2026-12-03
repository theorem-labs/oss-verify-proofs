(*                            ,        site statement anote_sitePx_r2 (owner of the proof:       , note sites). 11-15           
   D17b/DP/Sp/P_fr_mut2.v:352 (anote_sitePx: P_fr_mut.anote_siteP with the cell record and the block lists KEPT: after the note,
   V is vnote_vmc_f of V before, under the SAME LA LBL errv), Section context P_fr_mut2.v (AMP, TW; its proof uses AMP only through
   ainv_reframe_note's lr_frame / lr_vm). Tree path: D17b/DP/Tr2/Sites/anote_sitePx_r2.v. Why a second note site next to       's
   anote_siteL_r2 (packaged MemInvP): arm 27 (mutate) must know the slot words pws of V after its two notes are those before (the
   hput of the copy needs "no other live slot word is the copy's word"), and hp is opaque, so the packaged post cannot give it.
   Carried to r2 (nothing stronger): AINV =       's D17b/DP/Tr2/Sp/P_fr_core.AINV (the 11-15 P_fr_mut2.AINV over Tr2); V at
   SPF + 520 (11-15: 536); the stack-word bound 8 * |stw| <= 80 = Tr2 P_BAND_OFF (11-15: 96); the note helpers, footprint and the
   two laws are       's (note_siteG_r2: fmt_static_r2, args_static_r2, vnote_vmc_f_r2, vnote_emitted_r2, vnote_d_r2,
   P_DSL_NOTE_r2, LR_FRAME_law, LR_VM_law; anote_siteL_r2: noteW_r2), so the statement is anote_siteL_r2's with AINV in place of
   MemInvP. Use as [Hypothesis anote_sitePx_r2 : anote_sitePx_r2_stmt.] and call it as
   [anote_sitePx_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW fold F d st m c LA LBL errv ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 anote_siteL_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section ANoteSitePxr2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation AINV := (P_fr_core.AINV librep hp).

  (** the arm-frame note, cell record and block lists kept (P_fr_mut2.v:352): the body inside its Section *)
  Definition anote_sitePx_r2_body : Prop :=
    forall (fold : bool) F (d : DS) st m (c : vmc) LA LBL errv (fmt line : list Z) (args : list parg) (A : Z) (stw : list word)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> AINV F d st m c LA LBL errv ->
    fmt_static_r2 A fmt = true -> args_static_r2 ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegs m (ac_sp F) (u64s stw) -> 8 * zlength stw <= 80 ->   (* r2: 80 = P_BAND_OFF (11-15: 96) *)
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_vnote_v ps_so set_so_ps (dtD_limits TGT) fold line d) st
      (fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                    FR' (ret_pc x1) fc' None m' (seg_rom psegs)
           /\ frm0 fc'
           /\ AINV F (snd r) st' m' (vnote_vmc_f_r2 fold (firstn 239 line) c (zlength (firstn 239 line)) (vnote_emitted_r2 c (zlength (firstn 239 line)))) LA LBL errv
           /\ munch (noteW_r2 F) m m' /\ wmono psegs m m' /\ ps_heap st' = ps_heap st
           /\ snd r = vnote_d_r2 fold (firstn 239 line) d)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 520)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (if fold then P_DSL_NOTE_r2 else P_DSL_VNOTE)) fc None m (seg_rom psegs)).
End ANoteSitePxr2.

(** THE SITE STATEMENT = P_fr_mut2.anote_sitePx after its Section closes (the five model parameters, librep, hp, LR_FRAME, LR_VM, TW) *)
Definition anote_sitePx_r2_stmt {rc : runConstT} : Prop :=
  forall (zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z)
         (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z)
         (zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z)
         (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt ->
    anote_sitePx_r2_body zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

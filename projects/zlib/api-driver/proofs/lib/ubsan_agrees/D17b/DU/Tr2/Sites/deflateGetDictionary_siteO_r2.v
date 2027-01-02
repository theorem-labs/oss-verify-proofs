(*                              DU SITE deflateGetDictionary_siteO_r2 (        R3, R7,    ,    ,    ), the UBSan (DU) twin of
                                                 (         , r2 of that text, md5         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateGetDictionary_siteO_r2.
   11-15 source, as the plain twin: the deflateGetDictionary step of arm 7,                         l.302-458 (ZD2's
   deflateGetDictionary_stmtP, D17b/DP/Zd/ZdStmt2DP.v l.270, at a K_DEF slot of the concrete librepP; window premise from
   NOWIN13 l.139; dictionary buffer = sc_dict's scratch payload; relation closed by PA_minv.minvc_close_arm).
   Changes from the plain twin, and nothing else: the r2 UBSan image and vocabulary (AddrU, DUImg, DU RMalloc* / StdioFiles /
   RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP}); so the dlen word is SPF + P_S_OFF = SPF + 264 and V = SPF + 504.
   RULING     (             's finding on the plain r1         ): the premise [0 <= sdict < 2^64] next to the statics cell,
   word for word as the plain r2          (and the inflate twins): with it the statics cell pins sdict to sc_dict's word, so
   the post's [bytes_at psegs m' sdict ..] is about the scratch block's payload (11-15: P_dgetdict_head.v l.68 dg_s1 has
   0 < sdict < 2^64, P_dgetdict.v l.266 discharges it from sc_dict's arena block). Nothing else differs from the plain twin.
   r2 UBSan code (          dis/target_run.dis): arm 7 calls it at target_run+0xd88 with sp = SPF, a0 = the slot's word,
   a1 = ld 24(s8) (s8 = PDSL_STATICS, the sc_dict cell), a2 = SPF + 264 ([add a2,sp,264]), ra = target_run+0xd8c.
   Proof owner:        (DU twin,    ). Use as a Section Hypothesis named deflateGetDictionary_siteO_r2 :
   deflateGetDictionary_siteO_r2_stmt librep hp. STATEMENT ONLY. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEGETDICTIONARY_r2 : Z := AddrU.f_deflateGetDictionary.

Section DgdSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post: zd_ret at ra = x1 with a0 = rc, the relation at the same (d, st, c), the dlen word, the dictionary at sc_dict *)
  Definition dgd_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (ds : deflate_state) (sdict : Z) (jl : word)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := deflateGetDictionary_m ds in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvPc librep hp F d st m' c
      /\ rw_cells psegs m' (ac_sp F + P_S_OFF) [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
      /\ zlength dd <= 32768 /\ Forall (fun b => 0 <= b < 256) dd
      /\ rw_cells psegs m' (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)]
      /\ bytes_at psegs m' sdict (to_bytes dd)
      /\ presP F (fun a => ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 4) m m'.

  (** THE SITE: deflateGetDictionary(strm = slot's z_stream, sc_dict, &dlen = SPF + P_S_OFF) from an inlined arm at sp = SPF,
      the relation opened at [m] with V's cell record [c], slot [slot] a K_DEF stream whose patch-13x test is false *)
  Definition deflateGetDictionary_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv sdict : Z)
           (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      dslp_win13 ds = false ->
      rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegs m (ac_sp F + P_S_OFF) [C4 jl] ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dgd_postO F d st m c ds sdict jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (ac_sp F + P_S_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEGETDICTIONARY_r2) fc None m (seg_rom psegs)).
End DgdSiteO.

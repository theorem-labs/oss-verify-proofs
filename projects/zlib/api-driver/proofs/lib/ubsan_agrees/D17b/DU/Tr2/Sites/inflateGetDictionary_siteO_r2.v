(*                             r2 of this text (old md5         ): ONE premise added, [0 <= sdict < 2^64], next to the
   statics-cell premise, as the plain twin's r2 (                , from              's                           ; approved
   by        and the     ), so the DU twin stays word for word the plain text over the UBSan vocabulary. *)
(*                              SITE inflateGetDictionary_siteO_r2, UBSan (DU) twin (        R3, R7,    ,    ) of the plain
                                                 (         , md5 see                    ), whose 11-15 sources it shares:
   D17b/DP/Zi/ZiStmtDP.v l.191 (inflateGetDictionary_stmtP, zi_getdict l.301) at a K_INF slot of the concrete librepP,
   D17b/DP/Sp/P_getdict.v l.256-389 (LibRepP.lux_slot_rep l.269-280, LibRepP.lux_slot_ok + InflateCarrier.car_whave l.274-276,
   PA_minv.scr_facts_of l.282-290, PA_minv.minvc_close_arm l.372-377); the UBSan callee contract is D17b/DU/Zi/ZiStmtDU.v.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateGetDictionary_siteO_r2 (                 ).
   Text = the plain twin's, with only the UBSan vocabulary changed: image modules         {AddrU, DUImg, RMalloc*, StdioFiles,
   RDriver_iface}, the r2 UBSan frame D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V = SPF + 504; the dlen word = the line band's first
   u32 at SPF + P_S_OFF = SPF + 264). r2 UBSan code (symbol + offset): the only call is target_run+0xe50 in arm 17
   ([add a2,sp,264 ; jal inflateGetDictionary], a1 = ld 24(s8) = sc_dict, a0 = want_inf's stream word), sp = SPF, return to
   target_run+0xe54; inflateGetDictionary has a 32-byte frame. Proof owner:        (   ).
   Use as a Section Hypothesis named inflateGetDictionary_siteO_r2 : inflateGetDictionary_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_INFLATEGETDICTIONARY_r2 : Z := AddrU.f_inflateGetDictionary.

Section IgdSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post: the return at ra = x1 with a0 = rc, the relation at the same (d, st, c), the dlen word, the dictionary at sc_dict *)
  Definition igd_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (ist : inflate_state) (sdict : Z) (jl : word)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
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

  (** THE SITE: inflateGetDictionary(strm = slot's z_stream, sc_dict, &dlen = SPF + P_S_OFF) from an inlined arm at sp = SPF,
      the relation opened at [m] with V's cell record [c], slot [slot] a K_INF stream *)
  Definition inflateGetDictionary_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state) (hnv sdict : Z)
           (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegs m (ac_sp F + P_S_OFF) [C4 jl] ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (igd_postO F d st m c ist sdict jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (ac_sp F + P_S_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATEGETDICTIONARY_r2) fc None m (seg_rom psegs)).
End IgdSiteO.

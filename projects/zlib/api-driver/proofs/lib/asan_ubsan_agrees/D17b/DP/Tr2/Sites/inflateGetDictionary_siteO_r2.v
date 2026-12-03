(*                             r2 of this text (old md5         ): ONE premise added, [0 <= sdict < 2^64], next to the
   statics-cell premise (             's finding                                                     , the same gap as the
   deflate twin: r1 pinned sdict only mod 2^64, but the post's [bytes_at psegs m' sdict ..] needs 0 <= sdict and
   sdict + n <= 2^64, Lib/Mem.v l.67; approved by        and the lead). The arm passes sdict = A3 + 16, sc_dict's payload,
   in range. Nothing else changed. *)
(*                              SITE inflateGetDictionary_siteO_r2 (        R3, R7,    ), a DERIVED call site, the twin of
            's deflateGetDictionary_siteO_r2 (same shape). The 11-15 proof of arm 17 called inflateGetDictionary through ZI's
   field D17b/DP/Zi/ZiStmtDP.v l.191 (inflateGetDictionary_stmtP, zi_getdict l.301) at a K_INF slot of the concrete librepP:
   D17b/DP/Sp/P_getdict.v l.256-389 (the slot's srep_inf and stream block from LibRepP.lux_slot_rep l.269-280; the window bound
   is_whave <= 32768 from LibRepP.lux_slot_ok + InflateCarrier.car_whave l.274-276; the dictionary buffer = sc_dict's scratch
   payload from PA_minv.scr_facts_of l.282-290; the relation closed again by PA_minv.minvc_close_arm l.372-377). With librep
   FREE (R7) that whole step is ONE shared site over the free librep / hp, carried to r2: the call is made from an inlined arm
   at sp = SPF (target_run+0xb58 on the r2 plain pin), the dlen word is the line band's first u32 at SPF + P_S_OFF (r2: 280;
   11-15: 296), a1 = sc_dict as read from the statics' cell PDSL_STATICS + 24. POST: inflateGetDictionary_stmtP's return
   (callee-saved registers, sp, gp, tp and F kept; a0 = rc) with the relation re-packaged at the SAME D-state and cell record
   (the call is silent and pure in the model: ZArmsGen.op_inf_getdict reads InflateApi2.inflateGetDictionary_m st), the dlen
   word as zlength d (Z_OK) or untouched, d at sc_dict, the statics cell kept, and nothing at or above SPF changed but the
   dlen word. Proof owner:        (from ZiStmtDP.inflateGetDictionary_stmtP, LibRepP at the concrete instance, the scratch
   layer facts). Use as a Section Hypothesis named inflateGetDictionary_siteO_r2 : inflateGetDictionary_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_INFLATEGETDICTIONARY_r2 : Z := AddrP.f_inflateGetDictionary.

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

(*                              SITE inflatePrime_siteP_r2 (        R3, R7,    ), from 11-15 D17b/DP/Sp/P_primeO.v l.346-465
   (the call through ZI : ZiStmtDP.zi_libDP srep_inf, field zi_prime, l.151 / l.349-359; the LibRepP re-file of the slot
   (lu_same) l.400-429; the invariant closed by PA_supd.minvc_close_supd l.456-461; the frame by presP_supd l.462-463),
   carried to r2 over the FREE librep / hp (R7: no librepP). Same form as          's inflateSetDictionary_siteP_r2.
   THE SITE: inflatePrime(s, bits, value) called from an inlined arm at sp = SPF (r2 arm 19: target_run+0x1be0, ra
   target_run+0x1be4) on the stream of a K_INF slot [slot] (a0 = the slot's address word as V holds it, a1 = bits,
   a2 = value, both int). Model: InflateApi2.inflatePrime_m ist bits value = (ist', rc) (pure, no allocation, no output).
   POST (what the 11-15 arm held after its re-file, l.358-465): back at ra, a0 = rc (int), callee-saved kept; the relation
   holds at the new memory for d with the slot re-filed as {K_INF, ZO_inf z ist', hnv} (ZArmsGen.hstore), over the SAME V
   cell record [c] and the same PState; everything at / above SPF outside V is unchanged (presP .. (winVP F)).
   Nothing stronger than the 11-15 facts at that point. Owner of the proof:        
   Use as a Section Hypothesis named inflatePrime_siteP_r2 : inflatePrime_siteP_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATEPRIME_r2 : Z := AddrP.f_inflatePrime.

Section IPrimeSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflatePrime_siteP_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (bits value : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs
        (fun ms' => let '(ist', rcv) := InflateApi2.inflatePrime_m ist bits value in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31
             /\ MemInvPc librep hp F
                  (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hnv |})) st m' c
             /\ presP F (winVP F) m m')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz bits) (wz value)
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATEPRIME_r2) fc None m (seg_rom psegs)).
End IPrimeSite.

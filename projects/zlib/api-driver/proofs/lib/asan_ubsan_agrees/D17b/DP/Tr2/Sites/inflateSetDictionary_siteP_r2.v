(*                              SITE inflateSetDictionary_siteP_r2 (        R3, R7), from 11-15 D17b/DP/Sp/P_setdictO.v l.375-545
   (the call ZI_SD : ZiStmt2DP.inflateSetDictionary_stmtP srep_inf, l.116 / ZiStmt2DP.v l.275, with ZI l.110 and the LibRepP re-file
   of the slot over the grant, l.415-545), carried to r2 over the FREE librep / hp (R7: no librepP).
   THE SITE: inflateSetDictionary(s, dp, n) called from an inlined arm at sp = SPF (r2 arm 16: target_run+0x6ac) on the stream of
   a K_INF slot [slot] (a0 = the slot's address word as V holds it), the dictionary [dc] staged in dsl.c's sc_dict payload [dp]
   (the statics cell PDSL_STATICS + 24 holds dp). Model: [zliftD .. (fun hk => Inflate.inflateSetDictionary_m hk ist
   (mkZCall [] 0 z) dc) d] = ((ist', zr), d'). POST (what the 11-15 arm held after its re-file, l.476-539): back at ra, a0 =
   zr_rc zr, callee-saved kept; d' is d with the grants [nb] filed in front and the counter advanced by at most 2 (ZiStmt2DP's
   zi_hook_post with fr = []); the relation holds at the new memory for d' with the slot re-filed as {K_INF, ZO_inf (zr_strm zr)
   ist', hnv} (ArmSpec/ZArmsGen hstore), over the SAME V cell record [c]; everything at / above SPF outside V is unchanged
   (presP .. (winVP F)). Nothing stronger than the 11-15 facts at that point. Use as a Section Hypothesis named
   inflateSetDictionary_siteP_r2 : inflateSetDictionary_siteP_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATESETDICTIONARY_r2 : Z := AddrP.f_inflateSetDictionary.
(** schedule ticks inflateSetDictionary may consume (ZiStmt2DP.ZI2_TICKS = 2: updatewindow allocates at most the window) *)
Definition ZI2_TICKS_r2 : Z := 2.

Section ISetDictSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflateSetDictionary_siteP_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (dp : Z) (dc : list Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegs m (PDSL_STATICS + 24) [C8 (wz dp)] ->
      bytes_at psegs m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc <= 32768 ->
      d_alloc_n d + ZI2_TICKS_r2 < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte)
                  (nb : list (N * (bptr * Z))),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI2_TICKS_r2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ MemInvPc librep hp F
                  (sd_h d' (set_nthN slot (d_h d') {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st' m' c
             /\ presP F (winVP F) m m')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz dp) (wz (zlength dc))
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATESETDICTIONARY_r2) fc None m (seg_rom psegs)).
End ISetDictSite.

(*                           r2 CREATING CALL SITE inflateInit2_siteO_r2 (        R3, R7,    ; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflateInit2_siteO_r2 by    ): the inflate twin of deflateInit2_siteO_r2
   (d7be3ea7). Arm 14 (inf_new) calls inflateInit2_ at sp = SPF on the fresh 128-byte head arena block's payload (r2: jal
   inflateInit2_ at target_run+0x2a24, ra +0x2a28; a0 = pv, a1 = wb, a2 = the version string, a3 = 112), over the FREE librep / hp.
   11-15 source (w2 plain texts): D17b/DP/Zi/ZiStmtDP.v:101 inflateInit2_stmtP (here through its r2 port D17b/DP/Tr2/Sp/ZiStmtDP,
   7fb7975e); D17b/DP/Sp/A_pendCP.v pend_close / plain_close; as used in D17b/DP/Sp/P_infnewO.v l.168 (n14_init) and l.555-600
   (MP1 : MemInvPc (librepPend .. (ZO_inf (zr_strm zr) ist) pv (wbp + WB_BIAS) nb) hpP ..).
   Pre: the grant form MemInvPc (LibRepGrant_r2.librepG librep) hp; post on Z_OK exists P, pend_laws librep hp P K_INF
   (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS) nb /\ MemInvPc P hp (PendRep_r2), on failure MemInvPc librep hp and strm->msg's
   cell (pv + 48, as ZiStmtDP). Window presP F (fun _ => False), as deflateInit2_siteO_r2. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP ZiStmtDP.   (* zmsgP; fresh_zstream_cells', ZI_TICKS, P_INFLATEINIT2_, P_ZLIB_VERSION_STR', ZSTRM_SIZE' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section InflateInit2Site.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post at an inflate init's return ([n] the hput size the arm passes: wb + WB_BIAS) *)
  Definition iinit_post (F : actxP) (d : DS) (m : mem) (c : vmc) (pv n : Z)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : (option inflate_state * ZRet) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))),
        ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR' (ret_pc ra) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
        /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
        (* r2 (                , as the deflate twin): the grants' ids are fresh ticks and distinct (11-15 ZiStmtDP.v:130) *)
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ presP F (fun _ => False) m m'
        /\ match os with
           | Some ist => zr_rc zr = Z_OK /\ is_head ist = 0
                         /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                              pend_laws librep hp P K_INF (ZO_inf (zr_strm zr) ist) pv n nb /\ MemInvPc P hp F d' st' m' c
           | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvPc librep hp F d' st' m' c
                     /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
           end.

  (** THE SITE: inflateInit2_(pv = mv_arena c + 16, wb, version, 112) at sp = SPF, the granted relation opened at [m] *)
  Definition inflateInit2_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv wb : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
      pv = mv_arena c + 16 -> rw_cells psegs m pv ZiStmtDP.fresh_zstream_cells' ->
      -2^31 <= wb < 2^31 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pv -> a1 = Z_to_bv 64 wb -> a2 = Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR' -> a3 = Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE' ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (iinit_post F d m c pv (wb + WB_BIAS) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz ZiStmtDP.P_INFLATEINIT2_) fc None m (seg_rom psegs)).
End InflateInit2Site.

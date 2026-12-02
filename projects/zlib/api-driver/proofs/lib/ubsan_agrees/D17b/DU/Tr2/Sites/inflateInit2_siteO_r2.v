(*                              DU CREATING CALL SITE inflateInit2_siteO_r2 (        R3, R7,    ,    ,    ), the UBSan (DU) twin of
         's                                       (DP; REPUBLISHED        after       's        republish         , which adds the
   11-15 grant-id freshness conjuncts ZiStmtDU.v:138 to iinit_post; my first DU text was         , set aside in sites/attic/):
   its text word for word over the DU vocabulary (AddrU, DUImg, DU
   RMalloc*, DU StdioFiles, DU RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP}, du/LibRepGrant_r2, du/PendRep_r2); the zlib
   statement names through       's r2 DU port D17b/DU/Tr2/Sp/ZiStmtDU (11-15 D17b/DU/Zi/ZiStmtDU.v: U_INFLATEINIT2_ l.67,
   U_ZLIB_VERSION_STR' l.78, ZI_TICKS l.86, ZSTRM_SIZE' l.88, fresh_zstream_cells' l.91), and strm->msg by the 11-15 DU original
   D17b/DU/ZRepU.zmsgU (             ; the DP text names ZdStmtDP.zmsgP). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.
   Sites.inflateInit2_siteO_r2. Proof owner:         Written against the real names of       's unbuilt DU ports (   ); my
   type-check used private stubs of those three names only (round s8).
   11-15 source of the callee contract:                           inflateInit2_stmtU; the pending close as in the DP twin
   (D17b/DP/Sp/A_pendCP.v pend_close / plain_close; P_infnewO.v l.168, l.555-600).
   r2 UBSan call: arm 14 (inf_new, not plain) jal inflateInit2_ at target_run+0x2194 (ra target_run+0x2198) at sp = SPF; a0 = s
   (the head block's payload), a1 = wb (s1), a2 = "1.4", a3 = 112; want_inf's create tail likewise. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zmsgU:       's r2 DU port of 11-15 D17b/DU/ZRepU (        ,       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.   (* fresh_zstream_cells', ZI_TICKS, U_INFLATEINIT2_, U_ZLIB_VERSION_STR', ZSTRM_SIZE' *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.   (* LAST *)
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
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
        (* r2 (                , as the deflate twin): the grants' ids are fresh ticks and distinct (11-15 ZiStmtDU.v:130) *)
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ presP F (fun _ => False) m m'
        /\ match os with
           | Some ist => zr_rc zr = Z_OK /\ is_head ist = 0
                         /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                              pend_laws librep hp P K_INF (ZO_inf (zr_strm zr) ist) pv n nb /\ MemInvPc P hp F d' st' m' c
           | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvPc librep hp F d' st' m' c
                     /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]
           end.

  (** THE SITE: inflateInit2_(pv = mv_arena c + 16, wb, version, 112) at sp = SPF, the granted relation opened at [m] *)
  Definition inflateInit2_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv wb : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
      pv = mv_arena c + 16 -> rw_cells psegs m pv ZiStmtDU.fresh_zstream_cells' ->
      -2^31 <= wb < 2^31 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pv -> a1 = Z_to_bv 64 wb -> a2 = Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR' -> a3 = Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE' ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (iinit_post F d m c pv (wb + WB_BIAS) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz ZiStmtDU.U_INFLATEINIT2_) fc None m (seg_rom psegs)).
End InflateInit2Site.

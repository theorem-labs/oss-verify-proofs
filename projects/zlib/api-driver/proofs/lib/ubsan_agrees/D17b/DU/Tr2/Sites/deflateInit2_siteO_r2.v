(*                         ,     republish (proof owner,    ; author           and the lead told): ONE conjunct added to
   dinit2_post, the grant-id freshness the plain text gained in its     republish          ->          (                ) and that
   du/deflateInit2_siteF_r2 (cfc2c738) and du/inflateInit2_siteO_r2 already have. Nothing else changed. *)
(*                              DU TWIN of       's                                       (md5         ),            ,    ,
      ,    , at       's request (      ): module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteO_r2.
   The plain text word for word over the r2 UBSan vocabulary (D17b/DU/Tr2/{PSpFrame, ArmStmtP}, DUImg, AddrU) and the 11-15 DU
   names        fixed for its DU port D17b/DU/Tr2/Sp/ZdStmtDU (U_DEFLATEINIT2_, U_ZLIB_VERSION_STR, ZD_TICKS, ZSTRM_SIZE,
   fresh_zstream_cells; 11-15         D17b/DU/Zd/ZdStmtDU.v:61-78, the contract deflateInit2_stmtU :96) and D17b/DU/ZRepU.zmsgU
   (ZdStmtDU r6). r2 UBSan call sites (symbol + offset): arm 3 calls deflateInit2_ at target_run+0x20d4 (ra target_run+0x20d8)
   and, on the plain flag, reaches it through deflateInit_'s tail jump from target_run+0x1dfc (ra target_run+0x1e00); sp = SPF.
   STATEMENT ONLY; it compiles once        places D17b/DU/Tr2/Sp/ZdStmtDU. Proof owner:         *)
(*                           r2 CREATING CALL SITE deflateInit2_siteO_r2 (        R3, R7,    ; module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteO_r2 by    ). Arm 3 (def_new) calls deflateInit2_ at
   sp = SPF on the fresh 128-byte head arena block's payload (r2: ra target_run+0x1934 on the deflateInit2_ way, target_run+0x27a0
   after deflateInit_'s rows walked inline), over the FREE librep / hp.
   11-15 source, the steps this statement packages (w2 plain texts):
     D17b/DP/Zd/ZdStmtDP.v:110 deflateInit2_stmtP (the callee contract; here through its r2 port D17b/DP/Tr2/Sp/ZdStmtDP);
     D17b/DP/Sp/A_pendCP.v pend_close (Z_OK: the PENDING relation) and plain_close (rc <> Z_OK: the ordinary relation);
     as used in D17b/DP/Sp/P_defnewO.v l.600-660 (MP1 : MemInvPc (librepPend .. (ZO_def (zr_strm zr) ds) pv n nb) hpP ..).
   Over the free librep (   ): the pre is the grant form MemInvPc (LibRepGrant_r2.librepG librep) hp (11-15 A_pendGP.librepGP);
   the post on Z_OK is exists P, pend_laws librep hp P K_DEF (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) nb /\ MemInvPc P hp
   (      's PendRep_r2; 11-15 librepPend at n = wb + WB_BIAS, the hput size arm 3 passes), on failure MemInvPc librep hp and
   strm->msg's cell (note_msg reads it). Shape agreed with           (      ). Nothing stronger than 11-15 but the window:
   presP F (fun _ => False) (the call writes only below SPF, the z_stream, its grants and the hook cells, none a pclient
   address). STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zmsgU:       's DU port D17b/DU/Tr2/Sp/ZRepU (d6baf815) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DeflateInit2Site.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post at deflateInit2_'s return: [d] the granted D-state the call starts from, [m] its memory, [c] V's cell record
      (unchanged: V lies above SPF), [pv] the z_stream's word, [wb] the windowBits passed (the hput size is wb + WB_BIAS) *)
  Definition dinit2_post (F : actxP) (d : DS) (m : mem) (c : vmc) (pv wb : Z)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : (option deflate_state * ZRet) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))),
        ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR' (ret_pc ra) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
        /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDU.ZD_TICKS
        (* r2 (                ): the grants' ids are fresh ticks and distinct (11-15 ZdStmtDP.v:140; the arm rebuilds dinv's di_ids) *)
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ presP F (fun _ => False) m m'
        /\ match os with
           | Some ds => zr_rc zr = Z_OK /\ ds_gzhead ds = 0
                        /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                             pend_laws librep hp P K_DEF (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) nb /\ MemInvPc P hp F d' st' m' c
           | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvPc librep hp F d' st' m' c
                     /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegs m' (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
           end.

  (** THE SITE: deflateInit2_(pv = mv_arena c + 16, level, Z_DEFLATED, wb, ml, st0, version, 112) at sp = SPF, the granted
      relation opened at [m] (the head arena block (p, A, 128) just granted, its z_stream fresh with the hooks stored) *)
  Definition deflateInit2_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv level wb ml st0 : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
      (* the D-state fields the hooks read / bump (ZdStmtDU.deflateInit2_stmtU's premises) *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDU.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: the payload of the 128-byte head arena block, fresh from new_stream's stores *)
      (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
      pv = mv_arena c + 16 -> rw_cells psegs m pv ZdStmtDU.fresh_zstream_cells ->
      (* the scalar arguments (sign-extended ints) *)
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pv -> a1 = Z_to_bv 64 level -> a2 = Z_to_bv 64 8 -> a3 = Z_to_bv 64 wb -> a4 = Z_to_bv 64 ml ->
      a5 = Z_to_bv 64 st0 -> a6 = Z_to_bv 64 ZdStmtDU.U_ZLIB_VERSION_STR -> a7 = Z_to_bv 64 ZdStmtDU.ZSTRM_SIZE ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (dinit2_post F d m c pv wb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz ZdStmtDU.U_DEFLATEINIT2_) fc None m (seg_rom psegs)).
End DeflateInit2Site.

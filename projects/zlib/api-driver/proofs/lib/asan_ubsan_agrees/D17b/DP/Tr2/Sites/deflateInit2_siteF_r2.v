(*                                   r2 CREATING CALL SITE deflateInit2_siteF_r2 (        R3, R7,    ,    ,    ,    ,    ; form
   agreed with              , proof owner       ), module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteF_r2.
   The FRAME-PARAMETRIC twin of       's                                       (        ): deflateInit2_ called at ANY 16-aligned
   sp at or below SPF (ac_lo F + ZD_STACK_P <= sp <= ac_sp F) with the caller's frame cells [sp, SPF) = [frame] kept, in the form
   of note_siteG_r2's frame parameter. Word for word          otherwise: the grant pre MemInvPc (LibRepGrant_r2.librepG librep) hp,
   the scalar premises, the model zliftD .. deflateInit2_m; the post dinit2_postF is f4a196a0's dinit2_post with [wz sp] for
   [wz (ac_sp F)] and the one added conjunct [rw_cells psegs m' sp frame].       's sp = SPF statement is the frame = [] instance.
   11-15                                      deflateInit2_stmtP (r2 port                ), A_pendCP.v pend_close / plain_close,
   as used in the want_def create tail D17b/DP/Sp/A_wantdefOT.v l.179-260 (the call from want_def's 80-byte frame).
   r2 caller: want_def+0x238 (jal deflateInit2_, ra want_def+0x23c, sp = SPF - 80, frame = want_def's ten words n, s7 .. s0, ra;
   a0 = s1 = the stream, a1 = level, a2 = 8, a3 = wb, a4 = ml, a5 = st, a6 = AddrP.a_compress2_z_1, a7 = 112). STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (* zmsgP, fresh_zstream_cells, ZD_TICKS, ZD_STACK_P, P_DEFLATEINIT2_, P_ZLIB_VERSION_STR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DeflateInit2SiteF.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post at deflateInit2_'s return (deflateInit2_siteO_r2.dinit2_post with the caller's sp and frame) *)
  Definition dinit2_postF (F : actxP) (sp : Z) (frame : list cell) (d : DS) (m : mem) (c : vmc) (pv wb : Z)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : (option deflate_state * ZRet) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR' (ret_pc ra) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
        /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDP.ZD_TICKS
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ presP F (fun _ => False) m m'
        /\ rw_cells psegs m' sp frame   (* the caller's frame cells, kept *)
        /\ match os with
           | Some ds => zr_rc zr = Z_OK /\ ds_gzhead ds = 0
                        /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                             pend_laws librep hp P K_DEF (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) nb /\ MemInvPc P hp F d' st' m' c
           | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvPc librep hp F d' st' m' c
                     /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegs m' (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
           end.

  (** THE SITE: deflateInit2_(pv = mv_arena c + 16, level, Z_DEFLATED, wb, ml, st0, version, 112) at a 16-aligned sp <= SPF
      with the caller's frame [sp, SPF), the granted relation opened at [m] *)
  Definition deflateInit2_siteF_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv level wb ml st0 : Z) (sp : Z) (frame : list cell)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
      (* the caller's frame *)
      sp mod 16 = 0 -> ac_lo F + ZdStmtDP.ZD_STACK_P <= sp -> sp <= ac_sp F ->
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
      (* the D-state fields the hooks read / bump (ZdStmtDP.deflateInit2_stmtP's premises) *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDP.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: the payload of the 128-byte head arena block, fresh from new_stream's stores *)
      (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
      pv = mv_arena c + 16 -> rw_cells psegs m pv ZdStmtDP.fresh_zstream_cells ->
      (* the scalar arguments (sign-extended ints) *)
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pv -> a1 = Z_to_bv 64 level -> a2 = Z_to_bv 64 8 -> a3 = Z_to_bv 64 wb -> a4 = Z_to_bv 64 ml ->
      a5 = Z_to_bv 64 st0 -> a6 = Z_to_bv 64 ZdStmtDP.P_ZLIB_VERSION_STR -> a7 = Z_to_bv 64 ZdStmtDP.ZSTRM_SIZE ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (dinit2_postF F sp frame d m c pv wb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz ZdStmtDP.P_DEFLATEINIT2_) fc None m (seg_rom psegs)).
End DeflateInit2SiteF.

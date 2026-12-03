(*                              SITE want_inf_tail_stmtO_r2 (        R3, R7,    ,    ,    ,    ,    ; the want_inf half of
                        , given by                      ), the CREATE TAIL of plain want_inf from inflateInit2_'s entry. 11-15
                                           l.118-138 (want_inf_tail_stmtO; its pieces l.51-63 and l.71-83: P_WI_RET_INIT,
   P_INFLATEINIT2, P_ZVERSION_I, wi_frameP, wi_create_kP), the Section hypothesis WI_TAIL_O of A_wantinfO.v; proved in 11-15
   by A_wantinfOT.v. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_tail_stmtO_r2 (   ). The form is
                 's want_def_tail_stmtO_r2 (the want_def twin). Carried to r2, nothing stronger:
   - the r2 vocabulary Tr2/{PSpFrame, ArmStmtP} (V at SPF + P_V_OFF = 520; 11-15: 536); the post, the window, the hn offset and
     the tick bound are the published site want_inf_site_stmtO_r2's (wiA_postO, hnWinO, P_WIHN_OFF = 280, ZI_TICKS_P), not
     restated;
   - R7 /      over the FREE librep / hp; the 11-15 pre [MemInvPc (A_pendGP.librepGP srep_def srep_inf trep tfp) hpP] becomes
     [MemInvPc (librepG librep) hp] with       's LibRepGrant_r2.librepG (as want_def_tail_stmtO_r2);
   - the fresh stream's cells are       's Tr2/Sp/ZiStmtDP.fresh_zstream_cells' (the 11-15 A_wantdefO_stmt.fresh_zstream_cellsP
     word for word), and inflateInit2_'s entry and the version argument are ZiStmtDP.P_INFLATEINIT2_ (= AddrP.f_inflateInit2_,
     the 11-15 P_INFLATEINIT2) and ZiStmtDP.P_ZLIB_VERSION_STR' (= AddrP.d_lit_zlib_version, the "1.4" literal; r2 AddrP gives
     the 11-15 name AddrP.a_want_inf_2 the same address): not restated (   );
   - the hn out-cell P_WIHN_OFF = 280 (11-15: 296).
   r2 code (symbol + offset,                  from the plain pin; the BYTECMP row: want_inf's bytes equal the 11-15 build's):
   want_inf's frame 64 bytes (+0 scratch, +8 n, +16 s4, +24 s3, +32 s2, +40 s1, +48 s0, +56 ra), the jal inflateInit2_ at
   want_inf+0x11c (ra want_inf+0x120), its arguments a0 = s1 = the stream, a1 = s3 = wb, a2 = the version literal (auipc at
   want_inf+0x108), a3 = 112; then dsl_note (ra want_inf+0x13c) and on rc = 0 dsl_hput (ra want_inf+0x180), offset for offset as
   in 11-15. Registers at the call: s0 = hn, s1 = the stream, s2 = V, s3 = wb.
   Proof: by           (sites/want_inf_tail_stmtO_r2_proof.v, the A_wantinfOT port). Use as a Section Hypothesis named
   want_inf_tail_stmtO_r2 : want_inf_tail_stmtO_r2_stmt librep hp. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.   (* fresh_zstream_cells', P_INFLATEINIT2_, P_ZLIB_VERSION_STR' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepGrant_r2 want_inf_site_stmtO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** *** image constant of the tail (A_wantinfO_stmt.v l.52) *)
Definition P_WI_RET_INIT_r2 : Z := (addr! (AddrP.f_want_inf + 0x120)).   (** ra of want_inf's [jal inflateInit2_] *)

(** want_inf's own 64-byte frame below the caller's sp (A_wantinfO_stmt.v l.62): +0 scratch, +8 n, +16 s4, +24 s3, +32 s2,
    +40 s1, +48 s0, +56 ra *)
Definition wi_frameP_r2 (scr : list byte) (nw : word) (x1 x8 x9 x18 x19 x20 : word) : list cell :=
  [CB 8 scr; C8 nw; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

#[local] Abbreviation KILLDP := (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) : Z -> option DslZlib.zobj -> Z -> MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** the model from inflateInit2_ on (A_wantinfO_stmt.v l.71): the subterm of ZArmsGen.want_inf after the two choices *)
Definition wi_create_kP_r2 (wb : Z) : MD PState bptr DslZlib.zt DslZlib.zobj (option ZArmsGen.infh) :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  match os with
  | Some st =>
      if zr_rc zr =? Z_OK then
        let n := wb + WB_BIAS in
        slot <- DslPrimD.dsl_hput DslZlib.Lz KILLDP K_INF (Some (ZO_inf (zr_strm zr) st)) n ;;
        ret (Some (slot, n, zr_strm zr, st))
      else ret None
  | None => ret None
  end.

Section WantInfTailOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** THE TAIL from inflateInit2_'s entry (A_wantinfO_stmt.v l.121): want_inf's frame at SPF - 64 (the call is made at
      sp = SPF), its saved s0 = the arm's x8; at the call s0 = hn, s1 = a0 = the stream, s2 = V, s3 = a1 = wb *)
  Definition want_inf_tail_stmtO_r2_stmt : Prop :=
    forall (F : actxP) (d0 d3 : DS) (st : PState) (m0 m : mem) (c : vmc) (ar : list (bptr * Z)) (pb : bptr)
           (hn : Z) (scr : list byte) (wb : Z)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d3 st m c ->
      dinv d3 -> d_pc d3 <= d_fe d3 -> d_alloc_n d3 + ZI_TICKS_P < 2^31 -> d_out_bytes d3 + 239 < 2^63 ->
      presP F (hnWinO F hn) m0 m -> mf 0 d0 d3 ->
      stk psegs m (ac_lo F) (ac_sp F + -64) ->
      rw_cells psegs m (ac_sp F + -64) (wi_frameP_r2 scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20) ->
      (hn = 0 \/ (hn = ac_sp F + P_WIHN_OFF /\ exists w0, rw_cells psegs m hn [C8 w0])) ->
      d_arena d3 = (pb, 128) :: ar -> rw_cells psegs m (mv_arena c + 16) ZiStmtDP.fresh_zstream_cells' ->
      -15 <= wb <= 47 -> frm0 fc ->
      implM psegs (wi_create_kP_r2 wb d3) st
        (wiA_postO librep hp F d0 m0 hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR (wz P_WI_RET_INIT_r2) (wz (ac_sp F + -64)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz hn)
                 (wz (mv_arena c + 16)) (wz (mv_arena c + 16)) (wz wb) (wz ZiStmtDP.P_ZLIB_VERSION_STR') (wz 112) x14 x15 x16 x17
                 (wz (ac_sp F + P_V_OFF)) (wz wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz ZiStmtDP.P_INFLATEINIT2_) fc None m (seg_rom psegs)).
End WantInfTailOr2.

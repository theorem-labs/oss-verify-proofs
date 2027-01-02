(*                                   SITE want_def_tail_stmtO_r2 (        R3, R7,    ,    ,    ,    ,    ;                     ),
   the CREATE TAIL of want_def from deflateInit2_'s entry. 11-15                                         l.123
   (want_def_tail_stmtO; its pieces l.50-83: P_WD_RET_INIT, P_DEFLATEINIT2, P_ZLIB_VERSION, wd_frameP, wd_create_kP), the
   Section hypothesis WD_TAIL_O of A_wantdefO.v l.187; proved in 11-15 by A_wantdefOT.v want_def_tailO.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_tail_stmtO_r2 (   ). Carried to r2, nothing stronger:
   - the r2 vocabulary Tr2/{PSpFrame, ArmStmtP} (V at SPF + P_V_OFF = 520; 11-15: 536); the post and window are the published
     site want_def_site_stmtO_r2's (wdA_postO_r2, hnWinO_r2, P_WDHN_OFF_r2 = 280, ZD_TICKS_P_r2), not restated;
   - R7 /      over the FREE librep / hp; the 11-15 pre [MemInvPc (A_pendGP.librepGP srep_def srep_inf trep tfp) hpP] (librepPx at
     the arena list before dsl_zalloc's grant) becomes [MemInvPc (librepG librep) hp] with       's LibRepGrant_r2.librepG (the
     same representation over a free librep, held at the pre-grant D-state: the form every creating site takes at its call);
   - the fresh stream's cells are       's Tr2/Sp/ZdStmtDP.fresh_zstream_cells (the 11-15 fresh_zstream_cellsP, word for word,
     the form ZdStmtDP.deflateInit2_stmtP takes), not restated (   );
   - the hn out-cell: P_WDHN_OFF_r2 = 280 (11-15: 296).
   r2 code (symbol + offset,                 ): want_def's frame 80 bytes (n @0, s7 @8 .. s0 @64, ra @72), the jal deflateInit2_
   at want_def+0x238 (ra want_def+0x23c), its arguments a0 = s1 = the stream, a1 = s3 = level, a2 = 8, a3 = s4 = wb, a4 = s5 = ml,
   a5 = s6 = st, a6 = the version string (AddrP.a_compress2_z_1), a7 = 112; then dsl_note (ra want_def+0x264) and on rc = 0
   dsl_hput (ra want_def+0x2b4), as in 11-15 offset for offset.
   Proof: by                (sites/want_def_tail_stmtO_r2_proof.v, the A_wantdefOT port). Use as a Section Hypothesis named
   want_def_tail_stmtO_r2 : want_def_tail_stmtO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (* fresh_zstream_cells *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepGrant_r2 want_def_site_stmtO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** *** image constants of the tail (A_wantdefO_stmt.v l.51-53) *)
Definition P_WD_RET_INIT_r2 : Z := (addr! (AddrP.f_want_def + 0x23c)).   (** ra of want_def's [jal deflateInit2_] *)
Definition P_DEFLATEINIT2_r2 : Z := AddrP.f_deflateInit2_.
Definition P_ZLIB_VERSION_r2 : Z := AddrP.a_compress2_z_1.                 (** "1.4", a6 at want_def+0x21c *)

(** want_def's own 80-byte frame below the caller's sp (A_wantdefO_stmt.v l.64) *)
Definition wd_frameP_r2 (sp : Z) (m : mem) (w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 : word) : Prop :=
  rw_cells psegs m (sp + -80) [C8 w0; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

#[local] Abbreviation KILLDP := (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) : Z -> option DslZlib.zobj -> Z -> MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** the model from deflateInit2_ on (A_wantdefO_stmt.v l.70): the subterm of ZArmsGen.want_def after the five choices *)
Definition wd_create_kP_r2 (level wb ml st0 : Z) : MD PState bptr DslZlib.zt DslZlib.zobj (option ZArmsGen.defh) :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"want_def lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml
        ++ s" st=" ++ sdecZ st0 ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  match os with
  | Some ds =>
      if zr_rc zr =? Z_OK then
        let n := wb + WB_BIAS in
        slot <- DslPrimD.dsl_hput DslZlib.Lz KILLDP K_DEF (Some (ZO_def (zr_strm zr) ds)) n ;;
        ret (Some (slot, n, zr_strm zr, ds))
      else ret None
  | None => ret None
  end.

Section WantDefTailOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** THE TAIL from deflateInit2_'s entry (A_wantdefO_stmt.v l.123): want_def's frame at SPF - 80 (the call is made at sp = SPF),
      its saved s0 = the arm's x8, V = SPF + P_V_OFF in s2 (x18) *)
  Definition want_def_tail_stmtO_r2_stmt : Prop :=
    forall (F : actxP) (d0 d7 : DS) (st : PState) (m0 m : mem) (c : vmc) (ar : list (bptr * Z)) (pb : bptr)
           (hn : Z) (level wb ml st0 : Z)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x5 x6 x7 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc (librepG librep) hp F d7 st m c ->
      dinv d7 -> d_pc d7 <= d_fe d7 -> d_alloc_n d7 + ZD_TICKS_P_r2 < 2^31 -> d_out_bytes d7 + 239 < 2^63 ->
      presP F (hnWinO_r2 F hn) m0 m -> mf 0 d0 d7 ->
      wd_frameP_r2 (ac_sp F) m (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
      (hn = 0 \/ (hn = ac_sp F + P_WDHN_OFF_r2 /\ exists w0, rw_cells psegs m hn [C8 w0])) ->
      d_arena d7 = (pb, 128) :: ar -> rw_cells psegs m (mv_arena c + 16) ZdStmtDP.fresh_zstream_cells ->
      -1 <= level <= 9 -> -16 < wb < 32 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> frm0 fc ->
      implM psegs (wd_create_kP_r2 level wb ml st0 d7) st
        (wdA_postO_r2 librep hp F d0 m0 hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR (wz P_WD_RET_INIT_r2) (wz (ac_sp F + -80)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz hn) (wz (mv_arena c + 16))
                 (wz (mv_arena c + 16)) (wz level) (wz 8) (wz wb) (wz ml) (wz st0) (wz P_ZLIB_VERSION_r2) (wz 112)
                 (wz (ac_sp F + P_V_OFF)) (wz level) (wz wb) (wz ml) (wz st0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_DEFLATEINIT2_r2) fc None m (seg_rom psegs)).
End WantDefTailOr2.

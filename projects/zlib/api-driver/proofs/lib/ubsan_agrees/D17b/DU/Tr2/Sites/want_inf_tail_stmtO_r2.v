(*                              DU SITE want_inf_tail_stmtO_r2 (        R3, R7,    ,    ,    ,    ,    ;                     ;
                                       ), the CREATE TAIL of the r2 UBSan want_inf from inflateInit2_'s entry, in          's split
   for want_def (du/want_def_tail_stmtO_r2, 6ffc1e07). 11-15 sources: w2 D17b/DP/Sp/A_wantinfO_stmt.v l.121-138
   (want_inf_tail_stmtO, the Section hypothesis WI_TAIL_O of 11-15 A_wantinfO.v l.125) and l.74-87 (wi_frameP, wi_create_kP);
   UBSan         D17b/DU/Sp/A_wantinfT.v (the 11-15 UBSan tail), statement text only. Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_tail_stmtO_r2. Proof owner:        (   ).
   The 11-15 statement carried to r2 UBSan, nothing stronger, but for:
   - the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V at SPF + P_V_OFF = SPF + 504) and the UBSan image modules; the
     published DU site du/want_inf_site_stmtO_r2 (          wiA_postO, hnWinO, P_WIHN_OFF = 264, ZI_TICKS_P), not restated;
   -      over the FREE librep / hp, the pre in the grant form du/LibRepGrant_r2.librepG (11-15: A_pendGP.librepGP ..), as
     du/new_stream_siteA_r2's granted post leaves it; the fresh stream's cells are D17b/DU/Tr2/Sp/ZiStmtDU.fresh_zstream_cells'
     (      's DU port; the cells new_stream_siteA_r2's post names; 11-15 A_wantdefO_stmt.fresh_zstream_cellsP);
   - the r2 UBSan want_inf at the call (pin         , objdump, function-relative,           dis/want_inf_u.dis): frame 64 below the
     arm's sp = SPF (ra @56, s0 @48, s1 @40, s2 @32, s3 @24, s4 @16, the hget out-cell n @8 = 0, @0 unused: the 11-15 wi_frameP
     layout); registers s0 = hn, s1 = a0 = the stream, s2 = V, s3 = a1 = wb, a2 = the version string AddrU.a_want_inf_1 ("1.4",
     auipc/add at want_inf+0xdc / +0xe0), a3 = 112 (the 11-15 roles); [jal inflateInit2_] at want_inf+0xf0, ra want_inf+0xf4
     (11-15 original: +0x120); then [jal dsl_note] (fmt AddrU.a_want_inf_2, ra want_inf+0x110), on rc = 0 [jal dsl_hput]
     (ra want_inf+0x154), the hn store (want_inf+0x4c, alignment guard at +0x158, unimp at +0x160), the epilogue at want_inf+0x118.
   The model term wi_create_kP_r2 is the 11-15 wi_create_kP word for word = the subterm of DslSpec/ZArmsGen.want_inf (              ,
   l.195-207) after the two choices. Use as a Section Hypothesis named want_inf_tail_stmtO_r2 : want_inf_tail_stmtO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.   (* fresh_zstream_cells' *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 want_inf_site_stmtO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** *** image constants of the tail (11-15 A_wantinfO_stmt.v l.60-63) *)
Definition P_WI_RET_INIT_r2 : Z := (addr! (AddrU.f_want_inf + 0xf4)).   (** ra of the UBSan want_inf's [jal inflateInit2_] *)
Definition P_INFLATEINIT2_r2 : Z := AddrU.f_inflateInit2_.
Definition P_ZVERSION_I_r2 : Z := AddrU.a_want_inf_1.                    (** "1.4", a2 at want_inf+0xe0 *)

(** want_inf's own 64-byte frame below the caller's sp (11-15 A_wantinfO_stmt.v l.74): +0 scratch, +8 n, +16 s4, +24 s3,
    +32 s2, +40 s1, +48 s0, +56 ra *)
Definition wi_frameP_r2 (scr : list byte) (nw : word) (x1 x8 x9 x18 x19 x20 : word) : list cell :=
  [CB 8 scr; C8 nw; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

#[local] Abbreviation KILLDP := (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free) : Z -> option DslZlib.zobj -> Z -> MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** the model from inflateInit2_ on (11-15 A_wantinfO_stmt.v l.82 wi_create_kP, word for word): the subterm of ZArmsGen.want_inf
    after the two choices *)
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

  (** THE CREATE TAIL from inflateInit2_'s entry (11-15 A_wantinfO_stmt.v l.121-138): want_inf's frame at SPF - 64 (the call is
      made at sp = SPF), its saved s0 = the arm's x8, V = SPF + P_V_OFF in s2 (x18); at the call s0 = hn, s1 = a0 = the
      stream, s3 = a1 = wb *)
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
      d_arena d3 = (pb, 128) :: ar -> rw_cells psegs m (mv_arena c + 16) ZiStmtDU.fresh_zstream_cells' ->
      -15 <= wb <= 47 -> frm0 fc ->
      implM psegs (wi_create_kP_r2 wb d3) st
        (wiA_postO librep hp F d0 m0 hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR (wz P_WI_RET_INIT_r2) (wz (ac_sp F + -64)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz hn)
                 (wz (mv_arena c + 16)) (wz (mv_arena c + 16)) (wz wb) (wz P_ZVERSION_I_r2) (wz 112) x14 x15 x16 x17
                 (wz (ac_sp F + P_V_OFF)) (wz wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATEINIT2_r2) fc None m (seg_rom psegs)).
End WantInfTailOr2.

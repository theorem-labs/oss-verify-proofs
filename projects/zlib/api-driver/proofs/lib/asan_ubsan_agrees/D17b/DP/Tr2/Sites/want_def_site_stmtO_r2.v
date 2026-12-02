(*                              SITE want_def_site_stmtO_r2 (        R3, R7,    ,    ), from 11-15
   D17b/DP/Sp/A_wantdefO_stmt.v l.142 (want_def_site_stmtO; post wdA_postO l.101, window hnWinO l.87, hn cell P_WDHN_OFF
   l.58), carried to r2. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_site_stmtO_r2.
   Changes, and nothing else:
   - the r2 vocabulary Tr2/ArmStmtP (MemInvPc with V at SPF + P_V_OFF = SPF + 520) and Tr2/PSpFrame;
   - R7: the representation is the FREE librep / hp of the arm statement (11-15: LibRepP.librepPx srep_def srep_inf trep tfp
     with its HA, and hpP); MemInvPc librep hp in the post;
   - the hn out-cell: r2 arms 4, 8, 9, 10, 11, 12, 13 pass &hn = SPF + 280 ([add a1,sp,280] before [jal want_def] at
     target_run+0x070c / +0x0758 / +0x07cc / +0x0884 / +0x0cf8 / +0x0eb8 / +0x0f38), so P_WDHN_OFF_r2 = 280 (11-15: 296);
     arms 5, 6, 7 pass NULL (hn = 0).
   want_def's own body moves by address only (dsl.c's want_def, through w2's AddrP). Proof owner:        (11-15 proof
   A_wantdefO.want_def_siteO at the concrete librepPx). Use as a Section Hypothesis named want_def_site_stmtO_r2 :
   want_def_site_stmtO_r2_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_WANT_DEF_r2 : Z := AddrP.f_want_def.
Definition ZD_TICKS_P_r2 : Z := 5.
(** the arms' hn out-cell on r2: [add a1,sp,280] (arms 4, 8, 9, 10, 11, 12, 13) *)
Definition P_WDHN_OFF_r2 : Z := 280.

Definition want_def_mP_r2 : MD PState bptr DslZlib.zt DslZlib.zobj (option ZArmsGen.defh) := ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps.

(** what want_def may write at / above SPF: V, and the hn word when one is passed (A_wantdefO_stmt.v l.87) *)
Definition hnWinO_r2 (F : actxP) (hn : Z) (a : Z) : Prop :=
  winVP F a \/ (hn <> 0 /\ hn <= a < hn + 8).

Section WantDefSiteOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the site's post (A_wantdefO_stmt.v l.101, wdA_postO) *)
  Definition wdA_postO_r2 (F : actxP) (d : DS) (m : mem) (hn : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : option ZArmsGen.defh * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc) (pv : Z),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc'
        /\ MemInvPc librep hp F d' st' m' c'
        /\ presP F (hnWinO_r2 F hn) m m'
        /\ dinv d' /\ mf 6 d d'
        /\ (hn <> 0 -> exists w', rw_cells psegs m' hn [C8 w']
                                  /\ match w with Some (_, hnv, _, _) => w' = wz hnv | None => True end)
        /\ match w with
           | None => pv = 0
           | Some (slot, hnv, z, ds) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
           end.

  (** THE SITE: want_def(V = SPF + P_V_OFF, hn) called from an inlined arm at sp = SPF, the relation opened at [m]
      (A_wantdefO_stmt.v l.142, the conjuncts of MemInvPc listed one by one as there) *)
  Definition want_def_site_stmtO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
      (hn : Z)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZD_TICKS_P_r2 < 2^31 -> d_out_bytes d + 239 < 2^63 ->
    (hn = 0 \/ (hn = ac_sp F + P_WDHN_OFF_r2 /\ exists w0, rw_cells psegs m hn [C8 w0])) -> frm0 fc ->
    implM psegs (want_def_mP_r2 d) st
      (wdA_postO_r2 F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
               (wz (ac_sp F + P_V_OFF)) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_WANT_DEF_r2) fc None m (seg_rom psegs)).
End WantDefSiteOr2.

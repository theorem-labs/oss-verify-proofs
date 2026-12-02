(*                              SITE want_inf_site_stmtO_r2 (        R3, R7,    ), from 11-15 D17b/DP/Sp/A_wantinfO_stmt.v
   l.94-159 (wiA_postO, want_inf_site_stmtO; the window A_wantdefO_stmt.v l.87 hnWinO), carried to r2 (api r2 fa6ddf48, PLAIN
   pin            , vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP}). Proof owner:         Use as a Section Hypothesis named
   want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
   Changes from the 11-15 text, and only these:
   - the representation is the FREE librep / hp (R7): the 11-15 premise [librepPx srep_def srep_inf trep tfp m d (pws c) LA LBL HA]
     is [librep m d (pws c) LA LBL] (no HA binder), vm_rel hpP is vm_rel hp, the post's MemInvPc is over librep / hp;
   - the r2 frame (Tr2/PSpFrame: V = SPF + 520) and the r2 hn out-cell: every want_inf call of r2's target_run is
     [add a0,sp,520 ; li a1,0] or [sd zero,280(sp) ; add a0,sp,520 ; add a1,sp,280] (9 call sites: target_run+0x668, +0x998,
     +0xb34, +0xbc8, +0xcb8, +0xdd8, +0xfc8, +0x105c, +0x10b8), so P_WIHN_OFF = 280 (11-15: 296);
   - want_inf's model is unchanged: dsl.c fa6ddf48 l.678-695 = ZArmsGen.want_inf (dsl_hget K_INF; new_stream; base 8 +
     choice 8; mode choice 5; inflateInit2; note "want_inf wb=%d rc=%d\n"; hput);
   - the 11-15 create-tail statement want_inf_tail_stmtO (A_wantinfO_stmt.v l.121-138) is the PROVER's internal step (it names
     the pending representation, RULING    ) and is not restated here. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** *** image constants of the site *)
Definition P_WANT_INF : Z := AddrP.f_want_inf.
(** schedule ticks inflateInit2_ consumes at most (= ZiStmtDU.ZI_TICKS) *)
Definition ZI_TICKS_P : Z := 1.
(** the arms' hn out-cell: [sd zero,280(sp) ; add a1,sp,280] (4 of the 9 r2 call sites; the other 5 pass NULL) *)
Definition P_WIHN_OFF : Z := 280.

(** what the site may write at / above SPF: V, and the hn word when one is passed (11-15 A_wantdefO_stmt.hnWinO, unchanged) *)
Definition hnWinO (F : actxP) (hn : Z) (a : Z) : Prop :=
  winVP F a \/ (hn <> 0 /\ hn <= a < hn + 8).

Definition want_inf_mP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj (option ZArmsGen.infh) := ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps.

Section WantInfSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the site's post (11-15 wiA_postO over the free librep / hp) *)
  Definition wiA_postO (F : actxP) (d : DS) (m : mem) (hn : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : option ZArmsGen.infh * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(w, d') := r in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc) (pv : Z),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz pv) a1 a2 a3 a4 a5 a6 a7
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc'
        /\ MINVC F d' st' m' c'
        /\ presP F (hnWinO F hn) m m'
        /\ dinv d' /\ mf 1 d d'
        /\ (hn <> 0 -> exists w', rw_cells psegs m' hn [C8 w']
                                  /\ match w with Some (_, hnv, _, _) => w' = wz hnv | None => True end)
        /\ match w with
           | None => pv = 0
           | Some (slot, hnv, z, st) =>
               0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hnv < 2^64
               /\ nthN slot (d_h d') h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}
               /\ nthN slot (pws c') 0 = pv
           end.

  (** THE SITE: want_inf(V = SPF + P_V_OFF, hn) called from an inlined arm at sp = SPF, the relation opened at [m] *)
  Definition want_inf_site_stmtO_r2_stmt : Prop :=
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
    dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZI_TICKS_P < 2^31 -> d_out_bytes d + 239 < 2^63 ->
    (hn = 0 \/ (hn = ac_sp F + P_WIHN_OFF /\ exists w0, rw_cells psegs m hn [C8 w0])) -> frm0 fc ->
    implM psegs (want_inf_mP d) st
      (wiA_postO F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
               (wz (ac_sp F + P_V_OFF)) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_WANT_INF) fc None m (seg_rom psegs)).
End WantInfSiteO.

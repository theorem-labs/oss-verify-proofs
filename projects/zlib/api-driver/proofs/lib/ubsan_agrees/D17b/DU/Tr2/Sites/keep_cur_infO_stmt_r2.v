(*                              SITE keep_cur_infO_stmt_r2, UBSan (DU) TWIN (        R3,    ,    ,    ,    ) of          's
                                         (md5 in                    ), from 11-15 D17b/DP/Sp/A_keepcurO_stmt.v l.62-77
   (keepO_postC) and l.114-140 (keep_cur_infO_stmt, arm 20's KEEP_CUR_INF: Section hypothesis of P_infpushO.v l.1019; the
   11-15 UBSan form is        's KEEP_CUR of D17b/DU/Sp/A10_push.v). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_infO_stmt_r2. Proof owner:        (   ,    ).
   The text is the plain twin's word for word except the UBSan vocabulary: AddrU, DUImg, DU RMalloc* / StdioFiles /
   RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V = SPF + 504); P_KEEP_A and keep's machine state from the published DU
   twin                                       (         ; P_KEEP_A = AddrU.f_keep); zs_curwR from the published DU twin
                                      (imported, not copied).
   WHY (11-15 header): keep's dsl_hput may evict a slot and so kill the stream an arm is pushing (dsl.h fa6ddf48 l.1060-1085
   says so: "IT CAN DESTROY A HANDLE YOU ARE STILL HOLDING"); dsl.c then clears that stream's four cursors: r2 UBSan arm 20
   at target_run+0x10fc .. +0x1108 (sd zero,0(s11) ; sw zero,8(s11) ; sd zero,24(s11) ; sw zero,32(s11)), after the
   [jal keep] at target_run+0x10f8 (          dis/target_run_ubsan.dis). The post adds, at keep's m' and c', the two 11-15
   conjuncts: the four cursor cells at pv are cells, and any m'' that differs from m' only inside them, with them cleared,
   keeps the relation and presP F (winVP F) m m''. PREMISES: du/keep_siteO_stmt_r2's word for word and in its order, then
   the three slot premises. Nothing stronger.
   Use as a Section Hypothesis named keep_cur_infO_stmt_r2 : keep_cur_infO_stmt_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import keep_siteO_stmt_r2 LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD ZArmsD DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section KeepCurInfO.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the keep site's post (du/keep_siteO_stmt_r2.keepO_post, word for word) with TWO MORE CONJUNCTS at its m' and c': the
      stream's four cursor cells at [pv] are cells, and their clear keeps the relation and the window (A_keepcurO_stmt.v
      l.62-77) *)
  Definition keepO_postC_r2 (F : actxP) (d : DS) (m : mem) (LA : list block) (pv : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ MINVC F (snd r) st' m' c'
      /\ presP F (winVP F) m m'
      /\ dinv (snd r) /\ mf 0 d (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)
      (* the two more conjuncts *)
      /\ (exists ni ai no ao : Z, zs_curwR m' pv (Z_to_bv 64 ni) (Z_to_bv 64 ai) (Z_to_bv 64 no) (Z_to_bv 64 ao))
      /\ (forall m'' : mem,
            munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m' m'' -> wmono psegs m' m'' ->
            mem_inv psegs m'' -> zs_curwR m'' pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) ->
            MINVC F (snd r) st' m'' c' /\ presP F (winVP F) m m'').

  (** THE K_INF FORM (arm 20): keep(V, kind, psrc, |bs|) called from an inlined arm at sp = SPF while slot [slot] holds the
      inflate stream at [pv] (A_keepcurO_stmt.v l.114-140) *)
  Definition keep_cur_infO_stmt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block)
           (slot : N) (z : zstrm) (ist : inflate_state) (hn pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      (* the opened relation at m (du/keep_siteO_stmt_r2's premises, word for word) *)
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
      stk psegs m (ac_lo F) (ac_sp F) ->
      dinv d -> d_pc d <= d_fe d ->
      (* the arguments *)
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      (* the pushing stream's slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
      implM psegs (keepD raw_malloc raw_free kind bs d) st
        (keepO_postC_r2 F d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + P_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_A) fc None m (seg_rom psegs)).
End KeepCurInfO.

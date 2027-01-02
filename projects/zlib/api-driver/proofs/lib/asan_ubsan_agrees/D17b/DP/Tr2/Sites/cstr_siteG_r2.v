(*                              SITE cstr_siteG_r2 (        R3,    ,    ;     's word         owner       ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.cstr_siteG_r2. From 11-15 w2 D17b/DP/Sp/A_cstrGO.v l.66-192
   (P_DSL_CSTR, CSTR_CAP, P_CSTR_STACK, csite_common, cstrG_post, cstr_siteG_stmt; Section ACstrGO l.126 with its Section
   hypotheses LR_FRAME l.194, LR_VM l.197 over a librep Variable, and MALLOC l.199), carried to r2 fa6ddf48 PLAIN:
   - the r2 vocabulary Tr2/ArmStmtP / Tr2/PSpFrame (V at SPF + P_V_OFF = SPF + 520);
   - LR_FRAME and LR_VM become the statement's first two premises (as zinl_grantO_r2 / take_siteG_r2 do): GENERIC in its
     representation, so an arm may take [forall R, cstr_siteG_r2_stmt R hp] and run it at a pinned relation
     (sites/LibRepPin_r2; lead's word (2)). MALLOC (rmalloc_stmt, a library statement) stays the PROOF's hypothesis
     (       discharges it from RF_malloc_spec.rmalloc_spec), not a premise;
   - P_ZALLOC_STACK from sites/dsl_zalloc_spec_r2 (DP, the dsl_zalloc FUNCTION r2 dsl_cstr calls); zgrow_c from
     sites/zinl_grantO_r2; zgrant from sites/zinl_mallocO_r2; take_vmc from D17b/DP/Tr2/Sp/P_take (   ; 11-15 P_take.v l.31);
     takeD from ArmD/A26D; dkeep from D17b/DP/Tr2/Sp/PA_model; rblock_range from D17b/DP/RMalloc_iface; rpres from
     D17b/DP/Sp/PSpPres (all by their own names,    ).
   r2 dsl_cstr is the 11-15 code: dsl_cstr+0x0 add sp,sp,-48 ; +0x18 li a1,128 ; +0x20 jal dsl_take (len at sp + 8) ; +0x44
   jal dsl_zalloc (len + 1) ; +0x6c j memcpy (granted, len > 0) ; +0x84 ret. r2 callers: arm 8's name and comment
   (target_run+0x3778, +0x3a70: add a0,sp,520 ; jal dsl_cstr, at sp = SPF). STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_model P_take.   (* dkeep ; take_vmc (    homes) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DSL_CSTR_r2 : Z := AddrP.f_dsl_cstr.
(** the cap the image's dsl_cstr holds as a literal (dsl_cstr+0x18 li a1,128) *)
Definition CSTR_CAP : N := 128.
(** the stack dsl_cstr needs below the call sp: its 48-byte frame, then the deeper of dsl_take (32) and dsl_zalloc *)
Definition P_CSTR_STACK : Z := 48 + P_ZALLOC_STACK.

Section ACstrGOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** what every outcome leaves (A_cstrGO.v l.133, word for word) *)
  Definition csite_common (F : actxP) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegs m' /\ stk psegs m' (ac_lo F) sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
    /\ presP F (winVP F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m m'.

  (** the site's post (A_cstrGO.v l.145, word for word). [dt] / [ct] = the model's state and V's record after the cursor
      step (the take). Refused: NULL, everything at the entry lists. Granted: the string [bs] (the slice's bytes and the
      NUL) fills the payload of the fresh block (p, A, 16 + |bs|), which heads the arena list; the relation is still that
      of [dt] over [LA] *)
  Definition cstrG_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : option (list Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      let dt := snd (takeD CSTR_CAP d) in
      let ct := take_vmc c (to_bytes (d_prog d)) (Z.of_N CSTR_CAP) in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
        ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ csite_common F st st' dt LA LBL sp m m' errv'
        /\ vm_rel hp (ac_pay F) (ac_cfg F) dt ct /\ vm_wf dt /\ dkeep d dt /\ mf 0 d dt /\ dinv dt
        /\ match r with
           | (None, d') => d' = dt /\ a0 = wz 0 /\ VAT psegs m' (ac_sp F + P_V_OFF) ct
                           /\ arena_chain psegs m' (mv_arena ct) (d_arena dt) LA /\ scratch_ok m' dt LA
                           /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' dt (pws ct) LA LBL
           | (Some bs, d') => exists (p : bptr) (A : Z),
               d' = zgrant dt p (16 + zlength bs) /\ a0 = wz (A + 16) /\ rblock_range A (16 + zlength bs)
               /\ d_live dt + (16 + zlength bs) <= 4194304
               /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c ct A (16 + zlength bs))
               /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c ct A (16 + zlength bs)) /\ vm_wf d'
               /\ arena_chain psegs m' A (d_arena d') ((p, A, 16 + zlength bs) :: LA) /\ scratch_ok m' d' ((p, A, 16 + zlength bs) :: LA)
               /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + zlength bs) :: LA) ++ LBL) m' /\ librep m' dt (pws ct) LA LBL
               /\ rw_cells psegs m' (A + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)]
               /\ 1 <= zlength bs <= 129 /\ Forall (fun v => 0 <= v < 256) bs /\ In 0 bs
           end.

  (** THE STATEMENT: dsl_cstr(V) at the call sp, the relation opened at [m]; the two laws of the representation first
      (A_cstrGO.v l.194, l.197 as premises); the rest A_cstrGO.v l.173, word for word *)
  Definition cstr_siteG_r2_stmt : Prop :=
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
       d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) (sp : Z)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) sp -> ac_lo F + P_CSTR_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    dinv d -> frm0 fc ->
    implM psegs (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz CSTR_CAP d) st
      (cstrG_post F d st c LA LBL m sp x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
      (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_CSTR_r2) fc None m (seg_rom psegs)).
End ACstrGOr2.

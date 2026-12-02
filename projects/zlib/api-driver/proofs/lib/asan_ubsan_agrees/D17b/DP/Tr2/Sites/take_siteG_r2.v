(*                              SITE take_siteG_r2 (        R3,    ,    ;     's word         owner       ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.take_siteG_r2. From 11-15 w2 D17b/DP/Sp/A_takeGO.v l.51-114
   (P_TAKE_STACK, take_outO, takeW_G, takeG_post, take_siteG_stmt; Section ATakeGO l.63 with its Section hypotheses LR_FRAME
   l.67 and LR_VM l.70 over a librep Variable), carried to r2 fa6ddf48 PLAIN:
   - the r2 vocabulary Tr2/ArmStmtP / Tr2/PSpFrame (V at SPF + P_V_OFF = SPF + 520);
   - LR_FRAME and LR_VM become the statement's first two premises (as zinl_grantO_r2 does), so the statement is GENERIC in
     its representation: an arm may take it as [forall R, take_siteG_r2_stmt R hp] (lead's word (2)) and run it at a pinned
     relation (sites/LibRepPin_r2);
   - take_outO over the r2 bands an inlined arm may write (Tr2/ArmStmtP.winArmP without V): [SPF, SPF + P_BAND_OFF), the
     op spill word [SPF + P_HN_OFF, SPF + P_PRIME_OFF), the line band [SPF + P_S_OFF, SPF + P_V_OFF), the locals
     [SPF + P_LOCALS_OFF, SPF + P_SAVES_OFF) (11-15: [SPF, +96), [SPF + 288, + 536), [SPF + 1184, + 1240));
   - the model vocabulary by its r2 homes: take_vmc = D17b/DP/Tr2/Sp/P_take (           's port for        /       ,    ; the
     11-15 P_take.v l.31), dkeep = D17b/DP/Tr2/Sp/PA_model (      ), mf = DslSpec/ArmKitP.
   dsl_take's code is the 11-15 code at the same offsets (r2 dsl_take+0x0 add sp,sp,-32 .. one call of dsl_u16 at +0x20).
   r2 callers: arm 8's extra field (target_run+0x3694 add a2,sp,1168 ; jal dsl_take: OA = SPF + 1168, a locals word).
   Use as a Section Hypothesis named take_siteG_r2 : forall R, take_siteG_r2_stmt R hp (or at librep). STATEMENT ONLY. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_model P_take.   (* dkeep ; take_vmc (    homes) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DSL_TAKE_r2 : Z := AddrP.f_dsl_take.
Definition P_TAKE_STACK : Z := 32.

(** the out word is one of the arm's own words of target_run's frame, outside V and the constant bands (r2 winArmP) *)
Definition take_outO (F : actxP) (OA : Z) : Prop :=
  OA mod 8 = 0
  /\ ((ac_sp F <= OA /\ OA + 8 <= ac_sp F + P_BAND_OFF)
      \/ (ac_sp F + P_HN_OFF <= OA /\ OA + 8 <= ac_sp F + P_PRIME_OFF)
      \/ (ac_sp F + P_S_OFF <= OA /\ OA + 8 <= ac_sp F + P_V_OFF)
      \/ (ac_sp F + P_LOCALS_OFF <= OA /\ OA + 8 <= ac_sp F + P_SAVES_OFF)).

Section ATakeGOr2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the site's memory footprint: V's cursor word, the out word, take's 32 bytes below sp *)
  Definition takeW_G (F : actxP) (sp OA : Z) : list (Z * Z) :=
    [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (OA, OA + 8); (sp - 32, sp)].

  (** the site's post (A_takeGO.v l.83, word for word) *)
  Definition takeG_post (F : actxP) (sp OA : Z) (cap : N) (d : DS) (c : vmc) (m : mem) (frame : list cell)
      (x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (x1 : word) (st : PState) : list Z * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(lit, d') := r in
      exists (y1 y11 y12 y13 y14 : word) (m' : mem) (pa : Z),
        ms' = MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pa) y11 y12 y13 y14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ st' = st
        /\ MemInvPc librep hp F d' st m' (take_vmc c (to_bytes (d_prog d)) (Z.of_N cap))
        /\ dkeep d d' /\ mf 0 d d' /\ dinv d'
        /\ zlength lit <= Z.of_N cap /\ Forall (fun b => 0 <= b < 256) lit
        /\ rw_cells psegs m' OA [C8 (wz (zlength lit))]
        /\ (0 < zlength lit ->
              ac_pay F <= pa /\ pa + zlength lit <= ac_pay F + zlength (d_prog d) /\ bytes_at psegs m' pa (to_bytes lit))
        /\ rw_cells psegs m' sp frame
        /\ munch (takeW_G F sp OA) m m' /\ wmono psegs m m'
        /\ presP F (fun a => winVP F a \/ OA <= a < OA + 8) m m'.

  (** THE STATEMENT: dsl_take(V, cap, OA) at the call sp, the relation packaged at [m]; the two laws of the representation
      first (A_takeGO.v l.67, l.70 as premises) *)
  Definition take_siteG_r2_stmt : Prop :=
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
       d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
    forall (F : actxP) (sp OA : Z) (cap : N) (d : DS) (st : PState) (m : mem) (c : vmc) (frame : list cell) (junk : word)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 8 = 0 -> ac_lo F + P_TAKE_STACK <= sp ->
    Z.of_N cap <= 65535 ->
    rw_cells psegs m OA [C8 junk] -> take_outO F OA ->
    implM psegs ((DslPrimD.dsl_take DslZlib.Lz cap : MD PState bptr DslZlib.zt DslZlib.zobj (list Z)) d) st
      (takeG_post F sp OA cap d c m frame x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                  FR fc x1 st)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz (Z.of_N cap)) (wz OA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_TAKE_r2) fc None m (seg_rom psegs)).
End ATakeGOr2.

(*                              DU SITE dcopy_call_site_r2 (        R3, R7,    ,    ,    ,    ,    ,    ; owner         zlib call
   sites), the UBSan (DU) twin of the published plain                                    (         , md5         ) and the deflate
   twin of the published DU                                       (         , md5         ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dcopy_call_site_r2. The deflateCopy call of ARM 12 (OP_DEF_COPY)
   at its call site, over the FREE librep / hp, with    's pending representation.
   11-15             plain twin's (w2 plain text                       l.440-450 PA_grow2.minvc_close_grow2P, l.453-500 LibRepP
   slot facts, l.502-539 ZD_COPY = D17b/DP/Zd/ZdStmt2DP.v l.370 deflateCopy_stmtP, l.540-590 the closing of the call's post,
   l.596-606 A_pendCP.pend_close, l.654-660 A_pendCP.plain_close); the UBSan 11-15 route the same steps (D17b/DU/Sp/A12.v l.1-8:
   the grant packaged by A_pendG.minvc_close_grow2, then the copy tail c12_tail_stmt).
   The text is du/icopy_call_site_r2's word for word except, and only: K_DEF / ZO_def / deflate_state for K_INF / ZO_inf /
   inflate_state; Api14.deflateCopy14_m for Api14.inflateCopy14_m; P_DEFLATECOPY = AddrU.f_deflateCopy for P_INFLATECOPY;
   ZD_TICKS = 5 for ZI2_TICKS = 2 (as the plain dcopy twin; 11-15                       l.86); the names (dcopy_post,
   dcopy_call_site_r2_stmt); and [zinl_grantP] is NOT restated: it is du/icopy_call_site_r2's (one definition,    ).
   r2 UBSan code (symbol + offset, my dis/target_run_u.dis): arm 12 calls deflateCopy at target_run+0x96c (jal deflateCopy),
   return target_run+0x970, with a0 = s0 = A + 16 (dsl_zalloc's zeroed 112 bytes), a1 = s1 = the source's word, s10 = 2,
   sp = SPF; the statement is generic in ra (any even ra) and in the callee-saved registers, as the twins.
   Use: [Hypothesis dcopy_call_site_r2 : dcopy_call_site_r2_stmt librep hp.] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 PendRep_r2 icopy_call_site_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** deflateCopy's entry (r2 AddrU) *)
Definition P_DEFLATECOPY : Z := AddrU.f_deflateCopy.
(** schedule ticks deflateCopy consumes at most (11-15                       l.86; as the plain twin) *)
Definition ZD_TICKS : Z := 5.

Section DcopyCallSite.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post at deflateCopy's return: [dg] the granted D-state the call starts from, [m] its memory, [cg] V's cell record,
      [z] the source's z_stream scalars (the copy is filed as ZO_def z dd), [hnv] the handle size, [pd] the copy's word *)
  Definition dcopy_post (F : actxP) (dg : DS) (m : mem) (cg : vmc) (z : zstrm) (hnv pd : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : (option deflate_state * Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d1) := r in let '(od, rcv) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= rcv < 2^31
        /\ dinv d1 /\ mf ZD_TICKS dg d1
        /\ presP F (winVP F) m m'
        /\ (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
        /\ match od with
           | Some dd => rcv = Z_OK
                        /\ exists (P : mem -> DS -> list Z -> list block -> list block -> Prop) (nb : list (N * (bptr * Z))),
                             pend_laws librep hp P K_DEF (ZO_def z dd) pd hnv nb /\ MemInvPc P hp F d1 st' m' cg
           | None => rcv <> Z_OK /\ MemInvPc librep hp F d1 st' m' cg
           end.

  (** THE SITE: deflateCopy(A + 16, pv) at sp = SPF after arm 12's dsl_zalloc granted the 128-byte block at [A]
      (zinl_grantP with n = 112, entry memory [m0] / state [st0], granted memory [m] / state [st]), the source stream in slot
      [slot] of [d] at word [pv] *)
  Definition dcopy_call_site_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st0 st : PState) (m0 m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (p : bptr) (A pv hnv : Z) (slot : N) (z : zstrm) (ds : deflate_state)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      zinl_grantP librep hp F d st0 c LA LBL m0 (ac_sp F) 112 st m errv p A ->
      PCONSTS_any F m ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
      ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZD_TICKS < 2^31 ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) (zgrant d p (16 + 112))) st
        (dcopy_post F (zgrant d p (16 + 112)) m (zgrow_c c A (16 + 112)) z hnv (A + 16)
                    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (A + 16)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATECOPY) fc None m (seg_rom psegs)).
End DcopyCallSite.

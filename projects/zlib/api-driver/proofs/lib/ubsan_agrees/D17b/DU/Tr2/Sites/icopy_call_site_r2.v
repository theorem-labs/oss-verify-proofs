(*                              DU SITE icopy_call_site_r2 (        R3, R7,    ,    ,    ,    ,    ; owner         zlib call
   sites), the UBSan (DU) twin of the published plain                                    (         , md5 in                    ).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.icopy_call_site_r2. The inflateCopy call of ARM 23 (OP_INF_COPY)
   at its call site, over the FREE librep / hp, with    's pending representation.
   11-15             plain twin's (w2 plain text                       l.442-458 minvc_close_grow2P, l.465-495 LibRepP slot facts,
   l.496-522 ZI_COPY = D17b/DP/Zi/ZiStmt2DP.v l.365 inflateCopy_stmtP, l.523-562 the closing of the call's post, l.574-586
   A_pendCP.pend_close, l.638-647 A_pendCP.plain_close), the UBSan 11-15 route the same steps (D17b/DU/Sp/U_copy.v l.1-7: the
   grant packaged by A_pendG.minvc_close_grow2, then the copy tail).
   The text is the plain twin's word for word except:
   - the image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface) and the r2 UBSan vocabulary
     D17b/DU/Tr2/{PSpFrame, ArmStmtP} (V = SPF + P_V_OFF = SPF + 504);
   - the grant: the r2 UBSan pin CALLS dsl_zalloc (the plain pin inlines it), so the pre's grant facts come from the DU site
     du/zalloc_siteA_r2 (its zallocA_post, true case); [zinl_grantP] is defined here with the plain zinl_grantO_r2.v l.65-74
     body word for word, over du/zalloc_siteA_r2's zsite_common / zgrow_c and du/dsl_zalloc_spec_r2's zgrant (the plain
     zinl_grantO_r2 has no DU twin: nothing on the UBSan pin inlines the alloc);
   - pend_laws from du/PendRep_r2 (      ); inflateCopy's entry AddrU.f_inflateCopy.
   r2 UBSan code (symbol + offset): arm 23 calls inflateCopy at target_run+0x1994 (jal inflateCopy), return target_run+0x1998,
   with a0 = s0 = A + 16 (dsl_zalloc's zeroed 112 bytes), a1 = s1 = the source's word, s10 = 2, sp = SPF; the statement is
   generic in ra (any even ra) and in the callee-saved registers, as the plain twin. ZI2_TICKS = 2 as the plain twin
   (11-15 D17b/DP/Zi/ZiStmt2DP.v l.68; the same model zliftD row).
   Use: [Hypothesis icopy_call_site_r2 : icopy_call_site_r2_stmt librep hp.] *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 PendRep_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** inflateCopy's entry (r2 AddrU) *)
Definition P_INFLATECOPY : Z := AddrU.f_inflateCopy.
(** schedule ticks inflateCopy consumes at most (11-15                        l.68; as the plain twin) *)
Definition ZI2_TICKS : Z := 2.

Section IcopyCallSite.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the granted outcome of dsl_zalloc as an arm holds it (plain zinl_grantO_r2.v l.65-74, body word for word; on the UBSan
      pin it is du/zalloc_siteA_r2's zallocA_post, true case, without the register file) *)
  Definition zinl_grantP (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (st' : PState) (m' : mem) (errv' : word) (p : bptr) (A : Z) : Prop :=
    zsite_common F st st' d LA LBL sp m m' errv'
    /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
    /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A (16 + n))
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d p (16 + n)) (zgrow_c c A (16 + n)) /\ vm_wf (zgrant d p (16 + n))
    /\ arena_chain psegs m' A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA)
    /\ scratch_ok m' (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA)
    /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
    /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].

  (** the post at inflateCopy's return: [dg] the granted D-state the call starts from, [m] its memory, [cg] V's cell record,
      [z] the source's z_stream scalars (the copy is filed as ZO_inf z dd), [hnv] the handle size, [pd] the copy's word *)
  Definition icopy_post (F : actxP) (dg : DS) (m : mem) (cg : vmc) (z : zstrm) (hnv pd : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : (option inflate_state * Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d1) := r in let '(od, rcv) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ -2^31 <= rcv < 2^31
        /\ dinv d1 /\ mf ZI2_TICKS dg d1
        /\ presP F (winVP F) m m'
        /\ (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
        /\ match od with
           | Some dd => rcv = Z_OK
                        /\ exists (P : mem -> DS -> list Z -> list block -> list block -> Prop) (nb : list (N * (bptr * Z))),
                             pend_laws librep hp P K_INF (ZO_inf z dd) pd hnv nb /\ MemInvPc P hp F d1 st' m' cg
           | None => rcv <> Z_OK /\ MemInvPc librep hp F d1 st' m' cg
           end.

  (** THE SITE: inflateCopy(A + 16, pv) at sp = SPF after arm 23's dsl_zalloc granted the 128-byte block at [A]
      (zinl_grantP with n = 112, entry memory [m0] / state [st0], granted memory [m] / state [st]), the source stream in slot
      [slot] of [d] at word [pv] *)
  Definition icopy_call_site_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st0 st : PState) (m0 m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (p : bptr) (A pv hnv : Z) (slot : N) (z : zstrm) (ist : inflate_state)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      zinl_grantP F d st0 c LA LBL m0 (ac_sp F) 112 st m errv p A ->
      PCONSTS_any F m ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
      ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      dinv d -> d_pc d <= d_fe d -> d_alloc_n d + ZI2_TICKS < 2^31 ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) (zgrant d p (16 + 112))) st
        (icopy_post F (zgrant d p (16 + 112)) m (zgrow_c c A (16 + 112)) z hnv (A + 16)
                    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (A + 16)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATECOPY) fc None m (seg_rom psegs)).
End IcopyCallSite.

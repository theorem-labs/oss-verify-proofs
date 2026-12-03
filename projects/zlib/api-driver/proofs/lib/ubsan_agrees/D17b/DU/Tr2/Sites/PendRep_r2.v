(*                           SITE FILE               (          ,    , R3; owner       ) = the UBSan (DU) twin of                            (        ), module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2: the same text over         (AddrU, DUImg, DU RMalloc*, DU RDriver_iface,        PSpFrame + ArmStmtP; V = SPF + P_V_OFF = 504); P_DSL_HPUT_r2 = AddrU.f_dsl_hput. 11-15 sources as in the DP file (A_hputLP.v               ; the UBSan 11-15 kill premises                 l.520). *)
(*                           SITE FILE PendRep_r2 (RULING    , R3, R7; owner       ): [pend_laws] (the laws of a PENDING
   representation P, i.e. the library view between a successful init / copy call and the dsl_hput that files the new stream) and
   the dsl_hput site over it, [hput_siteL_stmt_r2]. 11-15 sources (w2 readable texts): D17b/DP/Sp/A_hputLP.v l.70 (librepPend),
   l.85 (hputL_post), l.99 (hput_siteL_stmt), l.124-l.305 (the laws its proof uses: librepPend_frame / _vm, slot_factsA's
   lr_kinds_ok, lrx_clear, file_pend, AM_KILL_DEFX / AM_KILL_INFX l.313-316); field shapes from D17b/DP/Tr2/ArmStmtP.v
   (lr_frame l.345, lr_vm l.354, lr_clear l.358, lr_kinds l.388, am_kill_def / am_kill_inf l.402-405).
   r2 changes: (1) the vocabulary is D17b/DP/Tr2/ArmStmtP (V at ac_sp F + P_V_OFF = + 520, not + 536); (2)      the concrete
   [librepPend o pv n nb] (over the 11-15 librepPx) becomes ANY P with [pend_laws librep hp P kind o pv n nb]; the 11-15 last
   premise (dsk_blk of a K_DEF stream, A_hputLP l.107) and librepPend's own conjuncts move into [pend_laws] (the filing law
   [pl_file] and [pl_pv]); [nb] is kept in the signature for the call sites' shape (   ) and no law below constrains it.
   At P := the 11-15 librepPend (plus dsk_blk) each law is the 11-15 fact named above;        /        prove that instance.
   dsl_hput in the r2 plain pin is the 11-15 code word for word (40 instructions; jal dsl_hclear at dsl_hput+0x60, so the
   destructors return to dsl_hput+0x64).
   USE: a segment takes  hput_siteL_r2 : hput_siteL_stmt_r2 librep hp  as a Section Hypothesis (the 11-15 HPUT), and reads
   P's frame and vm laws for note_siteG_r2 from the record: pl_frame / pl_vm (the lr_frame / lr_vm shapes). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST: zkillD_defP / zkillD_infP *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD zkillD_defP zkillD_infP : Z -> option DslZlib.zobj -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit).

(** dsl_hput's entry (AddrP name; r2 table) *)
Definition P_DSL_HPUT_r2 : Z := AddrU.f_dsl_hput.
(** the inlined dsl_choice byte on the D-side (11-15 ArmD/A26D.u8D / DP/Sp/P_vop_lib.u8D, same body) *)
Definition u8D_r2 (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
(** the handle dsl_hput files (A_hputLP.hput_e, same body) *)
Definition hput_e_r2 (kind : Z) (o : DslZlib.zobj) (n : Z) : handle DslZlib.zobj := {| h_kind := kind; h_p := Some o; h_n := n |}.

Section PendRepR2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** THE PENDING LAWS of a representation [P] holding the not-yet-filed library stream [o] (kind [kind], z_stream at word [pv],
      handle size [n], grants [nb]) *)
  Record pend_laws (P : mem -> DS -> list Z -> list block -> list block -> Prop)
      (kind : Z) (o : DslZlib.zobj) (pv n : Z) (nb : list (N * (bptr * Z))) : Prop := mkPendLaws {
    (* librepPend's word range (A_hputLP l.76) *)
    pl_pv : 0 < pv < 2^64;
    (* frame: the lr_frame shape (A_hputLP.librepPend_frame l.132) *)
    pl_frame : forall m m' d ps LA LBL, P m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> P m' d ps LA LBL;
    (* the spine's / the choice byte's D-state updates: the lr_vm shape (A_hputLP.librepPend_vm l.147) *)
    pl_vm : forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
        d_arena d' = d_arena d -> P m d' ps LA LBL;
    (* a slot's kind and payload agree: the lr_kinds shape (slot_factsA over lr_kinds_ok, A_hputLP l.352) *)
    pl_kinds : forall m d ps LA LBL e, P m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv0, hp (h_p e) pv0 /\ 0 <= pv0 < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs));
    (* clearing dsl_hput's victim slot when it holds no library payload: the lr_clear shape (lrx_clear, A_hputLP l.415) *)
    pl_clear : forall m d ps LA LBL i, P m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        P m (hclr i d) (set_nthN i ps 0) LA LBL;
    (* KILL SURVIVAL: the destructor of ANOTHER slot's library stream (dsl_hput's victim, entered from dsl_hclear's tail jump)
       keeps the pending view: kill_stmtP over P (AM_KILL_DEFX / AM_KILL_INFX at the instance, A_hputLP l.313-316) *)
    pl_kill_def : forall F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        kill_stmtP P hp P_DEFLATE_END (zkillD_defP z ds) pv' F i d;
    pl_kill_inf : forall F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        kill_stmtP P hp P_INFLATE_END (zkillD_infP z st) pv' F i d;
    (* FILING: the pending stream put in an EMPTY slot [i] with word [pv] is the ordinary representation (file_pend, A_hputLP l.211) *)
    pl_file : forall m d ps LA LBL i, P m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        librep m (sd_h d (set_nthN i (d_h d) (hput_e_r2 kind o n))) (set_nthN i ps pv) LA LBL
  }.

  (** the post (A_hputLP.hputL_post l.85 over librep): the stream filed in slot [slot] (dsl_hput's choice), dsl_hclear's victim
      killed first ([dk]: the kill's D-state), the ordinary invariant over librep, the new slot's word = [pv] *)
  Definition hputL_post_r2 (F : actxP) (d : DS) (m : mem) (sp : Z) (frame : list cell) (kind : Z) (o : DslZlib.zobj) (pv n : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : N * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvPc librep hp F d' st' m' c' /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m'
        /\ slot = Z.to_N (fst (u8D_r2 d) mod 16)
        /\ kill_frame (hclr slot (snd (u8D_r2 d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_e_r2 kind o n)) /\ dinv d'
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv.

  (** THE SITE: dsl_hput(&V, kind, s = pv, n) of the pending library stream [o] from inside an arm (frame [frame] at [sp]), for
      ANY pending view [P] with [pend_laws]; the destructors are P's own ([pl_kill_def] / [pl_kill_inf]) *)
  Definition hput_siteL_stmt_r2 : Prop :=
    forall (P : mem -> DS -> list Z -> list block -> list block -> Prop) F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (pv n : Z)
      (nb : list (N * (bptr * Z))) (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pend_laws P kind o pv n nb ->
    pactx_ok F -> MemInvPc P hp F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st0, o = ZO_inf z st0)) ->
    0 <= n < 2^64 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLDP kind (Some o) n d) st
      (hputL_post_r2 F d m sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz kind) (wz pv) (wz n) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT_r2) fc None m (seg_rom psegs)).
End PendRepR2.

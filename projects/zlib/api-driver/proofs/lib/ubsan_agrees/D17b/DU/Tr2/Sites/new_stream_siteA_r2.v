(*                              DU SITE new_stream_siteA_r2 (        R3,    ,    ,    ; UBSan-only: the r2 PLAIN pin inlines
   new_stream into the arms; module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2). Proof owner:       
   (malloc wrappers incl. dsl_zalloc; agreed       , shape of the granted post as        asked: MemInvPc (librepG librep) hp).
   11-15 sources: the 11-15 UBSan dsl_step had new_stream INLINED, so there is no 11-15 new_stream lemma; this site packages
   (a) the 11-15 UBSan dsl_zalloc call site D17b/DU/Sp/A_sites.v l.168 zalloc_siteA (its r2 form: du/zalloc_siteA_r2,          ,
   whose five premises this statement takes in the same order) at n = SIZEOF_z_stream (112), and (b) the 11-15 hook stores
   walked inline (11-15 UBSan D17b/DU/Sp/A3_head.v a3_ns_fill / A14.v's new_stream rows; the cells they leave are 11-15
   D17b/DU/Zi/ZiStmtDU.v:91 fresh_zstream_cells'), with the representation in       's grant form (du/LibRepGrant_r2, 11-15
   D17b/DP/Sp/A_pendGP.v:41 librepGP). The model action is the arms' own term (ZArmsGen.v l.70: new_stream is the abbreviation
   [dsl_zalloc Lz SIZEOF_z_stream]).
   r2 UBSan code (objdump, function-relative): new_stream+0x0..+0x58: frame 16 (ra +8); jal dsl_zalloc (a1 = 112) at
   new_stream+0xc (ra new_stream+0x10); NULL -> return 0; the UBSan alignment guard on s (andi 7 -> unimp at +0x58);
   lbu fa_ready (dsl.c's static, the fa_ready cell AddrU.d_fa_ready); zalloc := fa_ready ? fa_zalloc_hook : 0, zfree :=
   fa_ready ? fa_zfree_hook : 0 (neg / and masks); sd zalloc at s+64, zfree at s+72, zero at s+80 (opaque); return s.
   dsl.c fa6ddf48 l.603-610 (new_stream), l.425-426 (alloc_fn / free_fn). The fa_ready premise is arm_machP's lr_fa_ready
   shape (the arm takes it as LR_FA_READY by    ). Callers on r2 UBSan at sp = SPF, a0 = SPF+504: arm 3 and arm 14
   (target_run+0x2148, ra target_run+0x214c).
   Vocabulary of the post's cells: fresh_zstream_cells' of the r2 DU port of 11-15 ZiStmtDU (    path D17b/DU/Tr2/Sp/ZiStmtDU,
         ), written against that real name (   ); this file compiles once that port is built in       
   GENERALIZED                   (the     's        at          's request,     style; republished by    , old         ): the
   UBSan want_def / want_inf call new_stream at sp = SPF - 80 inside their own 80-byte frames, so the site is stated for ANY caller
   sp <= SPF (16-aligned, room for new_stream's 16 bytes + ZALLOC_STACK above ac_lo F) with the caller's frame [sp, SPF + P_V_OFF)
   preserved, in du/zalloc_siteA_r2's form; arms 3 and 14 instantiate sp := SPF. Nothing else changed.
   USE: [Hypothesis new_stream_siteA_r2 : new_stream_siteA_r2_stmt librep hp.] in a Section with Context {rc : runConstT}. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU.   (* fresh_zstream_cells' (      's r2 DU port) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** new_stream's entry (AddrU name; r2 UBSan table) *)
Definition U_NEW_STREAM : Z := AddrU.f_new_stream.

Section NewStreamSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post at new_stream's return to its caller (at [sp]: SPF for arms 3 / 14, SPF - 80 inside want_def's / want_inf's frame):
      refused -> a0 = 0 and the relation unchanged; granted -> a0 = the fresh head block's payload A + 16, the D-state [zgrant], V's
      arena/live grown, the representation in the grant form (librep at the pre-grant state [d] over the pre-grant arena list), the
      fresh z_stream cells (zero, the two hooks, opaque 0) at A + 16; the caller's frame cells [sp, SPF + P_V_OFF) intact
      (du/zalloc_siteA_r2.zsite_common's clause) *)
  Definition new_streamA_post (F : actxP) (d : DS) (st : PState) (c : vmc) (m : mem) (sp : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegs)
      /\ ps_so st' = ps_so st
      /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
      /\ presP F (winVP F) m m'
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ MemInvPc librep hp F d st' m' c
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + 112) /\ a0 = wz (A + 16) /\ rblock_range A (16 + 112) /\ d_live d + (16 + 112) <= 4194304
             /\ MemInvPc (librepG librep) hp F d' st' m' (zgrow_c c A (16 + 112))
             /\ rw_cells psegs m' (A + 16) ZiStmtDU.fresh_zstream_cells'
         end.

  (** THE SITE: new_stream(&V) called at ANY 16-aligned [sp] with sp <= SPF and room for new_stream's 16-byte frame plus
      dsl_zalloc's (du/zalloc_siteA_r2's form: its premises take sp); arms 3 and 14 call it at sp = SPF, want_def / want_inf at
      SPF - 80 *)
  Definition new_stream_siteA_r2_body : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
    rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->     (* fa_ready = 1 (arm_machP.lr_fa_ready's shape) *)
    ac_lo F + 16 + ZALLOC_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream d) st
          (new_streamA_post F d st c m sp x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz U_NEW_STREAM) fc None m (seg_rom psegs)).
End NewStreamSiteA.

(** the closed statement: the premises of du/zalloc_siteA_r2_stmt (its 11-15 Section hypotheses LR_FRAME, LR_VM, LR_ARENA,
    MALLOC, TW), in the same order, so the proof goes through that site *)
Definition new_stream_siteA_r2_stmt {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlib.zobj -> Z -> Prop) : Prop :=
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
  (forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
     d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
  rmalloc_stmt -> towrite_stmt ->
  @new_stream_siteA_r2_body rc librep hp.

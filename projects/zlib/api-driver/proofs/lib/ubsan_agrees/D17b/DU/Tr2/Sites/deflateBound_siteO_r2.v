(*                              SITE deflateBound_siteO_r2, UBSan (DU) TWIN (        R3, R7,    ,    ,    ,    ) of
                                         (         , md5                                 ; 11-15 source D17b/DP/Zd/ZdStmtDP.v l.197-215 at a K_DEF slot
   of librepP, as used by D17b/DP/Sp/P_dquery.v l.562-576). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.
   deflateBound_siteO_r2. Changes from the plain twin, and nothing else: the image modules and vocabulary (AddrU, DUImg,
   DU RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP}). r2 UBSan call:
   target_run+0x738 jal deflateBound with a0 = s0 = the stream, a1 = s1 = slen (arm 11). The header-NUL premise is carried
   word for word (the arm discharges it from LibRepGz_r2.LR_GZNUL_r2, image free, used as it stands). Proof owner:        
   Use as a Section Hypothesis named deflateBound_siteO_r2 : deflateBound_siteO_r2_stmt librep hp.
   The plain twin's own header follows (it describes the PLAIN pin). STATEMENT ONLY. *)
(*                              SITE deflateBound_siteO_r2 (        R3, R7,    ,    ), a DERIVED call site: the 11-15 proof of
   arm 11 called deflateBound through ZD's field D17b/DP/Zd/ZdStmtDP.v l.197-215 (deflateBound_stmtP) at a K_DEF slot of the
   concrete librepP: D17b/DP/Sp/P_dquery.v l.562-576 (the slot's srep_def from def_slot_low11 l.313-333 = LibRepP.lux_slot_rep,
   the table's trep from LibRepP.lux_trep, the header-NUL premise from the Section hypothesis GZNUL l.255; the relation
   re-framed after the call). With librep FREE (R7) that step is ONE shared site over the free librep / hp, carried to r2, in
   the shape of          's deflateGetDictionary_siteO_r2: the call is made from an inlined arm at sp = SPF (r2:
   target_run+0x1410 jal deflateBound with a0 = s0 = the stream, a1 = s1 = slen). The header-NUL premise stays a premise,
   word for word (11-15: deflateBound_stmtP's third premise; the arm discharges it from GZNUL, carried by RULING     as
   LibRepGz_r2.LR_GZNUL_r2). slen < 2^32 as in 11-15 (dsl.c passes dsl_u32(V) &        ).
   POST: deflateBound_stmtP's (callee-saved registers, sp, gp, tp, F kept; a0 = deflateBound_gm under the header record of
   ds_gzhead in the table of d) with the relation re-packaged at the SAME D-state and cell record (pure in the model), and
   nothing at or above SPF changed. Proof owner:        (from ZdStmtDP.deflateBound_stmtP, LibRepP at the concrete instance).
   Use as a Section Hypothesis named  deflateBound_siteO_r2 : deflateBound_siteO_r2_stmt librep hp. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEBOUND_r2 : Z := AddrU.f_deflateBound.

Section DbdSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the value deflateBound returns for the slot's stream: the model under the header record its gzhead names *)
  Definition dbd_val (d : DS) (ds : deflate_state) (slen : Z) : Z :=
    deflateBound_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds slen.

  (** the post: deflateBound_stmtP's at ra = x1 with a0 = the bound, the relation at the same (d, st, c) *)
  Definition dbd_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (ds : deflate_state) (slen : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (dbd_val d ds slen)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ 0 <= dbd_val d ds slen < 2^64
      /\ MemInvPc librep hp F d st m' c
      /\ presP F (fun _ => False) m m'.

  (** THE SITE: deflateBound(strm = slot's z_stream, slen) from an inlined arm at sp = SPF, the relation opened at [m] with
      V's cell record [c], slot [slot] a K_DEF stream; the 11-15 header-NUL premise *)
  Definition deflateBound_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv slen : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      0 <= slen < 2^32 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dbd_postO F d st m c ds slen FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz slen) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEBOUND_r2) fc None m (seg_rom psegs)).
End DbdSiteO.

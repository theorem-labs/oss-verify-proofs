(*                              THEME FILE LibRepCurDef_r2, UBSan (DU) TWIN (           ,    ,    ,    ) of
                                   (         , md5         ; proofs:       ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2 (   ). The four statements LibRepCur_def_cells_r2,
   LibRepCur_def_frame_r2, LibRepCur_def_rdi_r2, LibRepCur_def_cnt_r2 are the plain twin's word for word except the image
   modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface, D17b/DU/Tr2/{PSpFrame, ArmStmtP}); the z_stream field
   offsets are AddrU's (the same struct). 11-15 sources as in the plain twin (                      SDC l.445, SDCF l.446-450,
   SREP_DEF_RDI_P l.443, SREP_DEF_ZS_P l.444); UBSan 11-15: D17b/DU/Sp/A13.v l.137 SREP_DEF_ZS (zsrep m pv S z, DU/ZRepU.v
   l.94-111: the adler cell l.102).
   ONE statement more, UBSan only (appended last): LibRepCur_def_align_r2, the stream word of a K_DEF slot is 8-aligned. The
   r2 UBSan arms test it before every z_stream field access (arm 13: [and a0,s1,7 ; beqz a0] at target_run+0x12d8, the
   UBSan handler at target_run+0x2c80 otherwise), the 11-15 UBSan arm 13 took it at the same point (D17b/DU/Sp/A13_head.v a13_s6
   premise `s mod 8 = 0`). Its 11-15 source at the concrete instance: LibRepU.slot_rep (D17b/DslSpec/LibRepU.v l.704-711:
   in_lib_arena LA pv SIZEOF_z_stream, i.e. pv = blk_addr blk + 16 for a block of pay_arena LA, l.701-702) with the heap
   predicate's block range (D17b/DU/RMalloc_ifaceP.RHEAP_block_range_proof l.84, rblock_range: blk_addr mod 16 = 0,
   D17b/DU/RMalloc_iface.v l.163-164), both inside MemInvPc (librep, RHEAP st (ac_lb F ++ LA ++ LBL) m).
   Use as Section Hypotheses named <name> : <name>_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* image free (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the four cursor cells of the z_stream at [pv] (ZRepLawsP.zs_curwP l.113, word for word) and their 24 bytes as two intervals *)
Definition zs_curwR (m : word -> option byte) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlsR (pv : Z) : list (Z * Z) :=
  [(pv + AddrU.o_z_stream__next_in, pv + AddrU.o_z_stream__avail_in + 4);
   (pv + AddrU.o_z_stream__next_out, pv + AddrU.o_z_stream__avail_out + 4)].

(** the counter cells of the z_stream at [pv] and their ranges (ZRepP.zsrep_hz l.100-103 and l.109) *)
Definition zs_cntR (m : word -> option byte) (pv : Z) (z : zstrm) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.

Section LibRepCurDef.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** SDC at the relation: a K_DEF slot's z_stream lies in the heap below ATOP and its four cursor cells are writable words *)
  Definition LibRepCur_def_cells_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= ATOP
      /\ exists ni ai no ao : word, zs_curwR m (nthN slot (pws c) 0) ni ai no ao.

  (** SDCF at the relation: a write confined to the 24 cursor bytes of a K_DEF slot's z_stream that leaves them writable words
      keeps the relation (same D-state, same V cell record) *)
  Definition LibRepCur_def_frame_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m m' : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state)
           (ni ai no ao : word),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      munch (cur_ivlsR (nthN slot (pws c) 0)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
      zs_curwR m' (nthN slot (pws c) 0) ni ai no ao ->
      MemInvPc librep hp F d st m' c.

  (** SREP_DEF_RDI_P at the relation: a represented K_DEF state satisfies ZdRdiDefU.dsk_rdi *)
  Definition LibRepCur_def_rdi_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      ZdRdiDefU.dsk_rdi ds z.

  (** SREP_DEF_ZS_P at the relation, weakened to the counters *)
  Definition LibRepCur_def_cnt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      zs_cntR m (nthN slot (pws c) 0) z.

  (** UBSan only (         ): the stream word of a K_DEF slot is 8-aligned (the UBSan alignment test before a z_stream field
      access is not taken); 11-15: LibRepU.slot_rep's in_lib_arena (pv = blk_addr + 16) and RHEAP's rblock_range (mod 16) *)
  Definition LibRepCur_def_align_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state),
      pactx_ok F -> MemInvPc librep hp F d st m c ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) ->
      nthN slot (pws c) 0 mod 8 = 0.
End LibRepCurDef.

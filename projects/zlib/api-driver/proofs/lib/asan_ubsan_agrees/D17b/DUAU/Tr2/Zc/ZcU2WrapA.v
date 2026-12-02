(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2WrapA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2WrapA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the 11-15 image span -> the AU image span (2 premises); 1 closed-numeral Ei assert deleted;      / FILE: the placed ASan twin's proof-only     edits word for word (hunks 6 37-56 61, each located by its line: my                 ; the AU `Abbreviation DS` line kept); the code hunks (e.g. the Both build's return-site offsets) keep this text's side.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (5 patches). The inner statement uncompress2z_stmtA takes the ONE unwinder row `In [AMALLOC_PC; f_updatewindow + 0xf4] (al_U L)` (the template: the four-entry traces through uncompress2_z's two return sites and the wrapper's ra) and none of the ASan walk's four premises on ra, s0 and sp + 16 (the ruled row of                     applied again; the laid both uncompress2_stmtA takes the same row). The wrappers' proofs pass their statement's row to the inner call. *)
(*                           (zlib 1.4): the two ASan wrappers over uncompress2_z at the machine-state level of the
   statements (ZcU2EpiA's walks u2w_pro_a / u2w_epi_a and uw_pro_a / uw_epi_a lifted, as ZcC2WrapA lifts the compress
   pair). In both, the copies the inner call works on sit above its sp: *destLen's at sp' + 16, *sourceLen's at
   sp' + 8 (uncompress2: sp' = sp - 64; uncompress: sp' = sp - 48). The INNER statement uncompress2z_stmtA (Section
   UInner; ZcU2MainA proves it) and, in Section UGen, ZcStmtA.uncompress2_stmtA / uncompress_stmtA from it
   (uncompress2_of_z / uncompress_of_z): the prologue, the inner call on the copies, the copies stored back, the
   post at the caller's sp. A caller cell in a heap block keeps its footprint by the heap at the end (cell_end). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EpiA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2WrapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2EpiA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               steps 1 + 3 (                      method, text-local; measured against the plain build) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module S6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.

Lemma ret_pc_uwr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uwr) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uwr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma ret_pc_u2wr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2wr) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2wr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Section UWrap.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** uncompress's prologue (48-byte frame; sourceLen by value in a3): to uncompress2_z's entry, *destLen's copy at
      sp - 32 (a1), sourceLen at sp - 40 (a3) *)
  Lemma uw_top_pro : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
    lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= lo -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dlc 8 ->
    (forall (m1 : mem) (x14 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 32) 8 dlen ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 40) 8 (bv_unsigned a3) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 24) 8 (bv_unsigned s1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 16) 8 (bv_unsigned s0) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 8) 8 (bv_unsigned ra) ->
       (forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) -> m1 x = m x) ->
       (forall x : word, m x <> None -> m1 x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uwr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 48)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880)) a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 32)) a2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 40)) x14
                  a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2zz) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uw) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc dlen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG DLO D8 DLN DLC DSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAU.img_hi in assert (Ei : AddrAU.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 48) 48 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
    pose proof (DSL dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (CD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m dlc 8 dlen) by exact (ZdDeflRepA.rw8_cellA m dlc dlen DLC).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (CDS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]).
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    destruct (@ZcU2EpiA.uw_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SP dlc dlen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl ltac:(unfold HIGHMEM_LO; lia) SPH SP16
                DIMG ltac:(lia) D8 DLN ltac:(lia) CSG CSV CDS CD ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) DRNG RDS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & R1_13 & FR1 & C32 & C40 & C8 & C16 & C24 & AG1 & G1).
    assert (AG1' : agree_out [(SP - 48, 48)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 48, 48)] 0 AddrAU.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcU2EpiA.pcz_uw) (zw ZcU2EpiA.pcz_u2zz) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    rewrite g13 in R1_13.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24. rewrite h13 in C40.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
    exact (K M1 x14 MI1 RTC1 C32 C40 C24 C16 C8 AG1 G1).
  Qed.

  (** uncompress's epilogue: from uncompress2_z's return (+0x48), *destLen's copy (at SPw + 16) stored back *)
  Lemma uw_top_epi : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SPw dlc dl' v1 v8 v9 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= SPw -> SPw + 48 <= 2 ^ 47 -> SPw mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 48 <= dlc \/ dlc + 8 <= SPw) ->
    0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 16) 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 24) 8 v9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 32) 8 v8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 40) 8 v1 ->
    (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPw 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
    (forall (m' : mem) (a1' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m' dlc 8 dl' ->
       (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> m' x = m x) ->
       (forall x : word, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPw + 48)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9) a0 a1' a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uwr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPw) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880))
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_uwr) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc dl' v1 v8 v9 HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9 CDS C16 C24 C32 C40 WD RS RD RDS K.
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
    destruct (@ZcU2EpiA.uw_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcU2EpiA.pcz_uwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SPw dlc dl' v1 v8 v9 eq_refl eq_refl eq_refl HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9
                CDS C16 C24 C32 C40 WD RS RD RDS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & CD1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcU2EpiA.pcz_uwr) (zw v1) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcU2EpiA.pcz_uwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 _ CD1 AG1 G1).
  Qed.

  (** uncompress2's prologue (64-byte frame; both lengths by pointer): to uncompress2_z's entry, *destLen's copy at
      sp - 48 (a1), *sourceLen's at sp - 56 (a3); s0 / s1 the two pointers, s2 / s3 their shadow addresses *)
  Lemma u2w_top_pro : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc slc dlen slen : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo ->
    lo + 64 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> (bv_unsigned sp <= dlc \/ dlc + 8 <= lo) -> dlc mod 8 = 0 ->
    0 <= dlen < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dlc 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= slc -> slc + 8 <= 2 ^ 47 -> (bv_unsigned sp <= slc \/ slc + 8 <= lo) -> slc mod 8 = 0 ->
    0 <= slen < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m slc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz slen)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m slc 8 ->
    (forall (m1 : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv S6.s6a_segs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 48) 8 dlen ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 56) 8 slen ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 40) 8 (bv_unsigned s3) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 32) 8 (bv_unsigned s2) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 24) 8 (bv_unsigned s1) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 16) 8 (bv_unsigned s0) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 8) 8 (bv_unsigned ra) ->
       (forall x : word, ~ (bv_unsigned sp - 64 <= bv_unsigned x < bv_unsigned sp) -> m1 x = m x) ->
       (forall x : word, m x <> None -> m1 x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2wr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 64)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc)
                  a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 48)) a2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bv_unsigned sp - 56)) a4 a5 a6 a7
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2zz) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) a2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2w) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc slc dlen slen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG D47 DSEP D8 DLN DLC DSL SIMG S47 SSEP S8 SLN SLC
      SSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAU.img_hi in assert (Ei : AddrAU.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 64) 64 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
    (* the two cells' value, shadow byte and footprint, from their slice facts *)
    assert (CELLF : forall p v, rw_cells psegs m p [C8 (wz v)] -> ZdStmtA.slice_okA RNG m p 8 ->
                      p mod 8 = 0 -> AddrAU.img_hi <= p -> p + 8 <= 2 ^ 47 ->
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m p 8 v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (p / 2 ^ 3 + 2147450880) 1 0
                      /\ rng RNG p 8 /\ rng RNG (p / 2 ^ 3 + 2147450880) 1).
    { intros p v PC PS P8 PI PL.
      pose proof (PS p 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (PSZ & PWIN & PRNG & PWSR).
      assert (CP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m p 8 v) by exact (ZdDeflRepA.rw8_cellA m p v PC).
      assert (DD : 0 <= p / 2 ^ 3 /\ p / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
      assert (ESD : shadow_of p = p / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
      assert (SD0 : m (Z_to_bv 64 (p / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
      { destruct PSZ as (r & Hr & U). unfold shz_bytes in U.
        replace (nshz p 8) with 1%nat in U
          by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        cbn [Nat.pred repeat app] in U.
        assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
        destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
        rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
        exact U. }
      split; [exact CP|]. split; [apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]|]. split; [exact PRNG|].
      unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in PWSR.
      rewrite !Z.shiftr_div_pow2 in PWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact PWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    destruct (CELLF dlc dlen DLC DSL D8 DIMG D47) as (CD & CDS & RD & RDS).
    destruct (CELLF slc slen SLC SSL S8 SIMG S47) as (CS & CSS & RS & RSS).
    destruct (@ZcU2EpiA.u2w_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 (zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6)
                SP dlc slc dlen slen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl eq_refl
                ltac:(unfold HIGHMEM_LO; lia) SPH SP16 DIMG D47 D8 DLN SIMG S47 S8 SLN
                ltac:(lia) ltac:(lia) CSG CSV CDS CD CSS CS ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) RD RDS RS RSS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_18 & R1_19 & R1_11 & R1_13 & FR1 & C48 & C56 & C8 & C16
          & C24 & C32 & C40 & AG1 & G1).
    assert (AG1' : agree_out [(SP - 64, 64)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 64, 64)] 0 AddrAU.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcU2EpiA.pcz_u2w) (zw ZcU2EpiA.pcz_u2zz) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 (zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g18 in R1_18.
    rewrite g19 in R1_19. rewrite g11 in R1_11. rewrite g13 in R1_13.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24. rewrite h18 in C32. rewrite h19 in C40.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
          x31.
    exact (K M1 MI1 RTC1 C48 C56 C40 C32 C24 C16 C8 AG1 G1).
  Qed.

  (** uncompress2's epilogue: from uncompress2_z's return (+0x68), the two copies (at SPw + 16 / SPw + 8) stored back
      to *destLen / *sourceLen *)
  Lemma u2w_top_epi : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SPw dlc slc dl' sl' v1 v8 v9 v18 v19 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= SPw -> SPw + 64 <= 2 ^ 47 -> SPw mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= slc -> slc + 8 <= 2 ^ 47 -> slc mod 8 = 0 ->
    (SPw + 64 <= dlc \/ dlc + 8 <= SPw) -> (SPw + 64 <= slc \/ slc + 8 <= SPw) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng slc 8 ->
    0 <= dl' < 2 ^ 64 -> 0 <= sl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 ->
    0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 -> 0 <= v19 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (slc / 2 ^ 3 + 2147450880) 1 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 16) 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 8) 8 sl' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 56) 8 v1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 48) 8 v8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 40) 8 v9 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 32) 8 v18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m (SPw + 24) 8 v19 ->
    (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None) ->
    (forall x : word, slc <= bv_unsigned x < slc + 8 -> m x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPw 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG slc 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (slc / 2 ^ 3 + 2147450880) 1 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m' dlc 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m' slc 8 sl' ->
       (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ (slc <= bv_unsigned x < slc + 8) -> m' x = m x) ->
       (forall x : word, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPw + 64)) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9) a0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dl') a2 a3 a4 a5 a6 a7
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v18) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v19) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2wr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPw) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc) a0 a1 a2 a3 a4 a5 a6 a7
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2wr) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc slc dl' sl' v1 v8 v9 v18 v19 HSP HSP2 SP16 DIMG D47 D8 SIMG S47 S8 DSEP SSEP DSS AMD AMS DLN SLN
      V1 V1E V8 V9 V18 V19 CDS CSS C16 C8 C56 C48 C40 C32 C24 WD WS RSw RD RDS RS RSS K.
    destruct (@ZcU2EpiA.u2w_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcU2EpiA.pcz_u2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw slc) a0 a1 a2 a3 a4 a5 a6 a7
                     (zw (dlc / 2 ^ 3 + 2147450880)) (zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6)
                SPw dlc slc dl' sl' v1 v8 v9 v18 v19 eq_refl eq_refl eq_refl eq_refl eq_refl HSP HSP2 SP16
                DIMG D47 D8 SIMG S47 S8 DSEP SSEP DSS AMD AMS DLN SLN V1 V1E V8 V9 V18 V19 CDS CSS C16 C8 C56 C48 C40
                C32 C24 WD WS RSw RD RDS RS RSS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_18 & R1_19 & R1_11 & FR1 & CD1 & CS1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegs RNG _ _ FR (zw ZcU2EpiA.pcz_u2wr) (zw v1) fc m M1
              (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcU2EpiA.pcz_u2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw slc) a0 a1 a2 a3 a4 a5 a6 a7
                (zw (dlc / 2 ^ 3 + 2147450880)) (zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g18 in R1_18.
    rewrite g19 in R1_19. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 CD1 CS1 AG1 G1).
  Qed.
End UWrap.

(* ===================================================================================================== *)
(** ** The inner uncompress2_z statement                                                                  *)
(* ===================================================================================================== *)
Section UInner.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
  Variable INF_IMG : mem -> Prop.

  (** ZcStmtA.zc_postuA with its stack budget K (one place), as ZcC2WrapA.zc_postK is zc_postA's *)
  Definition zc_postuK (K : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (lo dst dcap dlc slc : Z) (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc'
      /\ d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_TICKS_A
      /\ AHEAPa L RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' /\ (exists errv', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv'])
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (bv_unsigned sp)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (bv_unsigned sp) K
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zcXA dst dcap dlc slc a ->
            m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' dst [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length out) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes out); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (dcap - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out)) junk']
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen')]
      /\ (slc <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' slc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  Lemma zc_postuK_A : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dcap dlc
      slc rcv out dlen' slen' d' s' RNG' ms',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_postuA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dcap dlc slc
      rcv out dlen' slen' d' s' RNG' ms'
    <-> zc_postuK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_STACK_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst
          dcap dlc slc rcv out dlen' slen' d' s' RNG' ms'.
  Proof. intros. reflexivity. Qed.

  (** a length cell's facts the walks read: zero shadow, application memory, footprint and its shadow byte's *)
  Definition len_cellA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (c : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m c 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng c 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG c 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (c / 2 ^ 3 + 2147450880) 1.

  (** uncompress2_z(dest = dst, destLen = dlc, source = src, sourceLen = slc), entered by a wrapper: the statement
      ZcU2MainA proves. ZcStmtA.uncompress2_stmtA at uncompress2_z's entry with the stack budget ZC_STACK_Z, the two
      length cells any client cells (the wrappers' frame words) with the walks' slice facts, and the window grant's
      trace through uncompress2_z's own return address [ra] (the wrapper's), the caller's s0 below its sp (the
      wrappers put destLen there, in a fake frame or a frame word: the unwinder stops) *)
  Definition uncompress2z_stmtA : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2WrapA.zc_preK AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2WrapA.ZC_STACK_Z L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.UNZ_MALLOCS
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.UNZ_FREE_RAS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U -> INF_IMG m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m src (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4 < 2^31 ->
      0 < src -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes [0; 0; 0; 0]) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dst [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dlen)] -> dlc mod 8 = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m slc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) dst dlen ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.zc_clientA AI LB FK (bv_unsigned sp) slc 8 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA LB (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA LB dst dlen
       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK dst dlen) ->
      (src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src - 4 \/ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= slc) ->
      (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= src - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dst -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= slc ->
      src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 -> slc + 8 <= 2^47 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen) ->
      len_cellA RNG m dlc -> len_cellA RNG m slc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) 0 ->
      (* BOTH (b3): updatewindow holds s0 = 1 at its window ZALLOC (return + 0xf4), so the grant's trace is the
         two entries below and the unwinder walks no frame record: the template's four-entry traces (through
         uncompress2_z + 0x3a8 / + 0x3ec and the wrapper's ra) and its four premises for that walk (4096 <= ra,
         ra <> AMALLOC_PC, s0 <= sp, sp + 16 < al_top) have no both form and are not taken. The laid both
         ZcStmtA.uncompress2_stmtA takes this same row. *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow + 0xf4]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0
           (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.uncompress2_hm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 hk dlen inb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo
             dst dlen dlc slc rcv out dlen' slen' d' s' RNG' ms')
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2zz) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End UInner.

(* ===================================================================================================== *)
(** ** The uncompress pair from the inner statement                                                       *)
(* ===================================================================================================== *)

(** a client address stays one for a larger block list (ZcMainKitA.aclient_addr_mono, restated here) *)
Lemma aclient_addr_monoU : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} CI (LB1 LB2 : list AB.ablock) SP x,
  (forall b, In b LB1 -> In b LB2) -> AM.aclient_addr CI LB1 SP x -> AM.aclient_addr CI LB2 SP x.
Proof.
  intros rc CI LB1 LB2 SP x HL H. unfold AM.aclient_addr, AB.in_block, AB.in_fake in *.
  destruct H as [H|[H|[(b & Hb & H)|(a' & Ha' & ->)]]].
  - left; exact H.
  - right; left; exact H.
  - right; right; left. exists b. split; [apply HL; exact Hb| exact H].
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[X|(c & A & n & Hin & X)]]; [left; exact X| right; left; exact X| right; right].
    exists c, A, n. split; [apply HL; exact Hin| exact X].
Qed.

Lemma lbk_subU : forall (LB LBL : list ablk3) (FK : list AB.ablock) b,
  In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK).
Proof.
  intros LB LBL FK b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left| right; exact H].
  rewrite map_app. apply in_or_app. left. exact H.
Qed.
(** a caller's client cell (8-aligned, zero shadow byte) after the inner call (fpk, the heap at the end, the client
    shadow bytes of the stack and the fake frames kept): its footprint, its shadow byte's footprint, the byte still
    0. The stack above sp and a fake frame are zone-apart; a heap block's own footprint and shadow are the heap's at
    the end (the cell's zero shadow byte puts the whole cell inside the block) *)
Lemma cell_end {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall (AI : AM.AMallocIface) L RNG RNG' st st' LBk (m m' : mem) SP lo c,
  AM.AHEAP AI L RNG st LBk m -> AM.AHEAP AI L RNG' st' LBk m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo <= SP -> AB.al_fake L mod 8 = 0 ->
  (forall a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= a' < 2 ^ 47 \/ AB.in_fake LBk a') ->
     m' (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad a')) = m (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad a'))) ->
  c mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= c -> c + 8 <= 2 ^ 47 ->
  m (Z_to_bv 64 (c / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG c 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (c / 2 ^ 3 + 2147450880) 1 ->
  AM.aclient_addr (AM.aci AI) LBk SP c -> (c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= c) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' c 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (c / 2 ^ 3 + 2147450880) 1
  /\ m' (Z_to_bv 64 (c / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0).
Proof.
  intros AI L RNG RNG' st st' LBk m m' SP lo c AH AH' FPK ATL LOSP FA8 KSH C8 CI C47 SH0 RC RCS HC HAm.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  assert (CIBd : forall iv, In iv (AM.aci AI) -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI)
    by (intros iv Hiv; exact (conj (AM.AI_aci_lo AI iv Hiv) (AM.AI_aci_img AI iv Hiv))).
  assert (HBC : forall b, In b LBk ->
                  AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
    by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb)).
  assert (DD : 0 <= c / 2 ^ 3) by (Z.div_mod_to_equations; lia).
  assert (ESH : AsanEmbed.shad c = c / 2 ^ 3 + 2147450880).
  { unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. lia. }
  destruct (ZcC2TopA0.client_app_cases _ _ SP c CIBd HBC HC HAm) as [X|[(_ & X)|(b & Hb & Hr)]].
  - (* the stack above sp: zone-apart *)
    split; [exact (ZcC2KeepA.rng_fpk_atop L RNG RNG' c 8 FPK ltac:(lia) RC)|].
    split.
    + apply (ZcC2KeepA.rng_fpk_hi L RNG RNG' _ 1 FPK); [| exact RCS].
      unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
      assert (ATOP / 2 ^ 3 <= c / 2 ^ 3) by (apply Z.div_le_mono; lia). lia.
    + rewrite <- ESH, (KSH c ltac:(left; lia)), ESH. exact SH0.
  - unfold AB.AIMG_HI in X. lia.
  - destruct b as [[p|cls] A k]; cbn [AB.ab_addr AB.ab_size] in Hr.
    + (* a heap block: the cell inside it, the heap's own footprint and shadow at the end *)
      pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ AH Hb) as (_ & (_ & _ & _ & A16) & _ & _ & ABS & _).
      pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ AH' Hb) as (_ & _ & BR & BRS & ABS' & _).
      assert (G0 : 0 <= (c - A) / 8 /\ 8 * ((c - A) / 8) < k /\ c = A + 8 * ((c - A) / 8))
        by (Z.div_mod_to_equations; lia).
      pose proof (ABS ((c - A) / 8) (proj1 G0) (proj1 (proj2 G0))) as V.
      pose proof (ABS' ((c - A) / 8) (proj1 G0) (proj1 (proj2 G0))) as V2.
      assert (EG : AsanEmbed.shad A + (c - A) / 8 = c / 2 ^ 3 + 2147450880).
      { unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      rewrite EG in V, V2.
      assert (V' : Some (Z_to_bv 8 (if 8 * ((c - A) / 8) + 8 <=? k then 0 else k - 8 * ((c - A) / 8)))
                   = Some (Z_to_bv 8 0)) by (rewrite <- V; exact SH0).
      assert (IN8 : 8 * ((c - A) / 8) + 8 <= k).
      { destruct (Z.leb_spec (8 * ((c - A) / 8) + 8) k) as [Hle|Hgt]; [lia|].
        exfalso.
        assert (U : bv_unsigned (Z_to_bv 8 (k - 8 * ((c - A) / 8))) = bv_unsigned (Z_to_bv 8 0)).
        { apply (f_equal (fun o => match o with Some b => bv_unsigned b | None => 0 end)) in V'. exact V'. }
        rewrite !Z_to_bv_unsigned in U. unfold bv_wrap, bv_modulus in U. cbn [Z.of_N] in U.
        Z.div_mod_to_equations. lia. }
      rewrite (proj2 (Z.leb_le _ _) IN8) in V2.
      split; [apply (rng_sub _ _ _ _ _ BR); lia|].
      split; [apply (rng_sub _ _ _ _ _ BRS); rewrite <- EG; unfold AsanEmbed.shlen; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
      exact V2.
    + (* a fake frame: zone-apart, its shadow a client byte *)
      pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (_ & ZF).
      pose proof (ZF cls A k Hb) as (ZF1 & ZF2 & _).
      assert (CF : c + 8 <= AB.al_fake L + 11571200) by (Z.div_mod_to_equations; lia).
      assert (ZD : AFpZone.zapart L c 8).
      { apply (AFpZone.zapart_sub L (AB.al_fake L) 11571200); [| lia | lia].
        apply AFpZone.zapart_sclr. exact (AM.AI_fakez AI _ _ _ _ _ AH). }
      split; [exact (AFpZone.rng_fpk L RNG RNG' c 8 FPK RC ZD)|].
      split.
      * apply (ZcC2KeepA.rng_fpk_fake L RNG RNG' _ 1 FPK); [| | exact RCS];
          unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia.
      * rewrite <- ESH, (KSH c ltac:(right; exists cls, A, k; exact (conj Hb Hr))), ESH. exact SH0.
Qed.

(** a client cell's zero shadow byte, from its slice facts *)
Lemma cell_sh0 : forall RNG (m : mem) c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m c 8 -> c mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= c ->
  c + 8 <= 2 ^ 47 ->
  m (Z_to_bv 64 (c / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG c 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (c / 2 ^ 3 + 2147450880) 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng c 8.
Proof.
  intros RNG m c PS P8 PI P47.
  pose proof (PS c 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (PSZ & (PAM & _) & PRNG & PWSR).
  assert (DD : 0 <= c / 2 ^ 3 /\ c / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (ESD : shadow_of c = c / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
  split.
  { destruct PSZ as (r & Hr & U). unfold shz_bytes in U.
    replace (nshz c 8) with 1%nat in U
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    cbn [Nat.pred repeat app] in U.
    assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
    destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
    rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
    exact U. }
  split; [exact PRNG|]. split; [| unfold amem_rng in *; lia].
  unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in PWSR.
  rewrite !Z.shiftr_div_pow2 in PWSR by lia. change (2 ^ 3) with 8 in *.
  eapply rng_sub; [exact PWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia].
Qed.

(** a transparent wrapper hiding a premise from lia (its disjunctions made every call case-split) *)
Definition hideU (P : Prop) : Prop := P.
Ltac hideU H := let T := type of H in change (hideU T) in H.

Section UGen.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
  Variable INF_IMG : mem -> Prop.
  (* inflate's image premise, kept when the shadow of the client image ranges is (ZcU2MainA's IMG_FRAME) *)
  Hypothesis IMG_FRAME : forall m m', INF_IMG m ->
    (forall a, AB.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    INF_IMG m'.
  (* the fake region 8-aligned (ZcU2MainA's HFAKE) *)
  Hypothesis HFAKE8 : forall L RNG st LB m, AHEAPa L RNG st LB m -> AB.al_fake L mod 8 = 0.
  Hypothesis INNER : uncompress2z_stmtA AI RESV INF_IMG.

  (** INF_IMG across a run that keeps every byte below the stack's low end *)
  Lemma img_keep : forall (m m' : mem) lo, INF_IMG m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo <= 2 ^ 47 ->
    (forall x : word, bv_unsigned x < lo -> m' x = m x) -> (forall x : word, m x <> None -> m' x <> None) ->
    INF_IMG m'.
  Proof.
    intros m m' lo IM ATL LO47 K G. apply (IMG_FRAME m m' IM). intros a (iv & Hiv & X1 & X2).
    pose proof (AM.AI_aci_img AI iv Hiv) as Y1. pose proof (AM.AI_aci_lo AI iv Hiv) as Y2. unfold AB.AIMG_HI in Y1.
    pose proof (@ATOP_lo rc) as ALo.
    assert (SR : 0 <= shadow_of a < lo).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (EW : m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)))
      by (apply K; rewrite Mem.wa_unsigned by lia; lia).
    split; [exact EW| intros W; rewrite (ZcC2KeepA.wview_eqA m m' _ EW); exact W].
  Qed.

  (** uncompress2 (ZcStmtA.uncompress2_stmtA) from the inner statement: the wrapper's 64-byte frame, the copies of
      *destLen / *sourceLen at sp - 48 / sp - 56 the inner call works on, the copies stored back *)
  Theorem uncompress2_of_z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.uncompress2_stmtA AI RESV INF_IMG.
  Proof.
    unfold ZcStmtA.uncompress2_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src slc dlen inb junk PRE IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0
      CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47
      SLS SLD SLDL SLSL DLCF SMF0 UCHW.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    set (LBk := map to_ablock (LB ++ LBL) ++ FK) in *.
    hideU AP1. hideU AP2. hideU AP3. hideU AP4. hideU AP5. hideU AP6.
    set (SP := bv_unsigned sp) in *.
    pose proof (ZcC2WrapA.bvu64 sp) as SPb. fold SP in SPb.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold ZcStmtA.ZC_STACK_A in LOSP'.
    unfold AB.AIMG_HI in AF1.
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    pose proof (HFAKE8 _ _ _ _ _ AH) as FA8.
    (* the caller's client cells, at its sp, over the whole heap list *)
    assert (CLk : forall a n, ZcStmtA.zc_clientA AI LB FK SP a n -> forall x, a <= x < a + n ->
                    AM.aclient_addr CI LBk SP x)
      by (intros a n H x Hx; exact (aclient_addr_monoU _ _ _ _ x (lbk_subU LB LBL FK) (H x Hx))).
    (* *destLen in a fake frame of FK: inside the fake region, below the stack *)
    destruct DLCF as (fc0 & FA0 & fk0 & HFK & HF1 & HF2).
    assert (HFKb : In (AB.mkABlock (AB.ABFake fc0) FA0 fk0) LBk) by (apply in_or_app; right; exact HFK).
    pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (_ & ZF).
    pose proof (ZF fc0 FA0 fk0 HFKb) as (ZF1 & ZF2 & _).
    assert (DLO : dlc + 8 <= lo) by lia.
    (* *sourceLen: at or above sp, or below lo *)
    assert (SLSEP : SP <= slc \/ slc + 8 <= lo).
    { destruct (Z_lt_le_dec (slc + 7) SP) as [Lt|Ge].
      - right. pose proof (ZcC2WrapA.client_below_sp AI _ _ _ _ _ SP lo (slc + 7) AH ATL HHI
                             (CLk _ _ CSLC (slc + 7) ltac:(lia)) Lt). lia.
      - left. clear - Ge S8 SP16. Z.div_mod_to_equations. lia. }
    (* the two buffers in blocks, below ATOP *)
    assert (SRCB : src + zlength inb <= ATOP).
    { destruct HBS as ([[p A] n] & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3, H1, H2. lia. }
    assert (DSTB : dst + dlen <= ATOP).
    { destruct HBD as [([[p A] n] & Hin & H1 & H2)|(c & A & k & Hk & H1 & H2)].
      - assert (Hb : In (to_ablock (p, A, n)) LBk)
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3, H1, H2. lia.
      - assert (Hb : In (AB.mkABlock (AB.ABFake c) A k) LBk) by (apply in_or_app; right; exact Hk).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
    (* the two cells' shadow bytes, footprint, application memory *)
    destruct (cell_sh0 RNG m dlc SLDL D8 DLCI DLC47) as (DSH0 & RD & RDS & DAM).
    destruct (cell_sh0 RNG m slc SLSL S8 SLCI SLC47) as (SSH0 & RS & RSS & SAM).
    assert (DMAP : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None).
    { destruct DLC as (_ & W). cbn [Cells.cells_size Cells.csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m dlc 8 W ltac:(right; lia)). }
    assert (SMAP : forall x : word, slc <= bv_unsigned x < slc + 8 -> m x <> None).
    { destruct SLC as (_ & W). cbn [Cells.cells_size Cells.csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m slc 8 W ltac:(right; lia)). }
    (* ================= the prologue ================= *)
    match goal with |- implMDA ?R ?C ?S ?Q ?MS0 =>
      refine (ZcLiftA.implMDA_evtF R C S Q (fun ms => implMDA R C S Q ms) MS0 _ (fun ms' H => H)) end.
    refine (u2w_top_pro _ RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc slc dlen (zlength inb) MI RT STK HHI
              ltac:(lia) ltac:(lia) SP16 ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIM
              DLCI DLC47 ltac:(right; exact DLO) D8 ltac:(lia) DLC SLDL
              SLCI SLC47 SLSEP S8 ltac:(lia) SLC SLSL _).
    intros m1 MI1 RTC1 C48 C56 C40 C32 C24 C16 CR8 AG1 G1.
    apply evtF_done.
    assert (AGW : agree_out [(SP - 64, 64)] m m1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(SP - 64, 64)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    (* a shadow range of an address of [0, 2^47) is apart from the wrapper's frame *)
    assert (SHO : forall P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n ->
                    disj_franges [(SP - 64, 64)] (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n HP0 HPn Hn x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (USP : bv_unsigned (zw (SP - 64)) = SP - 64) by (apply u_zw_small; lia).
    assert (UDL : bv_unsigned (zw dlc) = dlc) by (apply u_zw_small; lia).
    assert (UWR : bv_unsigned (zw ZcU2EpiA.pcz_u2wr) = AddrAU.f_uncompress2 + 0x80) by (vm_compute; reflexivity).
    (* ---- the heap and the image across the prologue ---- *)
    assert (HA1 : AHEAPa L RNG (psa_m s) LBk m1).
    { eapply (AM.AI_frame AI L RNG (psa_m s) _ m m1 [(SP - 64, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m m1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (IMG1 : INF_IMG m1).
    { apply (img_keep m m1 lo IMG0 ltac:(lia) ltac:(lia)); [| exact G1]. intros x Hx. apply AG1. lia. }
    pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as SKm1.
    (* ---- the inner pre ---- *)
    assert (PREK : ZcC2WrapA.zc_preK AI RESV ZcC2WrapA.ZC_STACK_Z L RNG d s LB LBL FK m1 (zw ZcU2EpiA.pcz_u2wr)
                     (zw (SP - 64)) tp fc lo ZcStmtA.UNZ_MALLOCS ZcStmtA.UNZ_FREE_RAS ZcStmtA.ZC_VER_U).
    { unfold ZcC2WrapA.zc_preK. rewrite !USP. fold LBk.
      pose proof RTC1 as (_ & UAR1 & _).
      split; [exact HA1|]. split; [exact ARS|]. split; [exact HCI|]. split; [exact LBR|].
      split; [exact (ZcC2WrapA.aef_cells_agreeW m m1 d _ AEF AGW IMGK)|].
      split; [exact DS32|]. split; [exact DAN|]. split; [exact DAT|]. split; [exact DCF|]. split; [exact IDS|].
      split; [exact RFK|]. split; [exact UAR1|]. split; [exact SMF|]. split; [exact MI1|]. split; [exact RTC1|].
      split.
      { destruct ERR as (errv & HE). exists errv.
        apply (ZcC2WrapA.img_cells_agreeW m m1 _ _ _ HE AGW IMGK); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
      split; [exact (ZcC2TopA0.stk_growZ m m1 lo SP (SP - 64) STK G1 ltac:(lia) ltac:(lia))|].
      split; [exact ATL|]. split; [exact HHI|]. split; [unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A; lia|].
      split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split.
      { unfold stk_shz0 in SZ |- *. unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        replace (SP - 64 - (65536 - 64)) with (SP - 65536) by lia.
        assert (S0 : shz0 S6.s6a_segs m (SP - 65536) (65536 - 64)).
        { exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 (SP - 65536) (65536 - 64)
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ). }
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0].
        apply SHO; lia. }
      split.
      { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *. unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        replace (SP - 64 - (65536 - 64)) with (SP - 65536) by lia.
        apply (ZcC2WrapA.wr_at_pwW m m1).
        - destruct SW as (W0 & W1 & W). unfold nshz, shadow_of, SHB in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
          split; [lia|]. split; [Z.div_mod_to_equations; lia|].
          intros i Hi. apply W. Z.div_mod_to_equations; lia.
        - intros x Hx Hw. exact (ShadowKitA.wmono_grow _ m m1 G1 x Hw). }
      split; [exact TP|]. split; [vm_compute; reflexivity|]. split; [exact FRM|].
      split; [exact MAL|]. split; [exact MAL0|]. split; [exact FRE|].
      assert (EVP : 0 <= ZcStmtA.ZC_VER_U /\ ZcStmtA.ZC_VER_U + 1 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
      split.
      { eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact VB| exact AGW|]. intros i Hi. cbn in Hi.
        apply (IMGK ZcStmtA.ZC_VER_U 1); lia. }
      split.
      { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
        eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact HU| exact AGW|]. intros i Hi. cbn in Hi.
        replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges] in Hin.
        unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      split; [exact RLO|]. split; [exact RLS|]. split; [exact RIM|]. exact RIS. }
    (* the two copies' facts at sp - 48 / sp - 56 (stack words: zero shadow, application memory, footprint) *)
    assert (LCELL : forall c, SP - 64 <= c -> c + 8 <= SP -> c mod 8 = 0 -> len_cellA RNG m1 c).
    { intros c H1 H2 H3. unfold len_cellA. split.
      - unfold stk_shz0 in SZ. unfold ZcStmtA.ZC_STACK_A in SZ.
        assert (S0 : shz0 S6.s6a_segs m c 8)
          by exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 c 8
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ).
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0]. apply SHO; lia.
      - split; [unfold amem_rng; right; unfold HIGHMEM_LO; lia|].
        split; [eapply rng_sub; [exact RLO | lia | lia]|].
        eapply rng_sub; [exact RLS | |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RW1 : forall c v, SP - 64 <= c -> c + 8 <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 c 8 v ->
                    rw_cells psegs m1 c [C8 (wz v)]).
    { intros c v H1 H2 C. apply ZcC2WrapA.rw8_of_wrW; [| exact C].
      pose proof SKm1 as (_ & _ & SK).
      split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (SK (c + i) ltac:(lia))). }
    assert (ZIL : bv_unsigned (wz (zlength inb)) = zlength inb) by (apply u_zw_small; lia).
    (* ================= the inner call ================= *)
    eapply (ZcC2WrapA.implMDA_post_evtW RNG _ s _
              (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                 zc_postuK AI ZcC2WrapA.ZC_STACK_Z (zw ZcU2EpiA.pcz_u2wr) (zw (SP - 64)) gp tp (zw dlc) (zw slc)
                   (zw (dlc / 2 ^ 3 + 2147450880)) (zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s
                   LB LBL FK m1 lo dst dlen (SP - 48) (SP - 56) rcv out dlen' slen' d' s' RNG' ms')).
    { refine (INNER L RNG d s LB LBL FK m1 (zw ZcU2EpiA.pcz_u2wr) (zw (SP - 64)) gp tp t0 t1 t2 (zw dlc) (zw slc)
                a4 a5 a6 a7 (zw (dlc / 2 ^ 3 + 2147450880)) (zw (slc / 2 ^ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc lo dst (SP - 48) src (SP - 56) dlen inb junk PREK IMG1 _ INBB INL SRC0 _ _ DL DST0
                (RW1 (SP - 48) dlen ltac:(lia) ltac:(lia) C48) ltac:(Z.div_mod_to_equations; lia)
                (RW1 (SP - 56) (zlength inb) ltac:(lia) ltac:(lia) C56) ltac:(Z.div_mod_to_equations; lia) ltac:(lia)
                _ _ _ _ HBS HBD AP1 ltac:(right; lia) ltac:(right; lia) ltac:(right; lia) ltac:(right; lia)
                ltac:(left; lia) SRCI DSTI ltac:(lia) ltac:(lia) SRC47 DST47 ltac:(lia) ltac:(lia) _ _
                (LCELL (SP - 48) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia))
                (LCELL (SP - 56) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia))
                SMF0 UCHW).
      - eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact INB| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi. unfold zlength in *. lia.
      - eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact PAD| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. cbn in Hi. lia.
      - eapply (ShadowKitA.rw_cells_agree psegs _ m m1); [exact DSTC| exact AGW|]. intros x Hx Hin.
        cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        lia.
      - rewrite USP. intros x Hx. exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) x ltac:(lia) (CSRC x Hx)).
      - rewrite USP. intros x Hx. exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) x ltac:(lia) (CDST x Hx)).
      - rewrite USP. intros x Hx. left. lia.
      - rewrite USP. intros x Hx. left. lia.
      - apply (ZcC2WrapA.slice_okA_frame RNG m m1 _ _ _ SLS AGW G1). intros P n H1 H2 H3. apply SHO; lia.
      - apply (ZcC2WrapA.slice_okA_frame RNG m m1 _ _ _ SLD AGW G1). intros P n H1 H2 H3. apply SHO; lia. }
    intros [[[[rcv out] dlen'] slen'] d'] s' RNG' ms' POST. cbv beta iota in POST.
    destruct POST as (FPK & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                      & fc' & m2 & junk' & -> & FRM' & ED2 & TK2 & HA2 & SO2 & AEF2 & MI2 & RT2 & ERR2 & ST2 & SZ2
                      & PR2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & RCV & DLE & DLR & SLR).
    rewrite ret_pc_u2wr. rewrite !USP in ST2, SZ2, PR2. fold LBk in HA2, PR2. unfold hideU in AP2, AP4.
    (* ---- what the inner call kept of the caller's addresses ---- *)
    assert (K2 : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk (SP - 64) a -> AddrAU.img_hi <= a ->
                 ~ (dst <= a < dst + dlen) -> ~ (SP - 56 <= a < SP - 40) ->
                 m2 (Mem.wa a) = m1 (Mem.wa a)
                 /\ (wview psegs m1 (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC Hi H1 H2. apply PR2; [exact Ha | exact HC |].
      intros X. unfold ZcStmtA.zcXA, A_hookStmt.hook_XA in X.
      assert (E : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ AddrAU.d_fa_n + 4 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi)
        by (vm_compute; repeat split; discriminate).
      (*                each case from its range and Hi / H1 / H2 / E first (was 1.9 s u) *)
      destruct X as [X|[X|[(_ & X)|[[X|X]|X]]]]; first [ (clear - X Hi H1 H2 E; lia) | idtac "FB14-L975"; dlia_l ]. }
    assert (KW2 : forall x : word, (SP - 64 <= bv_unsigned x < SP - 56 \/ SP - 40 <= bv_unsigned x < SP) ->
                    m2 x = m1 x).
    { intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx ltac:(left; dlia_l) ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. exact E. }
    (* the destination, apart from the shadow band *)
    assert (DSH : forall a, SHB <= a < HIGHMEM_LO -> ~ (dst <= a < dst + dlen)).
    { pose proof (SLD dst (Z.max 1 dlen) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (DAD & _) & _).
      intros a Ha Hd. unfold amem_rng, SHB, HIGHMEM_LO in *. dlia_l. }
    pose proof DAM as DAM'. pose proof SAM as SAM'. unfold amem_rng, SHB, HIGHMEM_LO in DAM', SAM'.
    (* the client shadow bytes of the stack and the fake frames: kept from m to m2 *)
    assert (KSH2 : forall a', (ATOP <= a' < 2 ^ 47 \/ AB.in_fake LBk a') ->
                     m2 (Z_to_bv 64 (AsanEmbed.shad a')) = m (Z_to_bv 64 (AsanEmbed.shad a'))).
    { intros a' Ha'.
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [X|(c & A & n & Hin & X)]; [lia|].
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & B2 & B3). cbn in B1, B2, B3.
        unfold AB.AIMG_HI in B1. dlia_l. }
      assert (XB : SHB <= AsanEmbed.shad a' < HIGHMEM_LO).
      { unfold AsanEmbed.shad, AsanEmbed.ASHOFF, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8.
        (*                A47 alone first (was 3.0 s u) *)
        first [ (clear - A47; Z.div_mod_to_equations; lia) | idtac "FB1-L998"; (Z.div_mod_to_equations; dlia_l) ]. }
      pose proof XB as XB'. unfold SHB, HIGHMEM_LO in XB'.
      assert (HCs : AM.aclient_addr CI LBk (SP - 64) (AsanEmbed.shad a')).
      { right. right. right. exists a'. split; [destruct Ha' as [X|X]; [left; exact X| right; right; exact X]| reflexivity]. }
      destruct (K2 (AsanEmbed.shad a') ltac:(lia) HCs ltac:(lia) (DSH _ XB) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite E. apply AG1.
      change (Z_to_bv 64 (AsanEmbed.shad a')) with (zw (AsanEmbed.shad a')). rewrite u_zw_small by lia. lia. }
    (* the two cells after the inner call: footprint, shadow footprint, zero shadow byte *)
    destruct (cell_end AI L RNG RNG' (psa_m s) (psa_m s') LBk m m2 SP lo dlc AH HA2 FPK ATL ltac:(lia) FA8 KSH2
                D8 DLCI DLC47 DSH0 RD RDS (CLk _ _ CDLC dlc ltac:(lia)) ltac:(unfold SHB, HIGHMEM_LO; lia))
      as (RD' & RDS' & DSH2).
    destruct (cell_end AI L RNG RNG' (psa_m s) (psa_m s') LBk m m2 SP lo slc AH HA2 FPK ATL ltac:(lia) FA8 KSH2
                S8 SLCI SLC47 SSH0 RS RSS (CLk _ _ CSLC slc ltac:(lia)) ltac:(unfold SHB, HIGHMEM_LO; lia))
      as (RS' & RSS' & SSH2).
    (* ---- the epilogue's premises ---- *)
    assert (C16' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 16) 8 dlen').
    { replace (SP - 64 + 16) with (SP - 48) by ring. exact (ZdDeflRepA.rw8_cellA m2 _ _ DLC2). }
    assert (C8' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 8) 8 slen').
    { replace (SP - 64 + 8) with (SP - 56) by ring. exact (ZdDeflRepA.rw8_cellA m2 _ _ (SLC2 ltac:(lia))). }
    assert (C56' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 56) 8 (bv_unsigned ra)).
    { replace (SP - 64 + 56) with (SP - 8) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact CR8]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C48' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 48) 8 (bv_unsigned s0)).
    { replace (SP - 64 + 48) with (SP - 16) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C16]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C40' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 40) 8 (bv_unsigned s1)).
    { replace (SP - 64 + 40) with (SP - 24) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C24]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C32' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 32) 8 (bv_unsigned s2)).
    { replace (SP - 64 + 32) with (SP - 32) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C32]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 64 + 24) 8 (bv_unsigned s3)).
    { replace (SP - 64 + 24) with (SP - 40) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C40]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (CDS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte;   (*                the dlc range facts first (was 2.9 s u) *)
          [first [ (clear - DLCI DLC47 D8; Z.div_mod_to_equations; lia) | idtac "FB2-L1034"; (Z.div_mod_to_equations; dlia_l) ] | exact DSH2]).
    assert (CSS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (slc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte;   (*                the slc range facts first (was 2.9 s u) *)
          [first [ (clear - SLCI SLC47 S8; Z.div_mod_to_equations; lia) | idtac "FB3-L1037"; (Z.div_mod_to_equations; dlia_l) ] | exact SSH2]).
    assert (WD2 : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m2 x <> None).
    { intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) _ ltac:(dlia_l) (CLk _ _ CDLC _ Hx))
                  ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. rewrite E, AG1 by lia. exact (DMAP x Hx). }
    assert (WS2 : forall x : word, slc <= bv_unsigned x < slc + 8 -> m2 x <> None).
    { intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) _ ltac:(dlia_l) (CLk _ _ CSLC _ Hx))
                  ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. rewrite E, AG1 by lia. exact (SMAP x Hx). }
    assert (RSw : rng RNG' (SP - 64) 64)
      by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNG' (SP - 64) 64 FPK ltac:(lia)); eapply rng_sub; [exact RLO | lia | lia]).
    assert (DLN' : 0 <= dlen' < 2 ^ 64) by lia.
    (* ================= the epilogue ================= *)
    refine (u2w_top_epi _ RNG' m2 FR' fc' gp tp t0' t1' t2' (wz rcv) a1' a2' a3' a4' a5' a6' a7'
              s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' (SP - 64) dlc slc dlen' slen' (bv_unsigned ra) (bv_unsigned s0)
              (bv_unsigned s1) (bv_unsigned s2) (bv_unsigned s3)
              (*                each frame side goal from its own facts first (the sentence was 2.4 s u) *)
              ltac:(first [ (clear - HHI' LOSP'; unfold HIGHMEM_LO; lia) | idtac "FB9-L1054"; (unfold HIGHMEM_LO; dlia_l) ])
              ltac:(first [ (clear - SPT Ly3; lia) | idtac "FB10-L1055"; dlia_l ])
              ltac:(first [ (clear - SP16; Z.div_mod_to_equations; lia) | idtac "FB11-L1056"; (Z.div_mod_to_equations; dlia_l) ])
              DLCI DLC47 D8 SLCI SLC47 S8
              ltac:(first [ (right; clear - DLO LOSP'; lia) | idtac "FB12-L1058"; (right; dlia_l) ])
              ltac:(first [ (clear - SLSEP LOSP'; lia) | idtac "FB13-L1059"; dlia_l ]) AP6 DAM SAM
              DLN' SLR (ZcC2WrapA.bvu64 ra) RA2 (ZcC2WrapA.bvu64 s0) (ZcC2WrapA.bvu64 s1) (ZcC2WrapA.bvu64 s2)
              (ZcC2WrapA.bvu64 s3) CDS2 CSS2 C16' C8' C56' C48' C40' C32' C24' WD2 WS2 RSw RD' RDS' RS' RSS' _).
    intros m3 CD3 CS3 AG3 G3.
    apply evtF_done. cbv beta iota. unfold ZcStmtA.zc_postuA.
    split; [exact FPK|].
    exists t0', t1', t2', (zw dlen'), a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
    split.
    { replace (SP - 64 + 64) with SP by ring. unfold SP. rewrite !zw_u.
      assert (RP : ret_pc ra = ra).
      { rewrite <- (zw_u ra). unfold zw. apply MState.ret_pc_even; [exact (ZcC2WrapA.bvu64 ra) | exact RA2]. }
      rewrite RP. reflexivity. }
    split; [exact FRM'|]. split; [exact ED2|]. split; [exact TK2|].
    assert (AG3' : agree_out [(dlc, 8); (slc, 8)] m2 m3).
    { intros x Hx. apply AG3; intros Hin; apply Hx; cbn [in_franges]; [left| right; left]; lia. }
    assert (IMGK3 : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(dlc, 8); (slc, 8)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. dlia_l. }
    assert (CIBd : forall iv, In iv (AM.aci AI) -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI)
      by (intros iv Hiv; exact (conj (AM.AI_aci_lo AI iv Hiv) (AM.AI_aci_img AI iv Hiv))).
    assert (HBX : forall b, In b LBk ->
                    AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b HA2 Hb)).
    split.
    { eapply (AM.AI_frame AI L RNG' (psa_m s') _ m2 m3
                (map (fun i => (slc + i, slc + i + 1)) [0; 1; 2; 3; 4; 5; 6; 7]
                 ++ map (fun i => (dlc + i, dlc + i + 1)) [0; 1; 2; 3; 4; 5; 6; 7]) HA2).
      - intros x Hx. cbn [outside map app] in Hx. apply AG3; lia.
      - exact (ShadowKitA.wmono_grow _ m2 m3 G3).
      - apply Forall_app. split; apply Forall_forall; intros iv Hiv; apply in_map_iff in Hiv;
          destruct Hiv as (i & <- & Hi); cbn [fst snd]; assert (Hi8 : 0 <= i < 8) by (cbn in Hi; dlia_l).
        + replace (slc + i + 1 - (slc + i)) with 1 by lia.
          exact (ZcC2TopA0.ac_byte _ _ SP (slc + i) CIBd HBX ltac:(dlia_l) (CLk _ _ CSLC (slc + i) ltac:(dlia_l))
                   ltac:(unfold SHB, HIGHMEM_LO; dlia_l)).
        + replace (dlc + i + 1 - (dlc + i)) with 1 by lia.
          exact (ZcC2TopA0.ac_byte _ _ SP (dlc + i) CIBd HBX ltac:(dlia_l) (CLk _ _ CDLC (dlc + i) ltac:(dlia_l))
                   ltac:(unfold SHB, HIGHMEM_LO; dlia_l)). }
    split; [exact SO2|].
    split; [exact (ZcC2WrapA.aef_cells_agreeW m2 m3 d' _ AEF2 AG3' IMGK3)|].
    split.
    { eapply IbRt6a.mem_inv_agree; [exact AG3' | | exact MI2]. intros x Hx. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[]]]; [apply WD2| apply WS2]; lia. }
    split; [exact (IbRt6a.rt_cellsA_agree _ m2 m3 AG3' (IMGK3 0 AddrAU.img_hi ltac:(lia) ltac:(lia)) RT2)|].
    split.
    { destruct ERR2 as (errv & HE). exists errv.
      apply (ZcC2WrapA.img_cells_agreeW m2 m3 _ _ _ HE AG3' IMGK3); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    split.
    { assert (STa : stk psegs m2 lo SP).
      { apply (stk_merge psegs m2 lo (SP - 64) SP ST2); [| lia].
        destruct (stk_split psegs m1 lo (SP - 64) SP SKm1 ltac:(lia)) as (_ & SK1').
        destruct (stk_split psegs m1 (SP - 64) (SP - 56) SP SK1' ltac:(lia)) as (SKa & SKb).
        destruct (stk_split psegs m1 (SP - 56) (SP - 40) SP SKb ltac:(lia)) as (_ & SKc).
        apply (stk_merge psegs m2 (SP - 64) (SP - 56) SP).
        - apply (ZcC2WrapA.stk_keep_grow m1 m2 (SP - 64) (SP - 56) SKa ltac:(lia) ltac:(lia)).
          intros a Ha. apply K2; [dlia_l | left; dlia_l | dlia_l | dlia_l | dlia_l].
        - apply (stk_merge psegs m2 (SP - 56) (SP - 40) SP).
          + apply (stk_merge psegs m2 (SP - 56) (SP - 48) (SP - 40)).
            * pose proof (stk_of_rw_cells psegs m2 _ _ (SLC2 ltac:(lia))) as SB.
              match type of SB with stk _ _ _ ?B => replace B with (SP - 48) in SB by (cbn; lia) end. exact SB.
            * pose proof (stk_of_rw_cells psegs m2 _ _ DLC2) as SB.
              match type of SB with stk _ _ _ ?B => replace B with (SP - 40) in SB by (cbn; lia) end. exact SB.
            * lia.
          + apply (ZcC2WrapA.stk_keep_grow m1 m2 (SP - 40) SP SKc ltac:(lia) ltac:(lia)).
            intros a Ha. apply K2; [dlia_l | left; dlia_l | dlia_l | dlia_l | dlia_l].
          + lia.
        - lia. }
      apply (ZcC2WrapA.stk_keep_grow m2 m3 lo SP STa ltac:(lia) ltac:(lia)).
      intros a Ha. split.
      - apply AG3; rewrite Mem.wa_unsigned by dlia_l; dlia_l.
      - intros W. exact (ShadowKitA.wmono_grow _ m2 m3 G3 _ W). }
    split.
    { unfold stk_shz0 in SZ |- *. unfold ZcStmtA.ZC_STACK_A in *.
      (*                the stack-pointer facts first in the two side goals (was 6.5 s u) *)
      apply (ZcC2KeepA.shz0_keep_pw m m3 (SP - 65536) 65536);
        [first [ (clear - HHI LOSP SPT SP16 ATL; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
                  Z.div_mod_to_equations; lia)
               | idtac "FB4-L1128"; (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by dlia_l; Z.div_mod_to_equations; dlia_l) ]
        | first [ (clear - HHI LOSP SPT SP16 ATL Ly3; unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
                   change (2 ^ 3) with 8; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia)
                | idtac "FB5-L1131"; (unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by dlia_l; change (2 ^ 3) with 8;
                   rewrite Z2Nat.id by (Z.div_mod_to_equations; dlia_l); Z.div_mod_to_equations; dlia_l) ]
        | | exact SZ].
      intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      assert (XS : SHB <= bv_unsigned x < HIGHMEM_LO)   (*                Hx + the stack-pointer facts first (was 3.6 s u) *)
        by first [ (clear - Hx Bx HHI LOSP SPT SP16 ATL Ly3; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia)
                 | idtac "FB6-L1140"; (unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; dlia_l) ].
      pose proof XS as XS'. unfold SHB, HIGHMEM_LO in XS'.
      assert (HCx : AM.aclient_addr CI LBk (SP - 64) (bv_unsigned x)).
      { right. right. right. exists (8 * (bv_unsigned x - AsanEmbed.ASHOFF)).
        split; [left; unfold AsanEmbed.ASHOFF;   (*                XS' alone first (was 4.1 s u) *)
                first [ (clear - XS' Bx Hx HHI LOSP SPT SP16 ATL Ly3; Z.div_mod_to_equations; lia)
                      | idtac "FB7-L1146"; (Z.div_mod_to_equations; dlia_l) ]|].
        symmetry. apply AM.shad_unshad. }
      destruct (K2 (bv_unsigned x) Bx HCx ltac:(dlia_l) (DSH _ XS) ltac:(dlia_l)) as (E2 & _).
      unfold Mem.wa in E2. rewrite MState.Z_to_bv_bv_unsigned in E2.
      rewrite AG3 by dlia_l. rewrite E2. apply AG1. dlia_l. }
    split.
    { intros a Ha HC NX.
      assert (NS : a < lo \/ SP <= a).
      { destruct (Z_lt_le_dec a SP) as [L1|L1]; [left | right; exact L1].
        exact (ZcC2WrapA.client_below_sp AI _ _ _ _ _ SP lo a AH ATL HHI HC L1). }
      assert (NXo : ~ ZcStmtA.zcXA dst dlen (SP - 48) (SP - 56) a).
      { intros X. apply NX. unfold ZcStmtA.zcXA in X |- *.
        destruct X as [X|[X|[(_ & X)|X]]]; [left; exact X | dlia_l | dlia_l | right; right; right; exact X]. }
      pose proof (PR2 a Ha (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) a ltac:(lia) HC) NXo) as (E2 & W2).
      assert (NXd : ~ (dlc <= a < dlc + 8)) by (intros X; apply NX; unfold ZcStmtA.zcXA; right; left; exact X).
      assert (NXs : ~ (slc <= a < slc + 8))
        by (intros X; apply NX; unfold ZcStmtA.zcXA; right; right; left; split; [lia| exact X]).
      assert (E1 : m1 (Mem.wa a) = m (Mem.wa a)) by (apply AG1; rewrite Mem.wa_unsigned by dlia_l; dlia_l).
      assert (E3 : m3 (Mem.wa a) = m2 (Mem.wa a)) by (apply AG3; rewrite Mem.wa_unsigned by lia; lia).
      split; [rewrite E3, E2, E1; reflexivity|].
      intros W. apply (ShadowKitA.wmono_grow _ m2 m3 G3). apply W2. exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [exact OL2|]. split; [exact OB2|].
    split.
    {
      eapply (ShadowKitA.rw_cells_agree psegs _ m2 m3); [exact OUT2| exact AG3'|]. intros x Hx Hin.
      cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx.
      rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id in Hx by lia.
      (*                Hx / Hin first (was a whole-context unfold + lia, 5.8 s u) *)
      first [ (clear - Hx Hin AP2 AP4; unfold zlength in *; lia) | idtac "FB8-L1174"; (unfold zlength in *; dlia_l) ]. }
    split.
    { apply ZcC2WrapA.rw8_of_wrW; [| exact CD3].
      destruct DLC as (_ & WD0). cbn [Cells.cells_size Cells.csize] in WD0.
      apply (ZcC2WrapA.wr_at_pwW m m3 dlc 8 WD0). intros x Hx W. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      apply (ShadowKitA.wmono_grow _ m2 m3 G3).
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) _ ltac:(dlia_l) (CLk _ _ CDLC _ Hx))
                  ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (_ & W2).
      unfold Mem.wa in W2. rewrite MState.Z_to_bv_bv_unsigned in W2. apply W2.
      exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split.
    { intros _. apply ZcC2WrapA.rw8_of_wrW; [| exact CS3].
      destruct SLC as (_ & WS0). cbn [Cells.cells_size Cells.csize] in WS0.
      apply (ZcC2WrapA.wr_at_pwW m m3 slc 8 WS0). intros x Hx W. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      apply (ShadowKitA.wmono_grow _ m2 m3 G3).
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 64) _ ltac:(dlia_l) (CLk _ _ CSLC _ Hx))
                  ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (_ & W2).
      unfold Mem.wa in W2. rewrite MState.Z_to_bv_bv_unsigned in W2. apply W2.
      exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [exact RCV|]. split; [exact DLE|]. split; [exact DLR|]. exact SLR.
  Qed.

  (** uncompress (ZcStmtA.uncompress_stmtA) from the inner statement: the wrapper's 48-byte frame, *destLen's copy
      at sp - 32 and the value sourceLen at sp - 40 the inner call works on; only *destLen is stored back *)
  Theorem uncompress_of_z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.uncompress_stmtA AI RESV INF_IMG.
  Proof.
    unfold ZcStmtA.uncompress_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen inb junk PRE IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8
      CSRC CDST CDLC HBS HBD AP1 AP2 AP3 SRCI DSTI DLCI SRC47 DST47 DLC47 SLS SLD SLDL DLCF SMF0 UCHW.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    set (LBk := map to_ablock (LB ++ LBL) ++ FK) in *.
    hideU AP1. hideU AP2. hideU AP3.
    set (SP := bv_unsigned sp) in *.
    pose proof (ZcC2WrapA.bvu64 sp) as SPb. fold SP in SPb.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold ZcStmtA.ZC_STACK_A in LOSP'.
    unfold AB.AIMG_HI in AF1.
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    pose proof (HFAKE8 _ _ _ _ _ AH) as FA8.
    assert (CLk : forall a n, ZcStmtA.zc_clientA AI LB FK SP a n -> forall x, a <= x < a + n ->
                    AM.aclient_addr CI LBk SP x)
      by (intros a n H x Hx; exact (aclient_addr_monoU _ _ _ _ x (lbk_subU LB LBL FK) (H x Hx))).
    (* *destLen in a fake frame of FK: inside the fake region, below the stack *)
    destruct DLCF as (fc0 & FA0 & fk0 & HFK & HF1 & HF2).
    assert (HFKb : In (AB.mkABlock (AB.ABFake fc0) FA0 fk0) LBk) by (apply in_or_app; right; exact HFK).
    pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (_ & ZF).
    pose proof (ZF fc0 FA0 fk0 HFKb) as (ZF1 & ZF2 & _).
    assert (DLO : dlc + 8 <= lo) by lia.
    assert (SRCB : src + zlength inb <= ATOP).
    { destruct HBS as ([[p A] n] & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3, H1, H2. lia. }
    assert (DSTB : dst + dlen <= ATOP).
    { destruct HBD as [([[p A] n] & Hin & H1 & H2)|(c & A & k & Hk & H1 & H2)].
      - assert (Hb : In (to_ablock (p, A, n)) LBk)
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3, H1, H2. lia.
      - assert (Hb : In (AB.mkABlock (AB.ABFake c) A k) LBk) by (apply in_or_app; right; exact Hk).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
    destruct (cell_sh0 RNG m dlc SLDL D8 DLCI DLC47) as (DSH0 & RD & RDS & DAM).
    assert (DMAP : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None).
    { destruct DLC as (_ & W). cbn [Cells.cells_size Cells.csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m dlc 8 W ltac:(right; lia)). }
    assert (ZIL : bv_unsigned (wz (zlength inb)) = zlength inb) by (apply u_zw_small; lia).
    (* ================= the prologue ================= *)
    match goal with |- implMDA ?R ?C ?S ?Q ?MS0 =>
      refine (ZcLiftA.implMDA_evtF R C S Q (fun ms => implMDA R C S Q ms) MS0 _ (fun ms' H => H)) end.
    refine (uw_top_pro _ RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz (zlength inb)) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen MI RT STK HHI ltac:(lia) ltac:(lia) SP16
              ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIM DLCI DLO D8 ltac:(lia) DLC SLDL _).
    intros m1 x14 MI1 RTC1 C32 C40 C24 C16 CR8 AG1 G1.
    rewrite ZIL in C40.
    apply evtF_done.
    assert (AGW : agree_out [(SP - 48, 48)] m m1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(SP - 48, 48)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (SHO : forall P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n ->
                    disj_franges [(SP - 48, 48)] (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n HP0 HPn Hn x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (USP : bv_unsigned (zw (SP - 48)) = SP - 48) by (apply u_zw_small; lia).
    assert (UDL : bv_unsigned (zw dlc) = dlc) by (apply u_zw_small; lia).
    assert (UWR : bv_unsigned (zw ZcU2EpiA.pcz_uwr) = AddrAU.f_uncompress + 0x54) by (vm_compute; reflexivity).
    assert (HA1 : AHEAPa L RNG (psa_m s) LBk m1).
    { eapply (AM.AI_frame AI L RNG (psa_m s) _ m m1 [(SP - 48, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m m1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (IMG1 : INF_IMG m1).
    { apply (img_keep m m1 lo IMG0 ltac:(lia) ltac:(lia)); [| exact G1]. intros x Hx. apply AG1. lia. }
    pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as SKm1.
    (* ---- the inner pre ---- *)
    assert (PREK : ZcC2WrapA.zc_preK AI RESV ZcC2WrapA.ZC_STACK_Z L RNG d s LB LBL FK m1 (zw ZcU2EpiA.pcz_uwr)
                     (zw (SP - 48)) tp fc lo ZcStmtA.UNZ_MALLOCS ZcStmtA.UNZ_FREE_RAS ZcStmtA.ZC_VER_U).
    { unfold ZcC2WrapA.zc_preK. rewrite !USP. fold LBk.
      pose proof RTC1 as (_ & UAR1 & _).
      split; [exact HA1|]. split; [exact ARS|]. split; [exact HCI|]. split; [exact LBR|].
      split; [exact (ZcC2WrapA.aef_cells_agreeW m m1 d _ AEF AGW IMGK)|].
      split; [exact DS32|]. split; [exact DAN|]. split; [exact DAT|]. split; [exact DCF|]. split; [exact IDS|].
      split; [exact RFK|]. split; [exact UAR1|]. split; [exact SMF|]. split; [exact MI1|]. split; [exact RTC1|].
      split.
      { destruct ERR as (errv & HE). exists errv.
        apply (ZcC2WrapA.img_cells_agreeW m m1 _ _ _ HE AGW IMGK); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
      split; [exact (ZcC2TopA0.stk_growZ m m1 lo SP (SP - 48) STK G1 ltac:(lia) ltac:(lia))|].
      split; [exact ATL|]. split; [exact HHI|]. split; [unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A; lia|].
      split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split.
      { unfold stk_shz0 in SZ |- *. unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        assert (S0 : shz0 S6.s6a_segs m (SP - 48 - (65536 - 64)) (65536 - 64)).
        { exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 (SP - 48 - (65536 - 64)) (65536 - 64)
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ). }
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0].
        apply SHO; lia. }
      split.
      { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *. unfold ZcC2WrapA.ZC_STACK_Z, ZcStmtA.ZC_STACK_A in *.
        apply (ZcC2WrapA.wr_at_pwW m m1).
        - destruct SW as (W0 & W1 & W). unfold nshz, shadow_of, SHB in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
          split; [lia|]. split; [Z.div_mod_to_equations; lia|].
          intros i Hi. replace ((SP - 48 - (65536 - 64)) / 8 + 2147450880 + i)
            with ((SP - 65536) / 8 + 2147450880 + (i + 2)) by (Z.div_mod_to_equations; lia).
          apply W. Z.div_mod_to_equations; lia.
        - intros x Hx Hw. exact (ShadowKitA.wmono_grow _ m m1 G1 x Hw). }
      split; [exact TP|]. split; [vm_compute; reflexivity|]. split; [exact FRM|].
      split; [exact MAL|]. split; [exact MAL0|]. split; [exact FRE|].
      assert (EVP : 0 <= ZcStmtA.ZC_VER_U /\ ZcStmtA.ZC_VER_U + 1 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
      split.
      { eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact VB| exact AGW|]. intros i Hi. cbn in Hi.
        apply (IMGK ZcStmtA.ZC_VER_U 1); lia. }
      split.
      { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
        eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact HU| exact AGW|]. intros i Hi. cbn in Hi.
        replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges] in Hin.
        unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      split; [exact RLO|]. split; [exact RLS|]. split; [exact RIM|]. exact RIS. }
    assert (LCELL : forall c, SP - 48 <= c -> c + 8 <= SP -> c mod 8 = 0 -> len_cellA RNG m1 c).
    { intros c H1 H2 H3. unfold len_cellA. split.
      - unfold stk_shz0 in SZ. unfold ZcStmtA.ZC_STACK_A in SZ.
        assert (S0 : shz0 S6.s6a_segs m c 8)
          by exact (ShadowKitA.shz0_sub psegs m (SP - 65536) 65536 c 8
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ).
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0]. apply SHO; lia.
      - split; [unfold amem_rng; right; unfold HIGHMEM_LO; lia|].
        split; [eapply rng_sub; [exact RLO | lia | lia]|].
        eapply rng_sub; [exact RLS | |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    assert (RW1 : forall c v, SP - 48 <= c -> c + 8 <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m1 c 8 v ->
                    rw_cells psegs m1 c [C8 (wz v)]).
    { intros c v H1 H2 C. apply ZcC2WrapA.rw8_of_wrW; [| exact C].
      pose proof SKm1 as (_ & _ & SK).
      split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (SK (c + i) ltac:(lia))). }
    (* ================= the inner call ================= *)
    eapply (ZcC2WrapA.implMDA_post_evtW RNG _ s _
              (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                 zc_postuK AI ZcC2WrapA.ZC_STACK_Z (zw ZcU2EpiA.pcz_uwr) (zw (SP - 48)) gp tp (zw dlc)
                   (zw (dlc / 2 ^ 3 + 2147450880)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s
                   LB LBL FK m1 lo dst dlen (SP - 32) (SP - 40) rcv out dlen' slen' d' s' RNG' ms')).
    { refine (INNER L RNG d s LB LBL FK m1 (zw ZcU2EpiA.pcz_uwr) (zw (SP - 48)) gp tp t0 t1 t2 (zw dlc)
                (zw (dlc / 2 ^ 3 + 2147450880)) x14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc lo dst (SP - 32) src (SP - 40) dlen inb junk PREK IMG1 _ INBB INL SRC0 _ _ DL DST0
                (RW1 (SP - 32) dlen ltac:(lia) ltac:(lia) C32) ltac:(Z.div_mod_to_equations; lia)
                (RW1 (SP - 40) (zlength inb) ltac:(lia) ltac:(lia) C40) ltac:(Z.div_mod_to_equations; lia) ltac:(lia)
                _ _ _ _ HBS HBD AP1 ltac:(right; lia) ltac:(right; lia) ltac:(right; lia) ltac:(right; lia)
                ltac:(left; lia) SRCI DSTI ltac:(lia) ltac:(lia) SRC47 DST47 ltac:(lia) ltac:(lia) _ _
                (LCELL (SP - 32) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia))
                (LCELL (SP - 40) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia))
                SMF0 UCHW).
      - eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact INB| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi. unfold zlength in *. lia.
      - eapply (ShadowKitA.bytes_at_agree psegs _ m m1); [exact PAD| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. cbn in Hi. lia.
      - eapply (ShadowKitA.rw_cells_agree psegs _ m m1); [exact DSTC| exact AGW|]. intros x Hx Hin.
        cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        lia.
      - rewrite USP. intros x Hx. exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 48) x ltac:(lia) (CSRC x Hx)).
      - rewrite USP. intros x Hx. exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 48) x ltac:(lia) (CDST x Hx)).
      - rewrite USP. intros x Hx. left. lia.
      - rewrite USP. intros x Hx. left. lia.
      - apply (ZcC2WrapA.slice_okA_frame RNG m m1 _ _ _ SLS AGW G1). intros P n H1 H2 H3. apply SHO; lia.
      - apply (ZcC2WrapA.slice_okA_frame RNG m m1 _ _ _ SLD AGW G1). intros P n H1 H2 H3. apply SHO; lia. }
    intros [[[[rcv out] dlen'] slen'] d'] s' RNG' ms' POST. cbv beta iota in POST.
    destruct POST as (FPK & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                      & fc' & m2 & junk' & -> & FRM' & ED2 & TK2 & HA2 & SO2 & AEF2 & MI2 & RT2 & ERR2 & ST2 & SZ2
                      & PR2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & RCV & DLE & DLR & SLR).
    rewrite ret_pc_uwr. rewrite !USP in ST2, SZ2, PR2. fold LBk in HA2, PR2. unfold hideU in AP2.
    (* ---- what the inner call kept of the caller's addresses ---- *)
    assert (K2 : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk (SP - 48) a -> AddrAU.img_hi <= a ->
                 ~ (dst <= a < dst + dlen) -> ~ (SP - 40 <= a < SP - 24) ->
                 m2 (Mem.wa a) = m1 (Mem.wa a)
                 /\ (wview psegs m1 (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC Hi H1 H2. apply PR2; [exact Ha | exact HC |].
      intros X. unfold ZcStmtA.zcXA, A_hookStmt.hook_XA in X.
      assert (E : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ AddrAU.d_fa_n + 4 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi)
        by (vm_compute; repeat split; discriminate).
      destruct X as [X|[X|[(_ & X)|[[X|X]|X]]]]; lia. }
    assert (KW2 : forall x : word, (SP - 48 <= bv_unsigned x < SP - 40 \/ SP - 24 <= bv_unsigned x < SP) ->
                    m2 x = m1 x).
    { intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx ltac:(left; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. exact E. }
    assert (DSH : forall a, SHB <= a < HIGHMEM_LO -> ~ (dst <= a < dst + dlen)).
    { pose proof (SLD dst (Z.max 1 dlen) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (DAD & _) & _).
      intros a Ha Hd. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
    pose proof DAM as DAM'. unfold amem_rng, SHB, HIGHMEM_LO in DAM'.
    assert (KSH2 : forall a', (ATOP <= a' < 2 ^ 47 \/ AB.in_fake LBk a') ->
                     m2 (Z_to_bv 64 (AsanEmbed.shad a')) = m (Z_to_bv 64 (AsanEmbed.shad a'))).
    { intros a' Ha'.
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [X|(c & A & n & Hin & X)]; [lia|].
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & B2 & B3). cbn in B1, B2, B3.
        unfold AB.AIMG_HI in B1. lia. }
      assert (XB : SHB <= AsanEmbed.shad a' < HIGHMEM_LO).
      { unfold AsanEmbed.shad, AsanEmbed.ASHOFF, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      pose proof XB as XB'. unfold SHB, HIGHMEM_LO in XB'.
      assert (HCs : AM.aclient_addr CI LBk (SP - 48) (AsanEmbed.shad a')).
      { right. right. right. exists a'. split; [destruct Ha' as [X|X]; [left; exact X| right; right; exact X]| reflexivity]. }
      destruct (K2 (AsanEmbed.shad a') ltac:(lia) HCs ltac:(lia) (DSH _ XB) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite E. apply AG1.
      change (Z_to_bv 64 (AsanEmbed.shad a')) with (zw (AsanEmbed.shad a')). rewrite u_zw_small by lia. lia. }
    destruct (cell_end AI L RNG RNG' (psa_m s) (psa_m s') LBk m m2 SP lo dlc AH HA2 FPK ATL ltac:(lia) FA8 KSH2
                D8 DLCI DLC47 DSH0 RD RDS (CLk _ _ CDLC dlc ltac:(lia)) ltac:(unfold SHB, HIGHMEM_LO; lia))
      as (RD' & RDS' & DSH2).
    (* ---- the epilogue's premises ---- *)
    assert (C16' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 48 + 16) 8 dlen').
    { replace (SP - 48 + 16) with (SP - 32) by ring. exact (ZdDeflRepA.rw8_cellA m2 _ _ DLC2). }
    assert (C40' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 48 + 40) 8 (bv_unsigned ra)).
    { replace (SP - 48 + 40) with (SP - 8) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact CR8]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C32' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 48 + 32) 8 (bv_unsigned s0)).
    { replace (SP - 48 + 32) with (SP - 16) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C16]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (SP - 48 + 24) 8 (bv_unsigned s1)).
    { replace (SP - 48 + 24) with (SP - 24) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C24]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (CDS2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell S6.s6a_segs m2 (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [Z.div_mod_to_equations; lia| exact DSH2]).
    assert (WD2 : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m2 x <> None).
    { intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 48) _ ltac:(lia) (CLk _ _ CDLC _ Hx))
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. rewrite E, AG1 by lia. exact (DMAP x Hx). }
    assert (RSw : rng RNG' (SP - 48) 48)
      by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNG' (SP - 48) 48 FPK ltac:(lia)); eapply rng_sub; [exact RLO | lia | lia]).
    assert (DLN' : 0 <= dlen' < 2 ^ 64) by lia.
    (* ================= the epilogue ================= *)
    refine (uw_top_epi _ RNG' m2 FR' fc' gp tp t0' t1' t2' (wz rcv) a1' a2' a3' a4' a5' a6' a7'
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' (SP - 48) dlc dlen' (bv_unsigned ra) (bv_unsigned s0)
              (bv_unsigned s1) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia) DLCI DLC47 D8 ltac:(right; lia)
              DLN' (ZcC2WrapA.bvu64 ra) RA2 (ZcC2WrapA.bvu64 s0) (ZcC2WrapA.bvu64 s1)
              CDS2 C16' C24' C32' C40' WD2 RSw RD' RDS' _).
    intros m3 a1'' CD3 AG3 G3.
    apply evtF_done. cbv beta iota. unfold ZcStmtA.zc_postuA.
    split; [exact FPK|].
    exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
    split.
    { replace (SP - 48 + 48) with SP by ring. unfold SP. rewrite !zw_u.
      assert (RP : ret_pc ra = ra).
      { rewrite <- (zw_u ra). unfold zw. apply MState.ret_pc_even; [exact (ZcC2WrapA.bvu64 ra) | exact RA2]. }
      rewrite RP. reflexivity. }
    split; [exact FRM'|]. split; [exact ED2|]. split; [exact TK2|].
    assert (AG3' : agree_out [(dlc, 8)] m2 m3).
    { intros x Hx. apply AG3. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK3 : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(dlc, 8)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    split.
    { eapply (AM.AI_frame AI L RNG' (psa_m s') _ m2 m3 [(dlc, dlc + 8)] HA2).
      - intros x Hx. cbn [outside] in Hx. apply AG3. lia.
      - exact (ShadowKitA.wmono_grow _ m2 m3 G3).
      - constructor; [| constructor]. cbn [fst snd]. right. left.
        exists (AB.mkABlock (AB.ABFake fc0) FA0 fk0). split; [exact HFKb|]. cbn. lia. }
    split; [exact SO2|].
    split; [exact (ZcC2WrapA.aef_cells_agreeW m2 m3 d' _ AEF2 AG3' IMGK3)|].
    split.
    { eapply IbRt6a.mem_inv_agree; [exact AG3' | | exact MI2]. intros x Hx. cbn [in_franges] in Hx. apply WD2. lia. }
    split; [exact (IbRt6a.rt_cellsA_agree _ m2 m3 AG3' (IMGK3 0 AddrAU.img_hi ltac:(lia) ltac:(lia)) RT2)|].
    split.
    { destruct ERR2 as (errv & HE). exists errv.
      apply (ZcC2WrapA.img_cells_agreeW m2 m3 _ _ _ HE AG3' IMGK3); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    split.
    { assert (STa : stk psegs m2 lo SP).
      { apply (stk_merge psegs m2 lo (SP - 48) SP ST2); [| lia].
        destruct (stk_split psegs m1 lo (SP - 48) SP SKm1 ltac:(lia)) as (_ & SK1').
        destruct (stk_split psegs m1 (SP - 48) (SP - 40) SP SK1' ltac:(lia)) as (SKa & SKb).
        destruct (stk_split psegs m1 (SP - 40) (SP - 24) SP SKb ltac:(lia)) as (_ & SKc).
        apply (stk_merge psegs m2 (SP - 48) (SP - 40) SP).
        - apply (ZcC2WrapA.stk_keep_grow m1 m2 (SP - 48) (SP - 40) SKa ltac:(lia) ltac:(lia)).
          intros a Ha. apply K2; [lia | left; lia | lia | lia | lia].
        - apply (stk_merge psegs m2 (SP - 40) (SP - 24) SP).
          + apply (stk_merge psegs m2 (SP - 40) (SP - 32) (SP - 24)).
            * pose proof (stk_of_rw_cells psegs m2 _ _ (SLC2 ltac:(lia))) as SB.
              match type of SB with stk _ _ _ ?B => replace B with (SP - 32) in SB by (cbn; lia) end. exact SB.
            * pose proof (stk_of_rw_cells psegs m2 _ _ DLC2) as SB.
              match type of SB with stk _ _ _ ?B => replace B with (SP - 24) in SB by (cbn; lia) end. exact SB.
            * lia.
          + apply (ZcC2WrapA.stk_keep_grow m1 m2 (SP - 24) SP SKc ltac:(lia) ltac:(lia)).
            intros a Ha. apply K2; [lia | left; lia | lia | lia | lia].
          + lia.
        - lia. }
      apply (ZcC2WrapA.stk_keep_grow m2 m3 lo SP STa ltac:(lia) ltac:(lia)).
      intros a Ha. split.
      - apply AG3. rewrite Mem.wa_unsigned by lia. lia.
      - intros W. exact (ShadowKitA.wmono_grow _ m2 m3 G3 _ W). }
    split.
    { unfold stk_shz0 in SZ |- *. unfold ZcStmtA.ZC_STACK_A in *.
      apply (ZcC2KeepA.shz0_keep_pw m m3 (SP - 65536) 65536);
        [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
        | unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
        | | exact SZ].
      intros x Hx. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      assert (XS : SHB <= bv_unsigned x < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
      pose proof XS as XS'. unfold SHB, HIGHMEM_LO in XS'.
      assert (HCx : AM.aclient_addr CI LBk (SP - 48) (bv_unsigned x)).
      { right. right. right. exists (8 * (bv_unsigned x - AsanEmbed.ASHOFF)).
        split; [left; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia|].
        symmetry. apply AM.shad_unshad. }
      destruct (K2 (bv_unsigned x) Bx HCx ltac:(lia) (DSH _ XS) ltac:(lia)) as (E2 & _).
      unfold Mem.wa in E2. rewrite MState.Z_to_bv_bv_unsigned in E2.
      rewrite AG3 by lia. rewrite E2. apply AG1. lia. }
    split.
    { intros a Ha HC NX.
      assert (NS : a < lo \/ SP <= a).
      { destruct (Z_lt_le_dec a SP) as [L1|L1]; [left | right; exact L1].
        exact (ZcC2WrapA.client_below_sp AI _ _ _ _ _ SP lo a AH ATL HHI HC L1). }
      assert (NXo : ~ ZcStmtA.zcXA dst dlen (SP - 32) (SP - 40) a).
      { intros X. apply NX. unfold ZcStmtA.zcXA in X |- *.
        destruct X as [X|[X|[(_ & X)|X]]]; [left; exact X | dlia_l | dlia_l | right; right; right; exact X]. }
      pose proof (PR2 a Ha (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 48) a ltac:(lia) HC) NXo) as (E2 & W2).
      assert (NXd : ~ (dlc <= a < dlc + 8)) by (intros X; apply NX; unfold ZcStmtA.zcXA; right; left; exact X).
      assert (E1 : m1 (Mem.wa a) = m (Mem.wa a)) by (apply AG1; rewrite Mem.wa_unsigned by lia; lia).
      assert (E3 : m3 (Mem.wa a) = m2 (Mem.wa a)) by (apply AG3; rewrite Mem.wa_unsigned by lia; lia).
      split; [rewrite E3, E2, E1; reflexivity|].
      intros W. apply (ShadowKitA.wmono_grow _ m2 m3 G3). apply W2. exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [exact OL2|]. split; [exact OB2|].
    split.
    {
      eapply (ShadowKitA.rw_cells_agree psegs _ m2 m3); [exact OUT2| exact AG3'|]. intros x Hx Hin.
      cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx.
      rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id in Hx by lia. unfold zlength in *. lia. }
    split.
    { apply ZcC2WrapA.rw8_of_wrW; [| exact CD3].
      destruct DLC as (_ & WD0). cbn [Cells.cells_size Cells.csize] in WD0.
      apply (ZcC2WrapA.wr_at_pwW m m3 dlc 8 WD0). intros x Hx W. pose proof (ZcC2WrapA.bvu64 x) as Bx.
      apply (ShadowKitA.wmono_grow _ m2 m3 G3).
      destruct (K2 (bv_unsigned x) Bx (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 48) _ ltac:(lia) (CLk _ _ CDLC _ Hx))
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & W2).
      unfold Mem.wa in W2. rewrite MState.Z_to_bv_bv_unsigned in W2. apply W2.
      exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [intros C; exfalso; exact (C eq_refl)|].
    split; [exact RCV|]. split; [exact DLE|]. split; [exact DLR|]. exact SLR.
  Qed.
End UGen.

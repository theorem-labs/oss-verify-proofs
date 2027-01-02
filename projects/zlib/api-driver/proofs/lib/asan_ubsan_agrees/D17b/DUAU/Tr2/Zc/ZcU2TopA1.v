(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2TopA1.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2TopA1.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the 11-15 image span (hex) -> the AU image span by AU-FIXED (1 premise);       the placed ASan twin's proof-only     edits word for word (hunks 4 12-21).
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
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (2 patches). u2_ii_post names the both code's registers at inflateInit_'s entry: x19 = destLen's cell (the template: left), x21 = left (the template: sourceLen's shadow address), and the frame word fz_of SP + 16 holds sourceLen's shadow address (the template: destLen's cell). u2_to_iinit's premises are the template's. *)
(* reloc14 0d4a697fbdb393b18a5f6509da256039 *)
(* unit-d            (ZC on ASan, W5): uncompress2 from its entry to inflateInit_'s entry with the heap, on the dsl ASan
   image: ZcC2TopA1.c2_to_dinit at uncompress2's frame. ZcU2EntA4.u2_entry_pre (the prologue and
   __asan_stack_malloc_2), then ZcU2EntA5.u2_mid (the frame, the checks, __asan_memset). *destLen's and *sourceLen's
   cells cross stack_malloc as client bytes the call keeps (ZcC2TopA0.client_app_keep); the heap crosses u2_mid's
   writes by AI_frame (the fake block, its shadow, the frame's slots, the stack window and its shadow, *destLen byte by
   byte). The post [u2_ii_post] is the state inflateInit__zcA takes and what the rest of the walk reads. NEW. *)
(* zlib 1.4 (              ,           ): from uncompress2_z's entry (pcz_u2; the wrappers come in ZcU2MainA), over the
   1.4 u2_entry_pre / u2_mid: the post names the 1.4 registers (s2 = F, s3 = left, s4 = sourceLen's cell, s5 = its
   shadow address, s6 = source, s11 = len), the frame words FA + 8 / 16 / 24 (destLen's shadow address, destLen, dest),
   no one-byte buffer and so no shadow byte 22, and *destLen unchanged (the heap's frame step still lists its bytes:
   harmless). The argument checks' facts (0 < src, 0 < dst) are premises. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2TopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EntA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Step Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               steps 1 + 3 (                      method, text-local; measured against the plain build) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
#[local] Abbreviation mem := (word -> option byte).

Section Top1.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Hypothesis HSM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 2.
  Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** the state at inflateInit_'s entry *)
  Definition u2_ii_post (L : AB.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list AB.ablock) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32) (R0 : bvmap 5 word) (SP dst dlc src sl slen dlen : Z)
      (ms' : machine_state) : Prop :=
    exists (F : Z) (R : bvmap 5 word) (M : mem) (a b : list byte),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_iinit_) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs) /\ RF.rfull R
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA3.pcz_u2ii_ret /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_uncompr____str /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 112
      (* BOTH (b3): s3 (x19) keeps destLen's cell and s5 (x21) is left (the template: x19 = left, x21 =
         sourceLen's shadow address, which the both code parks in the frame word 16) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlen
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slen
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R0 4
      (* the heap with the fake frame *)
      /\ AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA4.FKBo 2 F :: LBk) M
      /\ 0 < F /\ F mod 64 = 0 /\ AB.ablk F (F + 256) /\ AB.al_fake L <= F /\ F + 256 <= AB.al_fake L + AF.FAKESZ
      (* the frame (zlib 1.4): the save area, frame 8 = destLen's shadow address, 16 = destLen, 24 = dest, 48 = F *)
      /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA1.c2_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R0 (Z_to_bv 5 r))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP + 8) 8 (dlc / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP + 16) 8 (sl / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP + 24) 8 dst /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP + 48) 8 F
      (* the fake frame: the stream as inflateInit_ takes it, its zero shadow, the flag word *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (F + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 52 a; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 b]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (F + 32) 112
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (F + 248) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (AF.fflag L 2 F))]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M F 256
      /\ (forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (* *destLen, unchanged (1.4 writes it after the loop only) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M dlc 8 dlen
      (* the machine *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP) 4096
      (* how M relates to the caller's m *)
      /\ (forall x : word, ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP - 4096 <= bv_unsigned x < SP) ->
            ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP - 4096), 512); (dlc, 8)]) (bv_unsigned x) ->
            M x = m x)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(dlc, 8)] LBk m M
      /\ (forall x : word, m x <> None -> M x <> None).

  (** one length cell (8 bytes, client) of the caller across the prologue and stack_malloc: its value, its shadow
      byte, its apartness from the fake frame and the stack window *)
  Lemma u2_len_cell : forall (L : AB.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list AB.ablock)
      (m M1 : mem) (lo SP F p v : Z),
    AHEAPa L RNG st LBk m -> AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA4.FKBo 2 F :: LBk) M1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 65472 <= SP -> SP <= AB.al_top L -> SP mod 16 = 0 -> AB.al_top L <= 2 ^ 47 ->
    AB.al_fake L <= F -> F + 256 <= AB.al_fake L + AF.FAKESZ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    (forall x : word, ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP <= bv_unsigned x < SP) ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP) 4096) (bv_unsigned x) -> M1 x = m x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LBk m M1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v)] -> p mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= p -> p + 8 <= 2 ^ 47 -> 0 <= v < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng p 8 -> (forall x, p <= x < p + 8 -> AM.aclient_addr CI LBk SP x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 p 8 v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (p / 2 ^ 3 + 2147450880) 1 0
    /\ (p + 8 <= F \/ F + 256 <= p) /\ (p + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.fz_of SP - 4096 \/ SP <= p) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng p 8.
  Proof.
    intros L RNG st LBk m M1 lo SP F p v AH HA1 ATL LOSP SPT SP16 Ly3 FIN1 FIN2 DAF AG1 FKK1 PLC P8 PIMG P47 PV PSZ PAM PCL.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). unfold ZC_SAVE in Fa1.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let w := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = w) by reflexivity.
    unfold AB.AIMG_HI in AF1.
    assert (HCI : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI)
      by (intros iv Hiv; split; [exact (AM.AI_aci_lo AI iv Hiv)| exact (AM.AI_aci_img AI iv Hiv)]).
    assert (HB : forall b, In b LBk -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb)).
    unfold AF.FAKESZ in FIN2, AF2, DAF. unfold amem_rng, SHB, HIGHMEM_LO in DAF.
    assert (KEEP1 : forall x : word, ~ (lo <= bv_unsigned x < SP) -> ~ in_franges (FrameA.fake_out L) (bv_unsigned x) ->
              ~ (SHB <= bv_unsigned x < HIGHMEM_LO) -> ~ in_franges [] (bv_unsigned x) -> M1 x = m x).
    { intros x X1 X2 X3 _. apply AG1; [lia|]. rewrite in_franges_appZ. intros [Y|Y]; [exact (X2 Y)|].
      cbn [stk_out in_franges] in Y. unfold Callee6a.AM_STK, shadow_of, SHB, HIGHMEM_LO, nshz in *.
      rewrite !Z.shiftr_div_pow2 in Y by lia. change (2 ^ 3) with 8 in Y. Z.div_mod_to_equations. lia. }
    assert (FKK1' : FrameA.fk_keep_out [] LBk m M1) by (intros a Ha _ Hb; exact (FKK1 a Ha Hb)).
    assert (PB : forall x, p <= x < p + 8 -> M1 (Z_to_bv 64 x) = m (Z_to_bv 64 x)).
    { intros x Hx. eapply (client_app_keep CI LBk L SP lo [] m M1 x HCI HB ltac:(unfold AB.AIMG_HI; lia) KEEP1 FKK1'
                             ltac:(unfold AB.AIMG_HI; lia) ltac:(unfold AF.FAKESZ; lia) ATL ltac:(lia) ltac:(lia) (PCL x Hx)).
      - unfold amem_rng in PAM. unfold SHB, HIGHMEM_LO in *. lia.
      - intros []. }
    assert (CP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 p 8 v).
    { apply (cell_keep_pw m M1); [lia| cbn; lia| |exact (ZdDeflRepA.rw8_cellA m p v PLC)].
      intros x Hx. cbn in Hx. rewrite <- (Z_to_bv_bv_unsigned x). apply PB. lia. }
    assert (DD : 0 <= p / 2 ^ 3 /\ p / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of p = p / 2 ^ 3 + 2147450880) by apply shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (p / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct PSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz p 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (SD1 : M1 (Z_to_bv 64 (p / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { rewrite <- SD0.
      destruct (client_app_cases CI LBk SP p HCI HB (PCL p ltac:(lia))
                  ltac:(unfold amem_rng in PAM; unfold SHB, HIGHMEM_LO in *; lia)) as [H|[[_ H]|H]].
      - apply AG1; rewrite u_zw_small by lia; [lia|]. rewrite in_franges_appZ.
        cbn [FrameA.fake_out stk_out in_franges]. unfold Callee6a.AM_STK, shadow_of, SHB, AF.FAKESZ, nshz in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - unfold AB.AIMG_HI in H. lia.
      - destruct H as (b & Hb & Hb1 & Hb2). destruct b as [[q|cls] A n]; cbn [AB.ab_addr AB.ab_size] in Hb1, Hb2.
        + pose proof (AM.AI_block AI _ _ _ _ _ q A n AH Hb) as (_ & (_ & _ & _ & A16) & _ & _ & BS0 & _).
          pose proof (AM.AI_block AI _ _ _ _ _ q A n HA1 (or_intror Hb)) as (_ & _ & _ & _ & BS1 & _).
          assert (EG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + (p - A) / 8 = p / 2 ^ 3 + 2147450880).
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
            Z.div_mod_to_equations. lia. }
          specialize (BS0 ((p - A) / 8) ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia)).
          specialize (BS1 ((p - A) / 8) ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia)).
          unfold Mem.wa in BS0, BS1. rewrite EG in BS0, BS1. rewrite BS1, <- BS0. reflexivity.
        + rewrite <- ESD. apply FKK1; [rewrite ESD; lia|]. right. exists p. split; [| reflexivity].
          exists cls, A, n. split; [exact Hb| lia]. }
    assert (CPS1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 (p / 2 ^ 3 + 2147450880) 1 0) by (apply cell1_0_of_byte; [lia| exact SD1]).
    assert (NDUP : List.NoDup (FKBo 2 F :: LBk)) by exact (AM.AI_blocks_nodup AI _ _ _ _ _ HA1).
    assert (PXB : forall x, p <= x < p + 8 -> (x + 1 <= F \/ F + 256 <= x) /\ (x + 1 <= fz_of SP - 4096 \/ SP <= x)).
    { intros x Hx.
      destruct (client_app_cases CI LBk SP x HCI HB (PCL x Hx)
                  ltac:(unfold amem_rng in PAM; unfold SHB, HIGHMEM_LO in *; lia)) as [H|[[_ H]|H]].
      - split; right; lia.
      - unfold AB.AIMG_HI in H. lia.
      - destruct H as (b & Hb & Hb1 & Hb2). pose proof (HB b Hb) as (B1 & B2 & B3).
        assert (NE : b <> FKBo 2 F) by (intros ->; inversion NDUP; contradiction).
        pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ b (FKBo 2 F) HA1 (or_intror Hb) (or_introl eq_refl) NE) as DJ.
        cbn [AB.ab_addr AB.ab_size] in DJ. rewrite fk_fsize2 in DJ. split; lia. }
    pose proof (PXB p ltac:(lia)) as (PXF0 & PXS0). pose proof (PXB (p + 7) ltac:(lia)) as (PXF7 & PXS7).
    split; [exact CP1|]. split; [exact CPS1|]. split; [lia|]. split; [lia| exact PAM].
  Qed.

  Lemma u2_to_iinit : forall (L : AB.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list AB.ablock)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src sl slen dlen : Z),
    AHEAPa L RNG st LBk m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LBk 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 65472 <= bv_unsigned sp ->
    bv_unsigned sp <= AB.al_top L -> bv_unsigned sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (bv_unsigned sp) 65472 -> tp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (AB.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> AF.afake_rng L RNG ->
    (* zlib 1.4: uncompress2_z's argument checks pass *)
    0 < src < 2 ^ 47 -> 0 < dst < 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    (* *destLen *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlen)] -> dlc mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
    0 <= dlen < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
    (forall x, dlc <= x < dlc + 8 -> AM.aclient_addr CI LBk (bv_unsigned sp) x) ->
    (* *sourceLen *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sl [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slen)] -> sl mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sl -> sl + 8 <= 2 ^ 47 ->
    0 <= slen < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sl 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng sl 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG sl 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sl / 2 ^ 3 + 2147450880) 1 ->
    (forall x, sl <= x < sl + 8 -> AM.aclient_addr CI LBk (bv_unsigned sp) x) ->
    (sl + 8 <= dlc \/ dlc + 8 <= sl) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (u2_ii_post L RNG st LBk m FR fc
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dst) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (bv_unsigned sp) dst dlc src sl slen dlen)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dst) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw src) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl) a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EntA1.pcz_u2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG st LBk m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dst dlc src sl slen dlen AH SMF MI RT STK ATL HHI LOSP SPT SP16 SZ TP RLO RIMG RFK Hsrc Hdst DAF
      DLC D8 DIMG D47 DLN DSZ0 DAM0 DRNG RDS DCL SLC S8 SIMG S47 SLN SSZ0 SAM0 SRNG RSS SCL SDD.
    set (SP := bv_unsigned sp) in *.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). unfold ZC_SAVE in Fa1.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    unfold AB.AIMG_HI in AF1. unfold HIGHMEM_LO in HHI.
    assert (HCI : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI)
      by (intros iv Hiv; split; [exact (AM.AI_aci_lo AI iv Hiv)| exact (AM.AI_aci_img AI iv Hiv)]).
    assert (HB : forall b, In b LBk -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb)).
    (* phase 1: the prologue and __asan_stack_malloc_2 *)
    eapply evtF_cut.
    { exact (u2_entry_pre AI HSM2 L RNG st LBk m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 lo dst dlc src sl AH SMF MI RT STK ATL ltac:(unfold HIGHMEM_LO; lia) LOSP SPT
               SP16 SZ TP RLO RIMG RFK). }
    intros ms1 POST1.
    destruct POST1 as (F & R1 & M1 & -> & RF1 & H2 & H8 & H9 & H10 & H20 & H19 & H22 & H23 & H26 & H1 & H3 & H4 & SV1
                       & C0 & HA1 & F0 & F64 & ABK & FIN1 & FIN2 & SZF & SWF & (j0 & j1 & j2 & jk & FRC)
                       & MI1 & RT1 & SZ1 & AG1 & FKK1 & G1).
    rewrite fk_fsize2 in ABK, FIN2, SZF, SWF. change (Z.to_nat (AF.fk_fsize 2 - 32)) with 224%nat in FRC.
    repeat match goal with H : context [bv_unsigned sp] |- _ => change (bv_unsigned sp) with SP in H end.
    change (bv_unsigned sp) with SP.
    set (FA := fz_of SP) in *.
    (* the two length cells across the prologue and stack_malloc *)
    destruct (u2_len_cell L RNG st LBk m M1 lo SP F dlc dlen AH HA1 ATL ltac:(lia) SPT SP16 Ly3 FIN1 FIN2 DAF AG1 FKK1
                DLC D8 DIMG D47 ltac:(lia) (shz0_shz psegs m dlc 8 ltac:(lia) ltac:(lia) DSZ0) DAM0 DCL)
      as (CD1 & CDS1 & DF & DS & DAM).
    destruct (u2_len_cell L RNG st LBk m M1 lo SP F sl slen AH HA1 ATL ltac:(lia) SPT SP16 Ly3 FIN1 FIN2 DAF AG1 FKK1
                SLC S8 SIMG S47 ltac:(lia) (shz0_shz psegs m sl 8 ltac:(lia) ltac:(lia) SSZ0) SAM0 SCL)
      as (CS1 & CSS1 & SF & SS & SAM).
    unfold AF.FAKESZ in FIN2, AF2. unfold amem_rng, SHB, HIGHMEM_LO, AF.FAKESZ in DAF.
    assert (MD : mapped M1 dlc 8).
    { intros x Hx. apply G1. destruct DLC as (_ & W). cbn [cells_size csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m dlc 8 W ltac:(right; lia) x Hx). }
    assert (MST : mapped M1 (FA - 4096) (SP - FA + 4096)).
    { intros x Hx. apply G1. exact (ZdDeflRepA.mapped_of_stkA m lo SP (FA - 4096) (SP - FA + 4096) STK ltac:(lia)
                                      ltac:(lia) ltac:(lia) x Hx). }
    pose proof RFK as (RFK1 & RFK2 & _).
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RFK2.
    rewrite !Z.shiftr_div_pow2 in RFK2 by lia. change (2 ^ 3) with 8 in RFK2. unfold AF.FAKESZ in RFK1, RFK2.
    assert (RFF : rng RNG F 256) by (eapply rng_sub; [exact RFK1 | lia | lia]).
    assert (RFS : rng RNG (zfsh F) 32).
    { eapply rng_sub; [exact RFK2 | unfold zfsh; change (2 ^ 3) with 8; clear - FIN1 FIN2 F64; Z.div_mod_to_equations; lia
                      | unfold zfsh; change (2 ^ 3) with 8; clear - FIN1 FIN2 F64; Z.div_mod_to_equations; lia]. }
    assert (RWS : CalleeF6a.win_shad_rng RNG (F + 96) 24).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      eapply rng_sub; [exact RFK2 | clear - FIN1 FIN2 F64; Z.div_mod_to_equations; lia
                      | clear - FIN1 FIN2 F64; Z.div_mod_to_equations; lia]. }
    (* phase 2: to inflateInit_'s entry *)
    eapply evtF_cut.
    { exact (u2_mid AMEMSET RNG FR fc R1 M1 SP FA F dst dlc src sl slen dlen j0 j1 j2 jk
               (Z_to_bv 64 (AF.fflag L 2 F)) RF1 H2 H8 H9 H10 H20 H19 H22 H23 H26 eq_refl SP16
               ltac:(unfold HIGHMEM_LO; dlia_l) ltac:(dlia_l) ABK F64 ltac:(dlia_l) FRC SWF DIMG D47 D8 ltac:(dlia_l) DAM DF DS
               CD1 CDS1 MD SIMG S47 S8 ltac:(dlia_l) SAM SF SS SDD CS1 CSS1 Hdst Hsrc MST SZ1 RT1 MI1 RIMG
               ltac:(eapply rng_sub; [exact RLO | dlia_l | dlia_l]) RFF RFS DRNG RDS SRNG RSS RWS). }
    intros ms2 POST2.
    destruct POST2 as (R2 & M2 & a & b & -> & RF2 & K1 & K2 & K10 & K11 & K12 & K8 & K9 & K18 & K19 & K20 & K21 & K22
                       & K23 & K24 & K25 & K26 & K27 & K3 & K4 & CH0 & CH8 & CH16 & SH0 & C8f & C16f & C24f
                       & C48f & CDL & ZS2 & FL2 & AGT & G2 & MI2 & RT2 & STZ2).
    clear CS1 CSS1 RSS SRNG SLC SSZ0 SAM0 SCL.
    unfold Callee6a.AM_STK in AGT, STZ2.
    assert (EZF : zfsh F = shadow_of F) by (rewrite shadow_of_div; reflexivity).
    assert (FD : 0 <= F / 2 ^ 3 /\ F / 2 ^ 3 + 32 <= 2 ^ 44) by (clear - FIN1 FIN2 F64 DAF; Z.div_mod_to_equations; lia).
    assert (NDUP : List.NoDup (FKBo 2 F :: LBk)) by exact (AM.AI_blocks_nodup AI _ _ _ _ _ HA1).
    (* the heap across u2_mid's writes *)
    assert (HA2 : AHEAPa L RNG st (FKBo 2 F :: LBk) M2).
    { apply (AM.AI_frame AI L RNG st _ M1 M2
               ([(F, F + 128); (zfsh F, zfsh F + 24); (FA + 8, FA + 32); (FA + 48, FA + 56); (FA - 4096, FA);
                 (shadow_of (FA - 4096), shadow_of (FA - 4096) + 512)]
                ++ map (fun i => (dlc + i, dlc + i + 1)) [0; 1; 2; 3; 4; 5; 6; 7]) HA1).
      - intros x Hx. apply AGT. cbn [outside map app] in Hx. rewrite in_franges_appZ.
        cbn [in_franges stk_out]. clear - Hx Fa1 Fa2 FIN1 FIN2 DAF F64 HHI LOSP ATL AF1 AF2 Eih AHi DS DF SPT Ly3. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *. intros [Y|Y]; Z.div_mod_to_equations; lia.
      - exact (ShadowKitA.wmono_grow _ M1 M2 G2).
      - apply Forall_app. split.
        + apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons;
            [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]]]]; cbn [fst snd].
          * right. left. exists (FKBo 2 F). split; [left; reflexivity|]. cbn. rewrite fk_fsize2. lia.
          * right. right. right. right. exists 2, F, (AF.fk_fsize 2). split; [left; reflexivity|].
            rewrite fk_fsize2. unfold zfsh, AsanEmbed.ASHOFF. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          * left. left. dlia_l.
          * left. left. dlia_l.
          * left. left. dlia_l.
          * right. right. left. unfold shadow_of, SHB, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
            change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        + apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as (i & <- & Hi). cbn [fst snd].
          assert (Hi8 : 0 <= i < 8) by (clear - Hi; cbn in Hi; lia).   (*                Hi alone (was 19.6 s u), as ZcC2TopA1 *)
          replace (dlc + i + 1 - (dlc + i)) with 1 by lia.
          pose proof (ac_byte CI LBk SP (dlc + i) HCI HB ltac:(dlia_l) (DCL (dlc + i) ltac:(dlia_l))
                        ltac:(unfold amem_rng in DAM; unfold SHB, HIGHMEM_LO in *; dlia_l)) as AC.
          destruct AC as [[X|[X|X]]|[X|X]].
          * left. left. exact X.
          * left. right. left. exact X.
          * destruct X as (cls & A & n & Hin & X). left. right. right. exists cls, A, n. split; [right; exact Hin| exact X].
          * destruct X as (b' & Hb' & X). right. left. exists b'. split; [right; exact Hb'| exact X].
          * right. right. destruct X as [X|[X|(cls & A & n & Hin & X)]]; [left; exact X| right; left; exact X|].
            right. right. exists cls, A, n. split; [right; exact Hin| exact X]. }
    (* the post *)
    apply evtF_done. exists F, R2, M2, a, b.
    split; [reflexivity|]. split; [exact RF2|].
    do 17 (split; [assumption|]).
    split; [rewrite K3; exact H3|]. split; [rewrite K4; exact H4|].
    split; [exact HA2|]. split; [exact F0|]. split; [exact F64|]. split; [exact ABK|]. split; [exact FIN1|].
    split; [unfold AF.FAKESZ; lia|].
    assert (TRM : forall o, FA + 56 <= SP - 160 + o -> 0 <= o -> o + 8 <= 160 ->
                    forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M1 (SP - 160 + o) 8 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M2 (SP - 160 + o) 8 v).
    { intros o Ho Ho0 Ho1 v C. eapply cell_agree_out; [exact AGT | | dlia_l | dlia_l | exact C].
      intros x Hx Hin. cbn in Hx. rewrite in_franges_appZ in Hin. cbn [in_franges stk_out] in Hin.
      clear - Hx Hin Ho Ho0 Ho1 Fa1 Fa2 FD DF DS FIN1 FIN2 DAF HHI LOSP ATL AF1 AF2 Eih.
      unfold nshz, shadow_of, SHB in Hin. rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
      unfold zfsh in Hin. change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia. }
    split.
    { intros r o Hro. pose proof (c2_saved_off r o Hro) as Ho. specialize (SV1 r o Hro). unfold ZC_SAVE in *.
      apply TRM; [dlia_l | dlia_l | dlia_l | exact SV1]. }
    split; [exact C8f|]. split; [exact C16f|]. split; [exact C24f|]. split; [exact C48f|].
    split; [exact ZS2|].
    split.
    { replace 112 with (8 * 14) by lia. apply zc_shz0_of_cells; [dlia_l | Z.div_mod_to_equations; dlia_l | dlia_l | dlia_l |].
      intros i Hi. replace ((F + 32) / 2 ^ 3 + 2147450880 + i) with (zfsh F + (4 + i)).
      - apply SH0. lia.
      - unfold zfsh. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split; [exact FL2|]. split; [exact (IbRt6a.shw_grow M1 M2 _ _ G2 SWF)|].
    split.
    { intros x Hx. apply G2. destruct FRC as (_ & W). cbn [cells_size csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA M1 F _ W ltac:(right; dlia_l) x ltac:(dlia_l)). }
    split; [exact CDL|]. split; [exact MI2|]. split; [exact RT2|]. split; [exact STZ2|].
    split.
    { intros x X1 X2. rewrite in_franges_appZ in X2. rewrite (AGT x), (AG1 x); [reflexivity| | | ].
      - first [ (clear - X1 X2; lia) | dlia_l ].   (*                X1 / X2 first (was 7.0 s u) *)
      - rewrite in_franges_appZ. cbn [stk_out in_franges]. intros [Y|Y]; [apply X2; left; exact Y|].
        clear - X1 X2 Y Fa1 Fa2 FIN1 FIN2 DAF F64 HHI LOSP ATL AF1 AF2 Eih AHi DS DF SPT Ly3. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        apply X2. right. cbn [in_franges]. Z.div_mod_to_equations. lia.
      - rewrite in_franges_appZ. cbn [in_franges stk_out FrameA.fake_out] in X2 |- *.
        (*                ZcC2TopA1's short clear-list first, the long one as the fallback (was 10.3 s u) *)
        first [ (clear - X1 X2 Fa1 Fa2 FIN1 FIN2; unfold nshz, shadow_of, SHB, AF.FAKESZ, zfsh in *;
                 rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
              | (clear - X1 X2 Fa1 Fa2 FIN1 FIN2 DAF F64 HHI LOSP ATL AF1 AF2 Eih AHi DS DF SPT Ly3;
                 unfold nshz, shadow_of, SHB, AF.FAKESZ, zfsh in *; rewrite !Z.shiftr_div_pow2 in * by lia;
                 change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; dlia_l) ]. }
    split.
    { intros x Hx HW Hc. rewrite <- (FKK1 x Hx Hc).
      assert (Ux : bv_unsigned (Z_to_bv 64 x) = x) by (change (Z_to_bv 64 x) with (zw x); apply u_zw_small; lia).
      apply AGT. rewrite Ux. cbn [in_franges] in HW. rewrite in_franges_appZ. cbn [in_franges stk_out].
      destruct Hc as [(b' & Hb' & Hb1 & Hb2)|(a' & (cls & A & n & Hin & HA) & ->)].
      - pose proof (HB b' Hb') as (B1 & B2 & B3).
        assert (NE : b' <> FKBo 2 F) by (intros ->; inversion NDUP; contradiction).
        pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ b' (FKBo 2 F) HA1 (or_intror Hb') (or_introl eq_refl) NE) as DJ.
        cbn [AB.ab_addr AB.ab_size] in DJ. rewrite fk_fsize2 in DJ. unfold AB.AIMG_HI in B1.
        assert (BAM : x < SHB \/ HIGHMEM_LO <= x).
        { destruct b' as [[p|cls] A n]; cbn [AB.ab_addr AB.ab_size] in *.
          - pose proof (AM.AI_block AI _ _ _ _ _ p A n AH Hb') as (_ & (BA & _) & _).
            unfold AB.ablk, AB.KLS in BA. unfold SHB, HIGHMEM_LO.
            first [ (clear - BA Hb1 Hb2; lia) | dlia_l ].   (*                the block's range facts (was 23.4 s u) *)
          - pose proof (FFA _ _ _ _ _ cls A n AH Hb') as (_ & _ & _ & _ & _ & _ & _ & FA1 & FA2).
            unfold AF.FAKESZ in FA2, DAF. unfold SHB, HIGHMEM_LO.
            first [ (clear - FA1 FA2 DAF Hb1 Hb2; lia) | dlia_l ]. }   (*                the fake block's facts (was 11.9 s u) *)
        clear - Hx HW Hb1 Hb2 B1 B2 B3 DJ BAM Fa1 Fa2 FIN1 FIN2 DAF F64 HHI LOSP ATL AF1 AF2 Eih AHi DS DF SPT Ly3. unfold nshz, shadow_of, SHB, HIGHMEM_LO, zfsh in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in *.
        Z.div_mod_to_equations. lia.
      - pose proof (HB _ Hin) as (B1 & B2 & B3). cbn [AB.ab_addr AB.ab_size] in B1, B2, B3.
        assert (NE : AB.mkABlock (AB.ABFake cls) A n <> FKBo 2 F) by (intros E; rewrite E in Hin; inversion NDUP; contradiction).
        pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ (FKBo 2 F) HA1 (or_intror Hin) (or_introl eq_refl) NE) as DJ.
        cbn [AB.ab_addr AB.ab_size] in DJ. rewrite fk_fsize2 in DJ. unfold AB.AIMG_HI in B1.
        clear - Hx HW HA B1 B2 B3 DJ Fa1 Fa2 FIN1 FIN2 DAF F64 HHI LOSP ATL AF1 AF2 Eih AHi DS DF SPT Ly3.
        unfold nshz, shadow_of, SHB, HIGHMEM_LO, zfsh in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        Z.div_mod_to_equations. lia. }
    intros x Hx. apply G2, G1, Hx.
  Qed.
End Top1.

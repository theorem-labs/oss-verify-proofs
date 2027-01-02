(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                          , split off              's              ;                         ):     
   SPEED EDITION of              's port                                   ONLY CHANGE: the frame saves' `do 13 zstep`
   (8.48 s as one sentence, round b1) are 13 single `zstep.` sentences. Proof only; no statement changes. *)
(*                             (      ): over                                                                  1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_isyncEntA.v (mmap-port (               ),           ;             's marker
                                                  , unit-d's stop line): the both RE-WALK of DUA/Zi/A_isyncEntA.v.
   The both inflateSync (at its f_inflateSync entry, both listing l.120795-      ) has NO fake frame: no use-after-return flag, no
   __asan_stack_malloc_0, no frame header or frame shadow, and its 144-byte frame is not realigned (no frame pointer).
   Its entry (+ 0x0 .. + 0x164, B l.120796-      ) is: add sp,sp,-144 and the 13 saves (ra .. s11 at sp + 136 ..
   sp + 40), then inflateStateCheck on the live stream with UBSan's alignment and NULL traps (strm & 7, state & 7,
   the state re-read non-NULL: `unimp` at + 0x63c) and ASan's shadow checks, then the Z_BUF_ERROR test (avail_in = 0
   and bits < 8: a1 := -5, on to the epilogue at + 0x5fc).
   The walk-internal statement [isync_entA] is RE-STATED for the both code (OLD / NEW row to             ): the heap
   (AHEAP), the fake frame and its class-0 slot, use-after-return and the stack_malloc window are gone from it, and
   the post is the frame rule of a plain prologue (A_iendF.aieA_enterW's form): munch over the frame, wmono, mem_inv,
   rt_cellsA, the stack below the frame, the frame's 40 work bytes and the 13 saves. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                      (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF.   (* nshz_al, rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF.   (* shb_off, mode_chk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendF.shb_off B);
        [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section EntA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the both entry: at inflateSync with sp = SP and a0 = strm (pv). The stack [lo, SP) holds the 144-byte frame;
      the z_stream and the state lie apart from it and from each other, with zero shadow. Two continuations:
      + 0x164 (avail_in <> 0 or bits >= 8) and + 0x5fc with a1 = Z_BUF_ERROR (avail_in = 0 and bits < 8); at both
      sp = SP - 144, s0 = &strm->zfree and s6 = its shadow address, s4 = the state, s5 = the shadow base, a4 = the
      shadow address of &strm->avail_in (and a1 = &strm->avail_in at + 0x164); a2 / a3 / a5 are scratch, every
      other register is the caller's *)
  Definition isync_entA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (SP lo pv S len bits zah zfh mode : Z)
           (ra x3 x4 x5 x6 x7 s0 s1 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
            : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP ->
      (* placement: the frame on the thread stack in HighMem; the stream and the state apart from it and from each
         other *)
      lo + 144 <= SP -> SP mod 16 = 0 -> SP <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= SP - 144 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo ->
      0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> (pv + 112 <= lo \/ SP <= pv) ->
      0 < S -> S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> (S + 7176 <= lo \/ SP <= S) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
      (* the cells *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz len)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zah); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zfh)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz mode)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 104) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz bits)] ->
      0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> 16180 <= mode <= 16211 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 64 ->
      (* the shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 ->
      (* the footprint: the image (the shadow base's GOT slot and cell), the frame, the stream, the state and their
         shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - 144) 144 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 897 ->
      (* the continuation at + 0x164 *)
      (forall (m' : mem) (jk : list byte) (y12 y13 y15 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP - 144, SP)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (SP - 144) ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP - 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 40 jk] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP - 104) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s11; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s10; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s1;
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ra] ->
         (len <> 0 \/ 8 <= bits) ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz (SP - 144)) x3 x4 x5 x6 x7 (wz (pv + 72)) s1 (wz pv) (wz (pv + 8)) y12 y13
                    (wz (Z.shiftr (pv + 8) 3 + 2147450880)) y15 x16 x17 s2 s3 (wz S) (wz 2147450880)
                    (wz (Z.shiftr (pv + 72) 3 + 2147450880)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x164))) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      (* the continuation at + 0x5fc with a1 = Z_BUF_ERROR *)
      (forall (m' : mem) (jk : list byte) (y12 y13 y15 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SP - 144, SP)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (SP - 144) ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP - 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 40 jk] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP - 104) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s11; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s10; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s1;
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 s0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ra] ->
         len = 0 -> bits < 8 ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz (SP - 144)) x3 x4 x5 x6 x7 (wz (pv + 72)) s1 (wz pv) (wz (-5)) y12 y13
                    (wz (Z.shiftr (pv + 8) 3 + 2147450880)) y15 x16 x17 s2 s3 (wz S) (wz 2147450880)
                    (wz (Z.shiftr (pv + 72) 3 + 2147450880)) s7 s8 s9 s10 s11 x28 x29 x30 x31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x5fc))) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz SP) x3 x4 x5 x6 x7 s0 s1 (wz pv) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 x28 x29 x30 x31)
            FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isync_entA_ok : isync_entA.
  Proof.
    unfold isync_entA.
    intros RNG F fc Q m SP lo pv S len bits zah zfh mode
      ra x3 x4 x5 x6 x7 s0 s1 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
      MI RT ST LOS SP16 SPH SPL LI PV0 PV8 PVM PVA S0 S16 SM SA PS CAI CPV CS0 CBT ZA ZF MR LR BR SZP SZS
      RIMG RSTK RPV RPVS RS RSS KN KZ.
    pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
    unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= SP <= 2 ^ 47) by lia.
    unfold shz0 in SZP, SZS.
    rewrite (A_updwinF.nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
    rewrite (A_updwinF.nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
    (* the shadow of the stream and of the state lie below HighMem, so below the frame *)
    assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= SP - 144)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= SP - 144)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
    assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
    (* the facts UBSan's traps close on: strm & 7 = 0, state & 7 = 0 *)
    pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
    assert (S8 : S mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    pose proof (land7_mod8 S ltac:(lia) S8) as S7.
    pose proof (munch_refl [(SP - 144, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,sp,-144 ; the 13 saves (ra .. s11 at sp + 136 .. sp + 40) *)
    zstep. carve_frame 144%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the frame as the post states it: the 40 work bytes, then the 13 saves; the runtime's image cells kept *)
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?rest) =>
      pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [c0] rest) FR) as (FRL & FRH) end.
    cbn [cells_size csize Nat.add] in FRH.
    replace (SP + -144 + Z.of_nat 40) with (SP - 104) in FRH by lia.
    replace (SP + -144) with (SP - 144) in FRL by lia.
    replace (SP + -144) with (SP - 144) in ST by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (A_updwinF.rt_cellsA_munch _ _ m mm RT MU ltac:(lia)) as RT1 end.
    (* li a1,-2 ; beqz a0 (strm <> NULL) ; and a2,a0,7 ; bnez -> unimp (strm 8-aligned) *)
    zstep. zstep. brF_f KB0. clear KB0.
    zstep. zstep. brF_f KB1. clear KB1.
    (* auipc a2 ; ld a2 (the shadow base's GOT slot) ; ld s5 (SHB) ; add a2,a0,64 ; srl a3,a2,3 ; add a3,a3,s5 ;
       lbu a3 (shadow(pv + 64)) ; bnez ; ld a2 (zalloc) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
    zstep. zstep. if_false. zstep. zstep. brF_f KB2. clear KB2.
    (* add s0,a0,72 ; srl s6,s0,3 ; add s6,s6,s5 ; lbu a2 (shadow(pv + 72)) ; bnez ; ld a2 (zfree) ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
    zstep. zstep. if_false. zstep. zstep. brF_f KB3. clear KB3.
    (* add a2,a0,56 ; srl a4,a2,3 ; add a4,a4,s5 ; lbu a3 (shadow(pv + 56)) ; bnez ; ld a3 (the state) ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
    zstep. zstep. if_false. zstep. zstep. brF_f KB4. clear KB4.
    (* and a5,a3,7 ; bnez -> unimp (the state 8-aligned) *)
    zstep. zstep. brF_f KB5. clear KB5.
    (* srl a5,a3,3 ; add a5,a5,s5 ; lbu a5 (shadow(S)) ; bnez ; ld a5 (state->strm) ; bne a5,a0 *)
    zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
    sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f KB6. clear KB6.
    (* add a3,a3,8 ; srl a5,a3,3 ; add a5,a5,s5 ; lb a5 (shadow(S + 8)) ; bnez ; lw a3 (mode) ; lui a5,        ;
       add a5,a5,204 ; addw a3,a3,a5 ; li a5,32 ; bgeu a3,a5 (mode - HEAD >= 32) *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (mode_chk mode) by lia. brF_f KB7. clear KB7.
    (* lbu a1,0(a4) (shadow(pv + 56) again) ; bnez ; add a1,a0,8 ; srl a4,a1,3 ; add a4,a4,s5 ;
       lb a2 (shadow(pv + 8)) ; ld s4,56(a0) (the state) ; bnez a2 ; lw a3,0(a1) (avail_in) ; and a2,s4,7 ;
       beqz a3 *)
    zstep. zstep. if_false. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep.
    rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false. zstep. zstep. rewrite ?S7. zstep.
    (* the registers K's states name, in their forms *)
    replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - PV0 PV8; Z.div_mod_to_equations; lia).
    replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - PV0 PV8; Z.div_mod_to_equations; lia).
    if_cases KA; zify_cond KA.
    - (* avail_in = 0 (+ 0x128): beqz s4 -> unimp ; bnez a2 -> unimp ; add a2,s4,104 ; srl a3,a2,3 ;
         add a3,a3,s5 ; lb a3 (shadow(S + 104)) ; bnez ; lw a2 (bits) ; li a3,8 ; bgeu a2,a3 *)
      assert (L0 : len = 0) by exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.sx32_u0 len LR) KA).
      zstep. brF_f KC0. clear KC0. zstep. brF_f KC1. clear KC1.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13. sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia.
      zstep. if_false.
      zstep. rewrite (Stdio_pure.sx32_small bits) by lia. zstep. zstep.
      if_cases KB; zify_cond KB.
      + (* bits >= 8 (+ 0x158): li a2,1 ; beqz s4 -> unimp ; beqz a2 -> unimp ; + 0x164 *)
        zstep. zstep. brF_f KC2. clear KC2. zstep. brF_f KC3. clear KC3.
        apply evtF_done.
        eapply KN; [exact MU| exact WM| exact MI| exact RT1| exact ST| exact FRL| exact FRH| right; lia].
      + (* bits < 8: li a1,-5 ; j + 0x5fc *)
        zstep. zstep. apply evtF_done.
        eapply KZ; [exact MU| exact WM| exact MI| exact RT1| exact ST| exact FRL| exact FRH| exact L0| lia].
    - (* avail_in <> 0 (+ 0x120): seqz a2,a2 ; j + 0x15c ; beqz s4 -> unimp ; beqz a2 -> unimp ; + 0x164 *)
      assert (LN : len <> 0) by (intros E; apply KA; apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.sx32_u0 len LR)); exact E).
      zstep. zstep. zstep. brF_f KC4. clear KC4. zstep. brF_f KC5. clear KC5.
      apply evtF_done.
      eapply KN; [exact MU| exact WM| exact MI| exact RT1| exact ST| exact FRL| exact FRH| left; exact LN].
  Qed.
End EntA.

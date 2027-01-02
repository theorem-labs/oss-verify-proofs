(*           (               ;                ,            's cut                        ),             the WALK part of
   dsl_serialize's entry, dispatch, K_RAW / K_ZBUF arm and epilogue on the AU pin, walked afresh by symbol + offset on the
   AU listing (           's dis/dsl_serialize.rel.dis), with the 11-15 text D17b/Both/DUA/Sp/A_serEntAW.v (       /
         ) as the model: the same split by name and the same statement forms, the AU numbers and registers.
   - ser_entryA (ENT 1): + 0x0 .. + 0x78, the call of __asan_stack_malloc_1 (HSM1, class 1), back at + 0x7c;
   - ser_setupA (ENT 2): + 0x7c .. + 0x130: F0 into s2 / s10 and into the real frame (s1 + 16), F0's header (the frame
     magic, the descriptor a_dsl_serialize_3, dsl_serialize's pc), s9 := F0's shadow, the 16 shadow bytes (ser_shpat),
     a1 := kind - 1, a0 := 2;
   - ser_dispA (ENT 3, with OTHER): + 0x134 .. + 0x144 to kind 1 / 2 (+ 0x2dc), 3 (+ 0x2f4), 4 (+ 0x148), and for any
     other kind + 0x4fc .. + 0x500 (a0 := 1) to the epilogue;
   - ser_rawzA (RAWZ): + 0x2dc .. + 0x2f0: dsl_ser_bytes (S, payload, n) by A_serbytesFW.dsl_ser_bytes_specA, a0 := 0, to
     the epilogue;
   - ser_relA (TAIL): + 0x540 .. + 0x61c: the retired magic, f5 over the 16 shadow bytes, the slot flag cleared (FREL),
     the thirteen restores, sp back, ret; a0 untouched.
   The fake-frame path only: the caller's rt_cellsA gives uar_on (the flag read at + 0x64 is 1) and HSM1 gives F0 <> 0,
   so the alloca fallback (+ 0x84, + 0x90 .. + 0xa8) and the epilogue's s2 = 0 branch (+ 0x5a0 .. + 0x5dc) are not reached.
   Statements (   ) approved by                                  before the walks.      every step its own sentence. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serEntA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serbytesF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serbytesFW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section SerEntA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the runtime's class-1 fake frame (a composition obligation,                   ) *)
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 1.

  (** f_dsl_serialize -> __asan_stack_malloc_1 -> + 0x7c. The real frame's slot s1 + 16 (the zero word or a gap word, by
      sp's alignment: SPF = SP0 - 128 or SP0 - 144) is handed on as eight bytes *)
  Lemma ser_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SP0 SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo + W <= SP0 -> 8448 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 -> SP0 mod 16 = 0 ->
    SPF mod 32 = 0 -> SP0 - 144 <= SPF <= SP0 - 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SP0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP0 W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F0 : Z) (jq : list byte) (j0 j1 j2 : word) (jk : list byte)
            (y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SP0) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo SPF ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' SP0 W ->
       0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F0 ->
       F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LB) m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 128 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk;
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 F0))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SPF + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jq] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SP0 + -104) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x18 x13 x11 x10 x12 x23 x24 x25 x26 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_SMRET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP16 SF32 SFB ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, RtCellsA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_SER, A_SER_SMRET in *.
    pose proof (munch_refl [(SP0 - 128, SP0)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 128%nat ST.
    (* sd zero,0(sp) ; the thirteen saves *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* add s0 ; and sp ; mv s1 ; mv s3 ; mv s6 ; mv s4 ; auipc ; auipc ; ld a2 ; ld a1 ; lw a2 ; ld s11 ; mv s5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beqz a2 (the flag is 1): not taken ; li a0,128 ; jal __asan_stack_malloc_1 *)
    zstep. if_false. zstep. zstep.
    (* the heap after the 14 frame stores: they hit the thread stack, a client range (AI_frame) *)
    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m1 [(SP0 - 128, SP0)] HA _ WM _).
      - replace (SP0 - 128) with (SP0 + -128) by lia. exact MU.
      - constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (ULD : Z.land (SP0 + -128) 18446744073709551584 = SPF).
    { rewrite land_m32 by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    replace (SP0 + -128 + 128) with SP0 in * by lia.
    eapply evtF_cut.
    { eapply (HSM1 L RNG st LB m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 128 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - right; left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegs m (SPF - 4096) 4096).
        { apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by (Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    assert (DJ : forall x, (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi \/ SP0 + -128 <= x < SP0) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++
                   stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    assert (ST' : stk psegs m' lo (SP0 + -128)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in MI', SZ', SZF, SWF, FRC.
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (NoteKitA.outside_decA [(SP0 + -128, SP0)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegs m' (SP0 + -128) _ |- _ =>
          eapply (NoteKitA.cells_someA m' (SP0 + -128)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    (* the frame's three pieces: the zero word, the 16-byte gap, the saves *)
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
      change (rw_cells psegs m' (SP0 + -128) ([c0] ++ [c1] ++ rest)) in FR end.
    apply rw_cells_app in FR. destruct FR as [FR0 FR12]. apply rw_cells_app in FR12. destruct FR12 as [FR1 FR2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR1, FR2.
    (* the slot s1 + 16: the gap's second word (SPF = SP0 - 128) or the zero word (SPF = SP0 - 144) *)
    assert (SLOT : exists jq, rw_cells psegs m' (SPF + 16) [CB 8 jq]).
    { assert (SC : SPF = SP0 - 128 \/ SPF = SP0 - 144) by (clear - SP16 SF32 SFB; Z.div_mod_to_equations; lia).
      destruct SC as [E|E].
      - lazymatch type of FR1 with rw_cells _ _ ?A [CB 16 ?bs] =>
          assert (FR1s : rw_cells psegs m' A ([CB 8 (firstn 8 bs)] ++ [CB 8 (firstn 8 (skipn 8 bs))]))
            by (eapply (rw_cells_cb_split psegs m' A _ _ 8%nat 8%nat); [exact FR1| reflexivity| reflexivity]);
          apply rw_cells_app in FR1s; destruct FR1s as [_ FRq];
          exists (firstn 8 (skipn 8 bs));
          replace (SPF + 16) with (A + Z.of_nat (cells_size [CB 8 (firstn 8 bs)])) by (cbn; lia);
          exact FRq
        end.
      - exists (cbytes (C8 (Z_to_bv 64 0))). replace (SPF + 16) with (SP0 + -128) by lia.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.rw_cells_c8_cb8. exact FR0. }
    destruct SLOT as (jq & SLOT).
    assert (STF : stk psegs m' lo SPF).
    { destruct (stk_split psegs m' lo SPF (SP0 + -128) ST' ltac:(lia)) as [S1 _]. exact S1. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (ser_entW_out L lo SP0 SPF (bv_unsigned x) LO0 ltac:(lia) ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact STF.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - eapply (ser_shz0_back L m m1 m' lo SP0 SPF W); try eassumption; try lia.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in FIN2. exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exact FRC.
    - exact SLOT.
    - replace (SP0 + -104) with (SP0 + -128 + 8 + 16) by lia. exact FR2.
  Qed.
End SerEntA.

Section SerSetA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** + 0x7c -> + 0x134: s2 / s10 := F0, F0 into the real frame (SPF + 16), F0's header (the frame magic, the frame
      descriptor a_dsl_serialize_3, dsl_serialize's pc), s9 := F0's shadow, F0's 16 shadow bytes (ser_shpat),
      a1 := kind - 1, a0 := 2 *)
  Lemma ser_setupA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte) (SP0 SPF F0 k : Z)
      (j0 j1 j2 FLW : word) (jk jq : list byte)
      (y1 x3 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x23 x24 x25 x26 y28 y29 y30 y31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    F0 + 128 <= SPF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= SPF -> SP0 <= 2^47 -> SPF mod 32 = 0 -> SP0 - 144 <= SPF <= SP0 - 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SPF + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 jq] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SPF + 16) 8 ->
    (forall (m' : word -> option byte) (z12 z13 z14 z15 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(SPF + 16, SPF + 24); (F0, F0 + 24); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 16)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 1102416563); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_dsl_serialize_3); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 96 jk;
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 FLW] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (SPF + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 F0)] ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  (Z_to_bv 64 2) (Z_to_bv 64 (k + -1)) z12 z13 z14 z15 y16 y17
                  (Z_to_bv 64 F0) x19 x20 (Z_to_bv 64 k) x22 x23 x24 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0)) (Z_to_bv 64 F0)
                  (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y28 y29 y30 y31)
             FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_DISP) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
               (Z_to_bv 64 F0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25
               x26 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y28 y29 y30 y31)
          FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_SMRET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until fc. intros F0P F64 ABK FBL SPA SPH SF32 SFB SZF SWF FRC SLC MI RFR RFS RSL K.
    unfold A_SER_SMRET, A_SER_DISP, A_SER in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK; lia. }
    assert (SBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= Z.shiftr F0 3 + SHB /\ Z.shiftr F0 3 + SHB + 16 <= SPF /\
                  (Z.shiftr F0 3 + SHB + 16 <= F0 \/ F0 + 128 <= Z.shiftr F0 3 + SHB)).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (N8 : nshz F0 128 = 16%nat).
    { unfold nshz. replace (Z.shiftr (F0 + 128 - 1) 3 - Z.shiftr F0 3 + 1) with 16; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SHC : rw_cells psegs m (Z.shiftr F0 3 + SHB) [CB 16 (repeat (Z_to_bv 8 0) 16)]).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N8 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. split; [try rewrite repeat_length; reflexivity| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SZF.
      - cbn. exact SWF. }
    clear SZF SWF. change (id (rw_cells psegs m (Z.shiftr F0 3 + SHB) [CB 16 (repeat (Z_to_bv 8 0) 16)])) in SHC.
    pose proof (munch_refl [(SPF + 16, SPF + 24); (F0, F0 + 24)] m) as MU2. pose proof (wmono_refl psegs m) as WM2.
    pose proof (munch_refl [(SPF + 16, SPF + 24); (F0, F0 + 24); (Z.shiftr F0 3 + SHB, Z.shiftr F0 3 + SHB + 16)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* mv s2,a0 ; j ; mv s10,s2 ; bnez s2 (taken: the fake frame) *)
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    (* sd s10,16(s1): F0 into the real frame *)
    zstep.
    (* lui ; auipc ; auipc ; srli s9 ; li a3,-14 ; li a4,-8 ; li a5,-15 ; addiw ; addi ; addi ; the three header stores *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* li a0,-13 ; add s9,s9,s11 *)
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegs mc (Z.shiftr F0 3 + SHB) [CB 16 (repeat (Z_to_bv 8 0) 16)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. change (shadow_of F0) with (Z.shiftr F0 3 + SHB) in RFS. set (SBa := Z.shiftr F0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr F0 3 + SHB)) by reflexivity.
    clearbody SBa.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegs mc SBa (repeat (C1 (Z_to_bv 8 0)) 16)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 16)] mc) as MU3; pose proof (wmono_refl psegs mc) as WM3 end.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    (* sb a5,0 .. 3(s9) *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* add a1,s5,-1 *)
    zstep.
    (* sb a4,12 ; sb a3,13 ; sb a4,14 ; sb a0,15 (s9) *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* li a0,2 *)
    zstep.
    (* bytes 4 .. 11: sb a4 / sb a3 by turns *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E13, ?E14, ?E8 in SHC1.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr F0 3 + SHB) with (shadow_of F0) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| eassumption| | eassumption].
    unfold ser_shpat. cbn [map]. exact SHC1.
  Qed.
End SerSetA.

Section SerRelA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.

  (** + 0x540 -> ret: the retired magic, f5 over F0's 16 shadow bytes, the slot flag cleared, s11 .. s0 and ra back,
      sp = SP0; a0 (the return value) untouched *)
  Lemma ser_relA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) L st LB (m : word -> option byte)
      (SP0 F0 : Z) (hdr : word) (fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 F0 in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0 -> F0 mod 64 = 0 -> F0 + 128 <= SP0 - 128 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 16 <= F0 \/ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 16 <= SP0 - 128 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= FL -> FL + 1 <= SP0 - 128 -> (FL + 1 <= F0 \/ F0 + 128 <= FL) ->
    (FL + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 16 <= FL) -> SP0 <= 2 ^ 47 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LB) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m F0 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hdr] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (F0 + 120) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 FL)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m FL [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 fv] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b3; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b5; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b6; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b7; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b10; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b11; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b12; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b13; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b14; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 b15] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP0 + -104) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FL 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP0 - 128) 128 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(F0, F0 + 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0 + 16); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> AHEAPa L RNG st LB m' ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP0) x3 x4 t0 t1 t2 x8 x9 y10 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F0) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F0)) (Z_to_bv 64 F0) y27
               y28 y29 y30 y31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_REL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q RNG L st LB m SP0 F0 hdr fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 FR fc FL
           FI F64 FBS SHS SHI SHL FLI FLS FLF FLSH SPH HP HDR TAIL FLC SHC SAV MI RFR RFS RFL RSV K.
    unfold A_SER_REL, ser_saves in *.
    remember (shadow_of F0) as SHF eqn:HSHF.
    pose proof (munch_refl [(F0, F0 + 8); (SHF, SHF + 16); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    assert (NZ : bv_eqb (Z_to_bv 64 F0) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    (* lui ; addiw : the retired magic ; sd a1,0(s10) ; beqz s2 (not taken) ; li a1,-11 *)
    zstep. zstep. zstep. zstep. brF_f Br. try clear Br. zstep.
    replace (Z_to_bv 64 (-11)) with (Z_to_bv 64 18446744073709551605) by (apply Z_to_bv_eqm; reflexivity).
    (* f5 over the 16 shadow bytes, in the order 4 .. 7, 0 .. 3, 12 .. 15, 8 .. 11; one sentence each (     as one
       [do 16 zstep] sentence it took 4.6 s u) *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld a1,120(s2) ; sb zero,0(a1) ; j + 0x5e0 *)
    zstep. zstep. zstep.
    (* addi sp,s0,-128 ; the 13 loads ; addi sp,sp,128 ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    subst SHF.
    replace (SP0 + -128 + 128) with SP0 in * by lia.
    lazymatch goal with MUF : munch [(F0, F0 + 8); _; (FL, FL + 1)] m ?mf |- _ =>
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (NoteKitA.outside_decA [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 16); (FL, FL + 1)]
                                 (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (MUF x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[E|[]]]]; injection E as <- <-;
          [ lazymatch goal with C : rw_cells psegs mf F0 _ |- _ =>
              eapply (NoteKitA.cells_someA mf F0); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf (shadow_of F0) _ |- _ =>
              eapply (NoteKitA.cells_someA mf (shadow_of F0)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf FL _ |- _ =>
              eapply (NoteKitA.cells_someA mf FL); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end ] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegs mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact MUF| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply MUF; cbn [outside]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia
    end.
  Qed.
End SerRelA.

Section SerDispA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* each branch condition to its value: by computation for a literal kind (ser_brc), by the unsigned reading for a
     symbolic one (ser_brs; never vm_compute an open term) (11-15 A_serEntAW's, as is) *)
  Local Ltac ser_brc v :=
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by (vm_compute; reflexivity)
    end.
  Local Ltac ser_brs v k :=
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by
        (unfold bv_ltu, bv_eqb; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia;
         destruct (Z.ltb_spec (k + -1) 2), (Z.eqb_spec k 3), (Z.eqb_spec k 4); cbn [negb];
         first [reflexivity | (exfalso; lia)])
    end.

  (** + 0x134: bltu a1 (= kind - 1),a0 (= 2) -> + 0x2dc ; li a0,3 ; beq s5,a0 -> + 0x2f4 ; li a0,4 ; bne s5,a0 -> + 0x4fc:
      li a0,1 ; j + 0x540 (dsl.c's default: return 1; the OTHER piece) | + 0x148 (kind 4) *)
  Lemma ser_dispA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : Z) (m : word -> option byte)
      (FRG : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= k < 2^63 ->
    (k = 1 \/ k = 2 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 2) (Z_to_bv 64 (k + -1)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_BYTES) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (k = 3 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 (k + -1)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_K3) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (k = 4 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 (k + -1)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_K4) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (k < 1 \/ 4 < k ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (k + -1)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_REL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 2) (Z_to_bv 64 (k + -1)) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_DISP) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros KR K12 K3 K4 KD.
    unfold A_SER_DISP, A_SER_BYTES, A_SER_K3, A_SER_K4, A_SER_REL in *.
    assert (KC : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ 5 <= k) by lia.
    destruct KC as [->|[->|[->|[->|[->|K5]]]]].
    - zstep. ser_brc false. zstep. zstep. ser_brc false. zstep. zstep. ser_brc true. zstep. zstep. apply KD. lia.
    - zstep. ser_brc true. apply K12. lia.
    - zstep. ser_brc true. apply K12. lia.
    - zstep. ser_brc false. zstep. zstep. ser_brc true. apply K3. reflexivity.
    - zstep. ser_brc false. zstep. zstep. ser_brc false. zstep. zstep. ser_brc false. apply K4. reflexivity.
    - zstep. ser_brs false k. zstep. zstep. ser_brs false k. zstep. zstep. ser_brs true k. zstep. zstep. apply KD. lia.
  Qed.
End SerDispA.

Section SerRawzA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** + 0x2dc: a0 a1 a2 := s3 (S), s4 (the payload P), s6 (n) ; jal dsl_ser_bytes (A_serbytesFW.dsl_ser_bytes_specA) ;
      + 0x2ec: a0 := 0 ; j + 0x540. dsl_ser_bytes' premises, word for word, over s3 / s4 / s6 *)
  Lemma ser_rawzA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp S P n : Z)
      (acc : list Z) (tr : Z) (bs : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 acc));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc <= 4194304 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    Z.of_nat (length bs) = n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P bs ->
    (P + n <= S \/ S + 20 <= P) ->
    (0 < n -> 0 < P /\ P + n <= 2^47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= S \/ S + 20 <= lo) -> (sp <= P \/ P + n <= lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 3 ->
    (0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)
                   (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n))) ->
    (forall (m' : word -> option byte) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S, S + 20); (sp - 16, sp)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m' S acc tr (map bv_unsigned bs) n ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P bs ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR z1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14
               z15 z16 z17 x18 (Z_to_bv 64 S) (Z_to_bv 64 P) x21 (Z_to_bv 64 n) x23 x24 x25 x26 x27 z28 z29 z30 z31)
            F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_REL) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
            x18 (Z_to_bv 64 S) (Z_to_bv 64 P) x21 (Z_to_bv 64 n) x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_BYTES) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 SC ACL SZS LEN PB APART HP MI ST LO LOA SEPS SEPP SHB0 FSTK FIMG RS RQS FP K.
    unfold A_SER_BYTES, A_SER_REL in *.
    (* mv a0,s3 ; mv a1,s4 ; mv a2,s6 ; jal dsl_ser_bytes *)
    zstep. zstep. zstep. zstep.
    eapply evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesFW.dsl_ser_bytes_specA RNG sp S P n acc tr bs lo m F fc);
        eassumption. }
    intros ms' POST.
    destruct POST as (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m' & -> & MU & WM
                      & MI' & SC' & PB' & ST' & _).
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* + 0x2ec: li a0,0 ; j + 0x540 *)
    zstep. zstep.
    exact (K m' z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU WM MI' SC' PB' ST').
  Qed.
End SerRawzA.

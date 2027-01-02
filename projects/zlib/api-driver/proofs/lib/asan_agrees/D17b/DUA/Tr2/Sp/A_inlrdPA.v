(*                      (   ,              v3 FREE row, claim                ): r2 port of         D17b/DUA/Sp/A_inlrdPA.v
   (replay count 0) to D17b/DUA/Tr2/Sp/A_inlrdPA.v:           's               (empty log: no address, no string) and
               , then                                (H_flag -> H_flagP) and                 (the imports of A8_lemA,
   a route file of row A_A08, and ArmKit25A dropped: the file cites none of their names). Statement and proof are the 11-15 text. *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit): THE MACHINE PREMISES OF AN INLINED
   READER, r0. A       DRAFT (its one statement is new; not ruled).

   WHY. Every machine segment of an inlined program read (      's walk tactics rd_preS .. in ASegKitA; the arms'
   flag, byte, 16-bit and 32-bit segments) takes the same premises: V's record at the memory, the program's bytes
   and their shadow, the app-memory and footprint ranges of V and of the program, the reservoir's bounds. In the
   patched kit each reader CALL lemma (A8_axA.ax8A_flag, ax8A_u8a ..) derived them from the opened invariant in
   its own first forty lines; those lemmas are cut in the original. [rd_mach_ofA] is that derivation, stated once,
   over the opened invariant alone (so it serves the phase invariant over any window, and a top that has not
   built one). Its lines are the patched ax8A_flag's (lead tree DUA/Sp/A8_axA l.344 to l.360, l.379). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: the 11-15 DU H_flag, as          's ASegKitA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.

Section AInlRdPA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** what an inlined reader's machine segment asks, from the opened invariant: in the segments' own order (V's
      record ; the program's bytes ; mem_inv ; u8_pre ; a non-empty program ; the program's shadow ; the two
      app-memory ranges ; the three footprint ranges), then the reservoir's bounds (a flag's segment) and V above
      the image (a segment that keeps an image cell across a store into V) *)
  Lemma rd_mach_ofA : forall F RNG (d : DS) s m c LA LBL errv,
    actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    0 < zlength (d_prog d) ->
    VAT psegs m (V_A F) c /\ u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ mem_inv psegs m
    /\ u8_pre (V_A F) c (to_bytes (d_prog d)) /\ 0 < mv_prog_len c
    /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
    /\ rng RNG (V_A F) VSIZE /\ rng RNG (mv_prog c) (mv_prog_len c)
    /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
    /\ flag_ok c /\ AddrA.img_hi <= V_A F.
  Proof.
    intros F RNG d s m c LA LBL errv AOK FP MO0 PLP.
    pose proof MO0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                       & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EBT & ENB).
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    assert (FOK : flag_ok c) by (unfold flag_ok; rewrite EBT, ENB; split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)]).
    assert (RP2 : rng RNG (mv_prog c) (mv_prog_len c)
                  /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))))
      by (apply RPG; rewrite ?E1, ?E2; unfold zlength in *; lia).
    split; [exact V|]. split; [exact PB|]. split; [exact MI|]. split; [exact PRE|]. split; [exact PL0|].
    split; [exact SZP0|]. split; [exact RV0|]. split; [exact RP0|].
    split; [exact FV|]. split; [exact (proj1 RP2)|]. split; [exact (proj2 RP2)|].
    split; [exact FOK| exact VIM0].
  Qed.
End AInlRdPA.

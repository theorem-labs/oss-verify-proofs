(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA ArmReadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.

Section AInlRdPA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  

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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EBT & ENB).
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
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

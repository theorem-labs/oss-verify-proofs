(*                      (                    ;                     ): D17b/DUA/Tr2/D6A/SmAny6a.v, a NEW text (     no 11-15
   home;         has no stack_malloc_any). HSM1 of            's SER tops (A_serRawA 501d13f4 l.85:
   FrameOccAnyA.stack_malloc_any6a AHEAPa 1, AHEAPa := AMalloc_iface.AHEAP AI), closed at the composition's instance
   AI := ASpMachI.AI_I = AInstanceF.AI_of AInstanceF.AHI_free:
   - stack_malloc_any6a_1 : FrameOccAnyA.stack_malloc_any6a (AHP.AHEAP_P AIN.AHI) 1, from the placed class-1 kit
     AFake_sm1gP.stack_malloc_1_gP with BOTH its outcomes: its F = 0 branch gives smany_post's `F = 0 /\ AHEAPa L RNG st
     LB m'` (it is NOT refuted: no free-slot premise here), its frame branch gives the frame facts exactly as SmOcc6a's
     occ_class derives them (C = 1, KIT = AFake_sm1gP.stack_malloc_1_gP, ADDR = AFake_sm1g.ASTKMALLOC1, SIZE = 128,
     NSH = 16), and the common facts (agree_out, fk_keep, growth, the stack shadow, mem_inv) come from the kit's post
     before the split;
   - stack_malloc_any6a_1_I : FrameOccAnyA.stack_malloc_any6a (AMalloc_iface.AHEAP (AInstanceF.AI_of AInstanceF.AHI_free)) 1,
     HSM1's type word for word at AI_I, by AInstanceF.AI_of_E. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Step Mem Frame Arr MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AImg AFake_iface AFake_sm0 AFake_arep ARep AHeapP AInstance ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA Sm6a_0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccAnyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AFake_sm1g AFake_sm1gP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.
Module AHP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AHeapP.
Module AIN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstance.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.

Section FXG.
Context {rc : runConstT}.

Theorem stack_malloc_any6a_1 : FrameOccAnyA.stack_malloc_any6a (AHP.AHEAP_P AIN.AHI) 1.
Proof.
  unfold FrameOccAnyA.stack_malloc_any6a.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc n lo Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn A0 TP LOLE RLO RIMG RF.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.RunDraw.atop_range as ATR.
  unfold FrameA.SM_STK in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs m (bv_unsigned sp - 4096) (bv_unsigned sp))
    by (replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia;
        apply Sm6a_0.sm_mapped_stk; [exact MAP | lia | lia]).
  replace (Z_to_bv 64 (FrameA.A_STKMALLOC 1)) with (Z_to_bv 64 AFake_sm1g.ASTKMALLOC1) by (apply bv_eq; reflexivity).
  eapply XF.evtF_mono.
  { apply (AFake_sm1gP.stack_malloc_1_gP _ _ _ AIN.AHI_laws L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m st LB (bv_unsigned sp - 4096) AHP0 MI STK);
    [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_arep.SM_STACK; lia | lia
    | rewrite TP; apply bv_eq; reflexivity
    | eapply XF.rng_sub'; [exact RLO | lia] | exact RIMG | exact RF ]. }
  cbv beta. intros ms' PO.
  destruct PO as (F & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m'
                  & EQ & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof HFK as (GE & _).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, AE.shad x = shadow_of x) by (intros; unfold AE.shad, AE.ASHOFF, shadow_of, SHB; lia).
  unfold FrameOccAnyA.smany_post, FrameA.SM_STK. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
  split; [exact EQ|].
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold FrameA.fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (AE.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (AE.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (bv_unsigned sp - 4096) / 8 + 2147450880 + ((bv_unsigned sp - 4096 + 4096 - 1) / 8
                    - (bv_unsigned sp - 4096) / 8 + 1) <= bv_unsigned sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : AB.al_fake L / 8 + 1446400 <= (AB.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (AB.al_fake L + 11571200) / 8 <= (bv_unsigned sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : bv_unsigned sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((bv_unsigned sp - 4096) / 8) <= bv_unsigned sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  (* the two outcomes: KEPT (smany_post's disjunction), not refuted as in SmOcc6a *)
  destruct BR as [(F0 & AH0 & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  { left. split; [exact F0 | exact AH0]. }
  right.
  split; [exact FP|]. split; [exact F64|].
  split; [exact FAB|].
  pose proof AH' as (_ & _ & _ & HFK').
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARep.ah_fake] in HFK'.
  pose proof (AFI.afake_lb L _ m' 1 F 128 HFK' (or_introl eq_refl)) as (_ & _ & _ & _ & FR1 & FR2 & _).
  change (AFI.fk_fsize 1) with 128.
  split; [lia|]. split; [lia|].
  split; [exact AH'|].
  assert (N8 : nshz F 128 = 16%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct SH' as [[SWF SBA] SWR].
  split.
  { unfold shz0. change (AFI.fk_fsize 1) with 128. rewrite N8, <- SHE.
    lazymatch type of SBA with context [cells_bytes ?CS] =>
      replace (repeat (Z_to_bv 8 0) 16%nat) with (cells_bytes CS) by (vm_compute; reflexivity) end.
    exact SBA. }
  split; [ unfold shw; change (AFI.fk_fsize 1) with 128; rewrite N8, <- SHE; exact SWR |].
  exact FRM.
Qed.

(** HSM1's type word for word at the composition's instance AI_I := AInstanceF.AI_of AInstanceF.AHI_free *)
Theorem stack_malloc_any6a_1_I :
  FrameOccAnyA.stack_malloc_any6a
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free)) 1.
Proof.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E.
  exact stack_malloc_any6a_1.
Qed.

End FXG.

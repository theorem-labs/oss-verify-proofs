(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCtA.
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Tac ZBridge RzCPS. 
From OSSVerify.Proofs.openssl.ct.lib.Malloc Require Import MallocRep MallocBlocks Malloc_iface.
From OSSVerify.Proofs.openssl.ct.lib.Spec Require Import Malloc Prog BnBase BnModel BnTree ApBase ApLogic ApErr.
From OSSVerify.Proofs.openssl.ct.lib.A Require Import Shadow.
From OSSVerify.Proofs.openssl.ct.lib.CtB Require Import Layout RT_iface RT_client_kit D_defs D_cs I_lkit.
From OSSVerify.Proofs.openssl.ct.lib.BnW Require Import BnTac BnMem BnTacX.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtBnU.BnKit BnP.BnKit2.
From OSSVerify.Proofs.openssl.ct.lib Require Import BnAsan.AsKit BnAsan.AsLoop.
From OSSVerify.Proofs.openssl.ct.lib.CtB Require Import R_unwind_chain.
From OSSVerify.Proofs.openssl.ct.lib.CtKitB Require Import RT_iface2 LibKitA ARun BnHeapA ImplA ImplAX BnIfaceA AsStruct RtCallA UnwindA EdgesA UnwindX.
From OSSVerify.Proofs.openssl.ct.lib.CtFrameB Require Import AFrameKit AFrameCall AFrameTac.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtRepU.ApCells.
From OSSVerify.Proofs.openssl.ct.lib.CtRepB Require Import ApRepDefs ApRep ApIface ApFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ESE_ENTRY : Z := 0x1f9244.
Definition ESE_TAIL : Z := 0x1f927c.        (* [comment removed for export] *)
Definition ESE_CALL : Z := 0x1f9360.        (* [comment removed for export] *)
Definition ESE_CALL_RA : Z := 0x1f9364.     (* [comment removed for export] *)
Definition ESE_SM_RA : Z := 0x1f92c0.       (* [comment removed for export] *)
Definition ESE_FRAME : Z := 144.            (* [comment removed for export] *)
Definition ERR_VSET_ERROR : Z := 0x1f93fc.
Definition ESE_MAGIC : Z := 0x41b58ab3.     (* [comment removed for export] *)
Definition ESE_RETIRED : Z := 0x45e0360e.   (* [comment removed for export] *)
Definition ESE_DESCR : Z := 0x1b79b.        (* [comment removed for export] *)
Definition ESE_GOT_FN : Z := 0x5e2e38.      (* [comment removed for export] *)

Section WithRT.
Context {AR : ARun} {UK : UnwindKit} {BE : BnEdges}.
Local Notation RT := (@ar_RT AR).
Local Notation AF := (@ar_AF AR).
Local Notation PMc := (@ar_PMc AR).
Local Notation FR := (@ar_FR AR).
Local Notation ACEIL := (@BnHeapA.ACEIL AR).
Local Notation AHEAP := (@BnHeapA.AHEAP AR).

(* [comment removed for export] *)
Definition ese_shadow_pro : list cell :=
  [C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)].

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ese_pro_tail_cps : forall (Q : config -> Prop)
    (ra sp gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0e rae : word)
    (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (Σ : rts RT) (OW LB : list block) (lo spa : Z) (g : nat) (junk : list byte)
    (j0 j80 j88 j96 j104 j112 j120 : list byte),
  AHEAP Σ OW LB m0 -> stk ctbsegs m0 lo spa -> ACEIL <= lo -> lo + RT_STACK <= spa ->
  bv_unsigned sp + 16 <= USTACK_TOP -> spa mod 32 = 0 -> spa + 128 <= bv_unsigned sp -> bv_unsigned sp <= spa + 144 ->
  Z.of_nat g = bv_unsigned sp - spa - 72 ->
  mem_inv ctbsegs m0 -> (length FR < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  rw_cells ctbsegs m0 spa [CB 8 j0; CB g junk] ->
  rw_cells ctbsegs m0 (bv_unsigned sp + -64) [C8 s0e; C8 rae; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120] ->
  (forall (Σ1 : rts RT) (m3 : mem) (f : Z) (ra' u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 : word) F' fc' (j3 j5 : list byte),
     @BnHeapA.AHEAP (push AR f 0) Σ1 OW LB m3 -> (forall b, In b (OW ++ LB) -> off_fr f 0 b) -> fr_geo f 0 ->
     rt_credit RT Σ1 = rt_credit RT Σ - 1 -> rt_live RT Σ1 = rt_live RT Σ ->
     stk ctbsegs m3 lo spa -> mem_inv ctbsegs m3 ->
     agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 m3 ->
     rw_cells ctbsegs m3 spa [C8 (Z_to_bv 64 f); CB g junk] ->
     rw_cells ctbsegs m3 (bv_unsigned sp + -64) [C8 s0e; C8 rae; CB 8 j80; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
     rw_cells ctbsegs m3 f [C8 (Z_to_bv 64 ESE_MAGIC); C8 (Z_to_bv 64 ESE_DESCR); C8 (Z_to_bv 64 ESE_ENTRY); CB 8 j3;
                            C8 (Z_to_bv 64 (bv_unsigned sp + -40)); CB 16 j5] ->
     rw_cells ctbsegs m3 (shad f) ese_shadow_pro ->
     cps ctbsegs (ASTA RT Σ1 PMc (eq
       (MS (mkR ra' (Z_to_bv 64 spa) gp (wz TP_A) u0 u1 u2 (Z_to_bv 64 (bv_unsigned sp + -48)) (Z_to_bv 64 spa)
                 a0 a1 a2 (Z_to_bv 64 (bv_unsigned sp + -40)) b4 b5 b6 b7
                 a2 a1 a0 (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) s8 s9 s10 s11 u3 u4 u5 u6)
           F' (wz ESE_CALL) fc' None m3 (seg_rom ctbsegs)))) Q) ->
  cps ctbsegs (ASTA RT Σ PMc (eq
    (MS (mkR ra (Z_to_bv 64 spa) gp (wz TP_A) t0 t1 t2 (Z_to_bv 64 (bv_unsigned sp + -48)) (Z_to_bv 64 spa)
              a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ESE_TAIL) fc None m0 (seg_rom ctbsegs)))) Q.
Proof.
  intros until j120. intros HEAP ST CEIL LO SPT SPA32 SPA1 SPA2 GSZ MI FLEN CRED FRL FRH K.
  unfold RT_STACK, MallocRep.wz, ESE_TAIL, ESE_CALL in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (AH_ceil _ _ _ _ HEAP) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *.
  destruct (fr_consts _ _ _ _ HEAP) as (K1 & K2 & K3 & K4).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
  assert (ESPA : bv_unsigned (Z_to_bv 64 spa) = spa) by (apply unsigned_lit; unfold BnHeapA.ACEIL in *; lia).
  pose proof (munch_refl [(spa, bv_unsigned sp)]%Z m0) as MU0. pose proof (wmono_refl ctbsegs m0) as WM0.
  apply cps_from_evt'.
  do 3 step.
  do 2 step.
  step. step.
  step.
  step. step.
  do 4 step.
  step. (* [comment removed for export] *)
  if_false.
  do 2 step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
  assert (HEAPa : AHEAP Σ OW LB ma).
  { eapply (AH_frame Σ OW LB m0 ma _ HEAP MU0 WM0). constructor; [left; cbn [fst snd]; unfold BnHeapA.ACEIL, USTACK_TOP in *; clear - CEIL LO SPT SPA1; lia | constructor]. }
  assert (AGa : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 ma).
  { eapply (stack_munch_agree Σ OW LB m0 ma _ (bv_unsigned sp) HEAP MU0). constructor; [cbn [fst snd]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | constructor]. }
  apply evt_done.
  eapply cps_step_rt.
  { eapply (stack_malloc_cpsAp 0) with (lo := lo) (OW := OW) (LB := LB); try reflexivity; rewrite ?ESPA; try eassumption; unfold RT_STACK, USTACK_TOP; try lia. }
  intros Σ1 ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & f & -> & MI1 & ST1 & WM1 & AG1 & HEAP1 & FRESH & CR1 & GEO & (jf & FRF) & (js & FRS)) EL1.
  rewrite ESPA in ST1, AG1. unfold MallocRep.wz.
  rewrite (ret_pc_even 0x1f92c0) by lia.
  destruct GEO as (G1 & G2 & G3 & G4 & G5). change (fs_size 0) with 64 in *.
  apply (rw_cells_agree _ _ _ _ _ AG1) in FRL; [| intros a Ha; left; cbn [cells_size csize Nat.add] in Ha; unfold USTACK_TOP; clear - Ha GSZ SPT SPA1; lia].
  apply (rw_cells_agree _ _ _ _ _ AG1) in FRH; [| intros a Ha; left; cbn [cells_size csize Nat.add] in Ha; unfold USTACK_TOP; clear - Ha SPT SPA1; lia].
  change (Z.to_nat (64 - 8)) with 56%nat in FRF. change (Z.to_nat (64 / 8)) with 8%nat in FRS.
  apply (rw_cells_split_CB ctbsegs _ _ [] 56 _ [] [8; 8; 8; 8; 8; 16]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  apply (rw_cells_split_CB ctbsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in FRS; [| reflexivity].
  cbn [mk_CB_cells app] in FRS.
  assert (GF : ro_cells ctbsegs m1 ESE_GOT_FN [C8 (Z_to_bv 64 ESE_ENTRY)]).
  { destruct (af_client_consts RT AF Σ1 m1 (@AH_art (push AR f 0) _ _ _ _ HEAP1)) as (_ & _ & _ & _ & R).
    apply (relro_ro_cells m1 _ _ R); unfold ESE_GOT_FN, ESE_ENTRY; [cbn; repeat split | unfold RELRO_LO; lia | unfold RELRO_HI; cbn; lia | vm_compute; reflexivity]. }
  unfold ESE_GOT_FN, ESE_ENTRY in GF.
  assert (Ef : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; unfold BnHeapA.ACEIL in *; lia).
  unfold SEGTOP_A in G4.
  assert (SHR : 2147450880 <= shad f /\ shad f + 8 <= 17594333495296).
  { unfold shad, SHB. pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)).
    assert (f / 8 + 8 <= 2 ^ 44) by (assert (f / 8 < 2 ^ 44 - 8); [apply Z.div_lt_upper_bound; unfold BnHeapA.ACEIL in *; lia | lia]). lia. }
  pose proof (munch_refl [(spa, bv_unsigned sp); (f, f + 56); (shad f, shad f + 8)]%Z m1) as MU1. pose proof (wmono_refl ctbsegs m1) as WMr.
  apply cps_from_evt'.
  do 3 step.
  step.
  if_cases KF; zify_cond KF; [| exfalso; rewrite ?Ef in KF; lia]. clear KF.
  step.
  do 8 step.
  replace (bv_unsigned (Z_to_bv 64 f) ≫ 3 + SHB) with (shad f) by (unfold shad; rewrite Ef, Z.shiftr_div_pow2 by lia; reflexivity).
  remember (Z_to_bv 64 1102416563) as wmag eqn:Emag. remember (Z_to_bv 64 112539) as wdsc eqn:Edsc.
  remember (Z_to_bv 64 2069060) as wfpc eqn:Efpc.
  do 3 step.
  step. do 4 sbstep.
  step. do 4 sbstep.
  subst wmag wdsc wfpc.
  (* [comment removed for export] *)
  step. step. step. do 3 step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m3 end.
  assert (HEAP3 : @BnHeapA.AHEAP (push AR f 0) Σ1 OW LB m3).
  { eapply (@fr3_heap (push AR f 0) Σ1 OW LB m1 m3 f 0%nat spa (bv_unsigned sp) 56 8 (or_introl eq_refl) HEAP1 MU1 WMr);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | unfold USTACK_TOP; clear - SPT; lia
      | change (fs_size 0) with 64; clear; lia | change (fs_size 0) with 64; clear; lia | intros b Hb; apply FRESH; apply in_or_app; right; exact Hb]. }
  assert (GEO : fr_geo f 0) by (unfold fr_geo, SEGTOP_A; change (fs_size 0) with 64; auto).
  assert (AGF : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 m3).
  { eapply agree_on_trans; [exact AGa|].
    eapply agree_on_trans; [eapply agree_on_mono; [exact AG1|]; intros a [Ha|[Ha|Ha]]; [left; clear - Ha SPA1; lia | right; left; exact Ha | right; right; exact Ha]|].
    eapply (fr3_agree Σ OW LB m0 m1 m3 f 0%nat spa (bv_unsigned sp) 56 8 (OW ++ LB) HEAP MU1 GEO);
      [change (fs_size 0) with 64; clear; lia | change (fs_size 0) with 64; clear; lia | clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | clear - SPA1; lia
      | intros b Hb; exact Hb | exact FRESH]. }
  apply evt_done. unfold MallocRep.wz in K |- *.
  eapply (K Σ1 m3 f); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST1 | assumption | exact AGF | exact FRL | exact FRH | exact FRF | exact FRS].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ese_pro_cps : forall (Q : config -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (Σ : rts RT) (OW LB : list block) (lo : Z),
  AHEAP Σ OW LB m -> stk ctbsegs m lo (bv_unsigned sp) -> ACEIL <= lo -> lo + ESE_FRAME + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  mem_inv ctbsegs m -> tp = wz TP_A -> (length FR < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  (forall (Σ1 : rts RT) (m3 : mem) (f spa : Z) (g : nat) (junk gj : list byte) (ra' u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 : word) F' fc' (j80 j3 j5 : list byte),
     @BnHeapA.AHEAP (push AR f 0) Σ1 OW LB m3 -> (forall b, In b (OW ++ LB) -> off_fr f 0 b) -> fr_geo f 0 ->
     rt_credit RT Σ1 = rt_credit RT Σ - 1 -> rt_live RT Σ1 = rt_live RT Σ ->
     stk ctbsegs m3 lo spa -> mem_inv ctbsegs m3 ->
     agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m m3 ->
     spa mod 32 = 0 -> bv_unsigned sp - 144 <= spa -> spa <= bv_unsigned sp - 128 ->
     Z.of_nat g = bv_unsigned sp - spa - 72 -> junk = gj ++ cells_bytes [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] ->
     rw_cells ctbsegs m3 spa [C8 (Z_to_bv 64 f); CB g junk] ->
     rw_cells ctbsegs m3 (bv_unsigned sp + -64) [C8 s0; C8 ra; CB 8 j80; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
     rw_cells ctbsegs m3 f [C8 (Z_to_bv 64 ESE_MAGIC); C8 (Z_to_bv 64 ESE_DESCR); C8 (Z_to_bv 64 ESE_ENTRY); CB 8 j3;
                            C8 (Z_to_bv 64 (bv_unsigned sp + -40)); CB 16 j5] ->
     rw_cells ctbsegs m3 (shad f) ese_shadow_pro ->
     cps ctbsegs (ASTA RT Σ1 PMc (eq
       (MS (mkR ra' (Z_to_bv 64 spa) gp (wz TP_A) u0 u1 u2 (Z_to_bv 64 (bv_unsigned sp + -48)) (Z_to_bv 64 spa)
                 a0 a1 a2 (Z_to_bv 64 (bv_unsigned sp + -40)) b4 b5 b6 b7
                 a2 a1 a0 (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) s8 s9 s10 s11 u3 u4 u5 u6)
           F' (wz ESE_CALL) fc' None m3 (seg_rom ctbsegs)))) Q) ->
  cps ctbsegs (ASTA RT Σ PMc (eq
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ESE_ENTRY) fc None m (seg_rom ctbsegs)))) Q.
Proof.
  intros until lo. intros HEAP ST CEIL LO TOP AL16 MI -> FLEN CRED K.
  unfold ESE_ENTRY, ESE_FRAME, RT_STACK, MallocRep.wz in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (AH_ceil _ _ _ _ HEAP) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl ctbsegs m) as WM.
  apply cps_from_evt'.
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB ctbsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 14 step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m0 end.
  assert (HEAP0 : AHEAP Σ OW LB m0).
  { eapply (AH_frame Σ OW LB m m0 _ HEAP MU WM). constructor; [left; cbn [fst snd]; unfold BnHeapA.ACEIL, USTACK_TOP in *; clear - CEIL LO TOP; lia | constructor]. }
  assert (AG0 : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m m0).
  { eapply (stack_munch_agree Σ OW LB m m0 _ (bv_unsigned sp) HEAP MU). constructor; [cbn [fst snd]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | constructor]. }
  destruct (realign32 (bv_unsigned sp) 128 ltac:(clear; lia) ltac:(clear - CEIL LO C1; unfold BnHeapA.ACEIL in *; lia) ltac:(clear - SPR; lia) ltac:(reflexivity) AL16) as [(R0 & EL)|(R16 & EL)].
  - (* [comment removed for export] *)
    assert (ESPL : Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -128))) 18446744073709551584 = bv_unsigned sp + -128).
    { rewrite unsigned_lit by (clear - CEIL LO C1 SPR; unfold BnHeapA.ACEIL in *; lia). replace (bv_unsigned sp + -128) with (bv_unsigned sp - 128) by (clear; lia). exact EL. }
    rewrite !ESPL.
    apply (rw_cells_fr_list m0 _ _ 1 7) in FR. cbn [fr_list cb_first firstn skipn app csize cbytes cells_size Nat.add] in FR.
    pose proof (rw_cells_app_l m0 _ [CB 8 (le8 (Z_to_bv 64 0)); CB 56 (cells_bytes [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1])] _ FR) as FRL.
    pose proof (rw_cells_skip m0 _ [CB 8 (le8 (Z_to_bv 64 0)); CB 56 (cells_bytes [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1])] _ 64 FR ltac:(reflexivity)) as FRH.
    replace (bv_unsigned sp + -128 + 64) with (bv_unsigned sp + -64) in FRH by (clear; lia). clear FR.
    apply evt_done.
    eapply (ese_pro_tail_cps Q) with (lo := lo) (OW := OW) (LB := LB) (g := 56%nat);
      [exact HEAP0 | exact ST | exact CEIL | unfold RT_STACK; clear - LO; lia | unfold USTACK_TOP; clear - TOP; lia | clear - R0; Z.div_mod_to_equations; lia
      | clear; lia | clear; lia | clear; lia | assumption | exact FLEN | exact CRED | exact FRL | exact FRH |].
    intros Σ1 m3 f ra' u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 F' fc' j3 j5 HEAP3 FRESH GEO CR1 EL1 ST3 MI3 AGF FRL3 FRH3 FRF3 FRS3.
    eapply (K Σ1 m3 f (bv_unsigned sp + -128) 56%nat _ []); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST3 | exact MI3
      | exact (agree_on_trans _ _ _ _ AG0 AGF) | clear - R0; Z.div_mod_to_equations; lia | clear; lia | clear; lia | clear; lia | reflexivity
      | exact FRL3 | exact FRH3 | exact FRF3 | exact FRS3].
  - (* [comment removed for export] *)
    assert (ESPL : Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -128))) 18446744073709551584 = bv_unsigned sp + -144).
    { rewrite unsigned_lit by (clear - CEIL LO C1 SPR; unfold BnHeapA.ACEIL in *; lia). replace (bv_unsigned sp + -128) with (bv_unsigned sp - 128) by (clear; lia). rewrite EL. clear; lia. }
    rewrite !ESPL.
    carve_frame 16%nat ST.
    pose proof (rw_cells_app_join m0 (bv_unsigned sp + -144) [CB 16 junk0] _ FR0
                  ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -144 + Z.of_nat 16) with (bv_unsigned sp + -128) by (clear; lia); exact FR)) as FRJ.
    cbn [app] in FRJ.
    apply (rw_cells_split_CB ctbsegs _ _ [] 16 _ _ [8; 8]%nat) in FRJ; [| reflexivity]. cbn [mk_CB_cells app] in FRJ.
    apply (rw_cells_fr_list m0 _ _ 1 9) in FRJ. cbn [fr_list cb_first firstn skipn app csize cbytes cells_size Nat.add] in FRJ.
    lazymatch type of FRJ with rw_cells _ _ _ (?c1 :: ?c2 :: _) =>
      pose proof (rw_cells_app_l m0 _ [c1; c2] _ FRJ) as FRL;
      pose proof (rw_cells_skip m0 _ [c1; c2] _ 80 FRJ ltac:(reflexivity)) as FRH end.
    replace (bv_unsigned sp + -144 + 80) with (bv_unsigned sp + -64) in FRH by (clear; lia). clear FR FRJ.
    apply evt_done.
    eapply (ese_pro_tail_cps Q) with (lo := lo) (OW := OW) (LB := LB) (g := 72%nat);
      [exact HEAP0 | exact ST | exact CEIL | unfold RT_STACK; clear - LO; lia | unfold USTACK_TOP; clear - TOP; lia | clear - R16; Z.div_mod_to_equations; lia
      | clear; lia | clear; lia | clear; lia | assumption | exact FLEN | exact CRED | exact FRL | exact FRH |].
    intros Σ1 m3 f ra' u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 F' fc' j3 j5 HEAP3 FRESH GEO CR1 EL1 ST3 MI3 AGF FRL3 FRH3 FRF3 FRS3.
    eapply (K Σ1 m3 f (bv_unsigned sp + -144) 72%nat _ (_ ++ _)); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST3 | exact MI3
      | exact (agree_on_trans _ _ _ _ AG0 AGF) | clear - R16; Z.div_mod_to_equations; lia | clear; lia | clear; lia | clear; lia
      | cbn [cells_bytes cbytes]; rewrite <- app_assoc; reflexivity
      | exact FRL3 | exact FRH3 | exact FRF3 | exact FRS3].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ese_epi_cps : forall (Q : config -> Prop)
    (x1 gp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word)
    (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (mk : mem) (Σk : rts RT) (OWk LB : list block) (lo f spa : Z) (g : nat) (junk gj j0 : list byte) (hrest : list cell),
  @BnHeapA.AHEAP (push AR f 0) Σk OWk LB mk -> (forall b, In b LB -> off_fr f 0 b) ->
  stk ctbsegs mk lo spa -> ACEIL <= lo -> lo <= spa ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp - 144 <= spa -> spa <= bv_unsigned sp - 128 ->
  Z.of_nat g = bv_unsigned sp - spa - 72 -> junk = gj ++ cells_bytes [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] ->
  mem_inv ctbsegs mk ->
  rw_cells ctbsegs mk spa [CB 8 j0; CB g junk] ->
  rw_cells ctbsegs mk (bv_unsigned sp + -64) (C8 s0 :: C8 ra :: hrest) -> Z.of_nat (cells_size hrest) = 48 ->
  (forall (Σ' : rts RT) (m' : mem) (x10' : word),
     AHEAP Σ' OWk LB m' -> rt_credit RT Σ' = rt_credit RT Σk -> rt_live RT Σ' = rt_live RT Σk ->
     stk ctbsegs m' lo (bv_unsigned sp) -> mem_inv ctbsegs m' ->
     agree_on (aclient_addr (OWk ++ LB) spa) mk m' ->
     cps ctbsegs (ASTA RT Σ' PMc (eq
       (MS (mkR ra sp gp (wz TP_A) x5 x6 x7 s0 s1 x10' x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
           F (ret_pc ra) fc None m' (seg_rom ctbsegs)))) Q) ->
  cps ctbsegs (ASTA RT Σk PMc (eq
    (MS (mkR x1 (Z_to_bv 64 spa) gp (wz TP_A) x5 x6 x7 (Z_to_bv 64 (bv_unsigned sp + -48)) x9 x10 x11 x12 x13 x14 x15 x16 x17
              x18 x19 x20 (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) s8 s9 s10 s11 x28 x29 x30 x31)
        F (wz ESE_CALL_RA) fc None mk (seg_rom ctbsegs)))) Q.
Proof.
  intros until hrest. intros HEAPk OFFL STk CEIL LOK SPT SPAL SPAH GSZ SAVJ MIk FRk FRHk HRS K.
  unfold ESE_CALL_RA, MallocRep.wz in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (@AH_fr_geo (push AR f 0) Σk OWk LB mk f 0%nat HEAPk (or_introl eq_refl)) as GEO.
  destruct GEO as (G1 & G2 & G3 & G4 & G5). change (fs_size 0) with 64 in *. unfold SEGTOP_A in G4.
  pose proof (@AH_ceil (push AR f 0) _ _ _ _ HEAPk) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *. cbn [ar_SP0 push amb] in C1, C2, C3.
  unfold BnHeapA.ACEIL in *. cbn [ar_SP0 push amb] in *.
  assert (ESPA : bv_unsigned (Z_to_bv 64 spa) = spa) by (apply unsigned_lit; clear - C1 CEIL LOK SPAH SPR; lia).
  assert (Ef : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; clear - G1 G3 C3; lia).
  assert (SHR : 2147450880 <= shad f /\ shad f + 8 <= 17594333495296).
  { unfold shad, SHB. pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)).
    assert (f / 8 + 8 <= 2 ^ 44) by (assert (f / 8 < 2 ^ 44 - 8); [apply Z.div_lt_upper_bound; lia | lia]). lia. }
  (* [comment removed for export] *)
  destruct (@AH_fr_wr (push AR f 0) _ _ _ _ f 0%nat HEAPk (or_introl eq_refl)) as (WF & WS). change (fs_size 0) with 64 in WF, WS.
  destruct (wr_at_rw_CB mk f _ WF ltac:(clear; lia)) as (jf & FRF). destruct (wr_at_rw_CB mk (shad f) _ WS ltac:(clear; lia)) as (js & FRS).
  change (Z.to_nat (64 - 8)) with 56%nat in FRF. change (Z.to_nat (64 / 8)) with 8%nat in FRS.
  apply (rw_cells_split_CB ctbsegs _ _ [] 56 _ [] [8; 48]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  apply (rw_cells_split_CB ctbsegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in FRS; [| reflexivity]. cbn [mk_CB_cells app] in FRS.
  (* [comment removed for export] *)
  pose proof (fr_saved mk spa [CB 8 j0] g junk gj [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] [] (bv_unsigned sp + -64) ltac:(rewrite app_nil_r; exact FRk) SAVJ
                ltac:(cbn; tauto) ltac:(cbn [cells_size csize Nat.add app]; clear - GSZ; lia)) as FRSAV.
  cbn [cells_size csize Nat.add app] in FRSAV.
  replace (bv_unsigned sp + -64 - Z.of_nat 56 - Z.of_nat 0) with (bv_unsigned sp + -120) in FRSAV by (clear; lia).
  pose proof (munch_refl [(spa, spa); (f, f + 56); (shad f, shad f + 8)]%Z mk) as MU. pose proof (wmono_refl ctbsegs mk) as WM.
  apply cps_from_evt'.
  step. sbstep.
  do 2 step. remember (Z_to_bv 64 1172321806) as wret eqn:Eret.
  step.
  step. if_cases KF; zify_cond KF; [exfalso; rewrite ?Ef in KF; clear - KF G1; lia|]. clear KF.
  step.
  do 8 sbstep.
  subst wret.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
  assert (HEAPa : @BnHeapA.AHEAP (push AR f 0) Σk OWk LB ma).
  { eapply (@fr3_heap (push AR f 0) Σk OWk LB mk ma f 0%nat spa spa 56 8 (or_introl eq_refl) HEAPk MU WM);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | unfold USTACK_TOP; clear - SPT SPAH; lia | change (fs_size 0) with 64; clear; lia | change (fs_size 0) with 64; clear; lia | exact OFFL]. }
  assert (INCk : forall b, In b (OWk ++ LB) -> In b (OWk ++ LB)) by (intros b Hb; exact Hb).
  assert (OFFk : forall b, In b (OWk ++ LB) -> off_fr f 0 b).
  { intros b Hb. apply in_app_or in Hb as [Hb|Hb]; [exact (@AH_ow_off_fr (push AR f 0) Σk OWk LB mk f 0%nat b HEAPk (or_introl eq_refl) Hb) | exact (OFFL b Hb)]. }
  assert (GEO : @fr_geo (push AR f 0) f 0) by (unfold fr_geo, SEGTOP_A, BnHeapA.ACEIL; cbn [ar_SP0 push amb]; change (fs_size 0) with 64; auto).
  assert (AGa : agree_on (aclient_addr (OWk ++ LB) spa) mk ma).
  { eapply (@fr3_agree (push AR f 0) Σk OWk LB mk mk ma f 0%nat spa spa 56 8 (OWk ++ LB) HEAPk MU GEO);
      [change (fs_size 0) with 64; clear; lia | change (fs_size 0) with 64; clear; lia | unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | clear; lia | exact INCk | exact OFFk]. }
  (* [comment removed for export] *)
  destruct (frame_release_cellsA Σk OWk LB ma f 0%nat HEAPa OFFL) as (fl & CFL & CPTR & L0 & L1 & L2 & L3 & L4 & LBK & REL).
  change (fs_size 0) with 64 in *. replace (f + 64 - 8) with (f + 56) in CPTR by (clear; lia). unfold BnHeapA.ACEIL, SEGTOP_A in L1, L3. cbn [ar_SP0 push amb] in L1.
  assert (Efl : bv_unsigned (Z_to_bv 64 fl) = fl) by (apply unsigned_lit; clear - L0 L1 C3; lia).
  clear MU WM.
  pose proof (munch_refl [(fl, fl + 1)]%Z ma) as MU2. pose proof (wmono_refl ctbsegs ma) as WM2.
  step.
  sbstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mc end.
  destruct (REL mc MU2 WM2 CFL) as (Σ' & HEAP6 & CR6 & AL6 & AM6 & EL6 & EF6 & ES6).
  assert (AGc : agree_on (aclient_addr (OWk ++ LB) spa) ma mc).
  { eapply (@fl_agree (push AR f 0) Σk OWk LB ma ma mc fl spa (OWk ++ LB) HEAPa MU2);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; exact L1 | unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | unfold SEGTOP_A; exact L3 | exact LBK]. }
  apply evt_done. eapply cps_conseq; [| intros c Hc; exact (ASTA_reframe Σk Σ' _ c AL6 AM6 Hc) | intros c Hc; exact Hc].
  apply cps_from_evt'.
  step.
  step.
  do 9 step.
  eapply stk_release in FRk; [| eassumption | clear - CEIL LOK; lia].
  cbn [cells_size csize Nat.add] in FRk.
  match type of FRk with stk _ _ _ ?e => replace e with (bv_unsigned sp + -64) in FRk by (clear - GSZ; lia) end.
  eapply stk_release in FRHk; [| exact FRk | clear - CEIL LOK GSZ SPAH; lia].
  cbn [cells_size csize] in FRHk. rewrite !Nat2Z.inj_add, HRS in FRHk.
  match type of FRHk with stk _ _ _ ?e => replace e with (bv_unsigned sp) in FRHk by (clear; lia) end.
  do 2 step.
  apply evt_done. unfold MallocRep.wz in K.
  eapply (K Σ' mc); [exact HEAP6 | exact CR6 | exact EL6 | exact FRHk | assumption | exact (agree_on_trans _ _ _ _ AGa AGc)].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
Local Notation E_vset := (E_ERR_set_error_1f9340 : uk_call 0x1f9244 0x1f9364 0x1f93fc).   (* [comment removed for export] *)
Theorem ERR_set_error_walkA : forall rs lib reason,
  (forall f, @ERR_vset_error_specA (push AR f 0) UK rs lib reason) -> ERR_set_error_specA rs lib reason.
Proof.
  intros rs lib reason VSET bo0. unfold ap_stmtA. intros until K. intros ras PRE TP UW CTX NE ARGS KOW KIDS.
  pose proof PRE as (HEAP & AS & IDS & DC & ST & CEIL & LOSP & TOP & AL16 & MI & CRED & FRM).
  unfold ERR_SET_ERROR_STACK, ERR_SET_ERROR_COST, ERR_SET_ERROR_FRAMES in LOSP, CRED, FRM.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (AH_ceil _ _ _ _ HEAP) as (C1 & C2 & C3).
  assert (VPOS : 0 <= ERR_VSET_ERROR_STACK /\ 0 <= ERR_VSET_ERROR_COST /\ 0 <= ERR_VSET_ERROR_FRAMES /\ RT_STACK <= ERR_VSET_ERROR_STACK)
    by (unfold ERR_VSET_ERROR_STACK, ERR_VSET_ERROR_COST, ERR_VSET_ERROR_FRAMES, RT_STACK; clear; lia).
  intros X Φ D SAFE LINK.
  change (wz ERR_SET_ERROR) with (wz ESE_ENTRY).
  eapply (ese_pro_cps _) with (lo := lo) (OW := OW) (LB := LB);
    [exact HEAP | exact ST | exact CEIL | unfold ESE_FRAME; clear - LOSP VPOS; lia | exact TOP | exact AL16 | exact MI | exact TP
    | clear - FRM VPOS; lia | clear - CRED VPOS; lia |].
  intros Σ1 m3 f spa g junk gj ra' u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 F' fc' j80 j3 j5 HEAP3 FRESH GEO CR1 EL1 ST3 MI3 AGF SPA32 SPAL SPAH GSZ SAVJ FRL FRH FRF FRS.
  assert (ESPA : bv_unsigned (Z_to_bv 64 spa) = spa)
    by (apply unsigned_lit; unfold BnHeapA.ACEIL, SEGTOP_A, STACK_WIN, USTACK_TOP in *; clear - C1 C3 CEIL LOSP SPAL SPAH SPR TOP VPOS; lia).
  (* [comment removed for export] *)
  pose proof (pro_closeA Σ st m OW LB E bo sp lo _ _ _ f 0%nat Σ1 m3 spa 128 PRE HEAP3 ST3 MI3 AGF CR1 SPA32
                ltac:(clear - SPAL; lia) ltac:(clear - SPAH; lia) ltac:(clear; lia) ltac:(unfold ERR_SET_ERROR_STACK; clear - VPOS; lia)
                ltac:(unfold ERR_SET_ERROR_COST; clear - VPOS; lia) ltac:(unfold ERR_SET_ERROR_FRAMES; clear - VPOS; lia)) as PRE1.
  unfold ERR_SET_ERROR_STACK, ERR_SET_ERROR_COST, ERR_SET_ERROR_FRAMES in PRE1.
  replace (144 + ERR_VSET_ERROR_STACK - 128 - 16) with ERR_VSET_ERROR_STACK in PRE1 by (clear; lia).
  replace (1 + ERR_VSET_ERROR_COST - 1) with ERR_VSET_ERROR_COST in PRE1 by (clear; lia).
  replace (1 + ERR_VSET_ERROR_FRAMES - 1) with ERR_VSET_ERROR_FRAMES in PRE1 by (clear; lia).
  eapply (implAp_elim (err_set_error rs st)); [| exact SAFE | exact LINK | exact EL1].
  (* [comment removed for export] *)
  apply implAp_from_evt. unfold ESE_CALL, MallocRep.wz. step. apply evt_done.
  eapply implAp_post.
  { (* [comment removed for export] *)
    assert (ES48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      by (apply unsigned_lit; unfold BnHeapA.ACEIL, SEGTOP_A, STACK_WIN, USTACK_TOP in *; clear - C1 C3 CEIL LOSP SPR TOP VPOS; lia).
    eapply (VSET f bo0) with (ras := bv_unsigned ra :: ras); [exact PRE1 | reflexivity | | | apply cons_ne | exact ARGS | exact KOW | exact KIDS].
    - rewrite ESPA, ES48.
      eapply (uw_call_lower m m3 (bv_unsigned sp) spa (bv_unsigned sp + -48) 16 [] (bv_unsigned ra) (bv_unsigned s0) ras);
        [exact UW | exact NE | clear; lia | eapply agree_on_mono; [exact AGF|]; intros a Ha; left; exact Ha | reflexivity | clear - SPAH; lia
        | clear - AL16; Z.div_mod_to_equations; lia | unfold USTACK_TOP in *; clear - TOP; lia | apply bv_unsigned_in_range
        | rewrite !Z_to_bv_bv_unsigned; cbn [app]; replace (bv_unsigned sp + -48 + -16) with (bv_unsigned sp + -64) by (clear; lia);
          eapply rw_cells_prefix; exact FRH ].
    - rewrite unsigned_lit by (clear; lia). exact (uk_ctx_call _ _ _ _ E_vset CTX). }
  intros [[] st'] Σk msk POSTk. cbv beta in POSTk.
  destruct POSTk as (y0 & y1 & y2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & F2 & fc2 & mk & OWk & bo2 & -> & PREk & AXPk & CREDk & KEPTk & RESk).
  cbn [fst snd] in PREk, KEPTk, RESk. unfold MallocRep.wz in PREk, AXPk |- *.
  rewrite (ret_pc_even 0x1f9364) by (clear; lia).
  rewrite ESPA in AXPk.
  pose proof PREk as (HEAPk & ASk & IDSk & DCk & STk & CEILk & LOSPk & TOPk & AL16k & MIk & CREDk' & FRMk). rewrite ESPA in STk, LOSPk.
  cbn [ar_FR ar_RT ar_SP0 push amb] in CREDk.
  (* [comment removed for export] *)
  assert (STW : forall a, spa <= a < bv_unsigned sp -> ax_client LB spa LIBW_A a).
  { intros a Ha. split; [| left; clear - Ha TOP; unfold USTACK_TOP in *; lia].
    unfold LIBW_A. cbn [rin_ivs fst snd]. unfold BnHeapA.ACEIL, SEGTOP_A, STACK_WIN in *. clear - Ha C1 CEIL LOSP SPAL VPOS. lia. }
  assert (FRLk : rw_cells ctbsegs mk spa [CB 8 (le8 (Z_to_bv 64 f)); CB g junk]).
  { apply (rw_cells_cb_first mk spa [C8 (Z_to_bv 64 f); CB g junk] 1). eapply rw_cells_agree; [exact AXPk | exact FRL |].
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply STW. clear - Ha GSZ. lia. }
  assert (FRHk : rw_cells ctbsegs mk (bv_unsigned sp + -64) [C8 s0; C8 ra; CB 8 j80; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
  { eapply rw_cells_agree; [exact AXPk | exact FRH |]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply STW. clear - Ha SPAH. lia. }
  clear FRL FRH FRF FRS.
  (* [comment removed for export] *)
  intros X2 Φ2 D2 SAFE2 LINK2.
  eapply (ese_epi_cps _) with (lo := lo) (LB := LB) (gj := gj) (hrest := [CB 8 j80; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]);
    [exact HEAPk | intros b Hb; apply FRESH; apply in_or_app; right; exact Hb | exact STk | exact CEIL | clear - LOSPk; lia | exact TOP
    | clear - SPAL; lia | clear - SPAH; lia | exact GSZ | exact SAVJ | exact MIk | exact FRLk | exact FRHk | reflexivity |].
  intros Σ' m' x10' HEAP' CR' EL' ST' MI' AG'.
  eapply (implAp_elim (ARet (tt, st'))); [| exact SAFE2 | exact LINK2 | exact EL'].
  apply implAp_ret.
  eapply (epi_closeA _ (tt, st') ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2
            Σ st m OW LB E bo lo _ _ _ f 0%nat (Z_to_bv 64 spa) Σ1 m3 ERR_VSET_ERROR_COST Σk mk OWk K bo2 Σ' m');
    [exact PRE | exact AGF | exact CR1 | rewrite ESPA; clear - SPAH; lia | exact PREk | rewrite ESPA; exact AXPk | exact CREDk | exact KEPTk
    | exact KOW | unfold ERR_SET_ERROR_COST; clear; lia | exact HEAP' | exact CR' | exact ST' | exact MI' | rewrite ESPA; exact AG' | exact RESk].
Qed.

End WithRT.

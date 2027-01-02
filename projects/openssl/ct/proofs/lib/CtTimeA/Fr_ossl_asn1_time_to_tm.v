(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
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
From OSSVerify.Proofs.openssl.ct.lib.CtA Require Import Layout RT_iface RT_client_kit D_defs D_cs I_lkit.
From OSSVerify.Proofs.openssl.ct.lib.BnW Require Import BnTac BnMem BnTacX.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtBnU.BnKit BnP.BnKit2.
From OSSVerify.Proofs.openssl.ct.lib.BnAsan Require Import AsKit AsLoop.
From OSSVerify.Proofs.openssl.ct.lib.CtKitA Require Import RT_iface2 LibKitA ARun BnHeapA ImplA ImplAX BnIfaceA AsStruct RtCallA UnwindA.
From OSSVerify.Proofs.openssl.ct.lib.CtFrameA Require Import AFrameKit AFrameCall AFrameTac.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtRepU.ApCells.
From OSSVerify.Proofs.openssl.ct.lib.CtRepA Require Import ApRepDefs ApRep ApIface ApFrame.
From OSSVerify.Proofs.openssl.ct.lib.CtRepU Require Import ApUTac.
From OSSVerify.Proofs.openssl.ct.lib.CtRepA Require Import ApATac.
From OSSVerify.Proofs.openssl.ct.lib.CtRepU Require Import ApUTac.   (* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition T2T_ENTRY : Z := 0x26ec34.
Definition T2T_TAIL : Z := 0x26ec7c.        (* [comment removed for export] *)
Definition T2T_BODY : Z := 0x26ed68.        (* [comment removed for export] *)
Definition T2T_EXIT : Z := 0x26f648.        (* [comment removed for export] *)
Definition T2T_RET : Z := 0x26f748.
Definition T2T_SM_RA : Z := 0x26eca8.       (* [comment removed for export] *)
Definition T2T_FRAME : Z := 336.          (* [comment removed for export] *)
Definition T2T_MAGIC : Z := 0x41b58ab3.
Definition T2T_RETIRED : Z := 0x45e0360e.
Definition T2T_DESCR : Z := 0x282c6.        (* [comment removed for export] *)
Definition T2T_GOT_FN : Z := 0x5a9f70.      (* [comment removed for export] *)

Section WithRT.
Context {AR : ARun}.
Local Notation RT := (@ar_RT AR).
Local Notation AF := (@ar_AF AR).
Local Notation PMc := (@ar_PMc AR).
Local Notation FR := (@ar_FR AR).
Local Notation ACEIL := (@BnHeapA.ACEIL AR).
Local Notation AHEAP := (@BnHeapA.AHEAP AR).

(* [comment removed for export] *)
Definition t2t_shadow_pro : list cell := 
  [C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 241); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243); C1 (Z_to_bv 8 243)].

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma t2t_pro_tail_cps : forall (Q : config -> Prop)
    (ra sp gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0e rae : word)
    (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (Σ : rts RT) (OW LB : list block) (lo spa : Z) (g : nat) (junk : list byte)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 j192 j200 j208 : list byte),
  AHEAP Σ OW LB m0 -> stk ctasegs m0 lo spa -> ACEIL <= lo -> lo + RT_STACK <= spa ->
  bv_unsigned sp + 16 <= USTACK_TOP -> spa mod 32 = 0 -> bv_unsigned a1 <> 0 -> bv_unsigned a1 mod 8 = 0 ->  spa + 320 <= bv_unsigned sp -> bv_unsigned sp <= spa + 336 ->
  Z.of_nat g = bv_unsigned sp - spa - 232 ->
  mem_inv ctasegs m0 -> (length FR < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  rw_cells ctasegs m0 spa [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; CB 8 j184; CB 8 j192; CB 8 j200; CB 8 j208; CB g junk] ->
  rw_cells ctasegs m0 (bv_unsigned sp + -16) [C8 s0e; C8 rae] ->
  (forall (Σ1 : rts RT) (m3 : mem) (f : Z) (ra' t0' t1' t2' a0' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F' fc' (jf24 jf32 jf88 : list byte),
     @BnHeapA.AHEAP (push AR f 1) Σ1 OW LB m3 -> (forall b, In b (OW ++ LB) -> off_fr f 1 b) -> fr_geo f 1 ->
     rt_credit RT Σ1 = rt_credit RT Σ - 1 -> rt_live RT Σ1 = rt_live RT Σ ->
     stk ctasegs m3 lo spa -> mem_inv ctasegs m3 ->
     agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 m3 ->
    rw_cells ctasegs m3 spa [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; C8 (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned a1 + 4)) ≫ 3 + SHB)); CB 8 j192; CB 8 j200; CB 8 j208; CB g junk] ->
     rw_cells ctasegs m3 (bv_unsigned sp + -16) [C8 s0e; C8 rae] ->
     rw_cells ctasegs m3 f [C8 (Z_to_bv 64 T2T_MAGIC); C8 (Z_to_bv 64 T2T_DESCR); C8 (Z_to_bv 64 T2T_ENTRY); CB 8 jf24; CB 56 jf32; CB 32 jf88] ->
     rw_cells ctasegs m3 (shad f) t2t_shadow_pro ->
     cps ctasegs (ASTA RT Σ1 PMc (eq
      (MS (mkR ra' (Z_to_bv 64 spa) gp (wz TP_A) t0' t1' t2' sp (Z_to_bv 64 spa) a0' (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned a1 + 4)) ≫ 3 + SHB)) (Z_to_bv 64 2550836) a3' a4' a5' a6' a7' a0 s3 (Z_to_bv 64 SHB) a1 s6 (Z_to_bv 64 (bv_unsigned a1 + 4)) (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) s11 t3' t4' t5' t6')
           F' (wz T2T_BODY) fc' None m3 (seg_rom ctasegs)))) Q) ->
  cps ctasegs (ASTA RT Σ PMc (eq
    (MS (mkR ra (Z_to_bv 64 spa) gp (wz TP_A) t0 t1 t2 sp (Z_to_bv 64 spa) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz T2T_TAIL) fc None m0 (seg_rom ctasegs)))) Q.
Proof.
  intros until j208. intros HEAP ST CEIL LO SPT SPA32 UBNZ_a1 UBAL_a1 SPA1 SPA2 GSZ MI FLEN CRED FRL FRH K.
  unfold RT_STACK, MallocRep.wz, T2T_TAIL, T2T_BODY in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (AH_ceil _ _ _ _ HEAP) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *.
  destruct (fr_consts _ _ _ _ HEAP) as (K1 & K2 & K3 & K4).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return in *.
  assert (ESPA : bv_unsigned (Z_to_bv 64 spa) = spa) by (apply unsigned_lit; unfold BnHeapA.ACEIL in *; lia).
  pose proof (munch_refl [(spa, bv_unsigned sp)]%Z m0) as MU0. pose proof (wmono_refl ctasegs m0) as WM0.
  apply cps_from_evt'.
  do 8 step.
  step. (* [comment removed for export] *) if_false.
  do 2 step.
  assert (HEAPa : AHEAP Σ OW LB m0).
  { eapply (AH_frame Σ OW LB m0 m0 _ HEAP MU0 WM0). constructor; [left; cbn [fst snd]; unfold BnHeapA.ACEIL, USTACK_TOP in *; clear - CEIL LO SPT SPA1; lia | constructor]. }
  assert (AGa : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 m0).
  { eapply (stack_munch_agree Σ OW LB m0 m0 _ (bv_unsigned sp) HEAP MU0). constructor; [cbn [fst snd]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | constructor]. }
  apply evt_done.
  eapply cps_step_rt.
  { eapply (stack_malloc_cpsAp 1) with (lo := lo) (OW := OW) (LB := LB); try reflexivity; rewrite ?ESPA; try eassumption; unfold RT_STACK, USTACK_TOP; try lia. }
  intros Σ1 ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & f & -> & MI1 & ST1 & WM1 & AG1 & HEAP1 & FRESH & CR1 & GEO & (jf & FRF) & (js & FRS)) EL1.
  rewrite ESPA in ST1, AG1. unfold MallocRep.wz.
  rewrite (ret_pc_even 0x26eca8) by lia.
  destruct GEO as (G1 & G2 & G3 & G4 & G5). change (fs_size 1) with 128 in *.
  apply (rw_cells_agree _ _ _ _ _ AG1) in FRL; [| intros a Ha; left; cbn [cells_size csize Nat.add] in Ha; unfold USTACK_TOP; clear - Ha GSZ SPT SPA1; lia].
  apply (rw_cells_agree _ _ _ _ _ AG1) in FRH; [| intros a Ha; left; cbn [cells_size csize Nat.add] in Ha; unfold USTACK_TOP; clear - Ha SPT SPA1; lia].
  change (Z.to_nat (128 - 8)) with 120%nat in FRF. change (Z.to_nat (128 / 8)) with 16%nat in FRS.
  apply (rw_cells_split_CB ctasegs _ _ [] 120 _ [] [8; 8; 8; 8; 56; 32]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  apply (rw_cells_split_CB ctasegs _ _ [] 16 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in FRS; [| reflexivity].
  cbn [mk_CB_cells app] in FRS.
  assert (GF : ro_cells ctasegs m1 T2T_GOT_FN [C8 (Z_to_bv 64 T2T_ENTRY)]).
  { destruct (af_client_consts RT AF Σ1 m1 (@AH_art (push AR f 1) _ _ _ _ HEAP1)) as (_ & _ & _ & _ & R).
    apply (relro_ro_cells m1 _ _ R); unfold T2T_GOT_FN, T2T_ENTRY; [cbn; repeat split | unfold RELRO_LO; lia | unfold RELRO_HI; cbn; lia | vm_compute; reflexivity]. }
  unfold T2T_GOT_FN, T2T_ENTRY in GF.
  assert (Ef : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; unfold BnHeapA.ACEIL in *; lia).
  unfold SEGTOP_A in G4.
  assert (SHR : 2147450880 <= shad f /\ shad f + 16 <= 17594333495296).
  { unfold shad, SHB. pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)).
    assert (f / 8 + 16 <= 2 ^ 44) by (assert (f / 8 < 2 ^ 44 - 16); [apply Z.div_lt_upper_bound; unfold BnHeapA.ACEIL in *; lia | lia]). lia. }
  pose proof (munch_refl [(spa, bv_unsigned sp); (f, f + 120); (shad f, shad f + 16)]%Z m1) as MU1. pose proof (wmono_refl ctasegs m1) as WMr.
  apply cps_from_evt'.
  do 3 step.
  step. if_cases KF; zify_cond KF; [| exfalso; rewrite ?Ef in KF; lia]. clear KF.
  do 9 step.
  remember (Z_to_bv 64 1102416563) as wmag eqn:Emag. remember (Z_to_bv 64 164550) as wdsc eqn:Edsc. remember (Z_to_bv 64 2550836) as wfpc eqn:Efpc.
  do 5 step.
  replace (bv_unsigned (Z_to_bv 64 f) ≫ 3 + SHB) with (shad f) by (unfold shad; rewrite Ef, Z.shiftr_div_pow2 by lia; reflexivity).
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  step.
  sbstep.
  sbstep.
  step.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  do 2 step.
  subst wmag wdsc wfpc.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m3 end.
  assert (HEAP3 : @BnHeapA.AHEAP (push AR f 1) Σ1 OW LB m3).
  { eapply (@fr3_heap (push AR f 1) Σ1 OW LB m1 m3 f 1%nat spa (bv_unsigned sp) 120 16 (or_introl eq_refl) HEAP1 MU1 WMr);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | unfold USTACK_TOP; clear - SPT; lia
      | change (fs_size 1) with 128; clear; lia | change (fs_size 1) with 128; clear; lia | intros b Hb; apply FRESH; apply in_or_app; right; exact Hb]. }
  assert (GEO : fr_geo f 1) by (unfold fr_geo, SEGTOP_A; change (fs_size 1) with 128; auto).
  assert (AGF : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m0 m3).
  { eapply agree_on_trans; [exact AGa|].
    eapply agree_on_trans; [eapply agree_on_mono; [exact AG1|]; intros a [Ha|[Ha|Ha]]; [left; clear - Ha SPA1; lia | right; left; exact Ha | right; right; exact Ha]|].
    eapply (fr3_agree Σ OW LB m0 m1 m3 f 1%nat spa (bv_unsigned sp) 120 16 (OW ++ LB) HEAP MU1 GEO);
      [change (fs_size 1) with 128; clear; lia | change (fs_size 1) with 128; clear; lia | clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | clear - SPA1; lia
      | intros b Hb; exact Hb | exact FRESH]. }
  apply evt_done. unfold MallocRep.wz in K |- *.
  eapply (K Σ1 m3 f); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST1 | assumption | exact AGF | exact FRL | exact FRH | exact FRF | exact FRS].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma t2t_pro_cps : forall (Q : config -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (Σ : rts RT) (OW LB : list block) (lo : Z),
  AHEAP Σ OW LB m -> stk ctasegs m lo (bv_unsigned sp) -> ACEIL <= lo -> lo + T2T_FRAME + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned a1 <> 0 -> bv_unsigned a1 mod 8 = 0 -> 
  mem_inv ctasegs m -> tp = wz TP_A -> (length FR < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  (forall (Σ1 : rts RT) (m3 : mem) (f spa : Z) (g : nat) (junk gj : list byte) (ra' t0' t1' t2' a0' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F' fc' (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j192 j200 j208 jf24 jf32 jf88 : list byte),
     @BnHeapA.AHEAP (push AR f 1) Σ1 OW LB m3 -> (forall b, In b (OW ++ LB) -> off_fr f 1 b) -> fr_geo f 1 ->
     rt_credit RT Σ1 = rt_credit RT Σ - 1 -> rt_live RT Σ1 = rt_live RT Σ ->
     stk ctasegs m3 lo spa -> mem_inv ctasegs m3 ->
     agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m m3 ->
     rw_cells ctasegs m3 spa [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; C8 (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned a1 + 4)) ≫ 3 + SHB)); CB 8 j192; CB 8 j200; CB 8 j208; CB g junk] ->
     rw_cells ctasegs m3 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
     rw_cells ctasegs m3 f [C8 (Z_to_bv 64 T2T_MAGIC); C8 (Z_to_bv 64 T2T_DESCR); C8 (Z_to_bv 64 T2T_ENTRY); CB 8 jf24; CB 56 jf32; CB 32 jf88] ->
     rw_cells ctasegs m3 (shad f) t2t_shadow_pro ->
     spa mod 32 = 0 -> bv_unsigned sp - 336 <= spa -> spa <= bv_unsigned sp - 320 ->
     Z.of_nat g = bv_unsigned sp - spa - 232 -> junk = gj ++ cells_bytes [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] ->
     cps ctasegs (ASTA RT Σ1 PMc (eq
       (MS (mkR ra' (Z_to_bv 64 spa) gp (wz TP_A) t0' t1' t2' sp (Z_to_bv 64 spa) a0' (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned a1 + 4)) ≫ 3 + SHB)) (Z_to_bv 64 2550836) a3' a4' a5' a6' a7' a0 s3 (Z_to_bv 64 SHB) a1 s6 (Z_to_bv 64 (bv_unsigned a1 + 4)) (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) s11 t3' t4' t5' t6')
           F' (wz T2T_BODY) fc' None m3 (seg_rom ctasegs)))) Q) ->
  cps ctasegs (ASTA RT Σ PMc (eq
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz T2T_ENTRY) fc None m (seg_rom ctasegs)))) Q.
Proof.
  intros until lo. intros HEAP ST CEIL LO TOP AL16 UBNZ_a1 UBAL_a1 MI -> FLEN CRED K.
  unfold T2T_ENTRY, T2T_FRAME, RT_STACK, MallocRep.wz in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (AH_ceil _ _ _ _ HEAP) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *.
  pose proof (munch_refl [(bv_unsigned sp - 336, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl ctasegs m) as WM.
  apply cps_from_evt'.
  carve_frame 320%nat ST.
  apply (rw_cells_split_CB ctasegs _ _ [] 320 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 18 step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m0 end.
  assert (HEAP0 : AHEAP Σ OW LB m0).
  { eapply (AH_frame Σ OW LB m m0 _ HEAP MU WM). constructor; [left; cbn [fst snd]; unfold BnHeapA.ACEIL, USTACK_TOP in *; clear - CEIL LO TOP; lia | constructor]. }
  assert (AG0 : agree_on (aclient_addr (OW ++ LB) (bv_unsigned sp)) m m0).
  { eapply (stack_munch_agree Σ OW LB m m0 _ (bv_unsigned sp) HEAP MU). constructor; [cbn [fst snd]; clear - CEIL LO; unfold BnHeapA.ACEIL in *; lia | constructor]. }
  destruct (realign32 (bv_unsigned sp) 320 ltac:(clear; lia) ltac:(clear - CEIL LO C1; unfold BnHeapA.ACEIL in *; lia) ltac:(clear - SPR; lia) ltac:(reflexivity) AL16) as [(R0 & EL)|(R16 & EL)].
  - (* [comment removed for export] *)
    assert (ESPL : Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -320))) 18446744073709551584 = bv_unsigned sp + -320).
    { rewrite unsigned_lit by (clear - CEIL LO C1 SPR; unfold BnHeapA.ACEIL in *; lia). replace (bv_unsigned sp + -320) with (bv_unsigned sp - 320) by (clear; lia). exact EL. }
    rewrite !ESPL.
    apply (rw_cells_fr_list m0 _ _ 27 11) in FR. cbn [fr_list cb_first firstn skipn app csize cbytes cells_size Nat.add] in FR.
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13 :: ?c14 :: ?c15 :: ?c16 :: ?c17 :: ?c18 :: ?c19 :: ?c20 :: ?c21 :: ?c22 :: ?c23 :: ?c24 :: ?c25 :: ?c26 :: ?c27 :: _) =>
      pose proof (rw_cells_app_l m0 _ [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23; c24; c25; c26; c27] _ FR) as FRL;
      pose proof (rw_cells_skip m0 _ [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23; c24; c25; c26; c27] _ 304 FR ltac:(reflexivity)) as FRH end.
    replace (bv_unsigned sp + -320 + 304) with (bv_unsigned sp + -16) in FRH by (clear; lia). clear FR.
    apply evt_done.
    eapply (t2t_pro_tail_cps Q) with (lo := lo) (OW := OW) (LB := LB) (g := 88%nat);
      [exact HEAP0 | exact ST | exact CEIL | unfold RT_STACK; clear - LO; lia | unfold USTACK_TOP; clear - TOP; lia | clear - R0; Z.div_mod_to_equations; lia  | exact UBNZ_a1 | exact UBAL_a1
      | clear; lia | clear; lia | clear; lia | assumption | exact FLEN | exact CRED | exact FRL | exact FRH |].
    intros Σ1 m3 f ra' t0' t1' t2' a0' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' jf24 jf32 jf88 HEAP3 FRESH GEO CR1 EL1 ST3 MI3 AGF FRL3 FRH3 FRF3 FRS3.
    eapply (K Σ1 m3 f (bv_unsigned sp + -320) 88%nat _ []); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST3 | exact MI3
      | exact (agree_on_trans _ _ _ _ AG0 AGF) | exact FRL3 | exact FRH3 | exact FRF3 | exact FRS3
      | clear - R0; Z.div_mod_to_equations; lia | clear; lia | clear; lia | clear; lia | reflexivity].
  - (* [comment removed for export] *)
    assert (ESPL : Z.land (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -320))) 18446744073709551584 = bv_unsigned sp + -336).
    { rewrite unsigned_lit by (clear - CEIL LO C1 SPR; unfold BnHeapA.ACEIL in *; lia). replace (bv_unsigned sp + -320) with (bv_unsigned sp - 320) by (clear; lia). rewrite EL. clear; lia. }
    rewrite !ESPL.
    carve_frame 16%nat ST.
    pose proof (rw_cells_app_join m0 (bv_unsigned sp + -336) [CB 16 junk0] _ FR0
                  ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -336 + Z.of_nat 16) with (bv_unsigned sp + -320) by (clear; lia); exact FR)) as FRJ.
    cbn [app] in FRJ.
    apply (rw_cells_split_CB ctasegs _ _ [] 16 _ _ [8; 8]%nat) in FRJ; [| reflexivity]. cbn [mk_CB_cells app] in FRJ.
    apply (rw_cells_fr_list m0 _ _ 27 13) in FRJ. cbn [fr_list cb_first firstn skipn app csize cbytes cells_size Nat.add] in FRJ.
    lazymatch type of FRJ with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13 :: ?c14 :: ?c15 :: ?c16 :: ?c17 :: ?c18 :: ?c19 :: ?c20 :: ?c21 :: ?c22 :: ?c23 :: ?c24 :: ?c25 :: ?c26 :: ?c27 :: _) =>
      pose proof (rw_cells_app_l m0 _ [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23; c24; c25; c26; c27] _ FRJ) as FRL;
      pose proof (rw_cells_skip m0 _ [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20; c21; c22; c23; c24; c25; c26; c27] _ 320 FRJ ltac:(reflexivity)) as FRH end.
    replace (bv_unsigned sp + -336 + 320) with (bv_unsigned sp + -16) in FRH by (clear; lia). clear FR FRJ.
    apply evt_done.
    eapply (t2t_pro_tail_cps Q) with (lo := lo) (OW := OW) (LB := LB) (g := 104%nat);
      [exact HEAP0 | exact ST | exact CEIL | unfold RT_STACK; clear - LO; lia | unfold USTACK_TOP; clear - TOP; lia | clear - R16; Z.div_mod_to_equations; lia  | exact UBNZ_a1 | exact UBAL_a1
      | clear; lia | clear; lia | clear; lia | assumption | exact FLEN | exact CRED | exact FRL | exact FRH |].
    intros Σ1 m3 f ra' t0' t1' t2' a0' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' jf24 jf32 jf88 HEAP3 FRESH GEO CR1 EL1 ST3 MI3 AGF FRL3 FRH3 FRF3 FRS3.
    eapply (K Σ1 m3 f (bv_unsigned sp + -336) 104%nat _ (_ ++ _)); [exact HEAP3 | exact FRESH | exact GEO | exact CR1 | exact EL1 | exact ST3 | exact MI3
      | exact (agree_on_trans _ _ _ _ AG0 AGF) | exact FRL3 | exact FRH3 | exact FRF3 | exact FRS3
      | clear - R16; Z.div_mod_to_equations; lia | clear; lia | clear; lia | clear; lia
      | cbn [cells_bytes cbytes]; rewrite <- app_assoc; reflexivity].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma t2t_epi_cps : forall (Q : config -> Prop)
    (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x27 x28 x29 x30 x31 : word)
    (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (mk : mem) (Σk : rts RT) (OWk LB : list block) (lo f spa : Z) (g : nat) (junk gj : list byte)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 j192 j200 j208 : list byte) (hrest : list cell),
  @BnHeapA.AHEAP (push AR f 1) Σk OWk LB mk -> (forall b, In b LB -> off_fr f 1 b) ->
  stk ctasegs mk lo spa -> ACEIL <= lo -> lo <= spa -> 
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp - 336 <= spa -> spa <= bv_unsigned sp - 320 ->
  Z.of_nat g = bv_unsigned sp - spa - 232 -> junk = gj ++ cells_bytes [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] ->
  mem_inv ctasegs mk ->
  rw_cells ctasegs mk spa [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; CB 8 j184; CB 8 j192; CB 8 j200; CB 8 j208; CB g junk] ->
  rw_cells ctasegs mk (bv_unsigned sp + -16) (C8 s0 :: C8 ra :: hrest) -> Z.of_nat (cells_size hrest) = 0 ->
  (forall (Σ' : rts RT) (m' : mem),
     AHEAP Σ' OWk LB m' -> rt_credit RT Σ' = rt_credit RT Σk -> rt_live RT Σ' = rt_live RT Σk ->
     stk ctasegs m' lo (bv_unsigned sp) -> mem_inv ctasegs m' ->
     agree_on (aclient_addr (OWk ++ LB) spa) mk m' ->
     cps ctasegs (ASTA RT Σ' PMc (eq
      (MS (mkR ra sp x3 (wz TP_A) x5 x6 x7 s0 s1 x22 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
           F (ret_pc ra) fc None m' (seg_rom ctasegs)))) Q) ->
  cps ctasegs (ASTA RT Σk PMc (eq
    (MS (mkR x1 (Z_to_bv 64 spa) x3 (wz TP_A) x5 x6 x7 sp (Z_to_bv 64 spa) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 f) (Z_to_bv 64 (shad f)) (Z_to_bv 64 f) x27 x28 x29 x30 x31)
        F (wz T2T_EXIT) fc None mk (seg_rom ctasegs)))) Q.
Proof.
  intros until hrest. intros HEAPk OFFL STk CEIL LOK  SPT SPAL SPAH GSZ SAVJ MIk FRk FRHk HRS K.
  unfold T2T_EXIT, MallocRep.wz in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
  pose proof (@AH_fr_geo (push AR f 1) Σk OWk LB mk f 1%nat HEAPk (or_introl eq_refl)) as GEO.
  destruct GEO as (G1 & G2 & G3 & G4 & G5). change (fs_size 1) with 128 in *. unfold SEGTOP_A in G4.
  pose proof (@AH_ceil (push AR f 1) _ _ _ _ HEAPk) as (C1 & C2 & C3). unfold SEGTOP_A, SHHI, STACK_WIN, USTACK_TOP in *. cbn [ar_SP0 push amb] in C1, C2, C3.
  unfold BnHeapA.ACEIL in *. cbn [ar_SP0 push amb] in *.
  assert (ESPA : bv_unsigned (Z_to_bv 64 spa) = spa) by (apply unsigned_lit; clear - C1 CEIL LOK SPAH SPR; lia).
  assert (Ef : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; clear - G1 G3 C3; lia).
  assert (SHR : 2147450880 <= shad f /\ shad f + 16 <= 17594333495296).
  { unfold shad, SHB. pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)).
    assert (f / 8 + 16 <= 2 ^ 44) by (assert (f / 8 < 2 ^ 44 - 16); [apply Z.div_lt_upper_bound; lia | lia]). lia. }
  (* [comment removed for export] *)
  destruct (@AH_fr_wr (push AR f 1) _ _ _ _ f 1%nat HEAPk (or_introl eq_refl)) as (WF & WS). change (fs_size 1) with 128 in WF, WS.
  destruct (wr_at_rw_CB mk f _ WF ltac:(clear; lia)) as (jf & FRF). destruct (wr_at_rw_CB mk (shad f) _ WS ltac:(clear; lia)) as (js & FRS).
  change (Z.to_nat (128 - 8)) with 120%nat in FRF. change (Z.to_nat (128 / 8)) with 16%nat in FRS.
  apply (rw_cells_split_CB ctasegs _ _ [] 120 _ [] [8; 112]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  apply (rw_cells_split_CB ctasegs _ _ [] 16 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in FRS; [| reflexivity]. cbn [mk_CB_cells app] in FRS.
  (* [comment removed for export] *)
  pose proof (fr_saved mk spa [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; CB 8 j184; CB 8 j192; CB 8 j200; CB 8 j208] g junk gj [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1] [] (bv_unsigned sp + -16) ltac:(rewrite app_nil_r; exact FRk) SAVJ
                ltac:(cbn; tauto) ltac:(cbn [cells_size csize Nat.add app]; clear - GSZ; lia)) as FRSAV.
  cbn [cells_size csize Nat.add app] in FRSAV.
  replace (bv_unsigned sp + -16 - Z.of_nat 88 - Z.of_nat 0) with (bv_unsigned sp + -104) in FRSAV by (clear; lia).
  pose proof (munch_refl [(spa, spa); (f, f + 120); (shad f, shad f + 16)]%Z mk) as MU. pose proof (wmono_refl ctasegs mk) as WM.
  apply cps_from_evt'.
  step.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  do 2 step.
  remember (Z_to_bv 64 1172321806) as wret eqn:Eret.
  step.
  step. if_cases KF; zify_cond KF; [exfalso; rewrite ?Ef in KF; clear - KF G1; lia|]. clear KF.
  subst wret.
  step.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  sbstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
  assert (HEAPa : @BnHeapA.AHEAP (push AR f 1) Σk OWk LB ma).
  { eapply (@fr3_heap (push AR f 1) Σk OWk LB mk ma f 1%nat spa spa 120 16 (or_introl eq_refl) HEAPk MU WM);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | unfold USTACK_TOP; clear - SPT SPAH; lia | change (fs_size 1) with 128; clear; lia | change (fs_size 1) with 128; clear; lia | exact OFFL]. }
  assert (INCk : forall b, In b (OWk ++ LB) -> In b (OWk ++ LB)) by (intros b Hb; exact Hb).
  assert (OFFk : forall b, In b (OWk ++ LB) -> off_fr f 1 b).
  { intros b Hb. apply in_app_or in Hb as [Hb|Hb]; [exact (@AH_ow_off_fr (push AR f 1) Σk OWk LB mk f 1%nat b HEAPk (or_introl eq_refl) Hb) | exact (OFFL b Hb)]. }
  assert (GEO : @fr_geo (push AR f 1) f 1) by (unfold fr_geo, SEGTOP_A, BnHeapA.ACEIL; cbn [ar_SP0 push amb]; change (fs_size 1) with 128; auto).
  assert (AGa : agree_on (aclient_addr (OWk ++ LB) spa) mk ma).
  { eapply (@fr3_agree (push AR f 1) Σk OWk LB mk mk ma f 1%nat spa spa 120 16 (OWk ++ LB) HEAPk MU GEO);
      [change (fs_size 1) with 128; clear; lia | change (fs_size 1) with 128; clear; lia | unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | clear; lia | exact INCk | exact OFFk]. }
  (* [comment removed for export] *)
  destruct (frame_release_cellsA Σk OWk LB ma f 1%nat HEAPa OFFL) as (fl & CFL & CPTR & L0 & L1 & L2 & L3 & L4 & LBK & REL).
  change (fs_size 1) with 128 in *. replace (f + 128 - 8) with (f + 120) in CPTR by (clear; lia). unfold BnHeapA.ACEIL, SEGTOP_A in L1, L3. cbn [ar_SP0 push amb] in L1.
  assert (Efl : bv_unsigned (Z_to_bv 64 fl) = fl) by (apply unsigned_lit; clear - L0 L1 C3; lia).
  clear MU WM.
  pose proof (munch_refl [(fl, fl + 1)]%Z ma) as MU2. pose proof (wmono_refl ctasegs ma) as WM2.
  step.
  sbstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mc end.
  destruct (REL mc MU2 WM2 CFL) as (Σ' & HEAP6 & CR6 & AL6 & AM6 & EL6 & EF6 & ES6).
  assert (AGc : agree_on (aclient_addr (OWk ++ LB) spa) ma mc).
  { eapply (@fl_agree (push AR f 1) Σk OWk LB ma ma mc fl spa (OWk ++ LB) HEAPa MU2);
      [unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; exact L1 | unfold BnHeapA.ACEIL; cbn [ar_SP0 push amb]; clear - CEIL LOK; lia | unfold SEGTOP_A; exact L3 | exact LBK]. }
  apply evt_done. eapply cps_conseq; [| intros c Hc; exact (ASTA_reframe Σk Σ' _ c AL6 AM6 Hc) | intros c Hc; exact Hc].
  apply cps_from_evt'.
  do 2 step.
  step.
  do 13 step.
  eapply stk_release in FRk; [| eassumption | clear - CEIL LOK; lia].
  cbn [cells_size csize Nat.add] in FRk.
  match type of FRk with stk _ _ _ ?e => replace e with (bv_unsigned sp + -16) in FRk by (clear - GSZ; lia) end.
  eapply stk_release in FRHk; [| exact FRk | clear - CEIL LOK GSZ SPAH; lia].
  cbn [cells_size csize] in FRHk. rewrite !Nat2Z.inj_add, HRS in FRHk.
  match type of FRHk with stk _ _ _ ?e => replace e with (bv_unsigned sp) in FRHk by (clear; lia) end.
  do 2 step.
  apply evt_done. unfold MallocRep.wz in K.
  eapply (K Σ' mc); [exact HEAP6 | exact CR6 | exact EL6 | exact FRHk | assumption | exact (agree_on_trans _ _ _ _ AGa AGc)].
Qed.

End WithRT.

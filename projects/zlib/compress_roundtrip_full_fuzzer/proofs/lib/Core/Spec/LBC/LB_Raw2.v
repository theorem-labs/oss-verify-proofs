(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Raw2 — Spec/LB_Raw at the 2^33 budget with the count (pc-inflate,           ;           s1;
      shapes from unit-d       ). NEW. Live's LB_Raw is untouched; its statement-independent lemmas are reused.

    [QI2 X P] = live's QI with LN2 in the kernel part, LBUDGET2 = KLIM2 = 2^33 for LBUDGET (unit-d       ), and the quota premise
    NG P + 200 <= NMAX2 (unit-d's fallback form of item 2: the count is derived inside the proofs from INVL / SINV /
    AQ, LB_Cnt2.lcnt_le_NG, and the per-path bound LB_Mmc).
    - [raw_malloc_L2] / [raw_free_L2]: live's raw_malloc_L / raw_free_L, same premises with the new names;
    - [QI2_perm], [QI2_fds] (= unit-d's QI'_vm), [QI2_other], [QI2_minv], [QI2_live]. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc
  ubsan_halts.Spec.MallocCtrl ubsan_halts.Spec.Prog ubsan_halts.Spec.KInv Core.Spec.KStep ubsan_halts.Spec.MI_Tree
  ubsan_halts.Spec.MI_Inv ubsan_halts.Spec.MI_Kit ubsan_halts.Spec.MI_Arith ubsan_halts.Spec.MI_List
  ubsan_halts.Spec.MI_Geom ubsan_halts.Spec.MI_Ext ubsan_halts.Spec.MI_TF2 ubsan_halts.Spec.MI_WFree2
  ubsan_halts.Spec.MI_WGroup ubsan_halts.Spec.MI_WSlot ubsan_halts.Spec.MI_WMalloc ubsan_halts.Spec.MI_WEnframe2
  ubsan_halts.Spec.MI_Cnt ubsan_halts.Spec.MI_Sim ubsan_halts.Spec.MI_Contracts Core.Spec.LB_Logic Core.Spec.LB_Kernel
  Core.Spec.LB_Embed Core.Spec.LB_Tables Core.Spec.LB_Inv Core.Spec.LB_Sum Core.Spec.LB_Bound Core.Spec.LB_Tree
  Core.Spec.LB_StmtA Core.Spec.LB_WFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Raw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2 Core.Spec.LBC.LB_Mmc Core.Spec.LBC.LB_Cnt2.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling. Context {CE__ : Ceiling}.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition LBUDGET2 : Z := KLIM2.

Definition QI2 (X : list (bptr * Z)) (P : Z -> Z) : assn PState := fun s mo =>
  (exists st L BL LS, strip st = ps_m s /\ INVL x0 st L BL LS /\ SINV x0 st BL /\ AQ st BL P
      /\ KL L (ps_brk s) mo /\ LI L mo /\ LN2 L mo /\ Permutation (map xs X) (map bs BL))
  /\ PHI P + R63X X <= LBUDGET2 /\ NG P + 200 <= NMAX2.

Lemma QI2_live X P s mo : QI2 X P s mo -> live mo <= LBUDGET2.
Proof.
  intros [(st & L & BL & LS & _ & INV & SI & HAQ & HK & HL & _ & HP) [HB _]].
  pose proof (live_bound x0 st L BL LS P INV SI HAQ (ps_brk s) mo eq_refl HK HL) as LB.
  unfold ORPH in LB. cbn [x_orph x0] in LB. rewrite <- (R63X_eq X BL HP) in LB. unfold live, PGSZ in *. lia.
Qed.

Lemma QI2_perm X Y P s mo : Permutation X Y -> QI2 X P s mo -> QI2 Y P s mo.
Proof.
  intros HXY [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) [HB HG]]. split; [|split; [|exact HG]].
  - exists st, L, BL, LS. repeat (split; [assumption|]). etransitivity; [| exact HP]. apply Permutation_map. apply Permutation_sym. exact HXY.
  - unfold R63X in *. rewrite (zsum_map_perm _ _ _ (Permutation_sym HXY)). exact HB.
Qed.

Lemma QI2_fds X P s mo mo' : QI2 X P s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None ->
  m_kernel mo' = m_kernel mo -> QI2 X P s mo'.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hvm Hmi Hh Hk. split; [| exact HB].
  exists st, L, BL, LS. repeat (split; [assumption|]). split; [| split; [| split; [| exact HP]]].
  - destruct HK; constructor;
      try (apply (resv_top_keep mo mo'); [rewrite Hvm, Hk; reflexivity| rewrite Hvm; reflexivity| rewrite Hvm; reflexivity| assumption]);
      try (apply (vdso_in_keep mo mo'); [rewrite Hvm, Hk; reflexivity| rewrite Hvm; reflexivity| assumption]);
      try (rewrite Hvm); auto.
  - unfold LI in *. rewrite Hvm. exact HL.
  - unfold LN2 in *. rewrite Hvm. exact HN.
Qed.

Lemma QI2_minv X P s mo : QI2 X P s mo -> minv mo /\ m_halted mo = None.
Proof. intros [(st & L & BL & LS & _ & _ & _ & _ & HK & _) _]. split; [exact (kl_minv _ _ _ HK)| exact (kl_halt _ _ _ HK)]. Qed.

Lemma QI2_other X P s s' mo : QI2 X P s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> QI2 X P s' mo.
Proof.
  intros [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) HB] Hm Hb. split; [| exact HB].
  exists st, L, BL, LS. rewrite Hm, Hb. repeat (split; [assumption|]). exact HP.
Qed.
Lemma QI2_set_so X P s mo v : QI2 X P s mo -> QI2 X P (set_so_ps v s) mo.
Proof. intros H. eapply QI2_other; [exact H| reflexivity| reflexivity]. Qed.

Theorem raw_free_L2 X P p n :
  mspecL LBUDGET2 (QI2 ((p, n) :: X) P) (raw_free p) (fun _ => QI2 X P).
Proof.
  unfold raw_free.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) [HB HNG]]].
  assert (Hin : In (fst p, n) (map bs BL)) by (eapply Permutation_in; [exact HP| left; reflexivity]).
  apply in_map_iff in Hin as ([[c off] n'] & Ebs & Hk). unfold bs in Ebs. cbn in Ebs.
  assert (Ec : c = fst p) by congruence. assert (En : n' = n) by congruence. subst n'.
  rewrite R63X_cons in HB. pose proof (bigb_nonneg n) as BBn.
  pose proof (R63X_eq _ _ HP) as R63E. rewrite R63X_cons in R63E.
  pose proof (lcnt_le_NG st L BL LS P INV SI HAQ HNG) as HCNT.

  assert (QT : qtree LBUDGET2 L (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True)).
  { rewrite <- E, <- Ec.
    eapply (qtree_of_full pans0 pupd0 pans0_range (RR := FREL)).
    - exact (free_fq st L BL LS P c off n LBUDGET2 INV SI HAQ Hk ltac:(unfold LBUDGET2, KLIM2, PGSZ in *; lia)).
    - exact (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)).
    - intros; exact I. }
  assert (QT2 : qtree2 LBUDGET2 L (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True)).
  { apply (qtree2_of_mmc _ LBUDGET2 L _ 0 QT (mmc_cfree _ _)); lia. }
  eapply mspecL_bind.
  { eapply mspecL_pre; [apply (membedL2 LBUDGET2 (cfree (ps_m s1) (Some (fst p))) (fun _ _ => True) GT L s1 ltac:(unfold LBUDGET2; lia) frame_ok_GT QT2)|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN| exact I]. }
  intros stc'. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & Hm & Hfa & Hso).
  apply mspecL_upd'. intros s mo [-> ->].

  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2).
  rewrite <- E, <- Ec in Hf, HL2.
  pose proof (strel_follow (free_control pans0 pupd0 st (aadd c (UNIT * off)) c tt (INVL_hdr_ok pans0 pupd0 st L BL LS c off n INV Hk)) ans) as SF.
  rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (free st (Some (aadd c (UNIT * off))))) ans) as [[o' st']|] eqn:FF; [| destruct SF].
  unfold FREL in SF. cbn in SF.
  destruct (free_sim pans0 pupd0 pans0_range st L BL LS c off n tt ans o' st' INV Hk FF) as (_ & _ & LIVE' & LS' & INV').
  destruct (free_simQ st L BL LS P c off n tt ans o' st' INV SI HAQ Hk FF) as [SI' HAQ'].
  rewrite HL2 in INV'.
  split; [| split; [lia| exact HNG]].
  exists st', L', (bl_remove c BL), LS'. cbn [ps_m ps_brk set_m].
  split; [exact SF|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
  split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
  pose proof (bl_remove_perm ((c, off), n) BL Hk (INVL_nodup_slots _ _ _ _ _ INV)) as BP. cbn [bs bslot bsize fst snd] in BP.
  apply (Permutation_cons_inv (l:=map xs X) (a:=bs ((c, off), n))). etransitivity; [| exact BP]. etransitivity; [| exact HP]. cbn [map xs fst snd]. unfold bs. cbn [bslot bsize fst snd]. rewrite Ec. apply Permutation_refl.
Qed.

Section RAWQ2.
Hypothesis MQ : malloc_core_fq_stmt.

Theorem raw_malloc_L2 X P n : 0 <= n ->
  mspecL LBUDGET2 (fun s mo => QI2 X P s mo /\ ROOMX X P n /\ PHI P + R63X X + bigb n <= LBUDGET2) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => QI2 ((p, n) :: X) P s mo /\ n < 2 ^ 63
                        | None => QI2 X P s mo
                        end).
Proof using CE__ MQ.
  intros Hn. unfold raw_malloc.
  eapply mspecL_bind; [apply mspecL_get|]. intros s0.
  apply mspecL_pointwise. intros s1 mo1 [-> ([(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HN & HP) [HB0 HNG]] & HRX & HB)].
  pose proof (R63X_eq _ _ HP) as R63E. pose proof (ROOMX_eq X BL P n HP HRX) as HR.
  assert (HBB : PHI P + R63 BL + bigb n <= LBUDGET2 + 3 * PGSZ) by (unfold PGSZ; lia).
  pose proof (lcnt_le_NG st L BL LS P INV SI HAQ HNG) as HCNT.

  assert (QT : qtree LBUDGET2 L (cmalloc (ps_m s1) n) (fun _ _ => True)).
  { rewrite <- E.
    eapply (qtree_of_full8 pans0 pupd0 pans0_range (RR := MREL)).
    - exact (malloc_INVL st L BL LS n INV Hn).
    - exact (malloc_fbnd8 MQ st L BL LS P n LBUDGET2 INV SI HAQ Hn HR HBB).
    - exact (malloc_control pans0 pupd0 pans0_range st n tt).
    - intros; exact I. }
  assert (QT2 : qtree2 LBUDGET2 L (cmalloc (ps_m s1) n) (fun _ _ => True)).
  { apply (qtree2_of_mmc _ LBUDGET2 L _ MMC_MALLOC QT (mmc_cmalloc _ _)); rewrite MMC_MALLOC_val; lia. }
  eapply mspecL_bind.
  { eapply mspecL_pre; [apply (membedL2 LBUDGET2 (cmalloc (ps_m s1) n) (fun _ _ => True) GT L s1 ltac:(unfold LBUDGET2; lia) frame_ok_GT QT2)|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [exact HK|]. split; [exact HL|]. split; [exact HN| exact I]. }
  intros [stc' rc]. cbn beta iota.
  apply mspecL_pointwise. intros s2 mo2 (L' & CP & _ & HK' & HL' & HN' & _ & Hm & Hfa & Hso).
  eapply mspecL_seq with (R := fun s mo => s = set_m stc' s2 /\ mo = mo2).
  { apply mspecL_upd'. intros s mo [-> ->]. auto. }
  intros _. apply mspecL_ret. intros s mo [-> ->].

  destruct (cpath_follow _ _ _ _ CP) as (ans & Hf & HL2). rewrite <- E in Hf, HL2.
  pose proof (strel_follow (malloc_control pans0 pupd0 pans0_range st n tt) ans) as SF. rewrite Hf in SF.
  destruct (follow (prun pans0 pupd0 tt (malloc st n)) ans) as [[o' [st' rf]]|] eqn:FF; [| destruct SF].
  destruct (malloc_simQ MQ st L BL LS P n LBUDGET2 tt ans o' st' rf INV SI HAQ Hn HR HBB FF) as (rc2 & Hf2 & RES).
  rewrite Hf in Hf2. assert (Est : stc' = strip st') by congruence. assert (Erc : rc = rc2) by congruence. subst rc2.
  rewrite HL2 in RES.
  destruct rf as [pf|]; destruct rc as [c|]; try (exfalso; exact RES).
  - destruct RES as (off & LS' & Epf & INV' & SI' & HAQ'). split.
    + split; [| split; [rewrite R63X_cons; lia| exact HNG]].
      exists st', L', (((c, off), n) :: BL), LS'. cbn [ps_m ps_brk set_m].
      split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
      split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'|].
      cbn [map xs bs fst snd]. unfold bs at 1. cbn [bslot bsize fst snd]. apply perm_skip. exact HP.
    + destruct (size_overflows n) eqn:Eov.
      * exfalso. rewrite (cmalloc_overflow _ _ Eov) in CP. inversion CP.
      * unfold size_overflows in Eov. apply Z.leb_gt in Eov. lia.
  - destruct RES as (INV' & SI' & HAQ'). split; [| split; [lia| exact HNG]].
    destruct INV' as [LS' INV'].
    exists st', L', BL, LS'. cbn [ps_m ps_brk set_m].
    split; [symmetry; exact Est|]. split; [exact INV'|]. split; [exact SI'|]. split; [exact HAQ'|].
    split; [exact HK'|]. split; [exact HL'|]. split; [exact HN'| exact HP].
Qed.
End RAWQ2.

End WithCeiling.

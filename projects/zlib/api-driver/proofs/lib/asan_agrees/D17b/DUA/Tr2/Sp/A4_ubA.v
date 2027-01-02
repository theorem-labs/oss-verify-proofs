(*                      (                   ;                       A4_ubA becomes a LIBRARY text under           's
   cross-row rule;          , row A_A04's owner, declined first right       ): D17b/DUA/Tr2/Sp/A4_ubA.v, EDITION 2 (= edition 1 + minvc_vw4u, ADDITIVE), the
   CODE-FREE CUT of relabel e9's D17b/DUA/Tr2/Sp/A4_ubA.v (        D17b/DUA/Sp/A4_ubA.v r0,       ; replay count 0).
   KEPT VERBATIM (statements and proofs): [disj_ofF4u] (the patched A4_ubA.v l.48-52) and [aframe_keep4A] (the contract's
   frame across a store that touches none of its 704 bytes; over r2's AFrameWA.aframe_sizeA,          ).
   CUT, and why:
   - [aframe_slots4A]: its six words (152, 160, 224, 240, 496 and the shadow base at 512) are 11-15's; r2's ascrA has no
     ax_224 / ax_240 / ax_496 and r2's 512 is a live-cap constant (AFrameWA's header: an r2 arm states its instance with
     AFrameWA.aframe_wordA / aframe_setsA);
   - [aframe_b4A] and [ub4_closeA]: arm 4's own stores and walk (code points of target_run): row A_A04's text.
   EDITION 2 (SUPERSEDES edition 1         , which       l0bk places; ADDITIVE): [minvc_vw4u] (Section Ub4A, at the end),
     relabel e9's lemma at the instance LIB := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
     ZtRepA.tfpA / LibRepA.hpA (RULING RA-1), its librep laws from A8_tailA (lr_frame_full, lr_vm_full) and its munch
     facts from A_hsiteA (stdout_file_munchA, scratch_okA_munchA, dkeepA). Changes to edition 1's part: imports only
     (Dsl / DslZlib / ModelA / AsanW / the rep modules / A_minvA / A_hsiteA / A8_tailA, all before ArmStmtA LAST) and the
     local abbreviation [mem] writes BvBase.byte in full (DslBytes also has a byte); edition 1's two lemmas are
     unchanged in statement and proof.
   Cross-row users of the kept names (            / relabel e9): aframe_keep4A A0 A3 A5 A6 A8 A9 A14 A15 A16 A19 A21
   A38_kitA; disj_ofF4u A13 A21 A38_kitA; minvc_vw4u (relabel e12) A0_kitA A8_headA A11_topCA A15_resetA A18_headA
   A38_kitA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AFrameWA.
(* EDITION 2: what minvc_vw4u reads *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA A8_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option BvBase.byte).   (* ed2: qualified (DslBytes also has a byte); the same term as ed1 *)

(* VERBATIM: the patched A4_ubA.v l.48-52 *)
Lemma disj_ofF4u : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.

Section Fr4A.
  Context {rc : runConstT}.

  (** the frame across a store that touches none of its 704 bytes *)
  Lemma aframe_keep4A : forall F T X hv sn st h2 fsv (W : list (Z * Z)) (m m' : mem),
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_s1 F) 704 -> aframeA F T X hv sn st h2 fsv m'.
  Proof.
    intros F T X hv sn st h2 fsv W m m' FSV AF MU WM DJ. unfold aframeA in *.
    eapply rw_cells_transport; [exact AF| exact MU| exact WM|].
    rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV). exact DJ.
  Qed.
End Fr4A.

(* ---- EDITION 2 (ADDITIVE): relabel e9's Section Ub4A opening and [minvc_vw4u] (the patched A4_ubA.v l.54-130's
   first lemma), verbatim but the Section's REFILE hypothesis, which minvc_vw4u does not read ---- *)
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Section Ub4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** A4A's minvc_vw4s: a store set W inside V's pc cell and the free stack below the arm's frame, with the VM and the
      D-state moved as a cursor read allows (dkeepA), keeps the opened invariant (A_minvA.minvc_close_armA) *)
  Lemma minvc_vw4u : forall F2 RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F2 RNG d s m c LA LBL errv -> actx_siteA F2 ->
    munch W m m' -> wmono psegs m m' -> warmA F2 W [] ->
    Forall (fun iv : Z * Z => (V_A F2 + 16 <= fst iv /\ snd iv <= V_A F2 + 24)
                              \/ (ac_lo F2 + 4096 <= fst iv /\ snd iv <= ac_sp F2)) W ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F2) (ac_sp F2) ->
    VAT psegs m' (V_A F2) c' -> vm_rel hp (ac_pay F2) (ac_cfg F2) d' c' -> vm_wf d' ->
    A_hsiteA.dkeepA d d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    MemInvAc LIB hp AI glob_shzA F2 RNG d' s m' c' /\ presFA AI F2 (winVA F2) m m'.
  Proof.
    intros F2 RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA FW MI' ST' V' REL' WF' K EAR EHV.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F2 LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    destruct K as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
    assert (VT : V_A F2 + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    assert (VBLK : forall b, In b (ac_lb F2 ++ LA ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F2 \/ V_A F2 + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (DW : forall A0 n0, A0 + n0 <= V_A F2 + 16 \/ V_A F2 + 24 <= A0 ->
                 A0 + n0 <= ac_lo F2 + 4096 \/ ac_sp F2 <= A0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. apply disj_ofF4u. eapply Forall_impl; [| exact FW]. intros [l h] [X|X]; cbn in X |- *; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW;
        unfold amem_rng, A_V_SIZE in *; lia. }
    assert (SZ' : stk_shz0 psegs m' (ac_sp F2) ARM_STACK_A).   (* e9: the literal 131072 (= ARM_STACK_A;     / e11 LIST) *)
    { unfold ARM_STACK_A, stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. apply DW;
        unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *; clear - RV ALO ALS AL AH AB47 AAB VT; Z.div_mod_to_equations; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply A_hsiteA.scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | |];
        try (apply DW; unfold amem_rng, A_V_SIZE in *; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F2 ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F2 LA LBL m b HP Hb') as (R1 & R2 & R3).
      apply DW; unfold A_V_SIZE in *; lia. }
    split.
    - apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA A8_tailA.lr_frame_full A8_tailA.lr_vm_full GS_ACI ACI_FILE ACI_BUF
               F2 RNG d d' s s m m' W [] c c' LA LBL errv MO AOK MU WM WA);
        [ intros iv [] | exact MI' | exact ST' | exact SO' | reflexivity | exact SZ' | exact SCR' | exact V' | exact REL'
        | exact WF' | exact EAR | exact EHV | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS
        | exact KN ].
    - exact (A_minvA.presF_armA AI F2 RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end)).
  Qed.
End Ub4A.

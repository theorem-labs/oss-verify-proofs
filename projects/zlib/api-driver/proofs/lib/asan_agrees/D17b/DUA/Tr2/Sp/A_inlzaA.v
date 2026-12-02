(*                      (                     ,              FREE row; rows A_A08 and A_A18): THE r2 PORT of        
   D17b/DUA/Sp/A_inlzaA.v (replay count 0), published as D17b/DUA/Tr2/Sp/A_inlzaA.v. Made by           's
                       (4 literals by AddrA name) and                    (30 From lines, 29 qualified names), and two
   hand rows as relabel e9's               (ACI_BUFH's end (AddrA.d_stdin__buf + 0x20); ACI_RSEG's end
   (AddrA.seg1_lo + 0x1000)). No statement changed otherwise; no code point in it. The 11-15 header follows.
          (                ),            (G2, the ASan ORIGINAL image; the kit, the     's split of        and its
          of         the bridge over [axWA] is the kit owner's text):
   THE INLINED dsl_zalloc AT THE PHASE INVARIANT, r0. A       DRAFT: the two statements are NOT frozen; they stand
   on       's Orig/DUA/Sp/A_zinlA (r2: the proved text         , its statement not frozen yet) and on my
   Orig/DUA/Sp/A_inlrdS (r3 c23c858e, not frozen yet).

   WHY. In the original the arms' dsl_zalloc is inlined in target_run, so the kept [A8_axA.ax8A_za] (a CALL of
   dsl_zalloc at the phase invariant) serves no arm.       's A_zinlA gives the memory side of an inlined site:
   its raw result [zinl_rawA], and over an opened invariant [zinl_grantA] / [zinl_refuseA]. This text is the step
   from there back to the phase invariant, with no code point in it: what [ax8A_za]'s continuation got.

   THE TWO STATEMENTS (both [Definition .. : Prop]; the proofs follow in the second Section).
   - [za_grant_close_stmt]: the raw result of a granted site at [axWA win] gives [axWA win] again at the model's
     granted state, the new block at the head of the phase's blocks; the step fact; the zeroed payload; the block's
     range. TWO sp's: [sp] is the invariant's (the arm's frame cells stand at sp .. ac_sp F); [sps] is the sp the
     site calls malloc at (sp itself, or lower when the arm calls with pushed words).
   - [kstep_refl_stmt]: the step fact of a step that writes nothing. A REFUSED site (the live cap is exceeded, the
     code jumps away before the malloc call) leaves memory, footprint and model state as they were, so the
     invariant stands as it is and only the step fact is to say.
   The statement of the granted case is       's draft A_zinlXA r0 (48f8ad75) with the Section arguments as they
   type-check. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA ArmReadA A_sitesA A_ksiteA ShadowKitA RelroLawsA A8_axA A_zinlA A_inlrdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
#[local] Abbreviation zgrowA_c := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c.
#[local] Abbreviation zinl_rawA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA.
#[local] Abbreviation zinl_grantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_grantA.

(* ===================================================================== *)
(** * THE STATEMENTS                                                      *)
(* ===================================================================== *)
Section AInlZaS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** STATEMENT 1: a granted inlined dsl_zalloc of [n] payload bytes at the phase invariant over any window that
      holds V. [zinl_rawA] is A_zinlA's raw result at the site's own sp [sps], over the heap's block list of the
      invariant (the grown arena [pre ++ LA2]) *)
  Definition za_grant_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG RNG' m0 (d0 d2 : DS) LA2 LBL ps sp sps frame K (d : DS) s s' (m m' : mem)
           (c : vmc) pre errv (n : Z) (p : aptrA) (A : Z),
      (forall a, winVA F a -> win a) ->
      axWA librep hp AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
      actx_siteA F -> 0 <= K -> 0 <= n <= 65536 ->
      ac_lo F <= sps -> sps <= sp ->
      fp_le RNG RNG' ->
      zinl_rawA AI (ac_L F) RNG' sps (V_A F) n (ac_lo F) c s s' (LBa F (pre ++ LA2) LBL) m m' p A ->
      axWA librep hp AI glob_shzA win F RNG' m0 d0 d2 LA2 LBL ps sp frame K (zgrantA d p (16 + n)) s' m'
           (zgrowA_c c A (16 + n)) ((p, A, 16 + n) :: pre) errv
      /\ kstepWA AI win F pre m m'
      /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n).

  (** STATEMENT 2: the step fact of a step that writes nothing (a refused site; any branch that only reads) *)
  Definition kstep_refl_stmt : Prop :=
    forall (win : Z -> Prop) F (pre : list ablk3) (m : mem), kstepWA AI win F pre m m.
End AInlZaS.

(* ===================================================================== *)
(** * THE PROOFS                                                          *)
(* ===================================================================== *)
Section AInlZaA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (* A8_axA's Section hypotheses that the close reads (the same words; A_zinlA's LR_FRAMEc and GS_ACI are LR_FRAME
     and GS_FRAME word for word) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  (** STATEMENT 1: by the kept A8_axA.ax8A_za's granted case, its lines after the site's post is opened, over
      A_zinlA.zinl_siteA at LA := pre ++ LA2 *)
  Lemma za_grant_close : za_grant_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold za_grant_close_stmt.
    intros win F RNG RNG' m0 d0 d2 LA2 LBL ps sp sps frame K d s s' m m' c pre errv n p A
           WIN AX AOK K0 NR SPSL SPSH FPLE RAW.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (SPS' : sps <= ac_sp F) by lia.
    pose proof RAW as (_ & _ & _ & _ & _ & _ & _ & _ & HEAPR & _).
    assert (GR : zinl_grantA AI librep hp glob_shzA F d s c (pre ++ LA2) LBL m sps n errv s' RNG' m' p A).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_siteA; eassumption. }
    destruct GR as (ZC & VH' & BR & LOK & V' & REL' & WF' & CH' & SCR' & HP' & LR' & BP' & RA' & RSA').
    pose proof ZC as (MI' & ST' & ERR' & AUX' & SOE' & AEF' & SO' & PAY' & CFG' & UP' & RT' & SZ' & SW' & SZV' & GS'
                      & FRK' & PR' & ZP').
    assert (INC : incl (LBa F (pre ++ LA2) LBL)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n) :: LBa F (pre ++ LA2) LBL))
      by (intros x Hx; right; exact Hx).
    assert (LR2' : librep m' d2 ps LA2 LBL).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.librep_keep_oldA
        with (pre := pre) (m := m) (sp := sps) (RNG := RNG) (s := s) (RNG' := RNG') (st' := psa_m s')
             (LB' := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n) :: LBa F (pre ++ LA2) LBL);
        eassumption. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      apply (FRK' _ _ FRM); lia. }
    assert (PV : presFA AI F win m m')
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.presFA_win_mono AI F (winVA F) win m m' WIN PR').
    assert (PR0' : presFA AI F win m0 m')
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PV]).
    assert (PENm' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m')
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA with (m := m) (m' := m');
          eassumption).
    assert (PENr' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG')
      by (eapply penvA_rng_mono; [exact FPLE| exact PENr]).
    (* the arm's new blocks are old blocks of the heap: kept *)
    assert (NK : nkeepA pre m m').
    { intros a (b & Hb & Hr).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s (pre ++ LA2) LBL sps m m' AOK HP ZP' b a
               (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_or_app _ _ _ (or_introl Hb)))))) Hr). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_fields d p (16 + n))
      as (EA' & EH' & ET' & EB' & EP' & EC' & EL').
    assert (LRn : librep m' (zgrantA d p (16 + n)) ps (((p, A, 16 + n) :: pre) ++ LA2) LBL).
    { eapply lib_of_oldA with (d2 := d2); try eassumption.
      all: first [rewrite EH'; exact EH| rewrite ET'; exact ET| rewrite EB'; exact EB| rewrite EA', EA; reflexivity]. }
    split; [| split; [exact (conj NK PV)| split; [exact BP'| exact BR]]].
    split.
    { refine (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP' (conj _ (conj AEF' (conj SO'
               (conj _ (conj _ (conj IB1 (conj _ (conj _ (conj ERR' (conj UP' (conj MI' (conj ST'
               (conj AUX' (conj RT' (conj SZ' (conj SW' (conj SZV' (conj GS' (conj VH' (conj PENm' PENr')))))))))))))))))))))))))).
      - rewrite <- PWS in LRn. exact LRn.
      - rewrite EP'. exact PAY'.
      - rewrite EC'. exact CFG'.
      - rewrite EC'. exact IB2.
      - rewrite EP'. exact IB3. }
    split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|]. split; [exact PR0'|].
    split; [rewrite EH'; exact EH|]. split; [rewrite ET'; exact ET|]. split; [rewrite EB'; exact EB|].
    split; [rewrite EA', EA; reflexivity|].
    split; [replace K with (K + 0) by lia;
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_trans;
              [exact MF| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_zgrant; exact PCFE| lia| lia]|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI| lia| exact LOK]|].
    split; [exact PWS|].
    split; [exact LR2'| exact ABO2].
  Qed.

  (** STATEMENT 2 *)
  Lemma kstep_refl : kstep_refl_stmt AI.
  Proof.
    unfold kstep_refl_stmt. intros win F pre m. split; [apply nkeep_reflA|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.presFA_reflA.
  Qed.
End AInlZaA.

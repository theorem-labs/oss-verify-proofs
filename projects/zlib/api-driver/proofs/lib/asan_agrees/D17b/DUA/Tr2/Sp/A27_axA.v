(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   the three invariant-level steps of the arm (no code point): the 11-15         D17b/DUA/Sp/A27_axA (      ) as
             's e12 base has it (re-pointed to the r2 roots), over               's r2 A8_axA / A_csiteA / A_ksiteA /
   A8_lemA and      , and my r2 A27_zsiteA (mix_split27 / mix27). Rules applied (port/axA.rules): the D17b.DU.Sp
   H_flag import dropped (               ; no name of it is cited). The 11-15 header follows. *)
(*        (                ),             ARM 27 (op_mutate) on the ASan ORIGINAL image, over the contract set r4:
   three steps of the arm AT THE ALLOCATION-PHASE INVARIANT `A8_axA.ax8A` (      's cut edition), none of them at a
   code point:
     new_old_apart27: the newest new block is apart from every block of the invariant's old lists;
     ax27_grant: the inlined dsl_zalloc's raw result (A_zinlA.zinl_rawA, by A_zinlA.zinl_siteA) gives the invariant
       with the granted block as the one new block; the assembly is A8_axA.ax8A_za's granted case, word for word
       where the names allow;
     ax27_mc: `__asan_memcpy(e, src, len)` into the payload of the newest new block FROM ANY OTHER LIVE BLOCK of
       the invariant's lists (arm 27 copies from a library payload). MODELLED ON A8_axA.ax8A_mc, whose source is
       the input buffer: its proof with the source block a variable; PROPOSED AS THAT LEMMA's GENERAL FORM; as
       A8_axA r4's ax8A_mc it takes `sp <= ac_sp F - 32` right after its first premise (the contract set);
     ax27_fill: a write into the newest new block's payload together with V's rng word (dsl_fill's loop): the
       payload by A8_axA.ax8A_wr at the memory in between (A27_zsiteA.mix_split27), the rng word by
       A_csiteA.minvo_close_csA (the walk of A8_axA.ax8A_u8_close at the window + 168).
   (The 11-15 build note is dropped: this r2 edition's build is in its INDEX row.) *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteA A_flag A_u32 A_csiteS A_csiteA ArmReadA ArmKit25A ArmKitM2A A_sitesA A_ksiteA ShadowKitA RelroLawsA A_keepWA A_zinlA A27_zsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
#[local] Abbreviation zgrowA_c := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c.
Local Notation wz z := (Z_to_bv 64 z).

(** V's rng word against the model's: the patched DUA/Sp/A27_mutA's rel_rng27 / wf_rng27, their words *)
Lemma rel_rng27 : forall hpx PAY CFG (d : DS) c x, vm_rel hpx PAY CFG d c -> vm_rel hpx PAY CFG (sd_rng d x) (set_rng c x).
Proof.
  intros hpx PAY CFG d c x R. OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vm_rel_from R.
Qed.

Lemma wf_rng27 : forall (d : DS) x, vm_wf d -> 0 <= x < 2^64 -> vm_wf (sd_rng d x).
Proof.
  intros d x W R. destruct W; constructor; OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.dvcbn; try assumption.
Qed.

Section Ax27.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AX8 := (ax8A librep hp AI glob_shzA).

  (** the laws, the client image ranges and __asan_memcpy: A8_axA's texts under A8_axA's names *)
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
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  (* ------------------------------------------------------------------ *)
  (** *** the grant                                                       *)
  (* ------------------------------------------------------------------ *)
  Lemma ax27_grant : forall F RNG RNG' m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s s' (m mP : mem) c errv (n : Z)
      (p : aptrA) (A : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c [] errv ->
    actx_siteA F -> fp_le RNG RNG' -> 0 <= n <= 65536 -> 0 <= K ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI (ac_L F) RNG' sp (V_A F) n (ac_lo F) c s s'
      (LBa F LA2 LBL) m mP p A ->
    AX8 F RNG' m0 d0 d2 LA2 LBL ps sp frame K (zgrantA d p (16 + n)) s' mP (zgrowA_c c A (16 + n)) [(p, A, 16 + n)] errv
    /\ rw_cells psegs mP (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_range A (16 + n)
    /\ d_live d + (16 + n) <= 4194304
    /\ presFA AI F (winVA F) m mP.
  Proof.
    intros F RNG RNG' m0 d0 d2 LA2 LBL ps sp frame K d s s' m mP c errv n p A AX AOK FPLE NR K0 RAW.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    cbn [app] in MO.
    pose proof (Nat2Z.is_nonneg (cells_size frame)) as FS0.
    assert (GR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_grantA AI librep hp glob_shzA F d s c LA2 LBL
                   m sp n errv s' RNG' mP p A).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_siteA;
        first [ exact LR_FRAME | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC
              | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact AOK | exact MO | exact FPLE | exact RAW
              | exact NR | (clear - SPL4 FSZ FS0; lia) ]. }
    destruct GR as (ZC & VH' & BR & LOK & V' & REL' & WF' & CH' & SCR' & HP' & LR' & BP' & RA' & RSA').
    pose proof ZC as (MI' & ST' & ERR' & AUX' & SOE' & AEF' & SO' & PAY' & CFG' & UP' & RT' & SZ' & SW' & SZV' & GS'
                      & FRK' & PR' & ZP').
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    fold (LBa F LA2 LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_fields d p (16 + n))
      as (EA' & EH' & ET' & EB' & EP' & EC' & EL').
    assert (HP'' : AHEAPa (ac_L F) RNG' (psa_m s')
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n) :: LBa F LA2 LBL) mP).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP'].
      exact (LBa_cons_permA F (p, A, 16 + n) LA2 LBL). }
    assert (LR2' : librep mP d2 ps LA2 LBL).
    { eapply librep_keep_oldA with (pre := @nil ablk3) (F := F) (sp := sp) (m := m) (s := s) (RNG := RNG);
        first [ exact LR_FRAME | exact ACI_DSLC | exact AOK | exact HP | exact ZP' | exact HP'' | exact LR2 | exact ABO2
              | (intros x Hx; right; exact Hx) | (clear - SPL4; lia) ]. }
    assert (FRM' : rw_cells psegs mP sp frame)
      by (apply (FRK' _ _ FRM); [lia| clear - FSZ AAB AB47; lia]).
    assert (PR0' : presFA AI F (winVA F) m0 mP)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PR']).
    assert (PENm' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m mP)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA with (m := m) (m' := mP); eassumption).
    assert (PENr' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG')
      by (eapply penvA_rng_mono; [exact FPLE| exact PENr]).
    assert (LRn : librep mP (zgrantA d p (16 + n)) ps ([(p, A, 16 + n)] ++ LA2) LBL).
    { eapply lib_of_oldA with (d2 := d2); try eassumption.
      all: first [rewrite EH'; exact EH| rewrite ET'; exact ET| rewrite EB'; exact EB| rewrite EA', EA; reflexivity]. }
    split; [| split; [exact BP'| split; [exact BR| split; [exact LOK| exact PR']]]].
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
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| apply mfA_zgrant; exact PCFE| lia| lia]|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI| lia| exact LOK]|].
    split; [exact PWS|].
    split; [exact LR2'| exact ABO2].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the newest new block against the old lists                      *)
  (* ------------------------------------------------------------------ *)
  (** the newest of the arm's blocks is apart from every block of the invariant's old lists (the input buffer, the
      old arena, the library's blocks): the heap's list has no block twice *)
  Lemma new_old_apart27 : forall F RNG st pe Ae ne pre0 LA2 LBL (m : mem) (pS : aptrA) (AS tS : Z),
    AHEAPa (ac_L F) RNG st (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL) m ->
    In (pS, AS, tS) (ac_lb F ++ LA2 ++ LBL) ->
    Ae + ne <= AS \/ AS + tS <= Ae.
  Proof.
    intros F RNG st pe Ae ne pre0 LA2 LBL m pS AS tS HP INS.
    assert (INSg : In (pS, AS, tS) (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL)).
    { apply in_app_or in INS. apply in_or_app. destruct INS as [Xi|Xi]; [left; exact Xi| right].
      apply in_app_or in Xi. apply in_or_app. destruct Xi as [Xi|Xi]; [left; apply in_or_app; right; exact Xi| right; exact Xi]. }
    assert (INBL : In (to_ablock (pS, AS, tS)) (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL))
      by (apply In_LBa_l; exact INSg).
    assert (INEL : In (to_ablock (pe, Ae, ne)) (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL))
      by (apply In_LBa_l; apply in_or_app; right; left; reflexivity).
    assert (NE : to_ablock (pe, Ae, ne) <> to_ablock (pS, AS, tS)).
    { intros E. cbn in E. injection E as <- <- <-.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. cbn [app map] in ND.
      apply NoDup_remove_2 in ND. apply ND. apply in_or_app.
      apply in_app_or in INS. destruct INS as [Xi|Xi]; [left; apply in_map; exact Xi| right].
      apply in_map. apply in_app_or in Xi. apply in_or_app.
      destruct Xi as [Xi|Xi]; [left; apply in_or_app; right; exact Xi| right; exact Xi]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INEL INBL NE) as D.
    cbn in D. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the copy                                                        *)
  (* ------------------------------------------------------------------ *)
  (** __asan_memcpy(e, src, len) at the invariant, from the live block (pS, AS, tS) of the invariant's old lists
      into the payload of the newest of the arm's blocks: the payload holds the bytes after; the older new blocks
      and the client view are kept. (A8_axA.ax8A_mc with the source block a variable.) *)
  Lemma ax27_mc : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pe Ae ne pre0 errv
      {A'} (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Monad.M PStateA A') Q (FR : bvmap 5 word) (fc : bv 32) (src len : Z) (junk bs : list byte)
      (pS : aptrA) (AS tS : Z)
      (ra x3 x4 t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c ((pe, Ae, ne) :: pre0) errv ->
    sp <= ac_sp F - 32 ->
    actx_siteA F -> fpA F RNG -> (4 <= length LA2)%nat ->
    0 < len -> 16 + len <= ne -> length bs = Z.to_nat len ->
    In (pS, AS, tS) (ac_lb F ++ LA2 ++ LBL) -> AS <= src -> src + len <= AS + tS ->
    rdn psegs m (wz src) (Z.to_nat len) = Some bs ->
    rw_cells psegs m (Ae + 16) [CB (Z.to_nat len) junk] ->
    ac_lo F + 8192 <= sp -> ac_sp F - ARM_STACK_A + 4096 <= sp -> sp mod 16 = 0 ->
    (forall (m' : mem) (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c ((pe, Ae, ne) :: pre0) errv ->
       nkeepA pre0 m m' -> presFA AI F (winVA F) m m' ->
       rw_cells psegs m' (Ae + 16) [CB (Z.to_nat len) bs] ->
       implMDA RNG X s Q (MS (mkR ra (wz sp) x3 x4 u0 u1 u2 s0 s1 (wz (Ae + 16)) b1 b2 b3 b4 b5 b6 b7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG X s Q
      (MS (mkR ra (wz sp) x3 x4 t0 t1 t2 s0 s1 (wz (Ae + 16)) (wz src) (wz len) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrA.f___asan_memcpy) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pe Ae ne pre0 errv A' X Q FR fc src len junk bs pS AS tS
           ra x3 x4 t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           AX SP32 AOK FP L4 L0 LN LB INS SR1 SR2 RD JC SPLO SPW SP16 KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    pose proof RTC as RTC'.
    (* the two blocks: the source's and the copy's *)
    assert (INSg : In (pS, AS, tS) (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL)).
    { apply in_app_or in INS. apply in_or_app. destruct INS as [Xi|Xi]; [left; exact Xi| right].
      apply in_app_or in Xi. apply in_or_app. destruct Xi as [Xi|Xi]; [left; apply in_or_app; right; exact Xi| right; exact Xi]. }
    pose proof (blkA_range AI _ _ _ F _ LBL m (pS, AS, tS) HP INSg) as (BK & BS & BT).
    unfold ab3_addr, ab3_size in BK, BS, BT. cbn [fst snd] in BK, BS, BT.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pS) AS tS)
                     (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pS) AS tS)
        with (to_ablock (pS, AS, tS)). apply In_LBa_l. exact INSg. }
    assert (INE : In (pe, Ae, ne) (((pe, Ae, ne) :: pre0) ++ LA2)) by (left; reflexivity).
    assert (INEL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pe) Ae ne)
                     (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pe) Ae ne)
        with (to_ablock (pe, Ae, ne)). apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. exact INE. }
    destruct (pre_blkA AI F RNG s ((pe, Ae, ne) :: pre0) LA2 LBL m (pe, Ae, ne) AOK HP (or_introl eq_refl)) as (EB0 & EBT & EBV).
    unfold ab3_addr, ab3_size in EB0, EBT, EBV. cbn [fst snd] in EB0, EBT, EBV.
    pose proof (blkA_range AI _ _ _ F _ LBL m (pe, Ae, ne) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INE)) as (EK & ES & ET').
    unfold ab3_addr, ab3_size in EK, ES, ET'. cbn [fst snd] in EK, ES, ET'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK, EK.
    (* the two blocks are apart *)
    pose proof (new_old_apart27 F RNG (psa_m s) pe Ae ne pre0 LA2 LBL m pS AS tS HP INS) as DPE.
    (* ==== __asan_memcpy's premises ==== *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pS AS tS src len HP INBL
                ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ pe Ae ne (Ae + 16) len HP INEL
                ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
    assert (MAPQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (Ae + 16) len).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.cells_mapped m (Ae + 16) _ JC ltac:(lia)) as XQ.
      cbn [cells_size csize] in XQ. rewrite Nat.add_0_r, Z2Nat.id in XQ by lia. intros x Hx. apply XQ. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped; [exact STL| lia| lia| lia]).
    assert (SZW : stk_shz0 psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0 in SZ0 |- *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ0]. }
    assert (USP : bv_unsigned (wz sp) = sp) by (change (wz sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
    (* ==== the call ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (AMC RNG ra (wz sp) x3 x4 t0 t1 t2 s0 s1 (wz (Ae + 16)) (wz src) (wz len) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (Ae + 16) src (Z.to_nat len) bs).
      (*           speed (    ): one sentence per premise, in the order of the old dispatch *)
      all: rewrite ?USP, ?Z2Nat.id by lia.
      1: exact RD.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      1: exact MAPQ.
      1: (intros _; split; [exact SHP| split; [exact SHQ| split; [exact AWP| exact AWQ]]]).
      1: exact RTC.
      1: exact MI.
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia).
      1: lia.
      1: exact SZW.
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; exact MAPS).
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia).
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia).
      1: reflexivity.
      1: reflexivity.
      1: reflexivity.
      1: exact FIMG.
      1: (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK;
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
      1: exact RP.
      1: exact RQ.
      1: (intros _; split; [exact WSP| exact WSQ]). }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m4 & -> & AG4 & SZ4 & GR4 & MI4).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    rewrite USP in AG4, SZ4.
    (* ==== what the copy changed: the payload, and the stack window below sp with its shadow ==== *)
    assert (WB4 : forall x : word, ~ (Ae + 16 <= bv_unsigned x < Ae + 16 + len) ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
                      (stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) (bv_unsigned x) ->
                  m4 x = m x).
    { intros x H1 H2. rewrite (AG4 x H2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.wbytes_inside;
        [lia| rewrite LB, Z2Nat.id by lia; lia| rewrite LB, Z2Nat.id by lia; exact H1]. }
    assert (OUTS : forall a, ~ (sp - 4096 <= a < sp) ->
              ~ (shadow_of (sp - 4096) <= a < shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096)) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
                  (stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) a).
    { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]. intros [HH|[HH|[]]]; lia. }
    pose proof SZW as SZWu. pose proof SZ4 as SZ4u.
    unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZWu, SZ4u.
    assert (SHL4 : AddrA.img_hi <= shadow_of (sp - 4096)).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (E4 : forall a, 0 <= a < 2^64 -> ~ (Ae + 16 <= a < Ae + 16 + len) -> ~ (sp - 4096 <= a < sp) ->
              m4 (wa a) = m (wa a)).
    { intros a Ha NQ NS.
      destruct (Z_lt_le_dec a (shadow_of (sp - 4096))) as [L2|L2];
        [| destruct (Z_lt_le_dec a (shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))) as [L3|L3]].
      - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zero_window_eq; [exact SZWu| exact SZ4u| lia| exact SHL4| lia].
      - apply WB4; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia]. }
    assert (NSH : Z.of_nat (nshz (sp - 4096) 4096) <= 513).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SHB4 : shadow_of (ac_lo F + 4096) <= shadow_of (sp - 4096)
                   /\ shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096) <= shadow_of (ac_sp F)
                   /\ SHB - 4096 <= shadow_of (sp - 4096)
                   /\ shadow_of (ac_sp F) <= HIGHMEM_LO).
    { pose proof (nshz_val (sp - 4096) 4096 ltac:(lia) ltac:(lia)) as NV. rewrite NV in *.
      rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO. clear - SPLO SPW SP16 ALO ALS AL AH AB47 AAB FRB FSZ.
      Z.div_mod_to_equations. lia. }
    (* the later lias read the two layout bounds as numbers *)
    unfold SHB, HIGHMEM_LO in SHB4.
    set (W4 := [(Ae + 16, Ae + 16 + len); (sp - 4096, sp);
                (shadow_of (sp - 4096), shadow_of (sp - 4096) + Z.of_nat (nshz (sp - 4096) 4096))]).
    assert (MU4 : munch W4 m m4).
    { intros x Hx. unfold W4 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
      apply WB4; [lia| apply OUTS; lia]. }
    assert (WM4 : wmono psegs m m4) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR4).
    assert (WA : warmA F W4 [(Ae + 16, Ae + 16 + len)]).
    { unfold W4. constructor; [right; right; right; right; right; left; reflexivity|].
      constructor; [left; cbn [fst snd]; lia|]. constructor; [right; left; cbn [fst snd]; lia| constructor]. }
    assert (NI : nb_ivsA ((pe, Ae, ne) :: pre0) [(Ae + 16, Ae + 16 + len)]).
    { intros iv [<-|[]]. exists (pe, Ae, ne). split; [left; reflexivity|]. unfold ab3_addr, ab3_size. cbn. lia. }
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK| exact MU4| exact WM4|]. intros x Hx.
      destruct (Z_lt_le_dec x (sp - 4096)) as [X1|X1]; [| destruct (Z_lt_le_dec x sp) as [X2|X2]].
      - left. unfold W4. cbn [outside]. repeat split; try exact I; lia.
      - right. assert (NN : m4 (wa x) <> None).
        { apply GR4. apply MAPS. rewrite wa_unsigned by lia. lia. }
        destruct (m4 (wa x)) as [b|]; [exists b; reflexivity| contradiction].
      - left. unfold W4. cbn [outside]. repeat split; try exact I; lia. }
    assert (SO4 : stdout_file m4 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU4| exact WM4| |];
        unfold W4; cbn [disjoint_from]; repeat split; lia. }
    assert (SZ04 : stk_shz0 psegs m4 (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in SZ0 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZ0|]. intros i Hi.
      rewrite repeat_length in Hi. unfold Mem.mrd.
      pose proof (nshz_val (ac_sp F - 131072) 131072 ltac:(lia) ltac:(lia)) as NV.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_sp F - 131072) 131072)) by lia.
      rewrite NV in Hi'. rewrite shadow_of_div in *.
      rewrite E4; [reflexivity| | |]; unfold SHB, HIGHMEM_LO in *; clear - Hi' SPLO SPW SP16 ALO ALS AL AH AB47 AAB FRB FSZ EK ET' LN L0;
        Z.div_mod_to_equations; lia. }
    assert (V4 : VAT psegs m4 (V_A F) c).
    { unfold VAT in V |- *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact V|].
      intros a Ha. rewrite vcells_size in Ha.
      destruct VFK as (cf & INF & VSZ).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    INEL (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV. cbn in DV.
      pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      apply E4; unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; lia. }
    assert (SCR4 : scratch_okA m4 d (((pe, Ae, ne) :: pre0) ++ LA2))
      by (eapply scratch_okA_frameN with (W := W4) (S := [(Ae + 16, Ae + 16 + len)]); eassumption).
    destruct (minvo_close_nbA librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF
                F RNG d d2 s m m4 W4 [(Ae + 16, Ae + 16 + len)] c ((pe, Ae, ne) :: pre0) LA2 LBL errv MO0 AOK MU4 WM4 WA NI
                MI4 STK4 SO4 SZ04 SCR4 V4 ltac:(rewrite PWS; exact LR2) ABO2 EH ET EB EA) as [MO4 LR24].
    assert (PR4 : presFA AI F (winVA F) m m4) by (eapply presF_N with (S := [(Ae + 16, Ae + 16 + len)]); eassumption).
    (* ==== the copied bytes ==== *)
    assert (BW4 : bytes_at psegs m4 (Ae + 16) bs).
    { assert (BW : bytes_at psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec.wbytes m (wz (Ae + 16)) bs) (Ae + 16) bs).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK _ (length bs));
          [| lia| rewrite LB, Z2Nat.id by lia; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec.rdn_wbytes_hit.
        change (wz (Ae + 16)) with (Mem.wa (Ae + 16)). rewrite Mem.wa_unsigned by lia. rewrite LB, Z2Nat.id by lia. lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact BW| exact AG4|].
      intros i Hi. rewrite LB in Hi. apply OUTS; lia. }
    assert (BQ4 : rw_cells psegs m4 (Ae + 16) [CB (Z.to_nat len) bs])
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteA.rw_cells_CB_setC; [exact JC| exact LB| exact WM4| exact BW4]).
    (* ==== the older new blocks are kept ==== *)
    assert (NK : nkeepA pre0 m m4).
    { apply (nkeep_munchA pre0 W4 m m4 MU4 WM4). intros b Hb.
      destruct (pre_blkA AI F RNG s ((pe, Ae, ne) :: pre0) LA2 LBL m b AOK HP (or_intror Hb)) as (Bb0 & BbT & _).
      assert (NEb : to_ablock b <> to_ablock (pe, Ae, ne)).
      { intros E.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
        unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
        cbn [app map] in ND. inversion ND as [|y l NI' _]; subst.
        apply NI'. rewrite <- E. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hb. }
      assert (INb : In (to_ablock b) (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL)).
      { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. right. apply in_or_app. left. exact Hb. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INEL NEb) as Db.
      assert (HbL : In b (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI _ _ _ F _ LBL m b HP HbL) as (R1 & R2 & R3).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in *. cbn in Db, R1, R2, R3, Bb0, BbT |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      split; [lia|]. split; [lia|]. unfold W4. cbn [disjoint_from]. repeat split; try exact I; lia. }
    (* ==== the invariant at m4 ==== *)
    eapply KC; [| exact NK| exact PR4| exact BQ4].
    split; [exact MO4|].
    split. { eapply rw_cells_transport; [exact FRM| exact MU4| exact WM4|]. unfold W4. cbn [disjoint_from].
             repeat split; try exact I; lia. }
    split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PR4]. }
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
    split; [rewrite <- PWS; exact LR24| exact ABO2].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the fill                                                        *)
  (* ------------------------------------------------------------------ *)
  (** bytes of the newest new block's payload and V's rng word written in one step (dsl_fill's loop): the model's
      rng becomes x (a cursor step) *)
  Lemma ax27_fill : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) c pe Ae ne pre0 errv
      (NC x : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c ((pe, Ae, ne) :: pre0) errv ->
    actx_siteA F -> (4 <= length LA2)%nat -> 0 <= K -> 0 <= NC -> 16 + NC <= ne ->
    munch [(Ae + 16, Ae + 16 + NC); (V_A F + 168, V_A F + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    VAT psegs m' (V_A F) (set_rng c x) -> 0 <= x < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep d (sd_rng d x) ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K (sd_rng d x) s m' (set_rng c x) ((pe, Ae, ne) :: pre0) errv.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pe Ae ne pre0 errv NC x
           AX AOK L4 K0 NC0 NCN MU WM MI' V' XR PRS.
    assert (MIm : mem_inv psegs m)
      by (destruct AX as (MOa & _);
          destruct MOa as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIa & _); exact MIa).
    (* the memory in between: the payload written, V's rng word as before *)
    destruct (A27_zsiteA.mix_split27 [(Ae + 16, Ae + 16 + NC)] m m' (V_A F + 168) (V_A F + 176) MU WM MIm MI')
      as (MU1 & WM1 & MI1 & MU2 & WM2 & _).
    set (mI := A27_zsiteA.mix27 (V_A F + 168) (V_A F + 176) m m') in *.
    assert (AXI : AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s mI c ((pe, Ae, ne) :: pre0) errv).
    { eapply (ax8A_wr librep hp AI glob_shzA) with (b := (pe, Ae, ne)) (x := Ae + 16) (n := NC);
        first [ exact LR_FRAME | exact LR_VM | exact LR_ARENA | exact GS_FRAME | exact ACI_FILE | exact ACI_BUF
              | exact AX | exact AOK | exact L4 | exact MU1 | exact WM1 | exact MI1 | exact NC0
              | (left; reflexivity) | (unfold ab3_addr, ab3_size; cbn [fst snd]; lia) ]. }
    clear AX MU WM MIm MU1 WM1.
    (* V's rng word: A8_axA.ax8A_u8_close's walk at the window + 168 *)
    pose proof AXI as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (((pe, Ae, ne) :: pre0) ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (rel_rng27 hp (ac_pay F) (ac_cfg F) d c x REL) as REL1.
    pose proof (wf_rng27 d x WF XR) as WF1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PRS PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PRS PCFE) as MF1.
    assert (KT : d_t (sd_rng d x) = d_t d) by reflexivity.
    set (c1 := set_rng c x) in *.
    set (d1 := sd_rng d x) in *.
    set (W0 := [(V_A F + 168, V_A F + 176)]) in MU2.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (((pe, Ae, ne) :: pre0) ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA ((pe, Ae, ne) :: pre0) []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU2| exact WM2|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU2| exact WM2|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU2| exact WM2| |];
        subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU2|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *. clear - RV ALO ALS AL AH AB47 AAB VT. Z.div_mod_to_equations.
      repeat split; lia. }
    assert (SCR' : scratch_okA m' d1 (((pe, Ae, ne) :: pre0) ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU2| exact WM2| | | | |]; try (subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (((pe, Ae, ne) :: pre0) ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (((pe, Ae, ne) :: pre0) ++ LA2) LBL mI b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG d1 s m' c1 (((pe, Ae, ne) :: pre0) ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := mI) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|].
             eapply presF_armA; eassumption. }
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
    split; [exact DI1|]. split; [exact PWS|].
    split; [| exact ABO2].
    eapply librep_frameN with (W := W0) (S := []) (pre := (pe, Ae, ne) :: pre0); try eassumption.
  Qed.
End Ax27.

(*                      (                     ;             ): D17b/DUA/Tr2/Sp/A_inlrdA.v, the r2 ASan library module of
   the inline readers' closes (rd_close, u8_close, flag_close, u16_close, ...: the proofs of A_inlrdS's statements).
   Base:         D17b/DUA/Sp/A_inlrdA.v (md5                                 , replay 0) by           's              
   +               Every name and statement kept. Hand changes: (1) the 11-15 import of D17b/DU/Sp H_flag (no r2 module)
   becomes         's D17b/DUA/Tr2/Sp/H_flagP at its place in the order (as             's A_inlrdS,    );
   (2) Hypothesis ACI_BUFH: the 11-15 stdout-buffer top becomes (AddrA.d_stdin__buf + 0x20) (          's hand row
         , as               's A_csiteA); (3) Hypothesis ACI_RSEG: the relabel result (AddrA.f__ZN6__asan9Allocator12
   ReInitializeERKNS_16AllocatorOptionsE + 0x170) becomes (AddrA.seg1_lo + 0x1000) (          's hand row e9 HANDROWS2,
   as A_csiteA and A_ksiteA). The ACI_* hypotheses are therefore word for word A_csiteA's. The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit): THE INLINE READERS' CLOSES, A      
   DRAFT r2 (r0 held the general close alone and built; r1b added the instances 2 to 6 and the bridge 9, 10 of the
   statements r2 and built; r2 adds statements 7 and 8, the flag in two halves). The statements of
   Orig/DUA/Sp/A_inlrdS are not frozen yet: this text proves them as they stand there
   and changes none). [rd_close]: the general close, by the body of A8_axA.ax8A_u8_close with the model step's
   facts as premises, the munch list general ([rd_piecesA]) and the client window a parameter. Then its instances. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: H_flag's home, at its place in the order (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_bounded H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA A_csiteS A_csiteA ArmReadA ArmKit25A ArmKitM1A ArmKitM2A A_sitesA A_ksiteA ShadowKitA RelroLawsA A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

(** a reader's pieces lie in V: they are a footprint as it was (A_minvA.warmA), with no scratch piece *)
Lemma rd_pieces_warmA : forall F W, rd_piecesA F W -> warmA F W [].
Proof.
  intros F W RP. induction RP as [|[l h] W' Hiv RP' IH]; [apply warmA_nil|].
  cbn [fst snd] in Hiv. apply warmA_cons_V; [unfold A_V_SIZE; lia| unfold A_V_SIZE; lia| exact IH].
Qed.

(** a range apart from V is apart from a reader's pieces *)
Lemma rd_pieces_disjoint : forall F W a n, rd_piecesA F W ->
  (a + n <= V_A F \/ V_A F + A_V_SIZE <= a) -> disjoint_from W a n.
Proof.
  intros F W a n RP H. induction RP as [|[lo hi] W' Hiv RP' IH]; cbn [disjoint_from]; [exact I|].
  split; [cbn [fst snd] in Hiv; unfold A_V_SIZE in H; lia| exact IH].
Qed.

Section AInlRdA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (* A8_axA's Section hypotheses that the close reads (the same words) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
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

  (** a client kept outside a window is kept outside a larger window *)
  Lemma presFA_win_mono : forall F (w1 w2 : Z -> Prop) m m', (forall a, w1 a -> w2 a) ->
    presFA AI F w1 m m' -> presFA AI F w2 m m'.
  Proof.
    intros F w1 w2 m m' SUB P a Ha HC. apply (P a Ha). unfold aclientA in HC |- *.
    destruct HC as [[H1 H2]|[HB|[(b & Hb & Hr & NV)|[HI|(a' & Ha' & NW & E)]]]].
    - left. split; [exact H1| intros X; exact (H2 (SUB _ X))].
    - right. left. exact HB.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr| intros X; exact (NV (SUB _ X))].
    - right. right. right. left. exact HI.
    - right. right. right. right. exists a'. split; [exact Ha'|]. split; [intros X; exact (NW (SUB _ X))| exact E].
  Qed.

  (** STATEMENT 1 of A_inlrdS, THE GENERAL CLOSE *)
  Lemma rd_close : rd_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold rd_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d d1 s m m' c c1 pre errv W
           WIN AX AOK K0 REL1 WF1 K1 MF1 DI1 EAR EHV EPW V' MI' MU WM RP.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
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
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    pose proof (rd_pieces_warmA F W RP) as WA.
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|].
      apply (rd_pieces_disjoint F W _ _ RP). unfold VSIZE, A_V_SIZE in *. lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|].
      apply (rd_pieces_disjoint F W _ _ RP). unfold VSIZE, A_V_SIZE in *. lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        apply (rd_pieces_disjoint F W _ _ RP); unfold VSIZE, A_V_SIZE in *; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      apply (rd_pieces_disjoint F W _ _ RP).
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *. clear - RV ALO ALS AL AH AB47 AAB VT. Z.div_mod_to_equations.
      lia. }
    assert (SCR' : scratch_okA m' d1 (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU| exact WM| | | | |];
        try (apply (rd_pieces_disjoint F W _ _ RP); unfold VSIZE, A_V_SIZE in *; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb') as (R1 & R2 & R3).
      apply (rd_pieces_disjoint F W _ _ RP). lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG d1 s m' c1 (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m) (W := W) (S := []) (c := c);
        try eassumption; try reflexivity. }
    assert (PV : presFA AI F win m m').
    { apply (presFA_win_mono F (winVA F) win m m' WIN). eapply presF_armA; eassumption. }
    split.
    - split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PV]. }
      split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
      split; [rewrite KA; exact EA|].
      split; [replace K with (K + 0) by lia;
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_trans; [exact MF| exact MF1| lia| lia]|].
      split; [exact DI1|]. split; [rewrite EPW; exact PWS|].
      split.
      { eapply librep_frameN with (W := W) (S := []) (pre := pre); try eassumption. }
      exact ABO2.
    - split; [| exact PV].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.nkeep_rdA; [exact AOK| exact HP| exact MU| exact WM|].
      unfold rd_piecesA in RP. eapply Forall_impl; [| exact RP]. intros [l h] X. cbn [fst snd] in X |- *.
      left. unfold A_V_SIZE. lia.
  Qed.

  (* ===================================================================== *)
  (** ** r1: the instances (statements 2 to 6) and the bridge (9, 10)      *)
  (* ===================================================================== *)
  (** what each instance takes out of the invariant: the VM relation, the model's well-formedness, dinv, and the
      cursor inside the frame *)
  Lemma ax_model_facts : forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m : mem)
      (c : vmc) pre errv,
    axWA librep hp AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ dinv d /\ d_pc d <= d_fe d.
  Proof.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv AX.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & _ & DI & _).
    destruct MO as (_ & REL & WF & _).
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    split; [exact REL|]. split; [exact WF|]. split; [exact DI| exact PCFE].
  Qed.

  (** STATEMENT 3 of A_inlrdS: one inlined program byte *)
  Lemma u8_close : u8_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold u8_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UVAL & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.u8D_prstep d) as PS1.
    split; [exact UVAL|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_prstep d _ PS1 PCFE).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI).
  Qed.

  (** STATEMENT 2: the inlined dsl_flag with nothing between its refill and its take *)
  Lemma flag_close : flag_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold flag_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (FVAL & REL1 & WF1 & K1).
    split; [exact FVAL|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_flagD d PCFE).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flagD_dinv d DI).
  Qed.

  (** STATEMENT 4: the inlined 16-bit read *)
  Lemma u16_close : u16_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold u16_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.u16_sim hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UVAL & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.u16D_prstep d) as PS1.
    split; [exact UVAL|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_prstep d _ PS1 PCFE).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI).
  Qed.

  (** STATEMENT 5: the inlined bounded length *)
  Lemma bounded_close : bounded_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold bounded_close_stmt.
    intros win cap F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.bounded_sim hp (ac_pay F) (ac_cfg F) cap d c REL WF)
      as (UVAL & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.boundedD_prstep cap d) as PS1.
    split; [exact UVAL|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_prstep d _ PS1 PCFE).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI).
  Qed.

  (** STATEMENT 6: the inlined 32-bit read *)
  Lemma u32_close : u32_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold u32_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.u32_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UVAL & REL1 & WF1 & K1 & PS1 & _).
    split; [exact UVAL|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.mfA_prstep d _ PS1 PCFE).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI).
  Qed.

  (** the kept-since fact is reflexive *)
  Lemma presFA_reflA : forall F (w : Z -> Prop) m, presFA AI F w m m.
  Proof. intros F w m a Ha HC. split; [reflexivity| intros X; exact X]. Qed.

  (** STATEMENT 9: re-base at the present memory *)
  Lemma ax_rebase : ax_rebase_stmt librep hp AI glob_shzA.
  Proof.
    unfold ax_rebase_stmt. intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv AX.
    destruct AX as (MO & FRM & FSZ & SPL4 & PR0 & REST).
    split; [exact MO|]. split; [exact FRM|]. split; [exact FSZ|]. split; [exact SPL4|].
    split; [apply presFA_reflA| exact REST].
  Qed.

  (** STATEMENT 10: back to the arm's window and base *)
  Lemma ax_back : ax_back_stmt librep hp AI glob_shzA.
  Proof.
    unfold ax_back_stmt. intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv WIN P0 AX.
    destruct AX as (MO & FRM & FSZ & SPL4 & PR & REST).
    split; [exact MO|]. split; [exact FRM|]. split; [exact FSZ|]. split; [exact SPL4|].
    split; [| exact REST].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA;
      [exact P0| exact (presFA_win_mono F (winVA F) win m m' WIN PR)].
  Qed.

  (* ===================================================================== *)
  (** ** r2: the flag in two halves (statements 7 and 8)                   *)
  (* ===================================================================== *)
  (** the model's refill alone: what the general close asks of it (ArmKit25A.flag_sim's first branch, up to the
      refill; its mf and dinv as flagD_mf / flagD_dinv's first branches) *)
  Lemma flag_fill_model : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> dinv d ->
    vm_rel hp PAY CFG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d)
      (flag_fill_vmc c (to_bytes (d_prog d)))
    /\ vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA d
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf 0 d
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d)
    /\ dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill d).
  Proof.
    intros PAY CFG d c REL WF DI.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as (_ & LE & _).
    pose proof (vw_prog _ WF) as FB.
    (* r3: flag_fill_vmc is A_inlrdV's (      's form): the record is [c] itself when the reservoir holds bits *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.flag_refill, flag_fill_vmc.
    rewrite ENB.
    destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
    - (* the reservoir is empty: one program byte *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.u8D_prstep d) as PS.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA d) as [b d1] eqn:EU.
      cbn [fst snd] in A1, R1, W1, K1, PS.
      pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
      rewrite <- A1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_mf _ _ PS LE) as M.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.prstep_dinv _ _ PS LE DI) as D1.
      split; [| split; [| split; [| split]]].
      + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst.
        repeat split; try assumption; try reflexivity; try lia.
      + destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      + destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst;
          repeat split; reflexivity.
      + destruct M. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
      + destruct D1 as [DW DL DA DH DB DJ]. destruct DW. destruct d1; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    - (* the reservoir holds bits: nothing moves, and the record is [c] *)
      split; [exact REL|]. split; [exact WF|].
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.dkeepA_refl|].
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf_refl; lia| exact DI].
  Qed.

  (** the model's take alone, from a reservoir that holds a bit (flag_sim's second branch) *)
  Lemma flag_take_model : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> dinv d -> 0 < d_nbits d ->
    Z.b2z (fst (flag_takeD d)) = Z.land (mv_bits c) 1
    /\ vm_rel hp PAY CFG (snd (flag_takeD d)) (flag_take_vmc c)
    /\ vm_wf (snd (flag_takeD d))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA d (snd (flag_takeD d))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf 0 d (snd (flag_takeD d))
    /\ dinv (snd (flag_takeD d)).
  Proof.
    intros PAY CFG d c REL WF DI NB.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as (_ & LE & _).
    unfold flag_takeD, flag_take_vmc. rewrite ENB, EB. cbn [fst snd].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.land1_b2z_odd; lia|].
    split.
    { pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst.
      repeat split; try assumption; try reflexivity; try lia. }
    split.
    { destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
      split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
    split; [destruct d; cbn; repeat split; reflexivity|].
    split.
    { destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. }
    destruct DI as [DW DL DA DH DB DJ]. destruct DW. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  Qed.

  (** the refill's record keeps the fields the close compares (r3: the record is an [if], so they are a lemma) *)
  Lemma flag_fill_vmc_keeps : forall (c : vmc) (P : list byte),
    mv_arena (flag_fill_vmc c P) = mv_arena c /\ mv_h (flag_fill_vmc c P) = mv_h c
    /\ pws (flag_fill_vmc c P) = pws c.
  Proof. intros c P. unfold flag_fill_vmc. destruct (mv_nbits c =? 0); repeat split; reflexivity. Qed.

  (** STATEMENT 7: the refill alone *)
  Lemma flag_fill_close : flag_fill_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold flag_fill_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    destruct (flag_fill_model (ac_pay F) (ac_cfg F) d c REL WF DI) as (REL1 & WF1 & K1 & M1 & DI1).
    destruct (flag_fill_vmc_keeps c (to_bytes (d_prog d))) as (EAR & EHV & EPW).
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    destruct M1. constructor; assumption.
  Qed.

  (** STATEMENT 8: the take alone *)
  Lemma flag_take_close : flag_take_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold flag_take_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK K0 NB V' MI' MU WM RP.
    destruct (ax_model_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX) as (REL & WF & DI & PCFE).
    destruct (flag_take_model (ac_pay F) (ac_cfg F) d c REL WF DI NB) as (FV & REL1 & WF1 & K1 & M1 & DI1).
    split; [exact FV|].
    pose proof rd_close as RC. unfold rd_close_stmt in RC.
    eapply (RC win F RNG m0 d0 d2 LA2 LBL ps sp frame K d _ s m m' c _ pre errv W);
      try eassumption; try reflexivity.
    destruct M1. constructor; assumption.
  Qed.
End AInlRdA.

(* ===================================================================== *)
(** r4 (ADDED,                  ; nothing above this line changed): the entry into the phase invariant, and two
    model facts of the inlined readers (out of arm 1's head, where they stood as local lemmas) *)
(* ===================================================================== *)
Section AInlRdI.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** THE ENTRY INTO THE PHASE INVARIANT OF AN INLINED ARM (A_inlrdS.axLA: the contract's window), with no new block
      and K = 0, from the contract's premises at the arm's entry: sp := ac_s1 F, the frame := the contract's cells.
      The statement is seat G's A2_segT8.a2_axL_introA, word for word (            's word of             the kit
      takes it); the patched tops and arm 1's top built these thirteen conjuncts inline *)
  Lemma axL_introA : forall (F : actxA) (RNG : footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> dinv d ->
    axLA librep hp AI glob_shzA F RNG m d d LA LBL (pws c) (ac_s1 F)
      (aframe_cells (ac_fr F) T X hv sn st h2 fsv) 0 d s m c [] errv.
  Proof.
    intros F RNG d s m c LA LBL errv T X hv sn st h2 fsv AOK ESP MO FSV AF DI.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    pose proof AOK as (A32 & ALO & ALS & _).
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (FSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    unfold A_TRF_SIZE in ESP. unfold ARM_STACK_A in ALS.
    unfold axLA, axWA.
    split; [exact MO|].
    split; [exact AF|].
    split; [rewrite FSZ; lia|].
    split; [lia|].
    split; [intros a Ha HC; split; [reflexivity| auto]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply A_ksiteA.mfA_refl; exact PCFE|].
    split; [exact DI|]. split; [reflexivity|].
    split; [exact LR| eapply arena_chain_blocks_ofA; exact CH].
  Qed.

  (** after the refill the reservoir holds a bit *)
  Lemma flag_refill_nbitsA : forall d : DS, 0 <= d_nbits d -> 0 < d_nbits (ArmKit25A.flag_refill d).
  Proof.
    intros d NB. unfold ArmKit25A.flag_refill, A_hsiteS.u8DA.
    destruct (Z.eqb_spec (d_nbits d) 0) as [E|NE]; [| lia].
    destruct (d_fe d <=? d_pc d); destruct d; cbn; lia.
  Qed.

  (** a program byte read keeps the program *)
  Lemma u8DA_progA : forall d : DS, d_prog (snd (A_hsiteS.u8DA d)) = d_prog d.
  Proof.
    intros d. unfold A_hsiteS.u8DA.
    destruct (d_fe d <=? d_pc d); [reflexivity| destruct d; reflexivity].
  Qed.
End AInlRdI.

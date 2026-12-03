(*                     (                  ;           's C2 site-instance bundle,       ): r2 port of         D17b/DUA/Sp/A_hgsiteA.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: the two ASan layout literals of VBAND written as ShadowA.SHB - 4096 and LayoutA.HIGHMEM_LO (unfolded right after); statements and proofs as 11-15. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the proof over A_hgetS's new premise (one name more in the intros). A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(*         (         ,           ): the proof of A_hgetS.hget_siteA_stmt (r2) at the library representation
   LibRepA.librepA, the instance the arms run at (A27_mutA's HGET). It is the hget part of pc-inflate's A_wisiteA:
   - the model: the one dsl_hget, by ArmKitM1A.hget_sim (A_hsiteA.implMDA_run with ArmKitM1A.dsl_hget_runA);
   - the machine: A_hgetA.dsl_hget_specA at the arm's sp, the out slot sp + |flo| in the arm's frame (A_wisiteA's hit
     case with the slot, the slot written by dsl_hget itself);
   - the close: A_minvA.minvc_close_armA over dsl_hget's frame, V's pc word and the slot, for a hit and a miss alike;
   - a hit's payload is a library object for every live kind (LibRepA.ll_kindsA), so pv > 0 (ll_hp_nzA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA A_hgetA A_ksiteA ArmKitM1A ArmReadA ShadowKitA A_hgetS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

(** one dsl_u8 read moves only the program counter: mfA 1 (A_wisiteA's mfA_u8A) *)
Lemma mfA_u8H : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section HgsiteA.
  Context {rc : runConstT}.
  (** the library representation, any with the laws (                       arm 27 needs HGET at a fixed header map,
      LibRepA.librepAH HA; librepA is one instance) *)
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  #[local] Abbreviation LIB := librep.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Theorem hget_siteA : A_hgetS.hget_siteA_stmt LIB hp AI glob_shzA.
  Proof.
    unfold A_hgetS.hget_siteA_stmt.
    intros F RNG d s m c LA LBL errv kind sp flo fhi hv0
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI PLP KR FRM FSZ SPT SP16 SPLO FL8 RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold A_hgetS.HG_STACK_A in SPLO. unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* the stack below the arm's frame *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    (* ==== the model: the one dsl_hget ==== *)
    apply (A_hsiteA.implMDA_run RNG (DslPrimD.dsl_hget Lz kind) (ArmKitM1A.hgetDA kind));
      [intros s0; apply ArmKitM1A.dsl_hget_runA|].
    pose proof (ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) kind d c REL WF) as HG.
    destruct (ArmKitM1A.hgetDA kind d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    unfold VSIZE in *.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    (* the out slot in the arm's frame *)
    set (k0 := Z.of_nat (cells_size flo)) in *.
    assert (K0R : 0 <= k0) by (unfold k0; lia).
    assert (FSZ' : sp + k0 + 8 <= ac_sp F).
    { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
    pose proof FRM as FRS. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS.
    destruct FRS as (FLO & FHI). fold k0 in FHI.
    change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHI.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHI. destruct FHI as (HV & FHR).
    cbn [cells_size csize Nat.add] in FHR.
    assert (SZOA : shz0 psegs m (sp + k0) 8).
    { unfold stk_shz0 in SZ0.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072); try lia.
      exact SZ0. }
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + k0)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, kind, sp + |flo|) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_specA RNG sp (V_A F) (sp + k0) hv0 c
                (to_bytes (d_prog d)) kind (ac_lo F) m FR fc).
      all: first [ exact V | exact PB | exact MI | exact PRE | exact HV | exact SHB0 | exact SZP0 | exact SZOA
                 | (unfold VSIZE; exact SZV0) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact STL | exact RPG | exact RPS | exact RSS | idtac ].
      all: first [ lia | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia)
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl|].
    unfold A_hgetS.hgA_postA.
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply mfA_u8H; exact PCFE).
    (* memory: dsl_hget's frame, V's pc word, the slot *)
    set (W := [(sp - 16, sp); (V_A F + 16, V_A F + 24); (sp + k0, sp + k0 + 8)]).
    assert (MU02 : munch W m m2) by (eapply munch_weaken; [| exact MU2]; unfold sub_fp, W; cbn [outside]; intros; lia).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= SHB - 4096 \/ HIGHMEM_LO <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, SHB, HIGHMEM_LO in *. lia. }
    unfold SHB, HIGHMEM_LO in VBAND.
    (* the arm stack's zero shadow rides through the three writes *)
    assert (SZ02 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU02|].
      rewrite repeat_length. unfold W. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold W, ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* the arm's frame at m2, the slot as dsl_hget left it *)
    set (hv' := H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) kind) hv0) in *.
    assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv' :: fhi)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
      - eapply rw_cells_transport; [exact FLO| exact MU02| exact WM2|]. unfold W. cbn [disjoint_from]. fold k0.
        unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; lia.
      - fold k0. change (C8 hv' :: fhi) with ([C8 hv'] ++ fhi).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [exact NC2|].
        cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHR| exact MU02| exact WM2|].
        unfold W. cbn [disjoint_from]. unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split; lia. }
    assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) sp _ ST2 FRM2 ltac:(lia)) as X.
      replace (sp + Z.of_nat (cells_size (flo ++ C8 hv' :: fhi))) with (ac_sp F) in X; [exact X|].
      rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
    assert (WA : warmA F W []).
    { unfold W. apply warmA_cons_stk; [lia| lia|]. constructor.
      - right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
      - apply warmA_cons_stk; [lia| lia| apply warmA_nil]. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
    exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)),
      (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) kind)), hv'.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
        [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
        | exact MO0| exact AOK| exact MU02| exact WM2| exact WA| exact SI| exact MI2| exact STA2| | reflexivity
        | exact SZ02| | exact V2 | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl
        | exact KPg| exact KCf| exact KSc| exact KAn].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM2| |];
          unfold W; cbn [disjoint_from]; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCR| exact KT| exact MU02| exact WM2| | | | | exact LAD];
          unfold W; cbn [disjoint_from]; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    split; [exact FRM2|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
            first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM2 | exact WA
                  | exact SI ]|].
    split; [exact DI1|]. split; [exact MF1|].
    split; [exact KH|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact KAr|].
    (* the result *)
    destruct g as [[slot e]|].
    - (* a hit: the slot's entry, of the asked kind, a library object *)
      destruct HG as (Ee & SLT & HK & p & HRES & HPP & PVR & PW).
      unfold hv'. rewrite HRES. cbn [H_hget.hget_p H_hget.hget_n].
      pose proof (vw_h_len _ WF) as HL16.
      assert (INE : In e (d_h d)) by (rewrite Ee, nthN_nth; apply nth_In; lia).
      destruct (ll_kindsA _ _ LAWS m d (pws c) LA LBL e LR INE) as (KD & KI & _ & _ & KW & KZ).
      assert (SOME : exists o, h_p e = Some o).
      { assert (KC : h_kind e = K_RAW \/ h_kind e = K_ZBUF \/ h_kind e = K_DEF \/ h_kind e = K_INF)
          by (rewrite HK; unfold K_RAW, K_ZBUF, K_DEF, K_INF; lia).
        destruct KC as [X|[X|[X|X]]].
        - destruct (proj1 KW X) as (bs & EO). exists (ZO_raw bs). exact EO.
        - destruct (proj1 KZ X) as (bs & EO). exists (ZO_zbuf bs). exact EO.
        - destruct (proj1 KD X) as (z & ds & EO). exists (ZO_def z ds). exact EO.
        - destruct (proj1 KI X) as (z & st & EO). exists (ZO_inf z st). exact EO. }
      destruct SOME as (o & EO). rewrite EO in HPP.
      pose proof (ll_hp_nzA _ _ LAWS _ _ HPP) as PV0.
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & HNR). cbn beta in HNR.
      split; [lia|]. split; [exact SLT|]. split; [rewrite KH; symmetry; exact Ee|]. split; [exact HK|].
      split.
      { rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). }
      split; [lia| reflexivity].
    - (* a miss: a0 = 0, the slot as it was *)
      unfold hv'. rewrite HG. cbn [H_hget.hget_p H_hget.hget_n]. split; reflexivity.
  Qed.
End HgsiteA.

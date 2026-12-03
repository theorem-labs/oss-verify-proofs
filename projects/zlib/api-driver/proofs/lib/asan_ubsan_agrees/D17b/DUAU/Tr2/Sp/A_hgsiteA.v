(* ed.2 (                    , SUPERSEDES          before its placement;            's YES       , message         ): proves
   the ADDITIVE sibling statement Sp/A_hgetS2.hget_siteA_stmt2 (hget_siteA2: hgA_postA2 keeps OA's shadow byte, which lies
   outside dsl_hget's munch, by MU2 / WM2 and ASpKit.shadow_band) and ed.1's hget_siteA from it
   (A_hgetS2.hget_siteA_stmt2_to_stmt). Everything else is ed.1, unchanged. *)
(*                      (                       ;            's offer       , message         ;         R3,    ,    ,     ):
                               , the AU dsl_hget SITE THEOREM:                            (this seat's placed r2
   statement,             APPROVED       ) PROVED over AU's placed                            (         ). Port of the ASan
   r2 D17b/DUA/Tr2/Sp/A_hgsiteA.v (        , 286 lines, 0 replay lines, no walk step: it cites the walk lemma): RELABEL + AU
   FRAME RE-FIT OF THE PROOF (STATEMENT UNCHANGED;             YES       ). Renamed DUA -> DUAU, and the proof FITTED to the
   r2 AU statement where the two differ (each change forced by it):
   - THE OUT CELL: the ASan statement's out slot is in the caller's frame cells below ac_sp F (flo ++ C8 hv0 :: fhi); the
     AU statement's is OA = ac_s1 F + A_SCR4, a scratch word ABOVE ac_sp F (the call sp is ac_sp F). So the frame-cell split
     and release go, the out cell is the post's own rw_cells OA, and the close changes:
   - THE CLOSE: dsl_hget's memory change [(V+16, V+24); (OA, OA+8); (sp-64, sp)] is split through a hybrid memory
     (A_okitA.munch_hybA): the OA word first, by          's A_hnslotA.minvo_hnA / presFA_hnA (a word store above sp
     keeps MemInvAo and presFA over winVA \/ the word); then dsl_hget's frame and V's pc word by A_minvA.minvc_close_armA /
     presF_armA, as the ASan proof (inside warmA). presFA_trans is ASpPres's; aclientA_anti / presFA_widen are     local
     copies of Pf/AU_A21_libF's (         ), same names.
   - the footprint relation is AFpZone.fpk (fpk_refl), for ASan's fp_le_refl.
   Everything else (the model by ArmKitM1A.hget_sim, the call's premises, the hit / miss result by LibRepA.ll_kindsA /
   ll_hp_nzA) is the ASan text, renamed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA A_hgetA A_hgetAW A_ksiteA ArmKitM1A ArmReadA ShadowKitA A_hgetS
  A_hnslotA A_okitA ASpPres ASpKit A_hgetS2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

(** one dsl_u8 read moves only the program counter: mfA 1 (the ASan text's mfA_u8H, renamed) *)
Lemma mfA_u8H : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Section HgsiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  #[local] Abbreviation LIB := librep.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the library's laws (LibRepAP.LIB_LAWS_A_ok proves them at librepA from the representation laws) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the image ranges and globals' shadow *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (**     local copies of Pf/AU_A21_libF.aclientA_anti / presFA_widen (         ), same names *)
  Local Lemma aclientA_anti : forall F (W W' : Z -> Prop) a, (forall x, W x -> W' x) -> aclientA AI F W' a -> aclientA AI F W a.
  Proof.
    intros F W W' a HW C. unfold aclientA in *.
    destruct C as [(C1 & C2)|[C|[(b & Hb & C1 & C2)|[C|(a' & C1 & C2 & C3)]]]].
    - left. split; [exact C1| intro X; apply C2, HW, X].
    - right; left. exact C.
    - right; right; left. exists b. split; [exact Hb| split; [exact C1| intro X; apply C2, HW, X]].
    - right; right; right; left. exact C.
    - right; right; right; right. exists a'. split; [exact C1| split; [intro X; apply C2, HW, X| exact C3]].
  Qed.
  Local Lemma presFA_widen : forall F (W W' : Z -> Prop) m m', (forall x, W x -> W' x) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof. intros F W W' m m' HW P a Ha C. apply P; [exact Ha|]. exact (aclientA_anti F W W' a HW C). Qed.

  Theorem hget_siteA2 : A_hgetS2.hget_siteA_stmt2 LIB hp AI glob_shzA.
  Proof.
    unfold A_hgetS2.hget_siteA_stmt2.
    intros F RNG d s m c LA LBL errv kind OA hv0
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI PLP KR S1SP EOA C0 SZOA OATOP OAAB SZS SWS RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    unfold ARM_STACK_A in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in EOA.
    (* ==== the model: the one dsl_hget ==== *)
    apply (A_hsiteA.implMDA_run RNG (DslPrimD.dsl_hget Lz kind) (ArmKitM1A.hgetDA kind));
      [intros s0; apply ArmKitM1A.dsl_hget_runA|].
    pose proof (ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) kind d c REL WF) as HG.
    destruct (ArmKitM1A.hgetDA kind d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (proj2 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c)
                     (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0)))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    unfold VSIZE in *.
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the out word's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OA) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, kind, OA) at sp = ac_sp F (A_hgetAW.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetAW.dsl_hget_specA RNG (ac_sp F) (V_A F) OA hv0 c
                (to_bytes (d_prog d)) kind (ac_lo F) m FR fc).
      all: first [ exact V | exact PB | exact MI | exact PRE | exact C0 | exact STK | exact SHB0 | exact SZP0 | exact SZOA
                 | (unfold VSIZE; exact SZV0) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact RPG | exact RPS | exact RSS | idtac ].
      all: first [ lia | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia)
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
    unfold A_hgetS2.hgA_postA2.
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply mfA_u8H; exact PCFE).
    (* ==== the close: the out word first (A_hnslotA), then dsl_hget's frame and V's pc word (minvc_close_armA) ==== *)
    set (W1 := [(V_A F + 16, V_A F + 24); (ac_sp F - 64, ac_sp F)]).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.munch_hybA
                [(V_A F + 16, V_A F + 24); (OA, OA + 8); (ac_sp F - 64, ac_sp F)] W1 [(OA, OA + 8)] m m2 MU2 WM2 MI MI2)
      as (mi & MUa & WMa & MIa & MUb & WMb & EQa).
    { intros x H1 H2. unfold W1 in H1. cbn [outside] in *. tauto. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA LIB hp AI glob_shzA (ll_frameA _ _ LAWS) GS_FRAME
                  F RNG d s m mi c LA LBL errv OA AOK MO0 MUa WMa MIa ltac:(lia) OAAB) as MOa.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNG s LA LBL m m mi OA AOK HP MUa WMa
                  ltac:(lia) ltac:(lia)) as PRa.
    pose proof MOa as (_ & _ & _ & _ & SCRa & HPa & _ & _ & SOa & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ0a & _).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= SHB - 4096 \/ HIGHMEM_LO <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, SHB, HIGHMEM_LO in *. lia. }
    unfold SHB, HIGHMEM_LO in VBAND.
    (* the arm stack's zero shadow rides through the frame and pc writes *)
    assert (SZ02 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0a| exact MUb|].
      rewrite repeat_length. unfold W1. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from W1 (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold W1, ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    set (hv' := H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) kind) hv0) in *.
    assert (WA : warmA F W1 []).
    { unfold W1. constructor.
      - right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
      - apply warmA_cons_stk; [lia| lia| apply warmA_nil]. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
    exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)),
      (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) kind)), hv'.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
        [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
        | exact MOa| exact AOK| exact MUb| exact WMb| exact WA| exact SI| exact MI2| exact ST2| | reflexivity
        | exact SZ02| | exact V2 | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl
        | exact KPg| exact KCf| exact KSc| exact KAn].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SOa| exact MUb| exact WMb| |];
          unfold W1; cbn [disjoint_from]; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCRa| exact KT| exact MUb| exact WMb| | | | | exact LAD];
          unfold W1; cbn [disjoint_from]; unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    split; [exact NC2|].
    (* ed.2: OA's shadow byte, in the shadow band, lies outside dsl_hget's three windows *)
    split.
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band OA ltac:(lia)) as (SB1 & SB2).
      unfold SHB, HIGHMEM_LO in SB1, SB2.
      split; [| intros X; apply WM2; exact X].
      apply MU2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside].
      repeat split; try exact I; intros X; destruct VBAND as [VB|VB]; lia. }
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans AI).
      - eapply presFA_widen; [| exact PRa]. unfold A_hgetS.hgWinA. intros x [X|[_ X]]; [left; exact X| right; exact X].
      - eapply presFA_widen; [| eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
                                  first [ exact HPa | exact AOK | exact MUb | exact WMb | exact WA | exact SI ]].
        unfold A_hgetS.hgWinA. intros x X. left. exact X. }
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
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). }
      split; [lia| reflexivity].
    - (* a miss: a0 = 0, the out word as it was *)
      unfold hv'. rewrite HG. cbn [H_hget.hget_p H_hget.hget_n]. split; reflexivity.
  Qed.

  (** ed.1's statement, by A_hgetS2's post weakening *)
  Theorem hget_siteA : A_hgetS.hget_siteA_stmt LIB hp AI glob_shzA.
  Proof. exact (A_hgetS2.hget_siteA_stmt2_to_stmt LIB hp AI glob_shzA hget_siteA2). Qed.
End HgsiteA.

(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (             ; for the proofs of          's sites/au/want_def_siteA_r2 EDITION 2,         , and
   (         ,     one copy, agreed       ) want_inf_siteA_r2 ED.2         ; api r2         , ASAN+UBSAN pin            
   82286177, lps         ): D17b/DUAU/Tr2/Sp/A_hnslotA.v, NEW on r2 (no 11-15 source). The SHARED hn-slot kit:
   want_def's / want_inf's store `*hn = n` when the arm passes hn = ac_s1 F + ASpFrame.A_SCR4, a word of target_run's REAL
   frame at or above the call's sp = ac_sp F (r2: dsl_step is inlined). The lemmas name no site: hn is any address with
   ac_sp F <= hn and hn + 8 <= ac_ab F (or <= 2^47). In 11-15 the hn slot lay in dsl_step's frame BELOW ac_sp F,
   inside the warmA windows of A_minvA's closing lemmas; on r2 it lies above ac_sp F, so the site needs:
   - hn_sh_ofA: the shadow byte the walk tests (want_def+0x6c .. +0x78, then +0x238 -> __asan_report_store8 at +0x23c)
     from the statement's ShadowA.shz0 psegs m hn 8;
   - hn_cell_keepA / hn_sh_keepA: the hn word and its shadow byte carried by presFA over winVA F (both are client
     addresses of aclientA: the stack at or above ac_sp F outside winVA, and that stack's shadow);
   - presFA_hnA: presFA over winVA F \/ hn's word (the statement's hnWinA, written out) across the 8-byte store; the
     cases of ASpKitB.presFA_rf;
   - minvo_hnA / minvc_hnA: the arm invariant across the store, for ac_sp F <= hn and hn + 8 <= ac_ab F: the store misses
     the image, the heap, V, the stack below ac_sp F, the shadow and the auxv at or above ac_ab F; the conjuncts as
     ASpKitB.BaseA_munch_rf transports them, plus V, the arena chain, the scratch statics, the heap, the library.
   Symbol + offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface F_syscalls Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitB ASpKitW A_hclearA A_hsiteA A_zallocA A_minvA A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation memA := (word -> option byte).
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

#[local] Ltac rwi MU DB H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact H| exact MU| apply DB; cbn; lia].

(** the shadow byte of an 8-aligned word, from the window's zero shadow *)
Lemma hn_sh_ofA : forall (m : memA) hn, 0 <= hn -> hn mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m hn 8 ->
  u8ro psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [Z_to_bv 8 0].
Proof.
  intros m hn H0 H8 S. unfold shz0 in S.
  assert (N1 : nshz hn 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E : (hn + 8 - 1) / 8 = hn / 8) by (clear - H0 H8; Z.div_mod_to_equations; lia).
    rewrite E. replace (hn / 8 - hn / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S. exact S.
Qed.

Section WdHnA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : memA -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : memA -> Prop.
  (** A_minvA's frame law of the library (an arm discharges it from lib_lawsA's ll_frameA) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a')
                       /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** the image globals' shadow (A_minvA's GS_FRAME) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None ->
           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.

  (** V lies in target_run's fake frame, below ATOP *)
  Lemma V_belowA : forall F, actx_siteA F -> V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Proof.
    intros F AOK. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
  Qed.

  (** the hn word rides through any stretch that keeps presFA over V's window *)
  Lemma hn_cell_keepA : forall F (m m' : memA) hn w,
    actx_siteA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m hn [C8 w] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' hn [C8 w].
  Proof.
    intros F m m' hn w AOK PR H1 H2 HC.
    pose proof (V_belowA F AOK) as VB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact HC|]. intros x Hx.
    change (Z.of_nat (cells_size [C8 w])) with 8 in Hx.
    destruct (PR x ltac:(lia) ltac:(left; split; [lia| unfold winVA; lia])) as [E W].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption.
  Qed.

  (** and its shadow byte (the stack's shadow at or above ac_sp F is a client address too) *)
  Lemma hn_sh_keepA : forall F (m m' : memA) hn b,
    actx_siteA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2 ^ 47 ->
    u8ro psegs m (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [b] ->
    u8ro psegs m' (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) [b].
  Proof.
    intros F m m' hn b AOK PR H1 H2 (B0 & B1 & B).
    pose proof (V_belowA F AOK) as VB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (shadow_band hn ltac:(lia)) as (SB1 & SB2). unfold shadow_of in SB1, SB2.
    unfold HIGHMEM_LO in SB2.
    assert (EK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m'
                   (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)).
    { destruct (PR (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) ltac:(unfold SHB in *; lia)) as [E W].
      - right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    destruct EK as [EK _].
    split; [exact B0|]. split; [exact B1|]. intros i Hi. cbn [length] in Hi.
    assert (I0 : i = 0%nat) by lia. subst i. rewrite <- (B 0%nat Hi).
    replace (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + Z.of_nat 0)
      with (Z.shiftr hn 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by lia.
    exact EK.
  Qed.

  (** presFA across the store: everything the caller sees outside V's window and hn's word *)
  Lemma presFA_hnA : forall F RNG s LA LBL (m0 m m' : memA) hn,
    actx_siteA F ->
    (* the heap at any memory: only the caller blocks' bounds are read *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m0 ->
    munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> ac_sp F <= hn -> hn + 8 <= 2 ^ 47 ->
    presFA AI F (fun a => winVA F a \/ (hn <> 0 /\ hn <= a < hn + 8)) m m'.
  Proof.
    intros F RNG s LA LBL m0 m m' hn AOK HP MU WM H1 H2 a Ha HC. split; [| intros X; apply WM; exact X].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I].
    intros X.
    unfold aclientA in HC.
    destruct HC as [[X1 X2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply X2. right. split; [lia| exact X].
    - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m0 s LA LBL b HP
                    (in_or_app _ _ _ (or_introl Hb))) as BB. lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1. lia.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (shadow_band a' A47) as (_ & SB). unfold HIGHMEM_LO in *. lia.
  Qed.

  (** the arm invariant (opened) across the store *)
  Lemma minvo_hnA : forall F RNG (d : DS) s (m m' : memA) c LA LBL errv hn,
    actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    ac_sp F <= hn -> hn + 8 <= ac_ab F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' c LA LBL errv hn AOK MO MU WM MI' H1 H2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof (V_belowA F AOK) as VB.
    assert (DB : forall A k, A + k <= hn -> disjoint_from [(hn, hn + 8)] A k)
      by (intros A k H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (DA : forall A k, hn + 8 <= A -> disjoint_from [(hn, hn + 8)] A k)
      by (intros A k H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (HWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in hn (hn + 8) [(hn, hn + 8)])
      by (constructor; [cbn; lia| constructor]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf_amem hn (hn + 8) [(hn, hn + 8)] HWI
                  ltac:(unfold HIGHMEM_LO; lia) ltac:(lia)) as HA.
    assert (BLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP Hb)).
    pose proof (BLK (ac_buf F) (in_or_app _ _ _ (or_introl INB))) as BUFB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo.
    (* V *)
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DB.
             unfold VSIZE, A_V_SIZE in *. lia. }
    split; [exact REL|]. split; [exact WF|].
    (* the arena chain *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.arena_chain_munchA; [exact CH| exact MU| exact WM|].
             intros b Hb. apply DB.
             pose proof (BLK b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB. lia. }
    (* the scratch statics *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
               [exact SCR| reflexivity| exact MU| exact WM| | | | | ].
             all: first [ (apply DB; first [lia | (cbn; lia)])
                        | (intros b Hb; apply DB;
                           pose proof (BLK b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB; lia) ]. }
    (* the heap *)
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
             constructor; [| constructor]. cbn [fst snd].
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
             left. left. lia. }
    (* the library *)
    split. { eapply LR_FRAME; [exact LR| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_chain_blocks_ofA; exact CH].
             intros a Ha HA'. split; [| intros X; apply WM; exact X]. apply MU.
             rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I]. intros Xa.
             assert (OBL : forall b, In b LBL \/ In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) ->
                           In b (ac_lb F ++ LA ++ LBL)).
             { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
             destruct HA' as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
             - pose proof (BLK b (OBL b (or_introl Hb))) as BB. lia.
             - pose proof (BLK b (OBL b (or_intror Hb))) as BB. lia.
             - unfold A_DSLC_LO, A_DSLC_HI in Hd. first [lia | (cbn in Hd; lia)].
             - assert (Hb' : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
               { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply OBL; [left| right]; exact Hb. }
               destruct Hb' as (b & Hb & Hr).
               pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
               unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
               pose proof (shadow_band a' ltac:(lia)) as (_ & SB). unfold HIGHMEM_LO in *. lia. }
    (* the     cells *)
    split. { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [rwi MU DB A1|]. split; [rwi MU DB A2|]. split; [rwi MU DB A3|]. exists rest. split; [exact LRr|].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact A4| exact MU| apply DB].
             (* the extension is one CB 4096 cell: its size by A_minvA's lemma (cbn sizes it in unary nat: 2.3 s u) *)
             rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.cb4096_sizeA. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| apply DB; first [lia | (cbn; lia)]| apply DB; first [lia | (cbn; lia)]]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU| apply DB; unfold to_bytes, Prelim.zlength in *; rewrite length_map; lia]|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; rwi MU DB ERR|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split; [rwi MU DB U1| rwi MU DB U2]|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact STK| exact MU| exact WM| apply DB; lia]|].
    (* the auxv, at or above ac_ab F *)
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. rwi MU DB C1.
      - eapply bytes_at_munchD; [exact BA1| exact MU| apply DA; lia].
      - eapply bytes_at_munchD; [exact BA2| exact MU| apply DA; lia].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|].
      intros x Hx. cbn [outside]. split; [first [lia | (cbn in Hx; lia)]| exact I]. }
    split; [unfold stk_shz0 in *; eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split; [eapply shz0_munch_band; [exact SHZV| exact MU| exact HA| | |]; unfold amem_rng, A_V_SIZE in *; lia|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.div8_bounds a). apply MU.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside [(hn, hn + 8)] (shadow_of a) 1); [| lia].
      apply disjoint_from_band; [exact HA| |];
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB, HIGHMEM_LO; lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.vhull_okA_mono;
              [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [| exact PENr].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.penvA_m_munchA; [exact PENm| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..]; apply DB;
      try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard;
      first [lia | (cbn; lia)].
  Qed.

  (** the same, closed *)
  Lemma minvc_hnA : forall F RNG (d : DS) s (m m' : memA) c hn,
    actx_siteA F -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    ac_sp F <= hn -> hn + 8 <= ac_ab F ->
    MemInvAc librep hp AI glob_shzA F RNG d s m' c.
  Proof.
    intros F RNG d s m m' c hn AOK MC MU WM MI H1 H2.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m' c)).
    exists LA, LBL, errv. exact (minvo_hnA F RNG d s m m' c LA LBL errv hn AOK MO MU WM MI H1 H2).
  Qed.
End WdHnA.

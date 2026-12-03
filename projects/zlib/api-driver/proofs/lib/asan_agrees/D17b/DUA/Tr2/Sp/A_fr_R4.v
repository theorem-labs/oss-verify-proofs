(*               (row A_S02_R,               ),             the r2 twin of the 11-15 ASan                     (       ).
   That text's proof is stored replay text (lines 47-48 and 129): it was never read;                       replaced those
   lines before anything else, and only the statement (its lines 103-123) is kept, restated for r2. THE PROOF IS WRITTEN
   FRESH, after the shape of            's AU A_fr_R4          (the AU twin, written fresh too) and of A_fr_R.r_closeA.
   r2 statement changes (FORCED, as the walk A_tr_R         ): the rep word at s1 + 480 between the cells 0..59 and
   61..70 (ArmStmtA r2 aflo_cells); V's fresh record takes the config pointer from the frame word at_cfg T and the
   config length CL = zlength (k_cfg K) from s4 (r2 A_tr_R.fresh_vmcA); the malloc entry's register file is r2's lregs0
   over FB (s3 = 8208, s4 = the config length).
   11-15 header follows (its            credit line):
              ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_R_proofA, part 3:
   rpre_closeA, the state at dsl_begin's first malloc entry from the repeat head's invariant and A_tr_Rpre's post. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmReadA ASpKitTD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
Local Notation wz z := (Z_to_bv 64 z).

Section FrR4.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation RSTAB := (RstabA glob_shzA).
  #[local] Abbreviation RENT := (RentA hp AI glob_shzA).
  (*      lia with every disjunctive fact cleared but K (each one doubles lia's work); the full lia if that fails *)
  Local Ltac lia_keep K := first [ (repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H end); lia
                                 | lia ].
  Local Ltac lia_keep2 K1 K2 := first [ (repeat match goal with H : _ \/ _ |- _ =>
                                           tryif first [constr_eq H K1 | constr_eq H K2] then fail else clear H end); lia
                                      | lia ].
  Local Ltac lia_keep3 K1 K2 K3 := first [ (repeat match goal with H : _ \/ _ |- _ =>
                                              tryif first [constr_eq H K1 | constr_eq H K2 | constr_eq H K3] then fail else clear H end); lia
                                         | lia ].

  (** V's fresh record against the fresh D-state (field by field; the 16 empty handles by LR_HP_NONE). r2: the config
      pointer is the frame word at_cfg T, the length the walk's CL *)
  Lemma vm_rel_freshA : forall F K (T : atrsA) CL out sch ab ac bl t,
    at_pay T = ac_pay F -> at_pay_len T = zlength (k_prog K) -> at_cfg T = ac_cfg F -> CL = zlength (k_cfg K) ->
    at_repeats T = k_repeats K -> at_terse T = zb (k_terse K) -> at_step_max T = k_step_max K ->
    at_seed T = seed_of (nth 1 (k_cfg K) 0) ->
    vm_rel hp (ac_pay F) (ac_cfg F)
      (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) out sch ab ac bl t)
      (fresh_vmcA T CL ab).
  Proof.
    intros F K T CL out sch ab ac bl t E1 E2 E3 E4 E5 E6 E7 E8.
    unfold vm_rel, fresh_vmcA, fresh_dstate. cbn.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8.
    repeat split; try reflexivity; try (apply LR_HP_NONE; reflexivity); try lia.
  Qed.

  (** presFA across the repeat initialisation's writes: no client address of F lies in the five windows of rpre_ws.
          (             ): cut out of rpre_closeA, so that its lias and its Qed see only these facts *)
  Lemma rpre_presA : forall F K SPE RNG (d : DS) st m m',
    spctx_okA F K SPE -> RepHeadA AI glob_shzA F RNG d st m ->
    munch (rpre_ws (V_A F) (ac_s1 F)) m m' -> wmono psegs m m' ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d st m m' SP RH MU WM.
    pose proof RH as (_ & _ & _ & HP & _ & _).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (SHW : 2201439137792 <= shadow_of (ac_s1 F - 4096)
                  /\ shadow_of (ac_s1 F - 4096) + Z.of_nat (nshz (ac_s1 F - 4096) 4096) <= shadow_of (ac_s1 F)).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (SHSP : shadow_of (ac_s1 F) < 17594333495296) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> 2147450880 <= shadow_of a' < 17594333495296)
      by (intros a' Ha'; rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [rpre_ws outside].
    unfold aclientA, winFA, alib_w in HC. unfold V_A, A_V_OFF in *.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - repeat split; try exact I.   (*      one lia per conjunct, over FKF only (39.5 s in one sentence) *)
      all: lia_keep FKF.
    - assert (Hb' : In b (ac_lb F)) by first [exact Hb | (rewrite app_nil_r in Hb; exact Hb)].
      assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb').
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                     (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK0.
      repeat split; try exact I.   (*      per conjunct, over the block's, its apartness and the fake frame's cases only *)
      all: lia_keep3 BK0 D FKF.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKb.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in NW.
      repeat split; try exact I.   (*      over the other fake block's cases only *)
      all: lia_keep FKb.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *.
      repeat split; try exact I.   (*      over the fake frame's cases only, in two sentences *)
      1-2: lia_keep FKF.
      all: lia_keep FKF.
    - assert (A47 : 0 <= a' < 2^47 /\ (ac_sp F <= a' \/ a' + 131072 <= ac_sp F)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia_keep X|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia_keep FK. }
      pose proof (SHB8 a' ltac:(lia_keep A47)) as SB.
      assert (SM : shadow_of (ac_s1 F) <= shadow_of a' \/ shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096))
        by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia_keep A47).
      repeat split; try exact I.   (*      over the two shadow cases and the fake frame's only, in two sentences *)
      1-2: lia_keep2 SM FKF.
      all: lia_keep2 SM FKF.
  Qed.

  (** the state at the first malloc entry, from the repeat head's invariant and A_tr_Rpre's post (11-15 A_fr_R4.v
      l.103-123, r2 form) *)
  Lemma rpre_closeA : forall F K SPE RNG (d : DS) st m m' T sv rep (Xs : ascrA) (hv sn sw h2 : word) (fsv : list cell)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x21 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> RepHeadA AI glob_shzA F RNG d st m ->
    cells_size fsv = 104%nat -> aframeA F T Xs hv sn sw h2 fsv m -> sprestA F SPE sv fsv m -> afkA F m ->
    slots_invA F K T ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                          (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    frm0 fc ->
    VAT psegs m' (V_A F) (fresh_vmcA T (zlength (k_cfg K)) (d_alloc_n d)) ->
    rw_cells psegs m' (ac_s1 F) (firstn 60 (aflo_cells (ac_fr F) T Xs)) -> rw_cells psegs m' (ac_s1 F + 480) [C8 (wz rep)] ->
    rw_cells psegs m' (ac_s1 F + 488) (skipn 61 (aflo_cells (ac_fr F) T Xs)) ->
    rw_cells psegs m' AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    munch (rpre_ws (V_A F) (ac_s1 F)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    stk_shz0 psegs m' (ac_s1 F) 4096 ->
    exists armed, RENT F K SPE (set_repA T rep) sv m RNG A_TR_RM1 8208 8208 0 [] 0 0 0 0 armed
      (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                          (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG
      (MS (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (wz A_TR_RM1) y5 y6 y7
                  (wz 8208) y11 y12 y13 y14 y15 y16 y17 x21 (wz 8208) (wz (zlength (k_cfg K))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m m' T sv rep Xs hv sn sw h2 fsv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x21 y28 y29 y30 y31 FR fc
      SP FP RH FSZ AF0 SR0 AK0 SLI DP DCF VMWF FRM VZ SLP' SLR' SLS' IHC' MU WM MI' SZS'.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VFB : V_A F = ac_fr F + 480) by (unfold V_A, A_V_OFF; lia).   (*      V for lia, without unfolding in * *)
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    (* the window's stack shadow piece, as lia sees it *)
    assert (SHW : 2201439137792 <= shadow_of (ac_s1 F - 4096)
                  /\ shadow_of (ac_s1 F - 4096) + Z.of_nat (nshz (ac_s1 F - 4096) 4096) <= shadow_of (ac_s1 F)).
    { unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    assert (SHSP : shadow_of (ac_s1 F) < 17594333495296) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    assert (SHB8 : forall a', 0 <= a' < 2^47 -> 2147450880 <= shadow_of a' < 17594333495296)
      by (intros a' Ha'; rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    (* every address outside the five windows keeps its byte and its writability (as eqon) *)
    assert (KO : forall x, 0 <= x < 2^64 -> outside (rpre_ws (V_A F) (ac_s1 F)) x -> eqon m m' x).
    { intros x Hx O. exact (eqon_munchA _ m m' x MU WM Hx O). }
    #[local] Ltac kor KO := apply KO; [lia| cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia].
    assert (KS : forall x, ac_s1 F + 704 <= x < 2^47 -> eqon m m' x) by (intros x Hx; kor KO).
    assert (KHI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrA.d_ihdr <= x < AddrA.d_ihdr + 48) -> eqon m m' x).
    { intros iv x IN Hx NI. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1. kor KO. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F <= x < V_A F + 648) -> eqon m m' x).
    { intros x Hx NV. kor KO. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      apply KO; [lia| cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]. }
    assert (KHS : forall a', ac_s1 F <= a' < 2^47 -> eqon m m' (shadow_of a')).
    { intros a' Ha'. pose proof (SHB8 a' ltac:(lia)) as SB.
      assert (SM : shadow_of (ac_s1 F) <= shadow_of a') by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      apply KO; [lia| cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]. }
    (* a block of the library list is ablk and apart from the fake frame *)
    assert (KB : forall b x, In b (ac_lb F) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> eqon m m' x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP IN)
        as (_ & (BK0 & _) & _).
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                     (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    IN FK5' NE) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK0.
      kor KO. }
    assert (KSH : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      pose proof (SHB8 a ltac:(lia)) as SB.
      assert (SM : shadow_of a + 1 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
      split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by lia.
      cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    (* the heap list at m': the five windows are client ranges *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m'
                (rpre_ws (V_A F) (ac_s1 F)) HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      cbn [rpre_ws].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [left; right; right; exists A_TR_FKC, (ac_fr F), 2048; split; [exact FK5'| cbn [fst snd]; unfold V_A, A_V_OFF; lia]|].
      constructor; [left; right; left; exists iv; split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      constructor; [left; left; cbn [fst snd]; lia|].
      constructor; [| constructor].
      right; right; left; cbn [fst snd]; unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* the runtime cells, from the heap invariant at m' *)
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    (* the stack: up to sp by wmono; its zero shadow in three pieces (below the window, the window, the frame) *)
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_wmono_hi; [exact STK| exact WM| lia]).
    assert (SZ0' : stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { rewrite ESP' in SZ0 |- *.
      eapply (stk_shz0_join3 (rpre_ws (V_A F) (ac_s1 F)) m m' (ac_s1 F + 704) (ac_s1 F) 4096);
        [lia| reflexivity| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| unfold ARM_STACK_A; lia
        | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | | exact SZS'].
      - replace (ac_s1 F + 704 - ac_s1 F) with 704 by lia. unfold ARM_STACK_A. rewrite nshz_val by lia.
        assert (SM : shadow_of (ac_s1 F + 704 - 131072)
                     + ((ac_s1 F + 704 - 131072 + (131072 - 4096 - 704) - 1) / 8 - (ac_s1 F + 704 - 131072) / 8 + 1)
                     <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        pose proof (SHB8 (ac_s1 F + 704 - 131072) ltac:(lia)) as SB.
        cbn [rpre_ws disjoint_from]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia.
      - replace (ac_s1 F + 704 - ac_s1 F) with 704 by lia. rewrite nshz_val by lia.
        pose proof (SHB8 (ac_s1 F) ltac:(lia)) as SB.
        assert (SM : shadow_of (ac_s1 F) + ((ac_s1 F + 704 - 1) / 8 - ac_s1 F / 8 + 1) <= 17594333495296)
          by (rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
        cbn [rpre_ws disjoint_from]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    assert (SW' : stk_shw psegs m' (ac_sp F) ARM_STACK_A) by (unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]).
    assert (PEN' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m').
    { (* r2: the windows by symbol (got_ssp, shad ..) computed to numerals first (as ASpKitW; k before A).
              one sentence per premise; V by VFB, lia over FKF only *)
      #[local] Ltac pdj4 FKF := lazymatch goal with |- disjoint_from _ ?A ?k =>
          let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
        cbn [rpre_ws disjoint_from]; repeat split; try exact I; lia_keep FKF.
      eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|].
        split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|].
        split; [pdj4 FKF|]. split; [pdj4 FKF|]. split; [pdj4 FKF|]. pdj4 FKF.
      - pdj4 FKF.
      - pdj4 FKF.
      - pdj4 FKF.
      - pdj4 FKF.
      - pdj4 FKF. }
    assert (RR' : forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None).
    { intros i Hi. pose proof Hi as Hi0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI in Hi0.
      rewrite MU; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
      rewrite Mem.wa_unsigned by lia. cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    (* BaseA at m' over the old D-state (ASpKitR.BaseA_rdkeepA), then over the fresh one *)
    assert (BASEm : BaseA glob_shzA F d st m').
    { eapply (BaseA_rdkeepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F d st st m m' BASE); [| | | exact KSH| exact MI'| exact ST'| exact RT'| exact RR'| exact PEN'| exact SZ0'
                                      | exact SW'| reflexivity].
      - intros iv x IN Hx _ NI. apply eqon_rdA. exact (KHI iv x IN Hx NI).
      - intros x Hx. apply eqon_rdA. exact (KB (ac_buf F) x INB Hx).
      - intros x Hx. apply eqon_rdA. apply KS. lia. }
    set (dF := fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    assert (BASE' : BaseA glob_shzA F dF st m').
    { assert (EP : d_prog dF = d_prog d) by (subst dF; cbn; symmetry; exact DP).
      assert (EC : d_cfg dF = d_cfg d) by (subst dF; cbn; symmetry; exact DCF).
      assert (ES : d_sched32 dF = d_sched32 d) by (subst dF; reflexivity).
      assert (EA : d_alloc_n dF = d_alloc_n d) by (subst dF; reflexivity).
      unfold BaseA, aef_cells in *. rewrite EP, EC, ES, EA. exact BASEm. }
    (* the frame with the repeat word set: its low cells from the walk, its high cells kept; the rest and the arms'
       locals by the windows' eqon *)
    assert (AF' : aframeA F (set_repA T rep) Xs hv sn sw h2 fsv m').
    { apply aframe_ofA; [eapply aflo_joinA; [exact SLP'| exact SLR'| exact SLS']|].
      eapply rw_cells_eqon; [exact (aframe_hiA _ _ _ _ _ _ _ _ _ AF0)|]. intros a Ha.
      unfold afhi_cells in Ha. cbn [cells_size csize] in Ha. rewrite FSZ in Ha.
      kor KO. }
    assert (SR' : sprestA F SPE sv fsv m').
    { eapply sprestA_eqonA; [exact SR0| | | |].
      - intros a Ha. apply KS. lia.
      - intros a Ha. apply KF; [lia| unfold V_A, A_V_OFF; lia].
      - intros a Ha.   (*      the shared facts once, then one sentence per shadow piece (2.07 s in one) *)
        assert (SM : shadow_of (ac_fr F) + 256 <= shadow_of (ac_s1 F - 4096))
          by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia_keep FKF).
        pose proof (SHB8 (ac_fr F) ltac:(lia)) as SBF.
        destruct Ha as [Ha|Ha].
        + apply KO; [lia_keep FKF|]. cbn [rpre_ws outside]; repeat split; try exact I; lia_keep FKF.
        + apply KO; [lia_keep FKF|]. cbn [rpre_ws outside]; repeat split; try exact I; lia_keep FKF.
      - intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
        replace a with (shadow_of (ac_sp F + 8 * (a - shadow_of (ac_sp F))))
          by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
        apply KHS. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
    assert (AK' : afkA F m').
    { eapply afkA_eqonA; [exact AK0|]. intros a Ha.
      destruct Ha as [Ha|Ha]; [apply KF; [lia| unfold V_A, A_V_OFF; lia]|].
      apply KO; [split; [pose proof (SHB8 (ac_fr F) ltac:(lia)); lia|]|].
      - assert (SM : shadow_of (ac_fr F) + 256 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        lia.
      - assert (SM : shadow_of (ac_fr F) + 256 <= shadow_of (ac_s1 F - 4096)) by (rewrite !shadow_of_div; Z.div_mod_to_equations; lia).
        pose proof (SHB8 (ac_fr F) ltac:(lia)). cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia. }
    (* RentA at the first malloc entry *)
    exists armed. unfold RentA.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl|].
    split; [exact FP|].
    split; [subst dF; reflexivity|].
    exists (fresh_vmcA T (zlength (k_cfg K)) (d_alloc_n d)), y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, x21, y28, y29, y30, y31,
      FR, fc, m'.
    split; [reflexivity|].
    split; [exact FRM|].
    split.
    { (* RstabA over the empty arena *)
      unfold RstabA.
      split; [subst dF; cbn; reflexivity|].
      split; [constructor|].
      split; [exact ARB|].
      split; [eapply cells_keepA; [exact ARMC| intros x Hx; apply eqon_rdA; apply KO; [cbn in Hx; lia|];
                                     cbn in Hx; cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]|].
      split; [eapply cells_keepA; [exact FAR| intros x Hx; apply eqon_rdA; apply KO; [cbn in Hx; lia|];
                                     cbn in Hx; cbn [rpre_ws outside]; unfold V_A, A_V_OFF in *; repeat split; try exact I; lia]|].
      split; [exact IHC'|].
      split; [eapply shz0_keepA; [exact SZV| unfold V_A, A_V_OFF in *; lia| unfold A_V_SIZE; lia|]; intros a' Ha'; apply eqon_rdA;
              apply KHF; unfold V_A, A_V_OFF, A_V_SIZE in *; lia|].
      split; [exact BASE'|].
      split; [destruct VHU as (VHW & VHR); split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR]|].
      exact (sprivXA_close F SPE (set_repA T rep) Xs hv sn sw h2 fsv sv m' FSZ AF' SR' AK'). }
    split; [intros b []|].
    split; [exact VZ|].
    (* V's record: well formed, related to the fresh D-state *)
    pose proof SLI as (ECFG & EPAY & EPLEN & ECL & EREP & EC03 & ETER & ESM & ERNG).
    pose proof (vw_prog_len _ VMWF) as WPL. pose proof (vw_cfg_len _ VMWF) as WCL. pose proof (vw_alloc_n _ VMWF) as WAN.
    pose proof (vw_cfg _ VMWF) as WCB.
    pose proof (vw_repeats _ VMWF) as WRP. pose proof (vw_step_max _ VMWF) as WSM. pose proof (vw_rng _ VMWF) as WRN.
    cbn [dF fresh_dstate d_prog d_cfg d_alloc_n d_repeats d_step_max d_rng] in WPL, WCL, WAN, WCB, WRP, WSM, WRN.
    assert (SR : 0 <= seed_of (nth 1 (k_cfg K) 0) < 2^64).
    { unfold seed_of. assert (B : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) WCB _ (nth_In _ _ LT)). }
      assert (X : 0 <= Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0) < 2^64) by (apply PropExec.Z_lxor_range; lia).
      destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0)) 0); lia. }
    (* the run constants' bounds (spctx_okA's tail; the input buffer block's range for the config pointer) *)
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM).
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                  ltac:(apply in_or_app; left; exact INB)) as (BKb & _ & BBb).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKb.
    split.
    { apply fresh_vmcA_wf.
      all: rewrite ?EPAY, ?EPLEN, ?ECFG, ?EREP, ?ETER, ?ESM, ?ERNG.
      (*      the bounds from the run constants' facts alone (16.5 s over the whole context); the old sentence stays *)
      all: try (clear - BUF1 BUF2 BUF3 BSZ BKb WAN WPL WCL WRP WSM KR KSM SR; unfold zlength in *; lia).
      all: try (destruct (k_terse K); cbn; lia).
      all: unfold zlength in *; try lia. }
    split; [apply vm_rel_freshA; first [assumption | reflexivity]|].
    split; [exact VMWF|].
    (*      the cell's range alone for its own bound; the windows by VFB, lia over FKF only (10 s each before) *)
    #[local] Ltac kc0 KO FK := eapply cells_keepA; [eassumption| intros x Hx; cbn in Hx; apply eqon_rdA; apply KO; [clear - Hx; lia|];
                                     cbn [rpre_ws outside]; repeat split; try exact I; lia_keep FK].
    split; [kc0 KO FKF|]. split; [kc0 KO FKF|]. split; [kc0 KO FKF|]. split; [kc0 KO FKF|].
    split; [rewrite app_nil_r; exact HP'|].
    (* presFA: the cut lemma (   ) *)
    exact (rpre_presA F K SPE RNG d st m m' SP RH MU WM).
  Qed.

End FrR4.

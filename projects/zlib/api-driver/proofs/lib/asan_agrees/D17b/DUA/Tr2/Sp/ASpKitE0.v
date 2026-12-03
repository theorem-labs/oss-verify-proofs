(*                         (piece               ,                         ;            directs; api r2         , ASan pin
           , lps         ): D17b/DUA/Tr2/Sp/ASpKitE0.v =           's relabel/e4 edition (            ) of the 11-15        
   D17b/DUA/Sp/ASpKitE0.v (0 replay lines), with ONE import change (         's edit         ,                       ):
   `D17b.DUA.Tr2 Require Import .. ASpFrags` -> `.. ASpFrame ASpInv` + `D17b.DUA.Tr2.Seg Require Import A_SegBase` (sprivXA;
   ASpFrags is no r2 module,                  ,    ). Same names, same statements. No image address or constant.
   Speed (    (2), proof only): the local tactic aciK clears all but its three facts before its lia. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT over the
   mover's twin         , FOR THE ORIGINAL's FRAME. A LABELLED       of                      r0 (its statements are
   with            for ruling): it states its two frame lemmas over that text's frame predicate [sprivXA].
   WHAT DIFFERS FROM THE TWIN (everything else is the twin's, byte for byte: the block-list filters, fpA_monoA,
   implMDA_afreeA, the byte keeps, kpA, and free_keepA's proof outside the three places named here):
   - target_run calls free AT sp = s1, the frame BASE: the heap interface's client view (AI_free's post) is at
     [ac_s1 F] (twin: [ac_sp F], which was s1). It keeps every byte from s1 up, the contract's frame included.
     [free_keepA] takes [apres .. (ac_s1 F) m m'] and the stack BELOW THE FRAME BASE at the new memory, and rebuilds
     the stack up to the frame's top from the frame's kept bytes; way (A)'s [ac_sp F = ac_s1 F + A_TRF_SIZE] and
     [ac_s1 F + 704 <= SPE <= ac_s1 F + 720] take the place of [ac_s1 F = ac_sp F] and the 512 / 544 bounds;
   - the private cells are [sprivXA F SPE T sv m]: the contract's frame by ASpKitS.aframeA_eqonA, the rest by
     ASpKitS.sprestA_eqonA, the arms' locals by ASpKitG.afkA_eqonA (twin: the patched record's cells one by one);
   - [aunw_trA]: the unwinder's sp is [ac_s1 F]; the two save words it reads come out of sprestA's equation
     (the new [sprivXA_savesE]). *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): the arena release's kit.
   target_run frees its arena blocks itself (A_tr_E0), through the heap interface's AI_free. Its post keeps only the
   client view at target_run's sp (aheap_pres), so this file carries the spine's invariant across one free by that
   view: the stack from sp, the client image ranges, the blocks still live, and the shadow of the stack, of those
   ranges and of the fake frames (         's A_sitesA does the same for an arm's malloc through zpresA). Also: the
   unwinder premise of target_run's own heap calls (aunw from the saved frame record and unw_okA), the block list
   without the freed block, the model's afreeD step, and fpA's monotonicity. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* r2: sprivXA (ASpFrags is no r2 module) *)
 From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS ASpKitW ASpKitG ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AFpZoneA.   (*         (the release path): free_keepA on fpk *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.

(** ** The block list without the freed block *)
Lemma filter_notin_idA : forall p (LB : list ablock),
  ~ In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids LB) ->
  filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.abkind_eqb
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_kind b)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p))) LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [Y|Nd].
  - f_equal. apply IH. intros X. apply H. destruct b as [[q|c] a n]; cbn; [right|]; exact X.
  - exfalso. apply Nd. destruct b as [[q|c] a n]; cbn.
    + destruct (N.eqb_spec q p) as [E|N]; [| exact I]. exfalso. apply H. cbn. left. exact E.
    + exact I.
Qed.

Lemma filter_app_idA : forall p (L1 L2 : list ablock),
  filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.abkind_eqb
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_kind b)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p))) (L1 ++ L2)
  = filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.abkind_eqb
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_kind b)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p))) L1
    ++ filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.abkind_eqb
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_kind b)
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p))) L2.
Proof.
  intros p L1 L2. induction L1 as [|a L1 IH]; [reflexivity|].
  cbn [app]. rewrite !filter_cons. destruct (decide _); cbn [app]; [f_equal|]; exact IH.
Qed.

Lemma lb_remove_midA : forall p (L1 L2 : list ablk3) A t (FK : list ablock),
  List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids (map to_ablock (L1 ++ (p, A, t) :: L2) ++ FK)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.lb_remove p (map to_ablock (L1 ++ (p, A, t) :: L2) ++ FK)
  = map to_ablock (L1 ++ L2) ++ FK.
Proof.
  intros p L1 L2 A t FK ND. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.lb_remove.
  rewrite !map_app in *. cbn [map] in *. rewrite <- !app_assoc in *. cbn [app] in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids in ND. rewrite !flat_map_app in ND.
  cbn [flat_map to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_kind app] in ND.
  pose proof (List.NoDup_remove_2 _ _ _ ND) as NI. rewrite in_app_iff in NI.
  rewrite filter_app_idA, filter_cons. destruct (decide _) as [Y|_].
  { exfalso. cbn in Y. rewrite N.eqb_refl in Y. exact Y. }
  rewrite !filter_notin_idA; [reflexivity| |].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids. intros X. apply NI. right. exact X.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.hb_ids. intros X. apply NI. left. exact X.
Qed.

Section KitE0.
  Context {rc : runConstT}.

  Lemma shad_shadow_ofA : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = shadow_of x.
  Proof. intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. lia. Qed.

  (** fpA rides up the footprint *)
  Lemma fpA_monoA : forall F RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' -> fpA F RNG -> fpA F RNG'.
  Proof.
    intros F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng_mono; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption.
  Qed.

  (** the model's free, from the implS of the heap model's afree (pc-inflate's A_hookF.implMDA_afree) *)
  Lemma implMDA_afreeA : forall RNG (p : aptrA) (s : PStateA)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop) ms,
    implS psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.aembed ATOP
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.afree (psa_m s) (Some p)))
          (epostF (fun r RNG' ms' => Q tt (set_ma r s) RNG' ms')) ms ->
    ImplA.implMDA RNG (afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (ImplAKit.implMDA_bind RNG Monad.mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply ImplAKit.implMDA_get. apply ExecF.evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (ImplAKit.implMDA_bind RNG (amembed _) _ s (fun r s' RNG' ms' => s' = s /\ Q tt (set_ma r s) RNG' ms')).
    { unfold ImplA.implMDA. apply ImplAKit.implS_amembed.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono; [exact H|].
      cbv beta. intros r RNG' ms' Hr. split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply ImplAKit.implMDA_upd. apply ExecF.evtF_done. exact H2.
  Qed.

  (** target_run's own heap calls: the unwinder reads the frame record at its s0 (= its entry sp), the caller's saved
      s0 and ra, and stops at the caller's s0 *)
  (** Orig/: the 13 saves at [SPE - 104, SPE), out of the frame predicate: the contract's frame ends in 104 bytes
      [fsv] at s1 + 600; sprestA says that they, followed by the bytes above the frame, are the pad and the saves *)
  Lemma sprivXA_savesE : forall F SPE T sv m, sprivXA F SPE T sv m -> ac_sp F = ac_s1 F + 704 ->
    rw_cells psegs m (SPE - 104) (sv_cells sv).
  Proof.
    intros F SPE T sv m SPR ESP.
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv & SZ & AF0 & SR0 & _).
    pose proof (rw_cells_skipB _ _ _ 4 (aframe_hiA _ _ _ _ _ _ _ _ _ AF0)) as HF.
    cbn [afhi_cells firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HF.
    replace (ac_s1 F + 568 + 32) with (ac_s1 F + 600) in HF by lia.
    destruct SR0 as ((top & pad & TS & EQ & TP) & _).
    assert (ALL : rw_cells psegs m (ac_s1 F + 600) (fsv ++ top)).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact HF|]. rewrite SZ.
      change (Z.of_nat 104) with 104. replace (ac_s1 F + 600 + 104) with (ac_sp F) by lia. exact TP. }
    rewrite EQ in ALL. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in ALL. destruct ALL as [_ SV].
    assert (S104 : cells_size (sv_cells sv) = 104%nat) by (destruct sv; reflexivity).
    assert (PS : Z.of_nat (cells_size pad) = SPE - ac_sp F).
    { pose proof (f_equal cells_size EQ) as E. rewrite !cells_size_app, SZ, S104 in E. lia. }
    rewrite PS in SV. replace (ac_s1 F + 600 + (SPE - ac_sp F)) with (SPE - 104) in SV by lia. exact SV.
  Qed.

  (** Orig/: the unwinder's sp is the frame BASE (target_run calls its heap functions at sp = s1) *)
  Lemma aunw_trA : forall F SPE T sv m RNG PC ra,
    actx_okA F -> sprivXA F SPE T sv m -> unw_okA F SPE sv ->
    ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_s1 F + 704 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
    SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) ->
    In (PC :: bv_unsigned ra :: atr_unw (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)) ->
    bv_unsigned (sv1 sv) <> PC ->
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) - ac_lo F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw m (ac_L F) RNG (ac_lo F) PC (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 SPE) ra
      (atr_unw (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)).
  Proof.
    intros F SPE T sv m RNG PC ra AOK SPR UW ESP L1 S47 S16 TOPB IU NPC RR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof UW as (U1 & U2 & U3 & CS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof (sprivXA_savesE _ _ _ _ _ SPR ESP') as SV.
    pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipB _ _ _ 12 SV) as S1.
    unfold sv_cells, saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply rw_cells_bytes_at in S8. apply rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw.
    rewrite (unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    rewrite (unsigned_lit (ac_s1 F)) by (unfold ARM_STACK_A in ALS; lia).
    left. split; [lia|]. split; [| split; [unfold atr_unw; destruct (_ <? _); cbn; lia| split; [exact IU| exact RR]]].
    unfold atr_unw. rewrite (unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [bv_unsigned (sv1 sv)] with ((if bv_unsigned (sv1 sv) =? PC then [] else [bv_unsigned (sv1 sv)]) ++ [])
        by (rewrite (proj2 (Z.eqb_neq _ _) NPC); reflexivity).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + Z.div_mod_to_equations. lia.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH. lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. unfold atr_cstop in CS.
        rewrite (unsigned_lit SPE) in CS by (unfold ARM_STACK_A in ALS; lia). intros (X1 & X2 & X3 & _). apply CS. lia.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uc_stop. lia.
  Qed.

  (** ** Byte keeps: cells, shadow windows, stacks *)
  Lemma shz0_keepA : forall (m m' : mem) P len, shz0 psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (shadow_of a')) -> shz0 psegs m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepA : forall (m m' : mem) P len, shw psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (shadow_of a')) -> shw psegs m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

  Lemma stk_keepA : forall (m m' : mem) lo hi, stk psegs m lo hi -> (forall x, lo <= x < hi -> rd_keep m m' x) ->
    stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S) K. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (S a Ha) as [W (b & R)]. destruct (K a Ha) as [RD WV]. split; [apply WV; exact W| exists b; rewrite RD; exact R].
  Qed.

  Lemma cells_keepA : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rd_keep m m' x) -> rw_cells psegs m' A cs.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; eassumption. Qed.
End KitE0.

(** ** One free: the spine's invariant across the client view at target_run's sp *)
Section KeepE0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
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

  Lemma kpA : forall LB SP (m m' : mem) a, apres LB SP m m' -> 0 <= a < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP a -> rd_keep m m' a.
  Proof. intros LB SP m m' a P Ha HC. destruct (P a Ha HC) as [E W]. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.

  #[local] Ltac aciK ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    (*              r2,     (2): the lia over its three facts only (2.2 s u over the whole context at line 386) *)
    clear - L H Hx;
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST, RAUXV_CELL in *; lia.

  (** Orig/: the client view is at the frame BASE (the free is called at sp = s1); the caller gives the stack below
      the base at the new memory; the private cells are ASpFrags.sprivXA *)
  Lemma free_keepA : forall F SPE RNG RNG' (d : DS) st st' m m' T sv c LA' head ar LB,
    actx_okA F ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
    ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_s1 F + 704 <= SPE <= ac_s1 F + 720 -> SPE <= ac_ab F ->
    AHEAPa (ac_L F) RNG (psa_m st) LB m -> incl (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) LB ->
    AHEAPa (ac_L F) RNG' (psa_m st') (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) m' ->
    apres (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) (ac_s1 F) m m' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_s1 F) -> psa_so st' = psa_so st ->
    VAT psegs m (V_A F) c -> statics0A m -> shz0 psegs m (V_A F) A_V_SIZE -> BaseA glob_shzA F d st m ->
    sprivXA F SPE T sv m -> arena_chain psegs m head ar LA' ->
    vhull_okA RNG m (V_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m' ->
    VAT psegs m' (V_A F) c /\ statics0A m' /\ shz0 psegs m' (V_A F) A_V_SIZE /\ BaseA glob_shzA F d st' m'
    /\ sprivXA F SPE T sv m' /\ arena_chain psegs m' head ar LA' /\ presFA AI F (winFA F SPE) m m'
    /\ vhull_okA RNG' m' (V_A F).
  Proof.
    intros F SPE RNG RNG' d st st' m m' T sv c LA' head ar LB AOK FK5 ESP SPR1 SAB HP INC HP' P MI' ST1 SOE V0 S0 SZV BASE SPR CH
      VHU LE PEN'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    set (LB' := map to_ablock (ac_lb F ++ LA') ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB')
      by (subst LB'; apply in_or_app; right; exact FK5).
    (* the keeps, per kind of address *)
    assert (KS : forall x, ac_s1 F <= x < 2^47 -> rd_keep m m' x) by (intros x Hx; eapply kpA; [exact P| lia| left; lia]).
    (* Orig/: the stack up to the frame's top at the new memory: below the base from the caller, the frame's own
       bytes kept by the view *)
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof BASE as (errv0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK0 & _).
      pose proof (stk_split _ _ _ (ac_s1 F) _ STK0 ltac:(lia)) as (_ & ZB).
      eapply stk_merge; [exact ST1| eapply stk_keepA; [exact ZB|]; intros x Hx; apply KS; lia| lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m' x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      eapply kpA; [exact P| lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> rd_keep m m' x).
    { intros x Hx. eapply kpA; [exact P| lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA') -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB') by (subst LB'; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IN) as (BB0 & _ & BB1).
      destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
      eapply kpA; [exact P| lia|]. right. right. left. exists (to_ablock (q, A, n)). split; [exact IN| cbn; lia]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB' a') -> rd_keep m m' (shadow_of a')).
    { intros a' R H. eapply kpA; [exact P| rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply shad_shadow_ofA]. }
    assert (KHS : forall a', ATOP <= a' < 2^47 -> rd_keep m m' (shadow_of a')) by (intros; apply KH; [lia| left; lia]).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m' (shadow_of a')).
    { intros a' Ha. apply KH; [lia|]. right. right. exists A_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).
      split; [exact FK5'| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia]. }
    assert (VF : V_A F + 648 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    split.
    { unfold VAT in *. eapply cells_keepA; [exact V0|]. intros x Hx. rewrite vcells_size in Hx. unfold VSIZE, V_A, A_V_OFF in *.
      apply KF. lia. }
    split.
    { destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW). unfold statics0A.
      split; [exists armed; split; [exact ARB| eapply cells_keepA; [exact ARMC| aciK ACI_DSLC KI]]|].
      split; [eapply cells_keepA; [exact FAR| aciK ACI_DSLC KI]|].
      split; [eapply cells_keepA; [exact IH| aciK ACI_DSLC KI]|].
      split; [eapply cells_keepA; [exact SCI| aciK ACI_DSLC KI]|].
      split; [eapply cells_keepA; [exact SCO| aciK ACI_DSLC KI]|].
      split; [eapply cells_keepA; [exact SCD| aciK ACI_DSLC KI]| eapply cells_keepA; [exact SCW| aciK ACI_DSLC KI]]. }
    split.
    { eapply shz0_keepA; [exact SZV| unfold V_A, A_V_OFF in *; lia| unfold A_V_SIZE; lia|]. intros a' Ha'. apply KHF.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    split.
    { destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
      exists errv.
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply cells_keepA; [exact A1| aciK ACI_DSLC KI]|].
        split; [eapply cells_keepA; [exact A2| aciK ACI_DSLC KI]|].
        split; [eapply cells_keepA; [exact A3| aciK ACI_DSLC KI]|].
        exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| aciK ACI_DSLC KI]]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI]|]. split; [exact F2|].
        split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI]|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA')) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI]|].
      split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end)
                                               | (apply ACI_STDC; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end)]|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI].
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP| exact HP'| exact RTC]|].
      split; [unfold stk_shz0, ARM_STACK_A in *; eapply shz0_keepA; [exact SZ0| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      split; [unfold stk_shw, ARM_STACK_A in *; eapply shw_keepA; [exact SW| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      assert (G' : glob_shzA m').
      { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
        apply P; [rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia|].
        right. right. right. exists a. split; [right; left; exists iv; split; [exact Hiv| lia]| symmetry; apply shad_shadow_ofA]. }
      destruct (GS_SPINE m' G') as (GS' & SH').
      split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN']. }
    split.
    { (* Orig/: the frame predicate through the view: every byte from the frame base up, target_run's fake frame,
         the shadow of both *)
      assert (EP : forall a, 0 <= a < 2^64 ->
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB' (ac_s1 F) a -> eqon m m' a)
        by (intros a Ha HC; exact (P a Ha HC)).
      assert (ES : forall a, ac_s1 F <= a < 2^47 -> eqon m m' a) by (intros a Ha; apply EP; [lia| left; lia]).
      assert (EF : forall a, ac_fr F <= a < ac_fr F + 2048 -> eqon m m' a).
      { intros a Ha. apply EP; [lia|]. right. right. left. eexists. split; [exact FK5'|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia. }
      assert (EH : forall a', 0 <= a' < 2^47 ->
                     (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a'
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB' a') -> eqon m m' (shadow_of a')).
      { intros a' R H. apply EP; [rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
        right. right. right. exists a'. split; [exact H| symmetry; apply shad_shadow_ofA]. }
      assert (EHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> eqon m m' (shadow_of a')).
      { intros a' Ha. apply EH; [lia|]. right. right.
        exists A_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).
        split; [exact FK5'| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia]. }
      assert (EHX : forall x lo hi, 0 <= lo -> hi <= 256 -> shadow_of (ac_fr F) + lo <= x < shadow_of (ac_fr F) + hi ->
                      eqon m m' x).
      { intros x lo hi L0 H256 Hx.
        replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
          by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
        apply EHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
      eapply (sprivXA_close F SPE T X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
      - eapply aframeA_eqonA; [exact FSZ| exact AF0|]. intros a Ha. apply ES. lia.
      - eapply sprestA_eqonA; [exact SR0| | | |].
        + intros a Ha. apply ES. lia.
        + intros a Ha. apply EF. lia.
        + intros a Ha. destruct Ha as [Ha|Ha]; [apply (EHX a 0 4)| apply (EHX a 141 196)]; lia.
        + intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
          replace a with (shadow_of (ac_sp F + 8 * (a - shadow_of (ac_sp F))))
            by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
          apply EH; [rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia|]. left.
          rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia.
      - eapply afkA_eqonA; [exact AK0|]. intros a Ha. destruct Ha as [Ha|Ha]; [apply EF; lia| apply (EHX a 4 60); lia]. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply cells_keepA; [exact RC|]. intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    split; cycle 1.
    { (* V's hull lies in target_run's fake frame, whose shadow the view keeps *)
      destruct VHU as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact VHR|
                exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.vhull_zapart AI F _ _ _ _ (actx_okA_site F AOK) HP')]].
      unfold vhullA_lo, vhullA_hi, V_A, A_V_OFF, VSIZE in *.
      eapply shw_keepA; [exact VHW| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia|].
      intros a' Ha'. apply KHF. Z.div_mod_to_equations. lia. }
    (* presFA over winFA: every client address of the caller is one of the view's *)
    intros a Ha HC. unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply P; [exact Ha|]. left. lia.
    - apply P; [exact Ha|]. right. right. left. exists (to_ablock b). split; [subst LB'; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
      destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
    - apply P; [exact Ha|]. right. right. left. exists b. split; [subst LB'; apply in_or_app; right; exact Hb| exact Hr].
    - apply P; [exact Ha|]. right. left. exact Hi.
    - assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
      destruct Ha' as [X|(b & Hb & Hr)].
      + apply P; [exact Ha|]. right. right. right. exists a'. split; [left; lia| symmetry; apply shad_shadow_ofA].
      + destruct b as [[q|cl] A n].
        * assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap q) A n) LB')
            by (subst LB'; apply in_or_app; right; exact Hb).
          cbn in Hr.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A n a' HP (INC _ INb) HP' INb Hr)
            as [E W]. split; [exact E| intros _; exact W].
        * apply P; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply shad_shadow_ofA].
          right. right. exists cl, A, n. split; [subst LB'; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
  Qed.
End KeepE0.

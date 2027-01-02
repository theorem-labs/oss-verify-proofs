(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                        (                      ,               row 264; users AU_S09_E, AU_S02_R (ASpKitR), AU_C_COMPOSE;
   api r2         , ASAN+UBSAN pin             82286177,
   lps         ):                            ,                 11-15 ASan+UBSan text                             (            unreplayed edition,
   md5                                 ) by                   k1 (=                          e1 + the            kit path rule): module paths
   only. Image values and forced changes: see the RETARGET notes below this header. *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               both twin of                   (template md5         ); made by                         *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): the arena release's kit.
   target_run frees its arena blocks itself (A_tr_E0), through the heap interface's AI_free. Its post keeps only the
   client view at target_run's sp (aheap_pres), so this file carries the spine's invariant across one free by that
   view: the stack from sp, the client image ranges, the blocks still live, and the shadow of the stack, of those
   ranges and of the fake frames (         's A_sitesA does the same for an arm's malloc through zpresA). Also: the
   unwinder premise of target_run's own heap calls (aunw from the saved frame record and unw_okA), the block list
   without the freed block, the model's afreeD step, and fpA's monotonicity. *)
(*             RETARGET r2 notes (changes after the port, each forced by the r2 AU vocabulary; built over       l0bh plus
   the     /      copies named in my INDEX row):
   - free_keepA's frame premise: 11-15 ac_sp F + 480 <= SPE <= ac_sp F + 512 -> ac_sp F + 640 <= SPE <= ac_sp F + 656, the AU
     real frame (ASpFrame.tr_s1 / tr_s1_cases: tr_s1 SPE = SPE - 640 or SPE - 656; ASpFrags.spctx_okA: ac_sp F = tr_s1 SPE).
   - free_keepA's proof over the r2 sprivA: slots_cellsA is four runs (s1 + 0 / 176 / 240 / 368); pscratchA has 14 parts
     (            RE-DESIGN r4: four junk areas, the locals band, the shadow band fkband_cells, shz0 / shw of each area);
     the spine's F copy is at s1 + A_TR_SLOT_FR2. Each new step is one the proof already used for the same kind of fact.
   -      szCB_E0 / z4096_E0 and the tactic aciKcb (the     extension's CB 4096 size without cbn: 2.7 s -> under 0.7 s user);
     aciK clears to its range facts before lia (    (2)).
   - the other lemmas are the 11-15 statements over the AU names, unchanged (cells_keepA, shz0_keepA, shw_keepA, stk_keepA
     are the ones ASpKitR uses). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA.   (*         (the release path): free_keepA on fpk *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.

(** ** The block list without the freed block *)
Lemma filter_notin_idA : forall p (LB : list ablock),
  ~ In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids LB) ->
  filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind b)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p))) LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  rewrite filter_cons. destruct (decide _) as [Y|Nd].
  - f_equal. apply IH. intros X. apply H. destruct b as [[q|c] a n]; cbn; [right|]; exact X.
  - exfalso. apply Nd. destruct b as [[q|c] a n]; cbn.
    + destruct (N.eqb_spec q p) as [E|N]; [| exact I]. exfalso. apply H. cbn. left. exact E.
    + exact I.
Qed.

Lemma filter_app_idA : forall p (L1 L2 : list ablock),
  filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind b)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p))) (L1 ++ L2)
  = filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind b)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p))) L1
    ++ filter (fun b => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind b)
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p))) L2.
Proof.
  intros p L1 L2. induction L1 as [|a L1 IH]; [reflexivity|].
  cbn [app]. rewrite !filter_cons. destruct (decide _); cbn [app]; [f_equal|]; exact IH.
Qed.

Lemma lb_remove_midA : forall p (L1 L2 : list ablk3) A t (FK : list ablock),
  List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (L1 ++ (p, A, t) :: L2) ++ FK)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (L1 ++ (p, A, t) :: L2) ++ FK)
  = map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (L1 ++ L2) ++ FK.
Proof.
  intros p L1 L2 A t FK ND. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove.
  rewrite !map_app in *. cbn [map] in *. rewrite <- !app_assoc in *. cbn [app] in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids in ND. rewrite !flat_map_app in ND.
  cbn [flat_map to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind app] in ND.
  pose proof (List.NoDup_remove_2 _ _ _ ND) as NI. rewrite in_app_iff in NI.
  rewrite filter_app_idA, filter_cons. destruct (decide _) as [Y|_].
  { exfalso. cbn in Y. rewrite N.eqb_refl in Y. exact Y. }
  rewrite !filter_notin_idA; [reflexivity| |].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids. intros X. apply NI. right. exact X.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids. intros X. apply NI. left. exact X.
Qed.

(**             (   ,     small pure lemmas): the size of a one-block cell list without building the unary nat (cbn on
    [Z.of_nat (cells_size [CB 4096 _])] cost 2.7 s user in free_keepA's     keep) *)
Lemma szCB_E0 : forall n bs, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs]) = Z.of_nat n.
Proof. intros n bs. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma z4096_E0 : Z.of_nat 4096 = 4096.
Proof. vm_compute. reflexivity. Qed.

Section KitE0.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Lemma shad_shadow_ofA : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x.
  Proof. intros x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. lia. Qed.

  (** fpA rides up the footprint *)
  Lemma fpA_monoA : forall F RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG'.
  Proof.
    intros F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng_mono; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption|].
    split; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption.
  Qed.

  (** the model's free, from the implS of the heap model's afree (pc-inflate's A_hookF.implMDA_afree) *)
  Lemma implMDA_afreeA : forall RNG (p : aptrA) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (Q : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AProto.implS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.aembed OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.afree (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (Some p)))
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.epostF (fun r RNG' ms' => Q tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_ma r s) RNG' ms')) ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD p) s Q ms.
  Proof.
    intros RNG p s Q ms H. unfold afreeD.
    eapply (ImplAKit.implMDA_bind RNG Monad.mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    { apply ImplAKit.implMDA_get. apply ExecF.evtF_done. repeat split; reflexivity. }
    cbv beta. intros s0 s1 RNG1 ms1 (-> & -> & -> & ->).
    eapply (ImplAKit.implMDA_bind RNG (amembed _) _ s (fun r s' RNG' ms' => s' = s /\ Q tt (set_ma r s) RNG' ms')).
    { unfold ImplA.implMDA. apply ImplAKit.implS_amembed.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono; [exact H|].
      cbv beta. intros r RNG' ms' Hr. split; [reflexivity| exact Hr]. }
    cbv beta. intros st' s2 RNG2 ms2 [-> H2].
    apply ImplAKit.implMDA_upd. apply ExecF.evtF_done. exact H2.
  Qed.

  (** target_run's own heap calls: the unwinder reads the frame record at its s0 (= its entry sp), the caller's saved
      s0 and ra, and stops at the caller's s0 *)
  Lemma aunw_trA : forall F SPE s sv m RNG PC ra,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_okA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F + 480 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
    SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) ->
    In (PC :: bv_unsigned ra :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.atr_unw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (Z_to_bv 64 SPE) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)) ->
    bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) <> PC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) PC (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)) (Z_to_bv 64 SPE) ra
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.atr_unw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (Z_to_bv 64 SPE) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv)).
  Proof.
    intros F SPE s sv m RNG PC ra AOK SPR UW L1 S47 S16 TOPB IU NPC RR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof UW as (U1 & U2 & U3 & CS & _).
    pose proof SPR as (_ & _ & _ & _ & SV & _).
    unfold A_TR_SAVES in SV.
    pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipB _ _ _ 12 SV) as S1.
    unfold sv_cells, saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply rw_cells_bytes_at in S8. apply rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw.
    rewrite (unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    rewrite (unsigned_lit (ac_sp F)) by (unfold ARM_STACK_A in ALS; lia).
    left. split; [lia|]. split; [| split; [unfold atr_unw; destruct (_ <? _); cbn; lia| split; [exact IU| exact RR]]].
    unfold atr_unw. rewrite (unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [bv_unsigned (sv1 sv)] with ((if bv_unsigned (sv1 sv) =? PC then [] else [bv_unsigned (sv1 sv)]) ++ [])
        by (rewrite (proj2 (Z.eqb_neq _ _) NPC); reflexivity).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + Z.div_mod_to_equations. lia.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.UDEPTH. lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop. unfold atr_cstop in CS.
        rewrite (unsigned_lit SPE) in CS by (unfold ARM_STACK_A in ALS; lia). intros (X1 & X2 & X3 & _). apply CS. lia.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop. lia.
  Qed.

  (** ** Byte keeps: cells, shadow windows, stacks *)
  Lemma shz0_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

  Lemma stk_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) lo hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo hi -> (forall x, lo <= x < hi -> rd_keep m m' x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S) K. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (S a Ha) as [W (b & R)]. destruct (K a Ha) as [RD WV]. split; [apply WV; exact W| exists b; rewrite RD; exact R].
  Qed.

  Lemma cells_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> rd_keep m m' x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; eassumption. Qed.
End KitE0.

(** ** One free: the spine's invariant across the client view at target_run's sp *)
Section KeepE0.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  Lemma kpA : forall LB SP (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) a, apres LB SP m m' -> 0 <= a < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP a -> rd_keep m m' a.
  Proof. intros LB SP m m' a P Ha HC. destruct (P a Ha HC) as [E W]. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.

  #[local] Ltac aciK ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    (*             (    (2)): lia over the range facts only (the side goal is fst iv <= x < snd iv) *)
    clear - Hx L H;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_GOT_STDOUT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_STDOUT_CONST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL in *; lia.
  (*             (   ): aciK for a one-block [CB 4096 _] cell list (the     extension): the size by szCB_E0 / z4096_E0, not cbn *)
  #[local] Ltac aciKcb ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); rewrite szCB_E0, z4096_E0 in Hx;
    clear - Hx L H;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT in *; lia.

  Lemma free_keepA : forall F SPE RNG RNG' (d : DS) st st' m m' s sv c LA' head ar LB,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_okA F ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_FKC)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1 F = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F + 640 <= SPE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F + 656 -> SPE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_ab F ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) LB m -> incl (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA') ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) LB ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA') ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m' ->
    apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA') ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.statics0A m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.BaseA glob_shzA F d st m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.statics0A m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.BaseA glob_shzA F d st' m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' head ar LA' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.winFA F SPE) m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F).
  Proof.
    intros F SPE RNG RNG' d st st' m m' s sv c LA' head ar LB AOK FK5 ES1 SPR1 SAB HP INC HP' P MI' ST' SOE V0 S0 SZV BASE SPR CH
      VHU LE PEN'.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    set (LB' := map to_ablock (ac_lb F ++ LA') ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB')
      by (subst LB'; apply in_or_app; right; exact FK5).
    (* the keeps, per kind of address *)
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m' x) by (intros x Hx; eapply kpA; [exact P| lia| left; lia]).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m' x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
      eapply kpA; [exact P| lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> rd_keep m m' x).
    { intros x Hx. eapply kpA; [exact P| lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA') -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB') by (subst LB'; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IN) as (BB0 & _ & BB1).
      destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
      eapply kpA; [exact P| lia|]. right. right. left. exists (to_ablock (q, A, n)). split; [exact IN| cbn; lia]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB' a') -> rd_keep m m' (shadow_of a')).
    { intros a' R H. eapply kpA; [exact P| rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply shad_shadow_ofA]. }
    assert (KHS : forall a', ATOP <= a' < 2^47 -> rd_keep m m' (shadow_of a')) by (intros; apply KH; [lia| left; lia]).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m' (shadow_of a')).
    { intros a' Ha. apply KH; [lia|]. right. right. exists A_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).
      split; [exact FK5'| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048; lia]. }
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
        exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| aciKcb ACI_DSLC KI]]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI]|]. split; [exact F2|].
        split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI]|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA')) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI]|].
      split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end)
                                               | (apply ACI_STDC; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end)]|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auvs, aur, rnd. split; [| split; [| split]].
        - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP| exact HP'| exact RTC]|].
      split; [unfold stk_shz0, ARM_STACK_A in *; eapply shz0_keepA; [exact SZ0| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      split; [unfold stk_shw, ARM_STACK_A in *; eapply shw_keepA; [exact SW| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      assert (G' : glob_shzA m').
      { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
        apply P; [rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia|].
        right. right. right. exists a. split; [right; left; exists iv; split; [exact Hiv| lia]| symmetry; apply shad_shadow_ofA]. }
      destruct (GS_SPINE m' G') as (GS' & SH').
      split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN']. }
    split.
    { destruct SPR as (P1 & (j1 & P2) & P3 & P4 & P5 & FK & Z1 & Z2 & SW).
      destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
      unfold sprivA, fkprivA. unfold A_TR_LINE, A_TR_SLOT_FR, A_TR_SLOT_FR2, A_S_OFF, A_TR_SAVES in *.
      assert (KSc : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= SPE ->
                      rw_cells psegs m' A cs).
      { intros A cs H HA1 HA2. eapply cells_keepA; [exact H|]. intros x Hx. apply KS. lia. }
      assert (KFc : forall A cs, rw_cells psegs m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                      rw_cells psegs m' A cs).
      { intros A cs H HA1 HA2. eapply cells_keepA; [exact H|]. intros x Hx. apply KF. lia. }
      (* r2 AU: the spine slots are four runs (ArmStmtA.slots_cellsA) *)
      split.
      { destruct P1 as (R1 & R2 & R3 & R4). pose proof (slotsA_runs_size s) as (Z1r & Z2r & Z3r & Z4r).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.slots_cellsA. unfold A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4 in *.
        split; [apply KSc; [exact R1| lia| rewrite Z1r; lia]|].
        split; [apply KSc; [exact R2| lia| rewrite Z2r; lia]|].
        split; [apply KSc; [exact R3| lia| rewrite Z3r; lia]| apply KSc; [exact R4| lia| rewrite Z4r; lia]]. }
      split; [exists j1; apply KSc; [exact P2| lia| cbn; lia]|].
      split; [apply KSc; [exact P3| lia| cbn; lia]|].
      (* r2 AU: the arms' scratch words are four junk areas (ArmStmtA.pscratchA) *)
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pscratchA. unfold A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS, fkband_cells in *.
        destruct P4 as ((q1 & Q1) & (q2 & Q2) & (q3 & Q3) & (q4 & Q4) & (qL & QL) & QB
                        & H1z & H1w & H2z & H2w & H3z & H3w & H4z & H4w).
        split; [exists q1; apply KSc; [exact Q1| lia| cbn; lia]|].
        split; [exists q2; apply KSc; [exact Q2| lia| cbn; lia]|].
        split; [exists q3; apply KSc; [exact Q3| lia| cbn; lia]|].
        split; [exists q4; apply KSc; [exact Q4| lia| cbn; lia]|].
        split; [exists qL; apply KFc; [exact QL| lia| cbn; lia]|].
        split.
        { eapply cells_keepA; [exact QB|]. intros x Hx. cbn in Hx.
          replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
            by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
          apply KHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
        split; [eapply shz0_keepA; [exact H1z| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact H1w| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact H2z| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact H2w| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact H3z| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact H3w| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact H4z| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        eapply shw_keepA; [exact H4w| lia| lia|]; intros a' Ha'; apply KHS; lia. }
      split; [apply KSc; [exact P5| lia| cbn; lia]|].
      split.
      { split; [apply KFc; [exact K1| lia| cbn; lia]|].
        split; [exists j2; apply KFc; [exact K2| lia| cbn; lia]|].
        split; [exists ln; apply KFc; [exact K3| lia| cbn; lia]|].
        split; [exists j3; apply KFc; [exact K4| lia| cbn; lia]|].
        split; [apply KFc; [exact K5| lia| cbn; lia]|].
        split; [eapply cells_keepA; [exact K6|]| eapply cells_keepA; [exact K7|]]; intros x Hx; cbn in Hx.
        - replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
            by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
          apply KHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia.
        - replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
            by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
          apply KHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      split; [eapply shz0_keepA; [exact Z1| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      split; [eapply stk_keepA; [exact Z2|]; intros x Hx; apply KS; lia|].
      eapply shw_keepA; [exact SW| lia| lia|]. intros a' Ha'. apply KHS. lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply cells_keepA; [exact RC|]. intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    split; cycle 1.
    { (* V's hull lies in target_run's fake frame, whose shadow the view keeps *)
      destruct VHU as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact VHR|
                exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.vhull_zapart AI F _ _ _ _ (actx_okA_site F AOK) HP')]].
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
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK. lia. }
      destruct Ha' as [X|(b & Hb & Hr)].
      + apply P; [exact Ha|]. right. right. right. exists a'. split; [left; lia| symmetry; apply shad_shadow_ofA].
      + destruct b as [[q|cl] A n].
        * assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A n) LB')
            by (subst LB'; apply in_or_app; right; exact Hb).
          cbn in Hr.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A n a' HP (INC _ INb) HP' INb Hr)
            as [E W]. split; [exact E| intros _; exact W].
        * apply P; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply shad_shadow_ofA].
          right. right. exists cl, A, n. split; [subst LB'; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
  Qed.
End KeepE0.

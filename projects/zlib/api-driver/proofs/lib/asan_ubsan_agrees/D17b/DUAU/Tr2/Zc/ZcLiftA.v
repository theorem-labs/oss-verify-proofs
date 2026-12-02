(*            (shared C5               , rules               ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                        ;                ): r2 ASan edition. retarget_r5 (         , ASan AddrA
   pair): no literal to relabel; decscan clean. Image-free text: nothing changed but the module paths. *)
(* unit-d            (ZC on ASan, W1 block 4a): DU/Zc/ZcLift's table carry in the footprint form (D6A/ImplA.implMDA),
   with pc-inflate's DUA/Sp/ZLiftSplitA bind laws. compress2 / uncompress2 run their callee contracts at the empty
   block table (no library list) and carry the result back to the caller's table: a replay whose frees hit only the
   blocks it granted leaves the caller's table as a suffix ([replayD_tblA]); [zliftD_tblA] is ZcLift.zliftD_tbl.
   The list facts (frees_ok, nrem, the table lemmas) are ZcLift's, model-only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZKillPendA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module KP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZKillPendA.

(** a machine prefix before an implMDA *)
Lemma implMDA_evtF : forall {rc : runConstT} {A} RNG (c : Monad.M PStateA A) s
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) ms,
  evtF psegs RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
Proof. intros rc A RNG c s Q P ms H K. unfold ImplA.implMDA in *. eapply implF_evtF; [exact H|]. exact K. Qed.

Section Carry.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  #[local] Abbreviation RP := (replayD dmalloc dfree (T:=zt) (H:=zobj)).

  (** the unreachable leaf under a bind *)
  Lemma implMDA_unr_bindA : forall {A B} RNG (g : A -> MDA B) (d : DS) s Q ms, implMDA RNG (bindD unrD g d) s Q ms.
  Proof. intros A B RNG g d s Q ms. exact (IK.implMDA_unr RNG s Q ms). Qed.

  (** a lifted program action at two D-states: the leaves differ only in the D-state they carry *)
  Lemma implMDA_liftP_dA : forall {A B C} RNG (m : Monad.M PStateA A) (f : A -> MDA B) (g : A -> MDA C) (d1 d2 : DS) s
      Q1 Q ms,
    implMDA RNG (bindD (liftP m) f d1) s Q1 ms ->
    (forall a s' RNG' ms', implMDA RNG' (f a d1) s' Q1 ms' -> implMDA RNG' (g a d2) s' Q ms') ->
    implMDA RNG (bindD (liftP m) g d2) s Q ms.
  Proof.
    intros A B C RNG m f g d1 d2 s Q1 Q ms H K. unfold bindD, liftP in *.
    apply KP.implMDA_bind_inv in H. apply KP.implMDA_bind_inv in H.
    eapply (IK.implMDA_bind RNG _ _ s
              (fun (p : A * DS) s' RNG' ms' => snd p = d2 /\ implMDA RNG' (f (fst p) d1) s' Q1 ms')).
    - eapply IK.implMDA_bind; [exact H|].
      intros a s' RNG' ms' H'. apply IK.implMDA_ret.
      change (evtF psegs RNG' (fun ms'' => implMDA RNG' (f (fst (a, d1)) (snd (a, d1))) s' Q1 ms'') ms') in H'.
      eapply evtF_mono; [exact H'|]. intros ms'' H''. split; [reflexivity| exact H''].
    - intros [a d'] s' RNG' ms' [Ed H']. cbn [fst snd] in Ed, H' |- *. subst d'. apply K. exact H'.
  Qed.

  (** the table's suffix rides along a replay whose frees hit only its prefix *)
  Lemma replayD_tblA : forall l (T X : list (N * (aptrA * Z))) {B} (k : unit -> MDA B) (d : DS) RNG s Q ms,
    ZcLift.frees_ok l (map fst T) ->
    implMDA RNG (bindD (RP l) (fun u => bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k u))
                   (sd_blocks d T)) s Q ms ->
    implMDA RNG (bindD (RP l) k (sd_blocks d (T ++ X))) s Q ms.
  Proof.
    induction l as [|e l IH]; intros T X B k d RNG s Q ms HF H0.
    - change (implMDA RNG (k tt (sd_blocks (sd_blocks d T) (d_blocks (sd_blocks d T) ++ X))) s Q ms) in H0.
      rewrite ZcLift.d_blocks_sdb, ZcLift.sd_blocks_twice in H0. exact H0.
    - destruct e as [b req|tk|b]; cbn [replayD ZcLift.frees_ok] in HF, H0 |- *.
      + apply ZS.implMDA_bindD_assocA in H0. apply ZS.implMDA_bindD_assoc_revA.
        eapply implMDA_liftP_dA; [exact H0|]. intros r s' RNG' ms' H'.
        destruct r as [p|]; cbv beta iota in H' |- *; [| apply implMDA_unr_bindA].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify in H' |- *.
        apply ZS.implMDA_bindD_assocA in H'. apply ZS.implMDA_bindD_assoc_revA.
        change (implMDA RNG' (bindD (RP l) (fun u => bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k u))
                  (sd_blocks (sd_blocks d T) ((b, (p, req)) :: d_blocks (sd_blocks d T)))) s' Q ms') in H'.
        change (implMDA RNG' (bindD (RP l) k
                  (sd_blocks (sd_blocks d (T ++ X)) ((b, (p, req)) :: d_blocks (sd_blocks d (T ++ X))))) s' Q ms').
        rewrite ZcLift.d_blocks_sdb, ZcLift.sd_blocks_twice in H' |- *.
        change ((b, (p, req)) :: T ++ X) with (((b, (p, req)) :: T) ++ X).
        apply (IH ((b, (p, req)) :: T) X B k d); [exact HF| exact H'].
      + apply IH; [exact HF| exact H0].
      + destruct HF as [HI HF].
        apply ZS.implMDA_bindD_assocA in H0. apply ZS.implMDA_bindD_assoc_revA.
        rewrite ZS.bindD_getD_A in H0 |- *. cbv beta in H0 |- *. rewrite ZcLift.d_blocks_sdb in H0 |- *.
        destruct (ZcLift.blk_lookup_app_in b T X HI) as [EL [[p n] ES]]. rewrite EL. rewrite ES in H0 |- *.
        cbv beta iota in H0 |- *.
        apply ZS.implMDA_bindD_assocA in H0. apply ZS.implMDA_bindD_assoc_revA.
        eapply implMDA_liftP_dA; [exact H0|]. intros u s' RNG' ms' H'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify in H' |- *.
        apply ZS.implMDA_bindD_assocA in H'. apply ZS.implMDA_bindD_assoc_revA.
        change (implMDA RNG' (bindD (RP l) (fun u => bindD (modifyD (fun d' => sd_blocks d' (d_blocks d' ++ X))) (fun _ => k u))
                  (sd_blocks (sd_blocks d T) (blk_remove b (d_blocks (sd_blocks d T))))) s' Q ms') in H'.
        change (implMDA RNG' (bindD (RP l) k
                  (sd_blocks (sd_blocks d (T ++ X)) (blk_remove b (d_blocks (sd_blocks d (T ++ X)))))) s' Q ms').
        rewrite !ZcLift.d_blocks_sdb, !ZcLift.sd_blocks_twice in H' |- *.
        destruct (ZcLift.blk_remove_app_in b T X HI) as [ER EM]. rewrite ER.
        apply IH; [rewrite EM; exact HF| exact H'].
  Qed.

  (** a zliftD at the empty table, carried back to the table [d_blocks d] *)
  Theorem zliftD_tblA : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DS) a g RNG s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    ZcLift.frees_ok (rev (zg_log g)) [] ->
    implMDA RNG (zliftD dmalloc dfree req garb m (sd_blocks d [])) s
      (fun r s' RNG' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' RNG' ms') ms ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A req garb m d a g RNG s Q ms E HF H.
    assert (E0 : m (hooksD req garb) (mkG (d_alloc_n (sd_blocks d [])) (d_sched32 (sd_blocks d [])) (d_cfg (sd_blocks d [])) [])
                 = Prog.MRet (a, g)) by (destruct d; exact E).
    apply (proj1 (ZS.zliftD_runA dmalloc dfree req garb m (sd_blocks d []) a g RNG s _ ms E0)) in H.
    apply (proj2 (ZS.zliftD_runA dmalloc dfree req garb m d a g RNG s Q ms E)).
    rewrite <- (ZcLift.sd_blocks_self d) at 1.
    apply (replayD_tblA (rev (zg_log g)) [] (d_blocks d)
             (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g))) (fun _ => retD a)) d RNG s Q ms HF).
    apply ZS.implMDA_bindD_invA in H.
    eapply ZS.implMDA_bindD_fwdA; [exact H|]. cbv beta.
    intros u D' s' RNG' ms' H'. cbn [fst snd] in H'.
    change (implMDA RNG' (retD a (sd_alloc_n (sd_blocks D' (d_blocks D' ++ d_blocks d)) (zg_tick g))) s' Q ms').
    change (implMDA RNG' (retD a (sd_alloc_n D' (zg_tick g))) s'
              (fun r s'' RNG'' ms'' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s'' RNG'' ms'') ms') in H'.
    replace (sd_alloc_n (sd_blocks D' (d_blocks D' ++ d_blocks d)) (zg_tick g))
      with (sd_blocks (sd_alloc_n D' (zg_tick g)) (d_blocks (sd_alloc_n D' (zg_tick g)) ++ d_blocks d)) by (destruct D'; reflexivity).
    exact H'.
  Qed.
  (** ONE zliftD of [m] from its two parts (U's ZcLift.zliftD_seq): [m1]'s own zliftD, then [m2 a1]'s from the
      D-state it leaves, given the three ghost runs *)
  Theorem zliftD_seqA : forall {A B} (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost A)
      (m2 : A -> zhooks zghost -> SM zghost B) (m : zhooks zghost -> SM zghost B)
      (d : DS) a1 g1 a2 t2 l2 RNG s Q1 Q ms,
    m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
      = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) (l2 ++ zg_log g1)) ->
    m2 a1 (hooksD req garb) (mkG (zg_tick g1) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2) ->
    implMDA RNG (zliftD dmalloc dfree req garb m1 d) s Q1 ms ->
    (forall d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 -> implMDA RNG1 (zliftD dmalloc dfree req garb (m2 a1) d1) s1 Q ms1) ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A B req garb m1 m2 m d a1 g1 a2 t2 l2 RNG s Q1 Q ms E1 E E2 H1 HC.
    apply (proj2 (ZS.zliftD_runA dmalloc dfree req garb m d a2 _ RNG s Q ms E)). cbn [zg_log zg_tick].
    rewrite rev_app_distr.
    apply (proj1 (ZS.zliftD_runA dmalloc dfree req garb m1 d a1 g1 RNG s Q1 ms E1)) in H1.
    apply ZS.implMDA_bindD_invA in H1. apply (ZS.replayD_keepsA dmalloc dfree) in H1.
    refine (ZS.implMDA_bindD_congA _ _ (bindD (RP (rev (zg_log g1))) (fun _ => RP (rev l2))) _ _ _ _ _ _ _ _ _).
    { intros Q0 s0 RNG0 ms0 HQ. exact (ZS.replayD_appA dmalloc dfree (rev (zg_log g1)) (rev l2) RNG0 d s0 Q0 ms0 HQ). }
    { intros a0 d0 s0 RNG0 ms0 HX. exact HX. }
    apply ZS.implMDA_bindD_assoc_revA.
    eapply ZS.implMDA_bindD_fwdA; [exact H1|]. cbv beta.
    intros [] D' s' RNG' ms' ((ES1 & EC1 & EN1) & H'). cbn [snd fst] in ES1, EC1, EN1, H'.
    change (implMDA RNG' (retD a1 (sd_alloc_n D' (zg_tick g1))) s' Q1 ms') in H'.
    change (evtF psegs RNG' (Q1 (a1, sd_alloc_n D' (zg_tick g1)) s' RNG') ms') in H'.
    apply (implMDA_evtF RNG' _ s' Q _ ms' H'). intros ms1 HQ1.
    specialize (HC _ _ _ _ HQ1).
    assert (E2' : m2 a1 (hooksD req garb)
                    (mkG (d_alloc_n (sd_alloc_n D' (zg_tick g1))) (d_sched32 (sd_alloc_n D' (zg_tick g1)))
                         (d_cfg (sd_alloc_n D' (zg_tick g1))) [])
                  = Prog.MRet (a2, mkG t2 (d_sched32 d) (d_cfg d) l2)).
    { destruct D'; cbn in ES1, EC1 |- *. rewrite ES1, EC1. exact E2. }
    apply (proj1 (ZS.zliftD_runA dmalloc dfree req garb (m2 a1) _ a2 _ RNG' s' Q ms1 E2')) in HC.
    cbn [zg_log zg_tick] in HC.
    apply ZS.implMDA_bindD_invA in HC.
    apply (ZS.replayD_trevA dmalloc dfree (fun d0 => sd_alloc_n d0 (zg_tick g1))) in HC.
    2: { intros d0. destruct d0; reflexivity. }
    2: { intros d0 bs. destruct d0; reflexivity. }
    eapply ZS.implMDA_bindD_fwdA; [exact HC|]. cbv beta.
    intros [] d2 s2 RNG2 ms2 H5. cbn [fst snd ZS.liftTA] in H5.
    change (implMDA RNG2 (retD a2 (sd_alloc_n (sd_alloc_n d2 (zg_tick g1)) t2)) s2 Q ms2) in H5.
    change (implMDA RNG2 (retD a2 (sd_alloc_n d2 t2)) s2 Q ms2).
    replace (sd_alloc_n (sd_alloc_n d2 (zg_tick g1)) t2) with (sd_alloc_n d2 t2) in H5 by (destruct d2; reflexivity).
    exact H5.
  Qed.

  (** the zliftD of a return (U's ZcC2MainU.zliftD_ret) *)
  Lemma zliftD_retA : forall {A} (req garb : Z -> Z -> Z) (a : A) (d : DS) RNG s Q ms,
    evtF psegs RNG (Q (a, d) s RNG) ms -> implMDA RNG (zliftD dmalloc dfree req garb (fun _ => ZIface.sret a) d) s Q ms.
  Proof.
    intros A req garb a d RNG s Q ms H.
    apply (proj2 (ZS.zliftD_runA dmalloc dfree req garb (fun _ => ZIface.sret a) d a
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) RNG s Q ms eq_refl)).
    change (implMDA RNG (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    exact (IK.implMDA_ret RNG (a, d) s Q ms H).
  Qed.
End Carry.

(** removing every id of a table, in any order, leaves nothing (U's ZcC2MainU.rems_all, over LibRepA's lists) *)
Lemma rems_allA : forall (F : list N) (bl : list (N * (aptrA * Z))) LBL, LibRepA.lbl_relA bl LBL ->
  Permutation F (map fst bl) -> LibRepA.lremsA F bl LBL = [] /\ LibRepA.bremsA F bl = [].
Proof.
  intros F bl LBL R P.
  assert (EB : LibRepA.bremsA F bl = []).
  { pose proof (LibRepAP.bremsA_frees_perm F bl [] ltac:(rewrite app_nil_r; symmetry; exact P)) as Q.
    apply Permutation_sym, Permutation_nil in Q. destruct (LibRepA.bremsA F bl); [reflexivity| discriminate Q]. }
  split; [| exact EB].
  pose proof (LibRepAP.lbl_relA_rems F bl LBL R) as R'. rewrite EB in R'. exact (LibRepAP.lbl_relA_nil_inv _ R').
Qed.

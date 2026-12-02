(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzReadM GzErrorS GzWriteRun GzCloseM GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf.                        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 


Definition inf_end_free_nowf_stmt : Prop :=
  forall g extra, GzReadM.gz_rhinv g -> gz_size g <> 0 ->
    GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
      (fun _ kept => Permutation kept extra).



Definition def_end_free_nowf_stmt : Prop :=
  forall g extra, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_direct g = 0 ->
    GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
      (fun _ kept => Permutation kept extra).

 
Definition gzclose_run_nowf_ante_stmt : Prop :=
  inf_end_free_nowf_stmt -> def_end_free_nowf_stmt ->
  forall g, GzCloseRunS.gzclose_ok g ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun _ kept => kept = []).

 
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation G0 := ZHooksD.G0.

 
Definition gzc_bufl (o : option (N * list Z)) : list N := match o with Some (b, _) => [b] | None => [] end.
Definition gzc_msgl (g : gzst) : list N := match gz_msg_freed g with Some b => [b] | None => [] end.

 
Lemma gzc_bind00 : forall {A B} (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  GzRunNoWf.gz_runL_nowf 0 0 G0 m own R1 ->
  (forall a kept, R1 a kept -> GzRunNoWf.gz_runL_nowf 0 0 G0 (k a) kept R) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B m k own R1 R H1 H2.
  exact (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0 G0 m k own R1 R ltac:(lia) H1 H2).
Qed.

 
Lemma gzc_free_perm : forall b rest own, Permutation own (b :: rest) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => ZHooksS.gh_free hk b) own (fun _ k => Permutation k rest).
Proof.
  intros b rest own P. apply GzRunNoWf.gz_runL_free_nowf.
  - eapply Permutation_in; [apply Permutation_sym; exact P | left; reflexivity].
  - eapply perm_trans; [apply GzRunFacts.gz_rem1_perm_cong; exact P|].
    cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
Qed.

Lemma gzc_ret_perm : forall {A} (a : A) rest own, Permutation own rest ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun _ => ZIface.sret a) own (fun _ k => Permutation k rest).
Proof. intros A a rest own P. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact P]. Qed.

Lemma gzc_free_buf_perm : forall o rest own, Permutation own (gzc_bufl o ++ rest) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => GzCloseM.gzc_free_buf hk o) own (fun _ k => Permutation k rest).
Proof.
  intros [[b bs]|] rest own P; cbn [gzc_bufl app] in P.
  - exact (gzc_free_perm b rest own P).
  - exact (gzc_ret_perm tt rest own P).
Qed.

Lemma gzc_msg_free_perm : forall g rest own, Permutation own (gzc_msgl g ++ rest) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => GzErrorS.gz_msg_free_h hk g) own (fun _ k => Permutation k rest).
Proof.
  intros g rest own P. unfold gzc_msgl in P. unfold GzErrorS.gz_msg_free_h.
  destruct (gz_msg_freed g) as [b|]; cbn [app] in P.
  - exact (gzc_free_perm b rest own P).
  - exact (gzc_ret_perm tt rest own P).
Qed.

Lemma gzc_close_perm : forall fd rest own, Permutation own rest ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => ZHooksS.gh_close hk fd) own (fun _ k => Permutation k rest).
Proof. intros fd rest own P. apply GzRunNoWf.gz_runL_close_nowf. intros _. exact P. Qed.

 
Lemma gzc_tail_run : forall g fd (f : Z -> Z) own,
  Permutation own (gzc_msgl g ++ [gz_path_blk g; gz_self g]) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0
    (fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ =>
               ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ =>
               ZIface.sbind (ZHooksS.gh_close hk fd) (fun r =>
               ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (f r))))))
    own (fun _ kept => kept = []).
Proof.
  intros g fd f own P.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_path_blk g; gz_self g]) _ (gzc_msg_free_perm g _ own P) _).
  intros _ k1 P1.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_self g]) _ (gzc_free_perm (gz_path_blk g) _ k1 P1) _).
  intros _ k2 P2.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_self g]) _ (gzc_close_perm fd _ k2 P2) _).
  intros r k3 P3.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k []) _ (gzc_free_perm (gz_self g) [] k3 P3) _).
  intros _ k4 P4.
  apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia|]. exact (Permutation_nil (Permutation_sym P4)).
Qed.

 
Lemma gzc_nodup_disj : forall (l1 l2 : list N) x, NoDup (l1 ++ l2) -> In x l2 -> ~ In x l1.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H2 H1; [destruct H1|].
  inversion ND as [|y' l' Hn ND' E]; subst. destruct H1 as [E|H1].
  - subst y. apply Hn. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND' H2 H1).
Qed.

 
Lemma gzc_msg_part : forall g, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end) = gzc_msgl g.
Proof.
  intros g EM. unfold gzc_msgl, gz_msg_freed. destruct (gz_msg g) as [|b bs] eqn:Em; [reflexivity|].
  destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR) as [E|E]; [pose proof (EM E) as X; congruence | reflexivity].
Qed.

 
Lemma gzc_perm_order : forall (a b : N) (I O M S : list N),
  Permutation ([a; b] ++ I ++ O ++ M ++ S) (S ++ O ++ I ++ M ++ [b; a]).
Proof.
  intros a b I O M S.
  transitivity (S ++ ([a; b] ++ I ++ O ++ M)).
  { replace ([a; b] ++ I ++ O ++ M ++ S) with (([a; b] ++ I ++ O ++ M) ++ S) by (rewrite <- !app_assoc; reflexivity).
    apply Permutation_app_comm. }
  apply Permutation_app_head.
  transitivity ((I ++ O ++ M) ++ [a; b]); [apply Permutation_app_comm|].
  replace (O ++ I ++ M ++ [b; a]) with ((O ++ I ++ M) ++ [b; a]) by (rewrite <- !app_assoc; reflexivity).
  apply Permutation_app; [| apply perm_swap].
  replace (I ++ O ++ M) with ((I ++ O) ++ M) by (rewrite <- app_assoc; reflexivity).
  replace (O ++ I ++ M) with ((O ++ I) ++ M) by (rewrite <- app_assoc; reflexivity).
  apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

 
Lemma gzclose_r_runL : inf_end_free_nowf_stmt -> forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_READ ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => GzCloseM.gzclose_r_m hk g) (gz_blks g) (fun _ kept => kept = []).
Proof.
  intros IE g (ND & MW & S0 & EM) MR.
  assert (RH : GzReadM.gz_rhinv g).
  { destruct MW as [[_ R]|[MWw _]]; [exact R|]. rewrite MR in MWw. unfold GZ_READ, GZ_WRITE in MWw. discriminate. }
  pose proof (gzc_msg_part g EM) as EMsg.
  unfold GzCloseM.gzclose_r_m.
  destruct (Z.eqb_spec (gz_size g) 0) as [Z0|Z0].
  -  
    destruct (S0 Z0) as [Hin Hout]. pose proof (GzReadM.gz_rhinv_nostrm g RH Z0) as Hs.
    replace (gz_size g =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0).
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
    + apply gzc_ret_perm. unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
      exact (gzc_perm_order (gz_self g) (gz_path_blk g) [] [] (gzc_msgl g) []).
    + intros _ kept P. exact (gzc_tail_run g (gz_fd g) _ kept P).
  -  
    destruct (GzReadM.gz_rhinv_bufs g RH Z0) as ((bi & ii & Hin) & (bo & oo & Hout) & (z & st & Hs)).
    replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Z0).
    set (extra := [bo] ++ [bi] ++ gzc_msgl g ++ [gz_path_blk g; gz_self g]).
    assert (PO : Permutation (gz_strm_blks (gz_strm g) ++ extra) (gz_blks g)).
    { unfold gz_blks, extra. rewrite Hin, Hout, EMsg. apply Permutation_sym.
      exact (gzc_perm_order (gz_self g) (gz_path_blk g) [bi] [bo] (gzc_msgl g) (gz_strm_blks (gz_strm g))). }
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
    + refine (gzc_bind00 _ _ _ (fun _ k => Permutation k extra) _ _ _).
      *  
        apply (GzRunNoWf.gz_runL_perm_nowf 0 0 G0 _ (gz_strm_blks (gz_strm g) ++ extra) (gz_blks g)); [exact PO| |].
        { intros _ k k' Pk H. eapply perm_trans; [apply Permutation_sym; exact Pk | exact H]. }
        exact (IE g extra RH Z0).
      * intros _ k1 P1.
        refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
        -- apply gzc_free_buf_perm. rewrite Hout. exact P1.
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
    + intros _ kept P. exact (gzc_tail_run g (gz_fd g) _ kept P).
Qed.

 
 

 
Lemma gzc_runLd_map : forall {A B} (n : A -> Z) (n' : B -> Z) j (m : GH -> SMG A) (h : A -> B) own R R',
  (forall a, n a <= n' (h a)) -> (forall a k, R a k -> R' (h a) k) ->
  GzRunNoWf.gz_runLd_nowf n j G0 m own R ->
  GzRunNoWf.gz_runLd_nowf n' j G0 (fun hk => ZIface.sbind (m hk) (fun a => ZIface.sret (h a))) own R'.
Proof.
  intros A B n n' j m h own R R' Hn HR H gh.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & R0).
  exists (h a), gh', es. split; [unfold ZIface.sbind; rewrite E; reflexivity|].
  split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|]. split; [exact T|].
  split; [specialize (Hn a); lia|]. split; [exact Q|]. split; [exact P|]. exact (HR _ _ R0).
Qed.

 
Lemma gzc_wrel_perm : forall g r k k', Permutation k k' -> GzWriteRun.wrel g r k -> GzWriteRun.wrel g r k'.
Proof. intros g r k k' P (W & Pk & Sf). split; [exact W|]. split; [eapply perm_trans; [exact Pk | exact P] | exact Sf]. Qed.



Lemma gzc_wfrees_run : def_end_free_nowf_stmt -> forall g2 (f : Z -> Z) own,
  GzWriteRun.gz_wokw g2 -> Permutation (gz_blks g2) own ->
  GzRunNoWf.gz_runL_nowf 0 0 G0
    (fun hk => ZIface.sbind
       (if gz_size g2 =? 0 then ZIface.sret tt
        else ZIface.sbind
               (if gz_direct g2 =? 0
                then ZIface.sbind (GzCloseM.gzc_strm_end hk (gz_strm g2)) (fun _ => GzCloseM.gzc_free_buf hk (gz_out g2))
                else ZIface.sret tt)
               (fun _ => GzCloseM.gzc_free_buf hk (gz_in g2)))
       (fun _ =>
          ZIface.sbind (GzErrorS.gz_msg_free_h hk g2) (fun _ =>
          ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g2)) (fun _ =>
          ZIface.sbind (ZHooksS.gh_close hk (gz_fd g2)) (fun r =>
          ZIface.sbind (ZHooksS.gh_free hk (gz_self g2)) (fun _ => ZIface.sret (f r)))))))
    own (fun _ kept => kept = []).
Proof.
  intros DE g2 f own Hw P0.
  destruct Hw as [Hwok Hwx]. pose proof Hwok as Hwok'.
  destruct Hwok' as (_ & _ & _ & Hd & _ & _ & _ & _ & H0 & H1).
  pose proof Hwx as [EM _]. pose proof (gzc_msg_part g2 EM) as EMsg.
  destruct (Z.eqb_spec (gz_size g2) 0) as [Z0|Z0].
  -  
    destruct (H0 Z0) as (Hin & Hout & Hs & _).
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
    + apply gzc_ret_perm. eapply perm_trans; [apply Permutation_sym; exact P0|].
      unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
      exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [] [] (gzc_msgl g2) []).
    + intros _ kept P. exact (gzc_tail_run g2 (gz_fd g2) f kept P).
  - destruct (H1 Z0) as (_ & (bi & ii & Hin & _) & _ & Hd1 & Hd0).
    destruct Hd as [D0|D1].
    +  
      destruct (Hd0 D0) as (bo & oo & z & ds & q & Hout & _ & _ & Hs & _).
      replace (gz_direct g2 =? 0) with true by (symmetry; apply Z.eqb_eq; exact D0).
      set (extra := [bo] ++ [bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2]).
      assert (PO : Permutation (gz_strm_blks (gz_strm g2) ++ extra) own).
      { eapply perm_trans; [|exact P0]. unfold gz_blks, extra. rewrite Hin, Hout, EMsg. apply Permutation_sym.
        exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [bi] [bo] (gzc_msgl g2) (gz_strm_blks (gz_strm g2))). }
      refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
      * refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
        -- refine (gzc_bind00 _ _ _ (fun _ k => Permutation k extra) _ _ _).
           ++ apply (GzRunNoWf.gz_runL_perm_nowf 0 0 G0 _ (gz_strm_blks (gz_strm g2) ++ extra) own); [exact PO| |].
              { intros _ k k' Pk H. eapply perm_trans; [apply Permutation_sym; exact Pk | exact H]. }
              exact (DE g2 extra (conj Hwok Hwx) Z0 D0).
           ++ intros _ k1 P1. apply gzc_free_buf_perm. rewrite Hout. exact P1.
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
      * intros _ kept P. exact (gzc_tail_run g2 (gz_fd g2) f kept P).
    +  
      destruct (Hd1 D1) as (Hout & Hs).
      replace (gz_direct g2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
      * refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
        -- apply gzc_ret_perm. eapply perm_trans; [apply Permutation_sym; exact P0|].
           unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
           exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [bi] [] (gzc_msgl g2) []).
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
      * intros _ kept P. exact (gzc_tail_run g2 (gz_fd g2) f kept P).
Qed.



Lemma gzclose_w_runL :
  def_end_free_nowf_stmt -> GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf ->
  GzRunNoWf.gz_zero_run_fine_stmt_nowf ->
  forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_WRITE ->
  GzRunNoWf.gz_runL_nowf GzCloseM.GZCLOSE_TICKS_S 16 G0 (fun hk => GzCloseM.gzclose_w_m hk g) (gz_blks g)
    (fun _ kept => kept = []).
Proof.
  intros DE CL CB ZF g (ND & MW & S0 & EM) MWr.
  assert (Hw : GzWriteRun.gz_wokw g).
  { destruct MW as [[MR _]|[_ W]]; [|exact W]. rewrite MWr in MR. unfold GZ_READ, GZ_WRITE in MR. discriminate. }
  pose proof Hw as [Hwok _]. pose proof Hwok as (_ & _ & _ & _ & Hsk & _).
  unfold GzCloseM.gzclose_w_m, GzCloseM.GZCLOSE_TICKS_S.
  destruct (Z.eqb_spec (gz_skip g) 0) as [K0|K0].
  -  
    refine (GzRunNoWf.gz_runL_weaken_nowf (0 + (8 + 0)) (0 + (8 + 0)) 15 16 G0 _ _ _ _ ltac:(lia) ltac:(lia)
              (fun _ _ H => H) _).
    refine (GzRunNoWf.gz_runL_bind_nowf 0 0 (8 + 0) (8 + 0) G0 _ _ _ (fun a k => a = (0, g) /\ k = gz_blks g) _
              ltac:(lia) _ _).
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity].
    + intros a kept [Ea Ek]. subst a kept. cbn beta iota.
      refine (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0 G0 _ _ _ (GzWriteRun.wrel g) _ ltac:(lia) (CL g 4 Hw ltac:(lia)) _).
      intros [c g2] kept (W2 & P2 & _). exact (gzc_wfrees_run DE g2 _ kept W2 P2).
  -  
    assert (SK : 0 < gz_skip g) by lia.
    refine (GzRunNoWf.gz_runL_weaken_nowf 15 (8 + 8) 15 16 G0 _ _ _ _ ltac:(lia) ltac:(lia) (fun _ _ H => H) _).
    refine (GzRunNoWf.gz_runLd_bind_nowf (fun a : Z * gzst => if gz_size (snd a) =? 0 then 7 else 8)
              (fun a : Z * gzst => if gz_size (snd a) =? 0 then 8 else 1) 8 8 15 G0 _ _ _ (GzWriteRun.wrel g) _
              ltac:(lia) _ _ _).
    + intros a. destruct (gz_size (snd a) =? 0); lia.
    + refine (gzc_runLd_map (fun r : Z * gzst => if gz_size (snd r) =? 0 then 7 else 8) _ 8 _ _ _ (GzWriteRun.wrel g) _
                _ _ (ZF g Hw SK)).
      * intros [x g1]. cbn [snd]. lia.
      * intros [x g1] k (W & P & Sf). split; [exact W|]. split; [exact P | exact Sf].
    + intros [ret0 g1] kept (W1 & P1 & _). cbn [snd] in W1, P1 |- *. cbn beta iota.
      destruct (Z.eqb_spec (gz_size g1) 0) as [Z1|Z1].
      * refine (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0 G0 _ _ _ (GzWriteRun.wrel g1) _ ltac:(lia) _ _).
        -- apply (GzRunNoWf.gz_runL_perm_nowf 8 8 G0 _ (gz_blks g1) kept);
             [exact P1 | intros a k k' Pk H; exact (gzc_wrel_perm g1 a k k' Pk H) | exact (CL g1 4 W1 ltac:(lia))].
        -- intros [c g2] k2 (W2 & P2 & _). exact (gzc_wfrees_run DE g2 _ k2 W2 P2).
      * refine (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 8 G0 _ _ _ _ ltac:(lia) ltac:(lia) (fun _ _ H => H) _).
        refine (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0 G0 _ _ _ (GzWriteRun.wrel g1) _ ltac:(lia) _ _).
        -- apply (GzRunNoWf.gz_runL_perm_nowf 1 1 G0 _ (gz_blks g1) kept);
             [exact P1 | intros a k k' Pk H; exact (gzc_wrel_perm g1 a k k' Pk H) | exact (CB g1 4 W1 ltac:(lia) Z1)].
        -- intros [c g2] k2 (W2 & P2 & _). exact (gzc_wfrees_run DE g2 _ k2 W2 P2).
Qed.

 


Theorem gzclose_run_proof :
  GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf -> GzRunNoWf.gz_zero_run_fine_stmt_nowf ->
  gzclose_run_nowf_ante_stmt.
Proof.
  intros CL CB ZF IE DE g OK. pose proof OK as (ND & MW & S0 & EM).
  apply GzRunNoWf.gz_runS_of_runL_nowf. unfold GzCloseM.gzclose_m.
  destruct MW as [[MR RH]|[MWr Hw]].
  - rewrite MR, Z.eqb_refl.
    exact (GzRunNoWf.gz_runL_weaken_nowf 0 0 GzCloseM.GZCLOSE_TICKS_S 16 G0 _ _ _ _
             ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) ltac:(lia) (fun _ _ H => H) (gzclose_r_runL IE g OK MR)).
  - rewrite MWr. replace (GZ_WRITE =? GZ_READ) with false by reflexivity. rewrite Z.eqb_refl.
    exact (gzclose_w_runL DE CL CB ZF g OK MWr).
Qed.


 

 
Lemma def_end_free_gzc : forall g extra, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_direct g = 0 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
    (fun _ kept => Permutation kept extra).
Proof.
  intros g extra (WK & WX) SZ D0.
  pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN SZ) as (_ & _ & _ & _ & ZD).
  destruct (ZD D0) as (b & os & z & ds & q & _ & _ & _ & ES & _).
  pose proof WX as (_ & XB & _). pose proof (XB z ds ES) as CK.
  rewrite ES. unfold GzCloseM.gzc_strm_end. cbn [gz_strm_blks].
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra);
    [lia | apply GzRunNoWf.def_end_framed_nowf; first [exact CK | exact (proj1 CK)] |].    
  intros _ kept P. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact P].
Qed.

 
Lemma def_end_free : def_end_free_nowf_stmt.
Proof. exact def_end_free_gzc. Qed.

 


Lemma car_check : forall st, InflateCarDef.CAR st -> Inflate.inflateStateCheck st = false.
Proof.
  intros st (CU & _). destruct CU as (CR & _). destruct CR as (SR & _). destruct SR as (MR & _).
  unfold Inflate.inflateStateCheck.
  lazymatch type of MR with _ <= ?x <= _ =>
    replace (InflateState.is_mode st) with x by (destruct st; reflexivity) end.
  apply orb_false_iff. split; apply Z.ltb_ge; lia.
Qed.



Lemma inf_end_framed : forall garb z (st : InflateState.inflate_state) extra, Inflate.inflateStateCheck st = false ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => Inflate.inflateEnd_m (ZHooksS.gh_z hk) st (mkZCall [] 0 z))
    (gz_inf_blks st ++ extra) (fun _ kept => Permutation kept extra).
Proof.
  intros garb z st extra ISC. unfold Inflate.inflateEnd_m. rewrite ISC. cbv beta iota.
  apply (GzRunNoWf.gz_runL_perm_nowf 0 0 garb _
           (gz_oblk (InflateState.is_window_blk st) ++ [InflateState.is_self_blk st] ++ extra)).
  - unfold gz_inf_blks. cbn [app].
    first [apply Permutation_middle | apply Permutation_sym; apply Permutation_middle].
  - intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
  - eapply GzRunNoWf.gz_runL_bind00_nowf with (R1 := fun _ kept => kept = [InflateState.is_self_blk st] ++ extra).
    + destruct (InflateState.is_window_blk st) as [w|]; cbn [gz_oblk app].
      * apply GzRunNoWf.gz_runL_zfree_nowf; [left; reflexivity|]. cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | reflexivity].
    + intros ? kept E. cbv beta in E. subst kept.
      eapply GzRunNoWf.gz_runL_bind00_nowf with (R1 := fun _ kept => kept = extra).
      * apply GzRunNoWf.gz_runL_zfree_nowf; [left; reflexivity|]. cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
      * intros ? kept E. cbv beta in E. subst kept. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | apply Permutation_refl].
Qed.



Lemma inf_end_free_gzc : forall g extra, GzReadM.gz_rhinv g -> gz_size g <> 0 ->
  GzRunNoWf.gz_runL_nowf 0 0 ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (gz_strm g)) (gz_strm_blks (gz_strm g) ++ extra)
    (fun _ kept => Permutation kept extra).
Proof.
  intros g extra RH SZ.
  destruct (GzReadM.gz_rhinv_bufs g RH SZ) as (_ & _ & (z & st & ES)).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CR & _).
  destruct (CR z st ES) as (CA & _).
  pose proof (car_check st CA) as CK.
  rewrite ES. unfold GzCloseM.gzc_strm_end. cbn [gz_strm_blks].
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra);
    [lia | apply inf_end_framed; exact CK |].
  intros _ kept P. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact P].
Qed.

 
Lemma inf_end_free : inf_end_free_nowf_stmt.
Proof. exact inf_end_free_gzc. Qed.

 
Lemma gzclose_run_3 : GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf -> GzRunNoWf.gz_zero_run_fine_stmt_nowf ->
  forall g, GzCloseRunS.gzclose_ok g ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun _ kept => kept = []).
Proof. intros A B C. exact (gzclose_run_proof A B C inf_end_free def_end_free). Qed.

 
Definition gzclose_run_nowf_stmt : Prop :=
  forall g, GzCloseRunS.gzclose_ok g ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun _ kept => kept = []).

Lemma gzclose_run_nowf : GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf ->
  GzRunNoWf.gz_zero_run_fine_stmt_nowf -> gzclose_run_nowf_stmt.
Proof. intros CL CB ZF. exact (gzclose_run_3 CL CB ZF). Qed.

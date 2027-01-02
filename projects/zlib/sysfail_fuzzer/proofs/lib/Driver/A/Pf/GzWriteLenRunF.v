(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzWrite_m GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRunNoWf GzWriteRunNoWf GzCompRunNoWf GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRunPf GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import ListNotations.
Open Scope Z_scope.

Lemma gzwrite_len_run_eq :
  forall (G : Type) (hk : ZHooksS.gzhooks G) (g : gzst) (a : Z) (src : list Z) (len : Z) (s0 : G),
    gz_mode g = GZ_WRITE -> (gz_err g = ZIface.Z_OK \/ gz_again g <> 0) -> 2 ^ 31 <= len ->
    GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len s0
    = ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
        (fun g1 => ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                     (fun g2 => ZIface.sret (0, g2))) s0.
Proof.
  intros G hk g a src len s0 HM HEA HL.
  unfold GzWrite_m.gzwrite_m.
  match goal with |- (if ?c then _ else _) _ = _ => replace c with false end.
  2:{ symmetry. rewrite HM, Z.eqb_refl. cbn [negb orb].
      destruct HEA as [E | E]; [rewrite E; reflexivity |].
      apply (proj2 (Z.eqb_neq _ _)) in E. rewrite E. apply Bool.andb_false_r. }
  match goal with |- context [Z.leb ?n len] => replace (Z.leb n len) with true by (symmetry; apply Z.leb_le; lia) end.
  reflexivity.
Qed.

Lemma gzwrite_len_run1 : forall (garb : Z -> Z -> Z) (g : gzst),
    (gz_err g = ZIface.Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
    GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) (gz_blks g)
      (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g ZIface.Z_OK None None).
Proof.
  intros garb g HA.
  exact (GzWriteRunNoWf.gz_error_none_runL_nowf garb g ZIface.Z_OK (gz_blks g) HA (Permutation_refl _)).
Qed.

Lemma gzwrite_len_run2 : forall (garb : Z -> Z -> Z) (g1 : gzst),
    (gz_err g1 = ZIface.Z_MEM_ERROR -> gz_msg g1 = GzNoMsg) -> GzPathS.gz_path_ok g1 ->
    GzRunNoWf.gz_runL_nowf (1 + 0) (1 + 0) garb
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                   (fun g2 => ZIface.sret (0, g2)))
      (gz_blks g1)
      (fun (r : Z * gzst) kept =>
         Permutation (gz_blks (snd r)) kept /\ fst r = 0
         /\ exists alloc, snd r = gz_error_m g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) alloc).
Proof.
  intros garb g1 HA HP.
  apply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0 garb
           (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
           (fun (g2 : gzst) (_ : ZHooksS.gzhooks ZHooksS.zgS) => ZIface.sret (0, g2)) (gz_blks g1)
           (fun g2 kept => Permutation (gz_blks g2) kept
                           /\ exists alloc, g2 = gz_error_m g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) alloc)).
  - lia.
  - apply (GzCompRunNoWf.gz_error_runL_nowf garb g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) (gz_blks g1) HA
             (Permutation_refl _)).
    intros s E b. injection E as <-.
    apply (GzPutRunPf.msg_req_ok g1 GzWrite_m.MSG_INTLEN b HP). vm_compute. intros HC. discriminate HC.
  - intros g2 kept (PM & AL).
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    cbn [fst snd]. split; [exact PM |]. split; [reflexivity | exact AL].
Qed.

Lemma gzwrite_len_lfr2 : forall (garb : Z -> Z -> Z) (g1 : gzst),
    GzRunFacts.gz_lfr garb
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                   (fun g2 => ZIface.sret (0, g2))).
Proof.
  intros garb g1.
  apply (GzRunFacts.gz_lfr_bind garb
           (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
           (fun (g2 : gzst) (_ : ZHooksS.gzhooks ZHooksS.zgS) => ZIface.sret (0, g2))).
  - exact (GzReadLfrS.gz_error_h_lfr garb g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN)).
  - intros g2. exact (GzRunFacts.gz_lfr_ret garb (0, g2)).
Qed.

Lemma gz_events_grant_range : forall (es : list ZHooksD.zev) (t : Z) (own gr : list N),
    GzRunS.gz_events_ok t own gr es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2 ^ 32 ->
    forall (x : N) (req : Z), In (ZHooksD.ZA x req) es -> t <= Z.of_N x < t + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  induction es as [| ev es IH]; intros t own gr OK T0 TB x req HIn; [destruct HIn |].
  destruct ev as [b r | i | b]; cbn [GzRunS.gz_events_ok GzRunS.gz_ntick] in OK, TB |- *.
  - destruct OK as (EB & OK').
    assert (E1 : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. }
    rewrite E1 in OK'.
    destruct HIn as [E | HIn].
    + injection E as Eb _. rewrite <- Eb, EB. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + 1) own (b :: gr) OK' ltac:(lia) ltac:(lia) x req HIn) as R. lia.
  - destruct OK as (EI & OK').
    assert (E1 : DslBytes.m32 (t + 1) = t + 1).
    { rewrite DslBytes.m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. }
    rewrite E1 in OK'.
    destruct HIn as [E | HIn]; [discriminate E |].
    pose proof (IH (t + 1) own gr OK' ltac:(lia) ltac:(lia) x req HIn) as R. lia.
  - destruct OK as (_ & OK').
    destruct HIn as [E | HIn]; [discriminate E |].
    exact (IH t own gr OK' T0 TB x req HIn).
Qed.

Lemma gz_runL_nowf_grants :
  forall (A : Type) (n j : Z) (garb : Z -> Z -> Z)
         (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (own : list N) (R : A -> list N -> Prop)
         (gh : ZHooksS.zgS),
    GzRunNoWf.gz_runL_nowf n j garb m own R ->
    ZHooksS.gs_log gh = [] -> 0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + n < 2 ^ 32 ->
    exists (a : A) (gh' : ZHooksS.zgS),
      m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ (forall (x : N) (req : Z), In (ZHooksD.ZA x req) (ZHooksS.gs_log gh') ->
            ZHooksS.gs_tick gh <= Z.of_N x < ZHooksS.gs_tick gh + n)
      /\ exists kept : list N, R a kept.
Proof.
  intros A n j garb m own R gh H L0 T0 TB.
  destruct (H gh) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & R0).
  exists a, gh'. split; [exact E |]. split; [| exists (GzRunS.gz_kept own es); exact R0].
  intros x req HIn. rewrite L, L0, app_nil_r in HIn.
  apply in_rev in HIn.
  pose proof (gz_events_grant_range es _ own [] EV T0 ltac:(lia) x req HIn) as RG. lia.
Qed.

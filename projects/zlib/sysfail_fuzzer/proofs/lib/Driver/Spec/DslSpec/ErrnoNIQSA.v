(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzqS GzqM GzSeekM GzBufferS SysState StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpenM GzDopenM GzSetparamsM GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ErrnoNIR ErrnoNIW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 ZArmsGenS ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS ArmsGz4951S ArmsGzqS.
From Stdlib Require Import ZArith NArith List Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIQ ZArmsModelSA ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIKitLiftSA ErrnoNIKillSA ErrnoNIPrimLiftSA ErrnoNIRSA.
Open Scope Z_scope.

Local Ltac gsplitA := repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c end
                                   | match goal with |- context [match ?x with _ => _ end] => destruct x end ]; cbn).

Local Ltac sret_okA := apply ErrnoNIKit.sm_rel2_ret;
  first [ exact (fun H => H) | intros [HP HN]; split; [exact HP | cbn; first [exact HN | auto]] ].

Section HookFacts.
  Variable garb : Z -> Z -> Z.
  Local Ltac ostepA := first
    [ apply ErrnoNIKit.sm_rel2_ret;
        first [ exact (fun H => H)
              | intros HP; split; [exact HP | intros g0 E0; first [discriminate E0 | injection E0 as <-; apply ErrnoNIQ.gnst_opened]] ]
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_malloc _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [exact (ErrnoNIKit.sm_rel2_tramp_alloc garb _ _) | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_free _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply ErrnoNIQ.sq_free | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_open _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply ErrnoNIQ.sq_open | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_lseek _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply ErrnoNIQ.sq_lseek | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_fcntl _ _ _ _) _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind; [apply ErrnoNIQ.sq_fcntl | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZIface.sret _) _) _ => progress cbn [ZIface.sbind ZIface.sret] end
    | match goal with |- context [if ?c then _ else _] => destruct c end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (match ?x with _ => _ end) _ => destruct x end
    | progress cbv beta iota zeta ].

End HookFacts.

Local Ltac difA := match goal with |- context [if ?c then _ else _] => destruct c end.

Local Ltac mretA := apply ErrnoNIKitSA.md_rel2_retA;
  [ reflexivity | first [ exact (fun d H => H) | intros d [H _]; exact H | intros d [[H _] _]; exact H ] ].

Local Ltac mblindA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIPrimSA.md_blind_rel2A;
      [ first [ apply ErrnoNIPrimSA.md_blind_choiceA | apply ErrnoNIPrimSA.md_blind_u16A | apply ErrnoNIPrimSA.md_blind_znoteA
              | apply ErrnoNIPrimSA.md_blind_zreportA | apply ErrnoNIPrimSA.md_blind_retA | apply ErrnoNIPrimSA.md_blind_hget_rawA ]
      | first [ exact ErrnoNIKitSA.nst_slotpA | apply ErrnoNIRSA.slotp_hlA ] ]
  | intros ? ? <- ].

Local Ltac mhstoreA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIKitSA.md_rel2_monoA;
      [ apply ErrnoNIPrimLiftSA.md_rel2_hstoreA
      | let d := fresh "d" in let N := fresh "N" in let HG := fresh "HG" in let g0 := fresh "g0" in
        let E0 := fresh "E0" in
        intros d [[N _] HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

Local Ltac mliftA L Post g e Ep := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ (ErrnoNIPrim.gnst g) Post);
    [ apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)); cbv beta;
      eapply ErrnoNIKit.sm_rel2_mono;
        [ eapply L
        | let H := fresh "H" in intros H; exact (conj I H)
        | let H := fresh "H" in intros ? [_ H]; exact H ]
    | apply ErrnoNIRSA.slotp_hlA
    | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (ErrnoNIPrimLiftSA.nst_hlinkA d _ e g N (H _ e eq_refl) Ep) ]
  | intros rr ? <- ].

Local Ltac zstepsA k := intros sc;
  unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all;
  destruct (k <=? 26)%N eqn:E; [discriminate E|]; cbv beta iota.

Lemma md_gzq_handleA :
  ErrnoNISA.md_rel2A eq ErrnoNISA.nstA
    (fun h d => ErrnoNISA.nstA d /\ (forall slot n g, h = Some (slot, n, g) -> ErrnoNIPrim.gnst g))
    (@ArmsGzqS.gzq_handle ModelA.PStateA AsanCtrl.aptr) (@ArmsGzqS.gzq_handle ModelA.PStateA AsanCtrl.aptr).
Proof.
  unfold ArmsGzqS.gzq_handle.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  destruct w as [[slot e]|]; cbv beta iota.
  - destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota.
    + destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota;
        apply ErrnoNIKitSA.md_rel2_retA; try reflexivity;
        intros d [N H]; (split; [exact N|]); intros s0 n0 g0 E0; try discriminate E0.
      injection E0 as <- <- <-. exact (ErrnoNIPrimLiftSA.nst_hlinkA d slot e g N (H slot e eq_refl) Ep).
    + apply ErrnoNIKitSA.md_rel2_retA; [reflexivity|]. intros d [N _]. split; [exact N| intros ? ? ? E0; discriminate E0].
  - apply ErrnoNIKitSA.md_rel2_retA; [reflexivity|]. intros d [N _]. split; [exact N| intros ? ? ? E0; discriminate E0].
Qed.

Local Ltac mgzqA := let h := fresh "h" in
  eapply ErrnoNIKitSA.md_rel2_bindA; [exact md_gzq_handleA | intros h ? <-];
  destruct h as [[[slot n] g]|]; cbv beta iota; [| mretA];
  eapply ErrnoNIKitSA.md_rel2_monoA with (P := fun d => ErrnoNISA.nstA d /\ ErrnoNIPrim.gnst g);
  [ | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (conj N (H _ _ _ eq_refl)) | exact (fun _ _ H => H) | exact (fun _ _ H => H) ];
  apply ErrnoNIPrimSA.md_rel2_splitA; intros G.

Section ArmsA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

Lemma ZSTEPS_errno_ok_52A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 52%N).
Proof. zstepsA 52%N. unfold ArmsGzqS.op_gz_tell. mgzqA. cbv zeta. mblindA. mretA. Qed.

Lemma ZSTEPS_errno_ok_54A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 54%N).
Proof. zstepsA 54%N. unfold ArmsGzqS.op_gz_eof. mgzqA. mblindA. mretA. Qed.

Lemma ZSTEPS_errno_ok_57A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 57%N).
Proof.
  zstepsA 57%N. unfold ArmsGzqS.op_gz_error. mgzqA. cbv zeta. mblindA.
  destruct (GzqS.gz_msgstr g); mblindA; mretA.
Qed.

Lemma ZSTEPS_errno_ok_53A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 53%N).
Proof.
  zstepsA 53%N. unfold ArmsGzqS.op_gz_offset. mgzqA.
  eapply (ErrnoNIKitSA.md_rel2_bindA eq eq ErrnoNISA.nstA (fun _ => ErrnoNISA.nstA)); [| intros ? ? <-].
  - destruct (GzqS.gz_valid g); [| mretA].
    eapply ErrnoNIKitSA.md_rel2_monoA;
      [ eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ True (fun _ => True)); [ | exact ErrnoNIKitSA.nst_slotpA | exact (fun _ _ => I)]
      | exact (fun _ H => H) | exact (fun _ _ H => H) | intros ? ? [H _]; exact H ].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. apply ErrnoNIQ.sq_offset.
  - mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_56A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 56%N).
Proof.
  zstepsA 56%N. unfold ArmsGzqS.op_gz_clearerr. mgzqA.
  eapply ErrnoNIKitSA.md_rel2_bindA.
  - eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ (ErrnoNIPrim.gnst g) ErrnoNIPrim.gnst); [ | exact ErrnoNIKitSA.nst_slotpA | exact (fun _ _ => G)].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
    eapply ErrnoNIKit.sm_rel2_mono; [eapply (ErrnoNIQ.sq_clearerr _ True g) | intros H; exact (conj I H) | intros ? [_ H]; exact H].
  - intros g1 ? <-.
    eapply ErrnoNIKitSA.md_rel2_bindA;
      [ eapply ErrnoNIKitSA.md_rel2_monoA;
          [ apply ErrnoNIPrimLiftSA.md_rel2_hstoreA
          | intros d [N HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
          | intros ? ? E0; exact E0 | intros ? ? H; exact H ]
      | intros ? ? <- ].
    mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_55A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 55%N).
Proof.
  zstepsA 55%N. unfold ArmsGzqS.op_gz_direct. mgzqA.
  eapply ErrnoNIKitSA.md_rel2_bindA.
  - eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ (ErrnoNIPrim.gnst g) (fun r => ErrnoNIPrim.gnst (snd r)));
      [ | exact ErrnoNIKitSA.nst_slotpA | exact (fun _ _ => G)].
    apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
    eapply ErrnoNIKit.sm_rel2_mono; [eapply (ErrnoNIQ.sq_direct _ True g) | intros H; exact (conj I H) | intros ? [_ H]; exact H].
  - intros [r g1] ? <-. cbv beta iota.
    eapply ErrnoNIKitSA.md_rel2_bindA;
      [ eapply ErrnoNIKitSA.md_rel2_monoA;
          [ apply ErrnoNIPrimLiftSA.md_rel2_hstoreA
          | intros d [N HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
          | intros ? ? E0; exact E0 | intros ? ? H; exact H ]
      | intros ? ? <- ].
    mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_51A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 51%N).
Proof.
  zstepsA 51%N. unfold ArmsGz4951S.op_gz_rewind. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
  mliftA ErrnoNIQ.sq_rewind (fun r : Z * gzst => ErrnoNIPrim.gnst (snd r)) g e Ep.
  destruct rr as [r g1]. cbv beta iota.
  mhstoreA. mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_50A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 50%N).
Proof.
  zstepsA 50%N. unfold ArmsGz4951S.op_gz_seek. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  do 3 mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
  mliftA ErrnoNIQ.sq_seek (fun r : Z * gzst => ErrnoNIPrim.gnst (snd r)) g e Ep.
  destruct rr as [r g1]. cbv beta iota.
  mhstoreA. mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_37A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 37%N).
Proof.
  zstepsA 37%N. unfold GzCfgArmsS.op_gz_buffer. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
  match goal with |- context [GzBufferS.gzbuffer_m g ?sz] =>
    pose proof (fun N => ErrnoNIQ.gnst_buffer g sz N) as GB; destruct (GzBufferS.gzbuffer_m g sz) as [r g1] eqn:Eb end.
  cbv beta iota. cbn [snd] in GB.
  eapply ErrnoNIKitSA.md_rel2_bindA.
  - eapply ErrnoNIKitSA.md_rel2_monoA; [apply ErrnoNIPrimSA.md_rel2_sethA | | exact (fun _ _ H => H) | exact (fun _ _ H => H)].
    intros d [N H]. split; [exact N|]. intros g0 E0. cbn in E0. injection E0 as <-.
    exact (GB (ErrnoNIPrimLiftSA.nst_hlinkA d slot e g N (H slot e eq_refl) Ep)).
  - intros ? ? <-. mblindA. mretA.
Qed.

Lemma ZSTEPS_errno_ok_38A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 38%N).
Proof.
  zstepsA 38%N. unfold GzCfgArmsS.op_gz_setparams. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  do 2 mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
  eapply ErrnoNIKitSA.md_rel2_bindA.
  - eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ (ErrnoNIPrim.gnst g) (fun r : Z * gzst => ErrnoNIPrim.gnst (snd r))).
    + apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. apply ErrnoNIQ.sq_setparams.
    + apply ErrnoNIRSA.slotp_hlA.
    + intros d [N H]. exact (ErrnoNIPrimLiftSA.nst_hlinkA d _ e g N (H _ e eq_refl) Ep).
  - intros [r g1] ? <-. cbv beta iota.
    eapply ErrnoNIKitSA.md_rel2_bindA.
    + eapply ErrnoNIKitSA.md_rel2_monoA; [apply ErrnoNIPrimSA.md_rel2_sethA | | exact (fun _ _ H => H) | exact (fun _ _ H => H)].
      intros d [[N _] HG]. split; [exact N|]. intros g0 E0. cbn in E0. injection E0 as <-. exact HG.
    + intros ? ? <-. mblindA. mretA.
Qed.

Lemma md_blind_extrasA : forall k, ErrnoNIPrimSA.md_blindA (@ZArmsD.gz_extrasD ModelA.PStateA AsanCtrl.aptr k).
Proof.
  induction k as [|k IH]; cbn [ZArmsD.gz_extrasD]; [apply ErrnoNIPrimSA.md_blind_retA|].
  apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_choiceA|]. intros c.
  apply ErrnoNIPrimSA.md_blind_bindA; [exact IH|]. intros t. apply ErrnoNIPrimSA.md_blind_retA.
Qed.

Lemma md_blind_modeDA : ErrnoNIPrimSA.md_blindA (@ZArmsD.gz_modeD ModelA.PStateA AsanCtrl.aptr).
Proof.
  unfold ZArmsD.gz_modeD.
  apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_choiceA|]. intros b.
  apply ErrnoNIPrimSA.md_blind_bindA; [apply ErrnoNIPrimSA.md_blind_choiceA|]. intros nx.
  apply ErrnoNIPrimSA.md_blind_bindA; [apply md_blind_extrasA|]. intros xs. cbv zeta. apply ErrnoNIPrimSA.md_blind_retA.
Qed.

Lemma md_rel2_tgetA : forall {B : Type} (k : DslZlibS.zt -> DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj B)
    (P : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> Prop) (R : B -> DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> Prop),
  (forall t e, k (DslZlibS.zt_set_errno t e) = k t) -> (forall t, ErrnoNISA.md_rel2A eq P R (k t) (k t)) ->
  ErrnoNISA.md_rel2A eq P R (DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) k)
    (DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) k).
Proof.
  intros B k P R Hk Hr.
  change (ErrnoNISA.md_rel2A eq P R (DslMonad.bindD DslMonad.getD (fun d => k (DState.d_t d)))
            (DslMonad.bindD DslMonad.getD (fun d => k (DState.d_t d)))).
  apply ErrnoNIKitSA.md_rel2_get_blindA; [intros d e; exact (Hk (DState.d_t d) e)|]. intros d.
  eapply ErrnoNIKitSA.md_rel2_monoA; [exact (Hr (DState.d_t d)) | intros d' [_ H]; exact H | auto | auto].
Qed.

Local Ltac mhputA KOK R := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIKitSA.md_rel2_monoA;
      [ apply (ErrnoNIPrimSA.md_rel2_hputA _ _ _ _ _ KOK)
      | let d := fresh "d" in let N := fresh "N" in let g0 := fresh "g0" in let E0 := fresh "E0" in
        intros d N; split; [exact N | intros g0 E0; injection E0 as <-; exact (R _ eq_refl)]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

  

  Lemma ZSTEPS_errno_ok_35A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 35%N).
  Proof.
    pose proof (ErrnoNIKillSA.zkill_gz_errno_okA (ModelA.amallocD RESV) ModelA.afreeD) as ZKGZ.
    zstepsA 35%N. unfold GzOpenArmS.op_gz_open. cbv beta zeta.
    eapply ErrnoNIKitSA.md_rel2_bindA;
      [ eapply ErrnoNIPrimSA.md_blind_rel2A; [apply ErrnoNIPrimSA.md_blind_cstrA | exact ErrnoNIKitSA.nst_slotpA] | intros pc ? <- ].
    destruct pc as [l|]; cbv beta iota zeta; [|mretA].
    eapply ErrnoNIKitSA.md_rel2_bindA;
      [ eapply ErrnoNIPrimSA.md_blind_rel2A; [apply md_blind_modeDA | exact ErrnoNIKitSA.nst_slotpA] | intros [mode rw] ? <- ].
    cbv beta iota.
    eapply ErrnoNIKitSA.md_rel2_bindA.
    - eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ True ErrnoNIQ.rok); [| exact ErrnoNIKitSA.nst_slotpA | exact (fun _ _ => I)].
      apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta. unfold GzOpenM.gzopen_m.
      eapply ErrnoNIKit.sm_rel2_mono; [eapply (ErrnoNIQ.sq_open_m _ True) | exact (fun H => H) | intros ? [_ H]; exact H].
    - intros r ? <-. apply ErrnoNIPrimSA.md_rel2_splitA. intros R.
      apply md_rel2_tgetA; [intros t e; reflexivity|]. intros t.
      mblindA.
      destruct r as [g|]; cbv beta iota; [|mretA].
      mhputA (ErrnoNIPrimSA.md_errno_ok_killDA (ModelA.amallocD RESV) ModelA.afreeD ZKGZ) R.
      mretA.
  Qed.

  Lemma ZSTEPS_errno_ok_36A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 36%N).
  Proof.
    pose proof (ErrnoNIKillSA.zkill_gz_errno_okA (ModelA.amallocD RESV) ModelA.afreeD) as ZKGZ.
    zstepsA 36%N. unfold GzCfgArmsS.op_gz_dopen. cbv beta zeta.
    mblindA.
    eapply (ErrnoNIKitSA.md_rel2_bindA eq eq ErrnoNISA.nstA (fun _ => ErrnoNISA.nstA)); [| intros fdo ? <-].
    - repeat first [ match goal with |- context [if ?c then _ else _] => destruct c end | mblindA | mretA
                   | progress cbv beta iota zeta ].
    - destruct fdo as [fd|]; cbv beta iota zeta; [|mretA].
      eapply ErrnoNIKitSA.md_rel2_bindA;
        [ eapply ErrnoNIPrimSA.md_blind_rel2A; [apply md_blind_modeDA | exact ErrnoNIKitSA.nst_slotpA] | intros [mode rw] ? <- ].
      cbv beta iota.
      eapply ErrnoNIKitSA.md_rel2_bindA.
      + eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ True ErrnoNIQ.rok); [| exact ErrnoNIKitSA.nst_slotpA | exact (fun _ _ => I)].
        apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)). cbv beta.
        eapply ErrnoNIKit.sm_rel2_mono; [eapply (ErrnoNIQ.sq_dopen _ True) | exact (fun H => H) | intros ? [_ H]; exact H].
      + intros r ? <-. apply ErrnoNIPrimSA.md_rel2_splitA. intros R.
        mblindA.
        destruct r as [g|]; cbv beta iota; [|mretA].
        mhputA (ErrnoNIPrimSA.md_errno_ok_killDA (ModelA.amallocD RESV) ModelA.afreeD ZKGZ) R.
        mretA.
  Qed.

End ArmsA.

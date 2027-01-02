(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzReadM GzRdOpsM GzGetsM GzReadFuel ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS StrError GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 ZArmsGenS ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From Stdlib Require Import ZArith NArith List Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIR ZArmsModelSA ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIKitLiftSA ErrnoNIKillSA ErrnoNIPrimLiftSA.
Open Scope Z_scope.

Local Ltac fsA HF := repeat first
  [ apply ZHookAgreeS.sm_fsim_ret
  | apply ZHookAgreeS.sm_fsim_zalloc; exact HF
  | apply ZHookAgreeS.sm_fsim_zfree; exact HF
  | apply ZHookAgreeS.sm_fsim_bind; [| intros ?]
  | match goal with
    | |- ZHookAgreeS.sm_fsim _ (if ?b then _ else _) _ => destruct b
    | |- ZHookAgreeS.sm_fsim _ (match ?x with _ => _ end) _ => destruct x
    end ].

Local Ltac difA := match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.

Local Ltac viaA L := eapply ErrnoNIKit.sm_rel2_mono; [eapply L | exact (fun H => H) | exact (fun _ H => H)].

Local Ltac sret_okA := apply ErrnoNIKit.sm_rel2_ret;
  first [ exact (fun H => H) | intros [HP HN]; split; [exact HP | first [exact HN | reflexivity]] ].

Section ReadFacts.
  Variable garb : Z -> Z -> Z.
  Variable strerror_m : Z -> list Z.
  Local Ltac step3A L1 L2 L3 := first
    [ apply ErrnoNIPrim.sm_rel2_same
    
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZHooksS.gh_errno _) _) _ =>
        apply ErrnoNIR.sr_absurd; intros [_ HA]; unfold ErrnoNIR.ag0 in HA; cbn [snd] in HA;
        match goal with E : negb (gz_again _ =? 0) = true |- _ => rewrite HA in E; discriminate E end end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sret _) _ => sret_okA end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (ZIface.sret _) _) _ => apply ErrnoNIR.sr_bind_ret end
    | difA
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) _ =>
        eapply (ErrnoNIKit.sm_rel2_bind _ (fun _ => False)); [apply ErrnoNIR.sr_load | intros ?] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (ZIface.sbind _ _) _ =>
        eapply ErrnoNIKit.sm_rel2_bind;
          [ first [ viaA ErrnoNIR.sr_error_h | viaA ErrnoNIR.sr_malloc | viaA ErrnoNIR.sr_free | viaA ErrnoNIR.sr_read | viaA ErrnoNIR.sr_init2 | viaA ErrnoNIR.sr_resetH
                  | viaA ErrnoNIR.sr_inflate | viaA L1 | viaA L2 | viaA L3 ]
          | intros ? ] end
    | match goal with |- ErrnoNIKit.sm_rel2 _ _ (match ?x with _ => _ end) _ => destruct x end
    | viaA L1 | viaA L2 | viaA L3
    | progress cbn [option_map fst snd]
    | match goal with |- context [match ?x with _ => _ end] => destruct x end ].
  Local Ltac stepA L1 L2 := step3A L1 L2 L2.

  Section Layer.
  Variable df : nat.
  Local Ltac opstepA L1 L2 L3 := first
    [ match goal with |- ErrnoNIKit.sm_rel2 (?P /\ ErrnoNIPrim.gnst ?g) _ (if negb (gz_mode ?g =? GZ_READ) then _ else _) _ =>
        let EM := fresh "EM" in destruct (negb (gz_mode g =? GZ_READ)) eqn:EM;
        [ sret_okA
        | apply negb_false_iff, Z.eqb_eq in EM;
          eapply (ErrnoNIKit.sm_rel2_mono (P /\ ErrnoNIR.ag0 g) (P /\ ErrnoNIPrim.gnst g) (fun r => P /\ ErrnoNIR.ag0 (snd r)) _);
          [ | intros [HP HN]; exact (conj HP (HN EM)) | intros r [HP HA]; exact (conj HP (fun _ => HA)) ] ] end
    | step3A L1 L2 L3 ].

  
  End Layer.
End ReadFacts.

Lemma slotp_hlA : forall w, ErrnoNIKitSA.slotpA (fun d => ErrnoNISA.nstA d /\ ErrnoNIPrimLiftSA.hlinkA w d).
Proof.
  intros w d1 d2 E [N H]. split; [exact (ErrnoNIKitSA.nst_slotpA d1 d2 E N)|].
  intros slot e Hw. rewrite <- E. exact (H slot e Hw).
Qed.

Local Ltac mretA := apply ErrnoNIKitSA.md_rel2_retA;
  [ reflexivity | first [ exact (fun d H => H) | intros d [H _]; exact H | intros d [[H _] _]; exact H ] ].

Local Ltac mhgetA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros ? ? <- ].

Local Ltac mhstoreA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIKitSA.md_rel2_monoA;
      [ apply ErrnoNIPrimLiftSA.md_rel2_hstoreA
      | let d := fresh "d" in let N := fresh "N" in let HG := fresh "HG" in let g0 := fresh "g0" in
        let E0 := fresh "E0" in
        intros d [[N _] HG]; split; [exact N | intros g0 E0; injection E0 as <-; exact HG]
      | let E0 := fresh "E0" in intros ? ? E0; exact E0
      | let H := fresh "H" in intros ? ? H; exact H ]
  | intros ? ? <- ].

Local Ltac mblindA := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply ErrnoNIPrimSA.md_blind_rel2A;
      [ first [ apply ErrnoNIPrimSA.md_blind_choiceA | apply ErrnoNIPrimSA.md_blind_boundedA | apply ErrnoNIPrimSA.md_blind_flagA
              | apply ErrnoNIPrimSA.md_blind_znoteA | apply ErrnoNIPrimSA.md_blind_zreportA | apply ErrnoNIPrimSA.md_blind_retA ]
      | first [ exact ErrnoNIKitSA.nst_slotpA | apply slotp_hlA ] ]
  | intros ? ? <- ].

Local Ltac mliftA g e Ep := eapply ErrnoNIKitSA.md_rel2_bindA;
  [ eapply (ErrnoNIKitLiftSA.zliftS_relA _ _ _ (ErrnoNIPrim.gnst g) (fun a => ErrnoNIPrim.gnst (snd a)));
    [ apply (proj2 (ErrnoNIKit.sm_errno_ok_rel2 _ _ _ _)); cbv beta;
      repeat match goal with |- ErrnoNIKit.sm_rel2 _ _ (if ?b then _ else _) _ => destruct b end;
      (eapply ErrnoNIKit.sm_rel2_mono;
        [ first [ eapply ErrnoNIR.sr_gzread | eapply ErrnoNIR.sr_gzfread | eapply ErrnoNIR.sr_gzgetc | eapply ErrnoNIR.sr_gzgetc_macro | eapply ErrnoNIR.sr_gzungetc
                | eapply ErrnoNIR.sr_gzgets ]
        | let H := fresh "H" in intros H; exact (conj I H)
        | let H := fresh "H" in intros ? [_ H]; exact H ])
    | apply slotp_hlA
    | let d := fresh "d" in let N := fresh "N" in let H := fresh "H" in
      intros d [N H]; exact (ErrnoNIPrimLiftSA.nst_hlinkA d _ e g N (H _ e eq_refl) Ep) ]
  | intros ? ? <- ].

Local Ltac mstepA := first
  [ match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.retD _) _ => mretA end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslPrimD.ret _) _ => mretA end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.bindD (DslPrimD.dsl_hget _ _) _) _ => mhgetA end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.bindD (ZArmsGen.hstore _ _ _ _) _) _ => mhstoreA end
  | match goal with |- context [if ?b then _ else _] => destruct b end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.bindD (ZHooksS.zliftS _ _ _ _) _) _ => fail 1 end
  | match goal with |- ErrnoNISA.md_rel2A eq ErrnoNISA.nstA _ (DslMonad.bindD (DslMonad.bindD _ _) _) _ =>
      eapply (ErrnoNIKitSA.md_rel2_bindA eq eq ErrnoNISA.nstA (fun _ => ErrnoNISA.nstA)); [ | intros ? ? <-] end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.bindD _ _) _ => mblindA end
  | match goal with |- ErrnoNISA.md_rel2A eq _ _ (match ?x with _ => _ end) _ => destruct x end
  | progress cbv beta iota zeta ].

Section ArmsA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  

  Lemma ZSTEPS_errno_ok_39A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 39%N).
  Proof.
    intros sc. unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
    destruct (39 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
    pose proof (ErrnoNIKillSA.zkill_gz_errno_okA (ModelA.amallocD RESV) ModelA.afreeD) as ZKGZ.
    pose proof (ErrnoNIPrimLiftSA.md_errno_ok_keepDA _ _ (ErrnoNIPrimSA.md_errno_ok_killDA _ _ ZKGZ)) as KEEP.
    unfold GzReadArmS.op_gz_read. cbv beta zeta.
    eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
    do 2 mblindA.
    destruct w as [[slot e]|]; cbv beta iota; [|mretA].
    destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
    destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
    mliftA g e Ep.
    repeat first
      [ match goal with |- ErrnoNISA.md_rel2A eq _ _ (DslMonad.bindD (ZArmsD.keepD _ _ _ _) _) _ =>
          eapply ErrnoNIKitSA.md_rel2_bindA; [apply KEEP | intros ? ? <-] end
      | match goal with |- ErrnoNISA.md_rel2A eq _ _ (ZArmsD.keepD _ _ _ _) _ => apply KEEP end
      | mstepA ].
  Qed.

Lemma ZSTEPS_errno_ok_40A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 40%N).
Proof.
  intros sc. unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
  destruct (40 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  do 3 mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mretA.
  mliftA g e Ep.
  repeat mstepA.
Qed.

Lemma ZSTEPS_errno_ok_41A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 41%N).
Proof.
  intros sc. unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
  destruct (41 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mretA.
  mliftA g e Ep.
  repeat mstepA.
Qed.

Lemma ZSTEPS_errno_ok_42A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 42%N).
Proof.
  intros sc. unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
  destruct (42 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  mblindA. cbv beta zeta.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota; try mretA.
  mliftA g e Ep.
  repeat mstepA.
Qed.

Lemma ZSTEPS_errno_ok_43A : forall sc, ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 43%N).
Proof.
  intros sc. unfold ErrnoNISA.md_errno_okA, ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
  destruct (43 <=? 26)%N eqn:E; [discriminate E|]. cbv beta iota.
  unfold GzGetsArmS.op_gz_gets. cbv beta zeta.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply (ErrnoNIPrimLiftSA.md_rel2_hgetA _ _ _ ErrnoNIKitSA.nst_slotpA) | intros w ? <-].
  mblindA.
  destruct w as [[slot e]|]; cbv beta iota; [|mretA].
  destruct (DslState.h_p e) as [o|] eqn:Ep; cbv beta iota; [|mretA].
  destruct o as [?|?|? ?|? ?|g|?]; cbv beta iota zeta; try mretA.
  mliftA g e Ep.
  repeat mstepA.
Qed.

End ArmsA.

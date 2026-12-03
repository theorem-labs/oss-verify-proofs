(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit ErrnoNIPrim ErrnoNID ZArmsD ZArmsGen
     ZArmsGenS ZArmsGenS48 ZArmsModelS.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ErrnoNIKit ErrnoNIPrim ErrnoNID ErrnoNIA ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIDSA ErrnoNIKitLiftSA ErrnoNIKillSA ErrnoNIPrimLiftSA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).
#[local] Abbreviation md_errno_okA := ErrnoNISA.md_errno_okA.
#[local] Abbreviation md_blindA := ErrnoNIPrimSA.md_blindA.

Section Lifts.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.

  
  Lemma zliftZC_relA : forall {A : Type} (req garb : Z -> Z -> Z) (m : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (P : DSA -> Prop),
    ErrnoNIKitSA.slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) (ZHooksS.zliftZC dmalloc dfree req garb m) (ZHooksS.zliftZC dmalloc dfree req garb m).
  Proof.
    intros A req garb m P HP. unfold ZHooksS.zliftZC. apply ErrnoNIKitSA.md_rel2_get_blindA; [intros d e; reflexivity|]. intros d.
    eapply ErrnoNIKitSA.md_rel2_monoA with (P := P) (RA := eq) (Q := fun _ => P); [| intros d' [_ H]; exact H| auto| auto].
    lazymatch goal with |- ErrnoNISA.md_rel2A _ _ _ (match ?t with _ => _ end) _ => destruct t as [[a g]| | |] end;
      try apply ErrnoNIKitSA.md_rel2_unrA.
    eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.replayD_relA; exact HP|]. intros [] [] _.
    eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.md_rel2_modify_blindA; [| exact HP]|].
    - split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
    - intros [] [] _. eapply ErrnoNIKitSA.md_rel2_bindA with (RA := eq) (Q := fun _ => P).
      + destruct (ZHooksS.has_deny (ZHooksD.zg_log g)).
        * apply ErrnoNIKitSA.md_rel2_modifyA. intros d1 d2 Hd He. apply ErrnoNIKitSA.derr_invA in Hd. rewrite Hd.
          split; [reflexivity| left; reflexivity].
        * apply ErrnoNIKitSA.md_rel2_retA; [reflexivity| auto].
      + intros [] [] _. apply ErrnoNIKitSA.md_rel2_retA; auto.
  Qed.

End Lifts.

Lemma bind_tget_eqA : forall {B : Type} (K : zt -> MDPA B) (d : DSA) (s : ModelA.PStateA),
  DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr zt zobj) K d s = K (d_t d) d s.
Proof. reflexivity. Qed.

Lemma bind_tput_eqA : forall {B : Type} (t : zt) (k : unit -> MDPA B) (d : DSA) (s : ModelA.PStateA),
  DslMonad.bindD (@DslPrimD.tput ModelA.PStateA AsanCtrl.aptr zt zobj t) k d s = k tt (sd_t d t) s.
Proof. reflexivity. Qed.

Definition tstepA {B : Type} (K : zt -> MDPA B) : Prop :=
  forall P : DSA -> Prop, ErrnoNIKitSA.slotpA P -> forall (t : zt) (e : Z) (d : DSA) (s : ModelA.PStateA), d_t d = t -> (zt_errno t = e \/ P d) ->
    ErrnoNIKit.teqR (ErrnoNIKit.excR (ErrnoNISA.mdleafA eq (fun _ => P))) (K t d s) (K (zt_set_errno t e) (ErrnoNIKitSA.feA e d) s).

Lemma md_blind_tget_genA : forall {B : Type} (K : zt -> MDPA B), tstepA K -> md_blindA (DslMonad.bindD DslPrimD.tget K).
Proof.
  intros B K H P HP d1 d2 s Hd He. apply ErrnoNIKitSA.derr_invA in Hd. set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  rewrite !bind_tget_eqA. change (d_t (ErrnoNIKitSA.feA e d1)) with (zt_set_errno (d_t d1) e).
  apply H; [exact HP| reflexivity|]. destruct He as [E|E]; [left; exact E| right; exact E].
Qed.

Lemma tstep_updA : forall {B : Type} (f : zt -> zt) (k : zt -> MDPA B),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blindA (k t)) ->
  tstepA (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k t)).
Proof.
  intros B f k Hf He Hk Hb P HP t e d s Hdt Hor. cbv beta. rewrite !bind_tput_eqA. cbv beta. rewrite Hf, Hk.
  apply (Hb t P HP); [reflexivity|].
  destruct Hor as [E|E]; [left; change (zt_errno (f t) = e); rewrite He; exact E| right; eapply HP; [| exact E]; reflexivity].
Qed.

Lemma tstep_writeA : forall {B : Type} (f : zt -> zt) (k : MDPA B),
  (forall t e, f (zt_set_errno t e) = f t) -> tstepA (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k)).
Proof.
  intros B f k Hf P HP t e d s Hdt Hor. cbv beta. rewrite !bind_tput_eqA. cbv beta. rewrite Hf.
  change (sd_t (ErrnoNIKitSA.feA e d) (f t)) with (sd_t d (f t)).
  apply ErrnoNIKit.teqR_refl. intros [|x]; cbn; [exact I|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply ErrnoNIKitSA.derr_reflA| left; reflexivity].
Qed.

Lemma tstep_match2A : forall {X Y B : Type} (G : zt -> X * Y) (K : X -> Y -> zt -> MDPA B),
  (forall t e, G (zt_set_errno t e) = G t) -> (forall x y, tstepA (K x y)) ->
  tstepA (fun t => match G t with (x, y) => K x y t end).
Proof.
  intros X Y B G K HG HK P HP t e d s Hdt Hor. cbv beta. rewrite HG. destruct (G t) as [x y].
  exact (HK x y P HP t e d s Hdt Hor).
Qed.

Lemma md_blind_tupdkA : forall {B : Type} (f : zt -> zt) (k : zt -> MDPA B),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blindA (k t)) ->
  md_blindA (DslMonad.bindD DslPrimD.tget (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k t))).
Proof. intros B f k Hf He Hk Hb. apply md_blind_tget_genA. apply tstep_updA; assumption. Qed.

Lemma md_blind_tputA : forall t : zt, md_blindA (@DslPrimD.tput ModelA.PStateA AsanCtrl.aptr zt zobj t).
Proof.
  intros t P HP. apply ErrnoNIKitSA.md_rel2_modifyA. intros d1 d2 Hd He. apply ErrnoNIKitSA.derr_invA in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [exact (ErrnoNIKitSA.derr_reflA (sd_t d1 t))| left; reflexivity].
Qed.

Lemma md_blind_zliftDA : forall (dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr)) (dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit) {A : Type}
    (req garb : Z -> Z -> Z) (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
  md_blindA (ZHooksD.zliftD dmalloc dfree req garb m).
Proof. intros dmalloc dfree A req garb m P HP. exact (ErrnoNIKitSA.zliftD_relA dmalloc dfree req garb m P HP). Qed.

Lemma md_blind_zliftZCA : forall (dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr)) (dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit) {A : Type}
    (req garb : Z -> Z -> Z) (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
  md_blindA (ZHooksS.zliftZC dmalloc dfree req garb m).
Proof. intros dmalloc dfree A req garb m P HP. exact (zliftZC_relA dmalloc dfree req garb m P HP). Qed.

Lemma md_errno_ok_hput_pokA : forall L kill kind p n, ErrnoNIPrimSA.kokA kill -> ErrnoNIPrim.pok p ->
  md_errno_okA (@DslPrimD.dsl_hput ModelA.PStateA AsanCtrl.aptr zt zobj L kill kind p n).
Proof.
  intros L kill kind p n Hk Hp. unfold ErrnoNISA.md_errno_okA.
  eapply ErrnoNIKitSA.md_rel2_monoA; [exact (ErrnoNIPrimSA.md_rel2_hputA L kill kind p n Hk)| | auto| auto].
  intros d H. split; [exact H| exact Hp].
Qed.

Lemma md_errno_ok_hstore_pokA : forall slot kind (p : zobj) n, ErrnoNIPrim.pok (Some p) ->
  md_errno_okA (@ZArmsGen.hstore ModelA.PStateA AsanCtrl.aptr slot kind p n).
Proof.
  intros slot kind p n Hp. unfold ErrnoNISA.md_errno_okA.
  eapply ErrnoNIKitSA.md_rel2_monoA; [exact (ErrnoNIPrimLiftSA.md_rel2_hstoreA slot kind p n)| | auto| auto].
  intros d H. split; [exact H| exact Hp].
Qed.

Lemma md_errno_ok_shrinkA : forall F : list (handle zobj) -> list (handle zobj),
  (forall hs i, nthN i (F hs) h_empty = nthN i hs h_empty \/ nthN i (F hs) h_empty = h_empty) ->
  md_errno_okA (@DslPrimD.modify ModelA.PStateA AsanCtrl.aptr zt zobj (fun d => sd_h d (F (d_h d)))).
Proof.
  intros F HF. unfold ErrnoNISA.md_errno_okA, DslPrimD.modify. apply ErrnoNIKitSA.md_rel2_modifyA. intros d1 d2 Hd He.
  apply ErrnoNIKitSA.derr_invA in Hd. set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [reflexivity|]. destruct He as [E|Hn]; [left; exact E| right].
  intros (i & g & Hg & Hm & Ha). cbn in Hg. destruct (HF (d_h d1) i) as [E|E]; rewrite E in Hg.
  - apply Hn. exists i, g. auto.
  - cbn in Hg. discriminate Hg.
Qed.

Ltac pok_tacA :=
  let g := fresh "g" in let E := fresh "E" in
  intros g E;
  first [ discriminate E
        | (unfold obj_of_kind in E; match type of E with context [if ?c then _ else _] => destruct c end; discriminate E) ].

Lemma md_errno_ok_keep_capDA : forall (dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr)) (dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit),
  ErrnoNIPrimSA.kokA (DslZlibDS.z_killS (@ZArmsD.zkillD_def ModelA.PStateA AsanCtrl.aptr dmalloc dfree) (@ZArmsD.zkillD_inf ModelA.PStateA AsanCtrl.aptr dmalloc dfree)
                                     (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr dmalloc dfree)) ->
  forall kind cap p, md_errno_okA (@ZArmsD.keep_capD ModelA.PStateA AsanCtrl.aptr dmalloc dfree kind cap p).
Proof.
  intros dmalloc dfree Hk kind cap p. unfold ZArmsD.keep_capD.
  destruct p as [|b p']; [apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA|]. cbv zeta.
  apply ErrnoNIKitSA.md_errno_ok_bindA; [apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_dupA| intros [bs|]].
  - apply ErrnoNIKitSA.md_errno_ok_bindA; [apply md_errno_ok_hput_pokA; [exact Hk| pok_tacA]| intros _].
    apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA.
  - apply ErrnoNIPrimSA.md_blind_errno_okA, ErrnoNIPrimSA.md_blind_retA.
Qed.

Ltac tsA :=
  repeat (cbv beta zeta;
    first [ (apply tstep_writeA; intros ? ?; reflexivity)
          | (apply tstep_updA; [intros ? ?; reflexivity| intros ?; reflexivity| intros ? ?; reflexivity| intros ?; ErrnoNIDSA.blA])
          | (apply tstep_match2A; [intros ? ?; reflexivity| intros ? ?])
          | (unfold zt_new_head) ]).

Ltac bla1A :=
  cbv beta;
  lazymatch goal with
  | |- md_blindA (DslMonad.bindD DslPrimD.tget _) =>
      first [ (apply ErrnoNIPrimSA.md_blind_tgetA; [intros ? ?; reflexivity| intros ?])
            | (apply ErrnoNIPrimSA.md_blind_tupdateA; [intros ? ?; reflexivity| intros ?; reflexivity])
            | (apply md_blind_tget_genA; tsA) ]
  | |- md_blindA (DslPrimD.tput _) => apply md_blind_tputA
  | |- md_blindA (ZHooksD.zliftD _ _ _ _ _) => apply md_blind_zliftDA
  | |- md_blindA (ZHooksS.zliftZC _ _ _ _ _) => apply md_blind_zliftZCA
  | |- md_blindA (ZArmsD.stageD _ _) => unfold ZArmsD.stageD
  | |- md_blindA (DslZlibDS.refuseD _ _) => unfold DslZlibDS.refuseD
  | |- md_blindA (ZArmsGen.hd_get _) => unfold ZArmsGen.hd_get
  | |- md_blindA (ZArmsGen.hd_put _ _) => unfold ZArmsGen.hd_put
  | |- md_blindA (ZArmsGen.hd_new _) => unfold ZArmsGen.hd_new
  | |- md_blindA (ZArmsGen.ib_put _ _) => unfold ZArmsGen.ib_put
  | |- md_blindA (ZArmsGen.hd_put_sync _ _) => unfold ZArmsGen.hd_put_sync
  | |- md_blindA (ZArmsGen.report_ihdr _ _ _) => unfold ZArmsGen.report_ihdr
  | |- md_blindA (ZArmsGen.note_msg _ _ _) => unfold ZArmsGen.note_msg
  | |- md_blindA (ZArmsGen.note_counters _ _ _) => unfold ZArmsGen.note_counters
  | |- _ => ErrnoNIDSA.bl1A
  end.

Ltac blaA := repeat bla1A.

Section ArmsA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  #[local] Abbreviation KILLAA := (DslZlibDS.z_killS (@ZArmsD.zkillD_def ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD)
                                    (@ZArmsD.zkillD_inf ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD) (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD)).

  Lemma killA_okA : ErrnoNIPrimSA.kokA KILLAA.
  Proof. exact (ErrnoNIPrimSA.md_errno_ok_killDA (ModelA.amallocD RESV) ModelA.afreeD (ErrnoNIKillSA.zkill_gz_errno_okA (ModelA.amallocD RESV) ModelA.afreeD)). Qed.

  
  Ltac eoa1A :=
    cbv beta;
    lazymatch goal with
    | |- md_errno_okA (DslMonad.bindD DslMonad.getD _) =>
        apply ErrnoNIDSA.md_errno_ok_getA; [intros ? ?; reflexivity| intros ?]
    | |- md_errno_okA (DslMonad.bindD DslPrimD.tget _) =>
        first [ (apply ErrnoNIDSA.md_errno_ok_tgetA; [intros ? ?; reflexivity| intros ?])
              | (apply ErrnoNIPrimSA.md_blind_errno_okA; solve [blaA]) ]
    | |- md_errno_okA (DslMonad.bindD _ _) => apply ErrnoNIKitSA.md_errno_ok_bindA; [| intros ?]
    | |- md_errno_okA (DslPrimD.mrep _ _) => apply ErrnoNIDSA.md_errno_ok_mrepA; intros ?
    | |- md_errno_okA (DslPrimD.dsl_hclear _ _) => apply ErrnoNIPrimSA.md_errno_ok_hclearA; exact killA_okA
    | |- md_errno_okA (DslPrimD.dsl_hdrop _ _ _) => apply ErrnoNIPrimLiftSA.md_errno_ok_hdropA; exact killA_okA
    | |- md_errno_okA (DslPrimD.dsl_hput _ _ _ _ _) => apply md_errno_ok_hput_pokA; [exact killA_okA| pok_tacA]
    | |- md_errno_okA (ZArmsGen.hstore _ _ _ _) => apply md_errno_ok_hstore_pokA; pok_tacA
    | |- md_errno_okA (ZArmsD.keepD _ _ _ _) => apply ErrnoNIPrimLiftSA.md_errno_ok_keepDA; exact killA_okA
    | |- md_errno_okA (ZArmsD.keep_capD _ _ _ _ _) => apply md_errno_ok_keep_capDA; exact killA_okA
    | |- md_errno_okA (DslPrimD.modify _) =>
        first [ (apply ErrnoNIPrimSA.md_blind_errno_okA; solve [blaA])
              | (apply md_errno_ok_shrinkA; intros ? ?; apply ErrnoNIA.nthN_forget_first) ]
    | |- md_errno_okA (ZArmsGen.want_def _ _ _ _) => unfold ZArmsGen.want_def
    | |- md_errno_okA (ZArmsGen.want_inf _ _ _ _) => unfold ZArmsGen.want_inf
    | |- md_errno_okA (if _ then _ else _) => ErrnoNIDSA.difA
    | |- md_errno_okA (match _ with _ => _ end) => ErrnoNIDSA.difA
    | |- md_errno_okA (let _ := _ in _) => cbv zeta
    | |- md_errno_okA _ => apply ErrnoNIPrimSA.md_blind_errno_okA; solve [blaA]
    end.

  Ltac eoaA := repeat eoa1A.

  
  Ltac loA k := intros sc; change (md_errno_okA (@ZArmsGen.z_stepD_all ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa k)); unfold ZArmsGen.z_stepD_all;
               cbv beta iota.

  
  
  
  Lemma ZSTEPS_errno_ok_28A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 28%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_sys_plan ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)). unfold SysArmsS.op_sys_plan. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_29A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 29%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_file_set ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)). unfold SysArmsS.op_file_set. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_30A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 30%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_file_get ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa)).
    unfold SysArmsS.op_file_get. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_31A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 31%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_file_unlink ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)). unfold SysArmsS.op_file_unlink. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_32A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 32%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_sys_stat ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)). unfold SysArmsS.op_sys_stat. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_33A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 33%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_fd_open ModelA.PStateA AsanCtrl.aptr (ModelA.amallocD RESV) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa)).
    unfold SysArmsS.op_fd_open. eoaA.
  Qed.

  Lemma ZSTEPS_errno_ok_34A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 34%N).
  Proof.
    intros sc. change (md_errno_okA (@SysArmsS.op_fd_close ModelA.PStateA AsanCtrl.aptr ModelA.psa_so ModelA.set_so_psa)). unfold SysArmsS.op_fd_close. eoaA.
  Qed.

  
  
  
  Lemma ZSTEPS_errno_ok_0A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 0%N).
  Proof. loA 0%N. unfold ZArmsGen.op_info_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_1A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 1%N).
  Proof. loA 1%N. unfold ZArmsGen.op_compress. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_2A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 2%N).
  Proof. loA 2%N. unfold ZArmsGen.op_uncompress. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_3A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 3%N).
  Proof. loA 3%N. unfold ZArmsGen.op_def_new. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_4A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 4%N).
  Proof. loA 4%N. unfold ZArmsGen.op_def_params_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_5A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 5%N).
  Proof. loA 5%N. unfold ZArmsGen.op_def_tune. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_6A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 6%N).
  Proof. loA 6%N. unfold ZArmsGen.op_def_setdict. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_7A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 7%N).
  Proof. loA 7%N. unfold ZArmsGen.op_def_getdict_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_8A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 8%N).
  Proof. loA 8%N. unfold ZArmsGen.op_def_header. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_9A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 9%N).
  Proof. loA 9%N. unfold ZArmsGen.op_def_prime. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_10A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 10%N).
  Proof. loA 10%N. unfold ZArmsGen.op_def_push_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_11A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 11%N).
  Proof. loA 11%N. unfold ZArmsGen.op_def_query. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_12A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 12%N).
  Proof. loA 12%N. unfold ZArmsGen.op_def_copy. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_13A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 13%N).
  Proof. loA 13%N. unfold ZArmsGen.op_def_reset_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_14A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 14%N).
  Proof. loA 14%N. unfold ZArmsGen.op_inf_new. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_15A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 15%N).
  Proof. loA 15%N. unfold ZArmsGen.op_inf_reset_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_16A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 16%N).
  Proof. loA 16%N. unfold ZArmsGen.op_inf_setdict. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_17A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 17%N).
  Proof. loA 17%N. unfold ZArmsGen.op_inf_getdict. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_18A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 18%N).
  Proof. loA 18%N. unfold ZArmsGen.op_inf_header. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_19A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 19%N).
  Proof. loA 19%N. unfold ZArmsGen.op_inf_prime. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_20A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 20%N).
  Proof. loA 20%N. unfold ZArmsGen.op_inf_push. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_21A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 21%N).
  Proof. loA 21%N. unfold ZArmsGen.op_inf_query_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_22A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 22%N).
  Proof. loA 22%N. unfold ZArmsGen.op_inf_sync_r2. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_23A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 23%N).
  Proof. loA 23%N. unfold ZArmsGen.op_inf_copy. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_24A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 24%N).
  Proof. loA 24%N. unfold ZArmsGen.op_inf_back. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_25A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 25%N).
  Proof. loA 25%N. unfold ZArmsGen.op_end. eoaA. Qed.

  Lemma ZSTEPS_errno_ok_26A : forall sc, md_errno_okA (ZArmsModelSA.ZSTEPSA RESV sc 26%N).
  Proof. loA 26%N. unfold ZArmsGen.op_checksum. eoaA. Qed.
End ArmsA.

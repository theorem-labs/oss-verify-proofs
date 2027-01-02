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
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation md_errno_ok := ErrnoNIKit.md_errno_ok.
#[local] Abbreviation md_blind := ErrnoNIPrim.md_blind.

 
 
 
Lemma bind_tget_eq : forall {B : Type} (K : zt -> MDP B) (d : DS) (s : PState),
  DslMonad.bindD (@DslPrimD.tget PState bptr zt zobj) K d s = K (d_t d) d s.
Proof. reflexivity. Qed.

Lemma bind_tput_eq : forall {B : Type} (t : zt) (k : unit -> MDP B) (d : DS) (s : PState),
  DslMonad.bindD (@DslPrimD.tput PState bptr zt zobj t) k d s = k tt (sd_t d t) s.
Proof. reflexivity. Qed.

 
Definition tstep {B : Type} (K : zt -> MDP B) : Prop :=
  forall P : DS -> Prop, ErrnoNIKit.slotp P -> forall (t : zt) (e : Z) (d : DS) (s : PState), d_t d = t -> (zt_errno t = e \/ P d) ->
    ErrnoNIKit.teqR (ErrnoNIKit.excR (ErrnoNIKit.mdleaf eq (fun _ => P))) (K t d s) (K (zt_set_errno t e) (ErrnoNIKit.fe e d) s).

Lemma md_blind_tget_gen : forall {B : Type} (K : zt -> MDP B), tstep K -> md_blind (DslMonad.bindD DslPrimD.tget K).
Proof.
  intros B K H P HP d1 d2 s Hd He. apply ErrnoNIKit.derr_inv in Hd. set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  rewrite !bind_tget_eq. change (d_t (ErrnoNIKit.fe e d1)) with (zt_set_errno (d_t d1) e).
  apply H; [exact HP| reflexivity|]. destruct He as [E|E]; [left; exact E| right; exact E].
Qed.

 
Lemma tstep_upd : forall {B : Type} (f : zt -> zt) (k : zt -> MDP B),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blind (k t)) ->
  tstep (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k t)).
Proof.
  intros B f k Hf He Hk Hb P HP t e d s Hdt Hor. cbv beta. rewrite !bind_tput_eq. cbv beta. rewrite Hf, Hk.
  apply (Hb t P HP); [reflexivity|].
  destruct Hor as [E|E]; [left; change (zt_errno (f t) = e); rewrite He; exact E| right; eapply HP; [| exact E]; reflexivity].
Qed.

 
Lemma tstep_write : forall {B : Type} (f : zt -> zt) (k : MDP B),
  (forall t e, f (zt_set_errno t e) = f t) -> tstep (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k)).
Proof.
  intros B f k Hf P HP t e d s Hdt Hor. cbv beta. rewrite !bind_tput_eq. cbv beta. rewrite Hf.
  change (sd_t (ErrnoNIKit.fe e d) (f t)) with (sd_t d (f t)).
  apply ErrnoNIKit.teqR_refl. intros [|x]; cbn; [exact I|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply ErrnoNIKit.derr_refl| left; reflexivity].
Qed.

 
Lemma tstep_match2 : forall {X Y B : Type} (G : zt -> X * Y) (K : X -> Y -> zt -> MDP B),
  (forall t e, G (zt_set_errno t e) = G t) -> (forall x y, tstep (K x y)) ->
  tstep (fun t => match G t with (x, y) => K x y t end).
Proof.
  intros X Y B G K HG HK P HP t e d s Hdt Hor. cbv beta. rewrite HG. destruct (G t) as [x y].
  exact (HK x y P HP t e d s Hdt Hor).
Qed.

 
Lemma md_blind_tupdk : forall {B : Type} (f : zt -> zt) (k : zt -> MDP B),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blind (k t)) ->
  md_blind (DslMonad.bindD DslPrimD.tget (fun t => DslMonad.bindD (DslPrimD.tput (f t)) (fun _ => k t))).
Proof. intros B f k Hf He Hk Hb. apply md_blind_tget_gen. apply tstep_upd; assumption. Qed.

 
Lemma md_blind_tput : forall t : zt, md_blind (@DslPrimD.tput PState bptr zt zobj t).
Proof.
  intros t P HP. apply ErrnoNIKit.md_rel2_modify. intros d1 d2 Hd He. apply ErrnoNIKit.derr_inv in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [exact (ErrnoNIKit.derr_refl (sd_t d1 t))| left; reflexivity].
Qed.

 
Lemma md_blind_zliftD : forall (dmalloc : Z -> Monad.M PState (option bptr)) (dfree : bptr -> Monad.M PState unit) {A : Type}
    (req garb : Z -> Z -> Z) (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
  md_blind (ZHooksD.zliftD dmalloc dfree req garb m).
Proof. intros dmalloc dfree A req garb m P HP. exact (ErrnoNIKit.zliftD_rel dmalloc dfree req garb m P HP). Qed.

Lemma md_blind_zliftZC : forall (dmalloc : Z -> Monad.M PState (option bptr)) (dfree : bptr -> Monad.M PState unit) {A : Type}
    (req garb : Z -> Z -> Z) (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
  md_blind (ZHooksS.zliftZC dmalloc dfree req garb m).
Proof. intros dmalloc dfree A req garb m P HP. exact (ErrnoNIKit.zliftZC_rel dmalloc dfree req garb m P HP). Qed.

 
Lemma md_errno_ok_hput_pok : forall L kill kind p n, ErrnoNIPrim.kok kill -> ErrnoNIPrim.pok p ->
  md_errno_ok (@DslPrimD.dsl_hput PState bptr zt zobj L kill kind p n).
Proof.
  intros L kill kind p n Hk Hp. unfold ErrnoNIKit.md_errno_ok.
  eapply ErrnoNIKit.md_rel2_mono; [exact (ErrnoNIPrim.md_rel2_hput L kill kind p n Hk)| | auto| auto].
  intros d H. split; [exact H| exact Hp].
Qed.

Lemma md_errno_ok_hstore_pok : forall slot kind (p : zobj) n, ErrnoNIPrim.pok (Some p) ->
  md_errno_ok (@ZArmsGen.hstore PState bptr slot kind p n).
Proof.
  intros slot kind p n Hp. unfold ErrnoNIKit.md_errno_ok.
  eapply ErrnoNIKit.md_rel2_mono; [exact (ErrnoNIPrim.md_rel2_hstore slot kind p n)| | auto| auto].
  intros d H. split; [exact H| exact Hp].
Qed.

 
Lemma md_errno_ok_shrink : forall F : list (handle zobj) -> list (handle zobj),
  (forall hs i, nthN i (F hs) h_empty = nthN i hs h_empty \/ nthN i (F hs) h_empty = h_empty) ->
  md_errno_ok (@DslPrimD.modify PState bptr zt zobj (fun d => sd_h d (F (d_h d)))).
Proof.
  intros F HF. unfold ErrnoNIKit.md_errno_ok, DslPrimD.modify. apply ErrnoNIKit.md_rel2_modify. intros d1 d2 Hd He.
  apply ErrnoNIKit.derr_inv in Hd. set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [reflexivity|]. destruct He as [E|Hn]; [left; exact E| right].
  intros (i & g & Hg & Hm & Ha). cbn in Hg. destruct (HF (d_h d1) i) as [E|E]; rewrite E in Hg.
  - apply Hn. exists i, g. auto.
  - cbn in Hg. discriminate Hg.
Qed.

Lemma nthN_forget_first : forall kind same (hs : list (handle zobj)) (i : N),
  nthN i (forget_first kind same hs) h_empty = nthN i hs h_empty \/ nthN i (forget_first kind same hs) h_empty = h_empty.
Proof.
  intros kind same hs. induction hs as [|x r IH]; intros i; cbn; [left; reflexivity|].
  destruct ((h_kind x =? kind) && match h_p x with Some o => same o | None => false end)%bool; cbn;
    destruct (i =? 0)%N; auto.
Qed.

 
Ltac pok_tac :=
  let g := fresh "g" in let E := fresh "E" in
  intros g E;
  first [ discriminate E
        | (unfold obj_of_kind in E; match type of E with context [if ?c then _ else _] => destruct c end; discriminate E) ].

 
Lemma md_errno_ok_keep_capD : forall (dmalloc : Z -> Monad.M PState (option bptr)) (dfree : bptr -> Monad.M PState unit),
  ErrnoNIPrim.kok (DslZlibDS.z_killS (@ZArmsD.zkillD_def PState bptr dmalloc dfree) (@ZArmsD.zkillD_inf PState bptr dmalloc dfree)
                                     (@ZArmsD.zkillD_gz PState bptr dmalloc dfree)) ->
  forall kind cap p, md_errno_ok (@ZArmsD.keep_capD PState bptr dmalloc dfree kind cap p).
Proof.
  intros dmalloc dfree Hk kind cap p. unfold ZArmsD.keep_capD.
  destruct p as [|b p']; [apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret|]. cbv zeta.
  apply ErrnoNIKit.md_errno_ok_bind; [apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_dup| intros [bs|]].
  - apply ErrnoNIKit.md_errno_ok_bind; [apply md_errno_ok_hput_pok; [exact Hk| pok_tac]| intros _].
    apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret.
  - apply ErrnoNIPrim.md_blind_errno_ok, ErrnoNIPrim.md_blind_ret.
Qed.

 
Ltac ts :=
  repeat (cbv beta zeta;
    first [ (apply tstep_write; intros ? ?; reflexivity)
          | (apply tstep_upd; [intros ? ?; reflexivity| intros ?; reflexivity| intros ? ?; reflexivity| intros ?; ErrnoNID.bl])
          | (apply tstep_match2; [intros ? ?; reflexivity| intros ? ?])
          | (unfold zt_new_head) ]).

 
Ltac bla1 :=
  cbv beta;
  lazymatch goal with
  | |- md_blind (DslMonad.bindD DslPrimD.tget _) =>
      first [ (apply ErrnoNIPrim.md_blind_tget; [intros ? ?; reflexivity| intros ?])
            | (apply ErrnoNIPrim.md_blind_tupdate; [intros ? ?; reflexivity| intros ?; reflexivity])
            | (apply md_blind_tget_gen; ts) ]
  | |- md_blind (DslPrimD.tput _) => apply md_blind_tput
  | |- md_blind (ZHooksD.zliftD _ _ _ _ _) => apply md_blind_zliftD
  | |- md_blind (ZHooksS.zliftZC _ _ _ _ _) => apply md_blind_zliftZC
  | |- md_blind (ZArmsD.stageD _ _) => unfold ZArmsD.stageD
  | |- md_blind (DslZlibDS.refuseD _ _) => unfold DslZlibDS.refuseD
  | |- md_blind (ZArmsGen.hd_get _) => unfold ZArmsGen.hd_get
  | |- md_blind (ZArmsGen.hd_put _ _) => unfold ZArmsGen.hd_put
  | |- md_blind (ZArmsGen.hd_new _) => unfold ZArmsGen.hd_new
  | |- md_blind (ZArmsGen.ib_put _ _) => unfold ZArmsGen.ib_put
  | |- md_blind (ZArmsGen.hd_put_sync _ _) => unfold ZArmsGen.hd_put_sync
  | |- md_blind (ZArmsGen.report_ihdr _ _ _) => unfold ZArmsGen.report_ihdr
  | |- md_blind (ZArmsGen.note_msg _ _ _) => unfold ZArmsGen.note_msg
  | |- md_blind (ZArmsGen.note_counters _ _ _) => unfold ZArmsGen.note_counters
  | |- _ => ErrnoNID.bl1
  end.

Ltac bla := repeat bla1.

 
 
 
Section ArmsA.
  Hypothesis ZKGZ : forall g, md_errno_ok (ZArmsD.zkillD_gzP g).

  #[local] Abbreviation KILLA := (DslZlibDS.z_killS (@ZArmsD.zkillD_def PState bptr raw_malloc raw_free)
                                    (@ZArmsD.zkillD_inf PState bptr raw_malloc raw_free) (@ZArmsD.zkillD_gz PState bptr raw_malloc raw_free)).

  Lemma killA_ok : ErrnoNIPrim.kok KILLA.
  Proof. exact (ErrnoNIPrim.md_errno_ok_killD raw_malloc raw_free ZKGZ). Qed.

   
  Ltac eoa1 :=
    cbv beta;
    lazymatch goal with
    | |- md_errno_ok (DslMonad.bindD DslMonad.getD _) =>
        apply ErrnoNID.md_errno_ok_get; [intros ? ?; reflexivity| intros ?]
    | |- md_errno_ok (DslMonad.bindD DslPrimD.tget _) =>
        first [ (apply ErrnoNID.md_errno_ok_tget; [intros ? ?; reflexivity| intros ?])
              | (apply ErrnoNIPrim.md_blind_errno_ok; solve [bla]) ]
    | |- md_errno_ok (DslMonad.bindD _ _) => apply ErrnoNIKit.md_errno_ok_bind; [| intros ?]
    | |- md_errno_ok (DslPrimD.mrep _ _) => apply ErrnoNID.md_errno_ok_mrep; intros ?
    | |- md_errno_ok (DslPrimD.dsl_hclear _ _) => apply ErrnoNIPrim.md_errno_ok_hclear; exact killA_ok
    | |- md_errno_ok (DslPrimD.dsl_hdrop _ _ _) => apply ErrnoNIPrim.md_errno_ok_hdrop; exact killA_ok
    | |- md_errno_ok (DslPrimD.dsl_hput _ _ _ _ _) => apply md_errno_ok_hput_pok; [exact killA_ok| pok_tac]
    | |- md_errno_ok (ZArmsGen.hstore _ _ _ _) => apply md_errno_ok_hstore_pok; pok_tac
    | |- md_errno_ok (ZArmsD.keepD _ _ _ _) => apply ErrnoNIPrim.md_errno_ok_keepD; exact killA_ok
    | |- md_errno_ok (ZArmsD.keep_capD _ _ _ _ _) => apply md_errno_ok_keep_capD; exact killA_ok
    | |- md_errno_ok (DslPrimD.modify _) =>
        first [ (apply ErrnoNIPrim.md_blind_errno_ok; solve [bla])
              | (apply md_errno_ok_shrink; intros ? ?; apply nthN_forget_first) ]
    | |- md_errno_ok (ZArmsGen.want_def _ _ _ _) => unfold ZArmsGen.want_def
    | |- md_errno_ok (ZArmsGen.want_inf _ _ _ _) => unfold ZArmsGen.want_inf
    | |- md_errno_ok (if _ then _ else _) => ErrnoNID.dif
    | |- md_errno_ok (match _ with _ => _ end) => ErrnoNID.dif
    | |- md_errno_ok (let _ := _ in _) => cbv zeta
    | |- md_errno_ok _ => apply ErrnoNIPrim.md_blind_errno_ok; solve [bla]
    end.

  Ltac eoa := repeat eoa1.

   
  Ltac lo k := intros sc; change (md_errno_ok (ZArmsGen.z_stepD_allP k)); unfold ZArmsGen.z_stepD_allP, ZArmsGen.z_stepD_all;
               cbv beta iota.

   
   
   
  Lemma ZSTEPS_errno_ok_28 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 28%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps)). unfold SysArmsS.op_sys_plan. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_29 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 29%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_file_set PState bptr ps_so set_so_ps)). unfold SysArmsS.op_file_set. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_30 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 30%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps)).
    unfold SysArmsS.op_file_get. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_31 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 31%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps)). unfold SysArmsS.op_file_unlink. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_32 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 32%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps)). unfold SysArmsS.op_sys_stat. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_33 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 33%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps)).
    unfold SysArmsS.op_fd_open. eoa.
  Qed.

  Lemma ZSTEPS_errno_ok_34 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 34%N).
  Proof.
    intros sc. change (md_errno_ok (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps)). unfold SysArmsS.op_fd_close. eoa.
  Qed.

   
   
   
  Lemma ZSTEPS_errno_ok_0 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 0%N).
  Proof. lo 0%N. unfold ZArmsGen.op_info_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_1 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 1%N).
  Proof. lo 1%N. unfold ZArmsGen.op_compress. eoa. Qed.

  Lemma ZSTEPS_errno_ok_2 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 2%N).
  Proof. lo 2%N. unfold ZArmsGen.op_uncompress. eoa. Qed.

  Lemma ZSTEPS_errno_ok_3 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 3%N).
  Proof. lo 3%N. unfold ZArmsGen.op_def_new. eoa. Qed.

  Lemma ZSTEPS_errno_ok_4 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 4%N).
  Proof. lo 4%N. unfold ZArmsGen.op_def_params_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_5 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 5%N).
  Proof. lo 5%N. unfold ZArmsGen.op_def_tune. eoa. Qed.

  Lemma ZSTEPS_errno_ok_6 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 6%N).
  Proof. lo 6%N. unfold ZArmsGen.op_def_setdict. eoa. Qed.

  Lemma ZSTEPS_errno_ok_7 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 7%N).
  Proof. lo 7%N. unfold ZArmsGen.op_def_getdict_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_8 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 8%N).
  Proof. lo 8%N. unfold ZArmsGen.op_def_header. eoa. Qed.

  Lemma ZSTEPS_errno_ok_9 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 9%N).
  Proof. lo 9%N. unfold ZArmsGen.op_def_prime. eoa. Qed.

  Lemma ZSTEPS_errno_ok_10 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 10%N).
  Proof. lo 10%N. unfold ZArmsGen.op_def_push_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_11 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 11%N).
  Proof. lo 11%N. unfold ZArmsGen.op_def_query. eoa. Qed.

  Lemma ZSTEPS_errno_ok_12 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 12%N).
  Proof. lo 12%N. unfold ZArmsGen.op_def_copy. eoa. Qed.

  Lemma ZSTEPS_errno_ok_13 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 13%N).
  Proof. lo 13%N. unfold ZArmsGen.op_def_reset_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_14 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 14%N).
  Proof. lo 14%N. unfold ZArmsGen.op_inf_new. eoa. Qed.

  Lemma ZSTEPS_errno_ok_15 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 15%N).
  Proof. lo 15%N. unfold ZArmsGen.op_inf_reset_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_16 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 16%N).
  Proof. lo 16%N. unfold ZArmsGen.op_inf_setdict. eoa. Qed.

  Lemma ZSTEPS_errno_ok_17 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 17%N).
  Proof. lo 17%N. unfold ZArmsGen.op_inf_getdict. eoa. Qed.

  Lemma ZSTEPS_errno_ok_18 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 18%N).
  Proof. lo 18%N. unfold ZArmsGen.op_inf_header. eoa. Qed.

  Lemma ZSTEPS_errno_ok_19 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 19%N).
  Proof. lo 19%N. unfold ZArmsGen.op_inf_prime. eoa. Qed.

  Lemma ZSTEPS_errno_ok_20 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 20%N).
  Proof. lo 20%N. unfold ZArmsGen.op_inf_push. eoa. Qed.

  Lemma ZSTEPS_errno_ok_21 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 21%N).
  Proof. lo 21%N. unfold ZArmsGen.op_inf_query_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_22 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 22%N).
  Proof. lo 22%N. unfold ZArmsGen.op_inf_sync_r2. eoa. Qed.

  Lemma ZSTEPS_errno_ok_23 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 23%N).
  Proof. lo 23%N. unfold ZArmsGen.op_inf_copy. eoa. Qed.

  Lemma ZSTEPS_errno_ok_24 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 24%N).
  Proof. lo 24%N. unfold ZArmsGen.op_inf_back. eoa. Qed.

  Lemma ZSTEPS_errno_ok_25 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 25%N).
  Proof. lo 25%N. unfold ZArmsGen.op_end. eoa. Qed.

  Lemma ZSTEPS_errno_ok_26 : forall sc, md_errno_ok (ZArmsModelS.ZSTEPS sc 26%N).
  Proof. lo 26%N. unfold ZArmsGen.op_checksum. eoa. Qed.
End ArmsA.

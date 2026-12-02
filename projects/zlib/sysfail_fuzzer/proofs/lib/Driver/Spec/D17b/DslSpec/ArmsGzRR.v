(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS GzOIPre GzWriteRun GzPut_m GzqM GzRunS GzRunNoWf GzqRun GzCompRunNoWf GzWriteRunNoWf GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzErrorS StrError GzCompRunPf.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen OIdef ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.
Import ListNotations ITree.Exc.
Open Scope Z_scope.
Unset Lia Cache.

Local Lemma grants_le_ticks es : (ZLiftFacts.nZA es <= GzRunS.gz_ntick es)%nat.
Proof. induction es as [|[b r|t|b] es IH]; cbn; lia. Qed.

Local Lemma reqs_of_run {A} n j (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R :
  GzRunNoWf.gz_runL_nowf n j ZHooksD.G0 m own R -> ZArmsFactsR.log_reqsNS n ZHooksD.G0 m.
Proof.
  intros H t sc cf sy er a gh' E.
  destruct (GzRunNoWf.gz_runS_of_runL_nowf _ _ _ _ _ _ H (ZHooksS.mkGS t sc cf sy er []) eq_refl)
    as (v & gh & EV & _ & _ & _ & _ & Hn & HQ & _).
  rewrite E in EV. injection EV as <- <-. split.
  - eapply Forall_impl; [|exact HQ]. intros [b r|tk|b]; cbn; auto.
  - pose proof (grants_le_ticks (ZHooksS.gs_log gh')). lia.
Qed.

Local Lemma clearerr_reqs g : OIdef.OI_D (ZO_gz g) ->
  ZArmsFactsR.log_reqsNS 0 ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g).
Proof.
  intros HO. eapply reqs_of_run. apply GzqRun.gzclearerr_run_nowf.
  - exact (proj2 (proj2 (proj1 (OIdef.OI_D_gz g) HO))).
  - apply Permutation_refl.
Qed.



Local Lemma zero_ready g : GzWriteRun.gz_wokw g ->
  GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0
    (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (GzStateS.gz_blks g)
    (fun r k => GzWriteRun.gz_wokw (snd r) /\ Permutation (GzStateS.gz_blks (snd r)) k /\
                (fst r = -1 \/ GzStateS.gz_size (snd r) <> 0)).
Proof.
  intros W. unfold GzWrite_m.gz_zero_m.
  eapply (GzRunNoWf.gz_runL_bind_nowf 7 7 1 1) with
    (R1 := fun r k => GzWriteRun.gz_wokw (snd r) /\ Permutation (GzStateS.gz_blks (snd r)) k /\
                       (fst r = -1 \/ GzStateS.gz_size (snd r) <> 0)); [lia| |].
  - destruct (GzStateS.gz_size g =? 0) eqn:SZ.
    + apply Z.eqb_eq in SZ. eapply (GzRunNoWf.gz_runL_weaken_nowf 7 7 7 7); [lia|lia| |exact (GzCompRunNoWf.init_runL6_nowf g W SZ)].
      intros r k ((Wr & Pr & _) & D & _). split; [exact Wr|]. split; [exact Pr|]. tauto.
    + apply Z.eqb_neq in SZ. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|].
      split; [exact W|]. split; [apply Permutation_refl|right; exact SZ].
  - intros [z g1] kept (W1 & P1 & D). cbn [fst snd] in W1, P1, D. cbv beta iota.
    destruct (z =? -1) eqn:Z1.
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|]. exact (conj W1 (conj P1 (or_introl eq_refl))).
    + apply Z.eqb_neq in Z1. assert (NZ : GzStateS.gz_size g1 <> 0) by tauto.
      eapply (GzRunNoWf.gz_runL_weaken_nowf 1 1 1 1); [lia|lia| |].
      2: { eapply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntz 1 1);
           [exact GzCompRunPf.ntz_le1|exact (GzCompRunNoWf.zero_rest_nowf g1 kept W1 NZ P1)]. }
      intros r k (Wr & Pr & _ & EQ & _). split; [exact Wr|]. split; [exact Pr|right; rewrite EQ; exact NZ].
Qed.

Local Lemma putc_reqs g a c : (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  ZArmsFactsR.log_reqsNS 9 ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c).
Proof.
  intros HW. eapply (reqs_of_run 9 9 _ (GzStateS.gz_blks g) (fun _ _ => True)).
  unfold GzPut_m.gzputc_m. destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
  2: { apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I]. }
  assert (W : GzWriteRun.gz_wokw g) by
    (apply HW; unfold GzPut_m.gz_guard_w in GW; apply andb_true_iff in GW as [GM _]; apply Z.eqb_eq; exact GM).
  pose proof W as (_ & HA & _).
  eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 9 9); [lia| apply GzWriteRunNoWf.gz_error_none_runL_nowf; [exact HA|apply Permutation_refl]|].
  intros g1 kept [P1 ->]. pose proof (GzErrorRun.gz_error_m_wokw g GzStateS.Z_OK None None W) as W1.
  set (g0 := GzStateS.gz_error_m g GzStateS.Z_OK None None) in *.
  assert (BS : GzWrite_m.byte_list [c mod 256]).
  { constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia|constructor]. }
  destruct (GzStateS.gz_skip g0 =? 0).
  - eapply (GzRunNoWf.gz_runL_weaken_nowf 8 8 9 9) with (R := fun _ _ => True); [lia|lia|intros; exact I|].
    eapply (GzRunNoWf.gz_runL_bind_nowf 0 0 8 8) with (R1 := fun r k => r = (0,g0) /\ k = kept);
      [lia|apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|split; reflexivity]|].
    intros r k [-> ->]. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1|intros; exact I|].
    eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0); [lia| |].
    + apply GzWriteRunNoWf.gz_write_runL_nowf; [exact W1|lia|change (1 <= 1); lia|exact BS].
    + intros [put g3] k _. cbv beta iota. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
  - eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 1 1); [lia| |].
    + eapply GzRunNoWf.gz_runL_perm_nowf; [exact P1| |exact (zero_ready g0 W1)].
      intros r k k' P (Wr & Pr & D). exact (conj Wr (conj (perm_trans Pr P) D)).
    + intros [z g2] k (W2 & P2 & D). cbv beta iota. cbn [fst snd] in W2, P2, D.
      destruct (z =? -1) eqn:E.
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
      * apply Z.eqb_neq in E. assert (NZ : GzStateS.gz_size g2 <> 0) by tauto.
        eapply (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0); [lia| |].
        -- eapply GzWriteRunNoWf.runL_ext_nowf.
           2: { exact (GzWriteRunNoWf.write_k_runL_nowf g2 a [c mod 256] 1 k W2 NZ ltac:(lia) ltac:(change (1 <= 1); lia) BS P2). }
           intros hk. rewrite GzWriteRunNoWf.Q1.write_k_eq by lia.
           rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
        -- intros [put g3] k' _. cbv beta iota. apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|exact I].
Qed.

Section RGz.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop) (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1) (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)) (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop} {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop} {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p,q,n)::X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RS := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Local Ltac frame_at k := pose proof (CL_r CL k ltac:(lia)) as CLr.
Local Ltac atom := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (GzPutArmsS.gz_hstore _ _ _ _) _ _ => unfold GzPutArmsS.gz_hstore; gropen
  | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
  | _ => gratom_prim end.
Local Ltac call_at bound req :=
  let k := gproom_k in
  eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF bound _ _ req _ _ (k - bound));
  [lia|eapply (cl_LROOM_mono CL); [|eassumption]; lia].
Local Ltac rest bound req := gpchain ltac:(idtac; call_at bound req) frame_at atom.

Theorem arm46_RkO E (w : dstate (P1 * P2) zt zobj) k : 9 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RS E w (@GzPutArmsS.op_gz_putc S1 P1 malloc1 free1 get1 set1) (@GzPutArmsS.op_gz_putc S2 P2 malloc2 free2 get2 set2)
    (fun w' a b => a = b /\ LROOM (length (d_blocks w')) (k - 9)).
Proof.
  intros HK HR HO. pose proof RSimD.Lz_req as HLz. unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of.
  eapply RSDat_bind_roomR; [exact (dsl_hget_Rk _ _ _ _ _ _ _ k E w GzOIPre.oiE (GzOIPre.oiE_OKH _ HO) GzOIPre.oiE_empty HR)|].
  intros w1 v HR1 Ha. destruct v as [[slot e]|]; [|cbv beta iota; gpchain gpnoR frame_at atom].
  destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|]; try solve [cbv beta iota; gpchain gpnoR frame_at atom].
  pose proof (GzOIPre.gz_wokw_of_OI_D g (GzOIPre.OI_D_of_oiE e g Hp Ha)) as HW.
  cbv beta iota. gpchain ltac:(idtac; lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzPut_m.gzputc_m hk ?g ?a ?c)) _ _ => call_at 9 (putc_reqs g a c HW) end) frame_at atom.
Qed.

Theorem arm56_RkO E (w : dstate (P1 * P2) zt zobj) k : 0 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RS E w (@ArmsGzqS.op_gz_clearerr S1 P1 malloc1 free1 get1 set1) (@ArmsGzqS.op_gz_clearerr S2 P2 malloc2 free2 get2 set2)
    (fun w' a b => a = b /\ LROOM (length (d_blocks w')) k).
Proof.
  intros HK HR HO. pose proof RSimD.Lz_req as HLz. unfold ArmsGzqS.op_gz_clearerr, ArmsGzqS.gzq_handle.
  apply RSDat_bind_cps. eapply RSDat_bind_roomR; [exact (dsl_hget_Rk _ _ _ _ _ _ _ k E w GzOIPre.oiE (GzOIPre.oiE_OKH _ HO) GzOIPre.oiE_empty HR)|].
  intros w1 v HR1 Ha. destruct v as [[slot e]|]; [|cbv beta iota; gpchain gpnoR frame_at atom].
  destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|]; try solve [cbv beta iota; gpchain gpnoR frame_at atom].
  pose proof (GzOIPre.OI_D_of_oiE e g Hp Ha) as HG.
  cbv beta iota. rest 0 (clearerr_reqs g HG).
Qed.
End RGz.

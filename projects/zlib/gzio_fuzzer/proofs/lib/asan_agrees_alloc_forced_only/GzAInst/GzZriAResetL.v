(* SPDX-License-Identifier: MIT *)
(** * GzAInst.GzZriAResetL — inflateReset's call contract [ireset_specA] at the LIGHT relation on gzio's ASan image,
      zlib 1.4

    [ireset_specA_okAL]: GzIA/IA_CallsReset's [ireset_specA] at IInstance's light relation over asegs
    ([IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr]), IInstance's [i_tin] / [i_tout] (both 0) and [iblocks], for a
    model whose inflateReset is the identity (PlainE0/GzInst/GzModelsL's [gm_i_reset]; [GIRESETL]).
    The run and the cell recasts are GzAInst/GzZriAReset's (the same memory: the full relation zriA is this light
    memory at IRealS's state type); only the model side differs: the handle stays, the totals are 0 by definition. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require IA_Init14S IR14_WW IR14_ResetW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Zh_kit Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiEnd GiReset2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzZriAReset.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section ResetAL.
Context {DS Cl : Type}.
Variable gops : gz_ops (@M GSt) gptr DS gptr.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
(** the model's reset is the light instance's: the identity (GzModelsL's gm_i_reset) *)
Hypothesis GIRESETL : forall i, gi_reset gops i = i.
Variable env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> GSt -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable reset_stack : Z.
Hypothesis STK_RESET : 144 + RT_STACK <= reset_stack.
Hypothesis Hlaws : env_laws asegs gaddr env frame client.
Hypothesis HlawA : law_A_keep gaddr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).

Local Notation zriL := (IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr).

Lemma raL_owned_chunk : forall O S, owned_in gaddr O [(S, S + 112)] ->
  exists pS nS, In (pS, nS) O /\ gaddr pS <= S /\ S + 112 <= gaddr pS + nS.
Proof.
  intros O S OW. unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  cbn [fst snd] in H1, H2. unfold fp_of in Hin. apply in_map_iff in Hin as ([p n] & E & Hpn). cbn [fst snd] in E.
  injection E as <- <-. exists p, n. split; [exact Hpn|]. lia.
Qed.

Lemma raL_outside_owned : forall O W x, owned_in gaddr O W -> outside (fp_of gaddr O) x -> outside W x.
Proof.
  intros O W. induction W as [|[a b] W IH]; intros x OW Ho; [exact I|].
  apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) OW]. cbn [fst snd] in H1, H2.
  split; [| exact (IH x OW Ho)].
  pose proof (GzCall.outside_mem _ _ _ x Hin Ho). lia.
Qed.

Lemma raL_keeps : forall (Σ : rts RT) O (sp : word) Kx Wr m m' c s,
  kx_off gaddr O sp Kx -> Forall (fun pn => In (gaddr (fst pn), snd pn) (rt_live RT Σ)) O -> disj_all Wr Kx ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) Wr m m' -> frame c s s m m' sp [] ->
  keeps asegs Kx m m'.
Proof using Hlaws.
  intros Σ O sp Kx Wr m m' c s HK HL DJ PR FR x Hx.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  destruct (GzCall.not_outside_in _ _ Hx) as (a & b & Hin & Hab).
  unfold kx_off in HK. unfold disj_all in DJ. rewrite Forall_forall in HK, DJ.
  pose proof (DJ _ Hin) as Dab. cbn [fst snd] in Dab.
  assert (E : m' x = m x).
  { destruct (HK _ Hin) as [OW|H]; cbn [fst snd] in *.
    - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
      cbn [fst snd] in H1, H2. unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p k] & Epk & Hpk).
      cbn [fst snd] in Epk. injection Epk as <- <-. rewrite Forall_forall in HL. pose proof (HL _ Hpk) as Hl.
      cbn [fst snd] in Hl. apply PR.
      + right; right; left. exists (gaddr p), k. split; [exact Hl| lia].
      + exact (ra_outside_of_disjoint Wr a (b - a) (bv_unsigned x) Dab ltac:(lia)).
    - apply (Labove c s s m m' sp [] x FR); [lia| exact I]. }
  split; [exact E|]. unfold wview. rewrite E. exact (fun H => H).
Qed.

Theorem ireset_specA_okAL :
  ireset_specA gops reset_stack gaddr zriL IInstance.i_tin IInstance.i_tout IInstance.iblocks env frame
    cl_live cl_frames RT nstep.
Proof using All.
  unfold ireset_specA, call_contract_A.
  intros O S ni ai no ao i p1 p2 Kx DJ OWS SEPI SPOS S8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf.
  intros Henv (ZH & ZR & -> & KO) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  rewrite gret_mret, GIRESETL.
  pose proof Hlaws as (Lmi & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LOR & SPT & SPA).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  unfold ZSTREAM_SIZE in DJ, OWS, SEPI.
  unfold IInstance.iblocks, IInstance.GI_STATE_SIZE in *.
  set (A := gaddr i) in *.
  unfold IInstance.zriG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  destruct (raL_owned_chunk (O ++ [(i, 7176)]) S OWS) as (pS & nS & HpS & G1 & G2).
  assert (ING : In (gaddr pS, nS) (rt_live RT Σ)) by (rewrite Forall_forall in Hlive; exact (Hlive (pS, nS) HpS)).
  assert (INA : In (A, 7176) (rt_live RT Σ)).
  { rewrite Forall_forall in Hlive. apply (Hlive (i, 7176)). apply in_or_app. right. left. reflexivity. }
  pose proof (af_live_range RT AF Σ m (gaddr pS) nS HART ING) as (Sg0 & SgR & SgI).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. unfold fp_of in HAL. rewrite map_app in HAL. apply Forall_app in HAL.
  destruct HAL as [_ HALi]. cbn [map fst snd] in HALi. pose proof (Forall_inv HALi) as A8. cbn [fst] in A8.
  cbn [fp_of map fst snd] in SEPI. pose proof (Forall_inv SEPI) as SA0. cbn [fst snd] in SA0.
  assert (SEG : S + 112 <= 0x10000 \/ ZA_SEGTOP <= S).
  { unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  pose proof (ra_post31_scalW asegs m S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 GA) as RC.
  pose proof (ra_tail_split asegs m A vwas padT GT) as RTl.
  pose proof (ra_strm_in m S ni ai 0 no ao 0 p1 p2 A jdt jrs ZH ZQ) as ST.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp.
  pose proof (IR14_ResetW.inflateReset_proofW14 RT AF MSET) as WP0. unfold IR14_ResetW.inflateReset_cpsW14 in WP0.
  specialize (WP0 Σ (pin PMc mo0) ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 F fc m S A (gaddr pS) nS 16180 0 ni ai 0 no ao 0 p1 p2
                (jdt ++ le8 (wz 0) ++ jrs) padT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo
                (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) eq_refl Htp ST RC RTl ltac:(lia) INA ING A8
                G1 G2 S8 SEG SA0 HART MI ST0 LOW ltac:(lia) SPT SPA).
  eapply implMA_ret_cps; [eapply cps_conseq; [exact WP0| | intros c' H; exact H]|].
  { intros c0 E. subst c0. exact HAp. }
  intros c' H. destruct (asta_unpin RT Σ PMc mo0 _ c' H) as [HA' Ho'].
  split; [exact Ho'|].
  exists Σ. split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity|
    split; [lia| exact (live_keep_refl gaddr _ _)]]]]]].
  apply (asta_true RT Σ PMc) in HA'.
  apply (asta_mono RT Σ (fun _ => True) _ _ c' HA').
  intros ms (m' & RS & AFT & WMm & PRES & (j20 & ST') & GA' & TL' & AGm).
  destruct RS as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & F' & ->).
  pose proof AFT as (ART' & MI' & STK').
  assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                  aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                  outside (fp_of gaddr (O ++ [(i, 7176)])) (bv_unsigned a) -> m' a = m a).
  { intros a Hc _ Hout. apply PRES; [exact Hc|].
    pose proof (raL_outside_owned _ _ _ OWS Hout) as H1. cbn [outside] in H1.
    assert (HinA : In (A, A + 7176) (fp_of gaddr (O ++ [(i, 7176)]))).
    { unfold fp_of. rewrite map_app. apply in_or_app. right. cbn [map fst snd]. left. reflexivity. }
    pose proof (GzCall.outside_mem _ _ _ _ HinA Hout) as H2.
    cbn [outside]. split; [tauto| split; [exact H2| exact I]]. }
  destruct (HlawA Σ Σ c s m (O ++ [(i, 7176)]) sp tp lo s m m' (O ++ [(i, 7176)]) sp Henv HART (Z.le_refl _) Henv HART
              AGR WMm MI' STK') as [Henv' Fr'].
  assert (KP : keeps asegs Kx m m').
  { apply (raL_keeps Σ (O ++ [(i, 7176)]) sp Kx [(S, S + 112); (A, A + 7176)] m m' c s KO Hlive); [| exact PRES| exact Fr'].
    unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H1 H2]. split; [exact H1|].
    cbn [fp_of map fst snd disjoint_from] in H2. split; [exact (proj1 H2)| exact I]. }
  pose proof (ra_scalW_post31 asegs m' S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 GA') as GA2.
  pose proof (IA_Init14S.ia14_tail_recast asegs m' A vwas padT TL') as GT2.
  unfold IA_Init14S.ir14_strm4 in ST'. apply Zh_kit.rw_cells_app in ST' as [PUB' PRIV'].
  cbn [cells_size csize Nat.add OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zlib_iface.zs_pub] in PRIV'.
  split.
  - unfold gz_post. do 18 eexists.
    split; [reflexivity|]. split; [exact Hfc|].
    split; [exact (conj Henv' (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
    split; [exact Fr'|]. split; [exact KP|].
    split; [apply bv_eq; vm_compute; reflexivity|].
    split; [reflexivity|].
    split.
    { exists p1, p2. exact PUB'. }
    unfold IInstance.zriG, gi_repG, gi_stateG. split.
    + exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split; [exact GA2| exact GT2].
    + exists (le4 (wz 0) ++ firstn 4 j20), (skipn 12 j20). exact PRIV'.
  - exact AFT.
Qed.

End ResetAL.

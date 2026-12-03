(*           (    4a,           ): tree T's AsanNodesMaxVA (        ) with every statement unchanged; the proofs
   of set_reg_unfold12 / set_reg_with_ss12 / set_pc_with_ss12 are new tactic proofs (definitional unfolding);
   T's replay Require and its table are not in this text. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk ShapeAlgU2 SpinAlgU2 AgentLib AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesAux. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanMaxVA.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanTailLift.                           
Unset Lia Cache.
Local Instance asanreflect_fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.PropExec.FPState := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS.PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma set_reg_unfold12 : forall (cs : acs) n e,
  set_reg cs n e = with_ss cs (mk_ss (s_pc (a_ss cs)) (sr_upd (s_regs (a_ss cs)) n e) (s_know (a_ss cs)) (s_next (a_ss cs))).
Proof.
  intros; reflexivity.
Qed.
Lemma set_reg_with_ss12 : forall (cs : acs) s n e,
  set_reg (with_ss cs s) n e = with_ss cs (mk_ss (s_pc s) (sr_upd (s_regs s) n e) (s_know s) (s_next s)).
Proof.
  intros; reflexivity.
Qed.
Lemma set_pc_with_ss12 : forall (cs : acs) s p,
  set_pc (with_ss cs s) p = with_ss cs (mk_ss p (s_regs s) (s_know s) (s_next s)).
Proof.
  intros; reflexivity.
Qed.

Lemma mv_post6_ss : forall (cs : acs) p n1 e1 n2 e2 n3 e3 n4 e4 n5 e5 n6 e6,
  set_pc (set_reg (set_reg (set_reg (set_reg (set_reg (set_reg cs n1 e1) n2 e2) n3 e3) n4 e4) n5 e5) n6 e6) p =
  with_ss cs (mk_ss p (sr_upd (sr_upd (sr_upd (sr_upd (sr_upd (sr_upd (s_regs (a_ss cs)) n1 e1) n2 e2) n3 e3) n4 e4)
                         n5 e5) n6 e6) (s_know (a_ss cs)) (s_next (a_ss cs))).
Proof.
  intros; reflexivity.
Qed.

Section NodesMaxVA.
  Variable SEGS : list Segment.
  Variable VT : list Segment.   (*                     the run's tail (the vDSO pair) *)
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : APS.LaunchFs.
  Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.
  Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  (* [comment removed for export] *)
  Hypothesis Xmv : 0 < x_maxva A /\ x_maxva A + 180 < 2 ^ 64.
  Hypothesis CODE : forall i, (i < 45)%nat ->
    fetch_word SEGS (Z_to_bv 64 (x_maxva A + 4 * Z.of_nat i)) = Some (nth i MAXVA_WORDS W0).

  #[local] Notation Hv := (AsanNodesAux.Hv A).
  #[local] Notation lazy_cover_vis := (AsanNodesAux.lazy_cover_vis SEGS A LIMIT SINV argH FS0 HULL_ok).
  #[local] Notation H_off_segments_vis := (AsanNodesAux.H_off_segments_vis SEGS A SEGS_in_hull).

  (*                    (OPEN 3): the statement is over the RUN's list SEGS ++ VT; the proof is new (own work), in the
     method of AsanNodesStartX.x_sound_envscan: the block (AsanMaxVA.maxva_block) runs on the Hv-restricted state,
     carried by AsanTailLift.srz_msteps_restricted_T_tl; the post state's registers from maxva_post. *)
  Lemma regs_ok_ext_mv : forall E sr (R1 R2 : bvmap 5 word),
    regs_ok E sr R1 -> (forall r, getr R2 r = getr R1 r) -> regs_ok E sr R2.
  Proof using . intros E sr R1 R2 H1 H2 r. rewrite H2. apply H1. Qed.

  Lemma pc_set_pc_mv : forall X p, pc (set_pc X p) = p.
  Proof using . intros X p. unfold set_pc, pc. rewrite a_ss_with_ss. reflexivity. Qed.

  Local Ltac onereg_mv r n P :=
    destruct (bv_eqb r n) eqn:Q;
    [ unfold bv_eqb in Q; apply Z.eqb_eq in Q; apply bv_eq in Q; subst r; rewrite P;
      repeat first [rewrite getr_same by reg_neq_tac | rewrite getr_other by reg_neq_tac]; reflexivity
    | assert (r <> n) by (intros ->; rewrite bv_eqb_refl in Q; discriminate); clear Q ].

  Theorem x_sound_maxva : x_stmt SEGS VT A nx0 LIMIT SINV argH FS0 XMaxVA.
  Proof using CODE HULL_ok SEGS_in_hull SEGS_wx SINV_frame VT_nx Xmv.
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold summary_maxva in Hn.
    destruct (Z.eqb (x_maxva A) 0 || negb (Z.eqb (pc cs) (x_maxva A)))%bool eqn:Hpc; [discriminate|].
    apply orb_false_iff in Hpc as [_ Hpc]. apply negb_false_iff in Hpc. apply Z.eqb_eq in Hpc.
    destruct (xlo (kn cs) (reg cs 10)) as [lo|] eqn:Hlo; [|discriminate].
    destruct (xhi (kn cs) (reg cs 10)) as [hi|] eqn:Hhi; [|discriminate].
    destruct (Z.leb TWO46 lo && Z.ltb hi TWO47)%bool eqn:Hb; [|discriminate].
    apply andb_prop in Hb as [Hb1 Hb2]. apply Z.leb_le in Hb1. apply Z.ltb_lt in Hb2.
    injection Hn as <-.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    pose proof (xlo_sound SEGS E _ (kn cs) (reg cs 10) lo HK Hlo) as L.
    pose proof (xhi_sound SEGS E _ (kn cs) (reg cs 10) hi HK Hhi) as U.
    pose proof (reg_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 10 HC ltac:(lia)) as H10.
    replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : bv 5) in H10 by (apply bv_eq; reflexivity).
    destruct Xmv as (Xm0 & Xm1).
    set (H2 := Hv E cs model).
    set (ms := mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VT))).
    edestruct (maxva_block SEGS (x_maxva A) (conj (Z.lt_le_incl _ _ Xm0) Xm1) CODE R (mrestrict H2 FULL)
                 (seg_rom (SEGS ++ VT))) as (R' & Hms & Hpost).
    { rewrite H10. unfold TWO46, TWO47 in *. lia. }
    unfold cfg_of. fold ms.
    assert (Hms' : msteps SEGS (restrict H2 ms)
                     (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VT)))).
    { unfold ms. rewrite restrict_mkst, Hpc. exact Hms. }
    apply (srz_msteps_restricted_T_tl SEGS H2 (H_off_segments_vis E cs model) SEGS_wx VT VT_nx (allowA A E cs)
             ms _ model T (lazy_cover_vis E cs R FULL model HC) (A_wf_allowA' A E cs)
             (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) Hms').
    intros model' Hinv' Hsame Hclean.
    change (unrestrict H2 (ms_mem ms) (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VT))))
      with (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (munrestrict H2 FULL (mrestrict H2 FULL)) (seg_rom (SEGS ++ VT))).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS.AsanNodesAux.munrestrict_mrestrict.
    specialize (Hk E R' FULL model' (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
    rewrite pc_set_pc_mv, Hpc in Hk. unfold MAXVA_LEN, cfg_of in Hk.
    apply Hk; [| apply (same_but_materialized_frame _ _ Hsame)].
    cbn [fold_left MAXVA_POST fst snd].
    rewrite mv_post6_ss.
    eapply cs_ok_frame; [exact SINV_frame | exact HC | exact Hsame | exact Hinv' | | reflexivity
                        | exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | intros; reflexivity].
    cbn [s_regs mk_ss].
    pose proof (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) as HR.
    destruct Hpost as (P10 & P11 & P12 & P13 & P14 & P15 & Poth).
    eapply regs_ok_ext_mv.
    - repeat (eapply regs_ok_set_n; [| lia | reflexivity]). exact HR.
    - intros r. rewrite !edenot_lit.
      replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : bv 5) by (apply bv_eq; reflexivity).
      replace (Z_to_bv 5 (Z.of_nat 11)) with (11%bv : bv 5) by (apply bv_eq; reflexivity).
      replace (Z_to_bv 5 (Z.of_nat 12)) with (12%bv : bv 5) by (apply bv_eq; reflexivity).
      replace (Z_to_bv 5 (Z.of_nat 13)) with (13%bv : bv 5) by (apply bv_eq; reflexivity).
      replace (Z_to_bv 5 (Z.of_nat 14)) with (14%bv : bv 5) by (apply bv_eq; reflexivity).
      replace (Z_to_bv 5 (Z.of_nat 15)) with (15%bv : bv 5) by (apply bv_eq; reflexivity).
      onereg_mv r (10%bv : bv 5) P10. onereg_mv r (11%bv : bv 5) P11. onereg_mv r (12%bv : bv 5) P12.
      onereg_mv r (13%bv : bv 5) P13. onereg_mv r (14%bv : bv 5) P14. onereg_mv r (15%bv : bv 5) P15.
      rewrite (Poth r) by assumption.
      repeat (rewrite getr_other by assumption). reflexivity.
  Qed.
End NodesMaxVA.

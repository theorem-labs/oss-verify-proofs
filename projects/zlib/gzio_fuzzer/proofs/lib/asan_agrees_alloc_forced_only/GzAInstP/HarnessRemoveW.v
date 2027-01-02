(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require A.D_iface A.D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzRel Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodes GzH.GzioHarness GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt GzInst.GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzA.KitA GzA.ImplMA GzA.GzContractsA GzA.WalkA GzA.RzCPSI GzA.ImplMAW GzA.GzContractsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAH.HarnessProP GzAH.HarnessEpiP GzAH.MuslSysA GzAH.MuslSysW GzAH.TrapK GzAH.MuslBridgeMF GzAH.TrapUnlinkMF GzAH.HarnessBridgeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzEnvA GzAInst.GzObsA GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInstP.HarnessMkA GzAInstP.HarnessMkW.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** [sysAW] with the node's step (the refinement's progress premise at the node) handed to the machine part. *)
Lemma sysAW_pf : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) (j : nat) s
    (Q : B -> GSt -> config -> Prop) c (P : list bool -> config -> Prop),
  ((exists rsp mo' evs, gnstepAW n (cfg_model c) rsp mo' evs) -> cpsI asegs (eq c) P) ->
  (forall w c', P w c' -> exists rsp mo1, gnstepAW n (cfg_model c) rsp mo1 []
      /\ (if fs_refusable n (cfg_model c) then refused n (cfg_model c) rsp = hd false w else True)
      /\ obsF mo1 (cfg_model c') /\ forall a, dec rsp = Some a -> implMAWk asegs gnstepAW obsF j (k a) s Q c') ->
  implMAWk asegs gnstepAW obsF ((if fs_refusable n (cfg_model c) then 1 else 0) + j) (mbind (msys n dec) k) s Q c.
Proof.
  intros B n dec k j s Q c P H1 H2 [Hu Hp].
  assert (Hex : exists rsp mo' evs, gnstepAW n (cfg_model c) rsp mo' evs).
  { pose proof (prog_free_ebind_l _ _ _ _ _ Hp) as Hp1. unfold msys, enode in Hp1. cbn [prog_free] in Hp1.
    destruct Hp1 as [Hex _]. exact Hex. }
  exact (sysAW n dec k j s Q c P (H1 Hex) H2 (conj Hu Hp)).
Qed.

(** The harness's name is a plain name lps's unlinkat takes (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAInstP/HarnessRemoveA's two facts, here so that the
    word form does not import the forced-only bridges). *)
Lemma name_upathW : upath_ok (bytes_of GZIO_NAME).
Proof. split; [vm_compute; discriminate|]. split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.

Lemma name_nzW : ~ In (Z_to_bv 8 0) (bytes_of GZIO_NAME).
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

(** unlinkat(name, 0) never answers -EISDIR at the may-fail
    instance.  Its plain answers are 0 or -ENOENT (GzH/GzioNodesFO's [unlink_res_fo] declines an implied
    directory and a name an open descriptor holds), and its injected refusals are [fs_errs] of the node
    ([unlinkat_errnos]), none of them EISDIR.  So the EISDIR retry of [remove_path] is never run here. *)
Lemma unlink0_not_eisdirW : forall p mo rsp mo1, nstep (NUnlinkat p false) mo rsp mo1 [] ->
  rsp <> mkEffect (errno_ret 21) [] [].
Proof.
  intros p mo rsp mo1 H ->.
  apply nstep_mf_iff in H as [H | (_ & (e & He & Ee & _ & _))].
  - apply GzioNodesFO.nstep_fo_unlinkat in H. unfold GzioNodesFO.unlink_res_fo in H. cbv beta iota zeta in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      cbv beta iota in H; try discriminate H; apply Ok_inj in H as (E & _ & _);
      apply (f_equal (dec_rz zero_ok)) in E; vm_compute in E; discriminate E.
  - vm_compute in He.
    repeat (destruct He as [<- | He];
            [apply (f_equal (dec_rz zero_ok)) in Ee; vm_compute in Ee; discriminate Ee |]).
    destruct He.
Qed.

Section RemoveInstW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).
Context {CE__ : Ceiling} {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as gzops *)
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable emit : list Z -> M GSt unit.

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The refusal bit's conjunct of [trap_wd], read as [implMAWk_sys] reads it. *)
Lemma bit_of_wd : forall n mo rsp w w',
  (if fs_refusable n mo then refused n mo rsp = hd false w /\ w' = tl w else w' = w) ->
  (if fs_refusable n mo then refused n mo rsp = hd false w else True).
Proof. intros n mo rsp w w'. destruct (fs_refusable n mo); [intros [H _]; exact H | intros _; exact I]. Qed.

(** GzAH/HarnessBridgeW's [remove_stmtMW] at the may-fail ASan instance. *)
Theorem gA_remove_stmtMW : remove_stmtMW GOPS (hzops emit) gaddr genvA gframeA clA_live clA_frames RT gnstepAW.
Proof.
  intros O P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMAWk _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (E0 & BN & (ve & ENO)). subst a0.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  rewrite Esp in HA.
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  pose proof BN as (BP0 & BP1 & _). change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in BP1.
  assert (EUP : bv_unsigned (wz P) = P) by (apply unsigned_lit; lia).
  (* the post, at remove's return to the harness *)
  assert (POST : forall (s' : GSt) (rr : Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP RT Σ usp Pfp m m' -> (forall x, Pfp x -> D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4) ->
      wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo usp -> ART RT Σ m' ->
      (exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom asegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' EN' HA3.
    unfold QQ. exists Σ. split.
    - eapply asta_mono; [exact HA3|]. intros ms <-. split.
      + exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|]. split.
        { split; [| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))].
          apply (genvA_state_p c s s' m' O sp tp lo); [| exact GF' | exact Ep].
          split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
          split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
          split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
          split; [exact CO|]. split; [exact FO|].
          apply (ACP_lib RT Σ usp Pfp m m' ACm LB). intros x Hx Hp. exact (lib_not_errno x Hx (HPf _ Hp)). }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & _).
              apply Ho1. pose proof (HPf _ Hp) as H1. unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A. lia.
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split; [apply keeps_nil | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the errno cell and the stack writes of the walks after the traps *)
  assert (ERRA : D_defs.ERRNO_A + 4 <= SEGTOP_A) by (unfold D_defs.ERRNO_A, D_defs.TP_A, SEGTOP_A; lia).
  assert (ENOT : rw_cells asegs m (bv_unsigned tp + -164) [C4 ve])
    by (rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO; unfold TP_A; exact ENO).
  assert (ARTm : forall (m' : mem) L, ART RT Σ m -> munch [(L, usp); (TP_A + -164, TP_A + -164 + 4)] m m' ->
            wmono asegs m m' -> lo <= L -> ART RT Σ m').
  { intros m' L HA0 MU WM HL. apply (af_frame RT AF Σ m m' L HA0); [ul| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
    split; [| exact I]. intros Hr. apply Ha. right; left. apply A.D_clx.client_static_intro. unfold TP_A in Hr. lia. }
  assert (ARTs : forall (m' : mem) L, ART RT Σ m -> munch [(L, usp)] m m' -> wmono asegs m m' -> lo <= L -> ART RT Σ m').
  { intros m' L HA0 MU WM HL. apply (af_frame RT AF Σ m m' L HA0); [ul| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [intros Hr; apply Ha; left; ul| exact I]. }
  (* errno answers at both unlinkats: remove returns -1 with errno set *)
  assert (ERRP : forall (e : Z) (m3 : mem) (c3 : config)
                   (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F6 : bvmap 5 word),
      munch [(usp + -32, usp); (TP_A + -164, TP_A + -164 + 4)] m m3 -> wmono asegs m m3 -> mem_inv asegs m3 ->
      rw_cells asegs m3 (TP_A + -164) [C4 (wz e)] -> stk asegs m3 lo usp ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                F6 (ret_pc ra) fc None m3 (seg_rom asegs))) c3 ->
      QQ (- e) s c3).
  { intros e m3 c3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 MU3 WM3 MI3 ER3 ST3 HA3.
    apply (POST s (- e) m3 c3 (wz (-1)) (fun x => TP_A + -164 <= x < TP_A + -164 + 4)
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_munch2 RT AF Σ m m3 usp lo (usp + -32) usp _ _ ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU3)).
    - intros x H. unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in H. lia.
    - exact WM3.
    - exact MI3.
    - exact ST3.
    - exact (ARTm m3 (usp + -32) ART0 MU3 WM3 ltac:(ul)).
    - exists (wz e). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER3. exact ER3.
    - exact HA3. }
  assert (Ens : forall ms e, nretA ms e = nretA ms (strip e)).
  { intros ms e. change (nret ms e = nret ms (strip e)). symmetry. apply nret_strip. }
  assert (Hde : forall e, 1 <= e <= 4095 -> dec_rz zero_ok (mkEffect (errno_ret e) [] []) = Some (- e)).
  { intros e He. unfold dec_rz. change (mkEffect (errno_ret e) [] []) with (mkEffectU (errno_ret e) [] [] [] [] []).
    cbv beta iota. rewrite errno_of_errno_ret by lia. reflexivity. }
  (* the model: remove_path, its first unlinkat: one bit when it may refuse at the call's model *)
  unfold remove_path. cbn [h_unlinkat hzops gbind gret gzops].
  apply (bindW (bit_of RM_NODE cf) 0); [apply Nat.add_0_r|].
  unfold g_unlinkat. apply getW. cbv zeta.
  destruct (unlink_guard s (bytes_of GZIO_NAME) (0 =? AT_REMOVEDIR)) eqn:G1; [apply unrW|].
  change (0 =? AT_REMOVEDIR) with false in *.
  replace (bit_of RM_NODE cf)
    with ((if fs_refusable (NUnlinkat (bytes_of GZIO_NAME) false) (cfg_model cf) then 1 else 0) + 0)%nat
    by (unfold bit_of, RM_NODE; rewrite ?Nat.add_0_r; reflexivity).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  change HW_REMOVE with E_REMOVE in HAp.
  pose proof (rmA_entry usp P ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m) as W1.
  lazymatch type of W1 with evt asegs (eq ?Y) ?X =>
    assert (W1' : forall ms, eq X ms -> evt asegs (eq Y) ms) by (intros ms <-; exact W1);
    set (msT1 := Y) in * end.
  clear W1.
  apply (sysAW_pf _ _ _ 0 s _ cf (trap_wd RT Σ (NUnlinkat (bytes_of GZIO_NAME) false) mo0 msT1)).
  { intros (rsp & mo' & evs & Hst0).
    eapply cps_cpsI; [eapply cps_conseq; [exact (asta_evt' RT AF Σ _ _ _ (pin_mat_stable PMc mo0 MST) W1') |
                                          intros c0 <-; exact HAp | intros c' H; exact H]|].
    apply cpsI_of_each. intros c1 Hc1.
    apply (trap_unlinkMW RT AF ARTW Σ PMc mo0 msT1 c1 (bytes_of GZIO_NAME) false Hc1).
    - unfold msT1, at_node. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact name_nzW|]. split; [reflexivity|].
      change (areg (MSsvc (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (-100)) (wz P) (wz 0) a3 a4 a5 a6 (wz 35) s2 s3 s4 s5
                              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbb900) (wz 35) fc None m (seg_rom asegs)) 11)
        with (wz P).
      rewrite EUP. split; [exact BN|]. pose proof (bytes_at_below asegs m P (bytes_of GZIO_NAME ++ [Z_to_bv 8 0]) MI BN ltac:(intros Hn; apply app_eq_nil in Hn; destruct Hn as [_ Hn]; discriminate Hn)) as BB. rewrite length_app in BB. cbn [length] in BB. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.UTOP in BB. lia.
    - exact name_upathW.
    - exact (proj2 (proj2 Hst0)). }
  intros w c' (eff & mo1 & w' & Hst & Hbit & Ho & HA1).
  exists (strip eff), mo1. split; [exact Hst|]. split; [exact (bit_of_wd _ _ _ _ _ Hbit)|]. split; [exact Ho|].
  intros v Hd.
  rewrite Ens in HA1. pose proof (asta_pin RT Σ _ _ c' HA1) as HA1p.
  destruct (unlink_answersW _ _ _ _ _ (proj1 (proj2 Hst))) as [Er | (e & He & Er)]; rewrite Er in Hd, HA1p.
  - (* 0: the file removed *)
    assert (Hd0 : dec_rz zero_ok (mkEffect (wz 0) [] []) = Some 0) by reflexivity.
    rewrite Hd0 in Hd. injection Hd as <-. replace (0 =? 0) with true by reflexivity.
    apply (bindW 0 0); [reflexivity|]. apply updW. cbv beta.
    set (s' := set_ghost (gs_fds s) (unlink_fs (gs_fs s) (bytes_of GZIO_NAME) false) s).
    rewrite nretA_svc, mkR_set_a0 in HA1p. change (wz 0xbb900 + Z_to_bv 64 4)%bv with (wz 0xbb904) in HA1p.
    eapply (retAW RT AF 0 s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
    { intros ms <-. exact (rm_ok usp lo P ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                             fc m STK0 LOI ltac:(lia) ltac:(ul) MI). }
    intros c3 Hc3. cbv beta.
    apply retW.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU3 & WM3 & MI3 & ST3)) & Hc3').
    rewrite <- Esp in Hc3'.
    assert (GK : ghost_keep s s') by (unfold s'; exact (ghost_keep_unlinkat _ false s G1)).
    apply (POST s' 0 m3 c3 (wz 0) (fun _ => False) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
             (gfd_ok_keep s s' GK GF) eq_refl GK
             (ACP_munch_low RT AF Σ m m3 usp lo (usp - 16) usp ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU3)).
    + intros x [].
    + exact WM3.
    + exact MI3.
    + exact ST3.
    + exact (ARTs m3 (usp - 16) ART0 MU3 WM3 ltac:(ul)).
    + exists ve. apply (rw_cells_agree_nw asegs m m3 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply MU3. cbn [outside]. split; [| exact I]. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. ul.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* an errno *)
    rewrite (Hde e He) in Hd. injection Hd as <-. replace (- e =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite nretA_svc, mkR_set_a0, errno_ret_wz in HA1p. change (wz 0xbb900 + Z_to_bv 64 4)%bv with (wz 0xbb904) in HA1p.
    destruct (Z.eq_dec e 21) as [-> | Hne].
    + (* EISDIR: model never answers it at unlinkat(name, 0) ([unlink0_not_eisdirW]), so the rmdir retry
         is never run, and the remove reads the first unlinkat's bit only ([bit_of RM_NODE]) *)
      exfalso. exact (unlink0_not_eisdirW _ _ _ _ (proj1 (proj2 Hst)) Er).
    + (* any other errno: no retry; remove returns -1 with errno set *)
      eapply (retAW RT AF (- e) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
      { intros ms <-. exact (rm_err1 usp lo P e ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                               t5 t6 F fc m ve STK0 LOI ltac:(lia) ltac:(ul) He Hne ENOT
                               ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI). }
      intros c3 Hc3. cbv beta.
      replace (- e =? - EISDIR_N) with false by (symmetry; apply Z.eqb_neq; unfold EISDIR_N; lia).
      apply retW.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                           & u5 & u6 & F6 & ->) & MU3 & WM3 & MI3 & ER3 & ST3)) & Hc3').
      rewrite EUT in MU3, ER3. rewrite <- Esp in Hc3'.
      exact (ERRP e m3 c3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 MU3 WM3 MI3 ER3 ST3 (asta_true RT _ _ _ _ Hc3')).
Qed.

End RemoveInstW.

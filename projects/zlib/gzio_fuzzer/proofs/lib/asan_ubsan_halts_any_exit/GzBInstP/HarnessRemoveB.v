(* SPDX-License-Identifier: MIT *)
(** * GzBInstP.HarnessRemoveB — the harness's remove at the combined instance (the musl bridges)

    GzBH/HarnessEpiP's REMOVE (musl's remove on the harness's name) at the combined instance (GzBInst/GzEnvB's genvA and
    gframeA, GzBInst/GzObsB's gnstepA, GzInst/GzSt's gzops and hzops): the model's remove_path (g_unlinkat with flags 0,
    and on EISDIR again with AT_REMOVEDIR) over GzBH/MuslSysB's walks and GzBH/TrapUnlinkB's traps.
    - [sysA_pf]: GzBInstP/HarnessMkB's [sysA] with the node's step from implMA's progress premise handed to the
      machine part (lps's unlinkat declines without that step, and the trap lemma rules the decline out with it). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessProP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAH Require Import ImplMANode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import MuslSysB TrapK TrapUnlinkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require Import HarnessMkB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** [sysA] with the node's step (implMA's progress premise at the node) handed to the machine part. *)
Lemma sysA_pf : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) s (Q : B -> GSt -> config -> Prop)
    c (P' : config -> Prop),
  ((exists rsp mo' evs, gnstepA n (cfg_model c) rsp mo' evs) -> cps bsegs (eq c) P') ->
  (forall c', P' c' -> exists rsp mo1, gnstepA n (cfg_model c) rsp mo1 [] /\ obsF mo1 (cfg_model c')
                       /\ forall a, dec rsp = Some a -> implMA bsegs node gnstepA obsF (k a) s Q c') ->
  implMA bsegs node gnstepA obsF (mbind (msys n dec) k) s Q c.
Proof.
  intros B n dec k s Q c P' H1 H2 [Hu Hp].
  assert (Hex : exists rsp mo' evs, gnstepA n (cfg_model c) rsp mo' evs).
  { pose proof (prog_free_ebind_l _ _ _ _ _ Hp) as Hp1. unfold msys, enode in Hp1. cbn [prog_free] in Hp1.
    destruct Hp1 as [Hex _]. exact Hex. }
  exact (sysA n dec k s Q c P' (H1 Hex) H2 (conj Hu Hp)).
Qed.

(** The harness's name is a plain name lps's unlinkat takes. *)
Lemma name_upath : upath_ok (bytes_of GZIO_NAME).
Proof. split; [vm_compute; discriminate|]. split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.

Lemma name_nz : ~ In (Z_to_bv 8 0) (bytes_of GZIO_NAME).
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

Section RemoveInst.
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
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable emit : list Z -> M GSt unit.

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** GzBH/HarnessEpiP's REMOVE at the combined instance. *)
Theorem gA_remove_stmtA : forall (O : list (gptr * Z)) (P : Z),
  call_contract_A gaddr genvA gframeA clA_live clA_frames RT gnstepA HW_REMOVE 32 0 0 0 O
    (remove_path GOPS (hzops emit) GZIO_NAME)
    ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at bsegs m P (gz_bytes (GZIO_NAME ++ [0]))
                                     /\ exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => [])
    (fun _ _ m' _ => exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).
Proof.
  intros O P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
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
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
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
  assert (ENOT : rw_cells bsegs m (bv_unsigned tp + -164) [C4 ve])
    by (rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO; unfold TP_A; exact ENO).
  assert (ARTm : forall (m' : mem) L, ART RT Σ m -> munch [(L, usp); (TP_A + -164, TP_A + -164 + 4)] m m' ->
            wmono bsegs m m' -> lo <= L -> ART RT Σ m').
  { intros m' L HA0 MU WM HL. apply (af_frame RT AF Σ m m' L HA0); [ul| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
    split; [| exact I]. intros Hr. apply Ha. right; left. apply D_clx.client_static_intro. unfold TP_A in Hr. lia. }
  assert (ARTs : forall (m' : mem) L, ART RT Σ m -> munch [(L, usp)] m m' -> wmono bsegs m m' -> lo <= L -> ART RT Σ m').
  { intros m' L HA0 MU WM HL. apply (af_frame RT AF Σ m m' L HA0); [ul| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [intros Hr; apply Ha; left; ul| exact I]. }
  (* the model: remove_path, its first unlinkat *)
  unfold remove_path. cbn [h_unlinkat hzops gbind gret gzops].
  apply bindA. unfold g_unlinkat. apply getA. cbv zeta.
  destruct (unlink_guard s (bytes_of GZIO_NAME) (0 =? AT_REMOVEDIR)) eqn:G1; [apply unrA|].
  change (0 =? AT_REMOVEDIR) with false in *.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  change HW_REMOVE with E_REMOVE in HAp.
  pose proof (rmA_entry usp P ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m) as W1.
  lazymatch type of W1 with evt bsegs (eq ?Y) ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs (eq Y) ms) by (intros ms <-; exact W1);
    set (msT1 := Y) in * end.
  clear W1.
  apply (sysA_pf _ _ _ s _ cf (fun c' => exists eff mo1,
           gnstepA (NUnlinkat (bytes_of GZIO_NAME) false) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
           /\ ASTA RT Σ (fun _ => True) (eq (nretA msT1 eff)) c')).
  { intros (rsp & mo' & evs & Hst0).
    eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ _ _ _ (pin_mat_stable PMc mo0 MST) W1') |
                                         intros c0 <-; exact HAp | intros c' H; exact H]|].
    apply cps_of_each. intros c1 Hc1.
    apply (trap_unlinkF RT AF ARTW Σ PMc mo0 msT1 c1 (bytes_of GZIO_NAME) false Hc1).
    - unfold msT1, at_node. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact name_nz|]. split; [reflexivity|].
      change (areg (MSsvc (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (-100)) (wz P) (wz 0) a3 a4 a5 a6 (wz 35) s2 s3 s4 s5
                              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe198) (wz 35) fc None m (seg_rom bsegs)) 11)
        with (wz P).
      rewrite EUP. split; [exact BN|]. pose proof (bytes_at_below bsegs m P (bytes_of GZIO_NAME ++ [Z_to_bv 8 0]) MI BN ltac:(intros Hn; apply app_eq_nil in Hn; destruct Hn as [_ Hn]; discriminate Hn)) as BB. rewrite length_app in BB. cbn [length] in BB. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Mem.UTOP in BB. lia.
    - exact name_upath.
    - exact (proj2 (proj2 Hst0)).
    - exact (gnstep_unlink_no_unmod _ _ _ _ _ _ Hst0). }
  intros c' (eff & mo1 & Hst & Ho & HA1).
  exists (strip eff), mo1. split; [exact Hst|]. split; [exact Ho|]. intros v Hd.
  assert (Ens : forall ms e, nretA ms e = nretA ms (strip e)).
  { intros ms e. change (nret ms e = nret ms (strip e)). symmetry. apply nret_strip. }
  rewrite Ens in HA1. pose proof (asta_pin RT Σ _ _ c' HA1) as HA1p.
  destruct (unlink_answers0 _ _ _ _ Hst) as [Er | [Er | Er]]; rewrite Er in Hd, HA1p.
  - (* 0: the file removed *)
    assert (Hd0 : dec_rz zero_ok (mkEffect (wz 0) [] []) = Some 0) by reflexivity.
    rewrite Hd0 in Hd. injection Hd as <-. replace (0 =? 0) with true by reflexivity.
    apply bindA. apply updA. cbv beta.
    set (s' := set_ghost (gs_fds s) (unlink_fs (gs_fs s) (bytes_of GZIO_NAME) false) s).
    rewrite nretA_svc, mkR_set_a0 in HA1p. change (wz 0xbe198 + Z_to_bv 64 4)%bv with (wz 0xbe19c) in HA1p.
    eapply (retA RT AF 0 s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
    { intros ms <-. exact (rm_ok usp lo P ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                             fc m STK0 LOI ltac:(lia) ltac:(ul) MI). }
    intros c3 Hc3. cbv beta.
    change (implMA bsegs node gnstepA obsF (mret 0) s' QQ c3).
    apply retF.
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
    + exists ve. apply (rw_cells_agree_nw bsegs m m3 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply MU3. cbn [outside]. split; [| exact I]. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. ul.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* EISDIR: an implied directory; the second unlinkat, with AT_REMOVEDIR *)
    assert (Hd21 : dec_rz zero_ok (mkEffect (errno_ret EISDIR) [] []) = Some (-21)) by reflexivity.
    rewrite Hd21 in Hd. injection Hd as <-. replace (-21 =? 0) with false by reflexivity.
    apply retF. cbv beta. replace (-21 =? - EISDIR_N) with true by reflexivity.
    unfold g_unlinkat. apply getA. cbv zeta.
    destruct (unlink_guard s (bytes_of GZIO_NAME) (AT_REMOVEDIR =? AT_REMOVEDIR)) eqn:G2; [apply unrA|].
    change (AT_REMOVEDIR =? AT_REMOVEDIR) with true in *.
    rewrite nretA_svc, mkR_set_a0, errno_ret_wz in HA1p. change (wz 0xbe198 + Z_to_bv 64 4)%bv with (wz 0xbe19c) in HA1p.
    change (- EISDIR) with (-21) in HA1p.
    pose proof (rm_eisdir usp P ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      as W2.
    lazymatch type of W2 with evt bsegs (eq ?Y) ?X =>
      assert (W2' : forall ms, eq X ms -> evt bsegs (eq Y) ms) by (intros ms <-; exact W2);
      set (msT2 := Y) in * end.
    clear W2.
    set (mo2 := cfg_model c') in *.
    apply (sysA_pf _ _ _ s _ c' (fun c'' => exists eff2 mo3,
             gnstepA (NUnlinkat (bytes_of GZIO_NAME) true) mo2 (strip eff2) mo3 [] /\ obsF mo3 (cfg_model c'')
             /\ ASTA RT Σ (fun _ => True) (eq (nretA msT2 eff2)) c'')).
    { intros (rsp & mo' & evs & Hst0).
      eapply cps_seq; [eapply cps_conseq; [exact (asta_evt' RT AF Σ _ _ _ (pin_mat_stable _ mo2 mat_stable_true) W2') |
                                           intros c0 <-; exact HA1p | intros c'' H; exact H]|].
      apply cps_of_each. intros c4 Hc4.
      apply (trap_unlinkF RT AF ARTW Σ (fun _ => True) mo2 msT2 c4 (bytes_of GZIO_NAME) true Hc4).
      - unfold msT2, at_node. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact name_nz|]. split; [reflexivity|].
        change (areg (MSsvc (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (-100)) (wz P) (wz 512) (wz (-21)) a4 a5 a6 (wz 35)
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe1b4) (wz 35) fc None m
                            (seg_rom bsegs)) 11) with (wz P).
        rewrite EUP. split; [exact BN|]. pose proof (bytes_at_below bsegs m P (bytes_of GZIO_NAME ++ [Z_to_bv 8 0]) MI BN ltac:(intros Hn; apply app_eq_nil in Hn; destruct Hn as [_ Hn]; discriminate Hn)) as BB. rewrite length_app in BB. cbn [length] in BB. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Mem.UTOP in BB. lia.
      - exact name_upath.
      - exact (proj2 (proj2 Hst0)).
      - exact (gnstep_unlink_no_unmod _ _ _ _ _ _ Hst0). }
    intros c'' (eff2 & mo3 & Hst2 & Ho2 & HA2).
    exists (strip eff2), mo3. split; [exact Hst2|]. split; [exact Ho2|]. intros v2 Hd2.
    rewrite Ens in HA2. pose proof (asta_pin RT Σ _ _ c'' HA2) as HA2p.
    destruct (unlink_answers1 _ _ _ _ Hst2) as [Er2 | (e & He & Er2)]; rewrite Er2 in Hd2, HA2p.
    + (* 0: the empty directory removed *)
      assert (Hd0 : dec_rz zero_ok (mkEffect (wz 0) [] []) = Some 0) by reflexivity.
      rewrite Hd0 in Hd2. injection Hd2 as <-. replace (0 =? 0) with true by reflexivity.
      apply bindA. apply updA. cbv beta.
      set (s' := set_ghost (gs_fds s) (unlink_fs (gs_fs s) (bytes_of GZIO_NAME) true) s).
      rewrite nretA_svc, mkR_set_a0 in HA2p. change (wz 0xbe1b4 + Z_to_bv 64 4)%bv with (wz 0xbe1b8) in HA2p.
      eapply (retA RT AF 0 s' _ Σ (fun _ => True) (cfg_model c'') _ _ c'' mat_stable_true HA2p).
      { intros ms <-. exact (rm2_ok usp lo P ra gp tp t0 t1 t2 s0 s1 (wz (-21)) a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m STK0 LOI ltac:(lia) ltac:(ul) MI). }
      intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                           & u5 & u6 & F6 & ->) & MU3 & WM3 & MI3 & ST3)) & Hc3').
      rewrite <- Esp in Hc3'.
      assert (GK : ghost_keep s s') by (unfold s'; exact (ghost_keep_unlinkat _ true s G2)).
      apply (POST s' 0 m3 c3 (wz 0) (fun _ => False) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
               (gfd_ok_keep s s' GK GF) eq_refl GK
               (ACP_munch_low RT AF Σ m m3 usp lo (usp - 16) usp ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU3)).
      * intros x [].
      * exact WM3.
      * exact MI3.
      * exact ST3.
      * exact (ARTs m3 (usp - 16) ART0 MU3 WM3 ltac:(ul)).
      * exists ve. apply (rw_cells_agree_nw bsegs m m3 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        apply MU3. cbn [outside]. split; [| exact I]. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. ul.
      * exact (asta_true RT _ _ _ _ Hc3').
    + (* an errno: remove returns -1 with errno set *)
      assert (Hde : dec_rz zero_ok (mkEffect (errno_ret e) [] []) = Some (- e)).
      { unfold dec_rz. change (mkEffect (errno_ret e) [] []) with (mkEffectU (errno_ret e) [] [] [] [] []).
        cbv beta iota. rewrite errno_of_errno_ret by lia. reflexivity. }
      rewrite Hde in Hd2. injection Hd2 as <-. replace (- e =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      rewrite nretA_svc, mkR_set_a0, errno_ret_wz in HA2p. change (wz 0xbe1b4 + Z_to_bv 64 4)%bv with (wz 0xbe1b8) in HA2p.
      eapply (retA RT AF (- e) s _ Σ (fun _ => True) (cfg_model c'') _ _ c'' mat_stable_true HA2p).
      { intros ms <-. exact (rm2_err usp lo P e ra gp tp t0 t1 t2 s0 s1 (wz (-21)) a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10
                               s11 t3 t4 t5 t6 F fc m ve STK0 LOI ltac:(lia) ltac:(ul) He ENOT
                               ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI). }
      intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                           & u5 & u6 & F6 & ->) & MU3 & WM3 & MI3 & ER3 & ST3)) & Hc3').
      rewrite EUT in MU3, ER3. rewrite <- Esp in Hc3'.
      apply (POST s (- e) m3 c3 (wz (-1)) (fun x => TP_A + -164 <= x < TP_A + -164 + 4)
               u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
               (ACP_munch2 RT AF Σ m m3 usp lo (usp + -32) usp _ _ ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU3)).
      * intros x H. unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in H. lia.
      * exact WM3.
      * exact MI3.
      * exact ST3.
      * exact (ARTm m3 (usp + -32) ART0 MU3 WM3 ltac:(ul)).
      * exists (wz e). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER3. exact ER3.
      * exact (asta_true RT _ _ _ _ Hc3').
  - (* ENOENT: remove returns -1 with errno set *)
    assert (Hd2 : dec_rz zero_ok (mkEffect (errno_ret ENOENT) [] []) = Some (-2)) by reflexivity.
    rewrite Hd2 in Hd. injection Hd as <-. replace (-2 =? 0) with false by reflexivity.
    rewrite nretA_svc, mkR_set_a0, errno_ret_wz in HA1p. change (wz 0xbe198 + Z_to_bv 64 4)%bv with (wz 0xbe19c) in HA1p.
    change (- ENOENT) with (-2) in HA1p.
    eapply (retA RT AF (-2) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA1p).
    { intros ms <-. exact (rm_enoent usp lo P ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                             t6 F fc m ve STK0 LOI ltac:(lia) ltac:(ul) ENOT
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI). }
    intros c3 Hc3. cbv beta.
    change (implMA bsegs node gnstepA obsF (mret (-2)) s QQ c3).
    apply retF.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU3 & WM3 & MI3 & ER3 & ST3)) & Hc3').
    rewrite EUT in MU3, ER3. rewrite <- Esp in Hc3'.
    apply (POST s (-2) m3 c3 (wz (-1)) (fun x => TP_A + -164 <= x < TP_A + -164 + 4)
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_munch2 RT AF Σ m m3 usp lo (usp + -32) usp _ _ ART0 LOW LOI SH ltac:(ul) ltac:(lia) MU3)).
    + intros x H. unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in H. lia.
    + exact WM3.
    + exact MI3.
    + exact ST3.
    + exact (ARTm m3 (usp + -32) ART0 MU3 WM3 ltac:(ul)).
    + exists (wz 2). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER3. exact ER3.
    + exact (asta_true RT _ _ _ _ Hc3').
Qed.

End RemoveInst.

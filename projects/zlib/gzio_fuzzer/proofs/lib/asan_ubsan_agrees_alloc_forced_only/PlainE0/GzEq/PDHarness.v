(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MNoExit MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import EmitM1 DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzCanon GzEqStmt PDW PDNodes PDMalloc PDStdio PDDriver
  PDPaths.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ------------------------------------------------------------------------- *)
(* Word-following paths give twfW                                            *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variable ne : node -> Model -> Prop.
Variable X : list event -> Prop.

Lemma wpathP_twfW : forall {R} (t : itree node (exc R)) mo w tr0 (Post : R -> Model -> list bool -> list event -> Prop),
  noexit t ->
  (forall tr r mo' w', wpathP (Pn ne) t mo w tr (Ok r) mo' w' -> Post r mo' w' (tr0 ++ tr)) ->
  twfW ne X t mo w tr0 Post.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w tr0 Post Hne H; cbn [twfW].
  - destruct r0 as [|a]; [exact I|]. rewrite <- (app_nil_r tr0). apply H. cbn. auto.
  - destruct Hne as [Hn Hk]. split.
    + intros code mo' Hex. destruct n; try contradiction; destruct Hex.
    + intros rsp mo' evs (HP & Hst & Hb). apply IH; [apply Hk|].
      intros tr r mo'' w'' Hp. rewrite <- app_assoc. apply H. cbn [wpathP]. split; [exact HP|].
      exists rsp, mo', evs, tr. split; [exact Hst|]. split; [reflexivity|].
      unfold wbit, wrest in *. destruct (fs_refusable n mo); [split; [exact Hb| exact Hp]| exact Hp].
  - intros bs. apply IH; [apply Hne|]. intros tr r mo' w' Hp. apply H. cbn [wpathP]. exists bs. exact Hp.
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* The harness                                                               *)
(* ------------------------------------------------------------------------- *)

Section Harness.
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
Variable gfuel : nat.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).

(** The reference's inflate side and fuel. *)
Context {RIS : Type}.
Variable ri_init2 : M RSt (RIS + Z).
Variable ri_inflate : RIS -> list Z -> Z -> M RSt (RIS * Z * list Z * Z * option (list Z)).
Variable ri_reset : RIS -> RIS.
Variable ri_end : RIS -> M RSt Z.
Variable rfuel : nat.

Local Notation rcall := (gz_call strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel).
Local Notation rcalls := (gz_calls strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel).

Hypothesis SIMW : forall out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
  wpathP PnG (fuzz_one_p gops (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcall d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.

(** One call issues no exit (GzM/MNoExit's [fuzz_one_p_noexit] at the instance). *)
Hypothesis NOEXIT : forall out d s, noexit (fuzz_one_p gops (hzops out) gfuel d s).

Lemma call_pre_g_so : forall s mo so, call_pre_g s mo -> call_pre_g (set_p (set_so_ps so (gs_p s)) s) mo.
Proof. intros s mo so H. exact H. Qed.

Section X.
Variable X : list event -> Prop.
Local Notation mspecG := (mspecW no_enomemG X).

(** One call, from SIMW: no events, stdout's state kept, the reference's call, [call_pre_g] again. *)
Lemma fuzz_one_W : forall d s0 mo0 w0 tr0, Forall (fun b => 0 <= b < 256) d -> call_pre_g s0 mo0 ->
  mspecG (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr0) (fuzz_one_p gops ghops gfuel d)
    (fun r s mo w tr => tr = tr0 /\ ps_so (gs_p s) = ps_so (gs_p s0)
       /\ rcall d (m_fds mo0) (m_fs mo0) w0 = Some (r, m_fds mo, m_fs mo, w) /\ call_pre_g s mo).
Proof using SIMW NOEXIT.
  intros d s0 mo0 w0 tr0 Hd Hpre s mo w tr (-> & -> & -> & ->). apply wpathP_twfW; [apply NOEXIT|].
  intros tr [r s'] mo' w' Hp. destruct (SIMW emit_out d s0 mo0 w0 tr r s' mo' w' Hd Hpre Hp) as (-> & Hso & Href & Hpre').
  rewrite app_nil_r. cbn [fst snd]. auto.
Qed.

(** stdout's state and the trace after the adapter's lines [L] ("0\n" or "-1\n" each). *)
Definition SO (tr0 : list event) (L : list (list Z)) (s : GSt) (tr : list event) : Prop :=
  match L with
  | [] => ps_so (gs_p s) = stdout_init /\ tr = tr0
  | l :: Lr => ps_so (gs_p s) = mkStdout true (concat Lr) false false /\ tr = tr0 ++ evw 1 l
  end.

Definition line_ok (l : list Z) : Prop := l = [48; 10] \/ l = [45; 49; 10].

Lemma zlength_lines : forall L, Forall line_ok L -> zlength (concat L) <= 3 * Z.of_nat (length L).
Proof.
  induction L as [|l L IH]; intros H; [unfold zlength; cbn; lia|].
  inversion H as [|l' L' Hl HL E]; subst. cbn [concat length]. rewrite zlen_app.
  specialize (IH HL). destruct Hl as [->| ->]; unfold zlength at 1; cbn [length Z.of_nat]; lia.
Qed.

Lemma SO_post : forall tr0 L s tr, SO tr0 L s tr -> Forall line_ok L -> (length L <= 4)%nat ->
  zlength (so_buf (ps_so (gs_p s))) < 2^62 /\ tr ++ evw 1 (so_buf (ps_so (gs_p s))) = tr0 ++ evw 1 (concat L).
Proof.
  intros tr0 [|l Lr] s tr H HL Hn; cbn [SO] in H; destruct H as [Hso ->]; rewrite Hso; cbn [so_buf stdout_init].
  - split; [unfold zlength; cbn; lia|]. cbn [concat evw map]. reflexivity.
  - inversion HL as [|l' Lr' Hl HLr E]; subst. pose proof (zlength_lines Lr HLr) as Hz. cbn [length] in Hn.
    split; [lia|]. cbn [concat]. rewrite evw_app, app_assoc. reflexivity.
Qed.

(** One line after the others: lps's step leaves the model, the word and the rest of the state; stdout and the
    trace move on. *)
Lemma emit_W : forall tr0 L l s0 mo0 w0 tr1,
  SO tr0 L s0 tr1 -> Forall line_ok L -> (length L <= 3)%nat ->
  mspecG (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr1) (emit_out l)
    (fun _ s mo w tr => line_ok l /\ mo = mo0 /\ w = w0 /\ SO tr0 (L ++ [l]) s tr
       /\ s = set_p (set_so_ps (ps_so (gs_p s)) (gs_p s0)) s0).
Proof.
  intros tr0 L l s0 mo0 w0 tr1 HS HL Hlen. unfold emit_out.
  set (Ks := fun p : PState => p = set_so_ps (ps_so p) (gs_p s0)).
  assert (HKs : forall v p, Ks p -> Ks (set_so_ps v p)).
  { unfold Ks. intros v p ->. reflexivity. }
  assert (HK0 : Ks (gs_p s0)). { unfold Ks. destruct (gs_p s0). reflexivity. }
  set (Km := fun mo w => mo = mo0 /\ w = w0).
  assert (Hlift : forall so1 so2 tr2 tr3 (c : Monad.M PState unit),
            ps_so (gs_p s0) = so1 -> tr1 = tr2 ->
            mspecW no_enomemG X (SoA ps_so Ks Km so1 tr2) c (fun _ => SoA ps_so Ks Km so2 tr3) ->
            (forall s, ps_so (gs_p s) = so2 -> s = set_p (set_so_ps so2 (gs_p s0)) s0 -> SO tr0 (L ++ [l]) s tr3) ->
            line_ok l ->
            mspecG (fun s mo w tr => s = s0 /\ mo = mo0 /\ w = w0 /\ tr = tr1) (lift c)
              (fun _ s mo w tr => line_ok l /\ mo = mo0 /\ w = w0 /\ SO tr0 (L ++ [l]) s tr
                 /\ s = set_p (set_so_ps (ps_so (gs_p s)) (gs_p s0)) s0)).
  { intros so1 so2 tr2 tr3 c E1 E2 Hc HSO Hl.
    eapply mspecW_conseq; [apply (mspecW_lift_at X c s0 (SoA ps_so Ks Km so1 tr2)); exact Hc| |].
    - intros s mo w tr (-> & -> & -> & ->). split; [reflexivity|]. unfold SoA, Km. splits; auto.
    - intros u s mo w tr (p & -> & HKp & (Hm & Hw) & Hso & ->). unfold Ks in HKp. rewrite HKp.
      cbn [set_p gs_p]. rewrite Hso. split; [exact Hl|]. split; [exact Hm|]. split; [exact Hw|].
      split; [apply HSO; [reflexivity| reflexivity]| reflexivity]. }
  unfold emit_model. destruct (list_eq_dec Z.eq_dec l [48; 10]) as [E|NE].
  - subst l. destruct L as [|l1 Lr]; cbn [SO] in HS; destruct HS as [Hso ->].
    + eapply (Hlift stdout_init (mkStdout true [] false false) tr0 (tr0 ++ evw 1 [48; 10])); [exact Hso| reflexivity| | |left; reflexivity].
      * apply (stdout_emit_first_0 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km tr0).
      * intros s Hso' _. cbn [app SO concat]. split; [exact Hso'| reflexivity].
    + eapply (Hlift (mkStdout true (concat Lr) false false) (mkStdout true (concat Lr ++ [48; 10]) false false));
        [exact Hso| reflexivity| | |left; reflexivity].
      * apply (stdout_emit_next_0 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km).
        inversion HL as [|l' Lr' Hl HLr E]; subst. pose proof (zlength_lines Lr HLr) as Hz.
        cbn [length] in Hlen. unfold STDOUT_BUFSIZ. lia.
      * intros s Hso' _. cbn [app SO]. rewrite concat_app. cbn [concat]. rewrite app_nil_r. split; [exact Hso'| reflexivity].
  - destruct (list_eq_dec Z.eq_dec l [45; 49; 10]) as [E'|NE'].
    + subst l. destruct L as [|l1 Lr]; cbn [SO] in HS; destruct HS as [Hso ->].
      * eapply (Hlift stdout_init (mkStdout true [] false false) tr0 (tr0 ++ evw 1 [45; 49; 10]));
          [exact Hso| reflexivity| | |right; reflexivity].
        -- apply (stdout_emit_first_m1 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km tr0).
        -- intros s Hso' _. cbn [app SO concat]. split; [exact Hso'| reflexivity].
      * eapply (Hlift (mkStdout true (concat Lr) false false) (mkStdout true (concat Lr ++ [45; 49; 10]) false false));
          [exact Hso| reflexivity| | |right; reflexivity].
        -- apply (stdout_emit_next_m1 ps_so set_so_ps X (fun _ _ => eq_refl) Ks HKs Km).
           inversion HL as [|l' Lr' Hl HLr E]; subst. pose proof (zlength_lines Lr HLr) as Hz.
           cbn [length] in Hlen. unfold STDOUT_BUFSIZ. lia.
        -- intros s Hso' _. cbn [app SO]. rewrite concat_app. cbn [concat]. rewrite app_nil_r. split; [exact Hso'| reflexivity].
    + intros s mo w tr _. exact I.
Qed.

(** The calls in a row, from the fd table [F], the file system [S] and the word [W]. *)
Lemma run_calls_W : forall d n bad tr0 L F S W, Forall (fun b => 0 <= b < 256) d ->
  Forall line_ok L -> (length L + n <= 4)%nat ->
  mspecG (fun s mo w tr => call_pre_g s mo /\ m_fds mo = F /\ m_fs mo = S /\ w = W /\ SO tr0 L s tr)
    (run_calls_p gops ghops gfuel d n bad)
    (fun bad' s mo w tr => exists rcs fds',
       rcalls d n F S W = Some (rcs, fds', m_fs mo, w) /\ bad' = bad || bad_of rcs
       /\ SO tr0 (L ++ map dec_line rcs) s tr /\ Forall line_ok (L ++ map dec_line rcs)
       /\ (length (L ++ map dec_line rcs) <= 4)%nat).
Proof using SIMW NOEXIT.
  intros d n. induction n as [|n IH]; intros bad tr0 L F S W Hd HL Hlen; cbn [run_calls_p].
  - apply mspecW_ret. intros s mo w tr (Hpre & HF & HS' & Hw & HSO). exists [], F. cbn [gz_calls map bad_of existsb].
    rewrite app_nil_r, orb_false_r, HS', Hw. splits; auto. lia.
  - apply mspecW_pointwise. intros s0 mo0 w0 tr1 (Hpre & HF & HS0 & -> & HS).
    eapply mspecW_bind; [apply (fuzz_one_W d s0 mo0 W tr1 Hd Hpre)|]. intros r.
    apply mspecW_pointwise. intros s1 mo1 w1 tr2 (-> & Hso1 & Href & Hpre1).
    assert (HS1 : SO tr0 L s1 tr1).
    { destruct L as [|l1 Lr]; cbn [SO] in HS |- *; rewrite Hso1; exact HS. }
    eapply mspecW_bind; [apply (emit_W tr0 L (dec_line r) s1 mo1 w1 tr1 HS1 HL); lia|]. intros u.
    apply mspecW_pointwise. intros s2 mo2 w2 tr3 (Hl & -> & -> & HS2 & Hs2).
    eapply mspecW_post; [eapply mspecW_pre; [apply (IH (bad || negb ((r =? 0) || (r =? -1))) tr0 (L ++ [dec_line r])
        (m_fds mo1) (m_fs mo1) w1 Hd)|]|].
    + apply Forall_app. split; [exact HL| constructor; [exact Hl| constructor]].
    + rewrite length_app. cbn [length]. lia.
    + intros s mo w tr (-> & -> & -> & ->).
      splits; [rewrite Hs2; apply call_pre_g_so; exact Hpre1| reflexivity| reflexivity| reflexivity| exact HS2].
    + intros bad' s mo w tr (rcs & fds' & Hrcs & -> & HS3 & HL3 & Hn3). exists (r :: rcs), fds'.
      cbn [gz_calls]. rewrite HF, HS0 in Href. rewrite Href, Hrcs. cbn [map bad_of existsb].
      rewrite <- app_assoc in HS3, HL3, Hn3. cbn [app] in HS3, HL3, Hn3. rewrite orb_assoc. splits; auto.
Qed.

End X.

Lemma calls_le4 : forall c, (Z.to_nat (Z.land c 3 + 1) <= 4)%nat.
Proof.
  intros c. pose proof (Z.land_ones c 2 ltac:(lia)) as E. change (Z.ones 2) with 3 in E. rewrite E.
  pose proof (Z.mod_pos_bound c (2 ^ 2) ltac:(lia)). change (2 ^ 2) with 4 in *. lia.
Qed.

(** THE HARNESS'S WORD SPEC ([PDDriver.H_RUN] at the instance's [run_g]), for any allocator invariant [Ia] the
    driver carries (the harness needs none). *)
Theorem H_RUN_g : forall Ia X fs cfg payload wh tr0, zlength payload < 67108864 -> Forall (fun b => 0 <= b < 256) payload ->
  (gzio_name_ok fs /\ gzio_name_canon fs) ->
  mspecW no_enomemG X (run_pre Ia fs wh tr0) (run_g gops ghops gfuel cfg payload)
    (fun status => run_post strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel
                     fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).
Proof using SIMW NOEXIT.
  intros Ia X fs cfg payload wh tr0 Hz Hd [HN1 HN2]. unfold run_g, target_run_p. cbn [gbind gret gunr gmalloc gfree gzops].
  apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hso0 & (HG1 & HG2) & _ & -> & ->).
  set (K := fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init
              /\ gs_fds s = fds_std /\ gs_fs s = fs /\ w = wh /\ tr = tr0).
  assert (HK : fstableG K).
  { intros s mo w tr p' mo' (H1 & H2 & H3 & H4 & H5 & H6 & H7) Hso Hfd Hfs. unfold K. cbn [set_p gs_p gs_fds gs_fs].
    split; [rewrite Hfd; exact H1|]. split; [rewrite Hfs; exact H2|]. split; [rewrite Hso; exact H3|]. auto. }
  eapply mspecW_bind with (Q1 := fun a s mo w tr => K s mo w tr /\ a <> None).
  { destruct (zlen payload =? 0).
    - apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold K. splits; auto; discriminate.
    - eapply mspecW_bind; [eapply mspecW_pre; [apply (g_malloc_W X (zlen payload) K HK)|]|].
      + apply size_ok. unfold zlen, zlength in *. lia.
      + intros s mo w tr (-> & -> & -> & ->). unfold K. splits; auto.
      + intros [q|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
        apply mspecW_ret. intros s mo w tr H. split; [exact H| discriminate]. }
  intros [owned|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
  apply mspecW_pointwise. intros s1 mo1 w2 tr2 (Hfd1 & Hfs1 & Hso1 & HG1' & HG2' & -> & ->).
  assert (Hpre : call_pre_g s1 mo1).
  { unfold call_pre_g. rewrite <- Hfs1 in HN1, HN2.
    assert (E1 : gs_fds s1 = m_fds mo1) by congruence. assert (E2 : gs_fs s1 = m_fs mo1) by congruence.
    splits; assumption. }
  eapply mspecW_bind.
  { eapply mspecW_pre; [apply (run_calls_W X payload (Z.to_nat (Z.land cfg 3 + 1)) false tr0 [] fds_std fs wh Hd);
      [constructor| cbn [length Nat.add]; apply calls_le4]|].
    intros s mo w tr (-> & -> & -> & ->). splits; try assumption; try reflexivity. cbn [SO]. auto. }
  intros bad. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (rcs & fds' & Hrcs & -> & HS & HL & Hn).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (g_free_W X owned (fun s mo w tr => m_fs mo = m_fs mo2
        /\ ps_so (gs_p s) = ps_so (gs_p s2) /\ tr = tr3))|].
    - intros s mo w tr p' mo' (H1 & H2 & H3) Hso Hfd Hfs. cbn [set_p gs_p]. splits; congruence.
    - intros s mo w tr (-> & -> & -> & ->). splits; auto. }
  intros _. apply mspecW_ret. intros s mo w tr (Hfs & Hso & ->).
  cbn [app] in HS, HL, Hn. destruct (SO_post tr0 _ s2 tr3 HS HL Hn) as [Hz' Htr].
  exists rcs, fds', w3. rewrite Hfs, Hso. splits; auto.
Qed.

End Harness.

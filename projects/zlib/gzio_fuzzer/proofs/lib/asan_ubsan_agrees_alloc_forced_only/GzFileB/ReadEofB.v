(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ImageA ITree Nodes Decode
  RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzReadCallsB IcptGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* The model's read                                                          *)
(* ------------------------------------------------------------------------- *)

(** [g_sys_read]'s guard: the model takes the read. *)
Definition rguard (s : GSt) (fd n : Z) : bool := fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd.

Lemma g_read_false : forall fd n s, rguard s fd n = false -> g_sys_read fd n s = Ret Unr.
Proof.
  intros fd n s G. unfold rguard in G. unfold g_sys_read, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  reflexivity.
Qed.

(** The model's path when the node answers end of file. *)
Lemma g_read_ok_path : forall fd n s Bf mo rsp mo1,
  rguard s fd n = true -> gnstepA (NRead fd Bf n) mo rsp mo1 [] -> dec_eof Bf n rsp = Some tt ->
  tpath gnstepA (g_sys_read fd n s) mo [] (Ok ((0, []), read_ghost fd s)) mo1.
Proof.
  intros fd n s Bf mo rsp mo1 G Hst Hd. unfold rguard in G.
  unfold g_sys_read, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  unfold pick_z, mbind, mpick, mret, ebind. cbn [bind fst snd tpath]. exists [Bf].
  change (hd 0 (fit 1 [Bf])) with Bf. unfold msys, enode, mupd. cbn [bind fst snd tpath].
  exists rsp, mo1, [], []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
  repeat split.
Qed.

(** ... and when it answers anything else, the model's path ends at [Unr]. *)
Lemma g_read_unr_path : forall fd n s Bf mo rsp mo1 evs,
  rguard s fd n = true -> gnstepA (NRead fd Bf n) mo rsp mo1 evs -> dec_eof Bf n rsp = None ->
  tpath gnstepA (g_sys_read fd n s) mo (evs ++ []) Unr mo1.
Proof.
  intros fd n s Bf mo rsp mo1 evs G Hst Hd. unfold rguard in G.
  unfold g_sys_read, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  unfold pick_z, mbind, mpick, mret, ebind. cbn [bind fst snd tpath]. exists [Bf].
  change (hd 0 (fit 1 [Bf])) with Bf. unfold msys, enode, mupd. cbn [bind fst snd tpath].
  exists rsp, mo1, evs, []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
  repeat split.
Qed.

(** When the model takes the read, its run starts at the read node (after the buffer pick): a [prog_free] run has the
    node's step. *)
Lemma read_node_step : forall fd n s Bf mo, rguard s fd n = true ->
  prog_free node gnstepA (g_sys_read fd n s) mo -> exists rsp mo1 evs, gnstepA (NRead fd Bf n) mo rsp mo1 evs.
Proof.
  intros fd n s Bf mo G H. unfold rguard in G.
  unfold g_sys_read, mbind, mget, ebind in H. cbn [bind fst snd] in H. rewrite G in H.
  unfold pick_z, mbind, mpick, mret, ebind, msys, enode, mupd in H. cbn [bind fst snd prog_free] in H.
  specialize (H [Bf]). change (hd 0 (fit 1 [Bf])) with Bf in H. destruct H as [H _]. exact H.
Qed.

(** The read node has a step and the model reaches no [Unr]: at the kernel, [fd] is a file at its end. *)
Lemma read_eof_kernel : forall fd n s Bf mo,
  rguard s fd n = true -> unr_free node gnstepA (g_sys_read fd n s) mo ->
  (exists rsp mo1 evs, gnstepA (NRead fd Bf n) mo rsp mo1 evs) ->
  exists p off data, fd_lookup (m_fds mo) (wz fd) = Some (FdFile p off) /\ fs_lookup (m_fs mo) p = Some data
    /\ file_read data off (wz n) = [].
Proof.
  intros fd n s Bf mo G Hu (rsp & mo1 & evs & Hst).
  assert (DEC : dec_eof Bf n rsp <> None).
  { intros Hd. exact (Hu _ _ (g_read_unr_path fd n s Bf mo rsp mo1 evs G Hst Hd)). }
  destruct Hst as [_ [[Hn _] _]]. cbn [nstep] in Hn. destruct Hn as [_ Hn].
  destruct (fd_lookup (m_fds mo) (wz fd)) as [e|] eqn:E.
  - destruct e; try contradiction; try (destruct Hn as [-> _]; exfalso; apply DEC; reflexivity).
    lazymatch type of E with
    | _ = Some (FdFile ?p ?off) =>
        cbv zeta in Hn;
        destruct (fs_lookup (m_fs mo) p) as [data|] eqn:FS; [| contradiction];
        cbv zeta in Hn; destruct Hn as [-> _];
        exists p, off, data; split; [reflexivity|]; split; [exact FS|];
        destruct (file_read data off (wz n)) as [|b bs] eqn:FR; [reflexivity|];
        exfalso; apply DEC; unfold dec_eof, dec_read, delivered_writes;
        destruct (_ && _ && _ && _); reflexivity
    end.
  - destruct Hn as [-> _]. exfalso. apply DEC. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The instance's world                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma read_ghost_p : forall fd s, gs_p (read_ghost fd s) = gs_p s.
Proof. intros fd s. unfold read_ghost. destruct (fd_lookup _ _) as [[]|]; reflexivity. Qed.

(** [genvA] reads the ghost only through its fd facts, and the rest of the state only through the model heap,
    which a read keeps ([read_ghost_p]). *)
Lemma genvA_ghost : forall c s s' m O sp tp lo, genvA c s m O sp tp lo -> ghost_keep s s' -> gs_p s' = gs_p s ->
  genvA c s' m O sp tp lo.
Proof.
  intros c s s' m O sp tp lo E GK Ep. pose proof E as (_ & _ & _ & _ & _ & GF & _).
  exact (genvA_state_p c s s' m O sp tp lo E (gfd_ok_keep s s' GK GF) Ep).
Qed.

(** A frame that keeps the ghost, with the ghost then moved as the read moves it. *)
Lemma gframeA_ghost : forall c s s' m m' sp X, gframeA c s s m m' sp X -> gs_p s' = gs_p s -> ghost_keep s s' ->
  gframeA c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X (Fm & _ & _ & _) Ep GK. split; [exact Fm|]. rewrite Ep.
  split; [reflexivity|]. split; [reflexivity | exact GK].
Qed.

(** A byte inside the owned blocks' footprint is in one of them. *)
Lemma outside_fp_in : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
  exists pn, In pn O /\ gaddr (fst pn) <= a < gaddr (fst pn) + snd pn.
Proof.
  induction O as [|[q k] O IH]; intros a H; cbn [fp_of map fst snd outside] in H.
  - exfalso. exact (H I).
  - destruct (Z_le_dec (gaddr q) a) as [H1|H1]; [destruct (Z_lt_dec a (gaddr q + k)) as [H2|H2]|].
    + exists (q, k). split; [left; reflexivity | cbn; lia].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
Qed.

(* ------------------------------------------------------------------------- *)
(* The core                                                                  *)
(* ------------------------------------------------------------------------- *)

Section ReadEofA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The read interceptor's contract (GzA/I_rtaGz's [rta_read_heap] at [RTA]). *)
Hypothesis RD : read_icontract_heap_any RT.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The gz layer's read is GzInst/GzSt's (GzInst/GzSt's [gzops] has it by definition). *)
Hypothesis HREAD : forall fd n, gsys_read gops fd n = g_sys_read fd n.

(** The entry's fd table and file system, pinned into the model predicate. *)
Lemma asta_pmfd : forall Σ PMc Pm cf, ASTA RT Σ PMc Pm cf ->
  ASTA RT Σ (PMfd (m_fds (cfg_model cf)) (m_fs (cfg_model cf))) Pm cf.
Proof.
  intros Σ PMc Pm cf (H1 & H2 & (H3 & _) & H5). unfold ASTA, AST. split; [exact H1|]. split; [exact H2|].
  split; [split; [exact H3 | split; reflexivity] | exact H5].
Qed.

(** [read_eof_specA]'s call at the instance, with its pre split in two (the buffer in an owned block or above [sp]
    last); every other premise and the post are [call_contract_A]'s, word for word (kit (e2): the ceiling premise,
    and [rt_vsh] kept, since the runtime state does not change).  The read node's step comes from implMA's
    [prog_free] ([read_node_step]). *)
Theorem read_eof_coreA : forall (rs : Z) (O : list (gptr * Z)) (fd Bf n : Z),
  0 <= fd < 2 ^ 31 -> 0 <= n < 2 ^ 31 ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gclA) (s : GSt) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  env_A gaddr genvA clA_live clA_frames RT Σ c s m O sp tp lo ->
  (rd_eof s fd /\ wr_at bsegs m Bf n /\ a0 = wz fd /\ a1 = wz Bf /\ a2 = wz n) ->
  ((exists p k, In (p, k) O /\ gaddr p <= Bf /\ Bf + n <= gaddr p + k) \/ bv_unsigned sp <= Bf) ->
  Forall (fun '(B, k) => 0 < k -> acc bsegs m B k /\ rng_class RT Σ B k) [(Bf, n)] ->
  lo <= bv_unsigned sp - rs -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + 0 <= FRAMES_MAX)%nat -> 0 <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat 0 <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc e_read m)) cf ->
  implMA bsegs node gnstepA obsF (gsys_read gops fd n) s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A gaddr genvA clA_live clA_frames RT Σ') gframeA
                       ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) (fun _ => O)
                       (fun r s' _ a0' => r = (0, []) /\ a0' = wz 0 /\ rd_eof s' fd) r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - 0 <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat
       /\ live_keep gaddr (rt_live RT Σ) (rt_live RT Σ') O O)
    cf.
Proof.
  intros rs O fd Bf n Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Σ PMc cf HENV (Hrd & WR & -> & -> & ->) HBUF HBS Hlo Hsp Hfc FDO MST ART CALLOK HCEIL HFK HCR
    HLV HA.
  rewrite HREAD. unfold implMA. intros [Hu Hpf].
  destruct (rguard s fd n) eqn:G.
  2:{ exfalso. apply (Hu [] (cfg_model cf)). rewrite (g_read_false fd n s G). cbn. repeat split. }
  pose proof G as G'. unfold rguard in G'.
  apply andb_true_iff in G' as [G' RE]. apply andb_true_iff in G' as [G' N2].
  apply andb_true_iff in G' as [FDR N1]. apply Z.ltb_lt in N1. apply Z.leb_le in N2.
  assert (FD3 : 3 <= fd < 2 ^ 32).
  { unfold fd_rangeb in FDR. apply andb_true_iff in FDR as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2. lia. }
  destruct (read_eof_kernel fd n s Bf (cfg_model cf) G Hu (read_node_step fd n s Bf (cfg_model cf) G Hpf))
    as (p & off & data & FD & FS & EOF).
  pose proof (Forall_inv HBS) as HB. cbn beta iota in HB. destruct (HB N1) as [ACC RNG].
  pose proof (rng_top RT AF Σ m Bf n ART RNG) as [B0 BT].
  pose proof HENV as (GENV & Htp & Hlive & Hcl & Hcf & Hlen).
  pose proof GENV as (_ & _ & _ & _ & MI & _).
  assert (ACL : forall i, 0 <= i < n -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (Bf + i)).
  { intros i Hi. destruct HBUF as [(q & k & Hin & H1 & H2) | Hs].
    - right; right; left. exists (gaddr q), k. split; [| lia]. rewrite Forall_forall in Hlive.
      exact (Hlive (q, k) Hin).
    - left. lia. }
  assert (CD : checked_dst RT Σ m sp Bf n).
  { split; [intros _; exact (conj ACC RNG)|]. split; [exact ACL | exact WR]. }
  pose proof (RD Σ (m_fds (cfg_model cf)) (m_fs (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz Bf) (wz n)
                a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd Bf n p off data lo
                eq_refl eq_refl eq_refl FD3 ltac:(lia) B0 ltac:(unfold USTACK_TOP in BT; lia) CD FD FS ART MI CALLOK)
    as CPS.
  cbv zeta in CPS. rewrite EOF in CPS.
  eapply cps_conseq; [exact CPS | intros c0 <-; exact (asta_pmfd _ _ _ _ HA) |].
  intros c' HC.
  exists (0, []), (read_ghost fd s),
    (with_fds (fd_insert (m_fds (cfg_model cf)) (wz fd) (FdFile p (off + len_word (@nil byte))%bv)) (cfg_model cf)).
  split.
  { apply (g_read_ok_path fd n s Bf (cfg_model cf) (mkEffect (len_word (@nil byte)) (delivered_writes (wz Bf) []) [])
             _ G).
    - split; [reflexivity|]. split; [split | exact I].
      + cbn [nstep]. split; [reflexivity|]. rewrite FD, FS. cbv zeta. rewrite EOF. split; reflexivity.
      + unfold GzioNodesFO.fs_spurious. cbn. tauto.
    - reflexivity. }
  split.
  { destruct HC as (_ & _ & (_ & (E1 & E2)) & _). split; cbn; [exact (eq_sym E1) | exact (eq_sym E2)]. }
  exists Σ.
  split; [| split; [reflexivity | split; [lia | split; [reflexivity | split; [reflexivity |
                                                                     split; [lia | apply live_keep_refl]]]]]].
  apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ _ _ c' HC)).
  intros ms (m' & RET & (ART' & MI' & WM & ST') & PRES & _).
  destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
  assert (OUT0 : forall x, outside [(Bf, Bf + Z.of_nat (length (@nil byte)))] x).
  { intros x. cbn. split; [lia | exact I]. }
  destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HENV ART (Z.le_refl _) HENV ART
              (fun a H1 _ _ => PRES a H1 (OUT0 _)) WM MI' ST') as [GENV' FR'].
  split.
  - unfold gz_post. exists t0', t1', t2', (len_word (@nil byte)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6',
      F', fc, m'.
    split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [exact (genvA_ghost c s _ m' O sp tp lo GENV' (ghost_keep_read fd s RE) (read_ghost_p fd s)) |
                    exact (conj Htp (conj Hlive (conj Hcl (conj Hcf Hlen))))]|].
    split; [exact (gframeA_ghost c s _ m m' sp [] FR' (read_ghost_p fd s) (ghost_keep_read fd s RE))|].
    split.
    + intros x Hx. destruct (outside_fp_in O _ Hx) as ([q k] & Hin & H1). split; [| apply WM].
      apply PRES; [| exact (OUT0 _)]. right; right; left. exists (gaddr q), k. split; [| cbn in H1; lia].
      rewrite Forall_forall in Hlive. exact (Hlive (q, k) Hin).
    + split; [reflexivity|]. split; [reflexivity|]. exact (proj1 (ghost_keep_read fd s RE) fd Hrd).
  - cbn [ms_mem]. split; [exact ART'|]. split; [exact MI' | exact ST'].
Qed.

(** [GzB.GzReadCallsB.read_eof_specA] at the instance, for any stack budget of the read wrapper. *)
Theorem read_eof_specA_ok : forall rs,
  read_eof_specA gops rs gaddr genvA gframeA clA_live clA_frames RT gnstepA rd_eof.
Proof.
  intros rs. unfold read_eof_specA, GzContractsB.call_contract_A.
  intros O fd Bf n Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 F fc m c s lo Σ PMc cf HENV (Hrd & WR & Ha0 & Ha1 & Ha2 & HBUF).
  exact (read_eof_coreA rs O fd Bf n Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HENV (conj Hrd (conj WR (conj Ha0 (conj Ha1 Ha2)))) HBUF).
Qed.

End ReadEofA.

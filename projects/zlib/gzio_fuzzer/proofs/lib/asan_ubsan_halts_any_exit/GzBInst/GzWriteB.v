(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ImageA ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require GzioNodesFO GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB IcptGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteCallsB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* The model's write                                                         *)
(* ------------------------------------------------------------------------- *)

(** [g_sys_write]'s guard: the model takes the write. *)
Definition wguard (s : GSt) (fd : Z) (bs : list Z) : bool := fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs).

(** [c_write] at the instance. *)
Definition cw (fd : Z) (bs : list Z) : M GSt (Z + Z) :=
  mbind (g_sys_write fd bs) (fun r => mret (if sys_failed r then inr (- r) else inl r)).

Lemma cw_false : forall fd bs s, wguard s fd bs = false -> cw fd bs s = Ret Unr.
Proof.
  intros fd bs s G. unfold wguard in G. unfold cw, g_sys_write, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  reflexivity.
Qed.

(** The model's path when the node answers |bs|. *)
Lemma cw_ok_path : forall fd bs s mo rsp mo1,
  wguard s fd bs = true -> gnstepA (NWriteF fd (bytes_of bs)) mo rsp mo1 [] -> dec_exact (zlen bs) rsp = Some (zlen bs) ->
  tpath gnstepA (cw fd bs s) mo []
    (Ok ((if sys_failed (zlen bs) then inr (- zlen bs) else inl (zlen bs)), write_ghost fd (bytes_of bs) s)) mo1.
Proof.
  intros fd bs s mo rsp mo1 G Hst Hd. unfold wguard in G.
  unfold cw, g_sys_write, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  unfold msys, enode, mupd, mret. cbn [bind fst snd tpath].
  exists rsp, mo1, [], []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
  repeat split.
Qed.

(** ... and when it answers anything else, the model's path ends at [Unr]. *)
Lemma cw_unr_path : forall fd bs s mo rsp mo1 evs,
  wguard s fd bs = true -> gnstepA (NWriteF fd (bytes_of bs)) mo rsp mo1 evs -> dec_exact (zlen bs) rsp = None ->
  tpath gnstepA (cw fd bs s) mo (evs ++ []) Unr mo1.
Proof.
  intros fd bs s mo rsp mo1 evs G Hst Hd. unfold wguard in G.
  unfold cw, g_sys_write, mbind, mget, ebind. cbn [bind fst snd]. rewrite G.
  unfold msys, enode, mupd, mret. cbn [bind fst snd tpath].
  exists rsp, mo1, evs, []. split; [exact Hst|]. split; [| reflexivity]. rewrite Hd. cbn [bind fst snd tpath].
  repeat split.
Qed.

(** When the model takes the write, its run starts at the write node: a [prog_free] run has the node's step. *)
Lemma cw_node_step : forall fd bs s mo, wguard s fd bs = true ->
  prog_free node gnstepA (cw fd bs s) mo -> exists rsp mo1 evs, gnstepA (NWriteF fd (bytes_of bs)) mo rsp mo1 evs.
Proof.
  intros fd bs s mo G H. unfold wguard in G.
  unfold cw, g_sys_write, mbind, mget, ebind in H. cbn [bind fst snd] in H. rewrite G in H.
  unfold msys, enode, mupd, mret in H. cbn [bind fst snd prog_free] in H. destruct H as [H _]. exact H.
Qed.

(** An errno answer is not |bs| when [bs] is not empty. *)
Lemma dec_exact_err : forall (bs : list Z) e, 1 <= zlen bs -> 1 <= e <= 4095 -> dec_exact (zlen bs) (efferr e) = None.
Proof.
  intros bs e Hn He. unfold dec_exact, efferr. rewrite dec_ret_eff0, ret_z_errno by exact He.
  destruct (Z.eqb_spec (- e) (zlen bs)); [lia | reflexivity].
Qed.

(** The write node has a step that carries nsafe, and the model reaches no [Unr]: at the kernel, [fd] is a write-only
    fd whose hole lps builds, or an append fd off the -EINVAL position, and its file is there. *)
Lemma write_kernel : forall fd bs s mo,
  1 <= zlen bs -> wguard s fd bs = true -> unr_free node gnstepA (cw fd bs s) mo ->
  (exists rsp mo1 evs, gnstepA (NWriteF fd (bytes_of bs)) mo rsp mo1 evs) ->
  exists p off data, fs_lookup (m_fs mo) p = Some data
    /\ ((fd_lookup (m_fds mo) (wz fd) = Some (FdFileW p off) /\ modeled_file_gap data off (bytes_of bs) = true)
        \/ (fd_lookup (m_fds mo) (wz fd) = Some (FdFileA p off)
            /\ rw_pos_einvalb off (Z.of_nat (length (bytes_of bs))) = false)).
Proof.
  intros fd bs s mo Hn G Hu (rsp & mo1 & evs & Hst).
  assert (DEC : dec_exact (zlen bs) rsp <> None).
  { intros Hd. exact (Hu _ _ (cw_unr_path fd bs s mo rsp mo1 evs G Hst Hd)). }
  destruct Hst as [_ [[Hn' _] Hsf]]. cbn [nstep] in Hn'. destruct Hn' as [_ Hw]. cbn [nsafe] in Hsf.
  unfold write_res in Hw. cbv zeta in Hw.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [e|] eqn:E.
  - destruct e; try contradiction;
      try (destruct Hw as [-> _]; exfalso; apply DEC; apply dec_exact_err; [exact Hn| unfold EBADF; lia]);
      lazymatch type of E with
      | _ = Some (FdFileW ?p ?off) =>
          destruct (fs_lookup (m_fs mo) p) as [data|] eqn:FS; [| contradiction];
          exists p, off, data; split; [exact FS|]; left; split; [reflexivity| exact Hsf]
      | _ = Some (FdFileA ?p ?off) =>
          destruct (fs_lookup (m_fs mo) p) as [data|] eqn:FS; [| contradiction];
          destruct (rw_pos_einvalb off (Z.of_nat (length (bytes_of bs)))) eqn:EP;
          [ destruct Hw as [-> _]; exfalso; apply DEC; apply dec_exact_err; [exact Hn| unfold EINVAL; lia]
          | exists p, off, data; split; [exact FS|]; right; split; [reflexivity| exact EP] ]
      end.
  - destruct Hw as [-> _]. exfalso. apply DEC. apply dec_exact_err; [exact Hn| unfold EBADF; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* The instance's world (GzFileB/ReadEofB helpers, for a write)  *)
(* ------------------------------------------------------------------------- *)

Lemma write_ghost_p : forall fd bs s, gs_p (write_ghost fd bs s) = gs_p s.
Proof.
  intros fd bs s. unfold write_ghost.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

(** [genvA] reads the ghost only through its fd facts, and the rest of the state only through the model heap,
    which a write keeps ([write_ghost_p]). *)
Lemma genvA_ghost_w : forall c s s' m O sp tp lo, genvA c s m O sp tp lo -> ghost_keep s s' -> gs_p s' = gs_p s ->
  genvA c s' m O sp tp lo.
Proof.
  intros c s s' m O sp tp lo E GK Ep. pose proof E as (_ & _ & _ & _ & _ & GF & _).
  exact (genvA_state_p c s s' m O sp tp lo E (gfd_ok_keep s s' GK GF) Ep).
Qed.

(** A frame that keeps the ghost, with the ghost then moved as the write moves it. *)
Lemma gframeA_ghost_w : forall c s s' m m' sp X, gframeA c s s m m' sp X -> gs_p s' = gs_p s -> ghost_keep s s' ->
  gframeA c s s' m m' sp X.
Proof.
  intros c s s' m m' sp X (Fm & _ & _ & _) Ep GK. split; [exact Fm|]. rewrite Ep.
  split; [reflexivity|]. split; [reflexivity | exact GK].
Qed.

(** A byte inside the owned blocks' footprint is in one of them. *)
Lemma outside_fp_in_w : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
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

(** The entry's fd table and file system, pinned into the model predicate. *)
Lemma asta_pmfd_w : forall (RT : rt_sig) Σ PMc Pm cf, ASTA RT Σ PMc Pm cf ->
  ASTA RT Σ (PMfd (m_fds (cfg_model cf)) (m_fs (cfg_model cf))) Pm cf.
Proof.
  intros RT Σ PMc Pm cf (H1 & H2 & (H3 & _) & H5). unfold ASTA, AST. split; [exact H1|]. split; [exact H2|].
  split; [split; [exact H3 | split; reflexivity] | exact H5].
Qed.

(* ------------------------------------------------------------------------- *)
(* write_ok_specA                                                            *)
(* ------------------------------------------------------------------------- *)

Section WriteA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The write interceptor's contracts (GzA/IcptGz, GzA/I_writeH at [RTA]). *)
Hypothesis WRW : write_icontract_fileW RT.
Hypothesis WRA : write_icontract_fileA_nc RT.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The gz layer's write is GzInst/GzSt's (GzInst/GzSt's [gzops] has it by definition). *)
Hypothesis HCW : forall fd bs, c_write gops fd bs = cw fd bs.
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpcw : cpc_of CWrite = e_write.

Theorem gA_write_ok_specA :
  write_ok_specA gops gaddr genvA gframeA clA_live clA_frames RT gnstepA cpc_of cstack_of wr_ok.
Proof.
  unfold write_ok_specA, GzContractsB.call_contract_A.
  intros O fd B bs Hfd Hmax ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Σ PMc cf HENV (_ & SRC & Ha0 & Ha1 & Ha2 & PLACE) HBS Hlo Hsp Hfc FDO MST ART CALLOK HCEIL HFK HCR
    HLV HA.
  rewrite Hcpcw in HA. rewrite HCW. unfold implMA. intros [Hu Hpf].
  destruct (wguard s fd bs) eqn:G.
  2:{ exfalso. apply (Hu [] (cfg_model cf)). rewrite (cw_false fd bs s G). cbn. repeat split. }
  pose proof G as G'. unfold wguard in G'.
  apply andb_true_iff in G' as [G' ROOM]. apply andb_true_iff in G' as [FDR N1]. apply Z.leb_le in N1.
  assert (FD3 : 3 <= fd < 2 ^ 32).
  { unfold fd_rangeb in FDR. apply andb_true_iff in FDR as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2. lia. }
  set (bs' := bytes_of bs) in *.
  assert (LEN : Z.of_nat (length bs') = zlen bs) by (unfold bs', bytes_of, zlen; rewrite length_map; reflexivity).
  destruct (write_kernel fd bs s (cfg_model cf) N1 G Hu (cw_node_step fd bs s (cfg_model cf) G Hpf))
    as (p & off & data & FS & KW).
  pose proof HENV as (GENV & Htp & Hlive & Hcl & Hcf & Hlen).
  pose proof GENV as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & _).
  change (gz_bytes bs) with bs' in SRC.
  assert (NE : bs' <> []) by (intros E0; rewrite E0 in LEN; cbn in LEN; lia).
  pose proof (bytes_at_below bsegs m B bs' MI SRC NE) as TOP. unfold UTOP in TOP.
  pose proof (Forall_inv HBS) as HB. cbn beta iota in HB. destruct (HB ltac:(lia)) as [ACC RNG].
  (* the buffer: positive, and below lo or at or above sp *)
  assert (HOME : (0 < B /\ B + zlen bs <= lo) \/ (bv_unsigned sp <= B)).
  { destruct PLACE as [(q & k & Hin & H1 & H2) | Hs]; [left| right; exact Hs].
    assert (Hiv : In (gaddr q, gaddr q + k) (fp_of gaddr O))
      by (unfold fp_of; apply in_map_iff; exists (q, k); split; [reflexivity | exact Hin]).
    rewrite Forall_forall in OW. destruct (OW _ Hiv) as (K1 & _ & K3 & _). cbn [fst snd] in K1, K3. lia. }
  assert (B0 : 0 < B) by (destruct HOME as [[H _]|H]; [exact H| unfold SEGTOP_A in LOI; lia]).
  assert (CS : checked_src RT Σ m sp lo B (Z.of_nat (length bs'))).
  { rewrite LEN. split; [intros _; exact (conj ACC RNG)|]. destruct HOME as [[_ H]|H]; [left; exact H| right; exact H]. }
  assert (HA0 : a0 = wz fd)
    by (rewrite Ha0; unfold gzw; apply bv_eq; rewrite !unsigned_lit_wrap; apply Z.mod_mod; lia).
  assert (HA2 : a2 = wz (Z.of_nat (length bs'))) by (rewrite LEN; exact Ha2).
  assert (HN : 0 < Z.of_nat (length bs') <= 0x7ffff000) by (rewrite LEN; unfold GZ_MAXPUT in Hmax; lia).
  assert (HTOP : B + Z.of_nat (length bs') <= 2 ^ 47) by lia.
  (* the kernel's answer and model, and the interceptor's run *)
  set (F0 := m_fds (cfg_model cf)) in *. set (fs0 := m_fs (cfg_model cf)) in *.
  assert (CPS : exists F1 fs1,
     cps bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_write m)))
       (ASTA RT Σ (PMfd F1 fs1)
          (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs') fc m' ms
             /\ rt_after RT Σ (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'))
     /\ gnstepA (NWriteF fd bs') (cfg_model cf) (eff0 (len_word bs'))
                (with_fds F1 (with_fs fs1 (cfg_model cf))) []).
  { destruct KW as [(KL & GAP) | (KL & POS)].
    - exists (fd_insert F0 (wz fd) (FdFileW p (off + len_word bs')%bv)), (fs_set fs0 p (file_write data off bs')).
      split.
      + exact (WRW Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                 t6 F fc m fd B bs' p off data lo HA0 Ha1 HA2 FD3 HN B0 HTOP SRC CS KL FS GAP ART MI CALLOK).
      + split; [reflexivity|]. split.
        * lazymatch goal with
          | |- GzioNodesFO.nstep_fo ?n ?mo ?r ?mo' ?ev => assert (NS : nstep n mo r mo' ev)
          | |- nstep ?n ?mo ?r ?mo' ?ev /\ _ => assert (NS : nstep n mo r mo' ev)
          end.
          { split; [reflexivity|]. cbn [nstep]. unfold write_res. cbv zeta. fold F0 fs0. rewrite KL, FS. split; reflexivity. }
          (* one answer ([GzioNodesMF.mf_writef_det]), so not spurious *)
          split; [exact NS|]. unfold GzioNodesFO.fs_spurious. cbn [GzioNodesFO.fs_node_errnos].
          intros (Hin & rsp2 & mo2 & evs2 & H2 & Hout).
          rewrite (GzioNodesMF.mf_writef_det _ _ _ _ _ _ _ _ _ NS H2) in Hin. rewrite Hin in Hout. discriminate Hout.
        * cbn [nsafe]. fold F0 fs0. rewrite KL, FS. exact GAP.
    - exists (fd_insert F0 (wz fd) (FdFileA p (append_new_pos data bs' off))), (fs_set fs0 p (file_write data (len_word data) bs')).
      split.
      + exact (WRA Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                 t6 F fc m fd B bs' p off data lo HA0 Ha1 HA2 FD3 HN B0 HTOP SRC CS KL FS POS ART MI CALLOK).
      + split; [reflexivity|]. split.
        * lazymatch goal with
          | |- GzioNodesFO.nstep_fo ?n ?mo ?r ?mo' ?ev => assert (NS : nstep n mo r mo' ev)
          | |- nstep ?n ?mo ?r ?mo' ?ev /\ _ => assert (NS : nstep n mo r mo' ev)
          end.
          { split; [reflexivity|]. cbn [nstep]. unfold write_res. cbv zeta. fold F0 fs0. rewrite KL, FS, POS.
            unfold append_cut. split; reflexivity. }
          split; [exact NS|]. unfold GzioNodesFO.fs_spurious. cbn [GzioNodesFO.fs_node_errnos].
          intros (Hin & rsp2 & mo2 & evs2 & H2 & Hout).
          rewrite (GzioNodesMF.mf_writef_det _ _ _ _ _ _ _ _ _ NS H2) in Hin. rewrite Hin in Hout. discriminate Hout.
        * cbn [nsafe]. fold F0 fs0. rewrite KL. exact I. }
  destruct CPS as (F1 & fs1 & CPS & STEP).
  eapply cps_conseq; [exact CPS | intros c0 <-; exact (asta_pmfd_w RT _ _ _ _ HA) |].
  intros c' HC.
  assert (DX : dec_exact (zlen bs) (eff0 (len_word bs')) = Some (zlen bs)).
  { unfold dec_exact. rewrite dec_ret_eff0. unfold len_word. rewrite LEN.
    rewrite ret_z_lit by (unfold GZ_MAXPUT in Hmax; lia). rewrite Z.eqb_refl. reflexivity. }
  assert (SF : sys_failed (zlen bs) = false)
    by (unfold sys_failed; apply andb_false_iff; right; apply Z.ltb_ge; lia).
  exists (inl (zlen bs)), (write_ghost fd bs' s), (with_fds F1 (with_fs fs1 (cfg_model cf))).
  split.
  { pose proof (cw_ok_path fd bs s (cfg_model cf) _ _ G STEP DX) as P. rewrite SF in P. exact P. }
  split.
  { destruct HC as (_ & _ & (_ & (E1 & E2)) & _). split; cbn; [exact (eq_sym E1) | exact (eq_sym E2)]. }
  assert (GK : ghost_keep s (write_ghost fd bs' s)) by (apply ghost_keep_write; rewrite LEN; exact ROOM).
  exists Σ. split; [| split; [reflexivity | split; [lia | split; [reflexivity | split; [reflexivity | split; [lia | apply live_keep_refl]]]]]].
  apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ _ _ c' HC)).
  intros ms (m' & RET & (ART' & MI' & WM & ST') & PRES).
  destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
  destruct (gA_law_A_keep RT Σ Σ c s m O sp tp lo s m m' O sp HENV ART (Z.le_refl _) HENV ART
              (fun a H1 _ _ => PRES a H1) WM MI' ST') as [GENV' FR'].
  split.
  - unfold gz_post. exists t0', t1', t2', (len_word bs'), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
    split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [exact (genvA_ghost_w c s _ m' O sp tp lo GENV' GK (write_ghost_p fd bs' s)) |
                    exact (conj Htp (conj Hlive (conj Hcl (conj Hcf Hlen))))]|].
    split; [exact (gframeA_ghost_w c s _ m m' sp [] FR' (write_ghost_p fd bs' s) GK)|].
    split.
    + intros x Hx. destruct (outside_fp_in_w O _ Hx) as ([q k] & Hin & H1). split; [| apply WM].
      apply PRES. right; right; left. exists (gaddr q), k. split; [| cbn in H1; lia].
      rewrite Forall_forall in Hlive. exact (Hlive (q, k) Hin).
    + split; [reflexivity|]. unfold len_word. rewrite LEN. reflexivity.
  - cbn [ms_mem]. split; [exact ART'|]. split; [exact MI' | exact ST'].
Qed.

End WriteA.

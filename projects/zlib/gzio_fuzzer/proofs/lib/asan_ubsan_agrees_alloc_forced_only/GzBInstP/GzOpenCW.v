(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_defs B.D_kit B.I_lift B.I_lkit B.Zh_kit B.ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.D_iface B.D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzLib Gz.GzRel Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodes GzH.GzioHarness GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt GzInst.GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.KitB GzA.ImplMA GzB.GzContractsB GzB.WalkB GzA.RzCPSI GzA.ImplMAW GzB.GzContractsBW GzB.GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzA.NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.TrapK GzBH.MuslBridgeMF GzBH.MuslBridgeMR GzBH.MuslOpenGB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessMkB GzBInstP.HarnessMkW GzBInstP.GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBS.PGz_openB1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation open_ignored_flags := LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags.

(** The open node's step, as GzA/ImplMAW's prog_free hands it: lps's nsafe at the call's model. *)
Lemma nsafe_of_step : forall n mo rsp mo1 evs, gnstepAW n mo rsp mo1 evs -> nsafe n mo.
Proof. intros n mo rsp mo1 evs (_ & _ & H). exact H. Qed.

Section OpenCW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** openat at any gz word, from a pinned AST state, read by every refusal word. *)
Lemma og_trap_any : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (open_node p fl) msT -> nsafe (open_node p fl) mo0 ->
  cpsI bsegs (eq ct) (trap_wd RT Σ (open_node p fl) mo0 msT).
Proof.
  intros Σ PMc mo0 msT ct p fl Hc Hat Hsafe. unfold open_node in *.
  destruct (Z.ldiff fl open_ignored_flags =? 0).
  - exact (trap_openMRW RT AF Σ PMc mo0 msT ct p Hc Hat Hsafe).
  - exact (trap_openMW RT AF ARTW Σ PMc mo0 msT ct p fl Hc Hat Hsafe).
Qed.

(** From open(P, fl, 438)'s entry through its openat trap, read by every refusal word ([trap_wd]): the trap's step from
    the call's model, and the frame, the client's bytes and the path at the trap. *)
Lemma og_trap : forall (Σ : rts RT) (PMc : Model -> Prop) (fl P : Z) (path : list Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (g : word) (cf : config),
  In fl GZ_OPEN_WORDS -> mat_stable PMc -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  lo + 128 <= usp -> usp + 16 <= USTACK_TOP ->
  0 <= P -> P + zlen path + 1 <= lo -> cstr bsegs m P path ->
  ro_cells bsegs m B.D_iface.SSP_GUARD [C8 g] ->
  nsafe (open_node (bytes_of path) fl) (cfg_model cf) ->
  ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz P) (wz fl) (wz 438) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                          s8 s9 s10 s11 t3 t4 t5 t6 F fc B.D_iface.e_open m)) cf ->
  cpsI bsegs (eq cf) (fun (w : list bool) c' => exists (m5 : mem) (junk : list byte),
      trap_wd RT Σ (open_node (bytes_of path) fl) (cfg_model cf)
        (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5) w c'
      /\ ACP RT Σ usp (fun _ => False) m m5 /\ wmono bsegs m m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 438); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m5 lo (usp + -96) /\ cstr bsegs m5 P path).
Proof.
  intros until cf. intros Hfl MST ART4 MI4 STK4 LOW LOS SHL LOU UT P0 PLO CS SSP4 NS HA.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof (af_got_lib RT AF Σ m ART4) as (_ & GOT).
  pose proof (openG_walkA fl usp P ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo g Hfl STK4 LOS ltac:(ul) ltac:(ul) GOT SSP4 MI4) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  eapply cps_cpsI.
  { eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc (cfg_model cf)) _ _ (pin_mat_stable PMc _ MST) W1') |
                        intros c0 <-; exact HAp |].
    intros c1 Hc1. exact Hc1. }
  intros TT c1 Hc1 Hk.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m5 & junk & -> & MU5 & WM5 & MI5 & FR5 & ST5) & Hc1'). clear Hc1.
  assert (ART5 : ART RT Σ m5).
  { apply (af_frame RT AF Σ m m5 (usp - 96) ART4); [ul| |exact WM5].
    intros a Ha. apply MU5. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. left. ul. }
  assert (AC5 : ACP RT Σ usp (fun _ => False) m m5)
    by exact (ACP_munch_low RT AF Σ m m5 usp lo (usp - 96) usp ART4 LOW LOS SHL ltac:(ul) ltac:(lia) MU5).
  assert (CS5 : cstr bsegs m5 P path).
  { destruct CS as [BA FA]. split; [| exact FA]. apply (bytes_at_agree bsegs m m5 _ _ BA). intros x Hx.
    unfold gz_bytes in Hx. rewrite length_map, length_app in Hx. cbn [length] in Hx. unfold zlen in PLO.
    apply MU5. cbn [outside]. split; [| exact I]. lia. }
  assert (AT : at_node bsegs (open_node (bytes_of path) fl)
                 (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5)).
  { apply og_at_node; [exact Hfl | | | exact CS5]; unfold zlen in PLO; unfold USTACK_TOP in UT; lia. }
  apply (og_trap_any Σ PMc (cfg_model cf) _ c1 (bytes_of path) fl Hc1' AT NS TT c1 eq_refl).
  intros w c' Hw. apply Hk.
  exists m5, junk. split; [exact Hw|].
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact CS5].
Qed.

(** From the openat trap's fd at an 'e' word to musl's fcntl trap and through it, read by every word (no bit). *)
Lemma og_fc_trap : forall (Σ : rts RT) (fl P fd : Z) (gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (c : config),
  In fl GZ_OPEN_WORDS -> ocl fl = true -> 3 <= fd <= 4096 ->
  stk bsegs m lo (usp + -96) -> SEGTOP_A <= lo -> lo + 128 <= usp -> usp < 2 ^ 64 -> mem_inv bsegs m ->
  ASTA RT Σ (fun _ => True) (eq (og_ret fl usp P gp tp t1 t2 (wz fd) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)) c ->
  cpsI bsegs (eq c) (fun (w : list bool) c' => exists s0' : word,
      trap_wd RT Σ (NFcntl fd) (cfg_model c)
        (og_fc usp P fd gp tp t1 t2 s0' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m) w c').
Proof.
  intros until c. intros Hfl Hcl Hfd ST LO0 LO UT MI HA.
  pose proof (asta_pin RT Σ _ _ c HA) as HAp.
  pose proof (openG_walkB_fc fl usp P fd gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
                Hfl Hcl ST LO0 LO UT Hfd MI) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  eapply cps_cpsI.
  { eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin (fun _ => True) (cfg_model c)) _ _
                                 (pin_mat_stable _ _ mat_stable_true) W1') |
                        intros c0 <-; exact HAp |].
    intros c1 Hc1. exact Hc1. }
  intros TT c1 Hc1 Hk.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (s0' & ->) & Hc1'). clear Hc1.
  assert (AT : at_node bsegs (NFcntl fd) (og_fc usp P fd gp tp t1 t2 s0' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)).
  { split; [reflexivity|]. split; [lia|]. split; [reflexivity | reflexivity]. }
  apply (trap_fcntlMW RT AF Σ (fun _ => True) (cfg_model c) _ c1 fd Hc1' AT TT c1 eq_refl).
  intros w c' Hw. apply Hk. exists s0'. exact Hw.
Qed.

(* ------------------------------------------------------------------------- *)
(* The statement at the instance                                             *)
(* ------------------------------------------------------------------------- *)

Section Inst.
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

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** The callees' entries on the ASan image: musl's open. *)
Variables (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpco : cpc_of COpen = B.D_iface.e_open.

Theorem gA_open_cspecAW :
  GzBS.PGz_openB1.open_cspecAW GOPS gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepAW cpc_of cstack_of.
Proof.
  unfold GzBS.PGz_openB1.open_cspecAW, call_contract_AW.
  intros O P path md cl ex nb fP kP Hmd Hzl ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  cbv beta.
  match goal with |- implMAWk _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (-> & -> & -> & CS & CLI & INF & FP1 & FP2 & P8 & (ve & ENO) & (g & SSP)).
  set (fl := gz_oflag md cl ex nb) in *.
  assert (Hfl : In fl GZ_OPEN_WORDS) by exact (gz_oflag_words md cl ex nb Hmd).
  pose proof (gz_words_range fl Hfl) as Rfl.
  rewrite (gz_words_lf fl Hfl).
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  rewrite Esp, Hcpco in HA.
  (* the path: its 16 bytes in one of the caller's fake frames, below lo *)
  assert (INFS : In (fP, kP) (rt_frames RT Σ)) by exact (HCF _ INF).
  pose proof (af_frames_range RT AF Σ m fP kP ART0 INFS) as (FPp & FR & FL & _).
  pose proof (fs_size_pos kP) as FSP.
  assert (PLO : P + zlen path + 1 <= lo) by (unfold STACK_WIN in *; lia).
  assert (P0 : 0 <= P) by lia.
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  (* errno and the stack guard: client statics *)
  assert (CSE : forall x, TP_A - 164 <= x < TP_A - 160 -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply B.D_clx.client_static_intro. unfold TP_A in Hx. lia. }
  assert (CSS : forall x, B.D_iface.SSP_GUARD <= x < B.D_iface.SSP_GUARD + 8 ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply B.D_clx.client_static_intro. unfold B.D_iface.SSP_GUARD in Hx. lia. }
  (* the post, from open's return *)
  assert (POST : forall (s' : GSt) (rr : Z + Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP RT Σ usp Pfp m m' -> (forall x, Pfp x -> TP_A - 164 <= x < TP_A - 160) ->
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      (match rr with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end) ->
      errno_cellA m' ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' RR EN' HA3.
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
          (* the lib's cells: apart from errno *)
          apply (ACP_lib RT Σ usp Pfp m m' ACm LB). intros x Hx Hp. pose proof (lib_errno_out _ Hx) as LE.
          pose proof (HPf _ Hp) as H1. unfold ERRNO_IV in LE. cbn [outside] in LE. lia. }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & _).
              exact (Ho1 (HPf _ Hp)).
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split.
        { intros x Hx. split; [| apply WM'].
          destruct (outside_fp_in_o O _ Hx) as ([q k] & Hin & Hq). cbn [fst snd] in Hq.
          assert (Hiv : In (gaddr q, gaddr q + k) (fp_of gaddr O))
            by (unfold fp_of; apply in_map_iff; exists (q, k); split; [reflexivity | exact Hin]).
          rewrite Forall_forall in OW. destruct (OW _ Hiv) as (K1 & _ & K3 & K4 & _). cbn [fst snd] in K1, K3, K4.
          apply ACm.
          + right; right; left. exists (gaddr q), k. split; [| lia].
            rewrite Forall_forall in HLV. exact (HLV _ Hin).
          + intros Hp. pose proof (HPf _ Hp). unfold TP_A, SEGTOP_A in *. lia. }
        split; [exact RR | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the model: open, one bit when its node may refuse at the call's model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply (bindW (if fs_refusable (open_node (bytes_of path) fl) (cfg_model cf) then 1 else 0) 0);
    [apply Nat.add_0_r|].
  unfold g_sys_open. apply getW. cbv beta zeta.
  rewrite (gz_words_lf fl Hfl).
  destruct (open_guard s (bytes_of path) fl) eqn:G; [apply unrW|].
  set (n := open_node (bytes_of path) fl).
  set (dec := dec_open_g (gs_fds s) (open_okb s (bytes_of path) fl)).
  rewrite <- (Nat.add_0_r (if fs_refusable n (cfg_model cf) then 1 else 0)).
  intros Hup.
  (* lps's nsafe at the open node, from the model's step there (implMAW's prog_free) *)
  assert (NS : nsafe n (cfg_model cf)).
  { destruct Hup as [_ Hpf]. unfold mbind, msys, enode in Hpf. cbn [bind fst snd prog_free] in Hpf.
    destruct Hpf as [(rsp & mo1 & evs & Hst) _]. exact (nsafe_of_step _ _ _ _ _ Hst). }
  (* the machine, to the openat trap and through it, read by every refusal word *)
  pose proof (og_trap Σ PMc fl P path ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m lo usp g cf Hfl MST ART0 MI STK0 LOW LOI SH ltac:(ul) UTOP P0 PLO CS SSP NS HA)
    as OGT.
  set (mo0 := cfg_model cf) in *.
  refine (sysAW n dec _ 0 s _ cf _ OGT _ Hup).
  intros w c' (m5 & junk & (eff & mo1 & w' & Hst & Hbit & Ho & HA5) & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & CS5).
  exists (strip eff), mo1. split; [exact Hst|].
  split; [revert Hbit; unfold n, mo0; destruct (fs_refusable (open_node (bytes_of path) fl) (cfg_model cf));
          [intros [Hb _]; exact Hb | intros _; exact I]|].
  split; [exact Ho|].
  intros v Hd.
  (* the answer *)
  pose proof Hst as (_ & Hn & _).
  destruct (open_node_shape _ _ _ _ _ Hn) as (r & Er).
  assert (Ens : forall ms, nretA ms eff = nretA ms (mkEffect r [] [])).
  { intros ms. change (nret ms eff = nret ms (mkEffect r [] [])). transitivity (nret ms (strip eff));
      [symmetry; apply nret_strip | rewrite Er; reflexivity]. }
  unfold og_svc in HA5.
  rewrite Ens, nretA_svc, mkR_set_a0, pc_bdeec in HA5.
  rewrite Er in Hd. destruct (dec_open_g_Some' _ _ _ _ Hd) as [Hd' Hv].
  assert (SSP5 : ro_cells bsegs m5 B.D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree bsegs m m5 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSS; lia | cbv beta; lia]. }
  assert (ENO5 : rw_cells bsegs m5 (TP_A - 164) [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m5 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSE; lia | cbv beta; lia]. }
  assert (ENO5' : rw_cells bsegs m5 (bv_unsigned tp + -164) [C4 ve])
    by (rewrite EUT; replace (TP_A + -164) with (TP_A - 164) by lia; exact ENO5).
  destruct (dec_rz_fd_cases r v Hd') as [(e & -> & -> & He) | (Ev & Hv3)].
  - (* openat failed: open returns -1 with errno set, no fcntl *)
    replace (0 <=? - e) with false by (symmetry; apply Z.leb_gt; lia).
    apply retW. cbv beta.
    replace ((0 <=? - e) && negb (Z.land fl O_CLOEXEC =? 0)) with false
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply (bindW 0 0); [reflexivity|]. apply retW. cbv beta.
    rewrite errno_ret_wz in HA5.
    pose proof (asta_pin RT Σ _ _ c' HA5) as HA5p.
    eapply (retAW RT AF _ s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openG_walkB_err fl usp P e ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 F fc m5 lo g ve junk Hfl ST5 LOI ltac:(ul) ltac:(ul) He FR5 SSP5 ENO5'
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI5). }
    intros c3 Hc3. cbv beta.
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m6 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU6 & WM6 & MI6 & ER6 & ST6)) & Hc3').
    rewrite EUT in MU6, ER6.
    assert (ART6 : ART RT Σ m6).
    { apply (af_frame RT AF Σ m5 m6 (usp - 112) ART5); [ul| |exact WM6].
      intros a Ha. apply MU6. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
      split; [| exact I]. intros Hr. apply Ha. right; left. apply B.D_clx.client_static_intro. unfold TP_A in Hr. lia. }
    assert (AC6 : ACP RT Σ usp (fun x => TP_A + -164 <= x < TP_A + -164 + 4) m5 m6)
      by exact (ACP_munch2 RT AF Σ m5 m6 usp lo (usp + -112) (usp + -96) _ _ ART5 LOW LOI SH ltac:(ul) ltac:(lia) MU6).
    rewrite <- Esp in Hc3'.
    apply (POST s (inr (- - e)) m6 c3 (wz (-1)) (fun x => TP_A + -164 <= x < TP_A + -164 + 4)
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_weak RT Σ usp _ _ m m6 (ACP_trans RT Σ usp _ _ m m5 m6 AC5 AC6) ltac:(intros x [H|H]; [destruct H | exact H]))).
    + intros x H. lia.
    + exact (wmono_trans _ _ _ _ WM5 WM6).
    + exact MI6.
    + exact ST6.
    + exact ART6.
    + reflexivity.
    + exists (wz e). replace (TP_A - 164) with (TP_A + -164) by lia. exact ER6.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* openat succeeded: the fd, the ghost's new entry *)
    destruct Hv as [Hv | (Ea & OK & Free)]; [lia|].
    replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
    assert (Er' : r = wz v) by (rewrite Ev; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Er' in HA5.
    apply (bindW 0 0); [reflexivity|]. apply updW. apply retW. cbv beta.
    set (s' := open_ghost (bytes_of path) fl v s).
    assert (GK : ghost_keep s s') by (unfold s'; rewrite Ea; exact (ghost_keep_open _ _ s G OK Free)).
    replace (sys_failed v) with false
      by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    destruct (ocl fl) eqn:Hcl.
    + (* 'e': musl's fcntl(fd, F_SETFD, FD_CLOEXEC), whose answer it ignores *)
      replace ((0 <=? v) && negb (Z.land fl O_CLOEXEC =? 0)) with true
        by (unfold ocl in Hcl; rewrite Hcl; symmetry; apply andb_true_iff; split; [apply Z.leb_le; lia | reflexivity]).
      apply (bindW 0 0); [reflexivity|].
      unfold g_sys_fcntl.
      replace ((F_SETFD =? F_SETFD) && fd_rangeb v) with true by (rewrite Z.eqb_refl, fd_ok_range by lia; reflexivity).
      refine (sysAW (NFcntl v) (dec_rz zero_ok) (fun _ => mret tt) 0 s' _ c' _
                (og_fc_trap Σ fl P v gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 lo usp c'
                   Hfl Hcl Hv3 ST5 LOI ltac:(ul) ltac:(ul) MI5 HA5) _).
      intros w2 c'' (s0' & (eff2 & mo2 & w2' & Hst2 & Hbit2 & Ho2 & HA6)).
      exists (strip eff2), mo2. split; [exact Hst2|]. split; [exact I|]. split; [exact Ho2|].
      intros a Ha. apply retW. cbv beta.
      pose proof Hst2 as (_ & Hn2 & _).
      destruct (fcntl_node_shape _ _ _ _ Hn2) as (r2 & Er2).
      assert (Ens2 : forall ms, nretA ms eff2 = nretA ms (mkEffect r2 [] [])).
      { intros ms. change (nret ms eff2 = nret ms (mkEffect r2 [] [])). transitivity (nret ms (strip eff2));
          [symmetry; apply nret_strip | rewrite Er2; reflexivity]. }
      unfold og_fc in HA6. rewrite Ens2, nretA_svc, mkR_set_a0, pc_b3d58 in HA6.
      pose proof (asta_pin RT Σ _ _ c'' HA6) as HA6p.
      eapply (retAW RT AF _ s' _ Σ (fun _ => True) (cfg_model c'') _ _ c'' mat_stable_true HA6p).
      { intros ms <-. exact (openG_walkC_ok usp P v ra gp tp t1 t2 s0' s0 s1 r2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                               s11 t3 t4 t5 t6 F fc m5 lo g junk ST5 LOI ltac:(ul) ltac:(ul) ltac:(lia) FR5 SSP5 MI5). }
      intros c3 Hc3. cbv beta.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5
                                                       & u6 & F6 & ->) & ST6) & Hc3').
      rewrite <- Esp in Hc3'.
      apply (POST s' (inl v) m5 c3 (wz v) (fun _ => False) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
               (gfd_ok_keep s s' GK GF) eq_refl GK AC5).
      * intros x [].
      * exact WM5.
      * exact MI5.
      * exact ST6.
      * exact ART5.
      * split; [reflexivity | lia].
      * exists ve. exact ENO5.
      * exact (asta_true RT _ _ _ _ Hc3').
    + (* no 'e': open returns the fd *)
      replace ((0 <=? v) && negb (Z.land fl O_CLOEXEC =? 0)) with false
        by (unfold ocl in Hcl; rewrite Hcl; symmetry; apply andb_false_iff; right; reflexivity).
      apply (bindW 0 0); [reflexivity|]. apply retW. cbv beta.
      pose proof (asta_pin RT Σ _ _ c' HA5) as HA5p.
      eapply (retAW RT AF _ s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
      { intros ms <-. exact (openG_walkB_ok fl usp P v ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m5 lo g junk Hfl Hcl ST5 LOI ltac:(ul) ltac:(ul) ltac:(lia) FR5 SSP5
                               MI5). }
      intros c3 Hc3. cbv beta.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5
                                                       & u6 & F6 & ->) & ST6) & Hc3').
      rewrite <- Esp in Hc3'.
      apply (POST s' (inl v) m5 c3 (wz v) (fun _ => False) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
               (gfd_ok_keep s s' GK GF) eq_refl GK AC5).
      * intros x [].
      * exact WM5.
      * exact MI5.
      * exact ST6.
      * exact ART5.
      * split; [reflexivity | lia].
      * exists ve. exact ENO5.
      * exact (asta_true RT _ _ _ _ Hc3').
Qed.

End Inst.

End OpenCW.

(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_defs B.D_kit B.I_lift B.I_lkit B.Zh_kit B.ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.D_iface B.C3_MuslStr B.D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzRel Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodes GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt GzInst.GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.KitB GzA.ImplMA GzB.GzContractsB GzB.WalkB GzB.IcptGz GzB.I_strrchrL GzA.RzCPSI GzA.ImplMAW GzB.GzContractsBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzA.NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessProP GzBH.HarnessTplP GzBH.HarnessPreP GzBH.MuslSealB GzBH.TrapK GzBH.MuslBridgeMF GzBH.HarnessBridgeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessMkB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The may-fail instance's word-form steps (node relation gnstepAW, obsF)    *)
(* ------------------------------------------------------------------------- *)

Lemma getW : forall {B} k (f : GSt -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMAWk bsegs gnstepAW obsF k (f s) s Q c -> implMAWk bsegs gnstepAW obsF k (mbind mget f) s Q c.
Proof. intros B k f s Q c H. exact H. Qed.

Lemma unrW : forall {A} k s (Q : A -> GSt -> config -> Prop) c, implMAWk bsegs gnstepAW obsF k munr s Q c.
Proof. intros A k s Q c [Hu _]. exfalso. apply (Hu [] (cfg_model c)). cbn. repeat split. Qed.

Lemma retW : forall {A} (a : A) s (Q : A -> GSt -> config -> Prop) c,
  Q a s c -> implMAWk bsegs gnstepAW obsF 0 (mret a) s Q c.
Proof. intros A a s Q c H. eapply implMAWk_ret. all: first [exact GzA.NodeObs.obsF_refl | exact H]. Qed.

Lemma updW : forall (f : GSt -> GSt) s (Q : unit -> GSt -> config -> Prop) c,
  Q tt (f s) c -> implMAWk bsegs gnstepAW obsF 0 (mupd f) s Q c.
Proof.
  intros f s Q c HQ _.
  eapply cpsI_conseq; [apply (cpsI_word_end bsegs (eq c) (eq c) (cps_refl bsegs _)) | intros c0 E; exact E |].
  intros w c' <-. exists tt, (f s). split; [exact HQ|]. intros rest. exists (cfg_model c).
  split; [cbn; repeat split | apply GzA.NodeObs.obsF_refl].
Qed.

(** Two pieces, [k] bits then [j], read as [n]. *)
Lemma bindW : forall (k j n : nat) {A B} (x : @M GSt A) (f : A -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  (k + j)%nat = n ->
  implMAWk bsegs gnstepAW obsF k x s (fun a s' c' => implMAWk bsegs gnstepAW obsF j (f a) s' Q c') c ->
  implMAWk bsegs gnstepAW obsF n (mbind x f) s Q c.
Proof.
  intros k j n A B x f s Q c <- H. eapply implMAWk_bind.
  all: first [exact obsF_sym' | exact obsF_trans' | exact gAW_nstep_obs | exact gAW_obs_fdfs | exact H
             | (intros a s' c' Ha; exact Ha)].
Qed.

(** A node and the rest: GzA/ImplMAW's [implMAWk_sys] from the trap's word-indexed walk, the answer decoded (a
    decode that fails is ruled out by the refinement's [unr_free] premise). *)
Lemma sysAW : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) (j : nat) s
    (Q : B -> GSt -> config -> Prop) c (P : list bool -> config -> Prop),
  cpsI bsegs (eq c) P ->
  (forall w c', P w c' -> exists rsp mo1, gnstepAW n (cfg_model c) rsp mo1 []
      /\ (if fs_refusable n (cfg_model c) then refused n (cfg_model c) rsp = hd false w else True)
      /\ obsF mo1 (cfg_model c') /\ forall a, dec rsp = Some a -> implMAWk bsegs gnstepAW obsF j (k a) s Q c') ->
  implMAWk bsegs gnstepAW obsF ((if fs_refusable n (cfg_model c) then 1 else 0) + j) (mbind (msys n dec) k) s Q c.
Proof.
  intros B n dec k j s Q c P HP Hk.
  apply (bindW (if fs_refusable n (cfg_model c) then 1 else 0) j _ (msys n dec) k s Q c eq_refl).
  intros Hup.
  refine (implMAWk_sys bsegs gnstepAW obsF n dec s _ c P HP _ Hup).
  intros w c' HPw. destruct (Hk w c' HPw) as (rsp & mo1 & Hst & Hb & Ho & Hc).
  destruct (dec rsp) as [a|] eqn:Hd.
  - exists rsp, mo1, a. split; [exact Hst|]. split; [exact Hb|]. split; [exact Hd|]. split; [exact Ho|].
    exact (Hc a eq_refl).
  - exfalso. apply (proj1 Hup [] mo1). cbn [msys enode tpath]. exists rsp, mo1, [], []. split; [exact Hst|].
    rewrite Hd. cbn. repeat split.
Qed.

Section MkW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SLC : strlen_icontract RT.
Hypothesis MSC : memset_icontract RT e_memset.
Hypothesis SRC : strrchr_icontract RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** From __wrap_mkstemp's entry through the openat trap, read by every refusal word ([trap_wd]): the trap's step from
    the call's model, and the frame, the client's bytes and the sealed name at the trap. *)
Lemma mkW_trap : forall (Σ : rts RT) (PMc : Model -> Prop)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp T fT : Z) (kT : nat) (g : word) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  lo + RT_STACK + 128 <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  In (fT, kT) (rt_frames RT Σ) -> fT <= T -> T + 16 <= fT + fs_size kT - 8 -> T mod 8 = 0 ->
  bytes_at bsegs m T (gz_bytes HW_TPL0) -> acc bsegs m T 12 -> rng_class RT Σ T 12 ->
  ro_cells bsegs m B.D_iface.SSP_GUARD [C8 g] ->
  ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                          s11 t3 t4 t5 t6 F fc HW_MKSTEMP m)) cf ->
  cpsI bsegs (eq cf) (fun (w : list bool) c' => exists (m5 : mem) (junk : list byte)
        (t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      trap_wd RT Σ (NOpenF (bytes_of GZIO_NAME) OPEN_FL) (cfg_model cf)
        (mk_svc ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc usp T m5)
        w c'
      /\ ACP RT Σ usp (fun x => T + 5 <= x < T + 11) m m5 /\ wmono bsegs m m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3'; C8 a4'; C8 a5';
                                         C8 a6'; C8 a7']
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until cf. intros FDO MST ART0 MI0 STK0 LOW LOS SHL LOU UT U16 INF FT1 FT2 T8 TPL ACC0 RNG SSP HA.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  pose proof (af_frames_range RT AF Σ m fT kT ART0 INF) as (FP & FR & FL & _).
  pose proof (fs_size_pos kT) as FSP.
  assert (TLO : T + 16 <= lo) by (unfold STACK_WIN in *; lia).
  (* the template lies apart from the stack guard: the fake frame is below 0x10000 or above SEGTOP_A *)
  assert (TSSP : B.D_iface.SSP_GUARD + 8 <= T \/ T + 16 <= B.D_iface.SSP_GUARD)
    by (destruct FL; unfold B.D_iface.SSP_GUARD, SEGTOP_A in *; lia).
  assert (CSS : forall x, B.D_iface.SSP_GUARD <= x < B.D_iface.SSP_GUARD + 8 ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply B.D_clx.client_static_intro. unfold B.D_iface.SSP_GUARD in Hx. lia. }
  eapply cps_cpsI.
  { exact (mk_seal RT AF SLC MSC SRC Σ (pin PMc mo0) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6 F fc m lo usp T fT kT cf (pin_fdfs_only PMc mo0 FDO) (pin_mat_stable PMc mo0 MST)
             ART0 MI0 STK0 LOW LOS SHL LOU UT U16 INF FT1 FT2 T8 TPL ACC0 RNG HAp). }
  intros TT c4 Hc4 Hk.
  destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                                              & t6' & F' & -> & ART4 & MI4 & WM4 & ST4 & AC4 & BN4) & Hc4').
  clear Hc4.
  assert (SSP4 : ro_cells bsegs m4 B.D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree bsegs m m4 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC4; [apply CSS; lia | cbv beta; lia]. }
  apply (mk_walk RT AF Σ PMc mo0 ra gp tp t0' t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4'
           t5' t6' F' fc m4 lo usp T g c4 MST ART4 MI4 ST4 LOW LOS SHL ltac:(ul) UT ltac:(lia) ltac:(lia) SSP4 BN4 Hc4'
           (t_alt TT) c4 eq_refl).
  intros c1 (m5 & junk & Hc1 & Hat & Hsafe & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
  apply (trap_openMW RT AF ARTW Σ PMc mo0 _ c1 (bytes_of GZIO_NAME) OPEN_FL Hc1 Hat Hsafe TT c1 eq_refl).
  intros w c' Hw. apply Hk.
  exists m5, junk, t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'.
  split; [exact Hw|].
  split; [apply (ACP_weak RT Σ usp _ _ m m5 (ACP_trans RT Σ usp _ _ m m4 m5 AC4 AC5)); intros x [H|H];
          [exact H | destruct H]|].
  split; [exact (wmono_trans _ _ _ _ WM4 WM5)|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** A model [ret] over an evt stretch from a pinned config (HarnessMkB's [retA] in the word form). *)
Lemma retAW : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) (Σ : rts RT) PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') -> implMAWk bsegs gnstepAW obsF 0 (mret a) s Q c.
Proof.
  intros A a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin RT Σ PMc mo0 Pm c HA) as [_ Ho0].
  eapply (implMAWk_cps bsegs gnstepAW obsF) with (P' := ASTA RT Σ (pin PMc mo0) Pm').
  all: first [exact obsF_sym' | exact obsF_trans' | exact gAW_nstep_obs | exact gAW_obs_fdfs | idtac].
  - eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
    + intros c0 E. subst c0. exact HA.
    + intros c' H. exact H.
  - intros c' H. split; [| apply retW; exact (Hk c' H)].
    destruct (asta_unpin RT Σ PMc mo0 Pm' c' H) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.

(* ------------------------------------------------------------------------- *)
(* The statement                                                             *)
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

(** GzAH/HarnessBridgeW's [mkstemp_stmtMW] at the may-fail ASan instance. *)
Theorem gA_mkstemp_stmtMW :
  mkstemp_stmtMW GOPS gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepAW MK_STK.
Proof.
  intros T fT kT ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMAWk _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (E0 & CLI & INF & FT1 & FT2 & T8 & TPL & (ve & ENO) & (g & SSP)). subst a0.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  pose proof (Forall_inv HBS) as HB. cbv beta iota in HB. destruct (HB ltac:(lia)) as (ACC0 & RNG). clear HBS HB.
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  unfold MK_STK in Hlo.
  assert (INFS : In (fT, kT) (rt_frames RT Σ)) by exact (HCF _ INF).
  pose proof (af_frames_range RT AF Σ m fT kT ART0 INFS) as (FP & FR & FL & _).
  pose proof (fs_size_pos kT) as FSP.
  assert (TLO : T + 16 <= lo) by (unfold STACK_WIN in *; lia).
  rewrite Esp in HA.
  set (mo0 := cfg_model cf) in *.
  (* errno: a client static, apart from the template *)
  assert (CSE : forall x, D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4 -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply B.D_clx.client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. lia. }
  assert (CSS : forall x, B.D_iface.SSP_GUARD <= x < B.D_iface.SSP_GUARD + 8 ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply B.D_clx.client_static_intro. unfold B.D_iface.SSP_GUARD in Hx. lia. }
  assert (TSSP : B.D_iface.SSP_GUARD + 8 <= T \/ T + 16 <= B.D_iface.SSP_GUARD)
    by (destruct FL; unfold B.D_iface.SSP_GUARD, SEGTOP_A in *; lia).
  assert (TERR : D_defs.ERRNO_A + 4 <= T \/ T + 16 <= D_defs.ERRNO_A)
    by (destruct FL; unfold D_defs.ERRNO_A, D_defs.TP_A, SEGTOP_A in *; lia).
  (* the machine, to the openat trap and through it, read by every refusal word *)
  pose proof (mkW_trap Σ PMc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                m lo usp T fT kT g cf FDO MST ART0 MI STK0 LOW LOI SH ltac:(ul) UTOP U16 INFS FT1 FT2 T8 TPL ACC0 RNG
                SSP HA) as MKW.
  (* the post, from the return of open to the harness *)
  assert (POST : forall (s' : GSt) (rr : Z + Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP RT Σ usp Pfp m m' -> (forall x, Pfp x -> (T <= x < T + 12) \/ (D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4)) ->
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      a0' = gzw (match rr with inl fd => fd | inr _ => -1 end) ->
      (match rr with inl fd => 3 <= fd <= 4096 | inr _ => True end) ->
      bytes_at bsegs m' T (gz_bytes (GZIO_NAME ++ [0])) -> (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' A0 RR BN' EN' HA3.
    unfold QQ. exists Σ. split.
    - eapply asta_mono; [exact HA3|]. intros ms <-. split.
      + exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|]. split.
        { split; [| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))].
          apply (genvA_state_p c s s' m' [] sp tp lo); [| exact GF' | exact Ep].
          split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
          split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
          split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
          split; [exact CO|]. split; [exact FO|].
          (* the lib's cells: below the template, apart from errno *)
          apply (ACP_lib RT Σ usp Pfp m m' ACm LB). intros x Hx Hp. pose proof (lib_rangeA _ Hx) as R.
          destruct (HPf _ Hp) as [H1|H1]; [lia | exact (lib_not_errno x Hx H1)]. }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & Ho2 & _).
              destruct (HPf _ Hp) as [H1|H1]; [exact (Ho1 H1)|].
              apply Ho2. unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A. lia.
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split; [apply keeps_nil|].
        split; [exact A0|]. split; [exact RR|]. split; [exact BN' | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the model: open, one bit when its node may refuse at the call's model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply (bindW (bit_of MK_NODE cf) 0); [apply Nat.add_0_r|].
  unfold g_sys_open. apply getW. cbv beta zeta.
  destruct (open_guard s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)) eqn:G; [apply unrW|].
  change (Z.lor MKSTEMP_FLAGS O_LARGEFILE) with OPEN_FL in *.
  change (open_node (bytes_of GZIO_NAME) OPEN_FL) with (NOpenF (bytes_of GZIO_NAME) OPEN_FL).
  replace (bit_of MK_NODE cf)
    with ((if fs_refusable (NOpenF (bytes_of GZIO_NAME) OPEN_FL) (cfg_model cf) then 1 else 0) + 0)%nat
    by (unfold bit_of, MK_NODE; rewrite ?Nat.add_0_r; reflexivity).
  apply (sysAW _ _ _ 0 s _ cf _ MKW).
  intros w c' (m5 & junk & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
               & (eff & mo1 & w' & Hst & Hbit & Ho & HA5) & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
  exists (strip eff), mo1. split; [exact Hst|].
  split; [revert Hbit; fold mo0; destruct (fs_refusable (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0);
          [intros [Hb _]; exact Hb | intros _; exact I]|].
  split; [exact Ho|].
  intros v Hd.
  (* the answer *)
  pose proof Hst as (_ & Hn & _). cbn [nstep] in Hn.
  destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hn) as (_ & (r & Er) & _ & _).
  assert (Ens : forall ms, nretA ms eff = nretA ms (mkEffect r [] [])).
  { intros ms. change (nret ms eff = nret ms (mkEffect r [] [])). transitivity (nret ms (strip eff));
      [symmetry; apply nret_strip | rewrite Er; reflexivity]. }
  unfold mk_svc in HA5.
  rewrite Ens, nretA_svc, mkR_set_a0, pc_bdeec in HA5.
  rewrite Er in Hd. destruct (dec_open_g_Some' _ _ _ _ Hd) as [Hd' Hv].
  pose proof (asta_pin RT Σ _ _ c' HA5) as HA5p.
  assert (SSP5 : ro_cells bsegs m5 B.D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree bsegs m m5 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSS; lia | cbv beta; lia]. }
  assert (ENO5 : rw_cells bsegs m5 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m5 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSE; lia | cbv beta; lia]. }
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  destruct (dec_rz_fd_cases r v Hd') as [(e & -> & -> & He) | (Ev & Hv3)].
  - (* openat failed: open returns -1 with errno set *)
    replace (0 <=? - e) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite errno_ret_wz in HA5p.
    eapply (retAW (- e) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_err usp T e ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g ve junk ST5 LOI ltac:(ul) ltac:(ul) He FR5 SSP5
                             ltac:(rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO5; unfold TP_A; exact ENO5)
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply (bindW 0 0); [reflexivity|]. apply retW. apply retW.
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
    apply (POST s (inr (- - e)) m6 c3 (wz (-1)) (fun x => (T + 5 <= x < T + 11) \/ (TP_A + -164 <= x < TP_A + -164 + 4))
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_trans RT Σ usp _ _ m m5 m6 AC5 AC6)).
    + intros x [H|H]; [left; lia | right; unfold D_defs.ERRNO_A, D_defs.TP_A; unfold TP_A in H; lia].
    + exact (wmono_trans _ _ _ _ WM5 WM6).
    + exact MI6.
    + exact ST6.
    + exact ART6.
    + symmetry. apply gzw_wz.
    + exact I.
    + apply (bytes_at_agree bsegs m5 m6 _ _ BN5). intros x Hx.
      change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
      apply MU6. cbn [outside]. split; [ul|]. split; [| exact I].
      unfold TP_A, SEGTOP_A, D_defs.ERRNO_A, D_defs.TP_A in *. lia.
    + exists (wz e). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER6. exact ER6.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* openat succeeded: the fd *)
    destruct Hv as [Hv | (Ea & OK & Free)]; [lia|].
    replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
    assert (Er' : r = wz v) by (rewrite Ev; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Er' in HA5p.
    apply (bindW 0 0); [reflexivity|]. apply updW. cbv beta.
    set (s' := open_ghost (bytes_of GZIO_NAME) OPEN_FL v s).
    eapply (retAW v s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_ok usp T v ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g junk ST5 LOI ltac:(ul) ltac:(ul) ltac:(lia) FR5 SSP5
                             MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply (bindW 0 0); [reflexivity|]. apply retW. apply retW.
    replace (sys_failed v) with false
      by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                                                     & F6 & ->) & ST6) & Hc3').
    rewrite <- Esp in Hc3'.
    assert (GK : ghost_keep s s').
    { unfold s'. rewrite Ea. exact (ghost_keep_open _ _ s G OK Free). }
    apply (POST s' (inl v) m5 c3 (wz v) (fun x => T + 5 <= x < T + 11) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
             (gfd_ok_keep s s' GK GF) eq_refl GK AC5).
    + intros x H. left. lia.
    + exact WM5.
    + exact MI5.
    + exact ST6.
    + exact ART5.
    + symmetry. apply gzw_wz.
    + lia.
    + exact BN5.
    + exists ve. exact ENO5.
    + exact (asta_true RT _ _ _ _ Hc3').
Qed.

End Inst.

End MkW.

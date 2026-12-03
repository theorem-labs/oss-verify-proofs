(* SPDX-License-Identifier: MIT *)

(** D_brG — target_run's call of LLVMFuzzerTestOneInput, read off GzBH/HarnessB's [fuzz_gz] at the ASan instance
    (GzBInst/GzEnvB's [genvA] / [gframeA] / [gclientA], GzBInst/GzObsB's [gnstepA]):
    - the client is the driver: its live chunks are all of the runtime's ([clA_live := rt_live]: main's input
      buffer and target_run's copy), no fake frame; so env_A's live bound holds with nothing owned;
    - the payload is target_run's copy (a live chunk), or empty at target_run's static [TR_EMPTY];
    - [MODEL]: the model side at the call's file system ((A1) with transfer, stated here once): a
      model state at the entry (ghost fd facts, a warm heap with nothing owned), whose run of the patched harness
      reaches no unreachable leaf from any kernel model
      with the driver's fd table and that file system, makes progress there ([ImplMA.prog_free], the kit's
      prog_free: each node it reaches has a step), and every event-free path of which ends with result
      [rc_of d fs0], the fd table [fds0] and file system [fs_of fs0];
    - the return: the frame keeps every byte of the driver's (its stack above sp, the client statics, its chunks),
      so the lib's, stderr's and stdout's states and the driver's memory outside them are kept; the live set after
      holds the driver's chunks (env_A's [incl]) and is no longer, so it is the same set. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzRel Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzMW.MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.ImplMA GzB.GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines GzA.RzCPSI GzA.WPathA GzA.ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_brG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** [fuzz_gzW]: GzBH/HarnessB's [fuzz_gz] text with [implMAW] in place of [implMA], at [gnstepAW]. *)
Definition fuzz_gzW_stmt {DS IS : Type} (gops : gz_ops (@Monad.M GSt) gptr DS IS) (hops : h_ops (@Monad.M GSt))
    (gfuel : nat) (RT : rt_sig) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : gclA) (s : GSt) (lo : Z)
         (Σ : rts RT) (PMc : Model -> Prop) (cf : config) (d : list Z) (Data : Z),
  env_A gaddr genvA clA_live clA_frames RT Σ c s m [] sp tp lo ->
  lo + FUZZ_STACK_GZ <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ra = Z_to_bv 64 harness_ret_A -> R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0) ->
  a0 = Z_to_bv 64 Data -> a1 = Z_to_bv 64 (zlen d) ->
  bytes_at bsegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> gclientA c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 26 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) [(Data, zlen d)] ->
  (0 < zlen d -> exists p n, In (p, n) (clA_live c) /\ p <= Data /\ Data + zlen d <= p + n) ->
  (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) ->
  (exists g, ro_cells bsegs m B.D_iface.SSP_GUARD [C8 g]) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc harness_entry_A m)) cf ->
  implMAW bsegs gnstepAW obsF (fuzz_one_p gops hops gfuel d) s
    (fun r s' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A gaddr genvA clA_live clA_frames RT Σ') gframeA ra sp gp tp
                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c s m lo ERRNO_IV [] (fun _ => [])
                       (fun r0 _ m' a0' => a0' = gzw r0 /\ exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - FUZZ_CR_GZ <= rt_credit RT Σ'
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ))%nat)
    cf.

Definition model_w_stmt {DS IS : Type} (gops : gz_ops (@Monad.M GSt) gptr DS IS) (hops : h_ops (@Monad.M GSt))
    (gfuel : nat) (rc_of_w : list Z -> Fs -> list bool -> Z) (fs_of_w : list Z -> Fs -> list bool -> Fs)
    (FSOK : Fs -> Prop) : Prop :=
  forall fs0 (d : list Z), FSOK fs0 -> Forall (fun x => 0 <= x < 256) d ->
  exists s : GSt, gfd_ok s /\ warm [] (ps_m (gs_p s)) /\ forall mo, m_fds mo = fds0 -> m_fs mo = fs0 ->
    @ImplMA.unr_free node gnstepAW (Z * GSt) (fuzz_one_p gops hops gfuel d s) mo
    /\ ImplMA.prog_free node gnstepAW (fuzz_one_p gops hops gfuel d s) mo
    /\ forall (w : list bool) a s' mo1 w',
         wpathA gnstepAW (fuzz_one_p gops hops gfuel d s) mo w [] (Ok (a, s')) mo1 w' ->
         a = rc_of_w d fs0 w /\ m_fds mo1 = fds0 /\ m_fs mo1 = fs_of_w d fs0 w.

Section BrGW.
Context {DS IS : Type}.
Variable gops : gz_ops (@Monad.M GSt) gptr DS IS.
Variable hops : h_ops (@Monad.M GSt).
Variable gfuel : nat.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.

Hypothesis FUZZW : fuzz_gzW_stmt gops hops gfuel RT.
Hypothesis MODEL_W : model_w_stmt gops hops gfuel rc_of_w fs_of_w FSOK.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
(** The lib's cells in place (genvA's last conjunct, ENV_LIB (a')); TopEqWI's [LIB] is [L_libA.LIB_A] itself. *)
Hypothesis LIB_A_of : forall m, LIB m -> B.L_libA.LIB_A m.

Local Ltac ul :=unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_STACK_GZ, TR_EMPTY in *; lia.

Theorem fuzz_one_gW_of_gzW : fuzz_one_gW RT OUT_rep ERR_rep IO_FP LIB rc_of_w fs_of_w FSOK.
Proof using AF FUZZW MODEL_W OUT_loc ERR_loc LIB_loc IO_img LIB_A_of.
  intros Σ fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo
    HFS Ea0 Ea1 Etp Era Hd Hlen HB HIN HFR HVS HPOS HLIVE HCR HS0 HLIB HERR HIOS HART HMI HERRNO HSSP HSTK HLO1 HLO2 HSPU
    HSP16 HSP0.
  set (dl := map bv_unsigned bs).
  assert (DLB : Forall (fun x => 0 <= x < 256) dl).
  { unfold dl. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
    pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. }
  assert (ZL : zlen dl = Z.of_nat (length bs)) by (unfold zlen, dl; rewrite length_map; reflexivity).
  assert (GB : gz_bytes dl = bs).
  { unfold gz_bytes, dl. rewrite map_map. erewrite map_ext; [apply map_id|]. intros b. cbn beta.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  destruct (MODEL_W fs0 dl HFS DLB) as (s & GF & WARM & HM).
  set (c := mkGClA (rt_live RT Σ) []).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (live_nodup RT AF Σ m HART HPOS) as ND.
  pose proof (af_sp0_win RT AF Σ m HART) as SP0W.
  assert (SHU : shad USTACK_TOP < 0x7fff7f800000) by (vm_compute; reflexivity).
  assert (ENV : env_A gaddr genvA clA_live clA_frames RT Σ c s m [] sp tp lo).
  { unfold env_A, genvA.
    repeat match goal with |- _ /\ _ => split end.
    all: first [ exact HSTK | exact HMI | exact GF | exact WARM | exact ND | exact Etp | apply List.NoDup_nil
               | apply Forall_nil | (intros x Hx; exact Hx) | (intros x []) | (cbn; lia) | ul
               | (apply Forall_forall; intros [p n] Hin; pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & R2 & _);
                  split; [unfold chunk_iv; cbn; lia| apply Forall_nil])
               | (apply Forall_forall; intros [p n] Hin; exact (HPOS p n Hin))
               | (apply Forall_forall; intros [p n] Hin; pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & _ & R3);
                  unfold img_out, chunk_iv; cbn; lia)
               | exact (LIB_A_of m HLIB) ]. }
  assert (CL : gclientA c s sp d (zlen dl) /\ d + zlen dl <= lo
               /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) [(d, zlen dl)]).
  { rewrite ZL. destruct HIN as [(p & n & Hin & H1 & H2)|(-> & ->)].
    - pose proof (af_live_range RT AF Σ m p n HART Hin) as (_ & R2 & _).
      pose proof (af_acc_live RT AF Σ m p n HART Hin) as (_ & ACC).
      split; [right; right; left; exists p, n; split; [exact Hin| lia]|]. split; [lia|].
      constructor; [| constructor]. intros _. split; [exact (acc_sub bsegs m p n d _ ACC H1 H2)|].
      left. exists p, n. split; [exact Hin| lia].
    - cbn [length Z.of_nat]. split.
      + right; left. unfold CLIENT_STATIC. eexists; eexists.
        split; [right; right; right; left; reflexivity| split; [ul| split; [ul| split; intros x Hx; lia]]].
      + split; [ul|]. constructor; [intros Hn; lia| constructor]. }
  destruct CL as (CLI & DLO & ACCS).
  intros T cf Hcf Hk.
  pose proof Hcf as HcfU. unfold ASTA, AST in HcfU. destruct HcfU as (_ & _ & (_ & EF1 & EF2) & _).
  assert (INC : 0 < zlen dl -> exists p n, In (p, n) (clA_live c) /\ p <= d /\ d + zlen dl <= p + n).
  { rewrite ZL. intros Hn. destruct HIN as [(p & n & Hin & H1 & H2)|(-> & _)];
      [exists p, n; split; [exact Hin| lia]| cbn in Hn; lia]. }
  (* fuzz_gz's premises, each by the first closer that fits *)
  pose proof (FUZZW ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (fcv fc) m c s lo
                Σ (PMfd fds0 fs0) cf dl d) as HI.
  repeat match type of HI with
         | ?A -> _ =>
             let H := fresh "HP" in
             assert (H : A) by first
               [ exact ENV | exact HSP16 | exact (fc_ok fc) | exact Era | exact Ea0 | (rewrite ZL; exact Ea1)
               | (rewrite GB; exact HB) | exact DLB | exact CLI | exact Hd | exact DLO | (rewrite ZL; exact Hlen)
               | exact ACCS | exact (PMfd_fdfs_only fds0 fs0) | exact (PMfd_mat_stable fds0 fs0) | exact HART | exact HLIVE
               | exact Hcf | exact INC | exact HERRNO | exact HSSP | (split; [exact HSTK| split; [ul| split; [ul| split; ul]]])
               | (unfold R_unwind_chain.fp_stop; lia)
               | (rewrite (rt_ceil_nil RT Σ HVS); ul)
               | (rewrite HFR; cbn; unfold FUZZ_FK_GZ, FRAMES_MAX; lia) | (unfold FUZZ_CR_GZ, FUZZ_COST in *; lia) | ul ];
             specialize (HI H); clear H
         end.
  destruct (HM (cfg_model cf) EF1 EF2) as (UNR & PRG & UNQ).
  apply (HI (conj UNR PRG) T cf eq_refl).
  intros wd c' (a & s' & mo1 & w' & Hp & (EO1 & EO2) & (Σ' & HA' & FR' & CR' & SP' & VS' & LEN')).
  destruct (UNQ wd a s' mo1 w' Hp) as (-> & EM1 & EM2).
  apply Hk. exists Σ'.
  unfold ASTA, AST in HA'. destruct HA' as (MAC & (GP & RAF) & (ARTM' & _) & HZ').
  destruct GP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & Ems & Hfrm & HENV'
                  & HFRAME & _ & Hb0 & HER').
  rewrite Ems in RAF. cbn [ms_mem] in RAF.
  assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                   outside ERRNO_FP (bv_unsigned a) -> m' a = m a).
  { intros w Hw Hout. destruct HFRAME as (FK & _).
    pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R. cbn in R.
    assert (Hk' : keptA c (bv_unsigned sp) (bv_unsigned w)).
    { rewrite HFR in Hw. destruct Hw as [H|[H|[H|[(f & k & [] & _)|(f & k & [] & _)]]]].
      - left. lia.
      - right; left. exact H.
      - right; right; left. exact H. }
    destruct (FK (bv_unsigned w) ltac:(lia) Hk' Hout) as [E _]. rewrite wa_unsigned_idA in E. exact E. }
  assert (KST : forall a : word, client_static (bv_unsigned a) -> ~ drv_cell (bv_unsigned a) -> m' a = m a).
  { intros w Hw Hnd. apply KEEP; [right; left; exact Hw| exact (errno_out_nd _ Hnd)]. }
  split.
  - unfold ASTA, AST. split; [exact MAC|]. split.
    + exists m'. split.
      * exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (mkFc fc' Hfrm).
        rewrite Ems. cbn [fcv]. rewrite Hb0. unfold gzw. rewrite Z_to_bv_mod64. reflexivity.
      * split; [exact RAF|].
        split; [intros w Hw Hout; exact (KEEP w Hw (outside_app_r _ _ _ (outside_app_r _ _ _ Hout)))|].
        split; [exact (LIB_loc m m' HLIB (fun w Hw => KST w (lib_fp_static _ Hw) (proj2 (LIB_img _ Hw))))|].
        split; [exact (ERR_loc m m' HERR (fun w Hw => KST w (proj1 (IO_img _ Hw)) (proj1 (proj2 (IO_img _ Hw)))))|].
        split; [intros so Hso;
                exact (OUT_loc so m m' Hso (fun w Hw => KST w (proj1 (IO_img _ Hw)) (proj1 (proj2 (IO_img _ Hw)))))|].
        exact HER'.
    + split; [split; [exact ARTM'| split; [rewrite <- EO1; exact EM1| rewrite <- EO2; exact EM2]]| exact HZ'].
  - pose proof HENV' as (_ & _ & _ & INCL & _ & _).
    assert (BACK : incl (rt_live RT Σ') (rt_live RT Σ)) by (eapply List.NoDup_length_incl; [exact ND| exact LEN'| exact INCL]).
    split; [intros p n Hin; exact (INCL _ Hin)|]. split; [exact LEN'|].
    split; [intros p n Hin; exact (HPOS p n (BACK _ Hin))|]. split; [rewrite FR'; exact HFR|].
    split; [exact SP'|]. split; [exact VS'| unfold FUZZ_CR_GZ, FUZZ_COST in *; lia].
Qed.

End BrGW.

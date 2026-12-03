(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts B.RT_iclifts B.RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzContractsB GzB.GzReadContractsB GzB.GzLibContractsB GzB.I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzAW.GzCreditA GzBW.GzWriteContractsB GzAW.GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzZrdB GzBInst.GzZriBL GzBInst.GzFkA GzBInst.GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB GzBH.HarnessProP GzBH.HarnessDefsP GzBH.HarnessLoopP GzBH.HarnessVlaInstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBH.HarnessCase1 GzBH.HarnessCase2 GzBH.HarnessCase3 GzBH.HarnessCase4 GzBH.HarnessCase8 GzBH.HarnessCase9 GzBH.HarnessCase10 GzBH.HarnessCase16 GzBH.HarnessCase17 GzBH.HarnessCase19 GzBH.HarnessCase21 GzBH.HarnessCaseP GzBH.HarnessCaseZ GzBH.HarnessCaseZE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessLawsB GzBInstP.HarnessPotLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zlib_iface B.Z_defl_iface B.Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzDAB.DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzCalleeTabB GzBInst.GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBT.GzApiInstWL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesInstL.
Context {CE : Ceiling}.
Context {DS : Type}.
(** The variables of the walk-instance section of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
(* the stack table: slot 2's callee budgets (GzCalleeTabB.cstackA) and GzStkbB's xsA *)
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).

Local Notation G := (gzst gptr DS gptr).
Local Notation GOPS := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS gptr crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
                           IInstance.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The table's bounds (slot 2's GzStkbB; HarnessVlaInstB.gA_stkv at B = ZA_STACK) and the credit terms' signs. *)
Lemma STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.
Proof. exact gA_stkb_table. Qed.
Lemma STKV : forall fn, STK fn + 0x10200 <= FUZZ_STACK_GZ.
Proof.
  apply (gA_stkv cstackA xsA ZA_STACK);
    first [ (unfold ZA_STACK; lia)
          | (unfold RT_STACK, ZA_STACK; lia)
          | (intros c; destruct c; cbn [cstackA];
             unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, ZA_DR_STACK, ZA_STACK, RT_STACK; lia)
          | (intros x; unfold xsA; lia) ].
Qed.
Hypothesis CR_C : 0 <= crC.
Hypothesis CR_K : 0 <= crK.
Hypothesis CR_phi : forall d, 0 <= crphi d.

(** The table's live bound, by computation. *)
Lemma lv24_inst : forall fn, (lv_pd fn <= 24)%nat.
Proof. intros fn. destruct fn; cbn; lia. Qed.

(** The potential's facts (GzBInstP/HarnessPotLawsB, GzAW/GzPotA). *)
Lemma hpot0_inst : forall (s : GSt) (m : mem) (file : Z) (r : option G),
  gzf bsegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file r -> api_ok r -> 0 <= HPOT r.
Proof. intros s m file r H A. eapply (hpot0_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_back_inst : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  gzf bsegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file f -> api_ok f ->
  HPOT f <= cr_backo crC crK crphi f.
Proof. intros s m file f H A. eapply (hpot_back_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_keep_inst : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> HPOT f1 <= HPOT f0.
Proof. exact (pot_keep_le crC crK crphi). Qed.
(** The credit rows (table). *)
Hypothesis CR_PUTS_A : forall (f : option G) (n : Z), 0 <= n <= 16 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso crC crK crphi crPHI0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= HPOT f + cr_pcr FGzputs.
Hypothesis CR_FWRITE_A : forall (f : option G) (n : Z), 0 <= n <= 256 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso crC crK crphi crPHI0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= HPOT f + cr_pcr FGzfwrite.
Hypothesis CR_SEEK_A : cr_pcr FGzrewind + (crC + crK) * 256 <= cr_pcr FGzseek.
Hypothesis CR_SETP_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + crKP + cr_pcr FGz_error <= HPOT f + cr_pcr FGzsetparams.
Hypothesis CR_FLUSH_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + cr_pcr FGz_error <= HPOT f + cr_pcr FGzflush.
Hypothesis CR_PUTC_A : forall f : option G, gz_room f 1 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + crC + 1 + cr_pcr FGz_error <= HPOT f + cr_pcr FGzputc.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_pcr crC crK crphi crPHI0 f <= HPOT f + cr_pcr FGzclose.

(** The write side's callees at the instance (GzAT/GzApiInstWL gives gzputs, gzfwrite, gzflush and gzputc from them):
    gz_write, gz_zero, gz_comp (proofs with premises), gzputc's kept-frame law, PHI0's sign. *)
Hypothesis CR_PHI0 : 0 <= crPHI0.
Hypothesis HINIT : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi crPHI0.
Hypothesis HCOMP2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HERR : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
(** gzputc's kept-frame law (fix (B)'s form: `0 <= f` on the shadow case only): the frame-byte case from gframeA's
    kept cells, the shadow case from HarnessLawsB.gA_frame_fframe. *)
Lemma HKEPTF : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X -> In (f, k) (clA_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Proof.
  intros c s s' m m' sp X f k x Hfr Hin [Hx | (Hf & Hx)] Ho.
  - destruct Hfr as (F & _).
    pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
    assert (Hk : keptA c (bv_unsigned sp) (bv_unsigned x))
      by (right; right; right; left; exists f, k; split; [exact Hin | exact Hx]).
    destruct (F (bv_unsigned x) ltac:(lia) Hk Ho) as [E _].
    rewrite wa_unsigned_idA in E. exact E.
  - exact (gA_frame_fframe c s s' m m' sp X f k x Hfr Hin Hf (or_intror Hx) Ho).
Qed.
(** The remaining API statements at the instance (read side: lps-gzio-model's GzAT/GzApiInstRL; gzsetparams and
    gzclose open). *)
Hypothesis GZSP : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0 crKP.
Hypothesis GZCLOSE : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis GZREAD : gzread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZS : gzseek_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Hypothesis GZGETS : gzgets_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZB : gzbuffer_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZERROR : gzerror_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZFREAD : gzfread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZUNGETC : gzungetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZTELL : gztell_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZEOF : gzeof_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZOFFSET : gzoffset_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZREWIND : gzrewind_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZCLEARERR : gzclearerr_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC : gzgetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC_ : gzgetc__stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZDIRECT : gzdirect_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
(** Case 11 (gzprintf): slot 2. *)
Hypothesis CASE11 : CS 11.

(** The kit's premises, as fuzz_walk_inst (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v) fills them. *)
Local Ltac kfill0 :=
  first [ exact STKB | exact STKV | exact HKEPTF
        | exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
        | exact gA_env_laws | exact gA_client_laws | exact gA_cl_push_laws | exact gA_client_sub
        | (eapply gA_law_A_keep; exact rta_art_facts) | (eapply gA_law_fdropA; exact rta_art_facts)
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zriL_keep | exact gA_rd_env | exact gA_wr_env
        | exact rta_asan_memset | exact rta_asan_memcpy | exact rta_alloca_poison | exact rta_allocas_unpoison
        | exact credit_budget_pcr | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_open_na gnstepA obsF emit)
        | exact (gA_vla_close_a gnstepA obsF emit) | exact gA_cframe
        | exact lv24_inst | exact hpot0_inst | exact hpot_back_inst | exact hpot_keep_inst
        | eassumption | (intros; lia) | reflexivity ].

Local Ltac show_rest0 := try kfill0; match goal with |- ?g => fail 0 "UNFILLED:" g end.

(** The write side's API statements at the instance (GzAT/GzApiInstWL). *)
Lemma gzputs_l : gzputs_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstWL.gA_gzputs_inst; show_rest0. Qed.
Lemma gzfwrite_l : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstWL.gA_gzfwrite_inst; show_rest0. Qed.
Lemma gzflush_l : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstWL.gA_gzflush_inst; show_rest0. Qed.
Lemma gzputc_l : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstWL.gA_gzputc_inst; show_rest0. Qed.

Local Ltac kfill := first [ kfill0 | exact gzputs_l | exact gzfwrite_l | exact gzflush_l | exact gzputc_l ].
Local Ltac show_rest := try kfill; match goal with |- ?g => fail 0 "UNFILLED:" g end.

Lemma case0_inst : CS 0.
Proof. eapply HarnessCaseP.case0A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case1_inst : CS 1.
Proof.
  eapply HarnessCase1.case1A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (C := crC) (K := crK) (phi := crphi) (PHI0 := crPHI0); show_rest.
Qed.
Lemma case2_inst : CS 2.
Proof.
  eapply HarnessCase2.case2A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (C := crC) (K := crK) (phi := crphi) (PHI0 := crPHI0); show_rest.
Qed.
Lemma case3_inst : CS 3.
Proof. eapply HarnessCase3.case3A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case4_inst : CS 4.
Proof. eapply HarnessCase4.case4A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case5_inst : CS 5.
Proof. eapply HarnessCaseP.case5A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case6_inst : CS 6.
Proof. eapply HarnessCaseP.case6A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case7_inst : CS 7.
Proof. eapply HarnessCaseP.case7A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case8_inst : CS 8.
Proof. eapply HarnessCase8.case8A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case9_inst : CS 9.
Proof.
  eapply HarnessCase9.case9A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (crKP := crKP); show_rest.
Qed.
Lemma case10_inst : CS 10.
Proof.
  eapply HarnessCase10.case10A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd);
    show_rest.
Qed.
Lemma case12_inst : CS 12.
Proof. eapply HarnessCaseP.case12A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case13_inst : CS 13.
Proof. eapply HarnessCaseP.case13A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case14_inst : CS 14.
Proof. eapply HarnessCaseP.case14A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case15_inst : CS 15.
Proof. eapply HarnessCaseP.case15A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case16_inst : CS 16.
Proof. eapply HarnessCase16.case16A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case17_inst : CS 17.
Proof. eapply HarnessCase17.case17A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case18_inst : CS 18.
Proof. eapply HarnessCaseP.case18A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case19_inst : CS 19.
Proof. eapply HarnessCase19.case19A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case20_inst : CS 20.
Proof. eapply HarnessCaseP.case20A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case21_inst : CS 21.
Proof.
  eapply HarnessCase21.case21A with (wr_ok := wr_ok) (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd);
    show_rest.
Qed.
Lemma case22_inst : CS 22.
Proof. eapply HarnessCaseZ.case22A; show_rest. Qed.
Lemma case23_inst : CS 23.
Proof. eapply HarnessCaseZ.case23A; show_rest. Qed.
Lemma case24_inst : CS 24.
Proof. eapply HarnessCaseZ.case24A; show_rest. Qed.
Lemma case25_inst : CS 25.
Proof. eapply HarnessCaseZE.case25A; show_rest. Qed.

(** CASES of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessWalkF.v at the instance. *)
Theorem gA_cases_inst : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  intros cs Hcs.
  destruct (cases26P cs Hcs) as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|
            [->|[->|[->|[->| ->]]]]]]]]]]]]]]]]]]]]]]]]].
  all: first [ exact case0_inst | exact case1_inst | exact case2_inst | exact case3_inst | exact case4_inst
             | exact case5_inst | exact case6_inst | exact case7_inst | exact case8_inst | exact case9_inst
             | exact case10_inst | exact CASE11 | exact case12_inst | exact case13_inst | exact case14_inst
             | exact case15_inst | exact case16_inst | exact case17_inst | exact case18_inst | exact case19_inst
             | exact case20_inst | exact case21_inst | exact case22_inst | exact case23_inst | exact case24_inst
             | exact case25_inst ].
Qed.

End CasesInstL.

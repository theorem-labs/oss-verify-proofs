(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzReadContractsA GzLibContractsA I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzCreditA GzWriteContractsA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessLoopP HarnessVlaInstA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require HarnessCase1 HarnessCase2 HarnessCase3 HarnessCase4 HarnessCase8
  HarnessCase9 HarnessCase10 HarnessCase16 HarnessCase17 HarnessCase19 HarnessCase21 HarnessCaseP HarnessCaseZ
  HarnessCaseZE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require Import HarnessLawsA HarnessPotLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Zlib_iface Z_defl_iface Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require Import DAA_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzCalleeTabA GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzApiInstW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzCasesInstA () := KReplay.lz_vm "##csC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzAT:GzApiInstW>gA_gzputs_inst!t%_7GzAInst<GzCalleeTabA7cstackA!t#g7GzStkbA3xsAC:!uzb!tt$sesInstA9!s1+6HKEPTF!w%o@!w%$fwrite!w'd!t'3?!t'%lush!t&t!y2+c!t%$I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI1!sKG3!w=cH<HarnessLoopP8cases26P!vs82or!w5:2eq00!tYlDefsP:case_stmtAI!t#^6GzInst4GzSt3GSt!tua!st/4gptr!ti_3GzI6IRealS6istate00I!#4\e6GzEnvA4gclA!uem5gzops!stlh!stpgaddrC!vZiZrdA4zrdA!svliA4zri!svmdA8dblocks!sz`!z>-7i!sv%C!z=m5genvA!swn7gframe!syo8gclient!szpclA_live!szn:clA_!ut$s!txq_push!ut`1A6RT_rep3RT!vekObsA7gnstep!sy`4GzAH8!#9K%A6cr_pcr!swcW6GzPotA7cr_potwC!#;V68eq_ind_r!#D\z:case0!#BW$!t1~e1!t1~!t1&2!t1~!t1&3!t1~!t1&4!t1~!t1&5!t1~!t1&6!t1~!t1&7!t1~!t1&8!t1~!t1&9!t1~st;!}1$0!t2~!t2'2!t2~!t2'3!t2~!t2'4!t2~!t2'5!t2~!t2'6!t2~!t2'7!t2~!t2'8!t2~!t2'!}:~!}:'2!}:~!}:'21!t2~!t2'!~F~!~F'2!~F~!~F'2!~F~!~F'2!~F%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesInst.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzHaltsWalkA's WalkInst variables. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(* the stack table: slot 2's callee budgets (GzCalleeTabA.cstackA) and GzStkbA's xsA *)
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).

Local Notation G := (gzst gptr DS (IRealS.istate gptr)).
Local Notation GOPS := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) (i_inflate CE) i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
                           IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The table's bounds (slot 2's GzStkbA; HarnessVlaInstA.gA_stkv at B = ZA_STACK) and the credit terms' signs. *)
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

(** The potential's facts (GzAInstP/HarnessPotLawsA, GzAW/GzPotA). *)
Lemma hpot0_inst : forall (s : GSt) (m : mem) (file : Z) (r : option G),
  gzf asegs gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks s m file r -> api_ok r -> 0 <= HPOT r.
Proof. intros s m file r H A. eapply (hpot0_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_back_inst : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  gzf asegs gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks s m file f -> api_ok f ->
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

(** The write side's callees at the instance (GzAT/GzApiInstW gives gzputs, gzfwrite, gzflush and gzputc from them):
    gz_write, gz_zero, gz_comp (proofs with open premises), gzputc's kept-frame law, PHI0's sign. *)
Hypothesis CR_PHI0 : 0 <= crPHI0.
Hypothesis HINIT : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi crPHI0.
Hypothesis HCOMP2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HERR : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
(** gzputc's kept-frame law (fix (B)'s form: `0 <= f` on the shadow case only): the frame-byte case from gframeA's
    kept cells, the shadow case from HarnessLawsA.gA_frame_fframe. *)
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
(** The remaining API statements at the instance (read side: lps-gzio-model's GzAT/GzApiInstR; gzsetparams and
    gzclose open). *)
Hypothesis GZSP : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0 crKP.
Hypothesis GZCLOSE : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis GZREAD : gzread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZS : gzseek_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Hypothesis GZGETS : gzgets_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZB : gzbuffer_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZERROR : gzerror_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZFREAD : gzfread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZUNGETC : gzungetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZTELL : gztell_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZEOF : gzeof_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZOFFSET : gzoffset_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZREWIND : gzrewind_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZCLEARERR : gzclearerr_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC : gzgetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC_ : gzgetc__stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZDIRECT : gzdirect_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
(** Case 11 (gzprintf): slot 2. *)
Hypothesis CASE11 : CS 11.

(** The kit's premises, as GzHaltsWalkA.fuzz_walk_inst fills them. *)
Local Ltac kfill0 :=
  first [ exact STKB | exact STKV | exact HKEPTF
        | exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
        | exact gA_env_laws | exact gA_client_laws | exact gA_cl_push_laws | exact gA_client_sub
        | (eapply gA_law_A_keep; exact rta_art_facts) | (eapply gA_law_fdropA; exact rta_art_facts)
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep | exact gA_rd_env | exact gA_wr_env
        | exact rta_asan_memset | exact rta_asan_memcpy | exact rta_alloca_poison | exact rta_allocas_unpoison
        | exact credit_budget_pcr | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_open_na gnstepA obsF emit)
        | exact (gA_vla_close_a gnstepA obsF emit) | exact gA_cframe
        | exact lv24_inst | exact hpot0_inst | exact hpot_back_inst | exact hpot_keep_inst
        | eassumption | (intros; lia) | reflexivity ].

Local Ltac show_rest0 := try kfill0; match goal with |- ?g => fail 0 "UNFILLED:" g end.

(** The write side's API statements at the instance (GzAT/GzApiInstW). *)
Lemma gzputs_l : gzputs_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z_chk (kr_t_GzCasesInstA ()) [] "##&`g0000p,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Kg002dp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg0044p,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzfwrite_l : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstA ()) [] "##&`g005Sp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Kg002dp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg0044p,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzflush_l : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstA ()) [] "##&Qg0070p,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Kg002dp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,5HCOMPp,4HERROVo").
Qed.
Lemma gzputc_l : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstA ()) [] "##&hg008Lp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Kg002dp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,4HERRg0044p,5HINITp,6HCOMP2p,6!sK$2OYo").
Qed.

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

(** HarnessWalkF's CASES at the instance. *)
Theorem gA_cases_inst : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCasesInstA ()) [] "#%Wbp%1p'2g009gS10g00:ES11g00:`S12g00;<S13f0O!s2$ZS14f0g00<6S15g00<TS16g00=9S17Q16Q17g00=^S18O1O1S19O1S1:!s2%;O2O2S1<g00>Cf1!s{&?ZS1=g00@4S1>Q10f1Q13O3Q1=Q!s6+5Q!sv$!s;46Q!t6'?!sC57!sC+@!s`8!sc,AO1S1B!sh8!sK,CO1S1D!sK5!uX$E!sc8!tP,FO1S1G!tU8!tK$HO1S1I!sk8!sF$JO1S1K!sf8!tf$LO1S1M!sf8!sF$NO1S1O!sf8!u6$PO1S1Q!sF5:O1S1R!s^8F!uP%S!tC8!sC&T!s`8H!sC%U!s`8!sC&V!s`8J!sC%W!s`8!sC&X!s`8L!sC%Y!s`8!sC&Z!s`8N!sC%[!s`8!sC&\!s`8P!sC%]O3!s]3!s@&^O3O2!s$S!t7,2!|722!t,$!|722Q!|&12Q!{u12Q!{`12Q!{K12Q!{C12Q!{-12Q!zv12Q!zf12Q!zV12Q!zF12Q!z612Q!z-12Q!yy12Q!yl12Q!y_12Q!yR12Q!yE12Q!y812Q!y'12Q!xv12Q!xi12Q!x\12Q!xO-2Q!xBWg00@NS1_g00AgS1`g00C5S1ap,2DSg00DBS1bQ1aO1g00ERS1cg00Fdp,2CE!sJ$Q!sE&p,8strerrorp,9vsnprintfp,7d_init2!sY$O1p,9d_deflate!sC$resetp,8d_paramsp,5d_end!sV+7i!sg3i_in!sg&!sJ,!sn&5i!sc-O>S1dg00H2S1ep,4emitO1p,5gfuelg00I@S1fg00JN!uC&aQ1fp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinvO:S1gg00K^S1h!u&$tinp,6d_tou!tV%!s7%i!s7$g00Ln!t2'!t&<O7S1ig00NBS1j!w<'OQS1kg00PbS1lg00R5S1mg00SIS1ng00T]S1og00V3S1pg00WGS1qg00XPS1rg00YcS1sg00[4!tI%!wz/3crC!s+$Kp,5crphiO6S1tf3OLf0!yo&3!~I$g00\DS1uQ10Q13!s+$<Q1_Q1`!s|3Q1cQ1dQ!w76Q1fQ1gQ!vNGQ1iQ!uy&Q1kQ1lQ1mQ1nQ1oQ1pQ1qQ1rQ1sQ1tf1OLi203HcspB1120i212cspB0121S1vQ11Q12!u%$3O2Q14!s1$;!{b&\b!sO$0f4f0f3O7i221H!s9$2f0O1!|y,3!#5663!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#5613!#56-3!#56W!ss,4!x074!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x0/4!x0V!#3i~!#3iK5!#5d,5!y]/!#5d$!s6%Q!#3r/!sJ&!#3w$!sG'!#3|&^E!#3|%6f0f5O7!#3w65!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX/5!zXX!sq'6!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq/6!wqT!#3I~!#3IK7!#3I,7!yF&!#3D$?!#3?0?!#3:%?!#35+_h!#35%8f0f7!#3587!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z2/7!z2V!so'8!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_/8!w_R!~i~!~iM9!~i-9!y4&!~i%@!~i1@!~i&@!~i,aK!~i&:f0f9!~i99!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx/9!yxT!sm':!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM/:!wMP!~E~!~EM;!~E-;!xz&!~E%B!~E1B!~E&B!~E,bn!~E&<f0f;!~E9;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf/;!yfR!sk'<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;/<!w;N!}y~!}yM=!}y-=!xh&!}y%D!}y1D!}y&D!}y,dQ!}y&>f0f=!}y9=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT/=!yTP!si'>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%/>!w%L!}U~!}UM?!}U-?!xV&!}U%E!}U1E!}U&E!}U,f4!}U&@f0f?!}U9?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB/?!yBN!sg'@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo/@!voJ!}1~!}1MA!}1-A!xD&!}1%G!}11G!}1&G!}1,gW!}1&Bf0fA!}19A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y0/A!y0L!se'B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]/B!v]H!|e~!|eMC!|e-C!x2&!|e%I!|e1I!|e&I!|e,i:!|e&Df0fC!|e9C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv/C!xvJ!sc'D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK/D!vKF!|A~!|AME!|A-E!wx&!|A%K!|A1K!|A&K!|A,j]!|A&Ff0fE!|A9E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd/E!xdH!sa'F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v9/F!v9D!{u~!{uMG!{u-G!wf&!{u%M!{u1M!{u&M!{u,l@!{u&Hf0fG!{u9G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR/G!xRF!s_'H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#/H!v#B!{Q~!{QMI!{Q-I!wT&!{Q%O!{Q1O!{Q&O!{Q&p,6CASE11!{U&Jf0fI!{U9I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD/I!xDD!s]'J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um/J!um@!{1~!{1MK!{1-K!wB&!{1%Q!{11Q!{1&Q!#7\+md!{,&Lf0fK!{,9K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-/K!x-B!s['L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[/L!u[>!za~!zaMM!za-M!w0&!za%R!za1R!za&R!za,o!$Rq$0fNf0fM!za9M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt/M!wt@!sY'N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI/N!uI<!z=~!z=MO!z=-O!vv&!z=%S!z=1S!z=&S!z=+10l!z=&Pf0fO!z=9O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb/O!wb>!sW'P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u7/P!u7:!yq~!yqMQ!yq-Q!vd&!yq%T!yq1T!yq&T!yq,2P!yq&Rf0fQ!yq9Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP/Q!wP<!sU'R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}/R!t}8!yM~!yMMS!yM-S!vR&!yM%U!yM1U!yM&U!yM,4!#yt&Tf0fS!yM9S!w>2S!w>2S!w>2S!w>2S!w>2S!w>2S!w>2S!w>/S!w>:!sS'T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk/T!tk6!y%~!y%MU!y%-U!v@&!y%%V!y%1V!y%&V!y%,5X!y%&Vf0fU!y%9U!w+2U!w+2U!w+2U!w+2U!w+2U!w+2U!w+/U!w+8!sQ'V!tY2V!tY2V!tY2V!tY2V!tY2V!tY2V!tY/V!tY4!x]~!x]MW!x]-W!v-&!x]%W!x]1W!x]&W!x],7<!x]&Xf0fW!x]9W!vr2W!vr2W!vr2W!vr2W!vr2W!vr/W!vr6!sO'X!tG2X!tG2X!tG2X!tG2X!tG2X!tG/X!tG2!x9~!x9MY!x9-Y!ut&!x9%X!x91X!x9&X!x9,8`!x9&Zf0fY!x99Y!v`2Y!v`2Y!v`2Y!v`2Y!v`/Y!v`4!sM'Z!t52Z!t52Z!t52Z!t52Z!t5/Z!t50!wm~!wmM[!wm-[!ub&!wm%Y!wm1Y!wm&Y!wm,:D!wm&\f0f[!wm9[!vN2[!vN2[!vN2[!vN/[!vN2!sK'\!s{2\!s{2\!s{2\!s{/\!s{-!wI~!wIM]!wI-]!uP&!wI%Z!wI1Z!wI&Z!wI,;!$hW&^f0f]!wI9]!v<2]!v<2]!v</]!v<0!sI'^!si2^!si2^!si/^!si+!v}~!v}M_!v}-_!u>&!v}%[!v}1[!v}&[!v},=L!v}&`f0f_!v}9_!v&2_!v&/_!v&-!sG'`!sW2`!sW/`!sW&!vY~!vYMa!vY-a!u+&!vY%\!vY1\!vY&\!vY,?0!vY&bf0fa!vY9a!up/a!up+!sE'b!sE/b!sE$!v5~!v5Mc!v5-c!tr&!v5%]!v51]!v5&]!v5,@T!v5&df0fc!v51!sw'^!sw,^!sw1^!sw&^!sw,B8!sw;n2001000010211000!s'$!sFp1!sF~!sF~!sF~!sF~!sF~!sF~!sF~!sFXi231opB2123!sQ$!sW%1o").
Qed.

End CasesInst.

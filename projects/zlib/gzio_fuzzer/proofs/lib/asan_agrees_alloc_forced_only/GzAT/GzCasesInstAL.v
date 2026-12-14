(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA GzReadContractsA GzLibContractsA I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzWriteContractsA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriAL GzFkA GzStackA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessLoopP HarnessVlaInstA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require HarnessCase1 HarnessCase2 HarnessCase3 HarnessCase4 HarnessCase8
  HarnessCase9 HarnessCase10 HarnessCase16 HarnessCase17 HarnessCase19 HarnessCase21 HarnessCaseP HarnessCaseZ
  HarnessCaseZE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInstP Require Import HarnessLawsA HarnessPotLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zlib_iface Z_defl_iface Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzCalleeTabA GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAT Require GzApiInstWL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzCasesInstAL () := KReplay.lz_vm "##lmC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzAT;GzApiInstWL>gA_gzputs_inst!t4i7GzAInst<GzCalleeTabA7cstackA!t1q7GzStkbA3xsAC:!vAl=GzCasesInstAL:!s2+L6HKEPTF!wTz@!wT$fwrite!wVn!t64?!t6%lush!t5~!ys,c!t4$I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI1!sKG3!wHmH<HarnessLoopP8cases26P!v}82or!w?:2eq00!tcvDefsP:case_stmtAI!t1h6GzInst4GzSt3GSt!u1k!s~/4gptrI!#4ko6GzEnvA4gclA!u%w5gzops!s~vh!s~zgaddrC!w&sZrdA4zrd!#9qi3GzI9IInstance4zriG!t#jLib6ImageA5aseg!w$j1A7Z_dimgA:ZA_ZCALLOC!t%s9!t%$FREE!x,x8dblocks!x1x7i!t'%C!~;w5genvA!t%x7gframe!t'y8gclient!t+zclA_live!t+x:clA_!v:$s!u4{_push!v:j1A6RT_rep3RT!w5uObsA7gnstep!t'j4GzAH8!#=g%A6cr_pcr!t%mW6GzPotA7cr_potwC!#@-68eq_ind_r!#Ik~!#Ik&:case0!#GP$!t=~!t=01!t=~!t=62!t=~!t=63!t=~!t=64!t=~!t=65!t=~!t=66!t=~!t=67!t=~!t=68!t=~!t=69!t=~!t=1;!~E$0!t>~!t>72!t>~!t>73!t>~!t>74!t>~!t>75!t>~!t>76!t>~!t>77!t>~!t>78!t>~!t>7!~N~!~N72!~N~!~N721!t>~!t>7!#3f~!#3f52!#3f~!#3f52!#3f~!#3f52!#3f$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesInstL.
Context {CE : Ceiling}.
Context {DS : Type}.
(** projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA's WalkInst variables. *)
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
(* the stack table: slot 2's callee budgets (GzCalleeTabA.cstackA) and GzStkbA's xsA *)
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
  gzf asegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file r -> api_ok r -> 0 <= HPOT r.
Proof. intros s m file r H A. eapply (hpot0_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_back_inst : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  gzf asegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file f -> api_ok f ->
  HPOT f <= cr_backo crC crK crphi f.
Proof. intros s m file f H A. eapply (hpot_back_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_keep_inst : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> HPOT f1 <= HPOT f0.
Proof. exact (pot_keep_le crC crK crphi). Qed.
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
    gz_write, gz_zero, gz_comp (proofs with open premises), gzputc's kept-frame law, PHI0's sign. *)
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_GzCasesInstAL ()) [] "##&`g0000p,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Vg0039p,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg004Sp,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzfwrite_l : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstAL ()) [] "##&`g006>p,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Vg0039p,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg004Sp,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzflush_l : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstAL ()) [] "##&Qg007fp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Vg0039p,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,5HCOMPp,4HERROVo").
Qed.
Lemma gzputc_l : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstAL ()) [] "##&hg009Mp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Vg0039p,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,4HERRg004Sp,5HINITp,6HCOMP2p,6!sK$2OYo").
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

(** projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessWalkF's CASES at the instance. *)
Theorem gA_cases_inst : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCasesInstAL ()) [] "#%V9p%1p'2g00;3S10g00;QS11g00;lS12g00<HS13f0O!s2$fS14f0g00=BS15g00=`S16g00>ES17Q16Q17g00>jS18O1O1S19O1S1:!s2%;O2O2S1<g00?Of1!s{&A0S1=g00AJS1>Q10f1Q13O3Q1=Q!s6+5Q!sv$!s;46Q!t6'?!sC57!sC+@!s`8!sc,AO1S1B!sh8!sK,CO1S1D!sK5!uX$E!sc8!tP,FO1S1G!tU8!tK$HO1S1I!sk8!sF$JO1S1K!sf8!tf$LO1S1M!sf8!sF$NO1S1O!sf8!u6$PO1S1Q!sF5:O1S1R!s^8F!uP%S!tC8!sC&T!s`8H!sC%U!s`8!sC&V!s`8J!sC%W!s`8!sC&X!s`8L!sC%Y!s`8!sC&Z!s`8N!sC%[!s`8!sC&\!s`8P!sC%]O3!s]3!s@&^O3O2!s$S!t7,2!|722!t,$!|722Q!|&12Q!{u12Q!{`12Q!{K12Q!{C12Q!{-12Q!zv12Q!zf12Q!zV12Q!zF12Q!z612Q!z-12Q!yy12Q!yl12Q!y_12Q!yR12Q!yE12Q!y812Q!y'12Q!xv12Q!xi12Q!x\12Q!xO-2Q!xBWg00AdS1_g00CGS1`g00D_S1ap,2DSQ1ag00F6S1bg00GRp,2CE!s@'p,8strerrorp,9vsnprintfp,7d_init2!sT$O1p,9d_deflate!sC$resetp,8d_paramsp,5d_end!sV+7i!sg3i_in!sg'i!sg'5i!s\-O>S1cg00HjS1dp,4emitO1p,5gfuelg00JBS1eg00KZ!u7'Q1ep,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinvO:S1fg00M4g00NMg00Odg00Q?!sj%O5S1g!u:$tinp,6d_tou!tm%!s7%i!s7$g00RY!vZ,!tA:O7S1hg00T7S1iQ1aO1g00USS1jg00VnS1kg00XKS1lg00YiS1mg00[GS1ng00\gS1og00^ES1pg00_XS1qg00a5S1rg00bPQ!xG,p,3crC!s+$Kp,5crphiO6S1sf3OLf0!yk&3!~E$g00cjS1tQ10Q13!s+$<Q1_Q1`!sw-Q1bQ1cQ!wD6Q1eQ1fQ!vDGQ1hQ!uo&Q1jQ1kQ1lQ1mQ1nQ1oQ1pQ1qQ1rQ1sf1OLi203HcspB1120i212cspB0121S1uQ11Q12!t|$3O2Q14!s1$;!{Y&dH!sO$0f4f0f3O7i221!s9%2f0O1!|p,3!#5,63!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,-3!#5,W!ss,4!x074!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x0/4!x0V!#3d~!#3dF5!#5Z,5!yX/!#5Z$!s6%Q!#3m/!sJ&!#3r$!sG'!#3w&f7!#3w%6f0f5O7!#3r65!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS/5!zSX!sq'6!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq/6!wqT!#3D~!#3DF7!#3D,7!yA&!#3?$?!#3:0?!#35%?!#30+gf!#30%8f0f7!#3087!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,/7!z,V!so'8!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_/8!w_R!~d~!~dH9!~d-9!y/&!~d%@!~d1@!~d&@!~d,iU!~d&:f0f9!~d99!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys/9!ysT!sm':!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM/:!wMP!~@~!~@H;!~@-;!xu&!~@%B!~@1B!~@&B!~@,kD!~@&<f0f;!~@9;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya/;!yaR!sk'<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;/<!w;N!}t~!}tH=!}t-=!xc&!}t%D!}t1D!}t&D!}t,m3!}t&>f0f=!}t9=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO/=!yOP!si'>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%/>!w%L!}P~!}PH?!}P-?!xQ&!}P%E!}P1E!}P&E!}P,nb!}P&@f0f?!}P9?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=/?!y=N!sg'@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo/@!voJ!}+~!}+HA!}+-A!x?&!}+%G!}+1G!}+&G!}++10Q!}+&Bf0fA!}+9A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'/A!y'L!se'B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]/B!v]H!|`~!|`HC!|`-C!x,&!|`%I!|`1I!|`&I!|`,2@!|`&Df0fC!|`9C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq/C!xqJ!sc'D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK/D!vKF!|<~!|<HE!|<-E!ws&!|<%K!|<1K!|<&K!|<,3o!|<&Ff0fE!|<9E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_/E!x_H!sa'F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v9/F!v9D!{p~!{pHG!{p-G!wa&!{p%M!{p1M!{p&M!{p,5^!{p&Hf0fG!{p9G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM/G!xMF!s_'H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#/H!v#B!{L~!{LHI!{L-I!wO&!{L%O!{L1O!{L&O!{L&p,6CASE11!{P&Jf0fI!{P9I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?/I!x?D!s]'J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um/J!um@!{+~!{+HK!{+-K!w=&!{+%Q!{+1Q!{+&Q!#7R+7N!{$&Lf0fK!{$9K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%/K!x%B!s['L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[/L!u[>!z\~!z\HM!z\-M!w'&!z\%R!z\1R!z\&R!z\,9>!z\&Nf0fM!z\9M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo/M!wo@!sY'N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI/N!uI<!z8~!z8HO!z8-O!vq&!z8%S!z81S!z8&S!z8,:n!z8&Pf0fO!z89O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]/O!w]>!sW'P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u7/P!u7:!yl~!ylHQ!yl-Q!v_&!yl%T!yl1T!yl&T!yl,<!#M0&Rf0fQ!yl9Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK/Q!wK<!sU'R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}/R!t}8!yH~!yHHS!yH-S!vM&!yH%U!yH1U!yH&U!yH,>!#B~&Tf0fS!yH9S!w92S!w92S!w92S!w92S!w92S!w92S!w92S!w9/S!w9:!sS'T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk/T!tk6!x|~!x|HU!x|-U!v;&!x|%V!x|1V!x|&V!x|,@!#AF&Vf0fU!x|9U!w#2U!w#2U!w#2U!w#2U!w#2U!w#2U!w#/U!w#8!sQ'V!tY2V!tY2V!tY2V!tY2V!tY2V!tY2V!tY/V!tY4!xX~!xXHW!xX-W!v%&!xX%W!xX1W!xX&W!xX,A!#?f&Xf0fW!xX9W!vm2W!vm2W!vm2W!vm2W!vm2W!vm/W!vm6!sO'X!tG2X!tG2X!tG2X!tG2X!tG2X!tG/X!tG2!x4~!x4HY!x4-Y!uo&!x4%X!x41X!x4&X!x4,C!#>-&Zf0fY!x49Y!v[2Y!v[2Y!v[2Y!v[2Y!v[/Y!v[4!sM'Z!t52Z!t52Z!t52Z!t52Z!t5/Z!t50!wh~!whH[!wh-[!u]&!wh%Y!wh1Y!wh&Y!wh,E!#<N&\f0f[!wh9[!vI2[!vI2[!vI2[!vI/[!vI2!sK'\!s{2\!s{2\!s{2\!s{/\!s{-!wD~!wDH]!wD-]!uK&!wD%Z!wD1Z!wD&Z!wD,G!#:n&^f0f]!wD9]!v72]!v72]!v7/]!v70!sI'^!si2^!si2^!si/^!si+!vx~!vxH_!vx-_!u9&!vx%[!vx1[!vx&[!vx,H!#96&`f0f_!vx9_!u}2_!u}/_!u}-!sG'`!sW2`!sW/`!sW&!vT~!vTHa!vT-a!u#&!vT%\!vT1\!vT&\!vT,J!#7V&bf0fa!vT9a!uk/a!uk+!sE'b!sE/b!sE$!v0~!v0Hc!v0-c!tm&!v0%]!v01]!v0&]!v0,L!#5v&df0fc!v01!sw'^!sw,^!sw1^!sw&^!sw,N>!sw;n2001000010211000!s'$!sFp1!sF~!sF~!sF~!sF~!sF~!sF~!sF~!sFXi231opB212!$ZN%!s+$1o").
Qed.

End CasesInstL.

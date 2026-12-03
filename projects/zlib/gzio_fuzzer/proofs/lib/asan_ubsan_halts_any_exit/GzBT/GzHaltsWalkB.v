(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface D_libiface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessWalkF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** L_ssp: the stack guard's 8 bytes are a client static: one of B/RT_iface's CLIENT_STATIC ranges holds them, clear
    of RT_STATIC and of the lib's cells (B/D_libiface.LIB_FP).  The range is picked out of the list by the proof (A's
    form: no address literal here). *)
Local Ltac ssp_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold B.D_iface.SSP_GUARD; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC B.D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_l_ssp : forall c s sp, gclientA c s sp B.D_iface.SSP_GUARD 8.
Proof.
  intros c s sp. right; left.
  first [ ssp_range ltac:(left; reflexivity) | ssp_range ltac:(right; left; reflexivity)
        | ssp_range ltac:(do 2 right; left; reflexivity) | ssp_range ltac:(do 3 right; left; reflexivity)
        | ssp_range ltac:(do 4 right; left; reflexivity) | ssp_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** ACCT: the harness's template literal (HW_TPL, 12 bytes) is accessible, an [af_acc_lits] row. *)
Lemma gA_acct : forall (Σ : rts RTA) m, ART RTA Σ m -> acc bsegs m HW_TPL 12.
Proof.
  intros Σ m H. pose proof (af_acc_lits RTA rta_art_facts Σ m H) as F. rewrite Forall_forall in F.
  apply (F (HW_TPL, 12)). unfold ACC_LITS, HW_TPL. cbn [In].
  repeat (first [left; reflexivity | right]).
Qed.

Section WalkInst.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
(** The deflate state's projections and invariant (as A). *)
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** GzStackB's leaf budgets: the callees' and the interceptors'. *)
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
(** gzclose's credit constants (S2's refund form). *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).

Definition fuzz_walk_inst (CE : Ceiling) :=
  fun Hpush LFD MK_STK MKSTK MKSTEMP CLOSE CASES GZCLOSE CR_CLOSE_A REMOVE TAIL STKB GO_STEPF =>
  @fuzz_gzF_proof GSt gptr DS (IRealS.istate gptr) gclA
    (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE) (i_init2 CE) i_inflate
       i_reset (i_end CE))
    (hzops emit) gfuel gpcA (gstkA cstack_of xs) gaddr (zrdA gaddr dx ds dw dp dh db dinv) zriA d_tin d_tout i_tin
    i_tout (dblocksA ds dw dp dh db) IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA
    rta_art_facts gnstepA gA_nstep_obs fk_pcr cr_pcr lv_pd (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi) eq_refl
    (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) gA_env_laws
    gA_client_laws Hpush (gA_law_A_keep RTA) gA_client_sp gA_client_sub
    LFD (gA_law_A_client RTA) gA_l_ssp gA_law_A_cl
    (gA_zrd_keep gaddr dx ds dw dp dh db dinv) gA_zri_keep wr_ok rd_eof gA_rd_env gA_wr_env rta_stack_malloc_2
    rta_asan_memcpy rta_asan_memset rta_alloca_poison
    (fun Σ m f k H Hin => af_frames_wr RTA rta_art_facts Σ m f k H Hin) gA_acct MK_STK
    MKSTK MKSTEMP CLOSE
    (fun _ => eq_refl) CASES crC crK crphi crPHI0 GZCLOSE eq_refl CR_CLOSE_A REMOVE TAIL
    credit_budget_pcr STKB ltac:(cbn [lv_pd]; lia)
    (fun f => HarnessDefsP.owned_len (dblocksA ds dw dp dh db) IRealS.iblocks 21 f
                ltac:(intros d; cbn [dblocksA length]; lia) ltac:(intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn [length]; lia))
    GO_STEPF.

End WalkInst.

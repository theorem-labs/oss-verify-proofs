(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzHaltsWalkA — the halts row's harness contract at the ASan instance from the forced walk

    [fuzz_walk_inst CE]: GzAH/HarnessA's [fuzz_gz] at one ceiling, from the forced walk
    GzAH/HarnessWalkF.fuzz_gzF_proof at the instance (GzAInst/GzEnvA's world, frame and client, GzAInst/GzObsA's
    [gnstepA], the tables gpcA / gstkA / fk_pcr / cr_pcr / lv_pd, zrdA / zriA), its rows discharged:
    - the laws (GzEnvA, GzAInstP/HarnessLawsA), the runtime and interceptor contracts (rta_art_facts, the A kit's
      rta_stack_malloc_1 / rta_asan_memcpy / rta_asan_memset, GzA/I_alloca's rta_alloca_poison, AFW = af_frames_wr);
    - the forced traps: GzAInstP/HarnessMkFO.gA_mkstemp_stmtA_fo, HarnessCloseA.gA_close_stmtA,
      HarnessRemoveA.gA_remove_stmtA;
    - L_ssp ([gA_l_ssp]: the stack guard is a client static), ACCT ([gA_acct]: HW_TPL is an [af_acc_lits] row),
      PC_CLOSE, LV_CLOSE, MKSTK, VLA_Z, CRED, GBIND / GRET (by conversion or computation); OWN26 (a handle owns
      at most 5 + 21 blocks: GzAH/HarnessDefsP's [owned_len] at dblocksA's 5 and IInstance's 1);
    - the handle potential: [hpot := cr_potw crC crK crphi] (GzAW/GzPotA), HPOTN by computation.
    Its arguments are the open rows at the instance: CASES, GZCLOSE, CR_CLOSE_A, TAIL, STKB and GO_STEPF.
    GzAT/GzHaltsInstA's [gzio_halts_asan_inst2] takes the contract at every ceiling. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require ArtXit I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessWalkF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require Import HarnessLawsA HarnessMkA HarnessMkFO HarnessCloseA
  HarnessRemoveA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** L_ssp: the stack guard's 8 bytes are a client static: one of A/RT_iface's CLIENT_STATIC ranges holds them, clear
    of RT_STATIC and of the lib's cells (D_libiface.LIB_FP, gclientA's clause since ENV_LIB (a')).  The range is picked out of the list by the proof (no address literal here: the stage relocates
    the image's addresses). *)
Local Ltac ssp_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold D_iface.SSP_GUARD; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_l_ssp : forall c s sp, gclientA c s sp D_iface.SSP_GUARD 8.
Proof.
  intros c s sp. right; left.
  first [ ssp_range ltac:(left; reflexivity) | ssp_range ltac:(right; left; reflexivity)
        | ssp_range ltac:(do 2 right; left; reflexivity) | ssp_range ltac:(do 3 right; left; reflexivity)
        | ssp_range ltac:(do 4 right; left; reflexivity) | ssp_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** ACCT: the harness's template literal (HW_TPL, 12 bytes) is accessible, an [af_acc_lits] row. *)
Lemma gA_acct : forall (Σ : rts RTA) m, ART RTA Σ m -> acc asegs m HW_TPL 12.
Proof.
  intros Σ m H. pose proof (af_acc_lits RTA rta_art_facts Σ m H) as F. rewrite Forall_forall in F.
  apply (F (HW_TPL, 12)). unfold ACC_LITS, HW_TPL. cbn [In].
  repeat (first [left; reflexivity | right]).
Qed.

(** STKB from leaf-budget bounds: every leaf budget at most [B], and [B] plus the deepest frame chain (GzStackA's
    1024) plus the walk's 368 within the harness's stack. *)

Local Ltac ifact :=
  first [ exact rta_art_facts | exact gA_nstep_obs | exact rta_strlen | exact rta_memcpy | exact rta_memset
        | exact (I_rtaGz.rta_strrchr ArtXit.rta_sr_flag) | exact I_rtaGz.rta_with_fs ].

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
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
(** The deflate state's projections (GzW/DInstance's [dd_x], [dd_s] .. [dd_b] at the instance) and invariant. *)
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** GzStackA's leaf budgets: the callees' and the interceptors'. *)
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
(** gzclose's credit constants (S2's refund form). *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).

(** The open handle's potential at the instance: GzAW/GzPotA's [cr_potw] at the credit terms. *)
Definition fuzz_walk_inst (CE : Ceiling) :=
  fun CASES GZCLOSE CR_CLOSE_A TAIL STKB GO_STEPF =>
  @fuzz_gzF_proof GSt gptr DS (IRealS.istate gptr) gclA
    (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE) (i_init2 CE) (i_inflate CE)
       i_reset (i_end CE))
    (hzops emit) gfuel gpcA (gstkA cstack_of xs) gaddr (zrdA gaddr dx ds dw dp dh db dinv) zriA d_tin d_tout i_tin
    i_tout (dblocksA ds dw dp dh db) IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA
    rta_art_facts gnstepA gA_nstep_obs fk_pcr cr_pcr lv_pd (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi) eq_refl
    (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) gA_env_laws
    gA_client_laws gA_cl_push_laws ltac:(eapply gA_law_A_keep; ifact) gA_client_sp gA_client_sub
    ltac:(eapply gA_law_fdropA; ifact) ltac:(eapply gA_law_A_client; ifact) gA_l_ssp gA_law_A_cl
    (gA_zrd_keep gaddr dx ds dw dp dh db dinv) gA_zri_keep wr_ok rd_eof gA_rd_env gA_wr_env rta_stack_malloc_1
    rta_asan_memcpy rta_asan_memset rta_alloca_poison
    (fun Σ m f k H Hin => af_frames_wr RTA rta_art_facts Σ m f k H Hin) gA_acct MK_STK
    ltac:(unfold MK_STK, RT_STACK; lia) ltac:(eapply gA_mkstemp_stmtA_fo; ifact) ltac:(eapply gA_close_stmtA; ifact)
    (fun _ => eq_refl) CASES crC crK crphi crPHI0 GZCLOSE eq_refl CR_CLOSE_A ltac:(eapply gA_remove_stmtA; ifact) TAIL
    credit_budget_pcr STKB ltac:(cbn [lv_pd]; lia)
    (fun f => HarnessDefsP.owned_len (dblocksA ds dw dp dh db) IRealS.iblocks 21 f
                ltac:(intros d; cbn [dblocksA length]; lia) ltac:(intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn [length]; lia))
    GO_STEPF.

End WalkInst.

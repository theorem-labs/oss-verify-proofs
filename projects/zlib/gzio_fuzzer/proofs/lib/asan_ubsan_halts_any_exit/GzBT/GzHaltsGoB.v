(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require RT_xfacts RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB GzOpenB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require ArtIsn IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_openB1 PGz_openB2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessGoF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB
  GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzClAccA GzLseekA GzCCalleesAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require NoBitsG NoBitsH NoBitsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsWalkB GzHaltsCloseB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzKeepMallocB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section GoInst.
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
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z).
Variable CE : Ceiling.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xs).

(** gzopen's two mallocs' credit (closes at the table). *)
Hypothesis HCR2 : 2 * mcost 1 <= cr_pcr FGzopen.

Hypothesis HSNP1 : IcptSnB.snprintf1_cspecAF gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA.
Hypothesis HOPENW : PGz_openB1.open_cspecAW GOPSC gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA cpcA
  cstackA.
Hypothesis HOPEN : PGz_openB1.open_cspecA GOPSC gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA cpcA
  cstackA.
Hypothesis Hpush : cl_push_laws gaddr genvA gframeA gclientA clA_live clA_frames cl_pushA.

Local Ltac stkg :=
  cbn [gstkA];
  match goal with |- _ <= ?h _ _ => unfold h end; unfold frA, lmaxA; cbn [fold_right];
  try unfold sk_Gz_open, frA, lmaxA; cbn [fold_right];
  pose proof (leafA_rt cstackA xs);
  repeat match goal with
         | |- context [cstackA ?c] =>
             lazymatch goal with
             | _ : cstackA c <= leafA cstackA xs |- _ => fail
             | _ => pose proof (leafA_cs cstackA xs c)
             end
         end;
  lia.

(** "%s"'s 3 bytes: one of ART's ACC_LITS rows (no address literal here). *)
Local Ltac lit_close :=
  split; [lia|]; split; [unfold SEGTOP_A; lia|];
  let S := fresh "S" in let m := fresh "m" in let H := fresh "H" in
  intros S m H; pose proof (af_acc_lits RTA rta_art_facts S m H) as F; rewrite Forall_forall in F;
  apply (F (_, _)); unfold ACC_LITS; cbn [In]; repeat (first [left; reflexivity | right]).

Local Ltac cgo :=
  first [ exact HCR2 | exact HSNP1 | exact HOPENW | exact HOPEN | exact GzKeepMallocB.keep_malloc_A
        | exact gA_env_laws | exact gA_client_keep | exact gA_cl_errno | exact rta_art_facts | exact gA_nstep_obs
        | exact gA_owned_align | exact GzClAccA.gA_law_client_accF | exact gA_client_frame | exact gA_l_ssp
        | exact gA_client_sp | exact gA_client_sub
        | exact ArtIsn.rta_live_shadow
        | (intros; eapply RT_xfacts.rta_live_hi; eassumption)
        | (eapply gA_free_inst; first [exact GzApiInstR1.RcaR.RCA | exact rta_art_facts | reflexivity])
        | (intros; unfold ImplMAW.wnobits; eapply NoBitsH.nobits_of_nou; eapply NoBitsI.nouM_g_free)
        | (intros; unfold ImplMAW.wnobits; eapply NoBitsH.nobits_of_nou; eapply NoBitsG.nouM_bind;
           [eapply NoBitsI.nouM_g_sys_lseek | intros; eapply NoBitsG.nouM_ret])
        | (eapply GzCCalleesAF.gA_strlen_cspecAF;
           first [exact rta_art_facts | exact (rc_strlen _ GzApiInstR1.RcaR.RCA) | reflexivity])
        | (eapply GzLseekA.gA_lseek_cspecA; first [exact rta_art_facts | (intros; reflexivity) | reflexivity])
        | (eapply gA_malloc_specA;
           first [ exact rta_art_facts | exact (rc_malloc _ GzApiInstR1.RcaR.RCA) | exact ArtIsn.rta_live_shadow
                 | (intros; reflexivity) | reflexivity ])
        | (intros; reflexivity)
        | lit_close
        | (intros cf; stkg)
        | (intros cf; destruct cf; cbv; congruence)
        | lazymatch goal with
          | |- _ = _ => reflexivity
          | |- (_ <= _)%nat => cbn; lia
          | |- _ <= _ => first [ stkg | (cbn; lia) ]
          end ].

(** gzopen, forced, at the instance. *)
Lemma gA_gzopen_inst : gzopen_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGz_openB2.gzopen_okA with (cpc_of := cpcA) (cstack_of := cstackA); cgo.
Qed.

(** HarnessWalkF's STKB, as GzHaltsWalkB's fuzz_walk_inst takes it. *)
Hypothesis STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.

(** HarnessWalkF's GO_STEPF at the instance. *)
Definition gA_go_stepF :=
  @HarnessGoF.go_stepF GSt gptr DS (IRealS.istate gptr) gclA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
    IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA rta_art_facts gnstepA fk_pcr cr_pcr lv_pd
    (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi) eq_refl ltac:(intros; eapply pot_fresh_0; eassumption) gA_env_laws
    gA_client_laws Hpush gA_client_sub credit_budget_pcr STKB ltac:(cbn; lia) gA_gzopen_inst eq_refl.

Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable crPHI0 : Z.

Definition fuzz_walk_go :=
  fun LFD MK_STK MKSTK MKSTEMP CLOSE CASES GZCLOSE CR_CLOSE_A REMOVE TAIL =>
  fuzz_walk_inst strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel emit
    dx ds dw dp dh db dinv d_tin d_tout i_tin i_tout cstackA xs crC crK crphi crPHI0 CE
    Hpush LFD MK_STK MKSTK MKSTEMP CLOSE CASES GZCLOSE CR_CLOSE_A REMOVE TAIL STKB gA_go_stepF.

End GoInst.

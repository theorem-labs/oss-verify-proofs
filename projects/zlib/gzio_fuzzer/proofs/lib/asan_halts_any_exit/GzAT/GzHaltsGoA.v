(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzHaltsGoA — GO_STEPF at the ASan instance

    [gA_go_stepF]: GzAH/HarnessWalkF's GO_STEPF at GzAT/GzHaltsWalkA's instance (at the callee table
    cstackA), from GzAH/HarnessGoF.go_stepF and GzAS/PGz_openA2.gzopen_okA ([gA_gzopen_inst]).  gzopen's callees and
    laws at the instance:
    - free GzAT/GzHaltsCloseA.gA_free_inst; strlen GzAInst/GzCCalleesAF.gA_strlen_cspecAF (RCA's strlen);
      snprintf "%s" GzC3A/ISnBr.snprintf1_okAF (RTA's shadow words A/RT_iclifts.rta_shw, live chunks off the shadow
      GzA/ArtIsn.rta_live_shadow, the snprintf constants GzA/ArtIsnSn.rta_sn_consts); open GzAInstP/GzOpenCA
      .gA_open_cspecA (with GzA/I_rtaGz.rta_with_fs); lseek GzAInst/GzLseekA.gA_lseek_cspecA; malloc
      GzAInst/GzCalleesA.gA_malloc_specA (RCA's malloc);
    - the wnobits facts of free and lseek from GzADrv/NoBitsH.nobits_of_nou and NoBitsI's nouM facts;
    - AOFF_ALL from A/RT_xfacts.rta_live_hi; Hclacc GzAInst/GzClAccA.gA_law_client_accF; the client laws (GzEnvA,
      GzHaltsWalkA.gA_l_ssp, GzHaltsCloseA.gA_cl_errno); the "%s" literal from ART's ACC_LITS rows;
    - the pc facts by computation, the stack facts from GzStackA's frA / leafA at cstackA.
    - KEEP_MALLOC from GzAT/GzKeepMallocA.keep_malloc_A (malloc's tree issues only memory nodes, which gnstepA
      never steps).
    Premises: [HCR2] (gzopen's two mallocs' credit, `2 * mcost 1 <= cr_pcr FGzopen`: it closes by computation at
    the table) and [STKB] (HarnessWalkF's). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require RT_xfacts RT_iclifts R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzLibContractsA GzOpenA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require ArtIsn ArtIsnSn I_rtaGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require PGz_openA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require HarnessGoF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require GzOpenCA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require Import HarnessLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleesA
  GzCalleeTabA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzClAccA GzLseekA GzCCalleesAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require NoBitsG NoBitsH NoBitsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzHaltsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require Import GzHaltsWalkA GzHaltsCloseA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzKeepMallocA.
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
Variable i_inflate : Ceiling -> (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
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
                           (i_init2 CE) (i_inflate CE) i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xs).

(** gzopen's two mallocs' credit (closes at the table). *)
Hypothesis HCR2 : 2 * mcost 1 <= cr_pcr FGzopen.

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
  first [ exact HCR2 | exact GzKeepMallocA.keep_malloc_A
        | exact gA_env_laws | exact gA_client_keep | exact gA_cl_errno | exact rta_art_facts | exact gA_nstep_obs
        | exact gA_owned_align | exact GzClAccA.gA_law_client_accF | exact gA_client_frame | exact gA_l_ssp
        | exact gA_client_sp | exact gA_client_sub
        | exact ArtIsn.rta_live_shadow
        | (intros; eapply RT_xfacts.rta_live_hi; eassumption)
        | (eapply gA_free_inst; exact GzHaltsA.RCA)
        | (intros; unfold ImplMAW.wnobits; eapply NoBitsH.nobits_of_nou; eapply NoBitsI.nouM_g_free)
        | (intros; unfold ImplMAW.wnobits; eapply NoBitsH.nobits_of_nou; eapply NoBitsG.nouM_bind;
           [eapply NoBitsI.nouM_g_sys_lseek | intros; eapply NoBitsG.nouM_ret])
        | (eapply GzCCalleesAF.gA_strlen_cspecAF;
           first [exact rta_art_facts | exact (rc_strlen _ GzHaltsA.RCA) | reflexivity])
        | (eapply ISnBr.snprintf1_okAF;
           first [ exact rta_art_facts | exact RT_iclifts.rta_shw | exact ArtIsn.rta_live_shadow
                 | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
                 | reflexivity | (cbv; congruence) ])
        | (eapply GzOpenCA.gA_open_cspecA; first [exact rta_art_facts | exact I_rtaGz.rta_with_fs | reflexivity])
        | (eapply GzLseekA.gA_lseek_cspecA; first [exact rta_art_facts | (intros; reflexivity) | reflexivity])
        | (eapply gA_malloc_specA;
           first [ exact rta_art_facts | exact (rc_malloc _ GzHaltsA.RCA) | exact ArtIsn.rta_live_shadow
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
  eapply PGz_openA2.gzopen_okA with (cpc_of := cpcA) (cstack_of := cstackA); cgo.
Qed.

(** HarnessWalkF's STKB, as GzHaltsWalkA's fuzz_walk_inst takes it. *)
Hypothesis STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.

(** HarnessWalkF's GO_STEPF at the instance. *)
Definition gA_go_stepF :=
  @HarnessGoF.go_stepF GSt gptr DS (IRealS.istate gptr) gclA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
    IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA rta_art_facts gnstepA fk_pcr cr_pcr lv_pd
    (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi) eq_refl ltac:(intros; eapply pot_fresh_0; eassumption) gA_env_laws
    gA_client_laws gA_cl_push_laws gA_client_sub credit_budget_pcr STKB ltac:(cbn; lia) gA_gzopen_inst eq_refl.

(** GzHaltsWalkA's fuzz_walk_inst at cstackA with GO_STEPF filled: the open rows are CASES, GZCLOSE,
    CR_CLOSE_A and TAIL. *)
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable crPHI0 : Z.

Definition fuzz_walk_go :=
  fun CASES GZCLOSE CR_CLOSE_A TAIL =>
  fuzz_walk_inst strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel emit
    dx ds dw dp dh db dinv d_tin d_tout i_tin i_tout cstackA xs crC crK crphi crPHI0 CE CASES GZCLOSE CR_CLOSE_A TAIL
    STKB gA_go_stepF.

End GoInst.

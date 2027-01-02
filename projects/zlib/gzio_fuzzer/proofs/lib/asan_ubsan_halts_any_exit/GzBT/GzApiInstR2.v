(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB GzReadContractsB RtCalleesB
  GzReadCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require ArtIsn ArtIsnSn I_rtaGz IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzavailB PGzdecompB PGzlookOkB PGzfetchB PGzgetcOkB PGzgetsOkB
  PGzgetsOk2B PGzungetcOkB PGzdirectB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_readBK PGzreadB PGzfreadB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require ISn ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require IA_Bridge IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFileB Require ReadEofB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzZriBReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require BSkipStmtB PGzskipBW PGzskipB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma snp3_R2 : forall cstack_of : gz_callee -> Z, ISn.ISN_DEPTH + 64 <= cstack_of CSnprintf ->
  IcptSnB.snprintf3_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  intros cstack_of STKSN.
  eapply ISnBr.snprintf3_okA;
    try first [ exact rta_art_facts | exact RT_iclifts.rta_shw | exact ArtIsn.rta_live_shadow
              | exact ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
              | exact STKSN | reflexivity ];
    match goal with |- ?g => fail 0 "UNFILLED:" g end.
Qed.

Section ApiInstR2.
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
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z).
Variable CE : Ceiling.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

(** The credit terms' signs, gz_error's row and the budgets R1's leaves read (as R1). *)
Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.
Hypothesis CR_ERR : mcost 1 <= cr_pcr FGz_error.
Hypothesis CSTK0 : forall cf, 0 <= cstack_of cf.
Hypothesis STKSN : ISn.ISN_DEPTH + 64 <= cstack_of CSnprintf.
(** The read chain's model and table rows (as A). *)
Hypothesis GINIT : gi_init2 GOPSC = IRealS.gi_init2_of (gmalloc GOPSC) g_fresh.
Hypothesis ITIN : i_tin = @IRealS.i_tin gptr.
Hypothesis ITOUT : i_tout = @IRealS.i_tout gptr.
Hypothesis STKI : 256 + RT_STACK <= xs XAInflateInit2_ /\ 112 + cstack_of CMalloc <= xs XAInflateInit2_.
Hypothesis STKR : 144 + RT_STACK <= xs XAInflateReset.
Hypothesis CR_LOOK : 2 * 134217728 + mcost GIA_STATE_SIZE + cr_pcr FGz_avail <= cr_pcr FGz_look.
Hypothesis GIRESET : forall i, gi_reset GOPSC i = IRealS.gi_reset_of i.
(** inflateReset's call contract at the instance (1.4's gz_look calls inflateReset), from GzBInst/GzZriBReset, as A's [gA_ireset_instR] (the B run calls no memset, so A's MSET premise is gone). *)
Lemma gA_ireset_instR : IA_CallsReset.ireset_specA GOPSC (xs XAInflateReset) gaddr zriA i_tin i_tout IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA.
Proof.
  rewrite ITIN, ITOUT.
  eapply (GzZriBReset.ireset_specA_okA GOPSC);
    first [ exact GIRESET | exact STKR | exact rta_art_facts | exact gA_env_laws
          | exact gA_owned_align8 | apply gA_law_A_keep | (intros; reflexivity) ].
Qed.

(** R1's leaves at this section's variables. *)
Local Ltac r1c :=
  first [ exact HC | exact HKC | exact CR_ERR | exact CSTK0 | exact (snp3_R2 cstack_of STKSN) | reflexivity | lia ].

Lemma lseek_R2 : lseek_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzApiInstR1.gA_lseek_instR. Qed.
Lemma free_R2 : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzApiInstR1.gA_free_instR. Qed.
Lemma malloc_R2 : malloc_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzApiInstR1.gA_malloc_instR. Qed.
Lemma strlen_R2 : strlen_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply GzApiInstR1.gA_strlen_instR. Qed.
Lemma gz_error_R2 : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_pd.
Proof. eapply GzApiInstR1.gA_gz_error_instR; r1c. Qed.

Lemma read_eof_R2 : read_eof_specA GOPSC (xs XARead) gaddr genvA gframeA clA_live clA_frames RTA gnstepA rd_eof.
Proof.
  eapply ReadEofB.read_eof_specA_ok; first [ exact rta_art_facts | exact I_rtaGz.rta_read_heap_any | (intros; reflexivity) ].
Qed.

(** A stack fact (R1's [stk]). *)
Local Ltac stk :=
  cbn [gstkA];
  match goal with |- _ <= ?h _ _ => unfold h end; unfold frA, lmaxA; cbn [fold_right];
  pose proof (leafA_rt cstack_of xs);
  repeat match goal with
         | |- context [cstack_of ?c] =>
             lazymatch goal with
             | _ : cstack_of c <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_cs cstack_of xs c)
             end
         | |- context [xs ?x] =>
             lazymatch goal with
             | _ : xs x <= leafA cstack_of xs |- _ => fail
             | _ => pose proof (leafA_xs cstack_of xs x)
             end
         end;
  lia.

Local Ltac ri_arith :=
  lazymatch goal with
  | |- _ /\ _ => split; ri_arith
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => first [ (cbn; lia) | (apply Nat.leb_le; vm_compute; reflexivity) ]
  | |- _ <= _ => first [ stk | (cbn; lia) | (apply Z.leb_le; vm_compute; reflexivity) ]
  end.

Local Ltac ri_close :=
  first [ exact lseek_R2 | exact free_R2 | exact gA_env_laws | exact gA_client_laws
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep
        | exact (gA_zrd_framed gaddr dx ds dw dp dh db dinv) | exact gA_zri_framed
        | exact rta_art_facts | exact gA_nstep_obs | exact gA_owned_align | exact gA_owned_align8
        | exact gA_rd_frame | exact gA_client_keep
        | exact GzApiInstR1.gA_cl_errnoR | exact GzApiInstR1.gA_errno_cell_lawA | exact GzApiInstR1.gA_errno_write_lawA
        | exact HC | exact HKC
        | apply gA_law_A_client | apply gA_law_A_keep
        | ri_arith | (intros; reflexivity) | lia ].

Lemma iinit2_R2 : iinit2_specA GOPSC (xs XAInflateInit2_) gaddr zriA i_tin i_tout IRealS.iblocks genvA gframeA
  clA_live clA_frames RTA gnstepA.
Proof.
  rewrite ITIN, ITOUT.
  eapply (IA_Bridge.iinit2_bridge14 DS gclA GOPSC genvA gframeA gclientA clA_live clA_frames RTA gnstepA cpcA
            cstack_of);
    first [ exact GINIT | exact STKI | exact rta_asan_memset | exact malloc_R2 | ri_close ].
Qed.

Lemma iblocks_len5_R2 : forall i : IRealS.istate gptr, (length (IRealS.iblocks i) <= 5)%nat.
Proof. intros i. unfold IRealS.iblocks. destruct (IRealS.ii_w i); cbn [length]; lia. Qed.

Local Ltac rd_one :=
  lazymatch goal with
  | |- context [IA_CallsReset.ireset_specA] => exact gA_ireset_instR
  | |- _ =>
  first [ exact GINIT | exact STKI | exact CR_LOOK | exact malloc_R2 | exact read_eof_R2
        | exact iinit2_R2 | exact iblocks_len5_R2
        | exact rta_asan_memset | exact rta_asan_memcpy | exact gA_client_sp | exact gA_heap_below
        | exact rta_stack_malloc_0
        | exact (fun Σ m f k H Hin => af_frames_wr RTA rta_art_facts Σ m f k H Hin)
        | (apply gA_gfresh_specA; intros; reflexivity)
        | ri_close ]
  end.
Local Ltac rd_close := repeat (lazymatch goal with |- _ /\ _ => split end); rd_one.

Local Ltac gclose tac :=
  first [ tac | (idtac "OPEN-GOAL:"; match goal with |- ?G => idtac G end) ].

Lemma gz_avail_R2 : gz_avail_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzavailB.gz_avail_okA with (client := gclientA) (read_stack := xs XARead).
  all: gclose ltac:(idtac; rd_close). all: fail.
Qed.

Lemma gz_avail2_R2 : gz_avail_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzavailB.gz_avail_ok2A with (client := gclientA) (read_stack := xs XARead).
  all: gclose ltac:(idtac; rd_close). all: fail.
Qed.

Lemma gz_decomp_R2 : gz_decomp_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzdecompB.gz_decomp_okA with (client := gclientA).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_error_stmtA] => exact gz_error_R2
    | |- context [PGzavailB.gz_avail_stmtAD] =>
        eapply PGzavailB.gz_avail_ok_atD with (client := gclientA) (read_stack := xs XARead); rd_close
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gz_look_R2 : gz_look_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzlookOkB.gz_look_okA with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of)
    (init2_stack := xs XAInflateInit2_) (reset_stack := xs XAInflateReset).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_avail_stmtA] => exact gz_avail_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gz_look2_R2 : gz_look_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzlookOkB.gz_look_ok2A with (client := gclientA) (cpc_of := cpcA) (cstack_of := cstack_of)
    (init2_stack := xs XAInflateInit2_) (reset_stack := xs XAInflateReset) (cr_of := cr_pcr) (lv_of := lv_pd).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_avail_stmt2A] => exact gz_avail2_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gz_fetch_R2 : gz_fetch_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzfetchB.gz_fetch_okA with (client := gclientA).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmtA] => exact gz_look_R2
    | |- context [gz_decomp_stmtA] => exact gz_decomp_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gz_fetch2_R2 : gz_fetch_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr.
Proof.
  eapply PGzfetchB.gz_fetch_ok2A with (client := gclientA) (cr_of := cr_pcr) (lv_of := lv_pd).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmt2A] => exact gz_look2_R2
    | |- context [gz_look_stmtA] => exact gz_look_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Lemma gz_fetchE_R2 : PGzfetchB.gz_fetch_stmtAE GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  eapply PGzfetchB.gz_fetch_okAE with (client := gclientA).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [gz_look_stmtA] => exact gz_look_R2
    | |- context [gz_decomp_stmtA] => exact gz_decomp_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

(** gz_skip at the instance (r3): GzBS/PGzskipB.gz_skip_okB at GzStackB's [sk_Gz_skip], no fake frame,
    gz_fetch + gz_error's credits and live chunks (its Hres at equality). *)
Lemma gz_skip_R2 : BSkipStmtB.gz_skip_stmtB GOPSC gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA PGzskipBW.GSK (sk_Gz_skip cstack_of xs) 0%nat
  (cr_pcr FGz_fetch + cr_pcr FGz_error) (lv_pd FGz_fetch + lv_pd FGz_error)%nat.
Proof.
  eapply PGzskipB.gz_skip_okB with (client := gclientA) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr)
    (cr_of := cr_pcr) (lv_of := lv_pd).
  all: gclose ltac:(idtac; lazymatch goal with
    | |- context [PGzfetchB.gz_fetch_stmtAE] => exact gz_fetchE_R2
    | |- context [gz_error_stmtA] => exact gz_error_R2
    | |- _ => first [ rd_close | (intros; cbn; lia) ]
    end).
  all: fail.
Qed.

Local Ltac rf_close :=
  lazymatch goal with
  | |- context [BSkipStmtB.gz_skip_stmtB] => exact gz_skip_R2
  | |- context [PGzfetchB.gz_fetch_stmtAE] => exact gz_fetchE_R2
  | |- context [gz_fetch_stmtA] => exact gz_fetch_R2
  | |- context [gz_fetch_stmt2A] => exact gz_fetch2_R2
  | |- context [gz_look_stmtA] => exact gz_look_R2
  | |- context [gz_look_stmt2A] => exact gz_look2_R2
  | |- context [gz_decomp_stmtA] => exact gz_decomp_R2
  | |- context [gz_error_stmtA] => exact gz_error_R2
  | |- _ => first [ exact (PGzgetsOkB.ggA_memcpy_fc_of RTA e_asan_memcpy rta_asan_memcpy)
                  | exact (PGzgetsOkB.ggA_memchr_fc_of RTA rta_memchr)
                  | rd_close | (intros; cbn; lia) ]
  end.

Lemma gz_read_R2 : gz_read_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  (* r3: gz_skip's budget named (the lemma's binders if it has them; else none are open) *)
  first [ eapply PGz_readBK.gz_read_okA with (skip_stack := sk_Gz_skip cstack_of xs) (skip_fk := 0%nat)
            (skip_cr := cr_pcr FGz_fetch + cr_pcr FGz_error) (skip_lv := (lv_pd FGz_fetch + lv_pd FGz_error)%nat)
        | eapply PGz_readBK.gz_read_okA ].
  all: gclose ltac:(idtac; rf_close). all: fail.
Qed.

Lemma gz_read0_R2 : gz_read0_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  first [ eapply PGz_readBK.gz_read0_okA with (client := gclientA) (skip_stack := sk_Gz_skip cstack_of xs)
            (skip_fk := 0%nat) (skip_cr := cr_pcr FGz_fetch + cr_pcr FGz_error)
            (skip_lv := (lv_pd FGz_fetch + lv_pd FGz_error)%nat)
        | eapply PGz_readBK.gz_read0_okA with (client := gclientA) ].
  all: gclose ltac:(idtac; rf_close). all: fail.
Qed.

Local Ltac rr_close :=
  lazymatch goal with
  | |- context [gz_read_stmtA] => exact gz_read_R2
  | |- context [gz_read0_stmtA] => exact gz_read0_R2
  | |- _ => rf_close
  end.

(** ** The seven read API functions at the instance *)
Theorem gA_gzread_inst : gzread_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzreadB.gzread_okA. all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzfread_inst : gzfread_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzfreadB.gzfread_okA. all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzgetc_inst : gzgetc_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzgetcOkB.gzgetc_okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzgetc__inst : gzgetc__stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzgetcOkB.gzgetc__okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzdirect_inst : gzdirect_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof. eapply PGzdirectB.gzdirect_okA with (client := gclientA). all: gclose ltac:(idtac; rr_close). all: fail. Qed.

Theorem gA_gzungetc_inst : gzungetc_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  first [ eapply PGzungetcOkB.gzungetc_okA with (client := gclientA) (skip_stack := sk_Gz_skip cstack_of xs)
            (skip_fk := 0%nat) (skip_cr := cr_pcr FGz_fetch + cr_pcr FGz_error)
            (skip_lv := (lv_pd FGz_fetch + lv_pd FGz_error)%nat)
        | eapply PGzungetcOkB.gzungetc_okA with (client := gclientA) ].
  all: gclose ltac:(idtac; rr_close). all: fail.
Qed.

Theorem gA_gzgets_inst : gzgets_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Proof.
  first [ eapply PGzgetsOk2B.gzgets_okA with (skip_stack := sk_Gz_skip cstack_of xs) (skip_fk := 0%nat)
            (skip_cr := cr_pcr FGz_fetch + cr_pcr FGz_error) (skip_lv := (lv_pd FGz_fetch + lv_pd FGz_error)%nat)
        | eapply PGzgetsOk2B.gzgets_okA ].
  all: gclose ltac:(idtac; rr_close). all: fail.
Qed.

End ApiInstR2.

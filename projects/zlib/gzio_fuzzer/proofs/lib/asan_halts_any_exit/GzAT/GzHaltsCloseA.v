(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzLibContractsA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzDeflCallsA GzWriteContractsA GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzIA Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require PGzcloseA PGzclose_rA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require PGzclose_wA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDEndA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInstP Require GzCloseCA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** errno's cell (4 bytes at TP_A - 164) is a client static: one of CLIENT_STATIC's ranges holds it, clear of
    RT_STATIC and of the lib's cells (D_libiface.LIB_FP, gclientA's clause since slot 2's ENV_LIB (a'), as in
    GzAT/GzApiInstR's gA_cl_errnoR).  The range is picked out of the list by the proof (no address literal here). *)
Local Ltac st_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold D_defs.TP_A; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_cl_errno : forall c s sp, gclientA c s sp (D_defs.TP_A - 164) 4.
Proof.
  intros c s sp. right; left.
  first [ st_range ltac:(left; reflexivity) | st_range ltac:(right; left; reflexivity)
        | st_range ltac:(do 2 right; left; reflexivity) | st_range ltac:(do 3 right; left; reflexivity)
        | st_range ltac:(do 4 right; left; reflexivity) | st_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** Every credit row is nonnegative (HarnessA.cr_pcr_rows at the harness fixes' table, whose
    rows are no longer literals). *)
Lemma gA_cr_nn : forall fn, 0 <= cr_pcr fn.
Proof.
  destruct cr_pcr_rows as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NN). exact NN.
Qed.

Lemma gA_zrd_weak : forall {DS : Type} (dx : DS -> deflate_state) (ds dw dp dh db : DS -> gptr)
  (dinv : deflate_state -> Prop), zrd_weak_law (zrdA gaddr dx ds dw dp dh db dinv).
Proof.
  intros DS dx ds dw dp dh db dinv m S d H. destruct H as [Z _]. split; [exact Z | discriminate].
Qed.

Section CloseInst.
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
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Variable CE : Ceiling.
(** The callees' fake-frame counts (cfkA) and the live-chunk table. *)
Variable cfk_of : gz_callee -> nat.
Variable lv_of : gz_fn -> nat.
(** The runtime's contracts (GzHaltsA.RCA at the halts row, RCA_eq (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzADrv/RcaEqW.v) at the eq row). *)
Variable RC : rt_contracts RTA.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) (i_inflate CE) i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

(** The credit terms' signs (S2's refund form). *)
Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.
Hypothesis Hphi : forall d, 0 <= crphi d.
Hypothesis HPHI0 : 0 <= crPHI0.
(** deflateEnd pushes no fake frame of gzclose_w's count. *)
Hypothesis HCFKD : (cfk_of CDeflateEnd <= fk_pcr FGzclose_w)%nat.
(** The live-chunk table's close rows (fix (A)). *)
Hypothesis HLVE : (lv_of FGz_error <= lv_of FGzclose_r)%nat.
Hypothesis HLVW : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis HLVR : (lv_of FGzclose_r <= lv_of FGzclose)%nat.
Hypothesis HLVWC : (lv_of FGzclose_w <= lv_of FGzclose)%nat.
(** The open leaves. *)
Hypothesis HIEND : iend_specA GOPSC (cstack_of CInflateEnd) gaddr zriA IRealS.iblocks genvA gframeA clA_live
  clA_frames RTA gnstepA.
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_of.
Hypothesis HZERO : gz_zero_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Hypothesis HDEND : dend_cspecA GOPSC gaddr ZRD DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of
  cfk_of.
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.

(** free at the instance: RCA's free contract. *)
Lemma gA_free_inst : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_free_specA;
    first [ exact rta_art_facts | exact (rc_free _ RC) | (intros; reflexivity) | reflexivity ].
Qed.

(** A stack fact: the caller's budget unfolded one level (GzStackA's frA over leafA and its callees' budgets). *)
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
         end;
  lia.

(** The arithmetic facts: pc (computation), stack ([stk]), fake-frame / credit counts at the tables. *)
Local Ltac cl_arith :=
  lazymatch goal with
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => cbn; lia
  | |- _ <= _ => first [ stk | (cbn; lia) | apply gA_cr_nn ]
  end.

Local Ltac cl_close :=
  first [ exact HIEND | exact HERR | exact HZERO | exact HCOMP | exact HDEND | exact HCLR | exact HCLW
        | exact gA_free_inst | exact gA_env_laws | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv)
        | exact gA_zri_keep | exact rta_art_facts | exact gA_nstep_obs | exact gA_owned_align8 | exact gA_rd_frame
        | exact gA_wr_frame | exact gA_client_keep | exact gA_cl_errno
        | exact HC | exact HKC | exact Hphi | exact HPHI0 | exact HCFKD
        | exact HLVE | exact HLVW | exact HLVR | exact HLVWC
        | cl_arith | (intros; reflexivity) ].

Theorem gzclose_inst : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzcloseA.gzclose_okA with (client := gclientA);
    [ cl_close ..
    | eapply PGzclose_rA.gzclose_r_okA with (cpc_of := cpcA) (cstack_of := cstack_of)
        (end_stack := cstack_of CInflateEnd) (client := gclientA); cl_close
    | eapply PGzclose_wA.gzclose_w_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of)
        (client := gclientA); cl_close ].
Qed.

End CloseInst.

(** ** GZCLOSE with the callee bridges: deflateEnd from the GzAInst/GzDEndA.gA_dend_cspecA
   , close for both arms from the GzAInstP/GzCloseCA.  Their table premises on the
    callee budgets ([HCSTC], [STKE], [STKF]) and the model's deflateEnd / invariant ([GEND], [DE_CHK]) stay
    premises here, for the model and table proofs. *)
Section CloseInst2.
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
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Variable CE : Ceiling.
Variable cfk_of : gz_callee -> nat.
Variable lv_of : gz_fn -> nat.
Variable RC : rt_contracts RTA.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) (i_inflate CE) i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).

Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.
Hypothesis Hphi : forall d, 0 <= crphi d.
Hypothesis HPHI0 : 0 <= crPHI0.
Hypothesis HCFKD : (cfk_of CDeflateEnd <= fk_pcr FGzclose_w)%nat.
Hypothesis HLVE : (lv_of FGz_error <= lv_of FGzclose_r)%nat.
Hypothesis HLVW : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis HLVR : (lv_of FGzclose_r <= lv_of FGzclose)%nat.
Hypothesis HLVWC : (lv_of FGzclose_w <= lv_of FGzclose)%nat.
(** close's frame within its budget (GzCloseCA's Hcstc); deflateEnd's budget (GzDEndA's STKE / STKF). *)
Hypothesis HCSTC : 32 <= cstack_of CClose.
Hypothesis STKE : 0x20000 <= cstack_of CDeflateEnd.
Hypothesis STKF : cstack_of CFree + 80 <= 0x20000.
(** The model's deflateEnd frees the five blocks (GzDEndA's GEND) and the invariant passes deflate's check. *)
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndA.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis DE_CHK : forall x, dinv x -> deflateStateCheck x = false.
(** The open leaves. *)
Hypothesis HIEND : iend_specA GOPSC (cstack_of CInflateEnd) gaddr zriA IRealS.iblocks genvA gframeA clA_live
  clA_frames RTA gnstepA.
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_of.
Hypothesis HZERO : gz_zero_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.

Local Ltac cl2 :=
  first [ exact RC | exact HIEND | exact HERR | exact HZERO | exact HCOMP | exact HC | exact HKC | exact Hphi | exact HPHI0
        | exact HCFKD | exact HLVE | exact HLVW | exact HLVR | exact HLVWC | exact HCSTC | exact STKE | exact STKF
        | exact GEND | exact DE_CHK | exact rta_art_facts | exact gA_nstep_obs | exact gA_env_laws
        | exact gA_owned_align8 | (eapply gA_free_inst; exact RC) | reflexivity | apply gA_cr_nn ].

(** deflateEnd at the instance (bridge). *)
Lemma gA_dend_inst : dend_cspecA GOPSC gaddr ZRD DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of
  cfk_of.
Proof. eapply GzDEndA.gA_dend_cspecA with (client := gclientA); cl2. Qed.

Theorem gzclose_inst2 : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply gzclose_inst with (cfk_of := cfk_of);
    first [ cl2 | exact gA_dend_inst
          | (eapply GzCloseCA.gA_close_rd_cspecA; cl2) | (eapply GzCloseCA.gA_close_wr_cspecA; cl2) ].
Qed.

End CloseInst2.

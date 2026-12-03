(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs D_libiface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGzcloseB PGzclose_rB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require PGzclose_wB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDEndB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** errno's cell (TP_A - 164 = 0x604cec) is a client static: B's fourth CLIENT_STATIC range. *)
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
        | st_range ltac:(do 2 right; left; reflexivity) | st_range ltac:(do 3 right; left; reflexivity) ].
Qed.

(** Every credit row is nonnegative (GzBInst/GzFkA's cr_pcr_nonneg). *)
Lemma gA_cr_nn : forall fn, 0 <= cr_pcr fn.
Proof. exact cr_pcr_nonneg. Qed.

(** Hzrd_weak at the instance: zrdA's flag only adds "not FINISH" when it is true. *)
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
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Variable CE : Ceiling.
Variable cfk_of : gz_callee -> nat.
Variable lv_of : gz_fn -> nat.
Variable RC : rt_contracts RTA.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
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
(** The leaves left as premises. *)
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
(** A hypothesis here: the close pair at the B instance (A: GzBInstP/GzCloseCB). *)
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.

(** free at the instance: RCA's free contract. *)
Lemma gA_free_inst : free_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof.
  eapply gA_free_specA;
    first [ exact rta_art_facts | exact (rc_free _ RC) | (intros; reflexivity) | reflexivity ].
Qed.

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

Local Ltac cl_arith :=
  lazymatch goal with
  | |- _ = _ => reflexivity
  | |- (_ <= _)%nat => cbn; lia
  | |- _ <= _ => first [ stk | (cbn; lia) | apply gA_cr_nn ]
  end.

Local Ltac cl_close :=
  first [ exact HIEND | exact HERR | exact HZERO | exact HCOMP | exact HDEND | exact HCLR | exact HCLW
        | exact gA_free_inst | exact gA_env_laws | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv)
        | exact gA_zri_keep | exact rta_art_facts | exact gA_nstep_obs | exact gA_owned_align
        | exact gA_owned_align8 | exact gA_rd_frame
        | exact gA_wr_frame | exact gA_client_keep | exact gA_cl_errno
        | exact HC | exact HKC | exact Hphi | exact HPHI0 | exact HCFKD
        | exact HLVE | exact HLVW | exact HLVR | exact HLVWC
        | cl_arith | (intros; reflexivity) ].

Theorem gzclose_inst : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzcloseB.gzclose_okA with (client := gclientA);
    [ cl_close ..
    | eapply PGzclose_rB.gzclose_r_okA with (cpc_of := cpcA) (cstack_of := cstack_of)
        (end_stack := cstack_of CInflateEnd) (client := gclientA); cl_close
    | eapply PGzclose_wB.gzclose_w_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of)
        (client := gclientA); cl_close ].
Qed.

End CloseInst.

(** ** GZCLOSE with deflateEnd from GzBInst/GzDEndB.  Its table premises on the callee budgets ([STKE], [STKF])
    and the model's deflateEnd / invariant ([GEND], [DE_CHK]) stay premises of the model and table files; the
    close pair stays a premise (above). *)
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
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Variable CE : Ceiling.
Variable cfk_of : gz_callee -> nat.
Variable lv_of : gz_fn -> nat.
Variable RC : rt_contracts RTA.

Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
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
Hypothesis STKE : 0x20000 <= cstack_of CDeflateEnd.
Hypothesis STKF : cstack_of CFree + 80 <= 0x20000.
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndB.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis DE_CHK : forall x, dinv x -> deflateStateCheck x = false.
Hypothesis HIEND : iend_specA GOPSC (cstack_of CInflateEnd) gaddr zriA IRealS.iblocks genvA gframeA clA_live
  clA_frames RTA gnstepA.
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_of.
Hypothesis HZERO : gz_zero_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
(** A hypothesis here: the close pair at the B instance. *)
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.

Local Ltac cl2 :=
  first [ exact RC | exact HIEND | exact HERR | exact HZERO | exact HCOMP | exact HC | exact HKC | exact Hphi | exact HPHI0
        | exact HCFKD | exact HLVE | exact HLVW | exact HLVR | exact HLVWC | exact STKE | exact STKF
        | exact GEND | exact DE_CHK | exact HCLR | exact HCLW | exact rta_art_facts | exact gA_nstep_obs
        | exact gA_env_laws | exact gA_owned_align8 | (eapply gA_free_inst; exact RC) | reflexivity | apply gA_cr_nn ].

(** deflateEnd at the instance (GzBInst/GzDEndB). *)
Lemma gA_dend_inst : dend_cspecA GOPSC gaddr ZRD DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of
  cfk_of.
Proof. eapply GzDEndB.gA_dend_cspecA with (client := gclientA); cl2. Qed.

Theorem gzclose_inst2 : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof. eapply gzclose_inst with (cfk_of := cfk_of); first [ cl2 | exact gA_dend_inst ]. Qed.

End CloseInst2.

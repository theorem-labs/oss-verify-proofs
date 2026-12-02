(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require IA_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require PGzcompB PGzzeroB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDEndB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleesB
  GzCCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsCloseB GzHaltsCloseB3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CloseInst4.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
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
Variable psi : DS -> Z -> Z -> Z.
Variables (KR KP : Z).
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
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_of.
Hypothesis Hpsi_lo : forall d n f, crC * crphi d <= psi d n f.
Hypothesis Hpsi_hi : forall d n f, psi d n f <= crC * crphi d + KP.
Hypothesis HKPR : 0 <= KR /\ 0 <= KP /\ KP + KR <= crK.
Hypothesis WRA : write_ok_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.
Hypothesis DEFLA : deflate_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC psi.
Hypothesis DRESA : dreset_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstack_of cfk_of crC crphi KR.
Hypothesis HRES : (cfk_of CDeflate <= fk_pcr FGz_comp)%nat /\ (cfk_of CDeflateReset <= fk_pcr FGz_comp)%nat.
Hypothesis INITA : gz_init_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Hypothesis HLVI : (lv_of FGz_init <= lv_of FGz_comp)%nat.
(** gz_zero's live-chunk row over gz_init (fix (A)'s table). *)
Hypothesis HLVZI : (lv_of FGz_init <= lv_of FGz_zero)%nat.
(** inflateEnd's budget (IA_Bridge's STK_END at end_stack := cstack_of CInflateEnd) and the model's inflateEnd. *)
Hypothesis STK_END : 64 + RT_STACK <= cstack_of CInflateEnd /\ 64 + cstack_of CFree <= cstack_of CInflateEnd.
Hypothesis GIEND : forall i, gi_end GOPSC i = IRealS.gi_end_of (gfree GOPSC) i.
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of wr_ok.

Local Ltac stk4 :=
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

Local Ltac c4 :=
  first [ exact RC | exact WRA | exact DEFLA | exact DRESA | exact INITA | exact HRES | exact Hpsi_lo | exact Hpsi_hi
        | exact HKPR | exact HC | exact HKC | exact Hphi | exact HPHI0 | exact HLVZI | exact STK_END | exact GIEND
        | exact gA_env_laws | exact gA_wr_frame | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep
        | exact (gA_zrd_weak dx ds dw dp dh db dinv) | exact rta_art_facts | exact gA_nstep_obs
        | exact gA_heap_below | exact gA_owned_align | exact gA_owned_align8 | (eapply gA_law_A_keep; exact rta_art_facts)
        | exact (rc_asan_memset _ RC) | exact rta_asan_memset | (eapply gA_free_inst; exact RC)
        (* the errno Sections' two *)
        | exact gA_client_keep | exact gA_cl_errno
        | (intros; reflexivity)
        | lazymatch goal with
          | |- _ = _ => reflexivity
          | |- (_ <= _)%nat /\ _ => split; [cbn; lia | exact HLVI]
          | |- (_ <= _)%nat => cbn; lia
          | |- _ /\ _ => repeat split; first [ stk4 | (cbn; lia) | apply gA_cr_nn ]
          | |- _ <= _ => first [ stk4 | (cbn; lia) | apply gA_cr_nn ]
          end ].

(** gz_comp's second form (the size-8 entry gz_zero calls) at the instance. *)
Lemma gA_comp2_inst : gz_comp_stmt2A GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Proof.
  eapply PGzcompB.gz_comp_ok2A with (cpc_of := cpcA) (cstack_of := cstack_of) (cfk_of := cfk_of) (client := gclientA)
    (psi := psi) (KR := KR) (KP := KP); c4.
Qed.

(** memset at the instance: RCA's ASan memset. *)
Lemma gA_memset_inst : memset_cspecA gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstack_of.
Proof. eapply gA_memset_cspecA; c4. Qed.

(** gz_zero at the instance. *)
Lemma gA_zero_inst : gz_zero_stmtA GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply PGzzeroB.gz_zero_okA with (cpc_of := cpcA) (cstack_of := cstack_of) (client := gclientA);
    first [ exact gA_comp2_inst | exact gA_memset_inst | c4 ].
Qed.

(** inflateEnd at the instance. *)
Lemma gA_iend_inst : iend_specA GOPSC (cstack_of CInflateEnd) gaddr zriA IRealS.iblocks genvA gframeA clA_live
  clA_frames RTA gnstepA.
Proof.
  eapply (IA_Bridge.iend_bridge14 DS gclA GOPSC genvA gframeA gclientA clA_live clA_frames RTA gnstepA cpcA
            cstack_of); c4.
Qed.

Theorem gzclose_inst4 : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply gzclose_inst3 with (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP);
    first [ exact gA_zero_inst | exact gA_iend_inst | exact HERR | exact HCFKD | exact HLVE | exact HLVW
          | exact HLVR | exact HLVWC | exact HCLR | exact HCLW | exact STKE | exact STKF | exact GEND | exact DE_CHK
          | exact HLVI | c4 ].
Qed.

End CloseInst4.

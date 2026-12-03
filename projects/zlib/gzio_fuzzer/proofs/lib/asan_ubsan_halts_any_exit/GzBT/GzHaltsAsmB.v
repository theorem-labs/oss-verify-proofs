(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require PGz_openB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_DReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDeflB GzDEndB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessDefsP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsCloseB5 GzHaltsGoB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Asm.
Context {DS : Type}.
(** The model functions (E0's GzModels at the top). *)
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
(** The stream record's projections. *)
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** The interceptors' budget table (GzStkbB's xsA at the top). *)
Variable xs : gz_xcA -> Z.
Variable CE : Ceiling.

Local Notation dinv := Br_qzd.dinvq.
(** The instance's credit term, floored at 0 (as A). *)
Local Notation crphi := (fun d : DS => Z.max 0 ((3 * GzDeflB.WcA (dx d) + 16382) / 16383)).
Local Notation psi := (GzDeflB.psiA dx crphi).
Local Notation GOPSC := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                           (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstackA xs).

(** ** Named hypotheses *)
(** The model rows [D_instGFacts at E0's models: they close at the top]. *)
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndB.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis GIEND : forall i, gi_end GOPSC i = IRealS.gi_end_of (gfree GOPSC) i.
(** gz_comp's and gz_error's callees at the instance [GzBT/GzCompPremB]. *)
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_pd.
Hypothesis PSI_LO : forall d n f, 1 * crphi d <= psi d n f.
Hypothesis PSI_HI : forall d n f, psi d n f <= 1 * crphi d + 3.
Hypothesis WRA : write_ok_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA wr_ok.
Hypothesis DEFLA : deflate_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstackA cfkA 1 psi.
Hypothesis DRESA : dreset_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstackA cfkA 1 crphi 9.
Hypothesis INITA : gz_init_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi 0.
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA wr_ok.
Hypothesis HSNP1 : IcptSnB.snprintf1_cspecAF gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA.
Hypothesis HOPEN : PGz_openB1.open_cspecA GOPSC gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA cpcA
  cstackA.
Hypothesis Hpush : cl_push_laws gaddr genvA gframeA gclientA clA_live clA_frames cl_pushA.
(** The harness's rows [CASES: GzBT/GzCasesInstB; STKB: GzBInst/GzStkbB.gA_stkb_table]. *)
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA GOPSC (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA gframeA
    gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr (GzPotA.cr_potw 1 12 crphi) cs.
Hypothesis STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.

(** ** The table's rows, by computation (as A) *)
(** gzopen's credit row (HarnessB.cr_pcr_rows). *)
Lemma HCR2 : 2 * mcost 1 <= cr_pcr FGzopen.
Proof. exact (proj1 (proj2 cr_pcr_rows)). Qed.

Lemma HCFKD : (cfkA CDeflateEnd <= fk_pcr FGzclose_w)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma HRES : (cfkA CDeflate <= fk_pcr FGz_comp)%nat /\ (cfkA CDeflateReset <= fk_pcr FGz_comp)%nat.
Proof. split; apply Nat.leb_le; vm_compute; reflexivity. Qed.

Lemma HLVE : (lv_pd FGz_error <= lv_pd FGzclose_r)%nat.
Proof. cbn [lv_pd]. lia. Qed.
Lemma HLVW : (lv_pd FGz_zero + lv_pd FGz_comp + lv_pd FGz_error <= lv_pd FGzclose_w)%nat.
Proof. cbn [lv_pd]. lia. Qed.
Lemma HLVR : (lv_pd FGzclose_r <= lv_pd FGzclose)%nat.
Proof. cbn [lv_pd]. lia. Qed.
Lemma HLVWC : (lv_pd FGzclose_w <= lv_pd FGzclose)%nat.
Proof. cbn [lv_pd]. lia. Qed.

(** The floored credit term's sign (the gz proofs' Hphi). *)
Lemma HPHI : forall d : DS, 0 <= crphi d.
Proof. intros d. apply Z.le_max_l. Qed.

(** ** GZCLOSE at the instance's terms *)
Lemma gzclose_asm : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd 1 12 crphi 0.
Proof.
  eapply gzclose_inst5 with (cfk_of := cfkA) (psi := psi) (KR := 9) (KP := 3) (RC := GzApiInstR1.RcaR.RCA);
    first [ exact HPHI | exact GEND | exact GIEND | exact HCFKD | exact HRES | exact HLVE
          | exact HLVW | exact HLVR
          | exact HLVWC | exact HERR | exact PSI_LO | exact PSI_HI | exact WRA | exact DEFLA | exact DRESA
          | exact INITA | exact HCLR | exact HCLW | exact (fun x Hx => proj1 (DAB_DReset.dinvq_dr_ok x Hx))
          | (cbn; lia) | lia ].
Qed.

Definition fuzz_walk_asm :=
  fun LFD MK_STK MKSTK MKSTEMP CLOSE CR_CLOSE_A REMOVE TAIL =>
  fuzz_walk_go strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
    dx ds dw dp dh db dinv d_tin d_tout i_tin i_tout xs 1 12 crphi CE HCR2 HSNP1 HOPEN Hpush STKB gfuel emit 0
    LFD MK_STK MKSTK MKSTEMP CLOSE CASES gzclose_asm CR_CLOSE_A REMOVE TAIL.

End Asm.

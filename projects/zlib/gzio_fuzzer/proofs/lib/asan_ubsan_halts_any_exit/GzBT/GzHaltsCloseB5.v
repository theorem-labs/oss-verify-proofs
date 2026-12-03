(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzLibContractsB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB GzWriteContractsB GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDEndB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB GzCalleeTabB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsCloseB4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The four callee budget facts at cstackA. *)
Lemma tab_stkf : cstackA CFree + 80 <= 0x20000.
Proof. cbv [cstackA]. unfold RT_STACK. lia. Qed.

Lemma tab_stke : 0x20000 <= cstackA CDeflateEnd.
Proof. cbv [cstackA]. unfold ZA_STACK. lia. Qed.

Lemma tab_stk_iend : 64 + RT_STACK <= cstackA CInflateEnd /\ 64 + cstackA CFree <= cstackA CInflateEnd.
Proof. cbv [cstackA]. lia. Qed.

Section CloseInst5.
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
Local Notation STK := (gstkA cstackA xs).

Hypothesis HC : 0 <= crC.
Hypothesis HKC : 0 <= crK.
Hypothesis Hphi : forall d, 0 <= crphi d.
Hypothesis HPHI0 : 0 <= crPHI0.
Hypothesis HCFKD : (cfk_of CDeflateEnd <= fk_pcr FGzclose_w)%nat.
Hypothesis HLVE : (lv_of FGz_error <= lv_of FGzclose_r)%nat.
Hypothesis HLVW : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis HLVR : (lv_of FGzclose_r <= lv_of FGzclose)%nat.
Hypothesis HLVWC : (lv_of FGzclose_w <= lv_of FGzclose)%nat.
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndB.gd_end_ofA dx ds dw dp dh db GOPSC d.
Hypothesis DE_CHK : forall x, dinv x -> deflateStateCheck x = false.
Hypothesis HERR : gz_error_stmtA GOPSC gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr
  lv_of.
Hypothesis Hpsi_lo : forall d n f, crC * crphi d <= psi d n f.
Hypothesis Hpsi_hi : forall d n f, psi d n f <= crC * crphi d + KP.
Hypothesis HKPR : 0 <= KR /\ 0 <= KP /\ KP + KR <= crK.
Hypothesis WRA : write_ok_specA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA wr_ok.
Hypothesis DEFLA : deflate_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstackA cfk_of crC psi.
Hypothesis DRESA : dreset_cspecA GOPSC gaddr ZRD d_tin d_tout DBL genvA gframeA clA_live clA_frames RTA gnstepA cpcA
  cstackA cfk_of crC crphi KR.
Hypothesis HRES : (cfk_of CDeflate <= fk_pcr FGz_comp)%nat /\ (cfk_of CDeflateReset <= fk_pcr FGz_comp)%nat.
Hypothesis INITA : gz_init_stmtA GOPSC gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Hypothesis HLVI : (lv_of FGz_init <= lv_of FGz_comp)%nat.
Hypothesis HLVZI : (lv_of FGz_init <= lv_of FGz_zero)%nat.
Hypothesis GIEND : forall i, gi_end GOPSC i = IRealS.gi_end_of (gfree GOPSC) i.
Hypothesis HCLR : close_rd_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA rd_eof.
Hypothesis HCLW : close_wr_cspecA GOPSC gaddr genvA gframeA clA_live clA_frames RTA gnstepA cpcA cstackA wr_ok.

Theorem gzclose_inst5 : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  eapply gzclose_inst4 with (cstack_of := cstackA) (cfk_of := cfk_of) (psi := psi) (KR := KR) (KP := KP) (RC := RC);
    first [ exact HC | exact HKC | exact Hphi | exact HPHI0 | exact HCFKD | exact HLVE | exact HLVW | exact HLVR
          | exact HLVWC | exact tab_stke | exact tab_stkf | exact GEND | exact DE_CHK | exact HERR | exact Hpsi_lo
          | exact Hpsi_hi | exact HKPR | exact WRA | exact DEFLA | exact DRESA | exact HRES | exact INITA | exact HLVI
          | exact HLVZI | exact tab_stk_iend | exact GIEND | exact HCLR | exact HCLW ].
Qed.

End CloseInst5.

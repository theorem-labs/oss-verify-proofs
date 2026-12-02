(* SPDX-License-Identifier: MIT *)

(** * GzAT.GzHaltsCloseA5L — GZCLOSE at the ASan instance's callee table

    [gzclose_inst5]: GzAT/GzHaltsCloseA4L's [gzclose_inst4] at the callee table [cstack_of := cstackA]
    (GzAInst/GzCalleeTabA): the callee budget facts close by computation there ([HCSTC] close's 32 bytes, [STKE] /
    [STKF] deflateEnd's, [STK_END] inflateEnd's).  The fake-frame facts ([HCFKD], [HRES]) stay premises over [cfk_of]:
    at cfkA they need the fk table's deflate-family rows.  The other premises as in
    GzHaltsCloseA4L. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface RT_rep RT_artfacts Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA GzLibContractsA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzDeflCallsA GzWriteContractsA GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzDEndA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriAL GzFkA GzStackA GzCalleeTabA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAT Require Import GzHaltsCloseA4L.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The four callee budget facts at cstackA. *)
Lemma tab_cstc : 32 <= cstackA CClose.
Proof. cbv [cstackA]. unfold RT_STACK. lia. Qed.

Lemma tab_stkf : cstackA CFree + 80 <= 0x20000.
Proof. cbv [cstackA]. unfold RT_STACK. lia. Qed.

Lemma tab_stke : 0x20000 <= cstackA CDeflateEnd.
Proof. cbv [cstackA]. unfold ZA_STACK. lia. Qed.

Lemma tab_stk_iend : 64 + RT_STACK <= cstackA CInflateEnd /\ 64 + cstackA CFree <= cstackA CInflateEnd.
Proof. cbv [cstackA]. lia. Qed.

Section CloseInst5L.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).   (* [gzat14] GzOps gi_inflate is monadic at the 1.4 model *)
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
Variable xs : gz_xcA -> Z.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Variable CE : Ceiling.
Variable cfk_of : gz_callee -> nat.
Variable lv_of : gz_fn -> nat.
Variable psi : DS -> Z -> Z -> Z.
Variables (KR KP : Z).
Variable RC : rt_contracts RTA.

Local Notation GOPSC := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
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
Hypothesis GEND : forall d, gd_end GOPSC d = GzDEndA.gd_end_ofA dx ds dw dp dh db GOPSC d.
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
Hypothesis INITA : gz_init_stmtA GOPSC gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_of crphi crPHI0.
Hypothesis HLVI : (lv_of FGz_init <= lv_of FGz_comp)%nat.
Hypothesis HLVZI : (lv_of FGz_init <= lv_of FGz_zero)%nat.
Hypothesis GIEND : forall i, gi_end GOPSC i = IInstance.gi_end_of (gfree GOPSC) i.

Theorem gzclose_inst5 : gzclose_stmtAr GOPSC gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_of crC crK crphi crPHI0.
Proof.
  exact (gzclose_inst4 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel
           dx ds dw dp dh db dinv d_tin d_tout i_tin i_tout cstackA xs crC crK crphi crPHI0 CE cfk_of lv_of psi KR KP RC
           HC HKC Hphi HPHI0 HCFKD HLVE HLVW HLVR HLVWC tab_cstc tab_stke tab_stkf GEND DE_CHK HERR Hpsi_lo Hpsi_hi
           HKPR WRA DEFLA DRESA HRES INITA HLVI HLVZI tab_stk_iend GIEND).
Qed.

End CloseInst5L.

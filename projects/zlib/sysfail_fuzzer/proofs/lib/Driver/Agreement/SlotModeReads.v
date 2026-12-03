(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import GzModeTieKeepS GzTieKeepRS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk.
Open Scope Z_scope.
Section Mode.
  Context {rc : runConstT}.
  Variables (resv : list (Z * Z)) (sc : Z).
  #[local] Abbreviation keep k := (dT TIE (DriverWalk.arm resv sc k) (fun _ => TIE)).
  Lemma mode_35 : keep 35%N.
  Proof. apply T_op35. Qed.
  Lemma mode_36 : keep 36%N.
  Proof. apply T_op36. Qed.
  Lemma mode_37 : keep 37%N.
  Proof. apply T_op37. Qed.
  Lemma mode_38 : keep 38%N.
  Proof. eapply T_op38_of. intros g level strategy. apply MKEEP_of_runkeep.   exact (GzParamsKeepS.gzsetparams_m_runkeep_of (GzSysKeep.gz_runkeep_gz_zero_m StrError.strerror_m)            (GzSysKeep.gz_runkeep_gz_comp_m StrError.strerror_m) g level strategy). Qed.
  Lemma mode_39 : keep 39%N.
  Proof. apply T_op39_of. intros len g. apply MKEEP_of_runkeep.   exact (GzReadKeepS.gzread_m_runkeep_rd StrError.strerror_m GzReadM.GZ_RD_FUEL _ _ _ len g). Qed.
  Lemma mode_40 : keep 40%N.
  Proof. eapply T_op40_of. intros size nitems g. apply MKEEP_of_runkeep.   eapply GzRdOpsKeepS.gzfread_m_runkeep; rd_premises. Qed.
  Lemma mode_41 : keep 41%N.
  Proof. eapply T_op41_of. intros v g. destruct (v =? 0)%N; apply MKEEP_of_runkeep;     [eapply GzRdOpsKeepS.gzgetc_macro_m_runkeep| eapply GzRdOpsKeepS.gzgetc_m_runkeep]; rd_premises. Qed.
  Lemma mode_42 : keep 42%N.
  Proof. eapply T_op42_of. intros c g. apply MKEEP_of_runkeep.   eapply GzRdOpsKeepS.gzungetc_m_runkeep; rd_premises. Qed.
  Lemma mode_43 : keep 43%N.
  Proof. apply T_op43_of. intros len g. apply MKEEP_of_runkeep.   exact (GzGetsKeepS.gzgets_m_runkeep_rd StrError.strerror_m _ _ _ len g). Qed.
  Lemma mode_50 : keep 50%N.
  Proof. apply T_op50_of. intros g off whence. apply MKEEP_of_runkeep, GzSeekKeepS.gzseek_m_runkeep. Qed.
  Lemma mode_51 : keep 51%N.
  Proof. apply T_op51_of. intros g. apply MKEEP_of_runkeep, GzSeekKeepS.gzrewind_m_runkeep. Qed.
  Lemma mode_52 : keep 52%N.
  Proof. apply KG_T, KG_op52. Qed.
  Lemma mode_53 : keep 53%N.
  Proof. apply KG_T, KG_op53. Qed.
  Lemma mode_54 : keep 54%N.
  Proof. apply KG_T, KG_op54. Qed.
End Mode.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS SSpFrame GzRepsC LibRepP GzBufferLawsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
Open Scope Z_scope.

 
Abbreviation SD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS.
Abbreviation SI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS.
Abbreviation SG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS.
Abbreviation SF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS.
 
Abbreviation SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io.
 
Abbreviation ZS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS SCP).
Abbreviation KD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD.
Abbreviation KI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI.
Abbreviation KG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG.
 
Abbreviation DR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC.
Abbreviation IR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
Abbreviation RH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
Abbreviation WH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_whinvC.
 
Abbreviation SDEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def.
Abbreviation SINF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf.
Abbreviation TREP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep.
Abbreviation TFP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.tfp.
Abbreviation LIBP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP SDEF SINF TREP TFP).
Abbreviation HPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP.
 
Abbreviation RUNP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.runDP ZS KD KI KG SD SI SG SF).

 
Example asm_bind_SD : SD = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS := eq_refl.
Example asm_bind_SI : SI = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS := eq_refl.
Example asm_bind_SG : SG = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS := eq_refl.
Example asm_bind_SF : SF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS := eq_refl.
Example asm_bind_SCP : SCP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io := eq_refl.
Example asm_bind_ZS : ZS = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS
                             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io := eq_refl.
Example asm_bind_KD : KD = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD := eq_refl.
Example asm_bind_KI : KI = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI := eq_refl.
Example asm_bind_KG : KG = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG := eq_refl.
Example asm_bind_DR : DR = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC := eq_refl.
Example asm_bind_IR : IR = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC := eq_refl.
Example asm_bind_RH : RH = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC := eq_refl.
Example asm_bind_WH : WH = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_whinvC := eq_refl.
Example asm_bind_LIBP : LIBP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.tfp := eq_refl.
Example asm_bind_HPP : HPP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP := eq_refl.
 
Example asm_sc_io_cell : SCP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SSpFrame.S_SC_IO := eq_refl.
Example asm_sc_io_in_image :
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.img_lo <=? SCP) && (SCP + 32769 <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.img_hi)
  = true := eq_refl.

 
Lemma asm_hinv_want : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.GZ_HINV_WANT_lawS RH WH.
Proof.
  intros m m' L p g v Hs Hv Hm.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBufferLawsS.GZ_HINV_WANT_inst m m' L p g v Hs Hv Hm) as [HR HW].
  split; [| exact HW].
  intros (R & WQ0 & UI0 & WB0 & CP0). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
  split; [exact (HR R)|]. destruct g.
  split; [exact WQ0|]. split; [exact UI0|]. split; [exact WB0| exact CP0].
Qed.

 
Lemma asm_srep_inf_mono : forall m L HA HA' pv z st, SINF m L HA pv z st ->
  (forall a h, HA a = Some h -> HA' a = Some h) -> SINF m L HA' pv z st.
Proof.
  intros m L HA HA' pv z st H Hm. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok; [exact H|].
  intros k Hk. destruct (HA k) as [h|] eqn:E; [exact (Hm k h E) | congruence].
Qed.

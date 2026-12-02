(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS ArmStmtSU LibRepP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtRepLawsU ZtTfpSU LibRepNoWin13 LR_FILE_FD_lawSU A_hputLFSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SrepHaxU HdNewTU LibRepThemesSU_proof.
Open Scope Z_scope.

 
Abbreviation SD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS.
Abbreviation SI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS.
Abbreviation SG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS.
Abbreviation SF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS.
 
Abbreviation SDEF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def.
Abbreviation SINF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf.
Abbreviation TREP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep.
Abbreviation TFP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.tfp.
Abbreviation LIBU := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP SDEF SINF TREP TFP).
Abbreviation HPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.hpP.
 
Abbreviation SCU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_sc_io.
 
Abbreviation ZS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS SCU).
Abbreviation KD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD.
Abbreviation KI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI.
Abbreviation KG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG.
Abbreviation DR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
Abbreviation IR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
Abbreviation RH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
Abbreviation WH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC.
Abbreviation RUNU := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.runDP ZS KD KI KG SD SI SG SF).

 
Lemma asm_srep_inf_mono : forall m L HA HA' pv z st, SINF m L HA pv z st ->
    (forall a h, HA a = Some h -> HA' a = Some h) -> SINF m L HA' pv z st.
Proof.
  intros m L HA HA' pv z st H X. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_HA_ok m L HA HA' pv z st H).
  intros k NE. destruct (HA k) as [h|] eqn:E; [rewrite (X k h E); reflexivity | congruence].
Qed.

Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_map_ok
  | exact asm_srep_inf_mono
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_cells_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_begin_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtTfpSU.hfp_tfp_ok
  | exact (proj1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SrepHaxU.SREP_HAX_T_inst)
  | exact (proj2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SrepHaxU.SREP_HAX_T_inst) ].

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.

 
Lemma asm_frame : LR_FRAME_lawSU LIBU.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_frame_ok SDEF SINF TREP ltac:(repkit) ltac:(repkit) TFP
           ltac:(repkit) ltac:(repkit)).
Qed.
Lemma asm_frame_s : LR_FRAME_S_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_frame_s_ok; first [repkit | eassumption]. Qed.
Lemma asm_vm : LR_VM_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_vm_ok; first [repkit | eassumption]. Qed.
Lemma asm_statics : LR_STATICS_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_statics_ok; first [repkit | eassumption]. Qed.
Lemma asm_empty : LR_EMPTY_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_empty_ok; first [repkit | eassumption]. Qed.
Lemma asm_begin : LR_BEGIN_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_begin_ok; first [repkit | eassumption]. Qed.
Lemma asm_blks : LR_BLKS_lawSU LIBU.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_blks_ok; first [repkit | eassumption]. Qed.
Lemma asm_kinds : LR_KINDS_lawSU DR IR RH WH LIBU HPU.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_kinds_ok; first [repkit | eassumption]. Qed.
Lemma asm_clear : LR_CLEAR_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_clear_ok; first [repkit | eassumption]. Qed.
Lemma asm_fa_ready : LR_FA_READY_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_fa_ready_ok; first [repkit | eassumption]. Qed.
Lemma asm_bytes : LR_BYTES_lawSU LIBU.
Proof. hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_bytes_ok; first [repkit | eassumption]. Qed.
Lemma asm_hp_none : LR_HP_NONE_lawSU HPU.
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_none_ok. Qed.
Lemma asm_nowin13 {rc : runConstT} : LR_SER_NOWIN13_lawSU LIBU.
Proof.
  hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LibRepNoWin13.lr_ser_nowin13_Uc; first [repkit | eassumption].
Qed.



Lemma asm_words_apart {rc : runConstT} :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt LIBU.
Proof.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepThemesSU_proof.LR_WORDS_APART_ok; first [repkit | eassumption].
Qed.
Definition asm_file_fd {rc : runConstT} (gzs : Z) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A_hputLFSU.lr_file_fd_okSU SDEF SINF TREP TFP gzs
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_frame_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_frame_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_map_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_map_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_frame_ok
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_fp_ok.

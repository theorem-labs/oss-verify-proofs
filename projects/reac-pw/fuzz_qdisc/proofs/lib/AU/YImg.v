(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AU Require Import AWalkFw0 YB1q YF0m YF0x YFl0.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import Img.
Open Scope Z_scope.
Definition I_AU : aimg := {| ai_segs := tfibsegs; ai_rtA := tfibtbl_rtA; ai_img_lo := TFIB_IMG_LO; ai_img_end := TFIB_IMG_END;
ai_sym := fun s => match s with F_UnwindImpl => A_UnwindImpl | F_UnwindFast => 0x71038 | A_inited => 0x9e598 | A_tsdk => 0x9d120
| A_psz_ptr => 0x958e0 | A_psz => 0x12d360 | A_tp => TFIB_TP | A_tsd => TFIB_TSD end |}.
Lemma I_AU_ok : aimg_ok I_AU.
Proof.
split; [exact tfibtbl_rtA_ok | exact Hwx_tfa | exact seg_rom_none_off | exact tfib_find_segment_none_low
| exact tfib_find_segment_none_high | cbn; unfold TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg; lia
| intros []; cbn; unfold A_UnwindImpl, TFIB_TP, TFIB_TSD, TFIB_IMG_LO, TFIB_IMG_END; lia].
Qed.

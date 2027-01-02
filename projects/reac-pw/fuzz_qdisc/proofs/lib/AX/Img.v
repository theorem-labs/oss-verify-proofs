(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YP02 YK04 YG0f.
Open Scope Z_scope.
(* One record of a build's image: the parts of an image that a proof over the image record names. The proofs of
   AX/ take the record as a variable, so that one text holds for each build; A/AImg.v and AU/YImg.v give it. *)
Inductive asym := F_UnwindImpl | F_UnwindFast | A_inited | A_tsdk | A_psz_ptr | A_psz | A_tp | A_tsd.
Record aimg := mkAimg { ai_segs : list Segment; ai_rtA : ctable; ai_img_lo : Z; ai_img_end : Z; ai_sym : asym -> Z }.
Definition off_imgI (I : aimg) (a : Z) : Prop := (0 <= a < ai_img_lo I) \/ (ai_img_end I <= a < 2 ^ 64).
Definition img_coverI (I : aimg) (ly : alayout) : Prop :=
fst (ly_img ly) <= ai_img_lo I /\ ai_img_end I <= fst (ly_img ly) + snd (ly_img ly).
Record aimg_ok (I : aimg) : Prop := {
ai_tbl_ok : table_ok (ai_segs I) (ai_rtA I);
ai_nowrap : wx_segs_nowrap (ai_segs I);
ai_rom_off : forall a, off_imgI I a -> seg_rom (ai_segs I) (Z_to_bv 64 a) = None;
ai_find_lo : forall x, x < ai_img_lo I -> find_segment (ai_segs I) x 1 = None;
ai_find_hi : forall x, ai_img_end I <= x -> find_segment (ai_segs I) x 1 = None;
ai_rng : 4096 <= ai_img_lo I <= ai_img_end I /\ ai_img_end I <= kLowShadowBeg;
ai_sym_rng : forall s, ai_img_lo I <= ai_sym I s /\ ai_sym I s + 4096 <= ai_img_end I }.

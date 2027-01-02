(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamFieldAU StreamMessageAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition fields m pv z mp :=
  (forall fld, range fld (value fld z) /\ rw_cells psegsAUS m (pv+offset fld) [StreamFieldAU.cell_for fld (value fld z)]) /\
  rw_cells psegsAUS m (pv+48) [C8 (wz mp)].
Lemma rep_fields mok za zf m pv zs z : ZRepA.zsrepA mok za zf m pv zs z ->
  exists mp, mok (zs_msg z) mp /\ fields m pv z mp /\ 0<pv /\ pv mod 8=0.
Proof.
 intros (_ & _ & _ & _ & A & B & C & D & (mp & M & E) & _ & VA & VB & VD & VC & PV & AL & _).
 exists mp;split;[exact M|]. split;[split;[|exact E]|auto].
 intros [];split;assumption.
Qed.
Lemma word_mod p : wz (p mod 2^64)=wz p.
Proof. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus.
 change ((p mod 2^64) mod 2^64=p mod 2^64). apply Z.mod_mod;lia.
Qed.
Lemma from_deflate m L HA pv z ds : ZdRepA.srep_defA m L HA pv z ds ->
 exists mp, StreamMessageAU.message (zs_msg z) mp /\ fields m pv z mp /\ 0<pv /\ pv mod 8=0 /\ shz0 psegsAUS m pv 112.
Proof.
 intros (state & E & (zs & ptr & gh & R) & _).
 pose proof (proj1 R) as ZR. destruct (rep_fields _ _ _ _ _ _ _ ZR) as (mp & M & [F MC] & POS & AL).
 exists (mp mod 2^64). split;[apply StreamMessageAU.deflate,M|]. split;[split;[exact F|rewrite word_mod;exact MC]|].
 split;[exact POS|]. split;[exact AL|].
 unfold ZdRepA.srep_defA_at_hz in R. assert (SH:ZdRepA.dsk_shA m state zs ptr) by tauto.
 destruct SH as [SH _]. replace pv with (DSLayout.p_strm ptr) by tauto;exact SH.
Qed.
Lemma from_inflate m L HA pv z ist : ZiRepA.srep_infA m L HA pv z ist ->
 exists mp, StreamMessageAU.message (zs_msg z) mp /\ fields m pv z mp /\ 0<pv /\ pv mod 8=0 /\ shz0 psegsAUS m pv 112.
Proof.
 intros (state & E & zs & win & h & R).
 pose proof (proj1 R) as ZR. destruct (rep_fields _ _ _ _ _ _ _ ZR) as (mp & M & F & POS & AL).
 exists mp. split;[apply StreamMessageAU.inflate,M|]. split;[exact F|]. split;[exact POS|]. split;[exact AL|].
 unfold ZiRepA.srep_infA_at_hz in R. assert (SH:ZiRepA.isk_shA m state zs win pv) by tauto. exact (proj1 SH).
Qed.
Lemma keep_fields LB W m m' pv z mp : fields m pv z mp -> A_serKeptA.ser_keepA LB W m m' ->
 (forall x, pv<=x<pv+112 -> A_serKeptA.ser_keptA LB W x) -> fields m' pv z mp.
Proof.
 intros [F M] KEEP OBJ. split.
 - intros fld;destruct (F fld) as [B C];split;[exact B|].
   eapply A_serKeptA.ser_keep_cellsA;[exact C|exact KEEP|].
   destruct fld; intros x X;apply OBJ;cbn [offset StreamFieldAU.cell_for cells_size csize Nat.add] in X;lia.
 - eapply A_serKeptA.ser_keep_cellsA;[exact M|exact KEEP|].
   intros x X;apply OBJ;change (pv+48<=x<pv+48+8) in X;lia.
Qed.

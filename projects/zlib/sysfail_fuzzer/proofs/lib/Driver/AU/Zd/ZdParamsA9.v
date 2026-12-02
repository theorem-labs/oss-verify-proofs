(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateParams DeflateInvHash.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Lemma shape0A : forall X Y S p, DEQs X Y -> ZdRepA.dsizesA Y -> ZdRepA.dsk_invA Y S p -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.dshape0 X.
Proof.
  intros X Y S p DQ SZ IV.
  pose proof (proj1 DQ) as DR.
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & _) & _).
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & _ & Wsz & _ & Pl & Hl & _ & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & _ & Sl & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits Y <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits Y) by (apply Z.pow_le_mono_r; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.dshape0.
  repeat split; try lia.
Qed.
Definition HZ1A (ds : deflate_state) : Prop := ZdHzPswU.HZ1v ds.
Definition RDI_PSW17A : Prop := ZdHzPswU.RDI_PARAMS_SWITCH14.
Lemma hz1_deqA : forall X Y, DEQs X Y -> HZ1A X.
Proof. intros X Y (_ & HZ & _). exact (ZdHzPswU.hz1v_of_hz14 X Y HZ). Qed.
Lemma sw_look0A : forall X nl st,
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ds_level X = 0 -> ds_level X <> nl -> ds_lookahead X = 0.
Proof.
  intros X nl st CC L0 NE.
  refine (proj1 (proj2 (CC _))). apply orb_true_iff. right. apply negb_true_iff, Z.eqb_neq.
  rewrite L0 in NE |- *. change (DeflateParams.cfg_func 0) with 0. unfold DeflateParams.cfg_func.
  destruct (Z.eqb_spec nl 0) as [E|E]; [congruence|]. destruct (nl <=? 3); discriminate.
Qed.
Lemma srep_defA_tw : forall za zf hdr (m : mem) (L : N -> option ablk3) HA pv zz X Y S p gh, DEQs X Y ->
  ZdRepA.dsk_ranges4A X /\ ZdRepA.dsk_legalA X /\ ZdRepA.dsk_symA X -> ZdRdiDefU.dsk_rdi X zz ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv zz Y S p gh -> ZdRepA.srep_defA_hz za zf hdr m L HA pv zz X.
Proof.
  intros za zf hdr m L HA pv zz X Y S p gh DQ (R1 & R2 & R3) RD SAt. exists Y. split; [exact DQ|].
  split; [exists S, p, gh; exact SAt|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3 | exact RD].
Qed.
Lemma srep_defA_sw : forall (RDI_PSW : RDI_PSW17A) za zf hdr (m : mem) (L : N -> option ablk3) HA pv zz X Y S p gh nl st,
  DEQs X Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.dshape0 X -> ZdRepA.dsk_ranges4A X /\ ZdRepA.dsk_legalA X /\ ZdRepA.dsk_symA X ->
  0 <= nl <= 9 -> 0 <= st <= 4 -> ZdRdiDefU.dsk_rdi X zz ->
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv zz (DeflateParams.deflateParams_switch Y nl st) S p gh ->
  ZdRepA.srep_defA_hz za zf hdr m L HA pv zz (DeflateParams.deflateParams_switch X nl st).
Proof.
  intros RDI_PSW za zf hdr m L HA pv zz X Y S p gh nl st DQ SH R NLR STR RD CC SAt.
  exact (srep_defA_tw za zf hdr m L HA pv zz _ _ S p gh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeqParamsU.switch_deqs X Y nl st DQ SH (sw_look0A X nl st CC))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.sw_R X nl st R NLR STR)
           (RDI_PSW X zz nl st R RD (hz1_deqA X Y DQ) NLR ltac:(unfold Z_FIXED; lia) CC) SAt).
Qed.

(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: memset's call-site lemma for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, modelled on Reusable/YL0o.v (src0_memcpy_from_abs), over Mset0.src0_memset (cgif_file's YN3c.v, ported). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0_memset := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.src0_memset native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).



(* memset(dst, c, pl) at a call site inside a symbolic run: [dst, dst + pl) lies inside one live heap block q whose
   base is the atom nq (so dst may be a symbolic address in that block); any 0 <= pl.  Afterwards the bytes
   [dst, dst + pl) are c mod 256, every other address is unchanged, the allocator model still holds, and the symbolic
   state is the caller's with memset's clobbered registers (a1..a5, a6) havocked. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YM06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP05 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN3b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0c YL0a YL00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Definition memset_clob : list reg := [11; 12; 13; 14; 15; 16]%bv.
Definition memset_post (ss : sstate) (ra : Z) (k : nat) : sstate :=
mkSS ra (sr_sets (ss_regs ss) (junk_upd k memset_clob)) (ss_mem ss) None (ss_facts ss).
Definition memset_check0 (ss : sstate) (ra : Z) (k : nat) : bool :=
(ss_pc ss =? src0_A_memset) &&
match ss_resv ss with None => true | Some _ => false end &&
sv_eqb (sr_get (ss_regs ss) 1) (SLit ra) && bv_eqb (v_jalr (Z_to_bv 64 ra) 0) (Z_to_bv 64 ra) &&
ss_atoms_lt k ss && sep_check src0_msyms (ss_facts ss) (ss_mem ss).
Section d.
Variable API : AllocAPI src0_msyms.
Let MR := aa_MR API.
Hypothesis AX : AllocExtra src0_msyms MR.
Let LAWS := aa_laws API.
Theorem src0_memset_site : forall E ss ms md L A q qsz (dst pl : Z) (cw : word) nq k ra T,
st_ok src0segs E ss ms ->
stack_anchored E (ss_facts ss) ->
memset_check0 ss ra k = true ->
MR L A (ms_mem ms) md ->
In (q, qsz) (user_blocks A) -> 0 < qsz -> bv_unsigned (ew E nq) = ptr_addr L q ->
getr (ms_regs ms) 10%bv = Z_to_bv 64 dst -> ptr_addr L q <= dst -> dst + pl <= ptr_addr L q + qsz ->
getr (ms_regs ms) 11%bv = cw ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 pl -> 0 <= pl ->
(forall ms',
st_ok src0segs (havoc E k (map (getr (ms_regs ms')) memset_clob)) (memset_post ss ra k) ms' ->
MR L A (ms_mem ms') md ->
(forall a, 0 <= a < 2 ^ 64 -> ~ (dst <= a < dst + pl) ->
ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)) ->
(forall i, 0 <= i < pl -> mbyte src0segs (ms_mem ms') (dst + i) = Some (Z_to_bv 8 (bv_unsigned cw mod 256))) ->
realizes src0segs (mkCfg ms' md) T) ->
realizes src0segs (mkCfg ms md) T.
Proof.
intros E ss ms md L A q qsz dst pl cw nq k ra T HS HSA Hck HMR Hq Hqsz Enq Ha0 Hd1 Hd2 Ha1 Ha2 Hpl HK.
unfold memset_check0 in Hck.
apply andb_prop in Hck as [Hck Hsep]. apply andb_prop in Hck as [Hck Hat].
apply andb_prop in Hck as [Hck Hjr]. apply andb_prop in Hck as [Hck Hra]. apply andb_prop in Hck as [Hpc Hrv].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Hra. apply bv_eqb_eq in Hjr.
destruct (ss_resv ss) eqn:Hrv'; [discriminate|].
destruct (mr_model _ _ LAWS _ _ _ _ HMR) as (Hh & Hlz & Hmat).
pose proof (st_ok_mkst src0segs E ss ms HS Hrv') as Hshape.
pose proof (mr_blocks _ _ LAWS L A (ms_mem ms) md q qsz) as HBq.
assert (Hac : alloc_ceiling < 2 ^ 63) by (pose proof YM05.alloc_ceiling_val; lia).
destruct (HBq 0 HMR Hq ltac:(lia)) as (_ & Hqlo & Hqhi & _).
rewrite Hshape in HS |- *. rewrite Hpc in HS |- *. cbn [ms_regs ms_mem mkst] in *.
set (cb := Z_to_bv 8 (bv_unsigned cw mod 256)).
set (bs := repeat cb (Z.to_nat pl)).
assert (Hlen : length bs = Z.to_nat pl) by apply repeat_length.
assert (HlenZ : Z.of_nat (length bs) = pl) by lia.
assert (Ud : bv_unsigned (Z_to_bv 64 dst) = dst).
{ rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64). apply Z.mod_small. lia. }
assert (Upl : bv_unsigned (Z_to_bv 64 pl) = Z.of_nat (Z.to_nat pl)).
{ rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64). rewrite Z.mod_small by lia. lia. }
assert (Hdst : store_ok src0segs (ms_mem ms) (Z_to_bv 64 dst) (Z.to_nat pl) = true).
{ apply store_ok_of_all; rewrite Ud; [lia|].
intros x Hx. pose proof (u64_range x).
destruct (HBq (bv_unsigned x - ptr_addr L q) HMR Hq ltac:(lia)) as ([b Hb] & _).
unfold wview. replace (Z_to_bv 64 (ptr_addr L q + (bv_unsigned x - ptr_addr L q))) with x in Hb
by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); rewrite Z.mod_small by lia; lia).
rewrite Hb. discriminate. }
destruct (src0_memset (Z_to_bv 64 dst) cw (Z_to_bv 64 pl) (Z.to_nat pl) (ms_mem ms) (seg_rom src0segs) (ms_regs ms)
Ha0 Ha1 Ha2 Upl Hdst ltac:(rewrite Ud; lia)) as (regs' & Hms & Hd' & Hfr).
fold cb in Hms. fold bs in Hms.
apply (rz_msteps src0segs _ _ md T Hh Hlz Hms).
assert (Hout : forall a, 0 <= a < 2 ^ 64 -> ~ (dst <= a < dst + pl) ->
wbytes (ms_mem ms) (Z_to_bv 64 dst) bs (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)).
{ intros a Ha Hna. destruct (Z_lt_dec a dst) as [Hlt|Hge].
- apply wbytes_below; rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); rewrite !Z.mod_small by lia; lia.
- apply (wbytes_above bs (ms_mem ms) (Z_to_bv 64 dst) (Z_to_bv 64 a)).
rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); rewrite !Z.mod_small by lia; lia. }
apply HK.
+
replace (v_jalr (getr (ms_regs ms) 1%bv) 0) with (Z_to_bv 64 ra).
2:{ destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & _). rewrite (Hregs 1%bv), Hra. cbn [sv_denot ms_regs]. symmetry. exact Hjr. }
unfold memset_post. change (junk_upd k memset_clob) with ([] ++ junk_upd k memset_clob).
eapply (st_ok_splice_havoc src0segs k E ss (ms_regs ms) regs' _ ra (ms_mem ms) _ (ss_mem ss) [] memset_clob HS Hat).
* vm_compute. reflexivity.
* vm_compute. reflexivity.
* reflexivity.
* unfold ss_atoms_lt in Hat. apply andb_prop in Hat as [Hat _]. apply andb_prop in Hat as [Hat _]. apply andb_prop in Hat as [_ Hm]. exact Hm.
* cbn [map fst app]. intros r Hr. apply Hfr; intros ->; cbn in Hr; discriminate.
* constructor.
* destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & HM & HG). cbn [ms_mem] in HM.
apply (mem_ok_wbytes_outside src0segs E (ms_mem ms) (ss_mem ss) dst bs HM ltac:(lia) ltac:(lia)).
intros b lo hi wlo whi x Hsk Hx Hin.
assert (Hp0 : 0 < pl) by lia.
unfold skeleton in Hsk. apply in_map_iff in Hsk as (r & Hr & Hinr). unfold skel in Hr. injection Hr as <- <- <- <- <-.
pose proof (sep_check_disjoint src0_msyms MR LAWS AX E (ms_mem ms) (ss_facts ss) L A md q qsz (ss_mem ss)
(YP09.mkRegion (Some nq) (dst - ptr_addr L q) (dst - ptr_addr L q + pl) 0 0 []) nq HG HSA HMR Hq eq_refl ltac:(cbn; lia)
ltac:(cbn [YP09.r_lo]; lia) ltac:(cbn [YP09.r_hi]; lia) ltac:((first [lazymatch goal with |- _ <> @nil _ => discriminate end | vm_compute; discriminate])) Hsep r Hinr) as Hd.
unfold extent_disjoint in Hd. cbn [YP09.r_base YP09.r_lo YP09.r_hi base_val] in Hd. rewrite Enq in Hd. lia.
+
cbn [ms_mem ms_regs mkst].
eapply (mr_frame _ _ LAWS L A (ms_mem ms) _ md md HMR).
* intros a Ho. pose proof (mr_owned_low _ _ LAWS _ _ _ _ a HMR Ho) as Hlo. unfold mbyte. rewrite Hout; [reflexivity | lia |].
intros Hin. apply (proj2 (proj2 (proj2 (HBq (a - ptr_addr L q) HMR Hq ltac:(lia))))). replace (ptr_addr L q + (a - ptr_addr L q)) with a by lia. exact Ho.
* intros a Ho [b Hb].
pose proof (mr_owned_low _ _ LAWS _ _ _ _ a HMR Ho) as Hlo. exists b. rewrite Hout; [exact Hb | lia |].
intros Hin. apply (proj2 (proj2 (proj2 (HBq (a - ptr_addr L q) HMR Hq ltac:(lia))))). replace (ptr_addr L q + (a - ptr_addr L q)) with a by lia. exact Ho.
* intros p n i Hp Hi. destruct (mr_blocks _ _ LAWS L A (ms_mem ms) md p n i HMR Hp Hi) as ([b Hb] & Hplo & Hphi & _).
destruct (Z_le_dec dst (ptr_addr L p + i)) as [H1|H1]; [destruct (Z_lt_dec (ptr_addr L p + i) (dst + pl)) as [H2|H2]|].
-- eexists. apply (wbytes_inside' bs (ms_mem ms) (Z_to_bv 64 dst) (Z_to_bv 64 (ptr_addr L p + i)));
rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); rewrite !Z.mod_small by lia; lia.
-- exists b. rewrite Hout by lia. exact Hb.
-- exists b. rewrite Hout by lia. exact Hb.
* reflexivity.
* exact Hh.
* exact Hlz.
* exact Hmat. * reflexivity.
+ cbn [ms_mem mkst]. exact Hout.
+ cbn [ms_mem mkst]. intros i Hi. unfold mbyte.
rewrite (wbytes_inside' bs (ms_mem ms) (Z_to_bv 64 dst) (Z_to_bv 64 (dst + i)));
rewrite ?Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); rewrite ?Z.mod_small by lia; try lia.
unfold bs. rewrite (nth_indep _ _ cb) by (rewrite repeat_length; lia). rewrite nth_repeat. reflexivity.
Qed.
End d.
End c.
Print Assumptions src0_memset.
Print Assumptions src0_memset_site.

End NativeWorldImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YM06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP05 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN3b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07 YL01 YL0c YL0a YL00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
Import ListNotations.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

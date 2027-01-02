(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN07.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YN07.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YN07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YN07.v: its chunk_ok_val, renamed chunk_ok_val0 and restated at the environment E0. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation U_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.U_off0 native_image_ctx) (only parsing).
Local Notation Z_to_bv8_mod := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.Z_to_bv8_mod native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation chunk_ok_cdata := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.chunk_ok_cdata native_image_ctx) (only parsing).
Local Notation chunk_ok_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_val native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation nat_to_reg_ridx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg_ridx native_image_ctx) (only parsing).
Local Notation nth_regs_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nth_regs_init native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.region_ok_intro native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* posix_memalign after aligned_alloc returns: with a block p it stores p at res and returns 0; with 0 it returns
   errno, memory untouched. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0i YO0f YK1a YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a YN1d YN0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull PmPre.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition PM_END1 : Z := (PM_ENTRY + 72).   (* ret after storing the block *)
Definition PM_END0 : Z := (PM_ENTRY + 96).   (* ret after reading errno *)
Definition aRAp := 64%nat. Definition aS0p := 65%nat.
Definition frame16 : YP09.region := YP09.mkRegion (Some 2%nat) 0 16 0 0 [mkChunk 0 (CVal 8 (SOff aS0p 0)); mkChunk 8 (CVal 8 (SOff aRAp 0))].
Definition resreg : YP09.region := YP09.mkRegion (Some 8%nat) 0 8 0 8 [].
Definition resreg' : YP09.region := YP09.mkRegion (Some 8%nat) 0 8 0 8 [mkChunk 0 (CVal 8 (SOff 10 0))].
Definition errreg : YP09.region := YP09.mkRegion None ERRNO (ERRNO + 4) 0 0 [mkChunk ERRNO (CData 0 0 4)].
Definition sp_fact : nat * afact := (2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4).
Definition ss_pm1 : sstate := mkSS PM_RET regs_init [frame16; resreg] None
  (mkFacts [sp_fact; (10%nat, mkAF 4096 (2 ^ 63 - 1) 0)] [] []).
Definition regs_pm0 : list sv := sr_set (sr_set regs_init 10 (SLit 0)) 4 (SLit TP).
Definition ss_pm0 : sstate := mkSS PM_RET regs_pm0 [frame16; errreg] None (mkFacts [sp_fact] [] []).
Definition run_pm1 := sym_run_toB src0segs src0tbl 200 PM_END1 ss_pm1.
Definition run_pm0 := sym_run_toB src0segs src0tbl 200 PM_END0 ss_pm0.
Definition rest_no4 : list nat := [3; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Definition final_pmr (pc : Z) (ss : sstate) : bool :=
  (ss_pc ss =? pc) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SOff aRAp 0) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 16) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff aS0p 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff 9 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) rest_no4.
Lemma run_pm1_ok : snd run_pm1 = RS_running /\ final_pmr PM_END1 (fst run_pm1) = true /\
  sv_eqb (sr_get (ss_regs (fst run_pm1)) 10) (SLit 0) = true /\ sv_eqb (sr_get (ss_regs (fst run_pm1)) 4) (SOff 4 0) = true /\
  ss_mem (fst run_pm1) = [frame16; resreg'].
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma run_pm0_ok : snd run_pm0 = RS_running /\ final_pmr PM_END0 (fst run_pm0) = true /\
  sv_eqb (sr_get (ss_regs (fst run_pm0)) 4) (SLit TP) = true /\ ss_mem (fst run_pm0) = [frame16; errreg].
Proof. vm_compute. repeat split; reflexivity. Qed.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma errno_present : forall m i, 0 <= i < 4 -> exists b, mbyte src0segs m (ERRNO + i) = Some b.
Proof.
intros m i Hi. unfold mbyte. destruct (m (Z_to_bv 64 (ERRNO + i))) as [b|]; [eauto|].
assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
destruct E as [-> | [-> | [-> | ->]]]; eexists; vm_compute; reflexivity.
Qed.
Lemma fetch_end1 : fetch_word src0segs (Z_to_bv 64 PM_END1) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma fetch_end0 : fetch_word src0segs (Z_to_bv 64 PM_END0) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (s0v rav : Z).
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hvals : 0 <= s0v < 2 ^ 64 /\ 0 <= rav < 2 ^ 64.
Hypothesis Hb0 : bytes_are mem (spZ regs) 8 s0v.
Hypothesis Hb8 : bytes_are mem (spZ regs + 8) 8 rav.
Hypothesis Hret : Hoare.ret_ok (Z_to_bv 64 rav).
Definition xq (i : nat) : Z :=
  if Nat.eqb i aRAp then rav else if Nat.eqb i aS0p then s0v else bv_unsigned (getr regs (nat_to_reg i)).
Lemma xq_range : forall i, 0 <= xq i < 2 ^ 64.
Proof. intros i. unfold xq. destruct (Nat.eqb i aRAp); [lia|]. destruct (Nat.eqb i aS0p); [lia|]. apply bv_unsigned_in_range. Qed.
Lemma regq i : (i < 32)%nat -> Z_to_bv 64 (xq i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xq.
assert (Nat.eqb i aRAp = false) as -> by (apply Nat.eqb_neq; unfold aRAp; lia).
assert (Nat.eqb i aS0p = false) as -> by (apply Nat.eqb_neq; unfold aS0p; lia). apply Z_to_bv_bv_unsigned.
Qed.
Lemma bytes_val : forall m a v (x : sv) (E : env), bv_unsigned (sv_denot E x) = v ->
  chunk_ok src0segs E m a (mkChunk 0 (CVal 8 x)) -> bytes_are m a 8 v.
Proof.
intros m a v x E Hv C k Hk. destruct (C (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
injection Hb1 as <-. rewrite Z.add_0_r in Hb2. rewrite Hb2. unfold byte_of_word, le_byte. rewrite Hv, Z_to_bv8_mod.
assert (Hr : 0 <= v < 2 ^ 64) by (rewrite <- Hv; apply bv_unsigned_in_range).
change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite (Z.mod_small v) by exact Hr. reflexivity.
Qed.
(* ---- the block case ---- *)
Section s.
Hypothesis H10 : 4096 <= bv_unsigned (getr regs 10) < 2 ^ 63.
Hypothesis Hres : spZ regs + 16 <= bv_unsigned (getr regs 8) /\ bv_unsigned (getr regs 8) + 8 <= 2 ^ 64.
Hypothesis Hwr : forall i, 0 <= i < 8 -> writable_at src0segs mem (bv_unsigned (getr regs 8) + i).
Let E1 : env := EV xq.
Lemma den1 i z : 0 <= xq i + z < 2 ^ 64 -> sv_denot E1 (SOff i z) = Z_to_bv 64 (xq i + z).
Proof. intros H. cbn [sv_denot]. unfold E1. rewrite (ew_EV xq xq_range). reflexivity. Qed.
Lemma pm1_st_ok : st_ok src0segs E1 ss_pm1 (mkst regs (Z_to_bv 64 PM_RET) mem (seg_rom src0segs)).
Proof.
assert (Hsp2 : xq 2 = spZ regs) by reflexivity. assert (Hr8 : xq 8 = bv_unsigned (getr regs 8)) by reflexivity.
assert (HB : base_val E1 (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold E1; rewrite (ew_EV xq xq_range); exact Hsp2).
assert (HR : base_val E1 (Some 8%nat) = bv_unsigned (getr regs 8)) by (cbn [base_val]; unfold E1; rewrite (ew_EV xq xq_range); exact Hr8).
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_pm1 resv_denot].
repeat (split; [reflexivity|]). split.
- apply regs_ok_init. intros i Hi. apply regq. lia.
- split.
  + split; [reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      -- apply region_ok_intro; cbn [frame16 r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
         ++ lia. ++ lia. ++ intros o Ho; lia.
         ++ repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xq xq_range) | | ]);
            first [ unfold xq; cbn; lia | rewrite ?Z.add_0_r; assumption ].
      -- apply region_ok_intro; cbn [resreg r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HR.
         ++ lia. ++ lia. ++ intros o Ho. apply Hwr. lia.
         ++ apply Forall_nil.
    * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
      cbn [frame16 resreg r_base r_lo r_hi]. rewrite HB, HR. repeat split; lia.
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms sp_fact]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    rewrite !(ew_EV xq xq_range). rewrite Hsp2. change (xq 10) with (bv_unsigned (getr regs 10)).
    change (2 ^ 4) with 16. change (2 ^ 0) with 1. rewrite Z.mod_1_r. repeat split; lia.
Qed.
Theorem pm1_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 PM_RET) mem (seg_rom src0segs)) md)
    (fun c => exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
       (forall x : word, ~ (bv_unsigned (getr regs 8) <= bv_unsigned x < bv_unsigned (getr regs 8) + 8) -> mem' x = mem x) /\
       (forall a, bv_unsigned (getr regs 8) <= a < bv_unsigned (getr regs 8) + 8 -> writable_at src0segs mem' a) /\
       bytes_are mem' (bv_unsigned (getr regs 8)) 8 (bv_unsigned (getr regs 10)) /\
       getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 16) /\ getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = getr regs 9 /\
       (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i))).
Proof.
intros Hh Hl.
assert (Hsp2 : xq 2 = spZ regs) by reflexivity. assert (Hr8 : xq 8 = bv_unsigned (getr regs 8)) by reflexivity.
assert (HR : base_val E1 (Some 8%nat) = bv_unsigned (getr regs 8)) by (cbn [base_val]; unfold E1; rewrite (ew_EV xq xq_range); exact Hr8).
destruct run_pm1_ok as (Hst & Hfin & R10 & R4 & Hmem).
destruct run_pm1 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, R10, R4, Hmem. subst st.
unfold run_pm1 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 PM_END1 E1 _ _ _ _ pm1_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_pmr in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
apply sv_eqb_eq in R10. apply sv_eqb_eq in R4.
pose proof HSf as HSf'. rewrite (st_ok_mkst E1 ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs E1 ssf msf 1 HSf) as G1. rewrite R1, den1 in G1 by (unfold xq; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_end1 | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xq aRAp + 0) with rav by (unfold xq; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? _ Hok2]; subst. inversion Hok2 as [|? ? Hr' _]; subst.
destruct Hr' as (_ & _ & Hw1 & Hc1). cbn [resreg' r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HR in Hw1, Hc1.
inversion Hc1 as [|? ? C0 _]; subst.
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_pm1 In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [frame16 resreg r_base r_wlo r_whi] in Hxr; rewrite ?HR in Hxr; lia. }
split; [intros a Ha; replace a with (bv_unsigned (getr regs 8) + (a - bv_unsigned (getr regs 8))) by lia; apply Hw1; lia|].
split.
{ apply (bytes_val _ _ _ (SOff 10 0) E1); [| exact C0]. rewrite den1 by (pose proof (xq_range 10); lia). rewrite Z.add_0_r, u64_lit by apply xq_range. reflexivity. }
split; [rewrite (st_ok_reg src0segs E1 ssf msf 10 HSf'), R10; reflexivity|].
split; [rewrite (st_ok_reg src0segs E1 ssf msf 2 HSf'), R2, den1 by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite (st_ok_reg src0segs E1 ssf msf 8 HSf'), R8, den1 by (unfold xq; cbn; lia); unfold xq; cbn; rewrite Z.add_0_r; reflexivity|].
split; [rewrite (st_ok_reg src0segs E1 ssf msf 9 HSf'), R9, den1 by (pose proof (xq_range 9); lia); rewrite Z.add_0_r; apply (regq 9); lia|].
intros i Hi. destruct (Nat.eq_dec i 4) as [-> | Hn4].
- change (nat_to_reg 4) with (4%bv : bv 5). rewrite (st_ok_reg src0segs E1 ssf msf 4 HSf'), R4, den1 by (pose proof (xq_range 4); lia).
  rewrite Z.add_0_r. apply (regq 4). lia.
- assert (Hi' : In i rest_no4) by (unfold callee_rest in Hi; unfold rest_no4; cbn in Hi |- *; intuition).
  rewrite forallb_forall in RC. pose proof (RC i Hi') as Ri. apply sv_eqb_eq in Ri.
  rewrite (st_ok_reg src0segs E1 ssf msf _ HSf'), Ri, den1 by (pose proof (xq_range i); lia). rewrite Z.add_0_r.
  apply regq. unfold rest_no4 in Hi'. cbn in Hi'. lia.
Qed.
End s.
(* ---- the 0 case ---- *)
Section z.
Hypothesis H10 : getr regs 10 = Z_to_bv 64 0.
Hypothesis H4 : getr regs 4 = Z_to_bv 64 TP.
Definition ebytes : list byte :=
  map (fun i => match mbyte src0segs mem (ERRNO + Z.of_nat i) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 4).
Definition E0 : env := mkEnv (fun n => Z_to_bv 64 (xq n)) (fun d => match d with 0%nat => ebytes | _ => [] end).
Lemma ew0 n : bv_unsigned (ew E0 n) = xq n.
Proof. cbn. apply u64_lit. apply xq_range. Qed.
Lemma den0 i z : 0 <= xq i + z < 2 ^ 64 -> sv_denot E0 (SOff i z) = Z_to_bv 64 (xq i + z).
Proof. intros H. cbn [sv_denot]. rewrite ew0. reflexivity. Qed.
Lemma chunk_ok_val0 m base off (w : N) (e : sv) v :
  bv_unsigned (sv_denot E0 e) = v -> 0 <= v < 2 ^ (8 * Z.of_N w) ->
  bytes_are m (base + off) (N.to_nat w) v -> chunk_ok src0segs E0 m base (mkChunk off (CVal w e)).
Proof.
intros Hv Hr Hb i Hi. cbn [c_off c_val c_len cv_len] in *.
exists (byte_of_word (sv_denot E0 e) i). split; [reflexivity|].
specialize (Hb (Z.to_nat i) ltac:(lia)). rewrite Z2Nat.id in Hb by lia. rewrite Hb. f_equal.
unfold byte_of_word, le_byte. rewrite Hv. rewrite Z_to_bv8_mod. f_equal.
rewrite Z2Nat.id by lia. rewrite N_nat_Z. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma pm0_st_ok : st_ok src0segs E0 ss_pm0 (mkst regs (Z_to_bv 64 PM_RET) mem (seg_rom src0segs)).
Proof.
assert (Hsp2 : xq 2 = spZ regs) by reflexivity.
assert (HB : base_val E0 (Some 2%nat) = spZ regs) by (cbn [base_val]; rewrite ew0; exact Hsp2).
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_pm0 resv_denot].
repeat (split; [reflexivity|]). split.
- unfold regs_pm0. intros r.
  destruct (decide (r = 4%bv)) as [->|Hn4]; [rewrite sr_get_set_same by reflexivity; rewrite H4; reflexivity|].
  rewrite sr_get_set_other by exact Hn4.
  destruct (decide (r = 10%bv)) as [->|Hn10]; [rewrite sr_get_set_same by reflexivity; rewrite H10; reflexivity|].
  rewrite sr_get_set_other by exact Hn10.
  unfold sr_get. pose proof (u5_range r) as Hr. destruct (bv_eqb r 0) eqn:Eq.
  + unfold getr. rewrite Eq. reflexivity.
  + assert (Hr0 : bv_unsigned r <> 0).
    { intros Z0. assert (r = 0%bv) as -> by (apply bv_eq; exact Z0). rewrite bv_eqb_refl in Eq. discriminate. }
    unfold ridx. rewrite nth_regs_init by lia. rewrite den0 by (pose proof (xq_range (Z.to_nat (bv_unsigned r))); lia).
    rewrite Z.add_0_r, regq by lia. rewrite nat_to_reg_ridx. reflexivity.
- split.
  + split; [reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      -- apply region_ok_intro; cbn [frame16 r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
         ++ lia. ++ lia. ++ intros o Ho; lia.
         ++ repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val0; [rewrite den0 by (unfold xq; cbn; lia); rewrite Z.add_0_r; apply u64_lit; apply xq_range | | ]);
            first [ unfold xq; cbn; lia | unfold xq; cbn; rewrite ?Z.add_0_r; assumption ].
      -- apply region_ok_intro; cbn [errreg r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; unfold ERRNO, TP, src0_tp.
         ++ lia. ++ lia. ++ intros o Ho; lia.
         ++ apply Forall_cons; [|apply Forall_nil]. apply chunk_ok_cdata.
            ** cbn [ed E0]. unfold ebytes. rewrite length_map, length_seq. reflexivity.
            ** cbn [ed E0]. unfold ebytes. rewrite length_map, length_seq. intros k Hk.
               rewrite nth_error_map, nth_error_seq. assert (Hk' : (k <? 4)%nat = true) by (apply Nat.ltb_lt; exact Hk). rewrite Hk'. cbn [option_map].
               destruct (errno_present mem (Z.of_nat k) ltac:(lia)) as (b & Hb).
               match goal with |- mbyte _ _ ?a = Some (match mbyte _ _ ?a' with _ => _ end) =>
                 replace a with (ERRNO + Z.of_nat k) by (unfold ERRNO, TP, src0_tp; lia);
                 replace a' with (ERRNO + Z.of_nat k) by (unfold ERRNO, TP, src0_tp; lia) end.
               rewrite Hb. reflexivity.
    * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
      cbn [frame16 errreg r_base r_lo r_hi]. rewrite HB. cbn [base_val]. unfold ERRNO, TP, src0_tp. repeat split; lia.
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms sp_fact]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    rewrite ew0. rewrite Hsp2. change (2 ^ 4) with 16. repeat split; lia.
Qed.
Theorem pm0_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 PM_RET) mem (seg_rom src0segs)) md)
    (fun c => exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
       (forall x, mem' x = mem x) /\
       getr regs' 2 = Z_to_bv 64 (spZ regs + 16) /\ getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = getr regs 9 /\
       (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i))).
Proof.
intros Hh Hl.
assert (Hsp2 : xq 2 = spZ regs) by reflexivity.
destruct run_pm0_ok as (Hst & Hfin & R4 & Hmem).
destruct run_pm0 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, R4, Hmem. subst st.
unfold run_pm0 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 PM_END0 E0 _ _ _ _ pm0_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_pmr in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
apply sv_eqb_eq in R4.
pose proof HSf as HSf'. rewrite (st_ok_mkst E0 ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs E0 ssf msf 1 HSf) as G1. rewrite R1, den0 in G1 by (unfold xq; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_end0 | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xq aRAp + 0) with rav by (unfold xq; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split.
{ intros x. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_pm0 In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [frame16 errreg r_wlo r_whi] in Hxr; lia. }
split; [rewrite (st_ok_reg src0segs E0 ssf msf 2 HSf'), R2, den0 by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite (st_ok_reg src0segs E0 ssf msf 8 HSf'), R8, den0 by (unfold xq; cbn; lia); unfold xq; cbn; rewrite Z.add_0_r; reflexivity|].
split; [rewrite (st_ok_reg src0segs E0 ssf msf 9 HSf'), R9, den0 by (pose proof (xq_range 9); lia); rewrite Z.add_0_r; apply (regq 9); lia|].
intros i Hi. destruct (Nat.eq_dec i 4) as [-> | Hn4].
- change (nat_to_reg 4) with (4%bv : bv 5). rewrite (st_ok_reg src0segs E0 ssf msf 4 HSf'), R4, H4. reflexivity.
- assert (Hi' : In i rest_no4) by (unfold callee_rest in Hi; unfold rest_no4; cbn in Hi |- *; intuition).
  rewrite forallb_forall in RC. pose proof (RC i Hi') as Ri. apply sv_eqb_eq in Ri.
  rewrite (st_ok_reg src0segs E0 ssf msf _ HSf'), Ri, den0 by (pose proof (xq_range i); lia). rewrite Z.add_0_r.
  apply regq. unfold rest_no4 in Hi'. cbn in Hi'. lia.
Qed.
End z.
End d.
Print Assumptions pm1_SR.
Print Assumptions pm0_SR.

End NativeWorldImage.

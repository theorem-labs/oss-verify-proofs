From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation U_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.U_off0 native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation chunk_ok_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_val native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation fetch_end := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.fetch_end native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* aligned_alloc(16, n) when malloc returned 0: it returns 0 to its caller, memory untouched. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a YN1d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition regs_null : list sv := SLit 0 :: map (fun i => if Nat.eqb i 10 then SLit 0 else SOff i 0) (seq 1 31).
Definition null_facts : facts := mkFacts [(2%nat, mkAF (CEIL_MIN + 8192) (2^63 - 1) 4)] [] [].
Definition ss_null : sstate := mkSS AL_RET regs_null [reg_frame] None null_facts.
Definition run_null := sym_run_toB src0segs src0tbl 200 AL_END ss_null.
Definition final_null (ss : sstate) : bool :=
  (ss_pc ss =? AL_END) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SOff aRA0 0) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 32) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff aS00 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff aS10 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SLit 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) callee_rest.
Lemma run_null_ok : snd run_null = RS_running /\ final_null (fst run_null) = true.
Proof. vm_compute. split; reflexivity. Qed.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (s1v s0v rav : Z).
Hypothesis H10 : getr regs 10 = Z_to_bv 64 0.
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hvals : 0 <= s1v < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= rav < 2 ^ 64.
Hypothesis Hb8 : bytes_are mem (spZ regs + 8) 8 s1v.
Hypothesis Hb16 : bytes_are mem (spZ regs + 16) 8 s0v.
Hypothesis Hb24 : bytes_are mem (spZ regs + 24) 8 rav.
Hypothesis Hret : Hoare.ret_ok (Z_to_bv 64 rav).
Definition xn (i : nat) : Z :=
  if Nat.eqb i aRA0 then rav else if Nat.eqb i aS00 then s0v else if Nat.eqb i aS10 then s1v
  else if (i <? 32)%nat then bv_unsigned (getr regs (nat_to_reg i)) else 0.
Definition En : env := EV xn.
Lemma xn_range : forall i, 0 <= xn i < 2 ^ 64.
Proof.
intros i. unfold xn. destruct (Nat.eqb i aRA0); [lia|]. destruct (Nat.eqb i aS00); [lia|]. destruct (Nat.eqb i aS10); [lia|].
destruct (i <? 32)%nat; [apply bv_unsigned_in_range | lia].
Qed.
Lemma denn i z : 0 <= xn i + z < 2 ^ 64 -> sv_denot En (SOff i z) = Z_to_bv 64 (xn i + z).
Proof. intros H. cbn [sv_denot]. unfold En. rewrite (ew_EV xn xn_range). reflexivity. Qed.
Lemma regn i : (1 <= i <= 31)%nat -> Z_to_bv 64 (xn i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xn.
assert (Nat.eqb i aRA0 = false) as -> by (apply Nat.eqb_neq; unfold aRA0; lia).
assert (Nat.eqb i aS00 = false) as -> by (apply Nat.eqb_neq; unfold aS00; lia).
assert (Nat.eqb i aS10 = false) as -> by (apply Nat.eqb_neq; unfold aS10; lia).
assert ((i <? 32)%nat = true) as -> by (apply Nat.ltb_lt; lia). apply Z_to_bv_bv_unsigned.
Qed.
Lemma null_st_ok : st_ok src0segs En ss_null (mkst regs (Z_to_bv 64 AL_RET) mem (seg_rom src0segs)).
Proof.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (Hsp2 : xn 2 = spZ regs) by reflexivity.
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_null resv_denot].
repeat (split; [reflexivity|]). split.
- assert (E : regs_null = sr_set regs_init 10 (SLit 0)) by reflexivity. rewrite E. intros r.
  destruct (decide (r = 10%bv)) as [->|Hne].
  + rewrite sr_get_set_same by reflexivity. rewrite H10. reflexivity.
  + rewrite sr_get_set_other by exact Hne. apply regs_ok_init. intros i Hi. exact (regn i Hi).
- split.
  + split; [reflexivity|]. split; [| cbn; tauto].
    apply Forall_cons; [|apply Forall_nil].
    assert (HB : base_val En (Some aSP) = spZ regs) by (cbn [base_val]; unfold En, EV; cbn [ew]; rewrite u64_lit by (apply xn_range); exact Hsp2).
    apply region_ok_intro; cbn [reg_frame r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
    * lia. * lia. * intros o Ho; lia.
    * repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xn xn_range) | | ]);
      first [ unfold xn; cbn; lia | assumption ].
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms null_facts]. split; [|exact I].
    unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite (ew_EV xn xn_range). rewrite Hsp2. lia.
Qed.
Definition Qnull (c : config) : Prop :=
  exists regs', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem (seg_rom src0segs)) md /\
  getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 32) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)).
Lemma mem_fun_ext_free : forall (m m' : word -> option byte), (forall x, m' x = m x) -> True.
Proof. auto. Qed.
Theorem null_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AL_RET) mem (seg_rom src0segs)) md)
    (fun c => exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
       (forall x, mem' x = mem x) /\
       getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 32) /\
       getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\
       (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i))).
Proof.
intros Hh Hl.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
destruct run_null_ok as [Hst Hfin].
destruct run_null as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin. subst st.
unfold run_null in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AL_END En _ _ _ _ null_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_null in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst En ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs En ssf msf 1 HSf) as G1. rewrite R1, denn in G1 by (unfold xn; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_end | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
unfold xn in *. cbn [Nat.eqb aRA0] in *. rewrite Z.add_0_r. unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split.
{ intros x. apply Hfo. intros (r & [<- | []] & Hr). cbn [reg_frame r_wlo r_whi] in Hr. lia. }
fold xn.
repeat split.
- rewrite (st_ok_reg src0segs En ssf msf 10 HSf'), R10. reflexivity.
- rewrite (st_ok_reg src0segs En ssf msf 2 HSf'), R2, denn by (change (xn 2) with (spZ regs); pose proof Hsp; lia). reflexivity.
- rewrite (st_ok_reg src0segs En ssf msf 8 HSf'), R8, denn by (unfold xn; cbn; lia). unfold xn; cbn. rewrite Z.add_0_r. reflexivity.
- rewrite (st_ok_reg src0segs En ssf msf 9 HSf'), R9, denn by (unfold xn; cbn; lia). unfold xn; cbn. rewrite Z.add_0_r. reflexivity.
- intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
  rewrite (st_ok_reg src0segs En ssf msf _ HSf'), Ri, denn by (pose proof (xn_range i); lia). rewrite Z.add_0_r.
  apply regn. unfold callee_rest in Hi. cbn in Hi. lia.
Qed.
End d.
Print Assumptions null_SR.

End NativeWorldImage.

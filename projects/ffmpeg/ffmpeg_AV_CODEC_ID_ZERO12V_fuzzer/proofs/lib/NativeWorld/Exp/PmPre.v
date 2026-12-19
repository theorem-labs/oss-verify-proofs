From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Z_to_bv8_mod := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.Z_to_bv8_mod native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation denp := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.denp native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* posix_memalign(res, 16, n) from its entry to aligned_alloc: align >= 8 holds, it saves ra and s0 in a 16-byte
   frame, keeps res in s0, and calls aligned_alloc(16, n). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlPre.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition PM_ENTRY : Z := CA_export_posix_memalign.
Definition PM_CALL : Z := CA_export_posix_memalign_p28.   (* jal aligned_alloc *)
Definition PM_RET : Z := CA_export_posix_memalign_p2c.
Definition regs_pm : list sv := SLit 0 :: map (fun i => if Nat.eqb i 11 then SLit 16 else SOff i 0) (seq 1 31).
Definition reg_stk16 : YP09.region := YP09.mkRegion (Some 2%nat) (-16) 0 (-16) 0 [].
Definition pm_facts : facts := mkFacts [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4)] [] [].
Definition ss_pm : sstate := mkSS PM_ENTRY regs_pm [reg_stk16] None pm_facts.
Definition run_pm := sym_run_toB src0segs src0tbl 200 PM_CALL ss_pm.
Definition reg_stk16' : YP09.region := YP09.mkRegion (Some 2%nat) (-16) 0 (-16) 0
  [mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition final_pm (ss : sstate) : bool :=
  (ss_pc ss =? PM_CALL) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 (-16)) && sv_eqb (sr_get (ss_regs ss) 8) (SOff 10 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SLit 16) && sv_eqb (sr_get (ss_regs ss) 11) (SOff 12 0) &&
  sv_eqb (sr_get (ss_regs ss) 9) (SOff 9 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) callee_rest.
Lemma run_pm_ok : snd run_pm = RS_running /\ final_pm (fst run_pm) = true /\ ss_mem (fst run_pm) = [reg_stk16'].
Proof. vm_compute. split; [reflexivity | split; reflexivity]. Qed.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_pcall : fetch_word src0segs (Z_to_bv 64 PM_CALL) = Some (0x3c000ef%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x3c000ef%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_pcall : forall regs mem rom,
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 PM_CALL) mem rom) =
  MachineOk (mkst (regupd regs 1 (Z_to_bv 64 PM_RET)) (Z_to_bv 64 AL_ENTRY) mem rom).
Proof.
intros regs mem rom.
rewrite (step_jal_link src0segs regs _ mem rom _ 1 (0x3c%bv : bv 21) fetch_pcall); [| vm_compute; reflexivity | vm_refl_bv].
reflexivity.
Qed.
End b.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Hypothesis H11 : getr regs 11 = Z_to_bv 64 16.
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hstk : forall a, spZ regs - 16 <= a < spZ regs -> writable_at src0segs mem a.
Lemma pm_st_ok : st_ok src0segs (Ep regs) ss_pm (mkst regs (Z_to_bv 64 PM_ENTRY) mem (seg_rom src0segs)).
Proof.
assert (Hsp2 : xp regs 2 = spZ regs) by reflexivity.
assert (HB : base_val (Ep regs) (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV (xp regs) (xp_range regs)); exact Hsp2).
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_pm resv_denot].
repeat (split; [reflexivity|]). split.
- assert (E : regs_pm = sr_set regs_init 11 (SLit 16)) by reflexivity. rewrite E. intros r.
  destruct (decide (r = 11%bv)) as [->|Hne].
  + rewrite sr_get_set_same by reflexivity. rewrite H11. reflexivity.
  + rewrite sr_get_set_other by exact Hne. apply regs_ok_init. intros i Hi. exact (regp regs i).
- split.
  + split; [reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_nil].
      apply region_ok_intro; cbn [reg_stk16 r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
      -- lia. -- lia.
      -- intros o Ho. apply Hstk. lia.
      -- apply Forall_nil.
    * cbn. tauto.
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms pm_facts]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    rewrite !(ew_EV (xp regs) (xp_range regs)). rewrite Hsp2. change (2 ^ 4) with 16. repeat split; lia.
Qed.
Definition Qpm (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 AL_ENTRY) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 PM_RET /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 16) /\
  getr regs1 8 = getr regs 10 /\ getr regs1 10 = Z_to_bv 64 16 /\ getr regs1 11 = getr regs 12 /\
  getr regs1 9 = getr regs 9 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 16 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 16 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs - 16) 8 (xp regs 8) /\ bytes_are mem1 (spZ regs - 16 + 8) 8 (xp regs 1).
Theorem pm_pre_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 PM_ENTRY) mem (seg_rom src0segs)) md) Qpm.
Proof.
intros Hh Hl.
assert (Hsp2 : xp regs 2 = spZ regs) by reflexivity.
destruct run_pm_ok as (Hst & Hfin & Hmem).
destruct run_pm as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st.
unfold run_pm in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 PM_CALL (Ep regs) _ _ _ _ pm_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_pm in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : sv_eqb (sr_get _ 11) _ = true |- _ => apply sv_eqb_eq in H; rename H into R11 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst (Ep regs) ssf msf HSf Hrv), Hpc.
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply step_pcall |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst.
destruct Hstk1 as (_ & _ & Hw1 & Hc1).
assert (HB : base_val (Ep regs) (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV (xp regs) (xp_range regs)); exact Hsp2).
cbn [reg_stk16' r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1.
inversion Hc1 as [|? ? C16 Hc2]; subst. inversion Hc2 as [|? ? C8 _]; subst.
exists (regupd (ms_regs msf) 1 (Z_to_bv 64 PM_RET)), (ms_mem msf). split; [reflexivity|].
assert (G : forall r : reg, r <> 1%bv -> getr (regupd (ms_regs msf) 1 (Z_to_bv 64 PM_RET)) r = sv_denot (Ep regs) (sr_get (ss_regs ssf) r)).
{ intros r Hr. rewrite getr_other by exact Hr. apply (st_ok_reg src0segs (Ep regs) ssf msf r HSf'). }
split; [apply getr_same; discriminate|].
split; [rewrite G by discriminate; rewrite R2, denp by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite G by discriminate; rewrite R8, denp by (pose proof (xp_range regs 10); lia); rewrite Z.add_0_r; apply (regp regs 10)|].
split; [rewrite G by discriminate; rewrite R10; reflexivity|].
split; [rewrite G by discriminate; rewrite R11, denp by (pose proof (xp_range regs 12); lia); rewrite Z.add_0_r; apply (regp regs 12)|].
split; [rewrite G by discriminate; rewrite R9, denp by (pose proof (xp_range regs 9); lia); rewrite Z.add_0_r; apply (regp regs 9)|].
split.
{ intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
  rewrite G by (unfold callee_rest in Hi; cbn in Hi; intuition (subst; discriminate)).
  rewrite Ri, denp by (pose proof (xp_range regs i); lia). rewrite Z.add_0_r. apply regp. }
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_pm In] in Hr.
  destruct Hr as [<- | []]; cbn [reg_stk16 r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split.
- intros k Hk. destruct (C16 (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. replace (spZ regs - 16 + Z.of_nat k) with (spZ regs + -16 + Z.of_nat k) by lia. rewrite Hb2.
  rewrite Z.add_0_r, !u64_lit by apply xp_range. unfold byte_of_word, le_byte. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small (xp regs 8)) by (pose proof (xp_range regs 8); cbn; lia). rewrite ?u64_lit by apply xp_range. reflexivity.
- intros k Hk. destruct (C8 (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. replace (spZ regs - 16 + 8 + Z.of_nat k) with (spZ regs + -8 + Z.of_nat k) by lia. rewrite Hb2.
  rewrite Z.add_0_r, !u64_lit by apply xp_range. unfold byte_of_word, le_byte. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small (xp regs 1)) by (pose proof (xp_range regs 1); cbn; lia). rewrite ?u64_lit by apply xp_range. reflexivity.
Qed.
End d.
Print Assumptions pm_pre_SR.

End NativeWorldImage.

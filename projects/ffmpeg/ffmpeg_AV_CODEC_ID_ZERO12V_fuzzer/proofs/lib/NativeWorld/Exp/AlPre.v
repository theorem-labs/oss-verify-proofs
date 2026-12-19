From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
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
Local Notation Z_to_bv8_mod := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.Z_to_bv8_mod native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation chunk_ok_lit0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_lit0 native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* aligned_alloc(16, n) from its entry to __libc_malloc_impl: it reads __malloc_replaced (0), saves ra, s0 and s1
   in a 32-byte frame, and calls __libc_malloc_impl with a0 = n. *)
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
Definition AL_ENTRY : Z := CA_export_aligned_alloc.
Definition AL_CALL : Z := CA_export_aligned_alloc_p9c.   (* jal __libc_malloc_impl *)
Definition REPL : Z := CA_export___malloc_replaced.      (* __malloc_replaced *)
Definition regs_pre : list sv := SLit 0 :: map (fun i => if Nat.eqb i 10 then SLit 16 else SOff i 0) (seq 1 31).
Definition reg_stk : YP09.region := YP09.mkRegion (Some 2%nat) (-8192) 0 (-8192) 0 [].
Definition reg_repl : YP09.region := YP09.mkRegion None REPL (REPL + 4) 0 0 [mkChunk REPL (CVal 4 (SLit 0))].
Definition pre_facts : facts :=
  mkFacts [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4); (11%nat, mkAF 0 131051 0)] [] [].
Definition ss_pre : sstate := mkSS AL_ENTRY regs_pre [reg_stk; reg_repl] None pre_facts.
Definition run_pre := sym_run_toB src0segs src0tbl 200 AL_CALL ss_pre.
Definition reg_stk1 : YP09.region := YP09.mkRegion (Some 2%nat) (-8192) 0 (-8192) 0
  [mkChunk (-24) (CVal 8 (SOff 9 0)); mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition final_pre (ss : sstate) : bool :=
  (ss_pc ss =? AL_CALL) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 (-32)) && sv_eqb (sr_get (ss_regs ss) 8) (SLit 16) &&
  sv_eqb (sr_get (ss_regs ss) 9) (SOff 11 0) && sv_eqb (sr_get (ss_regs ss) 10) (SOff 11 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) callee_rest.
Lemma run_pre_ok : snd run_pre = RS_running /\ final_pre (fst run_pre) = true /\ ss_mem (fst run_pre) = [reg_stk1; reg_repl].
Proof. vm_compute. split; [reflexivity | split; reflexivity]. Qed.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_call : fetch_word src0segs (Z_to_bv 64 AL_CALL) = Some (0x824ff0ef%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x824ff0ef%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_call : forall regs mem rom,
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 AL_CALL) mem rom) =
  MachineOk (mkst (regupd regs 1 (Z_to_bv 64 AL_RET)) (Z_to_bv 64 src0_A_libc_malloc_impl) mem rom).
Proof.
intros regs mem rom.
rewrite (step_jal_link src0segs regs _ mem rom _ 1 (0x1ff024%bv : bv 21) fetch_call); [| vm_compute; reflexivity | vm_refl_bv].
reflexivity.
Qed.
End b.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Hypothesis H10 : getr regs 10 = Z_to_bv 64 16.
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hstk : forall a, spZ regs - 8192 <= a < spZ regs -> writable_at src0segs mem a.
Hypothesis Hn : bv_unsigned (getr regs 11) < MMAP_THRESHOLD.
Hypothesis Hrepl : forall i, 0 <= i < 4 -> mbyte src0segs mem (REPL + i) = Some (Z_to_bv 8 0).
Definition xp (i : nat) : Z := bv_unsigned (getr regs (nat_to_reg i)).
Definition Ep : env := EV xp.
Lemma xp_range : forall i, 0 <= xp i < 2 ^ 64.
Proof. intros i. apply bv_unsigned_in_range. Qed.
Lemma denp i z : 0 <= xp i + z < 2 ^ 64 -> sv_denot Ep (SOff i z) = Z_to_bv 64 (xp i + z).
Proof. intros H. cbn [sv_denot]. unfold Ep. rewrite (ew_EV xp xp_range). reflexivity. Qed.
Lemma regp i : Z_to_bv 64 (xp i) = getr regs (nat_to_reg i).
Proof. apply Z_to_bv_bv_unsigned. Qed.
Lemma pre_st_ok : st_ok src0segs Ep ss_pre (mkst regs (Z_to_bv 64 AL_ENTRY) mem (seg_rom src0segs)).
Proof.
assert (Hsp2 : xp 2 = spZ regs) by reflexivity.
assert (HB : base_val Ep (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV xp xp_range); exact Hsp2).
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_pre resv_denot].
repeat (split; [reflexivity|]). split.
- assert (E : regs_pre = sr_set regs_init 10 (SLit 16)) by reflexivity. rewrite E. intros r.
  destruct (decide (r = 10%bv)) as [->|Hne].
  + rewrite sr_get_set_same by reflexivity. rewrite H10. reflexivity.
  + rewrite sr_get_set_other by exact Hne. apply regs_ok_init. intros i Hi. exact (regp i).
- split.
  + split; [reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      -- apply region_ok_intro; cbn [reg_stk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
         ++ lia. ++ lia.
         ++ intros o Ho. apply Hstk. lia.
         ++ apply Forall_nil.
      -- apply region_ok_intro; cbn [reg_repl r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; unfold REPL.
         ++ lia. ++ lia.
         ++ intros o Ho. lia.
         ++ apply Forall_cons; [|apply Forall_nil]. apply chunk_ok_lit0. intros k Hk.
            rewrite Z.add_0_l. apply Hrepl. cbn in Hk. lia.
    * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
      cbn [reg_stk reg_repl r_base r_lo r_hi]. rewrite HB. cbn [base_val]. unfold REPL. repeat split; lia.
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms pre_facts]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    rewrite !(ew_EV xp xp_range). rewrite Hsp2. unfold MMAP_THRESHOLD in Hn. unfold xp. cbn [nat_to_reg].
    pose proof (bv_unsigned_in_range _ (getr regs 11)). change (2 ^ 0) with 1. change (2 ^ 4) with 16.
    rewrite Z.mod_1_r. repeat split; lia.
Qed.
Definition Qpre (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 src0_A_libc_malloc_impl) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 AL_RET /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 32) /\
  getr regs1 8 = Z_to_bv 64 16 /\ getr regs1 9 = getr regs 11 /\ getr regs1 10 = getr regs 11 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 8192 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 8192 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs - 32 + 8) 8 (xp 9) /\ bytes_are mem1 (spZ regs - 32 + 16) 8 (xp 8) /\
  bytes_are mem1 (spZ regs - 32 + 24) 8 (xp 1).
Theorem pre_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AL_ENTRY) mem (seg_rom src0segs)) md) Qpre.
Proof.
intros Hh Hl.
assert (Hsp2 : xp 2 = spZ regs) by reflexivity.
destruct run_pre_ok as (Hst & Hfin & Hmem).
destruct run_pre as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st.
unfold run_pre in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AL_CALL Ep _ _ _ _ pre_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_pre in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst Ep ssf msf HSf Hrv), Hpc.
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply step_call |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst.
destruct Hstk1 as (_ & _ & Hw1 & Hc1).
assert (HB : base_val Ep (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV xp xp_range); exact Hsp2).
cbn [reg_stk1 r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1.
inversion Hc1 as [|? ? C24 Hc2]; subst. inversion Hc2 as [|? ? C16 Hc3]; subst. inversion Hc3 as [|? ? C8 _]; subst.
exists (regupd (ms_regs msf) 1 (Z_to_bv 64 AL_RET)), (ms_mem msf). split; [reflexivity|].
assert (G : forall r : reg, r <> 1%bv -> getr (regupd (ms_regs msf) 1 (Z_to_bv 64 AL_RET)) r = sv_denot Ep (sr_get (ss_regs ssf) r)).
{ intros r Hr. rewrite getr_other by exact Hr. apply (st_ok_reg src0segs Ep ssf msf r HSf'). }
split; [apply getr_same; discriminate|].
split; [rewrite G by discriminate; rewrite R2, denp by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite G by discriminate; rewrite R8; reflexivity|].
split; [rewrite G by discriminate; rewrite R9, denp by (pose proof (xp_range 11); lia); rewrite Z.add_0_r; apply (regp 11)|].
split; [rewrite G by discriminate; rewrite R10, denp by (pose proof (xp_range 11); lia); rewrite Z.add_0_r; apply (regp 11)|].
split.
{ intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
  rewrite G by (unfold callee_rest in Hi; cbn in Hi; intuition (subst; discriminate)).
  rewrite Ri, denp by (pose proof (xp_range i); lia). rewrite Z.add_0_r. apply regp. }
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_pre In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [reg_stk reg_repl r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; cbn [base_val] in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [|split].
- intros k Hk. destruct (C24 (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. replace (spZ regs - 32 + 8 + Z.of_nat k) with (spZ regs + -24 + Z.of_nat k) by lia. rewrite Hb2.
  rewrite Z.add_0_r, !u64_lit by apply xp_range. unfold byte_of_word, le_byte. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small (xp 9)) by (pose proof (xp_range 9); cbn; lia). rewrite ?u64_lit by apply xp_range. reflexivity.
- intros k Hk. destruct (C16 (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. replace (spZ regs - 32 + 16 + Z.of_nat k) with (spZ regs + -16 + Z.of_nat k) by lia. rewrite Hb2.
  rewrite Z.add_0_r, !u64_lit by apply xp_range. unfold byte_of_word, le_byte. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small (xp 8)) by (pose proof (xp_range 8); cbn; lia). rewrite ?u64_lit by apply xp_range. reflexivity.
- intros k Hk. destruct (C8 (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. replace (spZ regs - 32 + 24 + Z.of_nat k) with (spZ regs + -8 + Z.of_nat k) by lia. rewrite Hb2.
  rewrite Z.add_0_r, !u64_lit by apply xp_range. unfold byte_of_word, le_byte. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small (xp 1)) by (pose proof (xp_range 1); cbn; lia). rewrite ?u64_lit by apply xp_range. reflexivity.
Qed.
End d.
Print Assumptions pre_SR.

End NativeWorldImage.

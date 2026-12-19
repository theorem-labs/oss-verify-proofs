From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import AllocationSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Z_to_bv8_mod := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.Z_to_bv8_mod native_image_ctx) (only parsing).
Local Notation denp := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.denp native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation region_ok_intro7 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation U_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.U_off0 native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation chunk_ok_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_val native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation nat_to_reg_ridx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg_ridx native_image_ctx) (only parsing).
Local Notation nth_regs_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nth_regs_init native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.region_ok_intro native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* av_mallocz(n), 0 < n <= max_alloc_size: its three straight-line runs.  (1) entry to the posix_memalign call:
   a 48-byte frame saving ra, s0, s1, s2, the result slot at sp+0 zeroed, posix_memalign(sp, 16, n).  (2) from the
   return with a0 = 0 to the memset call: memset(p, 0, n) with p the word at sp+0, kept in s1.  (3) from memset's
   return to av_mallocz's ret, returning s1. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull AlPre PmPre. From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition AVZ_ENTRY : Z := CA_av_mallocz_entry.
Definition AVZ_CALL : Z := (CA_av_mallocz_entry + 0x40).   (* jalr posix_memalign, ra = 0x1c15ac from the auipc before it *)
Definition AVZ_RET : Z := (CA_av_mallocz_entry + 0x44).
Definition AVZ_MSET : Z := (CA_av_mallocz_entry + 0xa0).   (* jalr memset, ra = 0x1ce60c from the auipc before it *)
Definition AVZ_BACK : Z := (CA_av_mallocz_entry + 0xa4).
Definition AVZ_END : Z := (CA_av_mallocz_entry + 0xbc).    (* ret *)
Definition MSET : Z := CA_memset.
Definition rest17 : list nat := [3; 4; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Lemma rest17_rest : forall i, In i rest17 -> In i callee_rest.
Proof. intros i H. unfold rest17, callee_rest in *. cbn [In] in *. intuition. Qed.
Lemma rest_17 : forall i, In i callee_rest -> i = 18%nat \/ In i rest17.
Proof. intros i H. unfold rest17, callee_rest in *. cbn [In] in *. intuition. Qed.

(* ---------- (1) entry to the posix_memalign call ---------- *)
Definition zreg_stk48 : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0 [].
Definition zreg_max : YP09.region := YP09.mkRegion None MAXA (MAXA + 8) 0 0 [mkChunk MAXA (CVal 8 (SLit MAXV))].
Definition avz_facts : facts := mkFacts [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4); (10%nat, mkAF 1 2147483647 0)] [] [].
Definition ss_avz : sstate := mkSS AVZ_ENTRY regs_init [zreg_stk48; zreg_max] None avz_facts.
Definition run_avz := sym_run_toB src0segs src0tbl 200 AVZ_CALL ss_avz.
Definition zreg_stk48' : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0
  [mkChunk (-48) (CVal 8 (SLit 0)); mkChunk (-32) (CVal 8 (SOff 18 0)); mkChunk (-24) (CVal 8 (SOff 9 0));
   mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition final_avz (ss : sstate) : bool :=
  (ss_pc ss =? AVZ_CALL) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SLit (CA_export_posix_memalign - (-424))) &&
  sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 (-48)) && sv_eqb (sr_get (ss_regs ss) 8) (SOff 10 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SOff 2 (-48)) && sv_eqb (sr_get (ss_regs ss) 11) (SLit 16) &&
  sv_eqb (sr_get (ss_regs ss) 12) (SOff 10 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) rest17.
Lemma run_avz_ok : snd run_avz = RS_running /\ final_avz (fst run_avz) = true /\ ss_mem (fst run_avz) = [zreg_stk48'; zreg_max].
Proof. vm_compute. split; [reflexivity | split; reflexivity]. Qed.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_avzcall : fetch_word src0segs (Z_to_bv 64 AVZ_CALL) = Some (0xe58080e7%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0xe58080e7%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_avzcall : forall regs mem rom, getr regs 1 = Z_to_bv 64 (CA_export_posix_memalign - (-424)) ->
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 AVZ_CALL) mem rom) =
  MachineOk (mkst (regupd regs 1 (Z_to_bv 64 AVZ_RET)) (Z_to_bv 64 PM_ENTRY) mem rom).
Proof.
intros regs mem rom H1.
rewrite (step_jalr_link src0segs regs (Z_to_bv 64 AVZ_CALL) mem rom (0xe58080e7%bv : bv 32) 1 1 (3672%bv : bv 12) (Z_to_bv 64 (CA_export_posix_memalign - (-424))) fetch_avzcall); [| vm_compute; reflexivity | vm_refl_bv | reflexivity | exact H1].
replace (v_addi (Z_to_bv 64 AVZ_CALL) 4) with (Z_to_bv 64 AVZ_RET) by (apply bv_eq; vm_compute; reflexivity).
replace (v_jalr (Z_to_bv 64 (CA_export_posix_memalign - (-424))) (bv_signed (3672%bv : bv 12))) with (Z_to_bv 64 PM_ENTRY) by (apply bv_eq; vm_compute; reflexivity).
reflexivity.
Qed.
Lemma fetch_avzmset : fetch_word src0segs (Z_to_bv 64 AVZ_MSET) = Some (0x230080e7%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x230080e7%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_avzmset : forall regs mem rom, getr regs 1 = Z_to_bv 64 (CA_memset - (560)) ->
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 AVZ_MSET) mem rom) =
  MachineOk (mkst (regupd regs 1 (Z_to_bv 64 AVZ_BACK)) (Z_to_bv 64 MSET) mem rom).
Proof.
intros regs mem rom H1.
rewrite (step_jalr_link src0segs regs (Z_to_bv 64 AVZ_MSET) mem rom (0x230080e7%bv : bv 32) 1 1 (560%bv : bv 12) (Z_to_bv 64 (CA_memset - (560))) fetch_avzmset); [| vm_compute; reflexivity | vm_refl_bv | reflexivity | exact H1].
replace (v_addi (Z_to_bv 64 AVZ_MSET) 4) with (Z_to_bv 64 AVZ_BACK) by (apply bv_eq; vm_compute; reflexivity).
replace (v_jalr (Z_to_bv 64 (CA_memset - (560))) (bv_signed (560%bv : bv 12))) with (Z_to_bv 64 MSET) by (apply bv_eq; vm_compute; reflexivity).
reflexivity.
Qed.
Lemma fetch_avzend : fetch_word src0segs (Z_to_bv 64 AVZ_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b.
Section d1. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hstk : forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem a.
Hypothesis Hn : 1 <= bv_unsigned (getr regs 10) <= MAXV.
Hypothesis Hmax : bytes_are mem MAXA 8 MAXV.
Lemma avz_st_ok : st_ok src0segs (Ep regs) ss_avz (mkst regs (Z_to_bv 64 AVZ_ENTRY) mem (seg_rom src0segs)).
Proof.
assert (Hsp2 : xp regs 2 = spZ regs) by reflexivity.
assert (HB : base_val (Ep regs) (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV (xp regs) (xp_range regs)); exact Hsp2).
unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_avz resv_denot].
repeat (split; [reflexivity|]). split.
- apply regs_ok_init. intros i Hi. exact (regp regs i).
- split.
  + split; [reflexivity|]. split.
    * apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      -- apply region_ok_intro7; cbn [zreg_stk48 r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
         ++ lia. ++ lia.
         ++ intros o Ho. apply Hstk. lia.
         ++ apply Forall_nil.
      -- apply region_ok_intro7; cbn [zreg_max r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; unfold MAXA.
         ++ lia. ++ lia.
         ++ intros o Ho. lia.
         ++ apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val (xp regs) mem 0 MAXA 8 (SLit MAXV) MAXV).
            ** cbn [sv_denot]. rewrite Z_to_bv_unsigned. reflexivity.
            ** unfold MAXV. cbn. lia.
            ** rewrite Z.add_0_l. exact Hmax.
    * cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
      cbn [zreg_stk48 zreg_max r_base r_lo r_hi]. rewrite HB. cbn [base_val]. unfold MAXA. repeat split; lia.
  + split; [| cbn; tauto]. cbn [atoms_ok f_atoms avz_facts]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    rewrite !(ew_EV (xp regs) (xp_range regs)). rewrite Hsp2. unfold MAXV in Hn. unfold xp. cbn [nat_to_reg].
    change (2 ^ 0) with 1. change (2 ^ 4) with 16.
    rewrite Z.mod_1_r. repeat split; lia.
Qed.
Definition Qavz (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 PM_ENTRY) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 AVZ_RET /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 48) /\
  getr regs1 8 = getr regs 10 /\ getr regs1 10 = Z_to_bv 64 (spZ regs - 48) /\ getr regs1 11 = Z_to_bv 64 16 /\
  getr regs1 12 = getr regs 10 /\
  (forall i, In i rest17 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 48 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs - 48 + 0) 8 0 /\ bytes_are mem1 (spZ regs - 48 + 16) 8 (xp regs 18) /\
  bytes_are mem1 (spZ regs - 48 + 24) 8 (xp regs 9) /\
  bytes_are mem1 (spZ regs - 48 + 32) 8 (xp regs 8) /\ bytes_are mem1 (spZ regs - 48 + 40) 8 (xp regs 1).
Theorem avz_pre_SR : m_halted md = None -> m_vm_lazy md = [] ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AVZ_ENTRY) mem (seg_rom src0segs)) md) Qavz.
Proof.
intros Hh Hl.
assert (Hsp2 : xp regs 2 = spZ regs) by reflexivity.
destruct run_avz_ok as (Hst & Hfin & Hmem).
destruct run_avz as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st.
unfold run_avz in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVZ_CALL (Ep regs) _ _ _ _ avz_st_ok Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_avz in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : sv_eqb (sr_get _ 11) _ = true |- _ => apply sv_eqb_eq in H; rename H into R11 end.
match goal with H : sv_eqb (sr_get _ 12) _ = true |- _ => apply sv_eqb_eq in H; rename H into R12 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst (Ep regs) ssf msf HSf Hrv), Hpc.
assert (G1 : getr (ms_regs msf) 1 = Z_to_bv 64 (CA_export_posix_memalign - (-424))) by (rewrite (st_ok_reg src0segs (Ep regs) ssf msf 1 HSf'), R1; reflexivity).
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply (step_avzcall _ _ _ G1) |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst.
destruct Hstk1 as (_ & _ & Hw1 & Hc1).
assert (HB : base_val (Ep regs) (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold Ep; rewrite (ew_EV (xp regs) (xp_range regs)); exact Hsp2).
cbn [zreg_stk48' r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1.
inversion Hc1 as [|? ? C48 Hc1']; subst. inversion Hc1' as [|? ? C32 Hc2]; subst. inversion Hc2 as [|? ? C24 Hc3]; subst.
inversion Hc3 as [|? ? C16 Hc4]; subst. inversion Hc4 as [|? ? C8 _]; subst.
exists (regupd (ms_regs msf) 1 (Z_to_bv 64 AVZ_RET)), (ms_mem msf). split; [reflexivity|].
assert (G : forall r : reg, r <> 1%bv -> getr (regupd (ms_regs msf) 1 (Z_to_bv 64 AVZ_RET)) r = sv_denot (Ep regs) (sr_get (ss_regs ssf) r)).
{ intros r Hr. rewrite getr_other by exact Hr. apply (st_ok_reg src0segs (Ep regs) ssf msf r HSf'). }
split; [apply getr_same; discriminate|].
split; [rewrite G by discriminate; rewrite R2, denp by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite G by discriminate; rewrite R8, denp by (pose proof (xp_range regs 10); lia); rewrite Z.add_0_r; apply (regp regs 10)|].
split; [rewrite G by discriminate; rewrite R10, denp by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite G by discriminate; rewrite R11; reflexivity|].
split; [rewrite G by discriminate; rewrite R12, denp by (pose proof (xp_range regs 10); lia); rewrite Z.add_0_r; apply (regp regs 10)|].
split.
{ intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
  rewrite G by (unfold rest17 in Hi; cbn in Hi; intuition (subst; discriminate)).
  rewrite Ri, denp by (pose proof (xp_range regs i); lia). rewrite Z.add_0_r. apply regp. }
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_avz In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [zreg_stk48 zreg_max r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; cbn [base_val] in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
assert (BV : forall off (e : sv) v, 0 <= v < 2 ^ 64 -> sv_denot (Ep regs) e = Z_to_bv 64 v ->
  chunk_ok src0segs (Ep regs) (ms_mem msf) (spZ regs) (mkChunk off (CVal 8 e)) -> bytes_are (ms_mem msf) (spZ regs + off) 8 v).
{ intros off e v Hv He C k Hk. destruct (C (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
  injection Hb1 as <-. rewrite Hb2. rewrite He. unfold byte_of_word, le_byte. rewrite u64_lit by exact Hv. rewrite Z_to_bv8_mod.
  rewrite (Z.mod_small v) by (cbn; lia). reflexivity. }
split; [replace (spZ regs - 48 + 0) with (spZ regs + -48) by lia; apply (BV _ (SLit 0)); [lia | reflexivity | exact C48]|].
split; [replace (spZ regs - 48 + 16) with (spZ regs + -32) by lia; apply (BV _ (SOff 18 0)); [apply xp_range | rewrite denp, Z.add_0_r by (pose proof (xp_range regs 18); lia); reflexivity | exact C32]|].
split; [replace (spZ regs - 48 + 24) with (spZ regs + -24) by lia; apply (BV _ (SOff 9 0)); [apply xp_range | rewrite denp, Z.add_0_r by (pose proof (xp_range regs 9); lia); reflexivity | exact C24]|].
split; [replace (spZ regs - 48 + 32) with (spZ regs + -16) by lia; apply (BV _ (SOff 8 0)); [apply xp_range | rewrite denp, Z.add_0_r by (pose proof (xp_range regs 8); lia); reflexivity | exact C16]|].
replace (spZ regs - 48 + 40) with (spZ regs + -8) by lia; apply (BV _ (SOff 1 0)); [apply xp_range | rewrite denp, Z.add_0_r by (pose proof (xp_range regs 1); lia); reflexivity | exact C8].
Qed.
End d1.
Print Assumptions avz_pre_SR.

End NativeWorldImage.

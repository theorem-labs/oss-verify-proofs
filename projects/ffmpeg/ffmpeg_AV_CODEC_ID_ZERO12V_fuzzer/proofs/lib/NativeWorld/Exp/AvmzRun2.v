From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.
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
Local Notation fetch_avzend := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.fetch_avzend native_image_ctx) (only parsing).
Local Notation step_avzmset := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.step_avzmset native_image_ctx) (only parsing).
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvmzRun.
Open Scope Z_scope.

Definition aRA := 64%nat. Definition aS0 := 65%nat. Definition aS1 := 66%nat. Definition aP := 67%nat. Definition aS2 := 68%nat.
(* (2): the result slot at sp+0 *)
Definition zslot (p : sv) : YP09.region := YP09.mkRegion (Some 2%nat) 0 8 0 8 [mkChunk 0 (CVal 8 p)].
Definition mid_atoms : list (nat * afact) :=
  [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4); (8%nat, mkAF 1 2147483647 0); (aP, mkAF 4096 (2 ^ 63 - 1) 0)].
Definition ss_mid : sstate := mkSS AVZ_RET (sr_set regs_init 10 (SLit 0)) [zslot (SOff aP 0)] None (mkFacts mid_atoms [] []).
Definition run_mid := sym_run_toB src0segs src0tbl 200 AVZ_MSET ss_mid.
Definition final_mid (ss : sstate) : bool :=
  (ss_pc ss =? AVZ_MSET) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SLit (CA_memset - (560))) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 0) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff 8 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff aP 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SOff aP 0) && sv_eqb (sr_get (ss_regs ss) 11) (SLit 0) &&
  sv_eqb (sr_get (ss_regs ss) 12) (SOff 8 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) callee_rest.
Lemma run_mid_ok : snd run_mid = RS_running /\ final_mid (fst run_mid) = true /\ ss_mem (fst run_mid) = [zslot (SOff aP 0)].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* (3): the saved registers at sp+16 .. sp+48 *)
Definition zframe : YP09.region := YP09.mkRegion (Some 2%nat) 16 48 16 48
  [mkChunk 16 (CVal 8 (SOff aS2 0)); mkChunk 24 (CVal 8 (SOff aS1 0)); mkChunk 32 (CVal 8 (SOff aS0 0)); mkChunk 40 (CVal 8 (SOff aRA 0))].
Definition tail_atoms : list (nat * afact) := [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4)].
Definition ss_tail : sstate := mkSS AVZ_BACK regs_init [zframe] None (mkFacts tail_atoms [] []).
Definition run_tail := sym_run_toB src0segs src0tbl 200 AVZ_END ss_tail.
Definition final_tail (ss : sstate) : bool :=
  (ss_pc ss =? AVZ_END) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SOff aRA 0) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 48) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff aS0 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff aS1 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) (SOff 9 0) && sv_eqb (sr_get (ss_regs ss) 18) (SOff aS2 0) &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) rest17.
Lemma run_tail_ok : snd run_tail = RS_running /\ final_tail (fst run_tail) = true /\ ss_mem (fst run_tail) = [zframe].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (rav s0v s1v s2v pv : Z).
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hvals : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= s2v < 2 ^ 64 /\ 0 <= pv < 2 ^ 64.
Definition xa (i : nat) : Z :=
  if Nat.eqb i aRA then rav else if Nat.eqb i aS0 then s0v else if Nat.eqb i aS1 then s1v else if Nat.eqb i aP then pv
  else if Nat.eqb i aS2 then s2v else bv_unsigned (getr regs (nat_to_reg i)).
Lemma xa_range : forall i, 0 <= xa i < 2 ^ 64.
Proof.
intros i. unfold xa. destruct (Nat.eqb i aRA); [lia|]. destruct (Nat.eqb i aS0); [lia|].
destruct (Nat.eqb i aS1); [lia|]. destruct (Nat.eqb i aP); [lia|]. destruct (Nat.eqb i aS2); [lia|]. apply bv_unsigned_in_range.
Qed.
Lemma rega i : (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xa.
assert (Nat.eqb i aRA = false) as -> by (apply Nat.eqb_neq; unfold aRA; lia).
assert (Nat.eqb i aS0 = false) as -> by (apply Nat.eqb_neq; unfold aS0; lia).
assert (Nat.eqb i aS1 = false) as -> by (apply Nat.eqb_neq; unfold aS1; lia).
assert (Nat.eqb i aP = false) as -> by (apply Nat.eqb_neq; unfold aP; lia).
assert (Nat.eqb i aS2 = false) as -> by (apply Nat.eqb_neq; unfold aS2; lia). apply Z_to_bv_bv_unsigned.
Qed.
Let EA : env := EV xa.
Lemma dena i z : 0 <= xa i + z < 2 ^ 64 -> sv_denot EA (SOff i z) = Z_to_bv 64 (xa i + z).
Proof. intros H. cbn [sv_denot]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.
Lemma avz_regs_ok : forall r : reg, getr regs r = sv_denot EA (sr_get regs_init r).
Proof.
intros r. unfold sr_get. pose proof (u5_range r) as Hr5. destruct (bv_eqb r 0) eqn:Eq.
- unfold getr. rewrite Eq. reflexivity.
- assert (Hr0 : bv_unsigned r <> 0).
  { intros Z0. assert (r = 0%bv) as -> by (apply bv_eq; exact Z0). rewrite bv_eqb_refl in Eq. discriminate. }
  unfold ridx. rewrite nth_regs_init by lia. rewrite dena by (pose proof (xa_range (Z.to_nat (bv_unsigned r))); lia).
  rewrite Z.add_0_r, rega by lia. rewrite nat_to_reg_ridx. reflexivity.
Qed.
Lemma HBa : base_val EA (Some 2%nat) = spZ regs.
Proof. cbn [base_val]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.

(* ---------- (2) posix_memalign returned 0: on to memset(p, 0, n) ---------- *)
Definition Qmid (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 MSET) mem1 (seg_rom src0segs)) md /\
  (forall x : word, ~ (spZ regs <= bv_unsigned x < spZ regs + 8) -> mem1 x = mem x) /\
  (forall a, spZ regs <= a < spZ regs + 8 -> writable_at src0segs mem1 a) /\
  getr regs1 1 = Z_to_bv 64 AVZ_BACK /\ getr regs1 2 = getr regs 2 /\ getr regs1 8 = getr regs 8 /\
  getr regs1 9 = Z_to_bv 64 pv /\ getr regs1 10 = Z_to_bv 64 pv /\ getr regs1 11 = Z_to_bv 64 0 /\
  getr regs1 12 = getr regs 8 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)).
Theorem avz_mid_SR : m_halted md = None -> m_vm_lazy md = [] ->
  1 <= bv_unsigned (getr regs 8) <= MAXV -> 4096 <= pv < 2 ^ 63 ->
  (forall a, spZ regs <= a < spZ regs + 8 -> writable_at src0segs mem a) ->
  getr regs 10 = Z_to_bv 64 0 -> bytes_are mem (spZ regs + 0) 8 pv ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AVZ_RET) mem (seg_rom src0segs)) md) Qmid.
Proof.
intros Hh Hl Hn Hp Hw H10 B0.
assert (Hsp2 : xa 2 = spZ regs) by reflexivity.
pose proof HBa as HB.
assert (HS : st_ok src0segs EA ss_mid (mkst regs (Z_to_bv 64 AVZ_RET) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_mid resv_denot].
  repeat (split; [reflexivity|]). split.
  - intros r. destruct (decide (r = 10%bv)) as [->|Hne].
    + rewrite sr_get_set_same by reflexivity. rewrite H10. reflexivity.
    + rewrite sr_get_set_other by exact Hne. apply avz_regs_ok.
  - split.
    + split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
      apply region_ok_intro; cbn [zslot r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
      * lia. * lia. * intros o Ho. apply Hw. lia.
      * apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val xa mem _ 0 8 (SOff aP 0) pv); [rewrite (U_off0 xa xa_range); reflexivity | cbn; lia | exact B0].
    + split; [| cbn; tauto]. cbn [atoms_ok mid_atoms f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      rewrite !(ew_EV xa xa_range). rewrite Hsp2. change (xa 8) with (bv_unsigned (getr regs 8)). change (xa aP) with pv. unfold MAXV in Hn.
      change (2 ^ 4) with 16. change (2 ^ 0) with 1. rewrite !Z.mod_1_r. repeat split; lia. }
destruct run_mid_ok as (Hst & Hfin & Hmem).
destruct run_mid as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_mid in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVZ_MSET EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_mid in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : sv_eqb (sr_get _ 11) _ = true |- _ => apply sv_eqb_eq in H; rename H into R11 end.
match goal with H : sv_eqb (sr_get _ 12) _ = true |- _ => apply sv_eqb_eq in H; rename H into R12 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
assert (G1 : getr (ms_regs msf) 1 = Z_to_bv 64 (CA_memset - (560))) by (rewrite (st_ok_reg src0segs EA ssf msf 1 HSf'), R1; reflexivity).
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply (step_avzmset _ _ _ G1) |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr' _]; subst. destruct Hr' as (_ & _ & Hw1 & _).
cbn [zslot r_base r_wlo r_whi] in Hw1. rewrite HB in Hw1.
exists (regupd (ms_regs msf) 1 (Z_to_bv 64 AVZ_BACK)), (ms_mem msf). split; [reflexivity|].
assert (G : forall r : reg, r <> 1%bv -> getr (regupd (ms_regs msf) 1 (Z_to_bv 64 AVZ_BACK)) r = sv_denot EA (sr_get (ss_regs ssf) r)).
{ intros r Hr. rewrite getr_other by exact Hr. apply (st_ok_reg src0segs EA ssf msf r HSf'). }
assert (Pv : Z_to_bv 64 (xa aP + 0) = Z_to_bv 64 pv) by (rewrite Z.add_0_r; reflexivity).
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_mid In] in Hr.
  destruct Hr as [<- | []]; cbn [zslot r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [apply getr_same; discriminate|].
split; [rewrite G by discriminate; rewrite R2, dena by (rewrite Hsp2; lia); rewrite Hsp2, Z.add_0_r; unfold spZ; apply Z_to_bv_bv_unsigned|].
split; [rewrite G by discriminate; rewrite R8, dena by (pose proof (xa_range 8); lia); rewrite Z.add_0_r; apply (rega 8); lia|].
split; [rewrite G by discriminate; rewrite R9, dena by (change (xa aP) with pv; lia); exact Pv|].
split; [rewrite G by discriminate; rewrite R10, dena by (change (xa aP) with pv; lia); exact Pv|].
split; [rewrite G by discriminate; rewrite R11; reflexivity|].
split; [rewrite G by discriminate; rewrite R12, dena by (pose proof (xa_range 8); lia); rewrite Z.add_0_r; apply (rega 8); lia|].
intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
rewrite G by (unfold callee_rest in Hi; cbn in Hi; intuition (subst; discriminate)).
rewrite Ri, dena by (pose proof (xa_range i); lia). rewrite Z.add_0_r.
apply rega. unfold callee_rest in Hi. cbn in Hi. lia.
Qed.

(* ---------- (3) memset returned: restore and return s1 ---------- *)
Definition Qtail (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
  (forall x : word, ~ (spZ regs + 16 <= bv_unsigned x < spZ regs + 48) -> mem' x = mem x) /\
  (forall a, spZ regs + 16 <= a < spZ regs + 48 -> writable_at src0segs mem' a) /\
  getr regs' 10 = getr regs 9 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 48) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\ getr regs' 18 = Z_to_bv 64 s2v /\
  (forall i, In i rest17 -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)).
Theorem avz_tail_SR : m_halted md = None -> m_vm_lazy md = [] ->
  (forall a, spZ regs + 16 <= a < spZ regs + 48 -> writable_at src0segs mem a) ->
  bytes_are mem (spZ regs + 16) 8 s2v -> bytes_are mem (spZ regs + 24) 8 s1v ->
  bytes_are mem (spZ regs + 32) 8 s0v -> bytes_are mem (spZ regs + 40) 8 rav ->
  Hoare.ret_ok (Z_to_bv 64 rav) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AVZ_BACK) mem (seg_rom src0segs)) md) Qtail.
Proof.
intros Hh Hl Hw B16 B24 B32 B40 Hret.
assert (Hsp2 : xa 2 = spZ regs) by reflexivity.
pose proof HBa as HB.
assert (HS : st_ok src0segs EA ss_tail (mkst regs (Z_to_bv 64 AVZ_BACK) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_tail resv_denot].
  repeat (split; [reflexivity|]). split.
  - exact avz_regs_ok.
  - split.
    + split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
      apply region_ok_intro; cbn [zframe r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
      * lia. * lia. * intros o Ho. apply Hw. lia.
      * repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xa xa_range) | | ]);
          first [ unfold xa; cbn; lia | unfold xa; cbn; assumption ].
    + split; [| cbn; tauto]. cbn [atoms_ok tail_atoms f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      rewrite !(ew_EV xa xa_range). rewrite Hsp2. change (2 ^ 4) with 16. repeat split; lia. }
destruct run_tail_ok as (Hst & Hfin & Hmem).
destruct run_tail as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_tail in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVZ_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
unfold final_tail in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) _ = true |- _ => apply sv_eqb_eq in H; rename H into R10 end.
match goal with H : sv_eqb (sr_get _ 18) _ = true |- _ => apply sv_eqb_eq in H; rename H into R18 end.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs EA ssf msf 1 HSf) as G1. rewrite R1, dena in G1 by (unfold xa; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_avzend | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xa aRA + 0) with rav by (unfold xa; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr' _]; subst. destruct Hr' as (_ & _ & Hw1 & _).
cbn [zframe r_base r_wlo r_whi] in Hw1. rewrite HB in Hw1.
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_tail In] in Hr.
  destruct Hr as [<- | []]; cbn [zframe r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 10 HSf'), R10, dena by (pose proof (xa_range 9); lia); rewrite Z.add_0_r; apply (rega 9); lia|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 2 HSf'), R2, dena by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 8 HSf'), R8, dena by (unfold xa; cbn; lia); unfold xa; cbn; rewrite Z.add_0_r; reflexivity|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 9 HSf'), R9, dena by (unfold xa; cbn; lia); unfold xa; cbn; rewrite Z.add_0_r; reflexivity|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 18 HSf'), R18, dena by (unfold xa; cbn; lia); unfold xa; cbn; rewrite Z.add_0_r; reflexivity|].
intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
rewrite (st_ok_reg src0segs EA ssf msf _ HSf'), Ri, dena by (pose proof (xa_range i); lia). rewrite Z.add_0_r.
apply rega. unfold rest17 in Hi. cbn in Hi. lia.
Qed.
End d.
Print Assumptions avz_mid_SR.
Print Assumptions avz_tail_SR.

End NativeWorldImage.

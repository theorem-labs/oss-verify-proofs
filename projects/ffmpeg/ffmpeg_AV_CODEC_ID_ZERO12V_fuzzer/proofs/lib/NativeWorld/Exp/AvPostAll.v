From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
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
(* av_malloc after posix_memalign returns: with 0 it returns the word at sp+8 (the block, or the 0 it stored there
   itself); with a nonzero error it stores 0 at sp+8 and returns 0. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull. From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Definition AV_END : Z := (CA_av_malloc + 0x98).   (* ret *)
Definition aRA := 64%nat. Definition aS0 := 65%nat. Definition aS1 := 66%nat. Definition aP := 67%nat.
Definition avframe (p : sv) : YP09.region := YP09.mkRegion (Some 2%nat) 0 48 0 48
  [mkChunk 8 (CVal 8 p); mkChunk 24 (CVal 8 (SOff aS1 0)); mkChunk 32 (CVal 8 (SOff aS0 0)); mkChunk 40 (CVal 8 (SOff aRA 0))].
Definition av_atoms : list (nat * afact) := [(2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4); (8%nat, mkAF 1 2147483647 0)].
Definition ss_av1 : sstate := mkSS AV_RET (sr_set regs_init 10 (SLit 0)) [avframe (SOff aP 0)] None (mkFacts av_atoms [] []).
Definition ss_av0 : sstate := mkSS AV_RET regs_init [avframe (SLit 0)] None
  (mkFacts av_atoms [mkAC BC_NE (SOff 10 0) (SLit 0)] []).
Definition run_av1 := sym_run_toB src0segs src0tbl 200 AV_END ss_av1.
Definition run_av0 := sym_run_toB src0segs src0tbl 200 AV_END ss_av0.
Definition final_avr (a0 : sv) (ss : sstate) : bool :=
  (ss_pc ss =? AV_END) && match ss_resv ss with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs ss) 1) (SOff aRA 0) && sv_eqb (sr_get (ss_regs ss) 2) (SOff 2 48) &&
  sv_eqb (sr_get (ss_regs ss) 8) (SOff aS0 0) && sv_eqb (sr_get (ss_regs ss) 9) (SOff aS1 0) &&
  sv_eqb (sr_get (ss_regs ss) 10) a0 &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) callee_rest.
Lemma run_av1_ok : snd run_av1 = RS_running /\ final_avr (SOff aP 0) (fst run_av1) = true /\
  ss_mem (fst run_av1) = [avframe (SOff aP 0)].
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma run_av0_ok : snd run_av0 = RS_running /\ final_avr (SLit 0) (fst run_av0) = true /\
  ss_mem (fst run_av0) = [avframe (SLit 0)].
Proof. vm_compute. repeat split; reflexivity. Qed.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_avend : fetch_word src0segs (Z_to_bv 64 AV_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (rav s0v s1v pv : Z).
Hypothesis Hsp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63.
Hypothesis Hvals : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= pv < 2 ^ 64.
Hypothesis Hn : 1 <= bv_unsigned (getr regs 8) <= MAXV.
Hypothesis Hw : forall a, spZ regs <= a < spZ regs + 48 -> writable_at src0segs mem a.
Hypothesis Hb24 : bytes_are mem (spZ regs + 24) 8 s1v.
Hypothesis Hb32 : bytes_are mem (spZ regs + 32) 8 s0v.
Hypothesis Hb40 : bytes_are mem (spZ regs + 40) 8 rav.
Hypothesis Hret : Hoare.ret_ok (Z_to_bv 64 rav).
Definition xa (i : nat) : Z :=
  if Nat.eqb i aRA then rav else if Nat.eqb i aS0 then s0v else if Nat.eqb i aS1 then s1v else if Nat.eqb i aP then pv
  else bv_unsigned (getr regs (nat_to_reg i)).
Lemma xa_range : forall i, 0 <= xa i < 2 ^ 64.
Proof.
intros i. unfold xa. destruct (Nat.eqb i aRA); [lia|]. destruct (Nat.eqb i aS0); [lia|].
destruct (Nat.eqb i aS1); [lia|]. destruct (Nat.eqb i aP); [lia|]. apply bv_unsigned_in_range.
Qed.
Lemma rega i : (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xa.
assert (Nat.eqb i aRA = false) as -> by (apply Nat.eqb_neq; unfold aRA; lia).
assert (Nat.eqb i aS0 = false) as -> by (apply Nat.eqb_neq; unfold aS0; lia).
assert (Nat.eqb i aS1 = false) as -> by (apply Nat.eqb_neq; unfold aS1; lia).
assert (Nat.eqb i aP = false) as -> by (apply Nat.eqb_neq; unfold aP; lia). apply Z_to_bv_bv_unsigned.
Qed.
Let EA : env := EV xa.
Lemma dena i z : 0 <= xa i + z < 2 ^ 64 -> sv_denot EA (SOff i z) = Z_to_bv 64 (xa i + z).
Proof. intros H. cbn [sv_denot]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.
Lemma av_regs_ok : forall r : reg, getr regs r = sv_denot EA (sr_get regs_init r).
Proof.
intros r. unfold sr_get. pose proof (u5_range r) as Hr5. destruct (bv_eqb r 0) eqn:Eq.
- unfold getr. rewrite Eq. reflexivity.
- assert (Hr0 : bv_unsigned r <> 0).
  { intros Z0. assert (r = 0%bv) as -> by (apply bv_eq; exact Z0). rewrite bv_eqb_refl in Eq. discriminate. }
  unfold ridx. rewrite nth_regs_init by lia. rewrite dena by (pose proof (xa_range (Z.to_nat (bv_unsigned r))); lia).
  rewrite Z.add_0_r, rega by lia. rewrite nat_to_reg_ridx. reflexivity.
Qed.
Lemma frame_ok (p : sv) (v : Z) (m : word -> option byte) : bv_unsigned (sv_denot EA p) = v -> 0 <= v < 2 ^ 64 ->
  bytes_are m (spZ regs + 8) 8 v ->
  (forall a, spZ regs <= a < spZ regs + 48 -> writable_at src0segs m a) ->
  bytes_are m (spZ regs + 24) 8 s1v -> bytes_are m (spZ regs + 32) 8 s0v -> bytes_are m (spZ regs + 40) 8 rav ->
  region_ok src0segs EA m (avframe p).
Proof.
intros Hp Hv B8 W B24 B32 B40.
assert (Hsp2 : xa 2 = spZ regs) by reflexivity.
assert (HB : base_val EA (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold EA; rewrite (ew_EV xa xa_range); exact Hsp2).
apply region_ok_intro; cbn [avframe r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB.
- lia. - lia. - intros o Ho. apply W. lia.
- apply Forall_cons; [apply (chunk_ok_val xa m _ 8 8 p v); [exact Hp | cbn; lia | exact B8]|].
  repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xa xa_range) | | ]);
    first [ unfold xa; cbn; lia | unfold xa; cbn; assumption ].
Qed.
Lemma av_facts_ok : atoms_ok EA av_atoms.
Proof.
assert (Hsp2 : xa 2 = spZ regs) by reflexivity.
cbn [atoms_ok av_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
rewrite !(ew_EV xa xa_range). rewrite Hsp2. change (xa 8) with (bv_unsigned (getr regs 8)). unfold MAXV in Hn.
change (2 ^ 4) with 16. change (2 ^ 0) with 1. rewrite Z.mod_1_r. repeat split; lia.
Qed.
(* the common tail: from a final symbolic state at the ret to the caller *)
Definition Qavr (a0 : Z) (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
  (forall x : word, ~ (spZ regs <= bv_unsigned x < spZ regs + 48) -> mem' x = mem x) /\
  (forall a, spZ regs <= a < spZ regs + 48 -> writable_at src0segs mem' a) /\
  getr regs' 10 = Z_to_bv 64 a0 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 48) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)).
Lemma av_tail : forall ss0 ssf msf (a0 : sv) a0v, m_halted md = None -> m_vm_lazy md = [] ->
  ss_mem ss0 = [avframe (SOff aP 0)] \/ ss_mem ss0 = [avframe (SLit 0)] ->
  ms_regs msf = ms_regs msf -> st_ok src0segs EA ssf msf -> final_avr a0 ssf = true ->
  (exists p, ss_mem ssf = [avframe p]) ->
  frame_of EA (ss_mem ss0) mem (ms_mem msf) ->
  sv_denot EA a0 = Z_to_bv 64 a0v ->
  SR src0segs (mkCfg msf md) (Qavr a0v).
Proof.
intros ss0 ssf msf a0 a0v Hh Hl Hm0 _ HSf Hfin (p & Hmem) Hfo Ha0.
assert (Hsp2 : xa 2 = spZ regs) by reflexivity.
assert (HB : base_val EA (Some 2%nat) = spZ regs) by (cbn [base_val]; unfold EA; rewrite (ew_EV xa xa_range); exact Hsp2).
unfold final_avr in Hfin.
repeat match type of Hfin with _ && _ = true => apply andb_prop in Hfin as [Hfin ?X] end.
rename Hfin into Hpc. apply Z.eqb_eq in Hpc.
destruct (ss_resv ssf) eqn:Hrv; [discriminate|].
match goal with H : sv_eqb (sr_get _ 1) _ = true |- _ => apply sv_eqb_eq in H; rename H into R1 end.
match goal with H : sv_eqb (sr_get _ 2) _ = true |- _ => apply sv_eqb_eq in H; rename H into R2 end.
match goal with H : sv_eqb (sr_get _ 8) _ = true |- _ => apply sv_eqb_eq in H; rename H into R8 end.
match goal with H : sv_eqb (sr_get _ 9) _ = true |- _ => apply sv_eqb_eq in H; rename H into R9 end.
match goal with H : sv_eqb (sr_get _ 10) a0 = true |- _ => rename H into R10 end. apply sv_eqb_eq in R10.
match goal with H : forallb _ _ = true |- _ => rename H into RC end.
pose proof HSf as HSf'. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (st_ok_reg src0segs EA ssf msf 1 HSf) as G1. rewrite R1, dena in G1 by (unfold xa; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_avend | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xa aRA + 0) with rav by (unfold xa; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf') as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr' _]; subst. destruct Hr' as (_ & _ & Hw1 & _).
cbn [avframe r_base r_wlo r_whi] in Hw1. rewrite HB in Hw1.
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr).
  destruct Hm0 as [Hm0|Hm0]; rewrite Hm0 in Hr; destruct Hr as [<- | []]; cbn [avframe r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 10 HSf'); exact Ha0|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 2 HSf'), R2, dena by (rewrite Hsp2; lia); rewrite Hsp2; reflexivity|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 8 HSf'), R8, dena by (unfold xa; cbn; lia); unfold xa; cbn; rewrite Z.add_0_r; reflexivity|].
split; [rewrite (st_ok_reg src0segs EA ssf msf 9 HSf'), R9, dena by (unfold xa; cbn; lia); unfold xa; cbn; rewrite Z.add_0_r; reflexivity|].
intros i Hi. rewrite forallb_forall in RC. pose proof (RC i Hi) as Ri. apply sv_eqb_eq in Ri.
rewrite (st_ok_reg src0segs EA ssf msf _ HSf'), Ri, dena by (pose proof (xa_range i); lia). rewrite Z.add_0_r.
apply rega. unfold callee_rest in Hi. cbn in Hi. lia.
Qed.
(* posix_memalign returned 0: av_malloc returns the word at sp+8 *)
Theorem av1_SR : m_halted md = None -> m_vm_lazy md = [] ->
  getr regs 10 = Z_to_bv 64 0 -> bytes_are mem (spZ regs + 8) 8 pv ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AV_RET) mem (seg_rom src0segs)) md) (Qavr pv).
Proof.
intros Hh Hl H10 B8.
assert (HS : st_ok src0segs EA ss_av1 (mkst regs (Z_to_bv 64 AV_RET) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_av1 resv_denot].
  repeat (split; [reflexivity|]). split.
  - intros r. destruct (decide (r = 10%bv)) as [->|Hne].
    + rewrite sr_get_set_same by reflexivity. rewrite H10. reflexivity.
    + rewrite sr_get_set_other by exact Hne. apply av_regs_ok.
  - split.
    + split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
      apply (frame_ok _ pv); try assumption; [rewrite (U_off0 xa xa_range); reflexivity | lia].
    + split; [exact av_facts_ok | cbn; tauto]. }
destruct run_av1_ok as (Hst & Hfin & Hmem).
destruct run_av1 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_av1 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AV_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
apply (av_tail ss_av1 ssf msf (SOff aP 0) pv Hh Hl (or_introl eq_refl) eq_refl HSf Hfin (ex_intro _ _ Hmem) Hfo).
rewrite dena by (unfold xa; cbn; lia). unfold xa; cbn. rewrite Z.add_0_r. reflexivity.
Qed.
(* posix_memalign returned an error: sp+8 still holds 0, av_malloc stores 0 there again and returns 0 *)
Theorem av0_SR : m_halted md = None -> m_vm_lazy md = [] ->
  getr regs 10 <> Z_to_bv 64 0 -> bytes_are mem (spZ regs + 8) 8 0 ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 AV_RET) mem (seg_rom src0segs)) md) (Qavr 0).
Proof.
intros Hh Hl H10 B8.
assert (HS : st_ok src0segs EA ss_av0 (mkst regs (Z_to_bv 64 AV_RET) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_av0 resv_denot].
  repeat (split; [reflexivity|]). split.
  - exact av_regs_ok.
  - split.
    + split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
      apply (frame_ok (SLit 0) 0 mem); try assumption; [reflexivity | lia].
    + split; [exact av_facts_ok|]. split; [| cbn; tauto]. cbn [conds_ok]. split; [| exact I].
      unfold acond_ok. cbn [ac_c ac_a ac_b]. rewrite YO0c.branch_ne. rewrite dena by (pose proof (xa_range 10); lia).
      rewrite Z.add_0_r, (rega 10) by lia. change (bv_unsigned (sv_denot EA (SLit 0))) with 0.
      destruct (Z.eqb_spec (bv_unsigned (getr regs (nat_to_reg 10))) 0) as [E|E]; [|reflexivity].
      exfalso. apply H10. apply bv_eq. exact E. }
destruct run_av0_ok as (Hst & Hfin & Hmem).
destruct run_av0 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_av0 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AV_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
apply (av_tail ss_av0 ssf msf (SLit 0) 0 Hh Hl (or_intror eq_refl) eq_refl HSf Hfin (ex_intro _ _ Hmem) Hfo).
reflexivity.
Qed.
End d.
Print Assumptions av1_SR.
Print Assumptions av0_SR.

End NativeWorldImage.

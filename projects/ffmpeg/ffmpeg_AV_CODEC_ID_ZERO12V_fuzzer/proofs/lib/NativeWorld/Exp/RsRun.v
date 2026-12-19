From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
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
(* av_refstruct_alloc_ext_c(size, 0, opaque, free_cb) (0x9c558): entry to av_malloc(size + 32); from its return, the
   RefCount header stored, the frame restored, to the tail jump into memset(obj, 0, size). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BaRun.
Open Scope Z_scope.

Definition aS3 := 70%nat.
Definition RS_ENTRY : Z := CA_export_av_refstruct_alloc_ext_c. Definition RS_R1 : Z := CA_export_av_refstruct_alloc_ext_c_p40. Definition RS_JR : Z := CA_export_av_refstruct_alloc_ext_c_p90.
Definition RSGOT : Z := CA_rs_free_got.   (* the GOT word the RefCount's free function is loaded from *)
Definition rsf : nat * afact := (10%nat, mkAF 0 2147483615 0).
Definition r1_stk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0 cs.
Definition r1_cs : list chunk := [mkChunk (-40) (CVal 8 (SOff 19 0)); mkChunk (-32) (CVal 8 (SOff 18 0)); mkChunk (-24) (CVal 8 (SOff 9 0));
  mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition ss_r1 : sstate := mkSS RS_ENTRY regs_init [r1_stk []] None (mkFacts [spf; rsf] [] []).
Definition run_r1 := sym_run_toB src0segs src0tbl 200 AVE ss_r1.
Definition l_r1 : list (reg * sv) := [(1%bv, SLit RS_R1); (2%bv, SOff 2 (-48)); (8%bv, SOff 10 0); (9%bv, SOff 13 0); (10%bv, SOff 10 32);
  (18%bv, SOff 12 0); (19%bv, SOff 11 0)].
Definition rest19 : list nat := [3; 4; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Lemma rest19_rest : forall i, In i rest19 -> In i callee_rest.
Proof. intros i H. unfold rest19, callee_rest in *. cbn [In] in *. intuition. Qed.
Lemma rest_19 : forall i, In i callee_rest -> i = 18%nat \/ i = 19%nat \/ In i rest19.
Proof. intros i H. unfold rest19, callee_rest in *. cbn [In] in *. intuition. Qed.
Lemma run_r1_ok : snd run_r1 = RS_running /\ ck (fst run_r1) AVE l_r1 rest19 = true /\ ss_mem (fst run_r1) = [r1_stk r1_cs].
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition r2_blk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 10%nat) 0 32 0 32 cs.
Definition r2_cs : list chunk := [mkChunk 24 (CVal 8 (SOff aF 0)); mkChunk 16 (CVal 8 (SOff 9 0)); mkChunk 8 (CVal 8 (SOff 18 0)); mkChunk 0 (CVal 8 (SLit 1))].
Definition r2_got : YP09.region := YP09.mkRegion None RSGOT (RSGOT + 8) 0 0 [mkChunk RSGOT (CVal 8 (SOff aF 0))].
Definition r2_frame : YP09.region := YP09.mkRegion (Some 2%nat) 8 48 8 48
  [mkChunk 8 (CVal 8 (SOff aS3 0)); mkChunk 16 (CVal 8 (SOff aS2 0)); mkChunk 24 (CVal 8 (SOff aS1 0)); mkChunk 32 (CVal 8 (SOff aS0 0)); mkChunk 40 (CVal 8 (SOff aRA 0))].
Definition ss_r2 : sstate := mkSS RS_R1 (sr_set regs_init 19 (SLit 0)) [r2_blk []; r2_got; r2_frame] None (mkFacts [spf; pf10] [] []).
Definition run_r2 := sym_run_toB src0segs src0tbl 200 RS_JR ss_r2.
Definition l_r2 : list (reg * sv) := [(1%bv, SOff aRA 0); (2%bv, SOff 2 48); (6%bv, SLit (CA_memset - (1152))); (8%bv, SOff aS0 0); (9%bv, SOff aS1 0);
  (10%bv, SOff 10 32); (11%bv, SLit 0); (12%bv, SOff 8 0); (18%bv, SOff aS2 0); (19%bv, SOff aS3 0)].
Lemma run_r2_ok : snd run_r2 = RS_running /\ ck (fst run_r2) RS_JR l_r2 rest19 = true /\ ss_mem (fst run_r2) = [r2_blk r2_cs; r2_got; r2_frame].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* ---------- av_refstruct_unref(objp) with *objp == NULL (0x9c608): entry straight to its ret ---------- *)
Definition RU_ENTRY : Z := CA_export_av_refstruct_unref. Definition RU_END : Z := CA_export_av_refstruct_unref_pe0.
Definition u_stk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0 cs.
Definition u_cs : list chunk := [mkChunk (-24) (CVal 8 (SOff 9 0)); mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition u_cell : YP09.region := YP09.mkRegion (Some 10%nat) 0 8 0 0 [mkChunk 0 (CVal 8 (SLit 0))].
Definition ss_u : sstate := mkSS RU_ENTRY regs_init [u_stk []; u_cell] None (mkFacts [spf; pf10] [] []).
Definition run_u := sym_run_toB src0segs src0tbl 200 RU_END ss_u.
Definition l_u : list (reg * sv) := [(1%bv, SOff 1 0); (2%bv, SOff 2 0); (8%bv, SOff 8 0); (9%bv, SOff 9 0); (10%bv, SOff 10 0)].
Lemma run_u_ok : snd run_u = RS_running /\ ck (fst run_u) RU_END l_u callee_rest = true /\ ss_mem (fst run_u) = [u_stk u_cs; u_cell].
Proof. vm_compute. repeat split; reflexivity. Qed.
Section b2. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_ruend : fetch_word src0segs (Z_to_bv 64 RU_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b2.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_rsjr : fetch_word src0segs (Z_to_bv 64 RS_JR) = Some (0x48030067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x48030067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_rsjr : forall regs mem rom, getr regs 6 = Z_to_bv 64 (CA_memset - (1152)) ->
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 RS_JR) mem rom) = MachineOk (mkst regs (Z_to_bv 64 MSET) mem rom).
Proof.
intros regs mem rom H6.
rewrite (step_jalr_x0 src0segs regs (Z_to_bv 64 RS_JR) mem rom (0x48030067%bv : bv 32) 6 (1152%bv : bv 12) (Z_to_bv 64 (CA_memset - (1152))) fetch_rsjr); [| vm_compute; reflexivity | vm_refl_bv | exact H6].
replace (v_jalr (Z_to_bv 64 (CA_memset - (1152))) (bv_signed (1152%bv : bv 12))) with (Z_to_bv 64 MSET) by (apply bv_eq; vm_compute; reflexivity).
reflexivity.
Qed.
End b.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (rav s0v s1v s2v s3v fv : Z).
Hypothesis Hvals : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= s2v < 2 ^ 64 /\ 0 <= s3v < 2 ^ 64 /\ 0 <= fv < 2 ^ 64.
Definition xa (i : nat) : Z :=
  if Nat.eqb i aRA then rav else if Nat.eqb i aS0 then s0v else if Nat.eqb i aS1 then s1v else if Nat.eqb i aF then fv
  else if Nat.eqb i aS2 then s2v else if Nat.eqb i aS3 then s3v else bv_unsigned (getr regs (nat_to_reg i)).
Lemma xa_range : forall i, 0 <= xa i < 2 ^ 64.
Proof.
intros i. unfold xa. destruct (Nat.eqb i aRA); [lia|]. destruct (Nat.eqb i aS0); [lia|].
destruct (Nat.eqb i aS1); [lia|]. destruct (Nat.eqb i aF); [lia|]. destruct (Nat.eqb i aS2); [lia|]. destruct (Nat.eqb i aS3); [lia|]. apply bv_unsigned_in_range.
Qed.
Lemma rega i : (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xa.
assert (Nat.eqb i aRA = false) as -> by (apply Nat.eqb_neq; unfold aRA; lia).
assert (Nat.eqb i aS0 = false) as -> by (apply Nat.eqb_neq; unfold aS0; lia).
assert (Nat.eqb i aS1 = false) as -> by (apply Nat.eqb_neq; unfold aS1; lia).
assert (Nat.eqb i aF = false) as -> by (apply Nat.eqb_neq; unfold aF; lia).
assert (Nat.eqb i aS2 = false) as -> by (apply Nat.eqb_neq; unfold aS2; lia).
assert (Nat.eqb i aS3 = false) as -> by (apply Nat.eqb_neq; unfold aS3; lia). apply Z_to_bv_bv_unsigned.
Qed.
Let EA : env := EV xa.
Lemma dena i z : 0 <= xa i + z < 2 ^ 64 -> sv_denot EA (SOff i z) = Z_to_bv 64 (xa i + z).
Proof. intros H. cbn [sv_denot]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.
Lemma den0 i : sv_denot EA (SOff i 0) = Z_to_bv 64 (xa i).
Proof. rewrite dena by (pose proof (xa_range i); lia). rewrite Z.add_0_r. reflexivity. Qed.
Lemma b_regs_ok : forall r : reg, getr regs r = sv_denot EA (sr_get regs_init r).
Proof.
intros r. unfold sr_get. pose proof (u5_range r) as Hr5. destruct (bv_eqb r 0) eqn:Eq.
- unfold getr. rewrite Eq. reflexivity.
- assert (Hr0 : bv_unsigned r <> 0).
  { intros Z0. assert (r = 0%bv) as -> by (apply bv_eq; exact Z0). rewrite bv_eqb_refl in Eq. discriminate. }
  unfold ridx. rewrite nth_regs_init by lia. rewrite den0.
  rewrite rega by lia. rewrite nat_to_reg_ridx. reflexivity.
Qed.
Lemma HB2 : base_val EA (Some 2%nat) = spZ regs.
Proof. cbn [base_val]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.
Definition pv : Z := bv_unsigned (getr regs 10).
Lemma HB10 : base_val EA (Some 10%nat) = pv.
Proof. cbn [base_val]. unfold EA. rewrite (ew_EV xa xa_range). reflexivity. Qed.
Lemma chunk_bytes : forall (m : word -> option byte) base off (e : sv) v, 0 <= v < 2 ^ 64 -> sv_denot EA e = Z_to_bv 64 v ->
  chunk_ok src0segs EA m base (mkChunk off (CVal 8 e)) -> bytes_are m (base + off) 8 v.
Proof.
intros m base off e v Hv He C k Hk. destruct (C (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2). cbn [c_off c_val cbyte] in Hb1, Hb2.
injection Hb1 as <-. rewrite Hb2. rewrite He. unfold byte_of_word, le_byte. rewrite u64_lit by exact Hv. rewrite Z_to_bv8_mod.
rewrite (Z.mod_small v) by (cbn; lia). reflexivity.
Qed.
Lemma atoms_sp : spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> afact_ok EA (fst spf) (snd spf).
Proof.
intros Hsp. unfold afact_ok, spf. cbn [fst snd af_lo af_hi af_al2]. rewrite !(ew_EV xa xa_range). change (xa 2) with (spZ regs). change (2 ^ 4) with 16. lia.
Qed.
Lemma atoms_p : 4096 <= pv <= 2 ^ 47 -> afact_ok EA (fst pf10) (snd pf10).
Proof.
intros Hp. unfold afact_ok, pf10. cbn [fst snd af_lo af_hi af_al2]. rewrite !(ew_EV xa xa_range). change (xa 10) with pv. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia.
Qed.
(* reading a checked final state *)
Lemma ck_pc : forall ss pc l rest, ck ss pc l rest = true -> ss_pc ss = pc /\ ss_resv ss = None.
Proof. intros ss pc l rest H. unfold ck in H. repeat (apply andb_prop in H as [H ?]). apply Z.eqb_eq in H. split; [exact H|]. destruct (ss_resv ss); [discriminate | reflexivity]. Qed.
Lemma ck_reg : forall ss ms pc l rest r e, ck ss pc l rest = true -> st_ok src0segs EA ss ms -> In (r, e) l -> getr (ms_regs ms) r = sv_denot EA e.
Proof.
intros ss ms pc l rest r e H HS Hin. unfold ck in H. repeat (apply andb_prop in H as [H ?]).
match goal with X : forallb _ l = true |- _ => rewrite forallb_forall in X; pose proof (X _ Hin) as Q end. cbn [fst snd] in Q. apply sv_eqb_eq in Q.
rewrite (st_ok_reg src0segs EA ss ms r HS), Q. reflexivity.
Qed.
Lemma ck_rest : forall ss ms pc l rest i, ck ss pc l rest = true -> st_ok src0segs EA ss ms -> In i rest -> (i < 32)%nat ->
  getr (ms_regs ms) (nat_to_reg i) = getr regs (nat_to_reg i).
Proof.
intros ss ms pc l rest i H HS Hin Hi. unfold ck in H. repeat (apply andb_prop in H as [H ?]).
match goal with X : forallb _ rest = true |- _ => rewrite forallb_forall in X; pose proof (X _ Hin) as Q end. apply sv_eqb_eq in Q.
rewrite (st_ok_reg src0segs EA ss ms _ HS), Q, den0. apply rega. exact Hi.
Qed.
Lemma rest_lt : forall i, In i callee_rest -> (i < 32)%nat.
Proof. intros i H. unfold callee_rest in H. cbn in H. lia. Qed.
Lemma xa_lo : forall i, (i < 32)%nat -> xa i = bv_unsigned (getr regs (nat_to_reg i)).
Proof.
intros i Hi. unfold xa.
assert (Nat.eqb i aRA = false) as -> by (apply Nat.eqb_neq; unfold aRA; lia).
assert (Nat.eqb i aS0 = false) as -> by (apply Nat.eqb_neq; unfold aS0; lia).
assert (Nat.eqb i aS1 = false) as -> by (apply Nat.eqb_neq; unfold aS1; lia).
assert (Nat.eqb i aF = false) as -> by (apply Nat.eqb_neq; unfold aF; lia).
assert (Nat.eqb i aS2 = false) as -> by (apply Nat.eqb_neq; unfold aS2; lia).
assert (Nat.eqb i aS3 = false) as -> by (apply Nat.eqb_neq; unfold aS3; lia). reflexivity.
Qed.
Lemma lit64 : forall z, sv_denot EA (SLit z) = Z_to_bv 64 z. Proof. reflexivity. Qed.
Lemma xa_reg : forall i, (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i). Proof. exact rega. Qed.


(* ---------- (1) entry to av_malloc(size + 32) ---------- *)
Definition Qr1 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 AVE) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 RS_R1 /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 48) /\
  getr regs1 8 = getr regs 10 /\ getr regs1 9 = getr regs 13 /\ getr regs1 10 = Z_to_bv 64 (pv + 32) /\
  getr regs1 18 = getr regs 12 /\ getr regs1 19 = getr regs 11 /\
  (forall i, In i rest19 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 48 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs + -40) 8 (xa 19) /\ bytes_are mem1 (spZ regs + -32) 8 (xa 18) /\
  bytes_are mem1 (spZ regs + -24) 8 (xa 9) /\ bytes_are mem1 (spZ regs + -16) 8 (xa 8) /\ bytes_are mem1 (spZ regs + -8) 8 (xa 1).
Theorem r1_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> 0 <= pv <= 2147483615 ->
  (forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem a) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 RS_ENTRY) mem (seg_rom src0segs)) md) Qr1.
Proof.
intros Hh Hl Hsp Hp Hw. pose proof HB2 as HB.
assert (HS : st_ok src0segs EA ss_r1 (mkst regs (Z_to_bv 64 RS_ENTRY) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_r1 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [r1_stk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | split; [|exact I]].
    unfold afact_ok, rsf. cbn [fst snd af_lo af_hi af_al2]. rewrite !(ew_EV xa xa_range). change (xa 10) with pv. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia. }
destruct run_r1_ok as (Hst & Hfin & Hmem).
destruct run_r1 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_r1 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVE EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc. apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst. destruct Hstk1 as (_ & _ & Hw1 & Hc1).
cbn [r1_stk r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1. unfold r1_cs in Hc1.
inversion Hc1 as [|? ? C40 Hc2]; subst. inversion Hc2 as [|? ? C32 Hc3]; subst. inversion Hc3 as [|? ? C24 Hc4]; subst.
inversion Hc4 as [|? ? C16 Hc5]; subst. inversion Hc5 as [|? ? C8 _]; subst.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 13 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 10) with pv; lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 18%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 12 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 19%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 11 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i (rest19_rest i Hi)))|].
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_r1 In] in Hr.
  destruct Hr as [<- | []]; cbn [r1_stk r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [apply (chunk_bytes _ _ _ (SOff 19 0)); [apply xa_range | apply den0 | exact C40]|].
split; [apply (chunk_bytes _ _ _ (SOff 18 0)); [apply xa_range | apply den0 | exact C32]|].
split; [apply (chunk_bytes _ _ _ (SOff 9 0)); [apply xa_range | apply den0 | exact C24]|].
split; [apply (chunk_bytes _ _ _ (SOff 8 0)); [apply xa_range | apply den0 | exact C16]|].
apply (chunk_bytes _ _ _ (SOff 1 0)); [apply xa_range | apply den0 | exact C8].
Qed.
(* ---------- (2) the header, the frame restored, the jump into memset ---------- *)
Definition Qr2 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 MSET) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 rav /\ getr regs1 2 = Z_to_bv 64 (spZ regs + 48) /\ getr regs1 8 = Z_to_bv 64 s0v /\ getr regs1 9 = Z_to_bv 64 s1v /\
  getr regs1 18 = Z_to_bv 64 s2v /\ getr regs1 19 = Z_to_bv 64 s3v /\
  getr regs1 10 = Z_to_bv 64 (pv + 32) /\ getr regs1 11 = Z_to_bv 64 0 /\ getr regs1 12 = getr regs 8 /\
  (forall i, In i rest19 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (pv <= bv_unsigned x < pv + 32) -> ~ (spZ regs + 8 <= bv_unsigned x < spZ regs + 48) -> mem1 x = mem x) /\
  (forall a, pv <= a < pv + 32 -> writable_at src0segs mem1 a) /\
  (forall a, spZ regs + 8 <= a < spZ regs + 48 -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (pv + 0) 8 1 /\ bytes_are mem1 (pv + 8) 8 (xa 18) /\ bytes_are mem1 (pv + 16) 8 (xa 9) /\ bytes_are mem1 (pv + 24) 8 fv.
Theorem r2_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> 4096 <= pv <= 2 ^ 47 -> pv + 32 <= spZ regs + 8 ->
  getr regs 19 = Z_to_bv 64 0 ->
  (forall a, pv <= a < pv + 32 -> writable_at src0segs mem a) ->
  (forall a, spZ regs + 8 <= a < spZ regs + 48 -> writable_at src0segs mem a) ->
  bytes_are mem RSGOT 8 fv -> pv + 32 <= RSGOT \/ RSGOT + 8 <= pv ->
  bytes_are mem (spZ regs + 8) 8 s3v -> bytes_are mem (spZ regs + 16) 8 s2v -> bytes_are mem (spZ regs + 24) 8 s1v ->
  bytes_are mem (spZ regs + 32) 8 s0v -> bytes_are mem (spZ regs + 40) 8 rav ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 RS_R1) mem (seg_rom src0segs)) md) Qr2.
Proof.
intros Hh Hl Hsp Hp Hdis H19 Hwb Hwf Hf Hdg B8 B16 B24 B32 B40. pose proof HB10 as HB. pose proof HB2 as HBs.
assert (HS : st_ok src0segs EA ss_r2 (mkst regs (Z_to_bv 64 RS_R1) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_r2 resv_denot].
  repeat (split; [reflexivity|]). split.
  { intros r. destruct (decide (r = 19%bv)) as [->|Hne].
    - rewrite sr_get_set_same by reflexivity. rewrite H19. reflexivity.
    - rewrite sr_get_set_other by exact Hne. apply b_regs_ok. }
  split.
  - split; [reflexivity|]. split.
    + apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
      * apply region_ok_intro; cbn [r2_blk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hwb; lia | apply Forall_nil].
      * apply region_ok_intro; cbn [r2_got r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; unfold RSGOT; [lia | lia | intros o Ho; lia |].
        apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val xa mem 0 CA_rs_free_got 8 (SOff aF 0) fv); [rewrite (U_off0 xa xa_range); reflexivity | cbn; lia | exact Hf].
      * apply region_ok_intro; cbn [r2_frame r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HBs; [lia | lia | intros o Ho; apply Hwf; lia |].
        repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xa xa_range) | | ]);
          first [ unfold xa; cbn; lia | unfold xa; cbn; assumption ].
    + cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [r2_blk r2_got r2_frame r_base r_lo r_hi]. rewrite HB, HBs. cbn [base_val]. unfold RSGOT in *. repeat split; lia.
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | split; [exact (atoms_p Hp) | exact I]]. }
destruct run_r2_ok as (Hst & Hfin & Hmem).
destruct run_r2 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_r2 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 RS_JR EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (ck_reg _ _ _ _ _ 6%bv _ Hfin HSf ltac:(cbn; tauto)) as G6. rewrite lit64 in G6.
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply (step_rsjr _ _ _ G6) |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 Hok2]; subst. inversion Hok2 as [|? ? _ Hok3]; subst. inversion Hok3 as [|? ? Hr3 _]; subst.
destruct Hr1 as (_ & _ & Hw1 & Hc1). destruct Hr3 as (_ & _ & Hw3 & _).
cbn [r2_blk r2_frame r_base r_wlo r_whi r_chunks] in Hw1, Hc1, Hw3. rewrite HB in Hw1, Hc1. rewrite HBs in Hw3. unfold r2_cs in Hc1.
inversion Hc1 as [|? ? C24 Hc2]; subst. inversion Hc2 as [|? ? C16 Hc3]; subst. inversion Hc3 as [|? ? C8 Hc4]; subst. inversion Hc4 as [|? ? C0 _]; subst.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 18%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 19%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 10) with pv; lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 11%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 12%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i (rest19_rest i Hi)))|].
split.
{ intros x Hx1 Hx2. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_r2 In] in Hr.
  destruct Hr as [<- | [<- | [<- | []]]]; cbn [r2_blk r2_got r2_frame r_base r_wlo r_whi] in Hxr; rewrite ?HB, ?HBs in Hxr; cbn [base_val] in Hxr; lia. }
split; [intros a Ha; replace a with (pv + (a - pv)) by lia; apply Hw1; lia|].
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw3; lia|].
split; [apply (chunk_bytes _ _ _ (SLit 1)); [lia | reflexivity | exact C0]|].
split; [apply (chunk_bytes _ _ _ (SOff 18 0)); [apply xa_range | apply den0 | exact C8]|].
split; [apply (chunk_bytes _ _ _ (SOff 9 0)); [apply xa_range | apply den0 | exact C16]|].
apply (chunk_bytes _ _ _ (SOff aF 0)); [unfold xa; cbn; lia | apply den0 | exact C24].
Qed.
(* ---------- av_refstruct_unref, NULL ---------- *)
Definition Qu (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom src0segs)) md /\
  (forall x : word, ~ (spZ regs - 32 <= bv_unsigned x < spZ regs) -> mem' x = mem x) /\
  (forall a, spZ regs - 32 <= a < spZ regs -> writable_at src0segs mem' a) /\
  getr regs' 2 = getr regs 2 /\ getr regs' 8 = getr regs 8 /\ getr regs' 9 = getr regs 9 /\ getr regs' 10 = getr regs 10 /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)).
Theorem u_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> 4096 <= pv <= 2 ^ 47 ->
  pv + 8 <= spZ regs - 32 \/ spZ regs <= pv ->
  (forall a, spZ regs - 32 <= a < spZ regs -> writable_at src0segs mem a) ->
  bytes_are mem (pv + 0) 8 0 -> Hoare.ret_ok (getr regs 1) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 RU_ENTRY) mem (seg_rom src0segs)) md) Qu.
Proof.
intros Hh Hl Hsp Hp Hdis Hw Hz Hret. pose proof HB10 as HB. pose proof HB2 as HBs.
assert (HS : st_ok src0segs EA ss_u (mkst regs (Z_to_bv 64 RU_ENTRY) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_u resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split.
    + apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      * apply region_ok_intro; cbn [u_stk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HBs; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
      * apply region_ok_intro; cbn [u_cell r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; lia |].
        apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val xa mem pv 0 8 (SLit 0) 0); [reflexivity | cbn; lia | exact Hz].
    + cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [u_stk u_cell r_base r_lo r_hi]. rewrite HB, HBs. repeat split; lia.
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | split; [exact (atoms_p Hp) | exact I]]. }
destruct run_u_ok as (Hst & Hfin & Hmem).
destruct run_u as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_u in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 RU_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)) as G1. rewrite den0 in G1.
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_ruend | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0. unfold Hoare.ret_ok in Hret.
replace (Z_to_bv 64 (xa 1)) with (getr regs 1) by (symmetry; exact (rega 1 ltac:(lia))). rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 _]; subst. destruct Hr1 as (_ & _ & Hw1 & _).
cbn [u_stk r_base r_wlo r_whi] in Hw1. rewrite HBs in Hw1.
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_u In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [u_stk u_cell r_base r_wlo r_whi] in Hxr; rewrite ?HB, ?HBs in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 2 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 9 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
intros i Hi. exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i Hi)).
Qed.
End d.
Print Assumptions r2_SR.
Print Assumptions u_SR.

End NativeWorldImage.

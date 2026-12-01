From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import AllocationSites.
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
(* av_buffer_alloc(n) (0x9ba28, av_buffer_create inlined): its four straight-line runs.
   (1) entry to the av_malloc call; (2) from its return to av_mallocz(48); (3) from that return, the AVBuffer fields
   stored, to av_mallocz(24); (4) from that return, the AVBufferRef fields stored, to the ret. *)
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

Definition aRA := 64%nat. Definition aS0 := 65%nat. Definition aS1 := 66%nat. Definition aS2 := 68%nat. Definition aF := 69%nat.
Definition BA_ENTRY : Z := CA_av_buffer_alloc.
Definition BA_R1 : Z := (CA_av_buffer_alloc + 0x20). Definition BA_R2 : Z := (CA_av_buffer_alloc + 0x34). Definition BA_R3 : Z := (CA_av_buffer_alloc + 0x68). Definition BA_END : Z := (CA_av_buffer_alloc + 0xa4).
Definition FREEP : Z := CA_buffer_default_free_got.   (* the GOT word av_buffer_alloc loads av_buffer_default_free from *)
Definition AVE : Z := CA_av_malloc.      (* av_malloc *)
Definition spf : nat * afact := (2%nat, mkAF (CEIL_MIN + 8192) (2 ^ 63 - 1) 4).
Definition pf10 : nat * afact := (10%nat, mkAF 4096 (2 ^ 47) 0).
Definition ck (ss : sstate) (pc : Z) (l : list (reg * sv)) (rest : list nat) : bool :=
  (ss_pc ss =? pc) && match ss_resv ss with None => true | Some _ => false end &&
  forallb (fun p => sv_eqb (sr_get (ss_regs ss) (fst p)) (snd p)) l &&
  forallb (fun i => sv_eqb (sr_get (ss_regs ss) (nat_to_reg i)) (SOff i 0)) rest.
(* (1) *)
Definition b1_stk : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0 [].
Definition b1_stk' : YP09.region := YP09.mkRegion (Some 2%nat) (-48) 0 (-48) 0
  [mkChunk (-40) (CVal 8 (SLit 0)); mkChunk (-32) (CVal 8 (SOff 18 0)); mkChunk (-24) (CVal 8 (SOff 9 0));
   mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition ss_b1 : sstate := mkSS BA_ENTRY regs_init [b1_stk] None (mkFacts [spf] [] []).
Definition run_b1 := sym_run_toB src0segs src0tbl 200 AVE ss_b1.
Definition l_b1 : list (reg * sv) := [(1%bv, SLit BA_R1); (2%bv, SOff 2 (-48)); (8%bv, SOff 10 0); (10%bv, SOff 10 0)].
Lemma run_b1_ok : snd run_b1 = RS_running /\ ck (fst run_b1) AVE l_b1 callee_rest = true /\ ss_mem (fst run_b1) = [b1_stk'].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* (2) *)
Definition b2_slot : YP09.region := YP09.mkRegion (Some 2%nat) 8 16 8 16 [].
Definition ss_b2 : sstate := mkSS BA_R1 regs_init [b2_slot] None (mkFacts [spf; pf10] [] []).
Definition run_b2 := sym_run_toB src0segs src0tbl 200 AVZ_ENTRY ss_b2.
Definition l_b2 : list (reg * sv) := [(1%bv, SLit BA_R2); (2%bv, SOff 2 0); (8%bv, SOff 8 0); (10%bv, SLit 48); (18%bv, SOff 10 0)].
Definition b2_slot' : YP09.region := YP09.mkRegion (Some 2%nat) 8 16 8 16 [mkChunk 8 (CVal 8 (SOff 10 0))].
Lemma run_b2_ok : snd run_b2 = RS_running /\ ck (fst run_b2) AVZ_ENTRY l_b2 rest17 = true /\ ss_mem (fst run_b2) = [b2_slot'].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* (3) *)
Definition b3_blk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 10%nat) 0 48 0 48 cs.
Definition b3_free : YP09.region := YP09.mkRegion None FREEP (FREEP + 8) 0 0 [mkChunk FREEP (CVal 8 (SOff aF 0))].
Definition b3_cs : list chunk :=
  [mkChunk 40 (CVal 4 (SLit 0)); mkChunk 32 (CVal 8 (SLit 0)); mkChunk 24 (CVal 8 (SOff aF 0)); mkChunk 16 (CVal 4 (SLit 1));
   mkChunk 8 (CVal 8 (SOff 8 0)); mkChunk 0 (CVal 8 (SOff 18 0))].
Definition ss_b3 : sstate := mkSS BA_R2 regs_init [b3_blk []; b3_free] None (mkFacts [pf10] [] []).
Definition run_b3 := sym_run_toB src0segs src0tbl 200 AVZ_ENTRY ss_b3.
Definition l_b3 : list (reg * sv) := [(1%bv, SLit BA_R3); (2%bv, SOff 2 0); (8%bv, SOff 8 0); (9%bv, SOff 10 0); (10%bv, SLit 24); (18%bv, SOff 18 0)].
Lemma run_b3_ok : snd run_b3 = RS_running /\ ck (fst run_b3) AVZ_ENTRY l_b3 rest17 = true /\ ss_mem (fst run_b3) = [b3_blk b3_cs; b3_free].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* (4) *)
Definition b4_blk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 10%nat) 0 24 0 24 cs.
Definition b4_cs : list chunk := [mkChunk 16 (CVal 8 (SOff 8 0)); mkChunk 8 (CVal 8 (SOff 18 0)); mkChunk 0 (CVal 8 (SOff 9 0))].
Definition b4_frame : YP09.region := YP09.mkRegion (Some 2%nat) 16 48 16 48
  [mkChunk 16 (CVal 8 (SOff aS2 0)); mkChunk 24 (CVal 8 (SOff aS1 0)); mkChunk 32 (CVal 8 (SOff aS0 0)); mkChunk 40 (CVal 8 (SOff aRA 0))].
Definition ss_b4 : sstate := mkSS BA_R3 regs_init [b4_blk []; b4_frame] None (mkFacts [spf; pf10] [] []).
Definition run_b4 := sym_run_toB src0segs src0tbl 200 BA_END ss_b4.
Definition l_b4 : list (reg * sv) := [(1%bv, SOff aRA 0); (2%bv, SOff 2 48); (8%bv, SOff aS0 0); (9%bv, SOff aS1 0); (10%bv, SOff 10 0); (18%bv, SOff aS2 0)].
Lemma run_b4_ok : snd run_b4 = RS_running /\ ck (fst run_b4) BA_END l_b4 rest17 = true /\ ss_mem (fst run_b4) = [b4_blk b4_cs; b4_frame].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---------- av_buffer_allocz (0x9bae4): entry to av_buffer_alloc; its return to memset(ref->data, 0, n); back to ret ---------- *)
Definition BZ_ENTRY : Z := CA_av_buffer_allocz. Definition BZ_R1 : Z := (CA_av_buffer_allocz + 0x18). Definition BZ_MSET : Z := (CA_av_buffer_allocz + 0x34).
Definition BZ_BACK : Z := (CA_av_buffer_allocz + 0x38). Definition BZ_END : Z := (CA_av_buffer_allocz + 0x4c).
Definition g1_stk (cs : list chunk) : YP09.region := YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0 cs.
Definition g1_cs : list chunk := [mkChunk (-24) (CVal 8 (SOff 9 0)); mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition ss_g1 : sstate := mkSS BZ_ENTRY regs_init [g1_stk []] None (mkFacts [spf] [] []).
Definition run_g1 := sym_run_toB src0segs src0tbl 200 BA_ENTRY ss_g1.
Definition l_g1 : list (reg * sv) := [(1%bv, SLit BZ_R1); (2%bv, SOff 2 (-32)); (8%bv, SOff 10 0); (10%bv, SOff 10 0)].
Lemma run_g1_ok : snd run_g1 = RS_running /\ ck (fst run_g1) BA_ENTRY l_g1 callee_rest = true /\ ss_mem (fst run_g1) = [g1_stk g1_cs].
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition g2_blk : YP09.region := YP09.mkRegion (Some 10%nat) 8 16 8 16 [mkChunk 8 (CVal 8 (SOff aF 0))].
Definition ss_g2 : sstate := mkSS BZ_R1 regs_init [g2_blk] None (mkFacts [pf10] [] []).
Definition run_g2 := sym_run_toB src0segs src0tbl 200 BZ_MSET ss_g2.
Definition l_g2 : list (reg * sv) := [(1%bv, SLit (CA_memset - (-340))); (2%bv, SOff 2 0); (8%bv, SOff 8 0); (9%bv, SOff 10 0); (10%bv, SOff aF 0);
  (11%bv, SLit 0); (12%bv, SOff 8 0); (18%bv, SOff 18 0)].
Lemma run_g2_ok : snd run_g2 = RS_running /\ ck (fst run_g2) BZ_MSET l_g2 rest17 = true /\ ss_mem (fst run_g2) = [g2_blk].
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition g3_frame : YP09.region := YP09.mkRegion (Some 2%nat) 8 32 8 32
  [mkChunk 8 (CVal 8 (SOff aS1 0)); mkChunk 16 (CVal 8 (SOff aS0 0)); mkChunk 24 (CVal 8 (SOff aRA 0))].
Definition ss_g3 : sstate := mkSS BZ_BACK regs_init [g3_frame] None (mkFacts [spf] [] []).
Definition run_g3 := sym_run_toB src0segs src0tbl 200 BZ_END ss_g3.
Definition l_g3 : list (reg * sv) := [(1%bv, SOff aRA 0); (2%bv, SOff 2 32); (8%bv, SOff aS0 0); (9%bv, SOff aS1 0); (10%bv, SOff 9 0)].
Lemma run_g3_ok : snd run_g3 = RS_running /\ ck (fst run_g3) BZ_END l_g3 callee_rest = true /\ ss_mem (fst run_g3) = [g3_frame].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma fetch_bzend : fetch_word src0segs (Z_to_bv 64 BZ_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma fetch_bzmset : fetch_word src0segs (Z_to_bv 64 BZ_MSET) = Some (0xeac080e7%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0xeac080e7%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma step_bzmset : forall regs mem rom, getr regs 1 = Z_to_bv 64 (CA_memset - (-340)) ->
  RiscvSemantics.step src0segs (mkst regs (Z_to_bv 64 BZ_MSET) mem rom) =
  MachineOk (mkst (regupd regs 1 (Z_to_bv 64 BZ_BACK)) (Z_to_bv 64 MSET) mem rom).
Proof.
intros regs mem rom H1.
rewrite (step_jalr_link src0segs regs (Z_to_bv 64 BZ_MSET) mem rom (0xeac080e7%bv : bv 32) 1 1 (3756%bv : bv 12) (Z_to_bv 64 (CA_memset - (-340))) fetch_bzmset); [| vm_compute; reflexivity | vm_refl_bv | reflexivity | exact H1].
replace (v_addi (Z_to_bv 64 BZ_MSET) 4) with (Z_to_bv 64 BZ_BACK) by (apply bv_eq; vm_compute; reflexivity).
replace (v_jalr (Z_to_bv 64 (CA_memset - (-340))) (bv_signed (3756%bv : bv 12))) with (Z_to_bv 64 MSET) by (apply bv_eq; vm_compute; reflexivity).
reflexivity.
Qed.
Lemma fetch_baend : fetch_word src0segs (Z_to_bv 64 BA_END) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b.

Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (rav s0v s1v s2v fv : Z).
Hypothesis Hvals : 0 <= rav < 2 ^ 64 /\ 0 <= s0v < 2 ^ 64 /\ 0 <= s1v < 2 ^ 64 /\ 0 <= s2v < 2 ^ 64 /\ 0 <= fv < 2 ^ 64.
Definition xa (i : nat) : Z :=
  if Nat.eqb i aRA then rav else if Nat.eqb i aS0 then s0v else if Nat.eqb i aS1 then s1v else if Nat.eqb i aF then fv
  else if Nat.eqb i aS2 then s2v else bv_unsigned (getr regs (nat_to_reg i)).
Lemma xa_range : forall i, 0 <= xa i < 2 ^ 64.
Proof.
intros i. unfold xa. destruct (Nat.eqb i aRA); [lia|]. destruct (Nat.eqb i aS0); [lia|].
destruct (Nat.eqb i aS1); [lia|]. destruct (Nat.eqb i aF); [lia|]. destruct (Nat.eqb i aS2); [lia|]. apply bv_unsigned_in_range.
Qed.
Lemma rega i : (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i).
Proof.
intros Hi. unfold xa.
assert (Nat.eqb i aRA = false) as -> by (apply Nat.eqb_neq; unfold aRA; lia).
assert (Nat.eqb i aS0 = false) as -> by (apply Nat.eqb_neq; unfold aS0; lia).
assert (Nat.eqb i aS1 = false) as -> by (apply Nat.eqb_neq; unfold aS1; lia).
assert (Nat.eqb i aF = false) as -> by (apply Nat.eqb_neq; unfold aF; lia).
assert (Nat.eqb i aS2 = false) as -> by (apply Nat.eqb_neq; unfold aS2; lia). apply Z_to_bv_bv_unsigned.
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
assert (Nat.eqb i aS2 = false) as -> by (apply Nat.eqb_neq; unfold aS2; lia). reflexivity.
Qed.
Lemma lit64 : forall z, sv_denot EA (SLit z) = Z_to_bv 64 z. Proof. reflexivity. Qed.
Lemma xa_reg : forall i, (i < 32)%nat -> Z_to_bv 64 (xa i) = getr regs (nat_to_reg i). Proof. exact rega. Qed.

(* ---------- (1) ---------- *)
Definition Qb1 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 AVE) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 BA_R1 /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 48) /\
  getr regs1 8 = getr regs 10 /\ getr regs1 10 = getr regs 10 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 48 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs + -40) 8 0 /\ bytes_are mem1 (spZ regs + -32) 8 (xa 18) /\
  bytes_are mem1 (spZ regs + -24) 8 (xa 9) /\ bytes_are mem1 (spZ regs + -16) 8 (xa 8) /\ bytes_are mem1 (spZ regs + -8) 8 (xa 1).
Theorem b1_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 ->
  (forall a, spZ regs - 48 <= a < spZ regs -> writable_at src0segs mem a) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BA_ENTRY) mem (seg_rom src0segs)) md) Qb1.
Proof.
intros Hh Hl Hsp Hw. pose proof HB2 as HB.
assert (HS : st_ok src0segs EA ss_b1 (mkst regs (Z_to_bv 64 BA_ENTRY) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_b1 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [b1_stk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | exact I]. }
destruct run_b1_ok as (Hst & Hfin & Hmem).
destruct run_b1 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_b1 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVE EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc. apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst. destruct Hstk1 as (_ & _ & Hw1 & Hc1).
cbn [b1_stk' r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1.
inversion Hc1 as [|? ? C40 Hc2]; subst. inversion Hc2 as [|? ? C32 Hc3]; subst. inversion Hc3 as [|? ? C24 Hc4]; subst.
inversion Hc4 as [|? ? C16 Hc5]; subst. inversion Hc5 as [|? ? C8 _]; subst.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i Hi))|].
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_b1 In] in Hr.
  destruct Hr as [<- | []]; cbn [b1_stk r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [apply (chunk_bytes _ _ _ (SLit 0)); [lia | reflexivity | exact C40]|].
split; [apply (chunk_bytes _ _ _ (SOff 18 0)); [apply xa_range | apply den0 | exact C32]|].
split; [apply (chunk_bytes _ _ _ (SOff 9 0)); [apply xa_range | apply den0 | exact C24]|].
split; [apply (chunk_bytes _ _ _ (SOff 8 0)); [apply xa_range | apply den0 | exact C16]|].
apply (chunk_bytes _ _ _ (SOff 1 0)); [apply xa_range | apply den0 | exact C8].
Qed.

(* ---------- (2) ---------- *)
Definition Qb2 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 AVZ_ENTRY) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 BA_R2 /\ getr regs1 2 = getr regs 2 /\ getr regs1 8 = getr regs 8 /\
  getr regs1 10 = Z_to_bv 64 48 /\ getr regs1 18 = getr regs 10 /\
  (forall i, In i rest17 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs + 8 <= bv_unsigned x < spZ regs + 16) -> mem1 x = mem x) /\
  (forall a, spZ regs + 8 <= a < spZ regs + 16 -> writable_at src0segs mem1 a).
Theorem b2_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> 4096 <= pv <= 2 ^ 47 ->
  (forall a, spZ regs + 8 <= a < spZ regs + 16 -> writable_at src0segs mem a) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BA_R1) mem (seg_rom src0segs)) md) Qb2.
Proof.
intros Hh Hl Hsp Hp Hw. pose proof HB2 as HB.
assert (HS : st_ok src0segs EA ss_b2 (mkst regs (Z_to_bv 64 BA_R1) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_b2 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [b2_slot r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | split; [exact (atoms_p Hp) | exact I]]. }
destruct run_b2_ok as (Hst & Hfin & Hmem).
destruct run_b2 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_b2 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVZ_ENTRY EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc. apply SR_ret.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 2 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 18%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i (rest17_rest i Hi)))|].
assert (Hfr : forall x : word, ~ (spZ regs + 8 <= bv_unsigned x < spZ regs + 16) -> ms_mem msf x = mem x).
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_b2 In] in Hr.
  destruct Hr as [<- | []]; cbn [b2_slot r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [exact Hfr|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 _]; subst. destruct Hr1 as (_ & _ & Hw1 & _).
cbn [b2_slot' r_base r_wlo r_whi] in Hw1. rewrite HB in Hw1.
intros a Ha. replace a with (spZ regs + (a - spZ regs)) by lia. apply Hw1. lia.
Qed.

(* ---------- (3) ---------- *)
Definition Qb3 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 AVZ_ENTRY) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 BA_R3 /\ getr regs1 2 = getr regs 2 /\ getr regs1 8 = getr regs 8 /\
  getr regs1 9 = getr regs 10 /\ getr regs1 10 = Z_to_bv 64 24 /\ getr regs1 18 = getr regs 18 /\
  (forall i, In i rest17 -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (pv <= bv_unsigned x < pv + 48) -> mem1 x = mem x) /\
  (forall a, pv <= a < pv + 48 -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (pv + 0) 8 (xa 18) /\ bytes_are mem1 (pv + 8) 8 (xa 8).
Theorem b3_SR : m_halted md = None -> m_vm_lazy md = [] ->
  4096 <= pv <= 2 ^ 47 ->
  (forall a, pv <= a < pv + 48 -> writable_at src0segs mem a) ->
  bytes_are mem FREEP 8 fv -> pv + 48 <= FREEP \/ FREEP + 8 <= pv ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BA_R2) mem (seg_rom src0segs)) md) Qb3.
Proof.
intros Hh Hl Hp Hw Hf Hdis. pose proof HB10 as HB.
assert (HS : st_ok src0segs EA ss_b3 (mkst regs (Z_to_bv 64 BA_R2) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_b3 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split.
    + apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      * apply region_ok_intro; cbn [b3_blk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
      * apply region_ok_intro; cbn [b3_free r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; unfold FREEP; [lia | lia | intros o Ho; lia |].
        apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val xa mem 0 CA_buffer_default_free_got 8 (SOff aF 0) fv); [rewrite (U_off0 xa xa_range); reflexivity | cbn; lia | exact Hf].
    + cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [b3_blk b3_free r_base r_lo r_hi]. rewrite HB. cbn [base_val]. unfold FREEP in *. repeat split; lia.
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_p Hp) | exact I]. }
destruct run_b3_ok as (Hst & Hfin & Hmem).
destruct run_b3 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_b3 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 AVZ_ENTRY EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc. apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 _]; subst. destruct Hr1 as (_ & _ & Hw1 & Hc1).
cbn [b3_blk r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1. unfold b3_cs in Hc1.
inversion Hc1 as [|? ? _ Hc2]; subst. inversion Hc2 as [|? ? _ Hc3]; subst. inversion Hc3 as [|? ? _ Hc4]; subst.
inversion Hc4 as [|? ? _ Hc5]; subst. inversion Hc5 as [|? ? C8 Hc6]; subst. inversion Hc6 as [|? ? C0 _]; subst.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 2 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 18%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 18 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i (rest17_rest i Hi)))|].
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_b3 In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [b3_blk b3_free r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; cbn [base_val] in Hxr; lia. }
split; [intros a Ha; replace a with (pv + (a - pv)) by lia; apply Hw1; lia|].
split; [apply (chunk_bytes _ _ _ (SOff 18 0)); [apply xa_range | apply den0 | exact C0]|].
apply (chunk_bytes _ _ _ (SOff 8 0)); [apply xa_range | apply den0 | exact C8].
Qed.

(* ---------- (4) ---------- *)
Definition Qb4 (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
  (forall x : word, ~ (pv <= bv_unsigned x < pv + 24) -> ~ (spZ regs + 16 <= bv_unsigned x < spZ regs + 48) -> mem' x = mem x) /\
  (forall a, pv <= a < pv + 24 -> writable_at src0segs mem' a) /\
  (forall a, spZ regs + 16 <= a < spZ regs + 48 -> writable_at src0segs mem' a) /\
  getr regs' 10 = getr regs 10 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 48) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\ getr regs' 18 = Z_to_bv 64 s2v /\
  (forall i, In i rest17 -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  bytes_are mem' (pv + 0) 8 (xa 9) /\ bytes_are mem' (pv + 8) 8 (xa 18) /\ bytes_are mem' (pv + 16) 8 (xa 8).
Theorem b4_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 -> 4096 <= pv <= 2 ^ 47 -> pv + 24 <= spZ regs + 16 ->
  (forall a, pv <= a < pv + 24 -> writable_at src0segs mem a) ->
  (forall a, spZ regs + 16 <= a < spZ regs + 48 -> writable_at src0segs mem a) ->
  bytes_are mem (spZ regs + 16) 8 s2v -> bytes_are mem (spZ regs + 24) 8 s1v ->
  bytes_are mem (spZ regs + 32) 8 s0v -> bytes_are mem (spZ regs + 40) 8 rav ->
  Hoare.ret_ok (Z_to_bv 64 rav) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BA_R3) mem (seg_rom src0segs)) md) Qb4.
Proof.
intros Hh Hl Hsp Hp Hdis Hwb Hwf B16 B24 B32 B40 Hret. pose proof HB10 as HB. pose proof HB2 as HBs.
assert (HS : st_ok src0segs EA ss_b4 (mkst regs (Z_to_bv 64 BA_R3) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_b4 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split.
    + apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
      * apply region_ok_intro; cbn [b4_blk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hwb; lia | apply Forall_nil].
      * apply region_ok_intro; cbn [b4_frame r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HBs; [lia | lia | intros o Ho; apply Hwf; lia |].
        repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xa xa_range) | | ]);
          first [ unfold xa; cbn; lia | unfold xa; cbn; assumption ].
    + cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [b4_blk b4_frame r_base r_lo r_hi]. rewrite HB, HBs. repeat split; lia.
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | split; [exact (atoms_p Hp) | exact I]]. }
destruct run_b4_ok as (Hst & Hfin & Hmem).
destruct run_b4 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_b4 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 BA_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)) as G1. rewrite dena in G1 by (unfold xa; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_baend | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xa aRA + 0) with rav by (unfold xa; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 Hok2]; subst. inversion Hok2 as [|? ? Hr2 _]; subst.
destruct Hr1 as (_ & _ & Hw1 & Hc1). destruct Hr2 as (_ & _ & Hw2 & _).
cbn [b4_blk b4_frame r_base r_wlo r_whi r_chunks] in Hw1, Hc1, Hw2. rewrite HB in Hw1, Hc1. rewrite HBs in Hw2. unfold b4_cs in Hc1.
inversion Hc1 as [|? ? C16 Hc2]; subst. inversion Hc2 as [|? ? C8 Hc3]; subst. inversion Hc3 as [|? ? C0 _]; subst.
split.
{ intros x Hx1 Hx2. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_b4 In] in Hr.
  destruct Hr as [<- | [<- | []]]; cbn [b4_blk b4_frame r_base r_wlo r_whi] in Hxr; rewrite ?HB, ?HBs in Hxr; lia. }
split; [intros a Ha; replace a with (pv + (a - pv)) by lia; apply Hw1; lia|].
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw2; lia|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 18%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i (rest17_rest i Hi)))|].
split; [apply (chunk_bytes _ _ _ (SOff 9 0)); [apply xa_range | apply den0 | exact C0]|].
split; [apply (chunk_bytes _ _ _ (SOff 18 0)); [apply xa_range | apply den0 | exact C8]|].
apply (chunk_bytes _ _ _ (SOff 8 0)); [apply xa_range | apply den0 | exact C16].
Qed.
(* ---------- av_buffer_allocz (1) ---------- *)
Definition Qg1 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 BA_ENTRY) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 BZ_R1 /\ getr regs1 2 = Z_to_bv 64 (spZ regs - 32) /\
  getr regs1 8 = getr regs 10 /\ getr regs1 10 = getr regs 10 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (spZ regs - 32 <= bv_unsigned x < spZ regs) -> mem1 x = mem x) /\
  (forall a, spZ regs - 32 <= a < spZ regs -> writable_at src0segs mem1 a) /\
  bytes_are mem1 (spZ regs + -24) 8 (xa 9) /\ bytes_are mem1 (spZ regs + -16) 8 (xa 8) /\ bytes_are mem1 (spZ regs + -8) 8 (xa 1).
Theorem g1_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 ->
  (forall a, spZ regs - 32 <= a < spZ regs -> writable_at src0segs mem a) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BZ_ENTRY) mem (seg_rom src0segs)) md) Qg1.
Proof.
intros Hh Hl Hsp Hw. pose proof HB2 as HB.
assert (HS : st_ok src0segs EA ss_g1 (mkst regs (Z_to_bv 64 BZ_ENTRY) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_g1 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [g1_stk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia | apply Forall_nil].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | exact I]. }
destruct run_g1_ok as (Hst & Hfin & Hmem).
destruct run_g1 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_g1 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 BA_ENTRY EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc. apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hstk1 _]; subst. destruct Hstk1 as (_ & _ & Hw1 & Hc1).
cbn [g1_stk r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1. unfold g1_cs in Hc1.
inversion Hc1 as [|? ? C24 Hc2]; subst. inversion Hc2 as [|? ? C16 Hc3]; subst. inversion Hc3 as [|? ? C8 _]; subst.
exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [intros i Hi; exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i Hi))|].
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_g1 In] in Hr.
  destruct Hr as [<- | []]; cbn [g1_stk r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [apply (chunk_bytes _ _ _ (SOff 9 0)); [apply xa_range | apply den0 | exact C24]|].
split; [apply (chunk_bytes _ _ _ (SOff 8 0)); [apply xa_range | apply den0 | exact C16]|].
apply (chunk_bytes _ _ _ (SOff 1 0)); [apply xa_range | apply den0 | exact C8].
Qed.
(* ---------- av_buffer_allocz (2): fv is ref->data ---------- *)
Definition Qg2 (c : config) : Prop :=
  exists regs1 mem1, c = mkCfg (mkst regs1 (Z_to_bv 64 MSET) mem1 (seg_rom src0segs)) md /\
  getr regs1 1 = Z_to_bv 64 BZ_BACK /\ getr regs1 2 = getr regs 2 /\ getr regs1 8 = getr regs 8 /\
  getr regs1 9 = getr regs 10 /\ getr regs1 10 = Z_to_bv 64 fv /\ getr regs1 11 = Z_to_bv 64 0 /\ getr regs1 12 = getr regs 8 /\
  (forall i, In i callee_rest -> getr regs1 (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (pv + 8 <= bv_unsigned x < pv + 16) -> mem1 x = mem x) /\
  (forall a, pv + 8 <= a < pv + 16 -> writable_at src0segs mem1 a) /\ bytes_are mem1 (pv + 8) 8 fv.
Theorem g2_SR : m_halted md = None -> m_vm_lazy md = [] ->
  4096 <= pv <= 2 ^ 47 -> (forall a, pv + 8 <= a < pv + 16 -> writable_at src0segs mem a) -> bytes_are mem (pv + 8) 8 fv ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BZ_R1) mem (seg_rom src0segs)) md) Qg2.
Proof.
intros Hh Hl Hp Hw Hf. pose proof HB10 as HB.
assert (HS : st_ok src0segs EA ss_g2 (mkst regs (Z_to_bv 64 BZ_R1) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_g2 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [g2_blk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia |].
    apply Forall_cons; [|apply Forall_nil]. apply (chunk_ok_val xa mem pv 8 8 (SOff aF 0) fv); [rewrite (U_off0 xa xa_range); reflexivity | cbn; lia | exact Hf].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_p Hp) | exact I]. }
destruct run_g2_ok as (Hst & Hfin & Hmem).
destruct run_g2 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_g2 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 BZ_MSET EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)) as G1. rewrite lit64 in G1.
eapply SR_step; [exact Hh | exact Hl | reflexivity | apply (step_bzmset _ _ _ G1) |].
apply SR_ret.
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 _]; subst. destruct Hr1 as (_ & _ & Hw1 & Hc1).
cbn [g2_blk r_base r_wlo r_whi r_chunks] in Hw1, Hc1. rewrite HB in Hw1, Hc1.
inversion Hc1 as [|? ? C8 _]; subst.
exists (regupd (ms_regs msf) 1 (Z_to_bv 64 BZ_BACK)), (ms_mem msf). split; [reflexivity|].
assert (G : forall (r : reg) e, r <> 1%bv -> In (r, e) l_g2 -> getr (regupd (ms_regs msf) 1 (Z_to_bv 64 BZ_BACK)) r = sv_denot EA e).
{ intros r e Hr Hin. rewrite getr_other by exact Hr. exact (ck_reg _ _ _ _ _ r e Hfin HSf Hin). }
split; [apply getr_same; discriminate|].
split; [rewrite (G 2%bv _ ltac:(discriminate) ltac:(cbn; tauto)), den0; exact (rega 2 ltac:(lia))|].
split; [rewrite (G 8%bv _ ltac:(discriminate) ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split; [rewrite (G 9%bv _ ltac:(discriminate) ltac:(cbn; tauto)), den0; exact (rega 10 ltac:(lia))|].
split; [rewrite (G 10%bv _ ltac:(discriminate) ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (G 11%bv _ ltac:(discriminate) ltac:(cbn; tauto)); reflexivity|].
split; [rewrite (G 12%bv _ ltac:(discriminate) ltac:(cbn; tauto)), den0; exact (rega 8 ltac:(lia))|].
split.
{ intros i Hi. destruct (rest_17 i Hi) as [-> | Hi'].
  - refine (eq_trans (G 18%bv (SOff 18 0) ltac:(discriminate) ltac:(cbn; tauto)) _). rewrite den0. exact (rega 18 ltac:(lia)).
  - rewrite getr_other by (unfold rest17 in Hi'; cbn in Hi'; intuition (subst; discriminate)).
    exact (ck_rest _ _ _ _ _ i Hfin HSf Hi' (rest_lt i Hi)). }
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_g2 In] in Hr.
  destruct Hr as [<- | []]; cbn [g2_blk r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (pv + (a - pv)) by lia; apply Hw1; lia|].
apply (chunk_bytes _ _ _ (SOff aF 0)); [unfold xa; cbn; lia | apply den0 | exact C8].
Qed.
(* ---------- av_buffer_allocz (3) ---------- *)
Definition Qg3 (c : config) : Prop :=
  exists regs' mem', c = mkCfg (mkst regs' (Z_to_bv 64 rav) mem' (seg_rom src0segs)) md /\
  (forall x : word, ~ (spZ regs + 8 <= bv_unsigned x < spZ regs + 32) -> mem' x = mem x) /\
  (forall a, spZ regs + 8 <= a < spZ regs + 32 -> writable_at src0segs mem' a) /\
  getr regs' 10 = getr regs 9 /\ getr regs' 2 = Z_to_bv 64 (spZ regs + 32) /\
  getr regs' 8 = Z_to_bv 64 s0v /\ getr regs' 9 = Z_to_bv 64 s1v /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)).
Theorem g3_SR : m_halted md = None -> m_vm_lazy md = [] ->
  spZ regs mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs < 2 ^ 63 ->
  (forall a, spZ regs + 8 <= a < spZ regs + 32 -> writable_at src0segs mem a) ->
  bytes_are mem (spZ regs + 8) 8 s1v -> bytes_are mem (spZ regs + 16) 8 s0v -> bytes_are mem (spZ regs + 24) 8 rav ->
  Hoare.ret_ok (Z_to_bv 64 rav) ->
  SR src0segs (mkCfg (mkst regs (Z_to_bv 64 BZ_BACK) mem (seg_rom src0segs)) md) Qg3.
Proof.
intros Hh Hl Hsp Hw B8 B16 B24 Hret. pose proof HB2 as HB.
assert (HS : st_ok src0segs EA ss_g3 (mkst regs (Z_to_bv 64 BZ_BACK) mem (seg_rom src0segs))).
{ unfold st_ok. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_pc ss_resv ss_regs ss_mem ss_facts ss_g3 resv_denot].
  repeat (split; [reflexivity|]). split; [exact b_regs_ok|]. split.
  - split; [reflexivity|]. split; [apply Forall_cons; [|apply Forall_nil] | cbn; tauto].
    apply region_ok_intro; cbn [g3_frame r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?HB; [lia | lia | intros o Ho; apply Hw; lia |].
    repeat (apply Forall_cons || apply Forall_nil); (eapply chunk_ok_val; [apply (U_off0 xa xa_range) | | ]);
      first [ unfold xa; cbn; lia | unfold xa; cbn; assumption ].
  - split; [| cbn; tauto]. cbn [atoms_ok f_atoms]. split; [exact (atoms_sp Hsp) | exact I]. }
destruct run_g3_ok as (Hst & Hfin & Hmem).
destruct run_g3 as [ssf st] eqn:Hrun. cbn [fst snd] in Hst, Hfin, Hmem. subst st. unfold run_g3 in Hrun.
destruct (sym_run_toB_sound src0segs src0tbl src0tbl_ok 200 BZ_END EA _ _ _ _ HS Hrun) as (msf & Hms & HSf & Hsk & Hfo).
eapply SR_msteps; [exact Hh | exact Hl | exact Hms |].
destruct (ck_pc _ _ _ _ Hfin) as [Hpc Hrv]. rewrite (st_ok_mkst EA ssf msf HSf Hrv), Hpc.
pose proof (ck_reg _ _ _ _ _ 1%bv _ Hfin HSf ltac:(cbn; tauto)) as G1. rewrite dena in G1 by (unfold xa; cbn; lia).
eapply SR_step; [exact Hh | exact Hl | reflexivity | eapply step_jalr_x0; [exact fetch_bzend | reflexivity | exact decode_ret' | exact G1] |].
cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0.
replace (xa aRA + 0) with rav by (unfold xa; cbn; lia). unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exists (ms_regs msf), (ms_mem msf). split; [reflexivity|].
pose proof (st_ok_mem_ok src0segs _ _ _ HSf) as (_ & Hok & _). rewrite Hmem in Hok.
inversion Hok as [|? ? Hr1 _]; subst. destruct Hr1 as (_ & _ & Hw1 & _).
cbn [g3_frame r_base r_wlo r_whi] in Hw1. rewrite HB in Hw1.
split.
{ intros x Hx. apply Hfo. intros (r & Hr & Hxr). cbn [ss_mem ss_g3 In] in Hr.
  destruct Hr as [<- | []]; cbn [g3_frame r_base r_wlo r_whi] in Hxr; rewrite ?HB in Hxr; lia. }
split; [intros a Ha; replace a with (spZ regs + (a - spZ regs)) by lia; apply Hw1; lia|].
split; [rewrite (ck_reg _ _ _ _ _ 10%bv _ Hfin HSf ltac:(cbn; tauto)), den0; exact (rega 9 ltac:(lia))|].
split; [rewrite (ck_reg _ _ _ _ _ 2%bv _ Hfin HSf ltac:(cbn; tauto)), dena by (change (xa 2) with (spZ regs); lia); reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 8%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
split; [rewrite (ck_reg _ _ _ _ _ 9%bv _ Hfin HSf ltac:(cbn; tauto)), den0; reflexivity|].
intros i Hi. exact (ck_rest _ _ _ _ _ i Hfin HSf Hi (rest_lt i Hi)).
Qed.
End d.
Print Assumptions b4_SR.

End NativeWorldImage.

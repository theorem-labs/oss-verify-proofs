(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YQ07.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and the modules it requires renamed to this library's (the same definitions under other file names). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/FStep.v: its sym_run_toF and sym_run_toF_sound, renamed sym_run_toC and sym_run_toC_sound, for the step sym_stepC. *)
(* A sound rewrite of the symbolic memory, layered over Exp7's sym_stepW (FStep's sym_stepF plus the 32-bit rule),
   so that stores that partly overwrite a literal chunk and loads that span several chunks keep their bytes.

   Before a store of n bytes at (b, off): every literal chunk CVal _ (SLit v) that the store only partly covers
   gets literal pieces for the bytes left and right of the store, so cut_chunks (which drops a CVal whole) keeps
   them.  Before a load of n bytes at (b, off) that no single chunk covers: if every byte of the load lies in a
   literal or zero chunk, a literal chunk covering the load is added in front.

   Both only add chunks (the old ones stay), and every added chunk is chunk_ok because its bytes are read off
   chunks that are, so mem_ok is kept and the skeleton is unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
Import ListNotations.
Open Scope Z_scope.

Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.

(* ---------- the rewrite ---------- *)
Definition lit_byte (c : chunk) (a : Z) : option Z :=
match c_val c with
| CVal _ (SLit v) => Some (bv_unsigned (byte_of_word (Z_to_bv 64 v) (a - c_off c)))
| CZero _ => Some 0
| _ => None
end.
Definition byte_at (cs : list chunk) (a : Z) : option Z :=
match find_chunk cs a 1 with Some c => lit_byte c a | None => None end.
Fixpoint bytes_val (cs : list chunk) (a : Z) (n : nat) : option Z :=
match n with
| O => Some 0
| S n' => match byte_at cs a, bytes_val cs (a + 1) n' with
          | Some x, Some y => Some (x + 256 * y) | _, _ => None end
end.
(* a literal chunk for the n bytes at a, read off cs (empty when some byte is not literal) *)
Definition lit_chunk (cs : list chunk) (a : Z) (n : nat) : list chunk :=
if (n <=? 8)%nat then
  match bytes_val cs a n with Some v => [mkChunk a (CVal (N.of_nat n) (SLit v))] | None => [] end
else [].
Definition is_lit (c : chunk) : bool := match c_val c with CVal _ (SLit _) => true | _ => false end.
Definition split_new (off n : Z) (cs : list chunk) : list chunk :=
flat_map (fun c =>
  let co := c_off c in let ce := c_off c + c_len c in
  if is_lit c && (off <? ce) && (co <? off + n) then
    (if co <? off then lit_chunk [c] co (Z.to_nat (off - co)) else [])
    ++ (if off + n <? ce then lit_chunk [c] (off + n) (Z.to_nat (ce - (off + n))) else [])
  else []) cs.
Definition merge_new (off n : Z) (cs : list chunk) : list chunk :=
match find_chunk cs off n with
| Some _ => []
| None => lit_chunk cs off (Z.to_nat n)
end.
(* what the instruction about to run does to memory *)
Inductive macc := MNone | MStore (b : option nat) (off n : Z) | MLoad (b : option nat) (off n : Z).
Definition hits (b : option nat) (off n : Z) (r : region) : bool :=
obase_eqb (r_base r) b && (r_lo r <=? off) && (off + n <=? r_hi r).
Definition new_chunks (a : macc) (r : region) : list chunk :=
match a with
| MNone => []
| MStore b off n => if hits b off n r then split_new off n (r_chunks r) else []
| MLoad b off n => if hits b off n r then merge_new off n (r_chunks r) else []
end.
Definition add_chunks (r : region) (l : list chunk) : region :=
mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) (List.filter (chunk_inside r) l ++ r_chunks r).
Definition mem_norm (a : macc) (rs : smem) : smem := map (fun r => add_chunks r (new_chunks a r)) rs.

Definition acc_of (ss : sstate) : macc :=
match clookup tbl (ss_pc ss) with
| None => MNone
| Some wz =>
  let ea rs1 imm := addr_of (s_alu2 (ss_facts ss) ALU_ADD (sr_get (ss_regs ss) rs1) (SLit (bv_signed imm))) in
  match decode_any (Z_to_bv 32 wz) with
  | Some (Store sz rs1 _ imm, 4) =>
    match ea rs1 imm with Some (b, off) => MStore b off (Z.of_nat (nbytes sz)) | None => MNone end
  | Some (FStore fmt rs1 _ imm, 4) =>
    match ea rs1 imm with Some (b, off) => MStore b off (match fmt with FMT_S => 4 | FMT_D => 8 end) | None => MNone end
  | Some (Load sz _ _ rs1 imm, 4) =>
    match ea rs1 imm with Some (b, off) => MLoad b off (Z.of_nat (nbytes sz)) | None => MNone end
  | Some (FLoad fmt _ rs1 imm, 4) =>
    match ea rs1 imm with Some (b, off) => MLoad b off (match fmt with FMT_S => 4 | FMT_D => 8 end) | None => MNone end
  | _ => MNone
  end
end.
Definition norm_ss (ss : sstate) : sstate :=
mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (mem_norm (acc_of ss) (ss_mem ss)) (ss_resv ss) (ss_facts ss).
(* whether the rewrite added a chunk (for reporting only) *)
Definition norm_fired (ss : sstate) : bool :=
let a := acc_of ss in existsb (fun r => negb (Nat.eqb (length (List.filter (chunk_inside r) (new_chunks a r))) 0)) (ss_mem ss).

(* ---------- soundness of the rewrite ---------- *)
Lemma z8_mod : forall x, Z_to_bv 8 (x mod 256) = Z_to_bv 8 x.
Proof.
intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Zmod_mod.
Qed.
Lemma u8r : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range _ b) as H. change (bv_modulus 8) with 256 in H. exact H. Qed.

Lemma lit_byte_sound : forall E m base c a z, chunk_ok segs E m base c -> c_off c <= a < c_off c + c_len c ->
  lit_byte c a = Some z -> 0 <= z < 256 /\ mbyte segs m (base + a) = Some (Z_to_bv 8 z).
Proof.
intros E m base c a z Hc Ha Hl.
destruct (Hc (a - c_off c) ltac:(lia)) as (b & Hb & Hm).
replace (base + c_off c + (a - c_off c)) with (base + a) in Hm by lia.
unfold lit_byte in Hl. destruct c as [co cv]. cbn [c_val c_off] in *.
destruct cv as [w v | len | len | d s len]; try discriminate Hl.
- destruct v; try discriminate Hl. injection Hl as <-. cbn [cbyte sv_denot] in Hb. injection Hb as <-.
  rewrite Z_to_bv_bv_unsigned. split; [apply u8r | exact Hm].
- injection Hl as <-. cbn [cbyte] in Hb. injection Hb as <-. split; [lia | exact Hm].
Qed.
Lemma byte_at_sound : forall E m base cs a z, Forall (chunk_ok segs E m base) cs ->
  byte_at cs a = Some z -> 0 <= z < 256 /\ mbyte segs m (base + a) = Some (Z_to_bv 8 z).
Proof.
intros E m base cs a z Hcs H. unfold byte_at in H.
destruct (find_chunk cs a 1) as [c|] eqn:Hf; [|discriminate H].
apply find_chunk_sound in Hf as (Hin & H1 & H2). rewrite Forall_forall in Hcs.
apply (lit_byte_sound E m base c a z (Hcs c Hin)); [lia | exact H].
Qed.
Lemma bytes_val_spec : forall E m base cs n a V, Forall (chunk_ok segs E m base) cs -> bytes_val cs a n = Some V ->
  0 <= V < 2 ^ (8 * Z.of_nat n) /\
  forall i, 0 <= i < Z.of_nat n -> mbyte segs m (base + a + i) = Some (Z_to_bv 8 (Z.shiftr V (8 * i))).
Proof.
intros E m base cs n. induction n as [|n IH]; intros a V Hcs H; cbn [bytes_val] in H.
- injection H as <-. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
- destruct (byte_at cs a) as [x|] eqn:Hx; [|discriminate H].
  destruct (bytes_val cs (a + 1) n) as [y|] eqn:Hy; [|discriminate H]. injection H as <-.
  destruct (byte_at_sound E m base cs a x Hcs Hx) as (Hxr & Hxm).
  destruct (IH (a + 1) y Hcs Hy) as (Hyr & Hym).
  assert (HP : 2 ^ (8 * Z.of_nat (S n)) = 256 * 2 ^ (8 * Z.of_nat n)).
  { rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat n)) with (8 + 8 * Z.of_nat n) by lia.
    rewrite Z.pow_add_r by lia. reflexivity. }
  split; [rewrite HP; lia|].
  intros i Hi. rewrite Nat2Z.inj_succ in Hi.
  destruct (Z.eq_dec i 0) as [->|Hne].
  + rewrite Z.add_0_r, Z.mul_0_r, Z.shiftr_0_r, Hxm. f_equal.
    rewrite <- (z8_mod (x + 256 * y)). f_equal. symmetry.
    rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_small. lia.
  + replace (base + a + i) with (base + (a + 1) + (i - 1)) by lia. rewrite (Hym (i - 1)) by lia.
    f_equal. f_equal. rewrite !Z.shiftr_div_pow2 by lia.
    assert (HQ : 0 < 2 ^ (8 * (i - 1))) by (apply Z.pow_pos_nonneg; lia).
    replace (8 * i) with (8 + 8 * (i - 1)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite <- Z.div_div by lia. replace (x + 256 * y) with (x + y * 256) by ring.
    rewrite Z.div_add by lia. rewrite (Z.div_small x 256) by lia. reflexivity.
Qed.
Lemma lit_chunk_ok : forall E m base cs a n, Forall (chunk_ok segs E m base) cs ->
  Forall (chunk_ok segs E m base) (lit_chunk cs a n).
Proof.
intros E m base cs a n Hcs. unfold lit_chunk.
destruct (n <=? 8)%nat eqn:Hn; [|constructor].
destruct (bytes_val cs a n) as [V|] eqn:Hv; [|constructor].
constructor; [|constructor].
apply Nat.leb_le in Hn.
destruct (bytes_val_spec E m base cs n a V Hcs Hv) as (Hr & Hb).
assert (H64 : 2 ^ (8 * Z.of_nat n) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
intros i Hi. unfold c_len, cv_len in Hi. cbn [c_val c_off] in Hi |- *. rewrite nat_N_Z in Hi.
eexists. split; [cbn [cbyte]; reflexivity|].
rewrite Hb by lia. f_equal. unfold byte_of_word. cbn [sv_denot].
rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|]. change (bv_modulus 64) with (2 ^ 64). lia.
Qed.
Lemma Forall_flat_map' {A B} (P : B -> Prop) (f : A -> list B) (l : list A) :
  (forall x, In x l -> Forall P (f x)) -> Forall P (flat_map f l).
Proof.
induction l as [|x l IH]; intros H; cbn; [constructor|].
apply Forall_app. split; [apply H; left; reflexivity | apply IH; intros y Hy; apply H; right; exact Hy].
Qed.
Lemma new_chunks_ok : forall E m a r, Forall (chunk_ok segs E m (base_val E (r_base r))) (r_chunks r) ->
  Forall (chunk_ok segs E m (base_val E (r_base r))) (new_chunks a r).
Proof.
intros E m a r H. destruct a as [|b off n|b off n]; cbn [new_chunks]; [constructor| |];
destruct (hits b off n r); try constructor.
- unfold split_new. apply Forall_flat_map'. intros c Hc.
  assert (H1 : Forall (chunk_ok segs E m (base_val E (r_base r))) [c]).
  { constructor; [|constructor]. rewrite Forall_forall in H. apply H. exact Hc. }
  cbv zeta. destruct (is_lit c && _ && _); [|constructor].
  apply Forall_app. split.
  + destruct (c_off c <? off); [apply lit_chunk_ok; exact H1 | constructor].
  + destruct (off + n <? c_off c + c_len c); [apply lit_chunk_ok; exact H1 | constructor].
- unfold merge_new. destruct (find_chunk (r_chunks r) off n); [constructor|]. apply lit_chunk_ok. exact H.
Qed.
Lemma forallb_filter_self {A} (f : A -> bool) (l : list A) : forallb f (List.filter f l) = true.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (f x) eqn:E; cbn; [rewrite E|]; exact IH. Qed.
Lemma add_chunks_ok : forall E m r l, region_ok segs E m r ->
  Forall (chunk_ok segs E m (base_val E (r_base r))) l -> region_ok segs E m (add_chunks r l).
Proof.
intros E m r l (H1 & H2 & H3 & H4) Hl. unfold add_chunks, region_ok. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks].
split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. apply Forall_app. split; [|exact H4].
rewrite Forall_forall in Hl |- *. intros c Hc. apply filter_In in Hc as [Hc _]. apply Hl. exact Hc.
Qed.
Lemma chunk_inside_add : forall r l, chunk_inside (add_chunks r l) = chunk_inside r.
Proof. reflexivity. Qed.
Lemma region_wf_add : forall r l, region_wf r = true -> region_wf (add_chunks r l) = true.
Proof.
intros r l H. unfold region_wf in *. rewrite chunk_inside_add.
change (r_lo (add_chunks r l)) with (r_lo r). change (r_hi (add_chunks r l)) with (r_hi r).
change (r_wlo (add_chunks r l)) with (r_wlo r). change (r_whi (add_chunks r l)) with (r_whi r).
change (r_chunks (add_chunks r l)) with (List.filter (chunk_inside r) l ++ r_chunks r).
apply andb_prop in H as [H0 Hc]. rewrite H0. cbn [andb].
rewrite forallb_app, Hc, forallb_filter_self. reflexivity.
Qed.
Theorem mem_norm_ok : forall E m a rs, mem_ok segs E m rs -> mem_ok segs E m (mem_norm a rs).
Proof.
intros E m a rs (Hwf & Hok & Hpd). unfold mem_norm. split; [|split].
- clear Hok Hpd. induction rs as [|r rs IH]; cbn in *; [reflexivity|].
  apply andb_prop in Hwf as [H1 H2]. rewrite region_wf_add by exact H1. apply IH. exact H2.
- apply Forall_map. eapply Forall_impl; [|exact Hok]. intros r Hr. apply add_chunks_ok; [exact Hr|].
  apply new_chunks_ok. destruct Hr as (_ & _ & _ & Hc). exact Hc.
- eapply pairwise_disjoint_extents; [|exact Hpd]. rewrite map_map. apply map_ext. reflexivity.
Qed.
Theorem mem_norm_skeleton : forall a rs, skeleton (mem_norm a rs) = skeleton rs.
Proof. intros a rs. unfold skeleton, mem_norm. rewrite map_map. apply map_ext. reflexivity. Qed.
Lemma st_okF_norm : forall E ss ms, st_okF segs E ss ms -> st_okF segs E (norm_ss ss) ms.
Proof.
intros E ss ms (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7
  (conj (mem_norm_ok E (ms_mem ms) (acc_of ss) (ss_mem ss) A8) A9)))))))).
Qed.
Lemma norm_ss_skeleton : forall ss, skeleton (ss_mem (norm_ss ss)) = skeleton (ss_mem ss).
Proof. intros ss. apply mem_norm_skeleton. Qed.

(* ---------- the step and its run ---------- *)
Definition sym_stepC (ss : sstate) : sres := sym_stepW segs tbl (norm_ss ss).
Fixpoint sym_run_toC (fuel : nat) (stop_pc : Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if ss_pc ss =? stop_pc then (ss, RS_running) else
  match sym_stepC ss with
  | SRun ss' => sym_run_toC f stop_pc ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
Section g.
Hypothesis Htbl : table_ok segs tbl.
Theorem sym_stepC_sound : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepC ss = SRun ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF segs E ss' ms'
  /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepW_sound segs tbl Htbl E (norm_ss ss) ss' ms (st_okF_norm E ss ms HS) H) as (ms' & Hst & Hok & Hfr).
exists ms'. split; [exact Hst|]. split; [exact Hok|].
eapply frame_of_trans; [symmetry; apply norm_ss_skeleton | apply frame_of_refl | exact Hfr].
Qed.
Lemma sym_stepC_ecall : forall E ss ss' ms,
  st_okF segs E ss ms -> sym_stepC ss = SEcall ss' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E ss' ms'
  /\ ms_mem ms' = ms_mem ms /\ skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros E ss ss' ms HS H.
destruct (sym_stepW_ecall segs tbl Htbl E (norm_ss ss) ss' ms (st_okF_norm E ss ms HS) H) as (ms' & Hst & Hok & Hm & ->).
exists ms'. split; [exact Hst|]. split; [exact Hok|]. split; [exact Hm|]. apply norm_ss_skeleton.
Qed.
Lemma sym_stepC_skeleton : forall ss ss',
  sym_stepC ss = SRun ss' -> skeleton (ss_mem ss') = skeleton (ss_mem ss).
Proof.
intros ss ss' H. rewrite (sym_stepW_skeleton segs tbl (norm_ss ss) ss' H). apply norm_ss_skeleton.
Qed.
Theorem sym_run_toC_sound : forall fuel stop E ss ss' st ms,
st_okF segs E ss ms -> sym_run_toC fuel stop ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end /\ skeleton (ss_mem ss') = skeleton (ss_mem ss) /\ frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stop E ss ss' st ms HS H; cbn [sym_run_toC] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
- destruct (ss_pc ss =? stop).
{ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl]. }
destruct (sym_stepC ss) as [ss1|ss1|why] eqn:Hs.
+ destruct (sym_stepC_sound E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hfr1).
pose proof (sym_stepC_skeleton ss ss1 Hs) as Hsk1.
destruct (IH stop E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS' & Hsk & Hfr).
exists ms'. split.
{ eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS'|]. split; [congruence|].
eapply frame_of_trans; [symmetry; exact Hsk1 | exact Hfr1 | exact Hfr].
+ injection H as <- <-.
destruct (sym_stepC_ecall E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & Hm & Hsk).
exists ms1. split.
{ eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp. }
split; [exact HS1|]. split; [exact Hsk|]. rewrite Hm. apply frame_of_refl.
+ injection H as <- <-. exists ms. split; [apply mst_refl|]. split; [exact HS|]. split; [reflexivity| apply frame_of_refl].
Qed.
End g.
End c.
Print Assumptions mem_norm_ok.
Print Assumptions sym_run_toC_sound.

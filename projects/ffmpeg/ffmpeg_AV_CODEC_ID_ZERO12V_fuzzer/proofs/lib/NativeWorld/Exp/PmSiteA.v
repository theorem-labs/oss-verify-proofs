(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YL01.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YL01.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YL01.v: its call_post_frame and st_ok_after_call, renamed with _ks, for a callee that also writes an 8-byte slot of the caller's frame, with the callee's stack allowance as a parameter. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* CallK.v's call_post_frame_k and st_ok_after_call_k for a callee that also writes an 8-byte slot
   [s, s + 8) in the caller's frame, s = (atom 0) + slot_off, as posix_memalign writes its result. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK14 YK1b YK1a YK0s YK15 YM06 YM02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP0l YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP01 YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YL07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK.
Open Scope Z_scope.
(* a region that cannot overlap the slot: a frame region (atom 0) clear of slot_off, a heap block region
   within its block, or an absolute region clear of the slot by atom 0's range fact *)
Definition slot_region_avoid (G : facts) (blks : list (nat * Z)) (slot_off : Z) (r : YP09.region) : bool :=
match r_base r with
| None => match fact_of (f_atoms G) 0 with
  | Some f => (r_hi r <=? af_lo f + slot_off) || (af_hi f + slot_off + 8 <=? r_lo r)
  | None => false
  end
| Some n => if Nat.eqb n 0 then (r_hi r <=? slot_off) || (slot_off + 8 <=? r_lo r)
  else match blk_size blks n with Some sz => (0 <? sz) && (r_hi r <=? sz) | None => false end
end.
Definition slot_avoid_check (G : facts) (blks : list (nat * Z)) (slot_off : Z) (rs : smem) : bool :=
forallb (slot_region_avoid G blks slot_off) rs.
(* the memory that is m on the slot and m' elsewhere *)
Definition mslot (s : Z) (m m' : word -> option byte) : word -> option byte :=
fun w => if (s <=? bv_unsigned w) && (bv_unsigned w <? s + 8) then m w else m' w.
Lemma u64_id : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof. intros x H. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64). apply Z.mod_small. exact H. Qed.
Lemma mslot_out : forall s m m' a, 0 <= a < 2 ^ 64 -> ~ (s <= a < s + 8) -> mslot s m m' (Z_to_bv 64 a) = m' (Z_to_bv 64 a).
Proof.
intros s m m' a Ha Hn. unfold mslot. rewrite u64_id by exact Ha.
destruct ((s <=? a) && (a <? s + 8)) eqn:Hb; [|reflexivity].
apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma mslot_in : forall s m m' a, 0 <= a < 2 ^ 64 -> s <= a < s + 8 -> mslot s m m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof.
intros s m m' a Ha Hn. unfold mslot. rewrite u64_id by exact Ha.
replace ((s <=? a) && (a <? s + 8)) with true; [reflexivity|].
symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.
Section t. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section u.
Variable B : malloc_syms.
Variable MR : MR_t.
Hypothesis LAWS : MR_laws B MR.
Hypothesis AX : AllocExtra B MR.
Let segs := ms_segs B.
Variable stk : Z.
Hypothesis Hstk0 : 0 <= stk.
Lemma mslot_out_eq : forall s m m' a, 0 <= a < 2 ^ 64 -> ~ (s <= a < s + 8) ->
mbyte segs (mslot s m m') a = mbyte segs m' a /\ (writable_at segs (mslot s m m') a <-> writable_at segs m' a).
Proof using native_image_ctx.
intros s m m' a Ha Hn. unfold mbyte, writable_at, wview. rewrite (mslot_out s m m' a Ha Hn). tauto.
Qed.
Lemma mslot_in_eq : forall s m m' a, 0 <= a < 2 ^ 64 -> s <= a < s + 8 ->
mbyte segs (mslot s m m') a = mbyte segs m a /\ (writable_at segs (mslot s m m') a <-> writable_at segs m a).
Proof using native_image_ctx.
intros s m m' a Ha Hn. unfold mbyte, writable_at, wview. rewrite (mslot_in s m m' a Ha Hn). tauto.
Qed.
Lemma slot_avoid_sound : forall E G L A mem md blks slot_off rs r,
facts_ok E G -> MR L A mem md ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E n)) ->
alloc_ceiling <= bv_unsigned (ew E 0) + slot_off ->
slot_avoid_check G blks slot_off rs = true -> In r rs ->
base_val E (r_base r) + r_hi r <= bv_unsigned (ew E 0) + slot_off \/
bv_unsigned (ew E 0) + slot_off + 8 <= base_val E (r_base r) + r_lo r.
Proof using native_image_ctx LAWS.
intros E G L A mem md blks slot_off rs r HG HMR Hblks Hac Hck Hin.
pose proof (forallb_In _ _ r Hck Hin) as H. unfold slot_region_avoid in H.
destruct (r_base r) as [n|] eqn:Hb; cbn [base_val].
- destruct (Nat.eqb_spec n 0) as [->|Hn0].
  + apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
  + destruct (blk_size blks n) as [sz|] eqn:Hbs; [|discriminate].
    apply andb_prop in H as [H1 H2]. apply Z.ltb_lt in H1. apply Z.leb_le in H2.
    destruct (Hblks n sz (blk_size_In _ _ _ Hbs)) as (p & Hp & Hpa).
    destruct (mr_blocks B MR LAWS L A mem md p sz 0 HMR Hp ltac:(lia)) as (_ & _ & Hhi & _).
    left. lia.
- destruct (fact_of (f_atoms G) 0) as [f|] eqn:Hf; [|discriminate].
  pose proof (fact_of_sound E _ 0%nat f (proj1 HG) Hf) as (Hlohi & _ & _).
  apply orb_prop in H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma call_post_frame_ks :
forall L A regs mem md Efree L' A' regs' mem' md' (E : env) sp_off slot_off keep (blks : list (nat * Z)),
MR L A mem md ->
call_post_k B MR stk L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true ->
errno_addr B + 4 <= alloc_ceiling ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + stk <= bv_unsigned (getr regs 2) ->
sp_off <= slot_off ->
(forall a, Efree a -> (0 <= a < alloc_ceiling /\ ~ in_img B a) \/
  (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8)) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
(forall a, alloc_ceiling <= a -> a < 2 ^ 64 -> ~ (bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off) ->
~ (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8) ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off -> writable_at segs mem' a) /\
(forall a, in_ivl keep a = true ->
mbyte segs mem' a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs mem' a)) /\
(forall a, in_ivl [(errno_addr B, errno_addr B + 4)] a = true -> writable_at segs mem' a) /\
(forall n sz i, In (n, sz) blks -> 0 <= i < sz ->
mbyte segs mem' (bv_unsigned (ew E n) + i) = mbyte segs mem (bv_unsigned (ew E n) + i) /\
writable_at segs mem' (bv_unsigned (ew E n) + i)).
Proof using native_image_ctx LAWS AX Hstk0.
intros L A regs mem md Efree L' A' regs' mem' md' E sp_off slot_off keep blks HMR0 HP Hkc Herr Hsp Hsplo Hsl HE Hblks.
destruct HP as (HMR' & HW' & HB' & Hly & Hstab & Hregs & Hvm & Hfr & Hbk & Hscr).
pose proof (mr_owned_low B MR LAWS) as Holow.
split; [| split; [| split; [| split]]].
- intros a Ha Ha64 Hns Hnsl.
destruct (Hfr a) as [H1 H2].
+ left. exact (conj Ha Ha64).
+ intros Ho. pose proof (Holow _ _ _ _ a HMR0 Ho). lia.
+ intros Ho. pose proof (Holow _ _ _ _ a HMR' Ho). lia.
+ unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; lia.
+ intros He. destruct (HE a He) as [[X _]|X]; lia.
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. apply Hscr. unfold scratch_k, spZ. rewrite Hsp. left. exact Ha.
- intros a Ha. destruct (keep_check_nohw_sound B keep a Hkc Ha) as (Himg & Hlow & Hst & Hctx & Herrno).
destruct (Hfr a) as [H1 H2].
+ right. exact Himg.
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L A mem md a HMR0 Himg Ho).
+ intros [Ho|Ho]; [| exact (Hst Ho)]. apply Hctx. exact (ax_img AX L' A' mem' md' a HMR' Himg Ho).
+ unfold scratch_k, spZ. rewrite Hsp. intros [Hs|Hs]; [lia | exact (Herrno Hs)].
+ intros He. destruct (HE a He) as [[_ X]|X]; [exact (X Himg) | lia].
+ split; [exact H1 | intros W; apply H2; exact W].
- intros a Ha. destruct (in_ivl_In _ a Ha) as (q & Hq & Haq). destruct Hq as [<-|[]]. cbn [fst snd] in Haq.
apply Hscr. unfold scratch_k. right. exact Haq.
- intros n sz i Hin Hi. destruct (Hblks n sz Hin) as (p & HinA & HinA' & Hp). rewrite <- Hp. split.
+ apply (Hbk p sz i HinA HinA' Hi).
+ apply present_writable. rewrite <- (Hstab p sz HinA HinA').
exact (proj1 (mr_blocks B MR LAWS L' A' mem' md' p sz i HMR' HinA' Hi)).
Qed.
Theorem st_ok_after_call_ks :
forall k E ss regs pc mem md Efree L A L' A' regs' mem' md' (sp_off slot_off ra : Z) keep
(blks : list (nat * Z)) (l1 : list (nat * YP09.region)),
st_ok segs E ss (mkst regs pc mem (seg_rom segs)) -> stack_anchored E (ss_facts ss) ->
ss_atoms_lt k ss = true ->
MR L A mem md ->
call_post_k B MR stk L A regs mem md Efree L' A' regs' mem' md' ->
keep_check (B_nohw B) keep = true -> errno_addr B + 4 <= alloc_ceiling -> 0 <= errno_addr B ->
bv_unsigned (getr regs 2) = bv_unsigned (ew E 0) + sp_off ->
alloc_ceiling + stk <= bv_unsigned (getr regs 2) ->
sp_off <= slot_off -> bv_unsigned (ew E 0) + slot_off + 8 <= 2 ^ 64 ->
(forall a, Efree a -> (0 <= a < alloc_ceiling /\ ~ in_img B a) \/
  (bv_unsigned (ew E 0) + slot_off <= a < bv_unsigned (ew E 0) + slot_off + 8)) ->
(forall n sz, In (n, sz) blks -> exists p, In (p, sz) (user_blocks A) /\ In (p, sz) (user_blocks A') /\
ptr_addr L p = bv_unsigned (ew E n)) ->
relayout_ok segs (ss_mem ss) l1 = true ->
mem_atoms_lt k (map snd l1) = true ->
call_frame_check (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks (map snd l1) = true ->
slot_avoid_check (ss_facts ss) blks slot_off (map snd l1) = true ->
sr_get (ss_regs ss) 1 = SLit ra ->
st_ok segs (havoc E k (map (getr regs') caller_saved))
(mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss))
(mkst regs' (getr regs 1) mem' (seg_rom segs)).
Proof using native_image_ctx LAWS AX Hstk0.
intros k E ss regs pc mem md Efree L A L' A' regs' mem' md' sp_off slot_off ra keep blks l1
HS HSA Hat HMR0 HP Hkc Herr Herr0 Hsp Hsplo Hsl Hs64 HE Hblks Hrl Hma Hcf Hsa Hra.
assert (Hra' : getr regs 1 = Z_to_bv 64 ra).
{ destruct HS as (_ & _ & _ & _ & _ & _ & Hregs & _). rewrite (Hregs 1%bv). cbn [ms_regs mkst]. rewrite Hra. reflexivity. }
rewrite Hra'.
change (junk_upd k caller_saved) with ([] ++ junk_upd k caller_saved).
eapply (st_ok_splice_havoc segs k E ss regs regs' pc ra mem mem' (map snd l1) [] caller_saved HS Hat).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- reflexivity.
- exact Hma.
- cbn [map fst app]. apply regs_preserved_frame. destruct HP as (_ & _ & _ & _ & _ & Hregs & _). exact Hregs.
- constructor.
- destruct HS as (_ & _ & _ & _ & _ & _ & _ & HM & HG). cbn [ms_mem mkst] in HM.
pose proof YM05.alloc_ceiling_val as ACV.
assert (Hac0 : 0 <= alloc_ceiling) by lia.
destruct (call_post_frame_ks L A regs mem md Efree L' A' regs' mem' md' E sp_off slot_off keep blks
HMR0 HP Hkc Herr Hsp Hsplo Hsl HE Hblks) as (F1 & F2 & F3 & F5 & F4).
destruct (ex_intro (fun s => s = bv_unsigned (ew E 0) + slot_off) _ eq_refl) as (s & Hsdef).
rewrite <- Hsdef in F1, Hs64.
assert (Hsge : alloc_ceiling + stk <= s) by lia.
assert (G1 : forall a, alloc_ceiling <= a -> a < 2 ^ 64 -> ~ (bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off) ->
  mbyte segs (mslot s mem mem') a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs (mslot s mem mem') a)).
{ intros a Ha Ha64 Hns. destruct (Z_lt_dec a s) as [Hlt|Hge]; [| destruct (Z_lt_dec a (s + 8)) as [Hlt'|Hge']].
  - destruct (mslot_out_eq s mem mem' a ltac:(lia) ltac:(lia)) as [X Y]. rewrite X.
    destruct (F1 a Ha Ha64 Hns ltac:(lia)) as [X' Y']. split; [exact X' | intros W; apply Y; apply Y'; exact W].
  - destruct (mslot_in_eq s mem mem' a ltac:(lia) ltac:(lia)) as [X Y]. rewrite X. split; [reflexivity | apply Y].
  - destruct (mslot_out_eq s mem mem' a ltac:(lia) ltac:(lia)) as [X Y]. rewrite X.
    destruct (F1 a Ha Ha64 Hns ltac:(lia)) as [X' Y']. split; [exact X' | intros W; apply Y; apply Y'; exact W]. }
assert (G2 : forall a, bv_unsigned (ew E 0) + sp_off - stk <= a < bv_unsigned (ew E 0) + sp_off -> writable_at segs (mslot s mem mem') a).
{ intros a Ha. apply (mslot_out_eq s mem mem' a ltac:(lia) ltac:(lia)). apply F2. exact Ha. }
assert (G3 : forall a, in_ivl keep a = true ->
  mbyte segs (mslot s mem mem') a = mbyte segs mem a /\ (writable_at segs mem a -> writable_at segs (mslot s mem mem') a)).
{ intros a Ha. destruct (keep_check_nohw_sound B keep a Hkc Ha) as (_ & Hlow & _).
  destruct (mslot_out_eq s mem mem' a ltac:(lia) ltac:(lia)) as [X Y]. rewrite X.
  destruct (F3 a Ha) as [X' Y']. split; [exact X' | intros W; apply Y; apply Y'; exact W]. }
assert (G5 : forall a, in_ivl [(errno_addr B, errno_addr B + 4)] a = true -> writable_at segs (mslot s mem mem') a).
{ intros a Ha. pose proof (F5 a Ha) as W.
  destruct (in_ivl_In _ a Ha) as (q & Hq & Haq). destruct Hq as [<-|[]]. cbn [fst snd] in Haq.
  apply (mslot_out_eq s mem mem' a ltac:(lia) ltac:(lia)). exact W. }
assert (G4 : forall n sz i, In (n, sz) blks -> 0 <= i < sz ->
  mbyte segs (mslot s mem mem') (bv_unsigned (ew E n) + i) = mbyte segs mem (bv_unsigned (ew E n) + i) /\
  writable_at segs (mslot s mem mem') (bv_unsigned (ew E n) + i)).
{ intros n sz i Hin Hi. destruct (Hblks n sz Hin) as (p & HinA & _ & Hp).
  destruct (mr_blocks B MR LAWS L A mem md p sz i HMR0 HinA Hi) as (_ & Hlo & Hhi & _).
  destruct (mslot_out_eq s mem mem' (bv_unsigned (ew E n) + i) ltac:(lia) ltac:(lia)) as [X Y].
  rewrite X. destruct (F4 n sz i Hin Hi) as [X' Y']. split; [exact X' | apply Y; exact Y']. }
assert (HM2 : mem_ok segs E (mslot s mem mem') (map snd l1)).
{ apply (mem_ok_call_frame segs (ss_facts ss) sp_off stk keep [(errno_addr B, errno_addr B + 4)] blks E mem (mslot s mem mem') G1 G2 G3 G5 G4 HG HSA).
  + eapply mem_ok_relayout; [exact HM | exact Hrl].
  + exact Hcf. }
apply (YL0a.mem_ok_ext_same segs E (mslot s mem mem') mem' (map snd l1) HM2).
intros r x Hr Hx.
destruct (mem_ok_region segs E _ _ r HM2 Hr) as (Hb0 & Hb1 & _).
assert (Hav := slot_avoid_sound E (ss_facts ss) L A mem md blks slot_off (map snd l1) r HG HMR0
  ltac:(intros n sz Hin; destruct (Hblks n sz Hin) as (p & Hp & _ & Hpa); exists p; auto)
  ltac:(lia) Hsa Hr).
rewrite <- Hsdef in Hav.
symmetry. apply mslot_out; lia.
Qed.
End u.
End t.
Print Assumptions st_ok_after_call_ks.
Print Assumptions call_post_frame_ks.

End NativeWorldImage.

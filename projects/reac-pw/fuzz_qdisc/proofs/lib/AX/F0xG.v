(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AF0x.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AF0x.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl3.v, with its module paths changed; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl3.v (donor image sha256 61768cf4739b), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/reac-pw/fuzz_qdisc/proofs/lib/A/AF0x.v and A/AFl3.v at commit theorem-labs/oss-verify-proofs@eedd214b4ade: the lemmas of those files that the unwind walk uses, over a list of segments or over an image record (AX/Img.v) in place of tfibsegs and the image's constants; apresent_writable without its address premise, which its proof did not use; st_ok_chunk_val and memv for a chunk that a checked fact of AX/Cert.v names. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN3v YI04 YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import Img Cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Section s. Context {segs : list Segment} {fx : YK11.FPState}.
Lemma mbyte_mrestrict_same : forall (H : word -> bool) (mem mem' : word -> option byte) a,
mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a) -> mbyte segs (mrestrict H mem') a = mbyte segs (mrestrict H mem) a.
Proof. intros H mem mem' a E. unfold mbyte, mrestrict. rewrite E. reflexivity. Qed.
Lemma val_mem_frame : forall (H : word -> bool) (mem mem' : word -> option byte) a (n : nat) v,
(forall k, (k < n)%nat -> mem' (Z_to_bv 64 (a + Z.of_nat k)) = mem (Z_to_bv 64 (a + Z.of_nat k))) ->
val_mem segs (mrestrict H mem) a n v -> val_mem segs (mrestrict H mem') a n v.
Proof. intros H mem mem' a n v He Hv k Hk. rewrite (mbyte_mrestrict_same H mem mem' _ (He k Hk)). exact (Hv k Hk). Qed.
Lemma apresent_same : forall (H : word -> bool) (mem mem' : word -> option byte) a,
mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a) -> apresent H mem a -> apresent H mem' a.
Proof. intros H mem mem' a E [Hh [b Hb]]. split; [exact Hh|]. exists b. rewrite E. exact Hb. Qed.
Lemma st_ok_window_writable : forall (H : word -> bool) E ss ms i r a,
st_ok segs E ss (restrict H ms) -> nth_error (ss_mem ss) i = Some r ->
base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
writable_at segs (mrestrict H (ms_mem ms)) a.
Proof.
intros H E ss ms i r a HS Hi Ha.
pose proof (st_ok_mem_ok segs E ss _ HS) as (_ & Hrs & _). cbn [ms_mem restrict] in Hrs.
pose proof (proj1 (Forall_forall _ _) Hrs r (nth_error_In _ _ Hi)) as (_ & _ & Hw & _).
replace a with (base_val E (YP09.r_base r) + (a - base_val E (YP09.r_base r))) by lia. apply Hw. lia.
Qed.
Lemma aview_same : forall (H : word -> bool) (mem mem' : word -> option byte) a,
mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a) -> aview segs H mem' a = aview segs H mem a.
Proof. intros H mem mem' a E. unfold aview. rewrite (mbyte_mrestrict_same H mem mem' a E). reflexivity. Qed.
Lemma aview_range : forall H mem a v, aview segs H mem a = Some v -> 0 <= v < 256.
Proof.
intros H mem a v Hv. unfold aview in Hv. destruct (mbyte segs (mrestrict H mem) a) as [b|]; [|discriminate].
cbn in Hv. injection Hv as <-. pose proof (bv_unsigned_in_range 8 b) as X. unfold bv_modulus in X. cbn in X. lia.
Qed.
Lemma rdword_range : forall H mem a v, rdword (aview segs H mem) a = Some v -> 0 <= v < 2 ^ 64.
Proof.
intros H mem a v Hw. unfold rdword in Hw.
destruct (aview segs H mem a) as [b0|] eqn:E0; [|discriminate].
destruct (aview segs H mem (a + 1)) as [b1|] eqn:E1; [|discriminate].
destruct (aview segs H mem (a + 2)) as [b2|] eqn:E2; [|discriminate].
destruct (aview segs H mem (a + 3)) as [b3|] eqn:E3; [|discriminate].
destruct (aview segs H mem (a + 4)) as [b4|] eqn:E4; [|discriminate].
destruct (aview segs H mem (a + 5)) as [b5|] eqn:E5; [|discriminate].
destruct (aview segs H mem (a + 6)) as [b6|] eqn:E6; [|discriminate].
destruct (aview segs H mem (a + 7)) as [b7|] eqn:E7; [|discriminate].
injection Hw as <-.
pose proof (aview_range _ _ _ _ E0). pose proof (aview_range _ _ _ _ E1). pose proof (aview_range _ _ _ _ E2). pose proof (aview_range _ _ _ _ E3).
pose proof (aview_range _ _ _ _ E4). pose proof (aview_range _ _ _ _ E5). pose proof (aview_range _ _ _ _ E6). pose proof (aview_range _ _ _ _ E7).
lia.
Qed.
Lemma st_ok_add_alias : forall E ss ms (a b : sv),
st_ok segs E ss ms -> sv_denot E a = sv_denot E b ->
st_ok segs E (mkSS (ss_pc ss) (ss_regs ss) (ss_mem ss) (ss_resv ss)
(mkFacts (f_atoms (ss_facts ss)) (f_conds (ss_facts ss)) ((a, b) :: f_alias (ss_facts ss)))) ms.
Proof.
intros E ss ms a b (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & (G1 & G2 & G3)) Hab.
unfold st_ok; cbn. repeat (split; [assumption|]). exact G3.
Qed.
Lemma st_ok_add_region : forall E ss ms r,
st_ok segs E ss ms -> YP09.region_wf r = true -> region_ok segs E (ms_mem ms) r ->
all_disjoint E r (ss_mem ss) ->
st_ok segs E (mkSS (ss_pc ss) (ss_regs ss) (r :: ss_mem ss) (ss_resv ss) (ss_facts ss)) ms.
Proof.
intros E ss ms r (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (W & O & D) & H9) Hwf Hr Hd.
unfold st_ok; cbn. repeat (split; [assumption|]). split; [|exact H9].
split; [cbn; rewrite Hwf; exact W|]. split; [constructor; assumption|]. split; assumption.
Qed.
Lemma region_ok_window : forall E (m : word -> option byte) n b lo hi wlo whi,
bv_unsigned (ew E n) = b -> 0 <= b + lo -> b + hi <= 2 ^ 64 ->
(forall a, b + wlo <= a < b + whi -> writable_at segs m a) ->
region_ok segs E m (YP09.mkRegion (Some n) lo hi wlo whi []).
Proof.
intros E m n b lo hi wlo whi Hn Hlo Hhi Hw. unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite Hn. split; [lia|]. split; [lia|]. split; [|constructor]. intros o Ho. apply Hw. lia.
Qed.
Lemma region_ok_lit : forall E (m : word -> option byte) a (w : N) v,
val_mem segs m a (N.to_nat w) v -> 0 <= v < 2 ^ (8 * Z.of_N w) -> Z.of_N w <= 8 -> 0 <= a -> a + Z.of_N w <= 2 ^ 64 ->
region_ok segs E m (YP09.mkRegion None a (a + Z.of_N w) 0 0 [YP09.mkChunk a (CVal w (SLit v))]).
Proof.
intros E m a w v Hv Hr Hw Ha Hh. unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. apply Forall_cons; [|apply Forall_nil].
eapply chunk_ok_val; [reflexivity | exact Hr | exact Hw | rewrite Z.add_0_l; exact Hv].
Qed.
Lemma region_ok_atom8 : forall E (m : word -> option byte) a k v,
val_mem segs m a 8 v -> ew E k = Z_to_bv 64 v -> 0 <= v < 2 ^ 64 -> 0 <= a -> a + 8 <= 2 ^ 64 ->
region_ok segs E m (YP09.mkRegion None a (a + 8) 0 0 [YP09.mkChunk a (CVal 8 (SOff k 0))]).
Proof.
intros E m a k v Hv Hk Hr Ha Hh. unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. apply Forall_cons; [|apply Forall_nil].
eapply (chunk_ok_val segs E m 0 a 8 (SOff k 0) v); [| exact Hr | cbn; lia | rewrite Z.add_0_l; exact Hv].
cbn [sv_denot]. rewrite Hk, unsigned_lit_small by exact Hr. f_equal. lia.
Qed.
(* A/AF0x.v's apresent_writable and apresent_writable_off without their address premise: wview reads a present
   byte from memory before it looks at the segments, so the premise was not used *)
Lemma apresent_writableI : forall (H : word -> bool) mem a, apresent H mem a -> writable_at segs (mrestrict H mem) a.
Proof. intros H mem a [Hh [b Hb]]. unfold writable_at, wview, mrestrict. rewrite Hh, Hb. discriminate. Qed.
End s.
(* A/AF0x.v's st_ok_chunk_val with the chunk named by a checked fact (AX/Cert.v's chunk_is), and A/AFl3.v's memv
   on it: memv_f leaves the address, the value and its range as goals; memv_c finds the fact in the context *)
Section c. Variable segs : list Segment. Context {fx : YK11.FPState}.
Lemma chunk_val_c : forall (H : word -> bool) E ss ms i j b off (n : N) e v a,
st_ok segs E ss (restrict H ms) -> chunk_is ss i j b off n e = true -> a = base_val E b + off ->
sv_denot E e = Z_to_bv 64 v -> 0 <= v < 2 ^ (8 * Z.of_N n) -> Z.of_N n <= 8 ->
val_mem segs (mrestrict H (ms_mem ms)) a (N.to_nat n) v.
Proof.
intros H E ss ms i j b off n e v a HS Hc -> He Hv Hn. unfold chunk_is in Hc.
destruct (nth_error (ss_mem ss) i) as [r|] eqn:Hi; [|discriminate].
destruct (nth_error (YP09.r_chunks r) j) as [[o [n' e'| | |]]|] eqn:Hj; rewrite ?andb_false_r in Hc; try discriminate.
apply andb_prop in Hc as [Hb Hc]. apply andb_prop in Hc as [Hc He']. apply andb_prop in Hc as [Ho Hn'].
apply obase_eqb_eq in Hb. apply Z.eqb_eq in Ho. apply N.eqb_eq in Hn'. apply sv_eqb_eq in He'. subst.
pose proof (st_ok_mem_ok segs E ss _ HS) as (_ & Hrs & _). cbn [ms_mem restrict] in Hrs.
pose proof (proj1 (Forall_forall _ _) Hrs r (nth_error_In _ _ Hi)) as (_ & _ & _ & Hcs).
apply (val_of_chunk_ok segs E _ _ off n e v); [| exact He | exact Hv | exact Hn].
exact (proj1 (Forall_forall _ _) Hcs _ (nth_error_In _ _ Hj)).
Qed.
End c.
Ltac memv_f HS F :=
lazymatch goal with |- val_mem _ _ ?a ?n ?v =>
lazymatch type of HS with st_ok ?segs ?E ?ss (restrict ?H ?ms) =>
lazymatch type of F with chunk_is _ ?i ?j ?b ?off ?nn ?e = true =>
eapply (chunk_val_c segs H E ss ms i j b off nn e v a HS F);
[ cbn [base_val]
| | lazymatch goal with |- _ <= _ < ?p => let q := eval vm_compute in p in change p with q end
| cbn; lia ]
end end end.
Ltac memv_c HS i j :=
lazymatch type of HS with st_ok _ _ ?ss _ =>
lazymatch goal with C : chunk_is ss i j _ _ _ _ = true |- _ => memv_f HS C end end.
Lemma rdword_ext : forall (rd rd' : Z -> option Z) a v,
(forall i, 0 <= i < 8 -> rd' (a + i) = rd (a + i)) -> rdword rd a = Some v -> rdword rd' a = Some v.
Proof.
intros rd rd' a v He Hv. unfold rdword in *. replace a with (a + 0) in Hv |- * by lia. rewrite <- !Z.add_assoc in *. cbn [Z.add] in *.
rewrite !He by lia. exact Hv.
Qed.
Lemma regs_preserved_intro : forall regs regs' : bvmap 5 word,
getr regs' 2%bv = getr regs 2%bv -> getr regs' 3%bv = getr regs 3%bv -> getr regs' 4%bv = getr regs 4%bv ->
getr regs' 8%bv = getr regs 8%bv -> getr regs' 9%bv = getr regs 9%bv -> getr regs' 18%bv = getr regs 18%bv ->
getr regs' 19%bv = getr regs 19%bv -> getr regs' 20%bv = getr regs 20%bv -> getr regs' 21%bv = getr regs 21%bv ->
getr regs' 22%bv = getr regs 22%bv -> getr regs' 23%bv = getr regs 23%bv -> getr regs' 24%bv = getr regs 24%bv ->
getr regs' 25%bv = getr regs 25%bv -> getr regs' 26%bv = getr regs 26%bv -> getr regs' 27%bv = getr regs 27%bv ->
regs_preserved regs regs'.
Proof.
intros regs regs'. intros. intros r Hr. unfold callee_saved in Hr.
assert (X : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
clear Hr.
destruct X as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]].
{ replace (Z_to_bv 5 2) with (2%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 3) with (3%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 4) with (4%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 8) with (8%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 9) with (9%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 18) with (18%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 19) with (19%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 20) with (20%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 21) with (21%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 22) with (22%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 23) with (23%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 24) with (24%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 25) with (25%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 26) with (26%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
{ replace (Z_to_bv 5 27) with (27%bv : bv 5) by (apply bv_eq; reflexivity). assumption. }
Qed.
Definition in_wrangeb (E : env) (rs : smem) (a : Z) : bool :=
existsb (fun r => (base_val E (YP09.r_base r) + YP09.r_wlo r <=? a) && (a <? base_val E (YP09.r_base r) + YP09.r_whi r))%bool rs.
Lemma in_wrangeb_false : forall E rs a, in_wrangeb E rs a = false -> ~ in_wrange E rs a.
Proof.
intros E rs a H (r & Hin & Ha). unfold in_wrangeb in H.
assert (X : existsb (fun r => (base_val E (YP09.r_base r) + YP09.r_wlo r <=? a) && (a <? base_val E (YP09.r_base r) + YP09.r_whi r))%bool rs = true).
{ apply existsb_exists. exists r. split; [exact Hin|]. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
rewrite X in H. discriminate H.
Qed.
Lemma in_wrangeb_true : forall E rs a, in_wrangeb E rs a = true ->
exists i r, nth_error rs i = Some r /\ base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r.
Proof.
intros E rs a H. unfold in_wrangeb in H. apply existsb_exists in H as (r & Hin & Hb).
apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
destruct (In_nth_error _ _ Hin) as [i Hi]. exists i, r. split; [exact Hi | lia].
Qed.
Lemma in_wrange_of_windows : forall E rs rs' a, windows rs' = windows rs -> in_wrange E rs a -> in_wrange E rs' a.
Proof.
intros E rs rs' a Hw (r & Hin & Hr).
assert (X : In (YP09.r_base r, YP09.r_wlo r, YP09.r_whi r) (windows rs')).
{ rewrite Hw. unfold windows. exact (in_map (fun r0 => (YP09.r_base r0, YP09.r_wlo r0, YP09.r_whi r0)) rs r Hin). }
unfold windows in X. apply in_map_iff in X as (r' & Heq & Hin'). injection Heq as H1 H2 H3.
exists r'. split; [exact Hin'|]. rewrite H1, H2, H3. exact Hr.
Qed.
Section f. Context (I : aimg) (IOK : aimg_ok I) {fx : YK11.FPState} {rc : YM05.RunCeil}.
#[local] Abbreviation segs := (ai_segs I).
Definition zone3casesI (x sz : Z) : Prop :=
x + sz <= ai_img_lo I \/ (ai_img_end I <= x /\ x + sz <= kLowShadowBeg) \/ (kHighMemBeg <= x /\ x + sz <= ASAN_CEIL).
Definition zone3I (x sz : Z) : Prop := 4096 <= x /\ x + sz <= ASAN_CEIL /\ zone3casesI x sz.
Lemma zone3_introI : forall ly x sz, img_coverI I ly -> 0 <= sz ->
in_app x sz -> zdisjoint (x, sz) (ly_img ly) -> zone3I x sz.
Proof.
intros ly x sz [C1 C2] Hsz [A1 A2] D. unfold zdisjoint in D. cbn [fst snd] in D.
pose proof ASAN_CEIL_range as [CR _]. unfold zone3I, zone3casesI, kLowShadowBeg, kHighMemBeg in *. lia.
Qed.
Lemma zone3_off_imgI : forall x sz a, zone3I x sz -> x <= a < x + sz -> off_imgI I a.
Proof.
intros x sz a (Z0 & Z1 & Z2) Ha. pose proof ASAN_CEIL_range as [CR _]. pose proof (ai_rng _ IOK) as R.
unfold off_imgI, zone3casesI, kLowShadowBeg, kHighMemBeg in *. lia.
Qed.
Lemma writable_off_apresentI : forall (H : word -> bool) mem a,
off_imgI I a -> writable_at segs (mrestrict H mem) a -> apresent H mem a.
Proof.
intros H mem a Ha Hw. pose proof (ai_rng _ IOK) as R. unfold writable_at, wview, mrestrict in Hw. unfold apresent.
assert (F : find_segment segs a 1 = None) by (destruct Ha as [Ha|Ha]; [apply (ai_find_lo _ IOK) | apply (ai_find_hi _ IOK)]; lia).
rewrite (unsigned_lit_small a) in Hw by (unfold off_imgI, kLowShadowBeg in *; lia). rewrite F in Hw.
destruct (H (Z_to_bv 64 a)) eqn:Hh; [exfalso; apply Hw; reflexivity|].
split; [reflexivity|]. destruct (mem (Z_to_bv 64 a)) as [b|]; [exists b; reflexivity | exfalso; apply Hw; reflexivity].
Qed.
Lemma st_ok_window_apresent_offI : forall (H : word -> bool) E ss ms i r a,
st_ok segs E ss (restrict H ms) -> nth_error (ss_mem ss) i = Some r ->
base_val E (YP09.r_base r) + YP09.r_wlo r <= a < base_val E (YP09.r_base r) + YP09.r_whi r ->
off_imgI I a -> apresent H (ms_mem ms) a.
Proof.
intros H E ss ms i r a HS Hi Ha Hhi. apply writable_off_apresentI; [exact Hhi|].
eapply st_ok_window_writable; eassumption.
Qed.
End f.

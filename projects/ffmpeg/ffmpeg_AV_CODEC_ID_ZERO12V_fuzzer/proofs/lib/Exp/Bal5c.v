(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0t.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0t.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the refused munmap branch keeps the region). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0t.v: its free_spec adapted to track RelX across free in the ZERO12V proof. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal4b Bal5a Bal5b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.

(** free_EMP, part 3: free carries RelX [], so it preserves EMP. The proof is YO0t's free_spec with RelX added. *)
Lemma MonoC_metas X c s s' : st_metas s' = st_metas s -> MonoC X c s s'.
Proof. intros E q a U S G. exists a. split; [apply (usedX_metas X s s' q a E); exact U | auto]. Qed.

Theorem free_RelX U s g am idx fr (Q : unit * astate -> Prop) :
Inv [] None U s -> (forall c, 0 <= U c) -> usedX [] s g am -> 0 <= idx <= am_last am ->
ss_fr (nth_slot am idx) = Some fr -> fr_kind fr = FUser ->
(forall s', Inv [] None U s' ->
(forall q a, usedX [] s' q a -> exists a0, usedX [] s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0) ->
(exists l1 l2, ublist s = l1 ++ ((frame_ptr am idx fr, fr_n fr), (g, idx)) :: l2 /\ ublist s' = l1 ++ l2) ->
RelX [] s s' -> Q (tt, s')) ->
itok (free (Some (frame_ptr am idx fr)) s) Q.
Proof.
intros HI HU Hu Hidx Hfr Hk HQ.
pose proof (usedX_MT _ _ _ _ Hu) as [Mg NXg].
pose proof (inv_groups HI g am Hu) as G. pose proof G as ((Glast & Gaidx & Glen & Gav & Gfrn & Gdisj & Gabove & Gavp & Gfra) & Gml & Gsl & Gcl & Gmp & Gns).
pose proof (Gsl idx Hidx) as (_ & _ & S3). rewrite Hfr in S3. destruct S3 as (Hal & _ & _ & _).
assert (Hscr : am_sc am = 63 \/ 0 <= am_sc am < 48) by (destruct Gcl as [(C & _) | (C & _)]; [left | right]; exact C).
unfold free. mbinds. unfold find_frame. mbinds. apply itok_get. msimp.
rewrite (find_frame_in_spec [] None U s HI g am idx fr Hu Hidx Hfr). apply itok_ret. msimp.
mbinds. eapply itok_getm; [exact Mg|]. msimp. cbn zeta.
mbinds. eapply release_slot_spec; [exact HI | exact Hu | exact Hidx | exact Hfr | exact Hk |].
intros s1 x Es1 Hx HI1. msimp.
assert (M01 : forall c, MonoC [] c s s1).
{ intros c. rewrite Es1. apply (MonoC_upd_same _ _ _ g am); [exact Hu | apply (proj1 (proj2 (proj2 (upd_slot_fields am idx x)))) | apply gempty_upd_slot]. }
assert (DEL : forall s', ub_same s1 s' -> exists l1 l2, ublist s = l1 ++ ((frame_ptr am idx fr, fr_n fr), (g, idx)) :: l2 /\ ublist s' = l1 ++ l2).
{ intros s' UB'. pose proof (inv_groups HI g am Hu) as ((_ & _ & Glen0 & _) & _).
destruct (ublist_upd_slot s g am idx x (proj1 (inv_keys HI)) (proj1 (usedX_MT _ _ _ _ Hu)) Hidx Glen0) as (l1 & l2 & E1 & E2).
exists l1, l2. rewrite (ub_same_ublist _ _ UB'), Es1, E2, E1. unfold slot_block, slotst_block. rewrite Hfr, Hk, Hx. split; reflexivity. }
set (am1 := upd_slot am idx x) in Es1.
assert (U1 : usedX [] s1 g am1) by (rewrite Es1; apply usedX_upd; left; auto).
pose proof (upd_slot_fields am idx x) as (Fm & Fl & Fsc & Fml & Fst & Fex & Fss). fold am1 in Fm, Fl, Fsc, Fml, Fst, Fex, Fss.
assert (Flk : (am_prev am1, am_next am1) = (am_prev am, am_next am) /\ am_freed am1 = am_freed am /\ am_avail am1 = am_avail am).
{ subst am1. destruct am; repeat split; reflexivity. }
destruct Flk as (Flk & Ffr & Fav).
assert (Hbits : Z.testbit (am_freed am) idx = false /\ Z.testbit (am_avail am) idx = false).
{ unfold allocated in Hal. rewrite Z.lor_spec in Hal. destruct (Z.testbit (am_avail am) idx), (Z.testbit (am_freed am) idx); cbn in Hal; try discriminate; auto. }
destruct Hbits as [Hfb Hab].
mbinds. apply itok_massert.
{ apply Z.eqb_eq. apply bits_inj_nonneg. intros j Hj. rewrite Z.land_spec, Z.lor_spec, testbit_bit, Z.bits_0 by lia.
destruct (Z.eq_dec idx j) as [<-|Hne]; [rewrite Hfb, Hab, Z.eqb_refl; reflexivity|].
replace (idx =? j) with false by (symmetry; apply Z.eqb_neq; exact Hne). apply andb_false_r. }
msimp.
pose proof (ring_facts [] None U s g am HI Hu) as RF.
destruct (negb (am_freed am =? 0) && negb (Z.lor (am_freed am) (am_avail am) + bit idx =? ones (am_last am))) eqn:Ebr.
-
apply andb_prop in Ebr as [Efr0 Emk]. assert (Hfr0 : am_freed am <> 0) by (destruct (am_freed am =? 0) eqn:E; [discriminate | apply Z.eqb_neq in E; exact E]).
assert (Hsc : 0 <= am_sc am < 48).
{ destruct Hscr as [H63|H]; [|exact H]. exfalso. destruct Gcl as [(_ & _ & _ & _ & C5 & _) | (C & _)]; [exact (Hfr0 C5) | lia]. }
destruct (RF ltac:(lia) ltac:(lia)) as (RF1 & RF2 & RF3).
assert (Hlinked : (am_prev am, am_next am) <> (None, None)) by (intros HL; destruct (RF1 HL) as [_ E]; exact (Hfr0 E)).
assert (Hstr : class_size (am_sc am) <= stride_of am).
{ destruct Gcl as [(C & _) | (_ & CN1 & _)]; [lia|]. destruct (Z_lt_dec (stride_of am) (class_size (am_sc am))) as [Hlt|]; [|lia].
exfalso. destruct (CN1 Hlt) as [Hl0 _]. apply Hfr0. apply mask_zero_of_bits; [exact Gfrn|]. intros j Hj.
destruct (Z.eq_dec j idx) as [->|Hne]; [exact Hfb|]. destruct (Gabove j ltac:(lia)) as [_ B]. exact B. }
mbinds. eapply itok_getm; [rewrite Es1; apply MT_upd_same|]. msimp. apply itok_setm'.
rewrite (add_bit_lor (am_freed am) idx ltac:(lia) Hfb). rewrite <- Ffr.
assert (RX : RelX [] s (upd_meta g (MUsed (am_set_freed (Z.lor (am_freed am1) (bit idx)) am1)) s1)).
{ apply (RelX_pre _ s s1 _ M01). intros c. left. apply (MonoC_upd_same _ _ _ g am1); [exact U1 | reflexivity |].
  intros Hg. exfalso.
  assert (Hfull : Z.lor (am_freed am) (am_avail am) + bit idx = ones (am_last am)).
  { apply (gempty_full_mask am (am_set_freed (Z.lor (am_freed am1) (bit idx)) am1) idx (proj1 G) Hidx Hab Hfb);
    [exact Fav | exact Fl | exact (f_equal (fun z => Z.lor z (bit idx)) Ffr) | exact Hg]. }
  rewrite Hfull, Z.eqb_refl in Emk. discriminate. }
apply HQ; [| | | exact RX].
+ apply (set_freed_Inv [] U s1 g idx am1 HI1 U1); [rewrite Fsc; exact Hsc | rewrite Flk; exact Hlinked | rewrite Fsc, Fst; exact Hstr].
+ intros q a Hq. apply usedX_upd in Hq. destruct Hq as [(-> & _ & E) | (Hne & Hq)].
* injection E as <-. exists am. split; [exact Hu|]. rewrite <- Fm, <- Fml. destruct am1; split; reflexivity.
* rewrite Es1 in Hq. apply usedX_upd in Hq. destruct Hq as [(E & _) | (_ & Hq)]; [exfalso; exact (Hne E)|]. exists a. auto.
+ apply DEL. apply ub_same_upd_In; [eapply MT_Some_In_keys; exact (proj1 (usedX_MT _ _ _ _ U1))|].
rewrite (proj1 (usedX_MT _ _ _ _ U1)). cbn. apply blocks_of_freed.
-
mbinds. eapply (nontrivial_free_RelX NEST_FUEL [] U s1 g idx am1); [exact HI1 | exact U1 | exact HU | | |].
+ rewrite Flk, Ffr, Fsc. replace (active_hd s1 (am_sc am)) with (active_hd s (am_sc am)) by (rewrite Es1; reflexivity).
intros HL Hnh. destruct Hscr as [H63|Hsc].
{ exfalso. destruct (inv_rings HI) as (_ & _ & D). destruct (D g am Hu H63) as [P N]. apply HL. rewrite P, N. reflexivity. }
destruct (RF ltac:(lia) ltac:(lia)) as (_ & _ & RF3). apply RF3; [exact HL | exact Hnh | intros; discriminate].
+ rewrite Fsc. apply fneed_le. destruct Hscr as [H|H]; lia.
+ intros [mi s2] (HI2 & Cr2 & UB2 & Hmi) R2. cbn [fst snd] in *. msimp.
assert (C2 : forall q a, usedX [] s2 q a -> exists a0, usedX [] s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0).
{ intros q a Hq. destruct (Cr2 q a Hq) as (a1 & H1 & E1 & F1). rewrite Es1 in H1. apply usedX_upd in H1.
destruct H1 as [(-> & _ & E) | (Hne & H0)].
- injection E as <-. exists am. split; [exact Hu|]. split; congruence.
- exists a1. auto. }
destruct mi as [[r len]|].
* destruct Hmi as (rg & Hr & Hkd & Hl & Hlen & Hlen0 & Hno).
mbinds. apply itok_ask.
{ cbn [req_ok]. exists rg. split; [exact Hr|]. split; [exact Hkd|]. split; [exact Hl|]. split; [exact Hlen|]. split; [exact Hlen0|].
apply Forall_forall. intros [q a] Hin Hml. cbn [snd] in *.
apply (used_metas_iff s2 q a (proj1 (inv_keys HI2))) in Hin.
exact (Hno q a (usedX_intro [] s2 q a eq_refl Hin) Hml). }
intros z _. msimp. eapply upd_region_kill_spec; [exact HI2 | exact Hr | exact Hkd | exact Hno |].
intros s3 HI3 Em3 _. apply HQ; [exact HI3| | | apply (RelX_post _ _ s2); [apply (RelX_pre _ _ s1); [exact M01 | exact R2] | intros c; apply MonoC_metas; exact Em3]].
-- intros q a Hq. apply C2. unfold usedX, MTX, MT in *. rewrite Em3 in Hq. exact Hq.
-- apply DEL. eapply ub_same_trans; [exact UB2 | apply ub_same_metas; exact Em3].
* apply itok_ret. apply HQ; [exact HI2 | exact C2 | apply DEL; exact UB2 | apply (RelX_pre _ _ s1); [exact M01 | exact R2]].
Qed.

Section a. Context {fx : PropExec.FPState}.
Theorem free_EMP A p n tr u A' : WF A -> In (p, n) (user_blocks A) -> EMP A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> EMP A'.
Proof.
intros HW Hin HE Hp _. destruct (user_blocks_frame A p n HW Hin) as (g & am & idx & fr & Hu & Hi & Hfr & Hk & _ & ->).
pose proof (free_RelX U0 A g am idx fr (fun r => RelX [] A (snd r)) HW U0_nonneg Hu Hi Hfr Hk (fun s' _ _ _ R => R)) as T.
apply (RelX_EMP A); [exact HE|]. exact (leaves_cpath _ _ _ _ (itok_leaves _ _ T) Hp).
Qed.
End a.
Print Assumptions free_EMP.

(* copied from cgif_file lib/A/YD1z.v by rules r1,r2,r3,r6,r9,rC, generator c03cd3ee83e0f39cd4fe9d090fe9d53155314a0005789c623a860de97ecb6274 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YD1z.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: image B's twin of lib/A/AD1zcf.v (a working branch): A's hand
   edits to its generator copy, applied to this generator copy with image B's modules and numerals (row A3). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the input-owned, top-anchored launch stack; the model's channel reader that fdchan asks for beside the descriptor (cs_ok's co_rdr, proved at the launch); the header, refusal and grow calls at hdr_tfa's and Section Gr's launch binders). *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import AsanUbsan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YO0d YO0f.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK11 YK00 YK0h YK14 YK1b YK15 YK18 YK0p YP0n YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP08 YP03 YP0g YN3q YN3v YI04 YL0a YL0b YL09 YK04 YA0i YA0n YA0o YA0p YA0m YK09 YA0e YG00 YG0a YG01 YG0k YG0f YG0v YG0n YG0d.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YCe5 YB1v YB12 YF0l YB1h YB13 YF0m YD2j YD2i YD1t YD1ycf YD20.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YD2n.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YD1vcf YD26cf YD24cf YD21 YD25cf YD23cf.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require YD2acf.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YO05 YO09 YO06 YO01.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma pow2_mod_65536 : forall cap e, 0 <= e -> cap = 2 ^ e -> 65536 <= cap -> cap mod 65536 = 0.
Proof.
intros cap e He -> Hge.
assert (16 <= e) by (destruct (Z.lt_ge_cases e 16) as [Hlt|]; [| lia]; exfalso; pose proof (Z.pow_lt_mono_r 2 e 16 ltac:(lia) ltac:(lia) Hlt); change (2 ^ 16) with 65536 in *; lia).
replace e with ((e - 16) + 16) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 16) with 65536. apply Z_mod_mult.
Qed.
Lemma file_read_slice : forall data len want j,
0 <= len -> 0 <= want ->
(j < length (file_read data (Z_to_bv 64 len) (Z_to_bv 64 want)))%nat ->
len < 2 ^ 64 -> want < 2 ^ 64 ->
nth_error (file_read data (Z_to_bv 64 len) (Z_to_bv 64 want)) j = nth_error data (Z.to_nat len + j)%nat.
Proof.
intros data len want j Hl Hw Hj Hl64 Hw64. rewrite file_read_unguarded in *. rewrite length_firstn in Hj.
rewrite nth_error_firstn. destruct (Nat.ltb_spec j (word_to_nat (Z_to_bv 64 want))); [|lia].
rewrite nth_error_skipn. unfold word_to_nat. rewrite u64_lit by lia. reflexivity.
Qed.
Lemma S_T_regs : sr_get (ss_regs S_T) 19%bv = sv_len1 /\ sr_get (ss_regs S_T) 21%bv = SOff A_CAP 0 /\ ss_pc S_T = TPC
/\ sr_get (ss_regs S_RDn) 9%bv = SOff A_BUF 0 /\ sr_get (ss_regs S_RDn) 19%bv = sv_len1 /\ sr_get (ss_regs S_RDn) 21%bv = SOff A_CAP 0
/\ ss_atoms_lt 78 S_HDR = true /\ facts_atoms_lt 60 RD_facts = true.
Proof. vm_compute. repeat split; reflexivity. Qed.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YE2k YD1ucf.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YG0dcf YG0ncf YG0ucf YGcfNames.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require YD1w_cf.

Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {LS : lib_shape}.
Context {ci : YGcfNames.CfImg} {cp : YGcfNames.CfParams}.

Section g.
Variable B : asyms.
(* the cf allocator's non-primary room (B/YD1w_cf.v), threaded to the header cut point (hdr_tfa) *)
Variable NP : astate -> Prop.
Hypothesis NPT : YD1w_cf.iface_room_np_tail NP.
Hypothesis NPS : YD1w_cf.iface_room_np_step NP.
Hypothesis HB : TfibSyms B.
Hypothesis ARL : AR_laws_cf tfibsegs B.
Hypothesis ML : model_laws_cf (as_universe B).
Hypothesis MSITE : malloc_site_tfa B.
Hypothesis RCHK : read_check_tfa B.
Hypothesis MCPY : memcpy_site_tfa B.
(* route R: the world relation of the free step (B/YD1vcf.v free_site_tfa), passed to B/YD23cf.v gr_grow *)
Variable R : world tfibsegs -> world tfibsegs -> Prop.
Hypothesis R_refl : forall W, R W W.
Hypothesis R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3.
Hypothesis WLE_R : forall W W', @wle tfibsegs W W' -> R W W'.
Hypothesis FREE : free_site_tfa B R.
(* A Theorem Labs lane #7: the run count (B/YD1vcf.v NS) and its malloc / free steps (B/YD23cf.v gr_grow's), at the text of
   B/CfRBridgeRulesB.v nsec_malloc_cf / nsec_free_cf with NS for nsec_cf; the loop carries
   NS S <= NS init_state + ns_pre cap from the buffer's first malloc to the header cut point (hdr_tfa) *)
Variable NS : astate -> Z.
Hypothesis nsec_malloc_cf : forall n tr s,
  YGcfXs.cfx_ipost (YG00cf.malloc_cf n tr s) (fun r => NS (snd r) <= NS s + (if from_primary n then 0 else 1)).
Hypothesis nsec_free_cf : forall p tr s, YGcfXs.cfx_ipost (YG00cf.free_cf p tr s) (fun r => NS (snd r) <= NS s).
(* field round 3: the hull admission at the grow's calls (B/YD23cf.v gr_grow) from the run count's bound
   (B/YD1pcf.v HULL_NS), and the count's room for the mallocs before the loop: ns_pre cap <= 11 of them so far
   (B/YD1vcf.v ns_pre_max) and the grow's one more (B/YD1pcf.v derives NS_PRE from NS_START and 0 <= XNMAX) *)
Variable NRUN : Z.
Hypothesis HULL_NS : forall S, NS S <= NRUN -> cf_hull_ok S.
Hypothesis NS_PRE : NS init_state + 12 <= NRUN.
(* field round 3 (Part A): the image fact behind the RELRO bytes' keep (B/YD1vcf.v relro_ok) *)
Hypothesis RO : relro_ok.
Hypothesis REFUSED : refused_leaf_tfa B.
Hypothesis HDR : hdr_tfa B NP NS.
Variables (sp brk mbase : word) (inp : ProcInput) (xw : nat -> word) (xd : nat -> list byte) (a0 p : list byte) (rnd : EntryDraw).
(* Shape copied from the in-tree ported donor YD1v.v:119-125 / YL0q.v Section b: binders
   [sp brk mbase] .. [inp] .. [a0 p] .. [rnd], premises
   [valid_sp; in_argv =; valid_argv (in_argv inp); valid_envp; valid_launch;
    entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp; valid_input], then this file's
   own [valid_fs].  [entry_stack_fits] is NOT added: it is implied by [entry_launch_ok_va]
   ([entry_launch_ok_va_fits], 75d69e00 Run.v:3718-3722), and this section never had it. *)
Hypothesis Hargv : in_argv inp = [a0; p].
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp.
Hypothesis Hvi : valid_input inp.
Hypothesis Hvfs : valid_fs (in_fs inp).
(* [YP08.E0] is TOP-anchored and launch-indexed at 75d69e00 (YP08.v:209-210): entry-draw top,
   the run's own [kb_rseq] flag, and the execfn. *)
#[local] Notation EL := (YP08.E0 sp (ed_top rnd) (kb_rseq (in_kernel inp)) [a0; p] (in_envp inp) (in_execfn inp) xw xd).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation envp := (in_envp inp).
#[local] Notation efn := (in_execfn inp).
(* [YD25]'s Section-f exports gained [rnd] immediately after [p]; [eagree] is one of them. *)
#[local] Notation eagree := (YD25cf.eagree sp inp xw xd a0 p rnd).
Let HWXi : wx_segs_nowrap tfibsegs := Hwx_tfa.
Fixpoint canon_from (E : YP0m.env) (s k : nat) : list word :=
match k with O => [] | S k' => ew E s :: canon_from E (S s) k' end.
Definition canon (E : YP0m.env) (k : nat) : list word := canon_from E K_M1 k.
Lemma canon_from_length : forall E s k, length (canon_from E s k) = k.
Proof. intros E s k. revert s. induction k as [|k IH]; intros s; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma canon_from_nth : forall E k s i d, (i < k)%nat -> nth i (canon_from E s k) d = ew E (s + i)%nat.
Proof.
intros E k. induction k as [|k IH]; intros s i d Hi; [lia|]. cbn. destruct i as [|i].
- rewrite Nat.add_0_r. reflexivity.
- rewrite IH by lia. rewrite Nat.add_succ_r. reflexivity.
Qed.
Lemma canon_agree : forall E k, eagree E -> env_agree (K_M1 + k) E (havoc EL K_M1 (canon E k)).
Proof.
intros E k [HE HD]. split; [| unfold havoc; cbn; symmetry; exact HD].
intros n Hn. destruct (Nat.lt_ge_cases n K_M1) as [Hl|Hge].
- rewrite ew_havoc_old by exact Hl. symmetry. exact (HE n Hl).
- replace n with (K_M1 + (n - K_M1))%nat by lia.
rewrite (ew_havoc_new EL K_M1 (canon E k) (n - K_M1) (ew E K_M1)) by (unfold canon; rewrite canon_from_length; lia).
unfold canon. rewrite canon_from_nth by lia. reflexivity.
Qed.
Lemma rs_off_wrange : forall E rs x, forallb drv_win_ok rs = true -> bv_unsigned (ew E 0) = usp -> RS_LO <= x < RS_HI -> ~ in_wrange E rs x.
Proof.
intros E rs x Hok E0 Hx Hw. pose proof Hsp as (Ulo & _). unfold sp_window_lo in Ulo. unfold RS_LO, RS_HI in Hx.
apply (in_wrange_drv E rs x Hok) in Hw. rewrite E0 in Hw. destruct Hw as [Hw|Hw]; [lia|]. apply DRVW_cases in Hw. lia.
Qed.
Lemma rs_slice_frame : forall E rs (m m' : word -> option byte) bs n,
frame_of E rs m m' -> forallb drv_win_ok rs = true -> bv_unsigned (ew E 0) = usp -> 0 <= n -> RS_LO + n <= RS_HI ->
(forall i, 0 <= i < n -> m (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)) ->
(forall i, 0 <= i < n -> m' (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)).
Proof.
intros E rs m m' bs n HF Hok E0 Hn Hle Hb i Hi. rewrite <- (Hb i Hi). apply HF.
rewrite u64_lit by (unfold RS_LO, RS_HI in *; lia). apply (rs_off_wrange E rs); [exact Hok | exact E0 | lia].
Qed.
Lemma rs_slice_kept : forall (W : world tfibsegs) (m m' : word -> option byte) bs n lo hi,
(forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) -> aview tfibsegs (w_H W) m' a = aview tfibsegs (w_H W) m a) ->
(forall a, apresent (w_H W) m a -> apresent (w_H W) m' a) -> RS_HI <= lo \/ hi <= RS_LO ->
Z.of_nat (length bs) = n -> RS_LO + n <= RS_HI ->
(forall i, 0 <= i < n -> m (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)) ->
(forall i, 0 <= i < n -> m' (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)).
Proof.
intros W m m' bs n lo hi Hfr Hpres Hoff Hlen Hle Hb i Hi.
pose proof (Hb i Hi) as X. destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:En; [| apply nth_error_None in En; lia].
pose proof (seg_win_visible W RS_LO 65536 (RS_LO + i) (proj2 rs_win_check) ltac:(lia) ltac:(unfold RS_LO; lia) ltac:(unfold RS_LO; lia)
ltac:(unfold RS_LO, RS_HI in *; lia)) as Eh.
pose proof (Hfr (RS_LO + i) ltac:(unfold RS_LO, RS_HI in *; lia) ltac:(lia)) as A.
unfold aview, mbyte, mrestrict in A. rewrite Eh, X in A. cbn in A.
destruct (Hpres (RS_LO + i) ltac:(split; [exact Eh | exists b; exact X])) as [_ [b' Hb']]. rewrite Hb' in A |- *. cbn in A.
injection A as A. f_equal. apply bv_eq. exact A.
Qed.
Lemma blk_kept : forall (H : word -> bool) (m m' : word -> option byte) buf len data lo hi,
(forall a, 0 <= a < 2 ^ 64 -> ~ (lo <= a < hi) -> aview tfibsegs H m' a = aview tfibsegs H m a) ->
(forall a, buf <= a < buf + len -> ~ in_img tfibsegs a) -> 0 <= buf -> buf + len <= 2 ^ 64 -> (buf + len <= lo \/ hi <= buf) ->
blk H m buf len data -> blk H m' buf len data.
Proof.
intros H m m' buf len data lo hi Hfr Hni Hb0 Hbh Hoff HBk i Hi. rewrite <- (HBk i Hi).
apply (restrict_of_aview H m m' (buf + i)); [lia | apply Hni; lia |]. apply Hfr; lia.
Qed.
Lemma loop_seg : forall (m : nat) (K : TSet) E (W : world tfibsegs) ms md ly S Hp data (pb : sptr) (buf len cap : Z),
(Z.to_nat (cap - len) <= m)%nat ->
eagree E -> st_ok tfibsegs E S_RD (restrict (w_H W) ms) ->
bv_unsigned (ew E A_BUF) = buf -> bv_unsigned (ew E A_LEN) = len -> bv_unsigned (ew E A_CAP) = cap ->
ARcf tfibsegs B ly S Hp W (ms_mem ms) md -> AI tfibsegs (w_H W) (w_A W) md -> top_ok usp ly ->
blocks S = [(pb, cap)] -> sptr_addr B ly pb = buf -> pb <> PNull -> Hp = [] -> NP S -> xs_placed_cf ly S -> drv_minv S cap (dlen data) ->
runs_at usp (mrestrict (w_H W) (ms_mem ms)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn) -> stk_up usp ly W (ms_mem ms) ->
blk (w_H W) (ms_mem ms) buf len data ->
0 <= len < cap -> len <= dlen data -> 65536 <= cap <= 2 ^ 26 -> (exists e, 0 <= e /\ cap = 2 ^ e) ->
FINV ly (w_H W) (ms_mem ms) ->
fs_lookup (in_fs inp) p = Some data -> m_fs md = in_fs inp -> m_fds md = APSG.fds3 (FdFile p (Z_to_bv 64 len)) ->
(* Beside the descriptor fact: the channel reader [fdchan] asks for at LPS 727298f3, for the
   diagnostics and the header's run at the loop's exits.  From the hand-off ([cs_ok]'s [co_rdr]). *)
m_channel_reader md = true ->
NS S <= NS init_state + ns_pre cap ->
(* field round 3 (Part A): the RELRO bytes, carried to the header and to the grow *)
arodata_ok_cf tfibsegs B (ms_mem ms) ->
(cap < 2 ^ 26 -> cap <= dlen data ->
forall (W' : world tfibsegs) ms' md' ly' S' (pb' : sptr),
let ER' := E_RD EL (ms_regs ms') in
st_ok tfibsegs ER' S_RD (restrict (w_H W') ms') ->
bv_unsigned (ew ER' A_BUF) = sptr_addr B ly' pb' -> bv_unsigned (ew ER' A_LEN) = cap -> bv_unsigned (ew ER' A_CAP) = 2 * cap ->
ARcf tfibsegs B ly' S' Hp W' (ms_mem ms') md' -> AI tfibsegs (w_H W') (w_A W') md' -> top_ok usp ly' ->
blocks S' = [(pb', 2 * cap)] -> pb' <> PNull -> NP S' -> xs_placed_cf ly' S' -> drv_minv S' (2 * cap) (dlen data) ->
runs_at usp (mrestrict (w_H W') (ms_mem ms')) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn) -> stk_up usp ly' W' (ms_mem ms') ->
blk (w_H W') (ms_mem ms') (sptr_addr B ly' pb') cap data ->
FINV ly' (w_H W') (ms_mem ms') ->
m_fds md' = APSG.fds3 (FdFile p (Z_to_bv 64 cap)) -> m_channel_reader md' = true -> m_fs md' = in_fs inp ->
NS S' <= NS S + 1 ->
arodata_ok_cf tfibsegs B (ms_mem ms') ->
srealizes tfibsegs (mkCfg ms' md') K) ->
srealizes tfibsegs (mkCfg ms md)
(if dlen data <? cap then POSTX data (in_fs inp)
else if MAX_INPUT <=? cap then diag msg_refused (in_fs inp) else K).
Proof.
induction m as [|m IH]; intros K E W ms md ly S Hp data pb buf len cap Hm HE HS E46 E58 E59 HAR HAI HTOP Hbl Hpb Hnn HHp HNP HXS Hminv HR HU HBLK Hlen Hdl Hcap Hpow HFI Hlk Hfs Hfds Hcr HNS HAD CONT;
[lia|].
pose proof Hsp as (Ulo & Uhi & U16). pose proof (u64_range sp) as Usp. pose proof (eagree_0 _ _ _ _ _ _ _ E HE) as E0'. pose proof (top_ok_ceil _ _ HTOP) as HCT.
pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as CR. unfold ASAN_CEIL in CR.
pose proof (YM05.ceil_le_top _ HCT) as CLE. unfold stack_max_size in CLE.
assert (Hin : In (buf, cap) (ablocks B ly S)) by (unfold ablocks; rewrite Hbl, <- Hpb; left; reflexivity).
pose proof (alc_blocks _ _ ARL ly S _ W (ms_mem ms) md buf cap HAR Hin) as (Hbufm & Hb4096 & Hbce & Happ & _).
assert (Hcapr : cap <= req_size cap) by (unfold req_size; destruct (Z.eqb_spec cap 0); lia).
assert (NIMG : forall a, buf <= a < buf + cap -> ~ in_img tfibsegs a).
{ intros a Ha. assert (Ha' : buf <= a < buf + req_size cap) by lia.
exact (proj2 (alc_client_img _ _ ARL ly S _ W (ms_mem ms) md a HAR (or_introl (ex_intro _ buf (ex_intro _ cap (conj Hin Ha')))))). }
assert (Hcapm : cap mod 65536 = 0) by (destruct Hpow as (e & He & Hce); exact (pow2_mod_65536 cap e He Hce ltac:(lia))).
assert (FRD : facts_ok E RD_facts) by exact (st_ok_facts_ok tfibsegs E S_RD _ HS).
pose proof win_ok_iter as (WOK & WOKre & WOKchk & WOKcp & WOKcl).
unfold dlen in *.
apply (SRr_srealizes tfibsegs W (mkCfg ms md) _ _ (rd_to_RW sp inp xw xd a0 p rnd E W ms md len cap HE HS E58 E59 ltac:(lia) ltac:(lia)) HAI).
intros W0 c0 _ HAI0 (-> & ms0 & mat0 & -> & HS0 & HF0 & HFr0). cbn [cfg_model] in HAI0.
set (want := Z.min (cap - len) 65536) in *. set (E1 := ewset E A_WANT (Z_to_bv 64 want)) in *.
set (md0 := with_vm_backing (m_vm_lazy md) mat0 md) in *.
assert (Hwant : 1 <= want <= 65536) by (subst want; lia).
assert (HE1 : eagree E1) by (subst E1; apply eagree_ewset; [exact HE | unfold A_WANT, K_M1; lia]).
pose proof (eagree_0 _ _ _ _ _ _ _ E1 HE1) as E1_0.
assert (E1old : forall n, (n < A_WANT)%nat -> ew E1 n = ew E n) by (intros n Hn; subst E1; apply ew_ewset_other; lia).
assert (E1_77 : bv_unsigned (ew E1 A_WANT) = want) by (subst E1; rewrite ew_ewset_same; apply u64_lit; lia).
assert (E1_46 : bv_unsigned (ew E1 A_BUF) = buf) by (rewrite E1old by (unfold A_BUF, A_WANT; lia); exact E46).
assert (E1_58 : bv_unsigned (ew E1 A_LEN) = len) by (rewrite E1old by (unfold A_LEN, A_WANT; lia); exact E58).
assert (E1_59 : bv_unsigned (ew E1 A_CAP) = cap) by (rewrite E1old by (unfold A_CAP, A_WANT; lia); exact E59).
assert (FRD1 : facts_ok E1 RD_facts).
{ apply (facts_ok_agree 60 E E1 RD_facts); [| exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 S_T_regs))))))) | exact FRD].
split; [| reflexivity]. intros k Hk. apply E1old. unfold A_WANT. lia. }
assert (HAR0 : ARcf tfibsegs B ly S Hp W (ms_mem ms0) md0).
{ apply (AR_after_run B HB ARL ly S _ W E LH_mem (ms_mem ms) (ms_mem ms0) md mat0 HAR WOK); [rewrite E0'; exact Ulo | rewrite E0'; exact HCT | exact HF0 |].
rewrite E0'. intros a Ha. apply (apresent_some' (w_H W)). apply (winP sp Hsp E1 S_RW ms0 W (or_introl HS0) E1_0); [| exact Ha].
do 3 eexists; reflexivity. }
assert (HR0 : runs_at usp (mrestrict (w_H W) (ms_mem ms0)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ eapply (runs_at_frame E RD_facts LH_mem); [exact FRD | exact (proj1 (proj2 wbs_iter2)) | exact HFr0 | rewrite E0'; lia | exact HR]. }
assert (HU0 : stk_up usp ly W (ms_mem ms0)) by exact (YD2acf.stk_up_frame E RD_facts LH_mem W (ms_mem ms) (ms_mem ms0) usp ly FRD (proj1 (proj2 wbs_iter2)) HFr0
ltac:(rewrite E0'; lia) Uhi HTOP HU).
assert (HBLK0 : blk (w_H W) (ms_mem ms0) buf len data).
{ apply (blk_of_frame_r _ _ _ _ _ buf len data usp HFr0 WOK E0' Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK]. }
assert (Hfds0 : m_fds md0 = APSG.fds3 (FdFile p (Z_to_bv 64 len))) by (subst md0; rewrite wvb_fds'; exact Hfds).
assert (Hfs0 : m_fs md0 = in_fs inp) by (subst md0; rewrite wvb_fs'; exact Hfs).
assert (Hcr0 : m_channel_reader md0 = true) by (subst md0; rewrite wvb_rdr'; exact Hcr).
assert (HFI0 : FINV ly (w_H W) (ms_mem ms0)) by exact (finv_run B ly S _ W (ms_mem ms) md (w_H W) E LH_mem _ _ usp HAR HFr0 WOK E0' Ulo Uhi HTOP HFI).
assert (HAD0 : arodata_ok_cf tfibsegs B (ms_mem ms0)) by exact (aro_run B W E LH_mem (ms_mem ms) (ms_mem ms0) RO HFr0 WOK ltac:(rewrite E0'; exact Ulo) HAD).
destruct (Z.eq_dec len (Z.of_nat (length data))) as [Heof | Hneof].
-
assert (Hltb : (Z.of_nat (length data) <? cap) = true) by (apply Z.ltb_lt; lia). rewrite Hltb.
apply (SRr_srealizes tfibsegs W (mkCfg ms0 md0) _ _
(rd_step_eof B HB ARL sp inp xw xd a0 p rnd Hsp E1 W ms0 md0 ly S Hp p data len cap want HE1 HS0 E1_58 E1_59 E1_77 HAR0 HTOP
ltac:(lia) Hwant Hfds0 ltac:(rewrite Hfs0; exact Hlk) Heof) HAI0).
intros W1 c1 _ HAI1 (-> & ms1 & md1 & -> & HS1 & HAI1' & HAR1 & Hstd & Hfs1 & Hcr1 & HF1 & HFr1). cbn [cfg_model] in HAI1.
pose proof S_T_regs as (_ & _ & _ & _ & _ & _ & AT78 & _).
pose proof (st_ok_agree tfibsegs 78 E1 (havoc EL K_M1 (canon E1 36)) S_HDR _ HS1 (canon_agree E1 36 HE1) AT78) as HS1'.
pose proof (canon_agree E1 36 HE1) as [AGw _].
apply (HDR sp brk mbase inp xw xd (canon E1 36) W ms1 md1 ly S Hp a0 p data pb cap rnd Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs Hlk ltac:(unfold dlen; lia) HNS HS1').
+ eapply (runs_at_frame E1 RD_facts LH_mem); [exact FRD1 | exact (proj1 (proj2 wbs_iter2)) | exact HFr1 | rewrite E1_0; lia | exact HR0].
+ exact (YD2acf.stk_up_frame E1 RD_facts LH_mem W (ms_mem ms0) (ms_mem ms1) usp ly FRD1 (proj1 (proj2 wbs_iter2)) HFr1 ltac:(rewrite E1_0; lia) Uhi HTOP HU0).
+ exact HAI1'.
+ exact HAR1.
+ exact HHp.
+ exact HTOP.
+ exact Hbl.
+ rewrite (AGw A_BUF) by (unfold A_BUF, K_M1; lia). rewrite E1_46. exact Hpb.
+ rewrite (AGw A_LEN) by (unfold A_LEN, K_M1; lia). unfold dlen. rewrite E1_58. exact Heof.
+ lia.
+ exact HNP.
+ exact HXS.
+ exact Hminv.
+ apply (proj1 (blk_bytes_at (w_H W) (ms_mem ms1) (sptr_addr B ly pb) data)). rewrite Hpb, <- Heof.
apply (blk_of_frame_r _ _ _ _ _ buf len data usp HFr1 WOK E1_0 Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK0].
+ exact (finv_run B ly S _ W (ms_mem ms0) md0 (w_H W) E1 LH_mem _ _ usp HAR0 HFr1 WOK E1_0 Ulo Uhi HTOP HFI0).
+ rewrite Hfs1. exact Hfs0.
+ exact Hstd.
+ rewrite Hcr1. exact Hcr0.
+ exact (aro_run B W E1 LH_mem (ms_mem ms0) (ms_mem ms1) RO HFr1 WOK ltac:(rewrite E1_0; exact Ulo) HAD0).
-
assert (Hdl' : len < Z.of_nat (length data)) by lia.
apply (SRr_srealizes tfibsegs W (mkCfg ms0 md0) _ _
(rd_step_pos B HB ARL sp inp xw xd a0 p rnd Hsp E1 W ms0 md0 ly S Hp p data len cap want HE1 HS0 E1_58 E1_59 E1_77 HAR0 HTOP
ltac:(lia) Hwant ltac:(subst want; lia) ltac:(lia) Hfds0 ltac:(rewrite Hfs0; exact Hlk) Hdl') HAI0).
intros W1 c1 _ HAI1 (mem0 & md1 & Hn & HAI1' & HAR1 & Hfds1 & Hfs1 & Hcr1 & Hrs & Hout & HFa & HFra & -> & ms2 & mat2 & -> & HS2 & HFb & HFrb).
cbn [cfg_model] in HAI1.
set (bs := file_read data (Z_to_bv 64 len) (Z_to_bv 64 want)) in *. set (n := Z.of_nat (length bs)) in *.
assert (Hndl : n <= Z.of_nat (length data) - len) by (subst n bs; rewrite file_read_length, !u64_lit by lia; lia).
set (E2 := ewset E1 A_N (Z_to_bv 64 n)) in *. set (md2 := with_vm_backing (m_vm_lazy md1) mat2 md1) in *.
assert (HE2 : eagree E2) by (subst E2; apply eagree_ewset; [exact HE1 | unfold A_N, K_M1; lia]).
pose proof (eagree_0 _ _ _ _ _ _ _ E2 HE2) as E2_0.
assert (E2old : forall k, (k < A_N)%nat -> ew E2 k = ew E1 k) by (intros k Hk; subst E2; apply ew_ewset_other; lia).
assert (E2_78 : bv_unsigned (ew E2 A_N) = n) by (subst E2; rewrite ew_ewset_same; apply u64_lit; lia).
assert (E2_46 : bv_unsigned (ew E2 A_BUF) = buf) by (rewrite E2old by (unfold A_BUF, A_N; lia); exact E1_46).
assert (E2_58 : bv_unsigned (ew E2 A_LEN) = len) by (rewrite E2old by (unfold A_LEN, A_N; lia); exact E1_58).
assert (E2_59 : bv_unsigned (ew E2 A_CAP) = cap) by (rewrite E2old by (unfold A_CAP, A_N; lia); exact E1_59).
assert (HBLKa : blk (w_H W) mem0 buf len data).
{ apply (blk_of_frame_r _ _ _ _ _ buf len data usp HFra WOK E1_0 Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK0]. }
assert (HBLK1 : blk (w_H W) (wbytes mem0 (Z_to_bv 64 RS_LO) bs) buf len data).
{ intros i Hi. rewrite <- (HBLKa i Hi). unfold mrestrict. destruct (w_H W (Z_to_bv 64 (buf + i))); [reflexivity|]. apply Hout.
rewrite u64_lit by lia. destruct (Z.lt_ge_cases (buf + i) RS_LO); [left; lia | right].
destruct (Z.le_gt_cases (RS_LO + n) (buf + i)); [lia|]. exfalso. apply (NIMG (buf + i) ltac:(lia)). apply rs_in_img. unfold RS_LO, RS_HI in *. lia. }
pose proof (st_ok_mem_ok tfibsegs E2 S_CHK _ HS2) as HM2. cbn [restrict ms_mem] in HM2.
assert (Hwin2 : forall a, usp - 65536 <= a < usp -> apresent (w_H W) (ms_mem ms2) a).
{ apply (winP sp Hsp E2 S_CHK ms2 W (or_introl HS2) E2_0). do 3 eexists; reflexivity. }
assert (HAR2 : ARcf tfibsegs B ly S Hp W (ms_mem ms2) md2).
{ apply (AR_after_run B HB ARL ly S _ W E2 (ss_mem S_RE) _ (ms_mem ms2) md1 mat2 HAR1 WOKre); [rewrite E2_0; exact Ulo | rewrite E2_0; exact HCT | exact HFb |].
rewrite E2_0. intros a Ha. exact (apresent_some' _ _ _ (Hwin2 a Ha)). }
assert (HBLK2 : blk (w_H W) (ms_mem ms2) buf len data).
{ apply (blk_of_frame_r _ _ _ _ _ buf len data usp HFrb WOKre E2_0 Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK1]. }
assert (Hrs2 : forall i, 0 <= i < n -> ms_mem ms2 (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)).
{ apply (rs_slice_frame E2 (ss_mem S_RE) _ _ bs n HFb WOKre E2_0); [lia | unfold RS_LO, RS_HI; lia | exact Hrs]. }
assert (HR2 : runs_at usp (mrestrict (w_H W) (ms_mem ms2)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ eapply (runs_at_frame E2 (ss_facts S_CHK) (ss_mem S_RE)); [exact (st_ok_facts_ok tfibsegs E2 S_CHK _ HS2) | exact (proj1 (proj2 wbs_iter)) | exact HFrb | rewrite E2_0; lia |].
apply (runs_at_of_aview (w_H W) (w_H W) mem0 _ usp); [| exact Ulo |].
{ intros a Ha. unfold aview, mbyte, mrestrict. rewrite (Hout (Z_to_bv 64 a)) by (rewrite u64_lit by lia; right; unfold RS_LO, RS_HI, sp_window_lo in *; lia). reflexivity. }
eapply (runs_at_frame E1 (ss_facts S_RW) LH_mem); [exact (st_ok_facts_ok tfibsegs E1 S_RW _ HS0) | exact (proj1 wbs_iter2) | exact HFra | rewrite E1_0; lia | exact HR0]. }
assert (HU2 : stk_up usp ly W (ms_mem ms2)).
{ eapply (YD2acf.stk_up_frame E2 (ss_facts S_CHK) (ss_mem S_RE) W _ (ms_mem ms2) usp ly (st_ok_facts_ok tfibsegs E2 S_CHK _ HS2) (proj1 (proj2 wbs_iter)) HFrb
ltac:(rewrite E2_0; lia) Uhi HTOP).
apply (stk_up_high usp ly ly W W mem0 _); [| reflexivity | exact Uhi | exact HTOP |].
{ intros a Ha. unfold aview, mbyte, mrestrict. rewrite (Hout (Z_to_bv 64 a)) by (rewrite u64_lit by lia; right; unfold RS_LO, RS_HI, sp_window_lo in *; lia). reflexivity. }
exact (YD2acf.stk_up_frame E1 (ss_facts S_RW) LH_mem W (ms_mem ms0) mem0 usp ly (st_ok_facts_ok tfibsegs E1 S_RW _ HS0) (proj1 wbs_iter2) HFra
ltac:(rewrite E1_0; lia) Uhi HTOP HU0). }
apply (SRr_srealizes tfibsegs W (mkCfg ms2 md2) _ _ (rd_chk B HB ARL sp inp xw xd a0 p rnd Hsp E1 W ms2 md2 ly S Hp n len cap RCHK HE1 HS2 HAR2 HTOP ltac:(lia)) HAI1).
intros W2 c2 _ HAI3 (-> & regs3 & mem3 & md3 & -> & HS3 & HAR3 & Hs3 & Hfr3 & Hpres3). cbn [cfg_model] in HAI3.
set (E3 := havoc E2 K_CHK (map (getr regs3) CLOB_CHK)) in *.
assert (HE3 : eagree E3) by (subst E3; apply eagree_havoc; [exact HE2 | unfold K_CHK, K_M1; lia]).
pose proof (eagree_0 _ _ _ _ _ _ _ E3 HE3) as E3_0.
assert (E3old : forall k, (k < K_CHK)%nat -> ew E3 k = ew E2 k) by (intros k Hk; subst E3; apply ew_havoc_old; exact Hk).
assert (E3_78 : bv_unsigned (ew E3 A_N) = n) by (rewrite E3old by (unfold K_CHK, A_N; lia); exact E2_78).
assert (E3_46 : bv_unsigned (ew E3 A_BUF) = buf) by (rewrite E3old by (unfold A_BUF, K_CHK; lia); exact E2_46).
assert (E3_58 : bv_unsigned (ew E3 A_LEN) = len) by (rewrite E3old by (unfold A_LEN, K_CHK; lia); exact E2_58).
assert (E3_59 : bv_unsigned (ew E3 A_CAP) = cap) by (rewrite E3old by (unfold A_CAP, K_CHK; lia); exact E2_59).
pose proof (same_but_materialized_frame _ _ Hs3) as (_ & _ & _ & _ & _ & _ & _ & _ & Hfds3 & _ & _ & Hfs3 & _).
assert (HBLK3 : blk (w_H W) mem3 buf len data).
{ apply (blk_kept (w_H W) (ms_mem ms2) mem3 buf len data (usp + ICPT_SP - ESTACK) (usp + ICPT_SP) Hfr3); [intros a Ha; apply NIMG; lia | lia | lia | unfold ICPT_SP, ESTACK; lia | exact HBLK2]. }
assert (Hrs3 : forall i, 0 <= i < n -> mem3 (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)).
{ apply (rs_slice_kept W (ms_mem ms2) mem3 bs n (usp + ICPT_SP - ESTACK) (usp + ICPT_SP) Hfr3 Hpres3); [unfold RS_HI, ICPT_SP, ESTACK, sp_window_lo in *; lia | reflexivity | unfold RS_LO, RS_HI; lia | exact Hrs2]. }
assert (HR3 : runs_at usp (mrestrict (w_H W) mem3) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ apply (runs_at_of_aview (w_H W) (w_H W) (ms_mem ms2) mem3 usp); [| exact Ulo | exact HR2]. intros a Ha. apply Hfr3; unfold ICPT_SP, ESTACK; lia. }
assert (HU3 : stk_up usp ly W mem3).
{ apply (stk_up_high usp ly ly W W (ms_mem ms2) mem3); [| reflexivity | exact Uhi | exact HTOP | exact HU2]. intros a Ha. apply Hfr3; unfold ICPT_SP, ESTACK; lia. }
apply (SRr_srealizes tfibsegs W _ _ _ (cp_run E3 W regs3 mem3 md3 HS3) HAI3).
intros W3 c3 _ HAI4 (-> & ms4 & mat4 & -> & HS4 & HFc & HFrc). cbn [cfg_model] in HAI4.
set (md4 := with_vm_backing (m_vm_lazy md3) mat4 md3) in *.
assert (Hwin4 : forall a, usp - 65536 <= a < usp -> apresent (w_H W) (ms_mem ms4) a).
{ apply (winP sp Hsp E3 S_CP ms4 W (or_introl HS4) E3_0). do 3 eexists; reflexivity. }
assert (HAR4 : ARcf tfibsegs B ly S Hp W (ms_mem ms4) md4).
{ apply (AR_after_run B HB ARL ly S _ W E3 (ss_mem S_CHK') mem3 (ms_mem ms4) md3 mat4 HAR3 WOKchk); [rewrite E3_0; exact Ulo | rewrite E3_0; exact HCT | exact HFc |].
rewrite E3_0. intros a Ha. exact (apresent_some' _ _ _ (Hwin4 a Ha)). }
assert (HBLK4 : blk (w_H W) (ms_mem ms4) buf len data).
{ apply (blk_of_frame_r _ _ _ _ _ buf len data usp HFrc WOKchk E3_0 Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK3]. }
assert (Hrs4 : forall i, 0 <= i < n -> ms_mem ms4 (Z_to_bv 64 (RS_LO + i)) = nth_error bs (Z.to_nat i)).
{ apply (rs_slice_frame E3 (ss_mem S_CHK') _ _ bs n HFc WOKchk E3_0); [lia | unfold RS_LO, RS_HI; lia | exact Hrs3]. }
assert (HR4 : runs_at usp (mrestrict (w_H W) (ms_mem ms4)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ eapply (runs_at_frame E3 (ss_facts S_CP) (ss_mem S_CHK')); [exact (st_ok_facts_ok tfibsegs E3 S_CP _ HS4) | exact (proj1 (proj2 (proj2 wbs_iter))) | exact HFrc | rewrite E3_0; lia | exact HR3]. }
assert (HU4 : stk_up usp ly W (ms_mem ms4)) by exact (YD2acf.stk_up_frame E3 (ss_facts S_CP) (ss_mem S_CHK') W mem3 (ms_mem ms4) usp ly
(st_ok_facts_ok tfibsegs E3 S_CP _ HS4) (proj1 (proj2 (proj2 wbs_iter))) HFrc ltac:(rewrite E3_0; lia) Uhi HTOP HU3).
apply (SRr_srealizes tfibsegs W (mkCfg ms4 md4) _ _
(* [rd_cpy] is the one YD25 export that goes through [eagree_6], so it alone picks up
   [brk mbase] and the four launch hypotheses as well as [rnd]; the others gain [rnd] only. *)
(rd_cpy B HB ARL sp brk mbase inp xw xd a0 p rnd Hargv Hsp Hva Hve Hvl Hlau E3 W ms4 md4 ly S Hp pb n buf len cap data bs MCPY HE3 HS4 E3_46 E3_58 E3_78 HAR4 HHp HTOP Hbl Hpb
ltac:(lia) ltac:(lia) ltac:(subst want; lia) ltac:(lia) HBLK4 eq_refl Hrs4
ltac:(intros j Hj; subst bs; apply file_read_slice; try lia; pose proof (u64_range (ew E A_LEN)); rewrite E58 in *; lia)) HAI4).
intros W4 c4 _ HAI5 (-> & regs5 & mem5 & md5 & -> & HS5 & HAR5 & Hs5 & HBLK5 & Hfr5 & Hpres5). cbn [cfg_model] in HAI5.
set (E5 := havoc E3 K_CP (map (getr regs5) CLOB)) in *.
assert (HE5 : eagree E5) by (subst E5; apply eagree_havoc; [exact HE3 | unfold K_CP, K_M1; lia]).
pose proof (eagree_0 _ _ _ _ _ _ _ E5 HE5) as E5_0.
assert (E5old : forall k, (k < K_CP)%nat -> ew E5 k = ew E3 k) by (intros k Hk; subst E5; apply ew_havoc_old; exact Hk).
assert (E5_78 : bv_unsigned (ew E5 A_N) = n) by (rewrite E5old by (unfold K_CP, A_N; lia); exact E3_78).
assert (E5_46 : bv_unsigned (ew E5 A_BUF) = buf) by (rewrite E5old by (unfold A_BUF, K_CP; lia); exact E3_46).
assert (E5_58 : bv_unsigned (ew E5 A_LEN) = len) by (rewrite E5old by (unfold A_LEN, K_CP; lia); exact E3_58).
assert (E5_59 : bv_unsigned (ew E5 A_CAP) = cap) by (rewrite E5old by (unfold A_CAP, K_CP; lia); exact E3_59).
pose proof (same_but_materialized_frame _ _ Hs5) as (_ & _ & _ & _ & _ & _ & _ & _ & Hfds5 & _ & _ & Hfs5 & _).
assert (HR5 : runs_at usp (mrestrict (w_H W) mem5) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ apply (runs_at_of_aview (w_H W) (w_H W) (ms_mem ms4) mem5 usp); [| exact Ulo | exact HR4]. intros a Ha. apply Hfr5; unfold ESTACK; lia. }
assert (HU5 : stk_up usp ly W mem5).
{ apply (stk_up_high usp ly ly W W (ms_mem ms4) mem5); [| reflexivity | exact Uhi | exact HTOP | exact HU4]. intros a Ha. apply Hfr5; unfold ESTACK; lia. }
assert (Hwin5 : forall a, usp - 65536 <= a < usp - 128 -> apresent (w_H W) mem5 a) by (intros a Ha; apply Hpres5; apply Hwin4; lia).
assert (G5 : gvals E5 buf cap \/ len + n < cap).
{ destruct (Z.eq_dec (len + n) cap) as [Heq|Hne]; [left | right; subst want; lia].
unfold gvals. rewrite E5_46, E5_59, E5_58, E5_78. repeat split; lia. }
assert (Ulen1 : U E5 sv_len1 = len + n).
{ unfold sv_len1. rewrite U_SAlu. cbn [zalu_raw]. rewrite !U_SOff, E5_58, E5_78, !Z.add_0_r.
rewrite (zcanon_id len), (zcanon_id n) by (unfold M64; lia). apply zcanon_id. unfold M64; lia. }
clear HF0 HFr0.
pose proof HS5 as HS6. pose proof HWXi as HWX.
eapply (SRr_srealizes tfibsegs W (mkCfg (mkst regs5 (Z_to_bv 64 RA_CP) mem5 (seg_rom tfibsegs)) md5)); [| exact HAI5 |].
{ srr_run_with tfibtbl_lp_ok HS6. srr_branch_with tfibtbl_lp_ok HS6.
-
rewrite branch_eq_U in Hc. change (SAlu ALU_ADD (SOff 58 0) (SOff 78 0)) with sv_len1 in Hc. change (SOff 59 0) with (SOff A_CAP 0) in Hc.
rewrite Ulen1, U_SOff, E5_59, Z.add_0_r, (zcanon_id cap) in Hc by (unfold M64; lia).
apply Z.eqb_eq in Hc.
srr_run_with tfibtbl_lp_ok HS6.
apply SRr_ret. instantiate (1 := fun W' c' => W' = W /\ exists ms' mat, c' = mkCfg ms' (with_vm_backing (m_vm_lazy md5) mat md5) /\
((len + n = cap /\ st_ok tfibsegs E5 S_G (restrict (w_H W) ms')) \/ (len + n < cap /\ st_ok tfibsegs E5 S_RDn (restrict (w_H W) ms')))
/\ frame_of E5 (ss_mem S_CPp) mem5 (ms_mem ms') /\ frame_of E5 (ss_mem S_CPp) (mrestrict (w_H W) mem5) (mrestrict (w_H W) (ms_mem ms'))).
split; [reflexivity|]. lazymatch type of HS6 with st_ok _ _ _ (restrict _ ?msx) => exists msx end. eexists. split; [reflexivity|].
split; [left; split; [exact Hc | exact HS6]|].
pose proof S_T_shape as (SKT & _). split; [apply (frame_of_trans E5 _ _ _ _ _ eq_refl HF); rewrite <- SKT; exact HF0 | apply (frame_of_trans E5 _ _ _ _ _ eq_refl HFr); rewrite <- SKT; exact HFr0].
-
rewrite branch_eq_U in Hc. change (SAlu ALU_ADD (SOff 58 0) (SOff 78 0)) with sv_len1 in Hc. change (SOff 59 0) with (SOff A_CAP 0) in Hc.
rewrite Ulen1, U_SOff, E5_59, Z.add_0_r, (zcanon_id cap) in Hc by (unfold M64; lia).
apply Z.eqb_neq in Hc.
srr_run_to_with tfibtbl_lp_ok HS6 RDPC.
apply SRr_ret. split; [reflexivity|]. lazymatch type of HS6 with st_ok _ _ _ (restrict _ ?msx) => exists msx end. eexists. split; [reflexivity|].
split; [right; split; [subst want; lia | exact HS6]|].
pose proof S_T_shape as (SKT & _). split; [apply (frame_of_trans E5 _ _ _ _ _ eq_refl HF); rewrite <- SKT; exact HF0 | apply (frame_of_trans E5 _ _ _ _ _ eq_refl HFr); rewrite <- SKT; exact HFr0]. }
cbv beta. intros W5 c5 _ HAI6 (-> & ms6 & mat6 & -> & CASE & HF6 & HFr6). cbn [cfg_model] in HAI6.
set (md6 := with_vm_backing (m_vm_lazy md5) mat6 md5) in *.
assert (HAR6 : forall ss, (st_ok tfibsegs E5 ss (restrict (w_H W) ms6)) ->
(exists c1 c2 rest, ss_mem ss = YP09.mkRegion (Some 0%nat) (-65536) (-128) (-65536) (-128) c1 :: YP09.mkRegion (Some 0%nat) (-128) 0 (-128) 0 c2 :: rest) ->
ARcf tfibsegs B ly S Hp W (ms_mem ms6) md6).
{ intros ss HSx Hshape. apply (AR_after_run B HB ARL ly S _ W E5 (ss_mem S_CPp) mem5 (ms_mem ms6) md5 mat6 HAR5 WOKcp); [rewrite E5_0; exact Ulo | rewrite E5_0; exact HCT | exact HF6 |].
rewrite E5_0. intros a Ha. apply (apresent_some' (w_H W)). apply (winP sp Hsp E5 ss ms6 W (or_introl HSx) E5_0 Hshape). exact Ha. }
assert (HBLK6 : blk (w_H W) (ms_mem ms6) buf (len + n) data).
{ apply (blk_of_frame_r _ _ _ _ _ buf (len + n) data usp HFr6 WOKcp E5_0 Ulo); [intros a Ha; apply NIMG; subst want; lia | lia | subst want; lia | exact HBLK5]. }
assert (Hfds6 : m_fds md6 = APSG.fds3 (FdFile p (Z_to_bv 64 (len + n)))).
{ subst md6. rewrite wvb_fds', Hfds5. subst md4. rewrite wvb_fds', Hfds3. subst md2. rewrite wvb_fds'. exact Hfds1. }
assert (Hfs6 : m_fs md6 = in_fs inp).
{ subst md6. rewrite wvb_fs', Hfs5. subst md4. rewrite wvb_fs', Hfs3. subst md2. rewrite wvb_fs', Hfs1. exact Hfs0. }
(* the channel reader beside them: the check's and the copy's [same_but_materialized] pin
   [m_proc] (sixth component), the ledgers leave it. *)
assert (Hcr6 : m_channel_reader md6 = true).
{ subst md6. rewrite wvb_rdr'. pose proof (same_but_materialized_frame _ _ Hs5) as (_ & _ & _ & _ & _ & Hp5 & _).
transitivity (m_channel_reader md4); [unfold m_channel_reader; rewrite Hp5; reflexivity |].
subst md4. rewrite wvb_rdr'. pose proof (same_but_materialized_frame _ _ Hs3) as (_ & _ & _ & _ & _ & Hp3 & _).
transitivity (m_channel_reader md2); [unfold m_channel_reader; rewrite Hp3; reflexivity |].
subst md2. rewrite wvb_rdr', Hcr1. exact Hcr0. }
assert (HFI6 : FINV ly (w_H W) (ms_mem ms6)).
{ assert (HFIa : FINV ly (w_H W) mem0) by exact (finv_run B ly S _ W (ms_mem ms0) md0 (w_H W) E1 LH_mem _ _ usp HAR0 HFra WOK E1_0 Ulo Uhi HTOP HFI0).
assert (HFI1 : FINV ly (w_H W) (wbytes mem0 (Z_to_bv 64 RS_LO) bs)).
{ apply (finv_img_write B ly S _ W (ms_mem ms0) md0 (w_H W) mem0 _ RS_LO (RS_LO + n) HAR0 Hout); [intros x Hx; apply rs_in_img; unfold RS_LO, RS_HI in *; lia | apply (ivs_avoid_sub RS_LO RS_HI); [vm_compute; reflexivity | lia | unfold RS_LO, RS_HI in *; lia] | exact HFIa]. }
assert (HFI2 : FINV ly (w_H W) (ms_mem ms2)) by exact (finv_run B ly S _ W _ md1 (w_H W) E2 (ss_mem S_RE) _ _ usp HAR1 HFrb WOKre E2_0 Ulo Uhi HTOP HFI1).
assert (HFI3 : FINV ly (w_H W) mem3).
{ apply (finv_icpt B HB ARL ly S _ W (ms_mem ms2) md2 mem3 (fun _ => False) (usp + ICPT_SP - ESTACK) (usp + ICPT_SP) usp HAR2 HTOP Ulo Uhi); [| unfold ICPT_SP, ESTACK; lia | unfold ICPT_SP; lia | intros a [] | exact HFI2].
intros a Ha _ Hs. exact (Hfr3 a Ha Hs). }
assert (HFI4 : FINV ly (w_H W) (ms_mem ms4)) by exact (finv_run B ly S _ W mem3 md3 (w_H W) E3 (ss_mem S_CHK') _ _ usp HAR3 HFrc WOKchk E3_0 Ulo Uhi HTOP HFI3).
assert (HFI5 : FINV ly (w_H W) mem5).
{ apply (finv_icpt B HB ARL ly S _ W (ms_mem ms4) md4 mem5 (fun a => buf + len <= a < buf + len + n) (usp - 128 - ESTACK) (usp - 128) usp HAR4 HTOP Ulo Uhi Hfr5); [unfold ESTACK; lia | lia | | exact HFI4].
intros a Ha. exists buf, cap. split; [exact Hin | subst want; lia]. }
exact (finv_run B ly S _ W mem5 md5 (w_H W) E5 (ss_mem S_CPp) _ _ usp HAR5 HFr6 WOKcp E5_0 Ulo Uhi HTOP HFI5). }
(* field round 3 (Part A): the RELRO bytes along the same steps: the driver's runs by their frames, the read's store
   into the read stage (above the RELRO range), the read check's and memcpy's view frames *)
assert (HAD6 : arodata_ok_cf tfibsegs B (ms_mem ms6)).
{ assert (HADa : arodata_ok_cf tfibsegs B mem0) by exact (aro_run B W E1 LH_mem (ms_mem ms0) mem0 RO HFra WOK ltac:(rewrite E1_0; exact Ulo) HAD0).
assert (HAD1 : arodata_ok_cf tfibsegs B (wbytes mem0 (Z_to_bv 64 RS_LO) bs)).
{ apply (arodata_frame_cf tfibsegs B (fun a => RS_LO <= a < RS_LO + n) mem0 _); [| | exact HADa].
  - intros x Hx. apply Hout. pose proof (u64_range x). lia.
  - intros a Ha _. destruct (aro_img a RO Ha) as (Hb & _ & HI). split; [exact Hb|]. unfold RS_LO. lia. }
assert (HAD2 : arodata_ok_cf tfibsegs B (ms_mem ms2)) by exact (aro_run B W E2 (ss_mem S_RE) _ (ms_mem ms2) RO HFrb WOKre ltac:(rewrite E2_0; exact Ulo) HAD1).
assert (HAD3 : arodata_ok_cf tfibsegs B mem3).
{ apply (aro_icpt B ARL ly S _ W (ms_mem ms2) md2 mem3 (fun _ => False) (usp + ICPT_SP - ESTACK) (usp + ICPT_SP) usp RO HAR2 Ulo); [| unfold ICPT_SP, ESTACK; lia | intros a [] | exact HAD2].
  intros a Ha _ Hs. exact (Hfr3 a Ha Hs). }
assert (HAD4 : arodata_ok_cf tfibsegs B (ms_mem ms4)) by exact (aro_run B W E3 (ss_mem S_CHK') mem3 (ms_mem ms4) RO HFrc WOKchk ltac:(rewrite E3_0; exact Ulo) HAD3).
assert (HAD5 : arodata_ok_cf tfibsegs B mem5).
{ apply (aro_icpt B ARL ly S _ W (ms_mem ms4) md4 mem5 (fun a => buf + len <= a < buf + len + n) (usp - 128 - ESTACK) (usp - 128) usp RO HAR4 Ulo Hfr5); [unfold ESTACK; lia | | exact HAD4].
  intros a Ha. exists buf, cap. split; [exact Hin | subst want; lia]. }
exact (aro_run B W E5 (ss_mem S_CPp) mem5 (ms_mem ms6) RO HFr6 WOKcp ltac:(rewrite E5_0; exact Ulo) HAD5). }
destruct CASE as [[Hfull HSG] | [Hpart HSn]].
+
assert (Hge : cap <= Z.of_nat (length data)) by (subst want; lia).
assert (Hnlt : (Z.of_nat (length data) <? cap) = false) by (apply Z.ltb_ge; lia). rewrite Hnlt.
destruct G5 as [G5 | ?]; [| lia].
assert (HR6 : runs_at usp (mrestrict (w_H W) (ms_mem ms6)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ eapply (runs_at_frame E5 (ss_facts S_G) (ss_mem S_CPp)); [exact (st_ok_facts_ok tfibsegs E5 S_G _ HSG) | exact (proj2 (proj2 (proj2 (proj2 wbs_iter2)))) | exact HFr6 | rewrite E5_0; lia | exact HR5]. }
assert (HU6 : stk_up usp ly W (ms_mem ms6)) by exact (YD2acf.stk_up_frame E5 (ss_facts S_G) (ss_mem S_CPp) W mem5 (ms_mem ms6) usp ly
(st_ok_facts_ok tfibsegs E5 S_G _ HSG) (proj2 (proj2 (proj2 (proj2 wbs_iter2)))) HFr6 ltac:(rewrite E5_0; lia) Uhi HTOP HU5).
pose proof (HAR6 S_G HSG ltac:(do 3 eexists; reflexivity)) as HAR6'.
destruct (Z.eq_dec cap (2 ^ 26)) as [Hmax | Hsmall].
* assert (Hle : (MAX_INPUT <=? cap) = true) by (apply Z.leb_le; unfold MAX_INPUT; lia). rewrite Hle.
exact (gr_refused B HB ARL REFUSED sp inp xw xd a0 p rnd Hsp E5 W ms6 md6 ly S p buf cap Hp HE5 HSG G5 HAR6' HAI6 HTOP
ltac:(rewrite <- Hfull; exact Hfds6) Hcr6 Hfs6 Hmax).
* assert (Hnle : (MAX_INPUT <=? cap) = false) by (apply Z.leb_gt; unfold MAX_INPUT; lia). rewrite Hnle.
pose proof (CONT ltac:(lia) ltac:(lia)) as CONT'.
apply (gr_grow B NP NPT NPS HB ARL ML MSITE MCPY R FREE NS nsec_malloc_cf nsec_free_cf NRUN HULL_NS RO sp brk mbase inp xw xd a0 p rnd Hargv Hsp Hva Hve Hvl Hlau E5 W ms6 md6 ly S p data pb buf cap Hp HE5 HSG G5 HAR6' HAI6 HTOP Hbl Hpb
HNP HHp HXS HR6 HU6 ltac:(rewrite <- Hfull; exact Hfds6) Hcr6 Hfs6 HFI6 HAD6 K ltac:(lia) Hpow Hcapm Hnn ltac:(rewrite <- Hfull; exact HBLK6) Hminv ltac:(unfold dlen; lia)
ltac:(pose proof (ns_pre_max cap ltac:(lia)); lia)).
exact CONT'.
+
assert (HR6 : runs_at usp (mrestrict (w_H W) (ms_mem ms6)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn)).
{ eapply (runs_at_frame E5 (ss_facts S_RDn) (ss_mem S_CPp)); [exact (st_ok_facts_ok tfibsegs E5 S_RDn _ HSn) | exact (proj1 (proj2 (proj2 (proj2 wbs_iter2)))) | exact HFr6 | rewrite E5_0; lia | exact HR5]. }
assert (HU6 : stk_up usp ly W (ms_mem ms6)) by exact (YD2acf.stk_up_frame E5 (ss_facts S_RDn) (ss_mem S_CPp) W mem5 (ms_mem ms6) usp ly
(st_ok_facts_ok tfibsegs E5 S_RDn _ HSn) (proj1 (proj2 (proj2 (proj2 wbs_iter2)))) HFr6 ltac:(rewrite E5_0; lia) Uhi HTOP HU5).
pose proof (HAR6 S_RDn HSn ltac:(do 3 eexists; reflexivity)) as HAR6'.
pose proof (add_rt B HB sp inp xw xd a0 p rnd Hsp E5 S_RDn W ms6 ly S Hp md6 HE5 HSn HAR6' (proj1 (proj2 rd0_ext))) as HS7.
rewrite (proj1 (proj2 with_rt_eqs)) in HS7.
pose proof (reabs_RD EL E5 S_RDn_rt ms6 (w_H W) (proj1 HE5) (proj2 HE5) HS7
(proj1 (proj2 (proj2 (proj2 (proj2 mem_RD_rt))))) (proj1 (proj2 reabs_chk_RD))
ltac:(rewrite (proj1 (proj2 mem_RD_rt)); apply submem_refl)) as HSR.
cbn [ms_regs restrict] in HSR.
pose proof S_T_regs as (_ & _ & _ & N9 & N19 & N21 & _).
assert (X19 : getr (ms_regs ms6) 19%bv = w64 (len + n)).
{ rewrite (st_ok_restrict_reg tfibsegs (w_H W) E5 S_RDn ms6 19%bv HSn), N19. apply (YD23cf.denot_of_U). exact Ulen1. }
assert (X21 : getr (ms_regs ms6) 21%bv = w64 cap).
{ rewrite (st_ok_restrict_reg tfibsegs (w_H W) E5 S_RDn ms6 21%bv HSn), N21. apply YD23cf.denot_of_U. rewrite U_SOff, E5_59, Z.add_0_r. apply zcanon_id. unfold M64; lia. }
assert (X9 : getr (ms_regs ms6) 9%bv = w64 buf).
{ rewrite (st_ok_restrict_reg tfibsegs (w_H W) E5 S_RDn ms6 9%bv HSn), N9. apply YD23cf.denot_of_U. rewrite U_SOff, E5_46, Z.add_0_r. apply zcanon_id. unfold M64; lia. }
assert (A46 : ew (E_RD EL (ms_regs ms6)) A_BUF = w64 buf) by (unfold A_BUF; change 46%nat with (K_M1 + 4)%nat; rewrite (E_RD_new EL (ms_regs ms6) 4) by (cbn; lia); exact X9).
assert (A58 : ew (E_RD EL (ms_regs ms6)) A_LEN = w64 (len + n)) by (unfold A_LEN; change 58%nat with (K_M1 + 16)%nat; rewrite (E_RD_new EL (ms_regs ms6) 16) by (cbn; lia); exact X19).
assert (A59 : ew (E_RD EL (ms_regs ms6)) A_CAP = w64 cap) by (unfold A_CAP; change 59%nat with (K_M1 + 17)%nat; rewrite (E_RD_new EL (ms_regs ms6) 17) by (cbn; lia); exact X21).
specialize (HSR ltac:(unfold afact_ok, fact_len, fact_cap; cbn [af_lo af_hi af_al2]; rewrite A58, A59; unfold w64; rewrite !u64_lit by lia;
repeat split; first [lia | rewrite Z.mod_1_r; reflexivity | change (2 ^ 16) with 65536; exact Hcapm])).
apply (IH K (E_RD EL (ms_regs ms6)) W ms6 md6 ly S Hp data pb buf (len + n) cap); try assumption; try lia.
* split; [intros k Hk; apply E_RD_old; exact Hk | reflexivity].
* rewrite A46. apply u64_lit. lia.
* rewrite A58. apply u64_lit. lia.
* rewrite A59. apply u64_lit. lia.
Qed.
Lemma RPX_S data fs f cap :
RPX data fs (S f) cap = if dlen data <? cap then POSTX data fs else if MAX_INPUT <=? cap then diag msg_refused fs else RPX data fs f (2 * cap).
Proof. reflexivity. Qed.
Theorem loop_RP : forall (f : nat) E (W : world tfibsegs) ms md ly Sa Hp data (pb : sptr) (buf len cap : Z),
eagree E -> st_ok tfibsegs E S_RD (restrict (w_H W) ms) ->
bv_unsigned (ew E A_BUF) = buf -> bv_unsigned (ew E A_LEN) = len -> bv_unsigned (ew E A_CAP) = cap ->
ARcf tfibsegs B ly Sa Hp W (ms_mem ms) md -> AI tfibsegs (w_H W) (w_A W) md -> top_ok usp ly ->
blocks Sa = [(pb, cap)] -> sptr_addr B ly pb = buf -> pb <> PNull -> Hp = [] -> NP Sa -> xs_placed_cf ly Sa -> drv_minv Sa cap (dlen data) ->
runs_at usp (mrestrict (w_H W) (ms_mem ms)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn) -> stk_up usp ly W (ms_mem ms) ->
blk (w_H W) (ms_mem ms) buf len data ->
0 <= len < cap -> len <= dlen data -> 65536 <= cap <= 2 ^ 26 -> (exists e, 0 <= e /\ cap = 2 ^ e) -> 2 ^ 26 <= cap * 2 ^ (Z.of_nat f) ->
FINV ly (w_H W) (ms_mem ms) ->
fs_lookup (in_fs inp) p = Some data -> m_fs md = in_fs inp -> m_fds md = APSG.fds3 (FdFile p (Z_to_bv 64 len)) -> m_channel_reader md = true ->
NS Sa <= NS init_state + ns_pre cap ->
arodata_ok_cf tfibsegs B (ms_mem ms) ->
srealizes tfibsegs (mkCfg ms md) (RPX data (in_fs inp) (S f) cap).
Proof.
induction f as [|f IH]; intros E W ms md ly Sa Hp data pb buf len cap HE HS E46 E58 E59 HAR HAI HTOP Hbl Hpb Hnn HHp HNP HXS Hminv HR HU HBLK
Hlen Hdl Hcap Hpow Hfuel HFI Hlk Hfs Hfds Hcr HNS HAD; rewrite RPX_S.
- apply (loop_seg (Z.to_nat (cap - len)) _ E W ms md ly Sa Hp data pb buf len cap (Nat.le_refl _) HE HS E46 E58 E59 HAR HAI HTOP Hbl Hpb Hnn HHp HNP HXS Hminv HR HU HBLK Hlen Hdl Hcap Hpow HFI Hlk Hfs Hfds Hcr HNS HAD).
intros Hsmall _. exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
- apply (loop_seg (Z.to_nat (cap - len)) _ E W ms md ly Sa Hp data pb buf len cap (Nat.le_refl _) HE HS E46 E58 E59 HAR HAI HTOP Hbl Hpb Hnn HHp HNP HXS Hminv HR HU HBLK Hlen Hdl Hcap Hpow HFI Hlk Hfs Hfds Hcr HNS HAD).
intros Hsmall Hge.
intros W' ms' md' ly' S' pb' ER' HS' X46 X58 X59 HAR' HAI' HTOP' Hbl' Hnn' HNP' HXS' Hminv' HR' HU' HBLK' HFI' Hfds' Hcr' Hfs' HNS' HAD'.
assert (Hcap2 : 2 * cap <= 2 ^ 26) by (destruct Hpow as (e & He & Hce); exact (pow2_double_le cap e He Hce Hsmall)).
(* the grow's malloc is the next of the prefix's mallocs: ns_pre counts one more at 2 * cap *)
assert (HNS2 : NS S' <= NS init_state + ns_pre (2 * cap)) by (rewrite ns_pre_double by lia; lia).
apply (IH ER' W' ms' md' ly' S' Hp data pb' (sptr_addr B ly' pb') cap (2 * cap)); try assumption; try lia.
+ split; [intros k Hk; subst ER'; apply E_RD_old; exact Hk | reflexivity].
+ destruct Hpow as (e & He & Hce). exists (e + 1). split; [lia|]. rewrite Z.pow_add_r by lia. lia.
+ rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia. lia.
Qed.
Theorem tfib_rd0_file_at : forall ws (W : world tfibsegs) ms md ly S Hp data (pb : sptr),
(length p < 4096)%nat -> p <> [] -> p <> dot_path -> fs_lookup (in_fs inp) p = Some data -> NS S <= NS init_state + 1 ->
st_ok tfibsegs (havoc EL K_M1 ws) ss_rd0 (restrict (w_H W) ms) ->
runs_at usp (mrestrict (w_H W) (ms_mem ms)) (runs_main_tfa true sp (ed_top rnd) [a0; p] envp efn) -> stk_up usp ly W (ms_mem ms) ->
AI tfibsegs (w_H W) (w_A W) md -> ARcf tfibsegs B ly S Hp W (ms_mem ms) md -> Hp = [] -> top_ok usp ly ->
blocks S = [(pb, 65536)] -> pb <> PNull -> sptr_addr B ly pb = bv_unsigned (ew (havoc EL K_M1 ws) A_BUF) -> NP S -> xs_placed_cf ly S ->
prim_pristine_except S [] -> quar_bytes S = 0 -> frames S = [] -> qtight S ->
FINV ly (w_H W) (ms_mem ms) ->
m_fs md = in_fs inp -> m_fds md = APSG.fds3 (FdFile p (Z_to_bv 64 0)) -> m_channel_reader md = true ->
arodata_ok_cf tfibsegs B (ms_mem ms) ->
srealizes tfibsegs (mkCfg ms md) (RPX data (in_fs inp) READ_FUEL CAP0).
Proof.
intros ws W ms md ly S Hp data pb Hlenp Hne Hnd Hlk HNS HS HR HU HAI HAR HHp HTOP Hbl Hnn Hpb HNP HXS HP0 HQ0 HF0 HT0 HFI Hfs Hfds Hcr HAD.
pose proof Hsp as (Ulo & Uhi & U16). pose proof (u64_range sp) as Usp.
pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as CR. unfold ASAN_CEIL in CR.
set (E1 := havoc EL K_M1 ws) in *.
assert (HE1 : eagree E1) by (subst E1; split; [intros k Hk; apply ew_havoc_old; exact Hk | reflexivity]).
assert (Hin : In (sptr_addr B ly pb, 65536) (ablocks B ly S)) by (unfold ablocks; rewrite Hbl; left; reflexivity).
pose proof (alc_blocks _ _ ARL ly S _ W (ms_mem ms) md _ _ HAR Hin) as (Hal & Hb4096 & Hbce & _).
pose proof (add_rt B HB sp inp xw xd a0 p rnd Hsp E1 ss_rd0 W ms ly S Hp md HE1 HS HAR (proj1 rd0_ext)) as HS'.
rewrite (proj1 with_rt_eqs) in HS'.
pose proof (reabs_RD EL E1 ss_rd0_rt ms (w_H W) (proj1 HE1) (proj2 HE1) HS' (proj1 (proj2 (proj2 (proj2 mem_RD_rt)))) (proj1 reabs_chk_RD)
ltac:(rewrite (proj1 mem_RD_rt); apply submem_refl)) as HSR.
cbn [ms_regs restrict] in HSR.
set (ER := E_RD EL (ms_regs ms)) in *.
pose proof ss_rd0_regs as (Q9 & Q19 & Q21 & _).
assert (R9 : getr (ms_regs ms) 9%bv = ew E1 A_BUF) by (rewrite (st_ok_restrict_reg tfibsegs (w_H W) E1 ss_rd0 ms 9%bv HS), Q9; cbn [sv_denot]; rewrite Z.add_0_r; apply Z_to_bv_bv_unsigned).
assert (R19 : getr (ms_regs ms) 19%bv = Z_to_bv 64 0) by (rewrite (st_ok_restrict_reg tfibsegs (w_H W) E1 ss_rd0 ms 19%bv HS), Q19; reflexivity).
assert (R21 : getr (ms_regs ms) 21%bv = Z_to_bv 64 65536) by (rewrite (st_ok_restrict_reg tfibsegs (w_H W) E1 ss_rd0 ms 21%bv HS), Q21; reflexivity).
assert (A46 : ew ER A_BUF = ew E1 A_BUF) by (subst ER; unfold A_BUF; change 46%nat with (K_M1 + 4)%nat; rewrite (E_RD_new EL _ 4) by (cbn; lia); exact R9).
assert (A58 : ew ER A_LEN = Z_to_bv 64 0) by (subst ER; unfold A_LEN; change 58%nat with (K_M1 + 16)%nat; rewrite (E_RD_new EL _ 16) by (cbn; lia); exact R19).
assert (A59 : ew ER A_CAP = Z_to_bv 64 65536) by (subst ER; unfold A_CAP; change 59%nat with (K_M1 + 17)%nat; rewrite (E_RD_new EL _ 17) by (cbn; lia); exact R21).
specialize (HSR ltac:(unfold afact_ok, fact_len, fact_cap; cbn [af_lo af_hi af_al2]; rewrite A58, A59, !u64_lit by lia; repeat split; first [lia | rewrite Z.mod_1_r; reflexivity | change (2 ^ 16) with 65536; reflexivity])).
unfold READ_FUEL, CAP0.
assert (HNS0 : NS S <= NS init_state + ns_pre 65536) by (rewrite ns_pre_cap0; exact HNS).
apply (loop_RP 10 ER W ms md ly S Hp data pb (sptr_addr B ly pb) 0 65536); try assumption.
- subst ER. split; [intros k Hk; apply E_RD_old; exact Hk | reflexivity].
- rewrite A46, <- Hpb. reflexivity.
- rewrite A58. apply u64_lit. lia.
- rewrite A59. apply u64_lit. lia.
- reflexivity.
- exact (drv_minv_init S _ HP0 HQ0 HF0 HT0).
- intros i Hi. lia.
- lia.
- unfold dlen. lia.
- lia.
- exists 16. split; [lia | reflexivity].
- cbn. lia.
Qed.
End g.
Theorem tfib_rd0_file (B : asyms) (NP : astate -> Prop) (NPT : YD1w_cf.iface_room_np_tail NP) (NPS : YD1w_cf.iface_room_np_step NP)
(HB : TfibSyms B) (ARL : AR_laws_cf tfibsegs B) (ML : model_laws_cf (as_universe B))
(MSITE : malloc_site_tfa B) (RCHK : read_check_tfa B) (MCPY : memcpy_site_tfa B)
(R : world tfibsegs -> world tfibsegs -> Prop) (FREE : free_site_tfa B R) (NS : astate -> Z)
(nsec_malloc_cf : forall n tr s,
  YGcfXs.cfx_ipost (YG00cf.malloc_cf n tr s) (fun r => NS (snd r) <= NS s + (if from_primary n then 0 else 1)))
(nsec_free_cf : forall p tr s, YGcfXs.cfx_ipost (YG00cf.free_cf p tr s) (fun r => NS (snd r) <= NS s))
(NRUN : Z) (HULL_NS : forall S, NS S <= NRUN -> cf_hull_ok S) (NS_PRE : NS init_state + 12 <= NRUN) (RO : relro_ok)
(REFUSED : refused_leaf_tfa B) (HDR : hdr_tfa B NP NS) : rd0_file_tfa B NP NS.
Proof.
intros sp brk mbase inp xw xd ws W ms md ly S Hp a0 p data pb rnd
Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs Hlen Hne Hnd Hlk HNS HS HR HU HAI HAR HHp HTOP Hbl Hnn Hpb HNP HXS HP0 HQ0 HF0 HT0 HFI Hfs Hfds Hcr HAD.
exact (tfib_rd0_file_at B NP NPT NPS HB ARL ML MSITE RCHK MCPY R FREE NS nsec_malloc_cf nsec_free_cf NRUN HULL_NS NS_PRE RO REFUSED HDR sp brk mbase inp xw xd a0 p
rnd Hargv Hsp Hva Hve Hvl Hlau Hvi Hvfs ws W ms md ly S Hp data pb Hlen Hne Hnd Hlk HNS HS HR HU HAI HAR HHp HTOP Hbl Hnn Hpb HNP HXS HP0 HQ0 HF0 HT0
HFI Hfs Hfds Hcr HAD).
Qed.
End c.

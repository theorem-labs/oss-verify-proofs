(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from proofs/omx-clap-core/fuzz_preset/lib/A/PWorldH8.v, with its module paths and addresses changed; 3 of its 405 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: adapted from proofs/omx-clap-core/fuzz_manifest/lib/A/FMworldH8.v for plugin-hostd/fuzz_command's ASan build: module paths changed, the hand-off list comes from class StartData (A/CmdStartCert.v), so fm's computed avis8_all is the field of class TfibAvis8 (proved in A/CmdStartInst.v), the image hull ends at 0x606000, and the line references are this tree's; lia's euclidean-division flag is set Local (the file exports no setting). *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_command/lib/A/CmdWorldH8.v (donor image sha256 c0661b96b5bd), with its module paths changed and its addresses moved to reac-pw/fuzz_segconf's ASan build. *)
(* Modified by Theorem Labs, 2026-11: made from A/CmdWorldH8.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the auxv layout over the CONFIG_RSEQ flag; the start-up hand-off states computed per CONFIG_RSEQ flag; the launch's ProcInput). *)
(* Modified by Theorem Labs, 2026-11: the 2026-10 line that says adapted from fuzz_manifest's FMworldH8.v, which main does not have (fuzz_manifest has it), describes fuzz_command's CmdWorldH8.v, the file that A/CmdWorldH8.v was copied from, and the 2026-11 line on the file made from fuzz_preset's PWorldH8.v is carried from A/CmdWorldH8.v and describes that file. Here avis8_all is a Lemma proved by vm_compute over HS_tfib_list_all of BudgetWit/AW/AB01r_w.v, the twin of A/AB01r.v, not the field of a class: this library has no class StartData or TfibAvis8 and no A/CmdStartCert.v or A/CmdStartInst.v, and the comment on avis8_all no longer names fm. The 2026-10 line on the copy from fuzz_command's lib/A/CmdWorldH8.v names its module paths and addresses as changed; A/CmdWorldH8.v and this twin also differ from that file, among others, in their Requires, which take A/AB01r.v, here its twin AB01r_w.v, in place of A/CmdStartCert.v, in avis8_all, and in their section, which neither takes nor specializes a StartData, TfibHolesChk or TfibAvis8 context. The image hull ends at 0x601000 (img_hi of A/AB12.v's TFIB), which the comment below now gives in place of 0x606000. The comment below names the twins AD1d_w and AD1f_w and lib/BudgetWit/AsanWitness.v as the files that pass this file's proof in, where it named AD1d, AD1f and AD1p: A/AD1p.v passes the proof of A/CmdWorldH8.v and has no twin here. It also gives w_H8 as the field of YA0n_w.v's world record and the entry world W1 and its section hypothesis H1_8 as AD2i_w's, where it cited YA0n.v and AD2i.v and named AD2i: this file's H1_H8 is stated over AD2i_w.H1. Its head comment and the heading of band_in_maps give the lines of YA0e.v, AD1g.v and AD1d.v that hold vis, sh_lo .. in_allow, STK_P and band_in_maps .. band_facts, where they gave other lines of them. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* w_H8 (the field of YA0n_w.v's world record) for the entry world W1 of AD2i_w.v: on the two shadow bands, H1 is constant on
   each 8-byte-aligned word.  AD2i_w states it as its section hypothesis H1_8 and this file proves it;
   the twins AD1d_w and AD1f_w and lib/BudgetWit/AsanWitness.v (made from AD1p.v's argc <> 2 branch) pass the proof in.

   Why it holds.  On a band byte every disjunct of vis (YA0e.v:140-146) but in_allow is decided:
   band_facts below says the byte is mapped, is not noaccess and is lazy, the image hull ends at
   0x601000, and TOP = usp - 8388608 lies above both bands.  So there H1 = negb (in_allow || sliverb).
   in_allow runs over a_vis ch (YA0e.v:127-137).  Every entry of every a_vis of HS_tfib_list_all
   (AB01r_w.v, both CONFIG_RSEQ flags, checked by avis8_all below) has a base and a length that are multiples of 4096, except STK_P
   (AD1g.v:104); a multiple of 4096 is a multiple of 8 in app space and, after the division by 8, in
   shadow space, so every window of every other entry has ends that are multiples of 8.  STK_P's app
   window starts at usp - 8388608, above both bands, and its shadow window is [SL, SHE) with
   SL = shadow_off + (usp - 8388608) / 8, which usp's 16-alignment can leave unaligned, and
   SHE = shadow_off + 2 ^ 47 / 8.  sliverb (YD1h.v:10) is exactly [S0, SL) with
   S0 = shadow_off + run_ceil usp / 8, so the union of the two is [S0, SHE), whose ends are multiples
   of 8 (run_ceil is page-aligned). *)
(* Theorem Labs, 2026-11: cut to the declarations the usage path at 16 GiB uses. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.reac_pw.fuzz_segconf.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YP09 YK00 YK04 YA0i.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import YA0n_w.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK0g YK0c YK0d YK0e YK0f YK09 YA01.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import YA0c_w YA0e_w YA0d_w YA02_w YA0j_w.

From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A Require Import AB12.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import AB1h_w.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A Require Import AB13.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import AB01r_w.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG01 YG0f YG0v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import YG0n_w YG0r_w.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05 YD1h.

From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.BudgetWit.AW Require Import AD1g_w AD2i_w.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import AX2. Import AX2B. Import AX2S. Import APC. Import APG. Import APSG.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Open Scope Z_scope.

(* ---- expressions whose value is a multiple of 4096 ---- *)
Fixpoint pa (e : expr) : bool :=
match e with
| ELit z => Z.eqb (z mod 4096) 0
| EAlu op a b => match op with ALU_ADD => (pa a && pa b)%bool | _ => false end
| EMd op a b => match op with M_MUL => (pa a || pa b)%bool | _ => false end
| _ => false
end.

(* ---- a_vis entries: page-aligned at both ends, except STK_P ---- *)
Definition avis8_chk (c : acs) : bool :=
(existsb (fun p => pair_eqb p AD1g_w.STK_P) (a_vis c)
 && forallb (fun p => pair_eqb p AD1g_w.STK_P || (pa (fst p) && pa (snd p)))%bool (a_vis c))%bool.
(* by computation over the hand-off states of both CONFIG_RSEQ flags, HS_tfib_list_all of AB01r_w.v. *)
Lemma avis8_all : forallb avis8_chk HS_tfib_list_all = true.
Proof. vm_compute. reflexivity. Qed.

Lemma existsb_orb : forall (X : Type) (f g : X -> bool) (l : list X),
(existsb f l || existsb g l)%bool = existsb (fun x => (f x || g x)%bool) l.
Proof.
intros X f g l. induction l as [|x l IH]; cbn [existsb]; [reflexivity|].
rewrite <- IH. destruct (f x), (g x), (existsb f l), (existsb g l); reflexivity.
Qed.

(* existsb with one member of the list treated apart *)
Lemma existsb_one_out : forall (X : Type) (x : X) (l : list X) (f g : X -> bool) (b b' : bool),
In x l ->
(forall y, In y l -> f y = true -> y = x \/ g y = true) ->
(forall y, In y l -> g y = true -> y = x \/ f y = true) ->
(f x || b)%bool = (g x || b')%bool ->
(existsb f l || b)%bool = (existsb g l || b')%bool.
Proof.
intros X x l f g b b' Hx Hfg Hgf Hxx.
apply Bool.eq_iff_eq_true. split; intros H.
- apply orb_true_iff in H as [H|H].
  + apply existsb_exists in H as (y & Hy & Hfy). destruct (Hfg y Hy Hfy) as [->|Hg].
    * assert (T : (g x || b')%bool = true) by (rewrite <- Hxx, Hfy; reflexivity).
      apply orb_true_iff in T as [T|T]; apply orb_true_iff;
      [left; apply existsb_exists; exists x; exact (conj Hx T) | right; exact T].
    * apply orb_true_iff. left. apply existsb_exists. exists y. exact (conj Hy Hg).
  + assert (T : (g x || b')%bool = true) by (rewrite <- Hxx, H; apply orb_true_r).
    apply orb_true_iff in T as [T|T]; apply orb_true_iff;
    [left; apply existsb_exists; exists x; exact (conj Hx T) | right; exact T].
- apply orb_true_iff in H as [H|H].
  + apply existsb_exists in H as (y & Hy & Hgy). destruct (Hgf y Hy Hgy) as [->|Hf].
    * assert (T : (f x || b)%bool = true) by (rewrite Hxx, Hgy; reflexivity).
      apply orb_true_iff in T as [T|T]; apply orb_true_iff;
      [left; apply existsb_exists; exists x; exact (conj Hx T) | right; exact T].
    * apply orb_true_iff. left. apply existsb_exists. exists y. exact (conj Hy Hf).
  + assert (T : (f x || b)%bool = true) by (rewrite Hxx, H; apply orb_true_r).
    apply orb_true_iff in T as [T|T]; apply orb_true_iff;
    [left; apply existsb_exists; exists x; exact (conj Hx T) | right; exact T].
Qed.

(* a half-open range with ends a multiple of 8 does not tell the bytes of a word apart *)
Lemma range_const : forall lo hi z, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= z ->
((lo <=? z) && (z <? hi))%bool = ((lo <=? z - z mod 8) && (z - z mod 8 <? hi))%bool.
Proof.
intros lo hi z Hlo Hhi Hz.
pose proof (Z.mod_pos_bound z 8 ltac:(lia)) as Hm. pose proof (Z.div_mod z 8 ltac:(lia)) as Hd.
apply Z.mod_divide in Hlo as [ql ->]; [|lia]. apply Z.mod_divide in Hhi as [qh ->]; [|lia].
remember (z / 8) as k. remember (z mod 8) as r. clear Heqk Heqr.
destruct (Z.leb_spec (ql * 8) z), (Z.leb_spec (ql * 8) (z - r)),
         (Z.ltb_spec z (qh * 8)), (Z.ltb_spec (z - r) (qh * 8));
cbn [andb]; first [reflexivity | exfalso; lia].
Qed.

(* two half-open ranges that meet *)
Lemma range_join : forall lo mid hi z, lo <= mid -> mid <= hi ->
((((mid <=? z) && (z <? hi)) || ((lo <=? z) && (z <? mid)))%bool = ((lo <=? z) && (z <? hi))%bool).
Proof.
intros lo mid hi z H1 H2.
destruct (Z.leb_spec lo z), (Z.leb_spec mid z), (Z.ltb_spec z mid), (Z.ltb_spec z hi);
cbn [andb orb]; first [reflexivity | exfalso; lia].
Qed.

Section f.
Section g.
Variables (sp : word) (rdraw : EntryDraw) (brk : word) (inp : ProcInput).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hfit : entry_stack_fits sp (in_argv inp) (in_envp inp).
Variable h : nat.
Variables (ch : acs) (E : env) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis Hch : HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch.
#[local] Notation argv := (in_argv inp).
#[local] Notation envp := (in_envp inp).
#[local] Notation uid := (in_uid inp).
#[local] Notation hw := (in_hwcap inp).
(* The invariant abstract and the input's own fields, as BudgetWit/AW/AD1g_w.v. *)
Variable SINV : env -> (word -> option byte) -> Prop.
#[local] Notation argH := (YA02_w.argH0 sp rdraw argv envp
  (in_image_fs inp) (in_stdin inp) uid (in_gid inp) hw (in_groups inp) (in_net inp)
  (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)).
#[local] Notation TOP := (YA02_w.TOP sp).
#[local] Notation LIM := YA02_w.LIMIT.
Hypothesis SINV_sp0 : forall E' M, SINV E' M -> uE E' e_sp0 = TOP + 8388608.
Hypothesis HC : cs_ok TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model.
#[local] Notation u := (uE E).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation vm := (vm_maps (m_vmmaps model)).

Ltac inst H := try specialize (H sp); try specialize (H rdraw); try specialize (H brk); try specialize (H inp);
try specialize (H Hsp); try specialize (H Hva); try specialize (H Hve); try specialize (H Hfit); try specialize (H h); try specialize (H ch);
try specialize (H E); try specialize (H R); try specialize (H FULL); try specialize (H model); try specialize (H Hch);
try specialize (H SINV); try specialize (H SINV_sp0); try specialize (H HC).
Ltac get L := let H := fresh "L" in pose proof L as H; inst H; exact H.
#[local] Definition band_vals := ltac:(get @AD1g_w.band_vals).
#[local] Definition vm_In' := ltac:(get @AD1g_w.vm_In').
#[local] Definition tfib_hole_maps := ltac:(get @AD1g_w.tfib_hole_maps).
#[local] Definition uS0 := ltac:(get @AD1g_w.uS0).
#[local] Definition uSp0 := ltac:(get @AD1g_w.uSp0).
#[local] Definition usp_range := ltac:(get @AD1g_w.usp_range).
#[local] Ltac vin := apply vm_In'; cbn; tauto.

(* ---- the bands are mapped, not noaccess, and lazy (AD1d.v:120-142) ---- *)
Lemma band_in_maps : forall a, in_band_rw a ->
(bv_unsigned (fst (AD1g_w.dLow E)) <= a < bv_unsigned (fst (AD1g_w.dLow E)) + bv_unsigned (snd (AD1g_w.dLow E)))
\/ (bv_unsigned (fst (AD1g_w.dHigh E)) <= a < bv_unsigned (fst (AD1g_w.dHigh E)) + bv_unsigned (snd (AD1g_w.dHigh E))).
Proof.
intros a Ha. pose proof band_vals as (VL & _ & VH). unfold wzp in VL, VH.
apply (f_equal fst) in VL as L1; apply (f_equal snd) in VL as L2.
apply (f_equal fst) in VH as Y1; apply (f_equal snd) in VH as Y2.
cbn [fst snd] in L1, L2, Y1, Y2. rewrite L1, L2, Y1, Y2.
unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha. lia.
Qed.

Lemma band_facts : forall x : word, in_band_rw (bv_unsigned x) ->
in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false
/\ page_in_ranges (page_base x) (m_vm_lazy model) = true
/\ in_ivs (bv_unsigned x) vm = true.
Proof.
intros x Hx. pose proof (ho_kinds TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) as K.
rewrite tfib_hole_maps in K.
assert (KD : forall m, In m AD1g_w.TFIB_TAIL12 -> am_kind m = KRWLAZY ->
bv_unsigned (fst (AD1g_w.dmm E m)) <= bv_unsigned x < bv_unsigned (fst (AD1g_w.dmm E m)) + bv_unsigned (snd (AD1g_w.dmm E m)) ->
in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false /\ page_in_ranges (page_base x) (m_vm_lazy model) = true).
{ intros m Hm Hk Hr. apply (proj1 (Forall_forall _ _) K m); [apply in_app_iff; right; apply in_app_iff; right; exact Hm | exact Hk | exact Hr]. }
assert (IN : forall d, In d vm -> bv_unsigned (fst d) <= bv_unsigned x < bv_unsigned (fst d) + bv_unsigned (snd d) -> in_ivs (bv_unsigned x) vm = true).
{ intros d Hd Hr. unfold in_ivs. apply existsb_exists. exists d. split; [exact Hd|].
  apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
destruct (band_in_maps (bv_unsigned x) Hx) as [R0|R0].
- destruct (KD (AD1g_w.mk (ELit 2147446784) 268435456 KRWLAZY) ltac:(cbn; tauto) eq_refl R0) as [A1 A2].
  split; [exact A1|]. split; [exact A2|]. apply (IN (AD1g_w.dLow E)); [vin | exact R0].
- destruct (KD (AD1g_w.mk (ELit 2201439137792) 15392894357504 KRWLAZY) ltac:(cbn; tauto) eq_refl R0) as [A1 A2].
  split; [exact A1|]. split; [exact A2|]. apply (IN (AD1g_w.dHigh E)); [vin | exact R0].
Qed.

(* ---- values modulo 2 ^ 64 ---- *)
Lemma eqm_mod4096 : forall x y : Z, eqm x y -> x mod 4096 = y mod 4096.
Proof.
intros x y [q Hq]. rewrite Hq. replace (q * 2 ^ 64) with (q * 2 ^ 52 * 4096) by lia. apply Z_mod_plus_full.
Qed.
Lemma eqm_of_eq : forall x y : Z, x = y -> eqm x y.
Proof. intros x y ->. apply eqm_refl. Qed.
Lemma uE_lit_eqm : forall z, eqm (u (ELit z)) z.
Proof. intros z. unfold uE. cbn [edenot]. apply eqm_u_lit. Qed.
Lemma uE_mul_eqm : forall a b, eqm (u (EMd M_MUL a b)) (u a * u b).
Proof. intros a b. unfold uE. cbn [edenot]. apply u_mul_eqm. Qed.
Lemma uE_mul_lit_eqm : forall k b, eqm (u (EMd M_MUL (ELit k) b)) (k * u b).
Proof.
intros k b. eapply eqm_trans; [apply uE_mul_eqm|].
apply eqm_mul_r. apply uE_lit_eqm.
Qed.
Lemma pa_ok : forall e, pa e = true -> u e mod 4096 = 0.
Proof.
intros e.
induction e as [z|v|op x IHx y IHy|op x IHx y IHy|op x IHx y IHy|op x IHx y IHy|sx lo n x IHx|sx kk i n];
cbn [pa]; intros Hp; try discriminate Hp.
- rewrite (eqm_mod4096 _ _ (uE_lit_eqm _)). apply Z.eqb_eq. exact Hp.
- destruct op; try discriminate Hp. apply andb_prop in Hp as [P1 P2].
  rewrite (eqm_mod4096 _ _ (AD1g_w.uE_add_eqm E x y)).
  rewrite Z.add_mod by lia. rewrite (IHx P1), (IHy P2). reflexivity.
- destruct op; try discriminate Hp.
  rewrite (eqm_mod4096 _ _ (uE_mul_eqm x y)).
  rewrite Z.mul_mod by lia. apply orb_prop in Hp as [P|P];
  [rewrite (IHx P), Z.mul_0_l | rewrite (IHy P), Z.mul_0_r]; apply Z.mod_0_l; lia.
Qed.

(* ---- the entries of a_vis ch ---- *)
Lemma avis8_ch : avis8_chk ch = true.
Proof. exact (proj1 (forallb_forall _ _) avis8_all ch (HS_tfib_r_In _ h ch Hch)). Qed.
Lemma stk_in : In AD1g_w.STK_P (a_vis ch).
Proof.
pose proof avis8_ch as X. unfold avis8_chk in X. apply andb_prop in X as [X _].
apply existsb_exists in X as (p & Hp & He). apply pair_eqb_eq in He. subst p. exact Hp.
Qed.
Lemma avis8_entry : forall p, In p (a_vis ch) ->
p = AD1g_w.STK_P \/ (pa (fst p) = true /\ pa (snd p) = true).
Proof.
intros p Hp. pose proof avis8_ch as X. unfold avis8_chk in X. apply andb_prop in X as [_ X].
pose proof (proj1 (forallb_forall _ _) X p Hp) as Y. cbn beta in Y. apply orb_prop in Y as [Y|Y].
- left. apply pair_eqb_eq. exact Y.
- right. apply andb_prop in Y as [Y1 Y2]. exact (conj Y1 Y2).
Qed.

(* ---- in_allow as one existsb ---- *)
Definition Qc (p : expr * expr) (z : Z) : bool :=
(((u (fst p) <=? z) && (z <? u (fst p) + u (snd p)))
 || ((shadow_off TFIB + u (fst p) / 8 <=? z) && (z <? shadow_off TFIB + (u (fst p) + u (snd p)) / 8)))%bool.
Lemma in_allow_Qc : forall z, in_allow TFIB E ch z = existsb (fun p => Qc p z) (a_vis ch).
Proof.
intros z. unfold in_allow, in_vis, in_sh, sh_lo, sh_hi. rewrite existsb_orb. reflexivity.
Qed.
Lemma Qc_const : forall p z, 0 <= z -> pa (fst p) = true -> pa (snd p) = true ->
Qc p z = Qc p (z - z mod 8).
Proof.
intros p z Hz P1 P2. pose proof (pa_ok _ P1) as A1. pose proof (pa_ok _ P2) as A2.
pose proof (AD1g_w.uE_bound E (fst p)) as B1. pose proof (AD1g_w.uE_bound E (snd p)) as B2.
assert (S1 : (u (fst p) + u (snd p)) mod 4096 = 0) by (rewrite Z.add_mod by lia; rewrite A1, A2; reflexivity).
assert (M8 : forall x, x mod 4096 = 0 -> x mod 8 = 0).
{ intros x Hx. apply Z.mod_divide in Hx as [q ->]; [|lia]. replace (q * 4096) with (q * 512 * 8) by lia. apply Z_mod_mult. }
assert (D8 : forall x, x mod 4096 = 0 -> (shadow_off TFIB + x / 8) mod 8 = 0).
{ intros x Hx. apply Z.mod_divide in Hx as [q ->]; [|lia].
  replace (q * 4096) with (q * 512 * 8) by lia. rewrite Z.div_mul by lia.
  replace (shadow_off TFIB + q * 512) with ((268431360 + q * 64) * 8) by (cbn; lia). apply Z_mod_mult. }
unfold Qc. f_equal.
- apply range_const; [apply M8; exact A1 | apply M8; exact S1 | exact Hz].
- apply range_const; [apply D8; exact A1 | apply D8; exact S1 | exact Hz].
Qed.

(* ---- STK_P ---- *)
Lemma uSTK_lo : u (fst AD1g_w.STK_P) = usp - 8388608.
Proof.
pose proof usp_range as [UR _]. pose proof uS0 as US.
unfold AD1g_w.STK_P. cbn [fst].
rewrite (AD1g_w.uE_add_neglit E AD1g_w.eSp0 (-8388608) ltac:(lia) ltac:(rewrite US; lia)). rewrite US. lia.
Qed.
Lemma uSTK_sum : eqm (u (fst AD1g_w.STK_P) + u (snd AD1g_w.STK_P)) (2 ^ 47).
Proof.
pose proof usp_range as [UR _]. pose proof uS0 as US. pose proof uSp0 as [UV _].
assert (HS : eqm (u (snd AD1g_w.STK_P)) (140737496743936 - usp)).
{ unfold AD1g_w.STK_P. cbn [snd].
  eapply eqm_trans; [apply (AD1g_w.uE_add_eqm E)|].
  eapply eqm_trans;
  [apply eqm_add; [apply (AD1g_w.uE_add_eqm E) | apply eqm_u_lit]|].
  eapply eqm_trans;
  [apply eqm_add; [apply eqm_add; [apply (uE_mul_lit_eqm (-32768) (EVar 0)) | apply (uE_mul_lit_eqm (-16) (EVar 6))] | apply eqm_refl]|].
  rewrite !(AD1g_w.uE_var E). rewrite <- US, UV. apply eqm_of_eq. lia. }
rewrite uSTK_lo. eapply eqm_trans; [apply eqm_add; [apply eqm_refl | exact HS]|].
apply eqm_of_eq. lia.
Qed.

#[local] Notation SOFF := (shadow_off TFIB).
#[local] Notation SL := (SOFF + (usp - 8388608) / 8).
#[local] Notation S0 := (SOFF + run_ceil usp / 8).
#[local] Notation SHE := (SOFF + (u (fst AD1g_w.STK_P) + u (snd AD1g_w.STK_P)) / 8).

Lemma stk_app_above : kHighShadowEnd <= u (fst AD1g_w.STK_P).
Proof. pose proof usp_range as [UR _]. rewrite uSTK_lo. unfold kHighShadowEnd. lia. Qed.
Lemma S0_le_SL : S0 <= SL.
Proof.
pose proof usp_range as [UR _].
assert (run_ceil usp <= usp - 8388608) by (unfold run_ceil; change stack_max_size with 8388608; apply page_floor_le).
assert (run_ceil usp / 8 <= (usp - 8388608) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.
Lemma SL_le_SHE : SL <= SHE.
Proof.
pose proof (AD1g_w.uE_bound E (snd AD1g_w.STK_P)) as B2. rewrite uSTK_lo.
assert ((usp - 8388608) / 8 <= (usp - 8388608 + u (snd AD1g_w.STK_P)) / 8) by (apply Z.div_le_mono; lia).
lia.
Qed.
Lemma S0_mod8 : S0 mod 8 = 0.
Proof.
assert (RC : run_ceil usp mod 4096 = 0) by (unfold run_ceil, page_floor; apply Z_mod_mult).
apply Z.mod_divide in RC as [q Hq]; [|lia]. rewrite Hq.
replace (q * 4096) with (q * 512 * 8) by lia. rewrite Z.div_mul by lia.
replace (SOFF + q * 512) with ((268431360 + q * 64) * 8) by (cbn; lia). apply Z_mod_mult.
Qed.
Lemma SHE_mod8 : SHE mod 8 = 0.
Proof.
destruct uSTK_sum as [q Hq]. rewrite Hq.
replace (2 ^ 47 + q * 2 ^ 64) with ((2 ^ 44 + q * 2 ^ 61) * 8) by lia. rewrite Z.div_mul by lia.
replace (SOFF + (2 ^ 44 + q * 2 ^ 61)) with ((268431360 + (2 ^ 41 + q * 2 ^ 58)) * 8) by (cbn; lia).
apply Z_mod_mult.
Qed.

(* ---- H1 on the band ---- *)
Lemma H1_band : forall z, in_band_rw z ->
AD2i_w.H1 sp rdraw inp ch E model (Z_to_bv 64 z)
= negb (in_allow TFIB E ch z || sliverb sp (Z_to_bv 64 z))%bool.
Proof.
intros z Hz. pose proof usp_range as [UR _].
assert (RG : 0 <= z < 2 ^ 64) by (unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Hz; lia).
assert (UZ : bv_unsigned (Z_to_bv 64 z) = z) by (apply u64_lit; lia).
destruct (band_facts (Z_to_bv 64 z) ltac:(rewrite UZ; exact Hz)) as (Hna & Hlz & Hmp).
rewrite UZ in Hna, Hmp.
assert (HA : argH E (Z_to_bv 64 z) = false).
{ destruct (argH E (Z_to_bv 64 z)) eqn:Eh; [exfalso|reflexivity].
  assert (HT : YA02_w.TOP sp <= bv_unsigned (Z_to_bv 64 z)).
  { (* as BudgetWit/AW/AD1g_w.v's ARGH: [argH0_high] also abstracts the entry pc, which its statement does not read *)
    unshelve eapply (YA02_w.argH0_high sp rdraw argv envp
      (in_image_fs inp) (in_stdin inp) uid (in_gid inp) hw (in_groups inp) (in_net inp)
      (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp)
      (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)); try exact Eh; try exact Hva; try exact Hsp; try exact 0%N. }
  rewrite UZ in HT. unfold YA02_w.TOP in HT.
  unfold in_band_rw, kLowShadowEnd, kHighShadowEnd in Hz. lia. }
assert (HH : in_hull TFIB z = false).
{ unfold in_hull. cbn [img_lo img_hi TFIB]. apply andb_false_iff. right. apply Z.ltb_ge.
  unfold in_band_rw, kLowShadowBeg, kHighShadowBeg in Hz. lia. }
assert (HT : (YA02_w.TOP sp <=? z) = false).
{ apply Z.leb_gt. unfold YA02_w.TOP. unfold in_band_rw, kLowShadowEnd, kHighShadowEnd in Hz. lia. }
unfold AD2i_w.H1, hid, vis. rewrite UZ, HA, HH, HT, Hna, Hlz, Hmp.
cbn [orb andb negb]. destruct (in_allow TFIB E ch z), (sliverb sp (Z_to_bv 64 z)); reflexivity.
Qed.

Theorem H1_H8 : forall a : Z, in_band_rw a ->
AD2i_w.H1 sp rdraw inp ch E model (Z_to_bv 64 a)
= AD2i_w.H1 sp rdraw inp ch E model (Z_to_bv 64 (a - a mod 8)).
Proof.
intros a Ha. pose proof usp_range as [UR _].
assert (RG : 0 <= a < 2 ^ 64) by (unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha; lia).
pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hm. pose proof (Z.div_mod a 8 ltac:(lia)) as Hd.
assert (Ha8 : in_band_rw (a - a mod 8)).
{ unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha |- *. lia. }
assert (RG8 : 0 <= a - a mod 8 < 2 ^ 64) by lia.
assert (UZ : bv_unsigned (Z_to_bv 64 a) = a) by (apply u64_lit; lia).
assert (UZ8 : bv_unsigned (Z_to_bv 64 (a - a mod 8)) = a - a mod 8) by (apply u64_lit; lia).
rewrite (H1_band a Ha), (H1_band _ Ha8). f_equal.
rewrite !in_allow_Qc.
(* the sliver, as a range *)
assert (SLV : forall z, 0 <= z < 2 ^ 64 -> sliverb sp (Z_to_bv 64 z) = ((S0 <=? z) && (z <? SL))%bool).
{ intros z Hzr. unfold sliverb. rewrite (u64_lit z) by lia. cbn [shadow_off TFIB]. reflexivity. }
rewrite (SLV a ltac:(lia)), (SLV (a - a mod 8) ltac:(lia)).
(* STK_P's own contribution, joined with the sliver *)
assert (STK : forall z, in_band_rw z -> 0 <= z < 2 ^ 64 ->
  (Qc AD1g_w.STK_P z || ((S0 <=? z) && (z <? SL)))%bool = ((S0 <=? z) && (z <? SHE))%bool).
{ intros z Hzb Hzr. pose proof stk_app_above as AB. pose proof S0_le_SL as O1. pose proof SL_le_SHE as O2.
  assert (NV : ((u (fst AD1g_w.STK_P) <=? z) && (z <? u (fst AD1g_w.STK_P) + u (snd AD1g_w.STK_P)))%bool = false).
  { apply andb_false_iff. left. apply Z.leb_gt.
    unfold in_band_rw, kLowShadowEnd, kHighShadowEnd in Hzb. unfold kHighShadowEnd in AB. lia. }
  unfold Qc. rewrite NV. cbn [orb]. rewrite uSTK_lo in O2 |- *.
  apply range_join; [exact O1 | exact O2]. }
apply (existsb_one_out _ AD1g_w.STK_P (a_vis ch) (fun p => Qc p a) (fun p => Qc p (a - a mod 8))).
- exact stk_in.
- intros y Hy Hfy. destruct (avis8_entry y Hy) as [->|[P1 P2]]; [left; reflexivity|].
  right. rewrite <- (Qc_const y a ltac:(lia) P1 P2). exact Hfy.
- intros y Hy Hgy. destruct (avis8_entry y Hy) as [->|[P1 P2]]; [left; reflexivity|].
  right. rewrite (Qc_const y a ltac:(lia) P1 P2). exact Hgy.
- rewrite (STK a Ha ltac:(lia)), (STK _ Ha8 ltac:(lia)).
  apply range_const; [exact S0_mod8 | exact SHE_mod8 | lia].
Qed.
End g.
End f.

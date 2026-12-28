(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Theorem Labs, 2026-10: the ARx-GENERIC twin of lib/A/W_sites.v (a Theorem Labs lane's step 1 of route (b), 2026-10-29),
   from W6's statements as they stand. W_sites.v is NOT edited: this file sits beside it,
   and every walk that cites W_sites.v builds unchanged.
   - Each AR-stated definition or lemma NAME of W_sites.v (Sections c and d) has its twin NAME_x here, stated over a
     Section relation `ARx : alayout -> astate -> list Z -> world SEGS -> (word -> option byte) -> Model -> Prop`.
     A site contract is W_sites.v's text with ecall_pre -> FCiface.ecall_pre_x, AR -> ARx, and the ghost set Hp
     inserted right after S in the binder list and in every ARx / ecall_pre_x application (the convention of
     YG0d2cf.v and FCiface.v): a runtime entry leaves Hp unchanged. The liftings (Section d) are over
     W_journal_x.ajournal_gx_x (Hp after S, Hpc after Sc) with its placement parameter PST and the laws
     `LAWS : AR_laws_x SEGS B ARx hl`; their proofs are W_sites.v's with cgif's al_* -> AR_laws_x's alx_*,
     YCbq.v's ajournal_after_write -> YCbqG.v's ajournal_x_after_write, and W_journal.v's ajournal_rebase /
     ajournal_gx_pack -> W_journal_x.v's _x ones.
   - aentry_post_x and art_post_x name no B (their only allocator fact is ARx), so they take ARx alone:
     `aentry_post B stk ..` is twinned by `aentry_post_x ARx stk ly S Hp ..`; every other twin takes `B ARx`.
   - The AR-free names of W_sites.v are CITED from W_sites.v, not copied: ascratch_ok, ain_ok, achecked, astrn_agree,
     ascratch_stk, aread_ok, awrite_ok, atail_vis, abytes_at, astr_at, aguard_ok, aerrno_cell, rt_rom_view,
     apf_arg_ok, apf_args_ok, FR_GOT_GUARD, FR_GUARD, PF_GLOBALS_TOP, rt_rom_view_of_rom_view, aview_wrap64, and the
     printf model (Prog/printf_facts_c.v).
   - Two generic twins that W_sites.v's proofs need from other owners' files, and that no file in the tree states,
     are proved here: ecall_pre_at_x (YCbq.v:1914 ecall_pre_at, over YCbqG.ajournal_x) and abcmp_realizes_x
     (YG0d.v:365 abcmp_realizes over ecall_pre_x; YG0d2cf.v:83's text at a generic ARx).
   - astrlen_realizes is W_contract.v's (:197), and its twin belongs to W_contract_x.v, not yet in the tree. So
     aj_strlen_gx_at_x takes the generic text itself as its premise: W_contract.v:224-243 with the substitution above.
     A walk passes W_contract_x's astrlen_realizes_x B ARx pc there when its text is that one.
   - The BRIDGES (Section br) instantiate ARx at W_journal_x.ARi (cgif's AR, Hp ignored) and PST := []. Each generic
     definition is shown equivalent to W_sites.v's one there, and each generic lemma gives W_sites.v's statement there
     (given LX : AR_laws_x SEGS B ARi 0, which YCbqG.v:1677 AR_laws_x_of_AR builds).
   - The ARi0 BRIDGES (Section br0; abcmp's and aintrin's in Section brj, at any segs), for a Theorem Labs lane's HP0 ruling:
     NAME_x_of_AR0 : NAME B .. -> NAME_x B (W_journal_x.ARi0 SEGS B) .. for every site contract, the one direction a
     walk re-derived at ARx := ARi0 needs for its callees; aentry_post_x_of_AR0 / art_post_x_of_AR0 (at Hp = []) and
     ecall_pre_stk_x_of_AR0 / ecall_pre_stk_x_ARi0_to_AR are their helpers.
   No statement difference is forced by ARx: no premise or conclusion is added or dropped, only Hp threaded. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YCbn YP0b YP0a.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK04 YA0i YA0n YA0o YCbm YA0q.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YG00 YG0a YG01 YG0f YG0n YG0d YCbq.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YCbqG FCiface.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YCe5x.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.A Require Import
W_syms W_listing W_kit W_journal W_contract W_sites W_journal_x.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Prog Require printf_facts_c.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Rt Require Import ConstsViewDef MemchrDef.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YA0nH.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope bv_scope.
Open Scope Z_scope.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Context {SK : YI16.sink_head}.

(* ---- The two generic twins of other owners' text that W_sites.v's proofs use, at any segs. ---- *)
Section j.
Variable segs : list Segment.
Variable B : asyms.
Variable PST : list (Z * Z).
Variable ARx : alayout -> astate -> list Z -> world segs -> (word -> option byte) -> Model -> Prop.
(* YCbq.v:1914 ecall_pre_at: a call from inside a journal meets ecall_pre_x at the journal's current state. *)
Lemma ecall_pre_at_x : forall STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k regsc (o : Z),
ajournal_x segs B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k ->
spZ regsc = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
YK0s.ret_ok (getr regsc 1) -> getr regsc 3 = w64 (as_gp B) -> getr regsc 4 = w64 (as_tp B) ->
ecall_pre_x segs B ARx lyc Sc Hpc W regsc memc mdc.
Proof.
intros STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k regsc o HJ Hsp Hal Hneg Hbud Hra Hgp Htp.
pose proof HJ as (HAR & Hly & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpres & (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop) & _ & HQT).
pose proof Hly as (_ & _ & _ & _ & _ & _ & _ & _ & Etop & Eslo & Eshi & _).
assert (ESTACK = 4096) as Hes by reflexivity. assert (ASTACK = 16384) as Has by reflexivity.
split; [exact HAR|]. split; [exact Hra|]. split; [rewrite Hsp, Z.add_mod, Hal16, Hal by zlia; reflexivity|].
split; [rewrite Eslo, Hsp; zlia|]. split; [rewrite Eshi, Hsp; zlia|].
split; [intros a Ha; apply Hpres; rewrite Hsp in Ha; zlia|]. split; [exact Hgp | exact Htp].
Qed.
(* route R: ecall_pre_at_x at a journal over R *)
Lemma ecall_pre_at_xR {R : world segs -> world segs -> Prop} : forall STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k regsc (o : Z),
ajournal_xR segs B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k ->
spZ regsc = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
YK0s.ret_ok (getr regsc 1) -> getr regsc 3 = w64 (as_gp B) -> getr regsc 4 = w64 (as_tp B) ->
ecall_pre_x segs B ARx lyc Sc Hpc W regsc memc mdc.
Proof.
intros STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memc mdc k regsc o HJ Hsp Hal Hneg Hbud Hra Hgp Htp.
pose proof HJ as (HAR & Hly & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpres & (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop) & _ & HQT).
pose proof Hly as (_ & _ & _ & _ & _ & _ & _ & _ & Etop & Eslo & Eshi & _).
assert (ESTACK = 4096) as Hes by reflexivity. assert (ASTACK = 16384) as Has by reflexivity.
split; [exact HAR|]. split; [exact Hra|]. split; [rewrite Hsp, Z.add_mod, Hal16, Hal by zlia; reflexivity|].
split; [rewrite Eslo, Hsp; zlia|]. split; [rewrite Eshi, Hsp; zlia|].
split; [intros a Ha; apply Hpres; rewrite Hsp in Ha; zlia|]. split; [exact Hgp | exact Htp].
Qed.
(* YG0d.v:365 abcmp_realizes *)
Definition abcmp_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md x y n,
ecall_pre_x segs B ARx ly S Hp W regs mem md ->
ly_stk_lo ly + 2 * ESTACK <= spZ regs -> (forall a, spZ regs - 2 * ESTACK <= a < spZ regs -> apresent (w_H W) mem a) ->
getr regs 10 = w64 x -> getr regs 11 = w64 y -> getr regs 12 = w64 n -> 0 <= n < 2 ^ 32 ->
0 <= x -> x + n <= 2 ^ 63 -> 0 <= y -> y + n <= 2 ^ 63 ->
src_ok segs W regs mem x n -> src_ok segs W regs mem y n ->
(forall a, x <= a < x + n -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs)) ->
(forall a, y <= a < y + n -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs)) ->
amem_range x n -> amem_range y n ->
range_addressable (aview segs (w_H W) mem) SHADOW_OFF x n -> (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) x n) ->
range_addressable (aview segs (w_H W) mem) SHADOW_OFF y n -> (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) y n) ->
SRr segs W (cfg_at segs pc regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md' (v : word),
c' = cfg_at segs (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
getr regs' 10 = v /\
(v = w64 0 <-> forall i, 0 <= i < n -> aview segs (w_H W) mem (x + i) = aview segs (w_H W) mem (y + i)) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs) -> aview segs (w_H W) mem' a = aview segs (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a)).
(* YG0d.v:330 aintrin_realizes (the memcpy / memset site contract): the original's text with ecall_pre ->
   FCiface.ecall_pre_x, AR -> ARx, Hp after S; the post's ARx at the pre's Hp (a runtime entry keeps Hp). Moved here
   from W_drain_cx_x.v (DrainCxX's text, unchanged) so every walk with a memcpy / memset site cites it from the sites'
   file (W2's request). *)
Definition aintrin_realizes_x (op : memop) (pc : Z) : Prop :=
forall ly S Hp W regs mem md d x n,
ecall_pre_x segs B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 d -> getr regs 11 = w64 x -> getr regs 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
dest_ok segs B ly S W regs mem d n -> amem_range d n ->
(* QMm W1 (a Theorem Labs lane 2026-10-31 02:05Z): the destination holds no kept byte (YCbqG.kept_x), so the relation's
   arodata_ok_cf survives the write *)
(forall a, d <= a < d + n -> ~ kept_x segs B a) ->
range_addressable (aview segs (w_H W) mem) SHADOW_OFF d n -> (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) d n) ->
(match op with
| OCpy => 0 <= x /\ x + n <= 2 ^ 63 /\ src_ok segs W regs mem x n /\ (d + n <= x \/ x + n <= d) /\ amem_range x n /\
range_addressable (aview segs (w_H W) mem) SHADOW_OFF x n /\ (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) x n)
| OSet => True end) ->
SRr segs W (cfg_at segs pc regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at segs (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
getr regs' 10 = w64 d /\
(forall i, 0 <= i < n -> aview segs (w_H W) mem' (d + i) =
match op with OCpy => aview segs (w_H W) mem (x + i) | OSet => Some (x mod 256) end) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + n) -> ~ (spZ regs - ESTACK <= a < spZ regs) -> aview segs (w_H W) mem' a = aview segs (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a)).
(* route R: aintrin_realizes_x with SRrG segs R for SRr segs, its post unchanged (it keeps W' = W); at R := wle it
   is the strict rule (aintrin_realizes_x_wle), and a strict rule gives the R rule (aintrin_realizes_xR_of_x). *)
Definition aintrin_realizes_xR (R : world segs -> world segs -> Prop) (op : memop) (pc : Z) : Prop :=
forall ly S Hp W regs mem md d x n,
ecall_pre_x segs B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 d -> getr regs 11 = w64 x -> getr regs 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
dest_ok segs B ly S W regs mem d n -> amem_range d n ->
(forall a, d <= a < d + n -> ~ kept_x segs B a) ->
range_addressable (aview segs (w_H W) mem) SHADOW_OFF d n -> (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) d n) ->
(match op with
| OCpy => 0 <= x /\ x + n <= 2 ^ 63 /\ src_ok segs W regs mem x n /\ (d + n <= x \/ x + n <= d) /\ amem_range x n /\
range_addressable (aview segs (w_H W) mem) SHADOW_OFF x n /\ (0 < n -> shadow_hull_vis (aview segs (w_H W) mem) x n)
| OSet => True end) ->
SRrG segs R W (cfg_at segs pc regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at segs (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
getr regs' 10 = w64 d /\
(forall i, 0 <= i < n -> aview segs (w_H W) mem' (d + i) =
match op with OCpy => aview segs (w_H W) mem (x + i) | OSet => Some (x mod 256) end) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + n) -> ~ (spZ regs - ESTACK <= a < spZ regs) -> aview segs (w_H W) mem' a = aview segs (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a)).
Lemma aintrin_realizes_x_wle : forall op pc, aintrin_realizes_x op pc = aintrin_realizes_xR (@wle segs) op pc.
Proof. reflexivity. Qed.
Lemma aintrin_realizes_xR_of_x {R : world segs -> world segs -> Prop} (WLE_R : forall W W', @wle segs W W' -> R W W') :
  forall op pc, aintrin_realizes_x op pc -> aintrin_realizes_xR R op pc.
Proof.
  intros op pc H ly S Hp W regs mem md d x n. intros.
  apply (SRr_SRrG segs R WLE_R). apply H; assumption.
Qed.
(* Rt/MemchrDef.v:40 amemchr_realizesM, over ARx: the original's text with ecall_pre -> FCiface.ecall_pre_x, AR -> ARx and
   Hp after S.  Moved here from W_drain_cx_x.v Section r, text unchanged (a Theorem Labs lane, 2026-10-30: the B kit generator
   twins only the kit sources, so the B kit carries it once it lives in one). *)
Definition amemchr_realizesM_x (lo hi pc : Z) : Prop :=
forall ly S Hp W regs mem md x c n,
ecall_pre_x segs B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 x -> getr regs 11 = w64 c -> getr regs 12 = w64 n ->
0 <= c < 256 -> 0 <= n < 2 ^ 32 -> 0 < x -> x + n <= 2 ^ 63 ->
src_ok segs W regs mem x n -> amem_range x n ->
range_addressable (aview segs (w_H W) mem) SHADOW_OFF x n ->
(0 < n -> shadow_hull_vis (aview segs (w_H W) mem) x n) ->
consts_view segs lo hi W mem ->
SRr segs W (cfg_at segs pc regs mem md)
(fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at segs (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
(exists k, first_byte segs W mem x n c k /\ getr regs' 10 = (if k <? n then w64 (x + k) else w64 0)) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - ESTACK <= a < spZ regs) -> aview segs (w_H W) mem' a = aview segs (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a)).
End j.
(* aintrin_realizes_x's bridge, at any segs. QMm W1 (2026-10-31): the x form now takes one premise the cgif form does
   not, that the destination holds no kept byte, so the two are no longer equivalent and this is the direction that
   has users: an AR walk re-derived from its generic twin instantiates ARx := ARi0 (a Theorem Labs lane's HP0 ruling). The
   x -> cgif direction had no user on either image and is gone, as image B dropped YE2y.aintrin_realizes_of_x. *)
Section brj.
Variable segs : list Segment.
Variable B : asyms.
Lemma aintrin_realizes_x_AR : forall op pc,
aintrin_realizes segs B op pc -> aintrin_realizes_x segs B (W_journal_x.ARi segs B) op pc.
Proof.
intros op pc H ly S Hp W regs mem md d x n Hpre H10 H11 H12 Hn Hd0 Hdn Hdo Har _ Hra Hsh Hop.
exact (H ly S W regs mem md d x n Hpre H10 H11 H12 Hn Hd0 Hdn Hdo Har Hra Hsh Hop).
Qed.
Lemma aintrin_realizes_x_of_AR0 : forall op pc,
aintrin_realizes segs B op pc -> aintrin_realizes_x segs B (W_journal_x.ARi0 segs B) op pc.
Proof.
intros op pc H ly S Hp W regs mem md d x n ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply H; [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ (EW & regs' & mem' & md' & Hc & HAR' & HR). split; [exact EW|].
exists regs', mem', md'. split; [exact Hc|]. split; [exact (conj HAR' HP) | exact HR].
Qed.
(* abcmp_realizes_x at ARi0 from cgif's contract (HP0 ruling), as aintrin_realizes_x_of_AR0 *)
Lemma abcmp_realizes_x_of_AR0 : forall pc,
abcmp_realizes segs B pc -> abcmp_realizes_x segs B (W_journal_x.ARi0 segs B) pc.
Proof.
intros pc H ly S Hp W regs mem md x y n ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md x y n); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ (EW & regs' & mem' & md' & v & Hc & HAR' & HR). split; [exact EW|].
exists regs', mem', md', v. split; [exact Hc|]. split; [exact (conj HAR' HP) | exact HR].
Qed.
(* amemchr_realizesM_x's bridges (moved here from W_drain_cx_x.v Section brr, proofs unchanged) *)
Lemma amemchr_realizesM_x_AR : forall lo hi pc,
amemchr_realizesM_x segs B (ARi segs B) lo hi pc <-> amemchr_realizesM segs B lo hi pc.
Proof. intros lo hi pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
(* amemchr_realizesM_x at ARi0 from the AR contract (HP0 ruling), as aintrin_realizes_x_of_AR0
   (W1Verify's request; next_line's re-derivation needs it). *)
Lemma amemchr_realizesM_x_of_AR0 : forall lo hi pc,
amemchr_realizesM segs B lo hi pc -> amemchr_realizesM_x segs B (W_journal_x.ARi0 segs B) lo hi pc.
Proof.
intros lo hi pc H ly S Hp W regs mem md x c n ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply H; [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ (EW & regs' & mem' & md' & Hc & HAR' & HR). split; [exact EW|].
exists regs', mem', md'. split; [exact Hc|]. split; [exact (conj HAR' HP) | exact HR].
Qed.
End brj.

Section b.
Context {PI : PAImg fr_prog_listing}.
#[local] Abbreviation SEGS := (@pa_segs _ fr_prog_listing PI).
Section c.
Variable B : asyms.
Variable ARx : alayout -> astate -> list Z -> world SEGS -> (word -> option byte) -> Model -> Prop.

(* W_sites.v:63 aentry_post: ARx at the same ly S Hp. *)
Definition aentry_post_x (stk : Z) ly S (Hp : list Z) (W : world SEGS) (regs : bvmap 5 word) (mem : word -> option byte)
(md : Model) (Wr : Z -> Prop) (Pr : bvmap 5 word -> (word -> option byte) -> Prop) : world SEGS -> config -> Prop :=
fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at SEGS (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
Pr regs' mem' /\
(forall a, 0 <= a < 2 ^ 64 -> ~ Wr a -> ~ (spZ regs - stk <= a < spZ regs) ->
 aview SEGS (w_H W) mem' a = aview SEGS (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a).

(* W_sites.v:90 alock_realizes *)
Definition alock_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md A tb,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 A -> 0 < A -> A mod 4 = 0 -> A + 12 <= 2 ^ 63 ->
aview SEGS (w_H W) mem A = Some tb -> tb mod 16 = 0 ->
val_mem SEGS (mrestrict (w_H W) mem) (A + 4) 4 0 ->
ain_ok ESTACK W regs mem A 8 ->
dest_ok SEGS B ly S W regs mem (A + 4) 4 ->
(* QMm W1: the written lock word holds no kept byte *)
(forall a, A + 4 <= a < A + 8 -> ~ kept_x SEGS B a) ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x ESTACK ly S Hp W regs mem md (fun a => A + 4 <= a < A + 8)
 (fun _ mem' => val_mem SEGS (mrestrict (w_H W) mem') (A + 4) 4 16)).

(* W_sites.v:105 aunlock_realizes *)
Definition aunlock_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md A,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 A -> 0 < A -> A mod 4 = 0 -> A + 12 <= 2 ^ 63 ->
val_mem SEGS (mrestrict (w_H W) mem) A 4 0 ->
val_mem SEGS (mrestrict (w_H W) mem) (A + 4) 4 16 ->
val_mem SEGS (mrestrict (w_H W) mem) (A + 8) 4 0 ->
ain_ok ESTACK W regs mem A 12 ->
dest_ok SEGS B ly S W regs mem (A + 4) 4 ->
(forall a, A + 4 <= a < A + 8 -> ~ kept_x SEGS B a) ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x ESTACK ly S Hp W regs mem md (fun a => A + 4 <= a < A + 8)
 (fun regs' mem' => getr regs' 10 = w64 0 /\ val_mem SEGS (mrestrict (w_H W) mem') (A + 4) 4 0)).

(* W_sites.v:121 aerrno_realizes *)
Definition aerrno_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x ESTACK ly S Hp W regs mem md (fun _ => False)
 (fun regs' _ => getr regs' 10 = w64 (as_tp B - 164))).

(* W_sites.v:135 astrncmp_realizes *)
Definition astrncmp_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md x y n kx ky,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md -> ascratch_ok (2 * ESTACK) ly W regs mem ->
getr regs 10 = w64 x -> getr regs 11 = w64 y -> getr regs 12 = w64 n ->
0 <= n < 2 ^ 63 -> n <= 2 ^ 40 -> 0 < x -> 0 < y ->
first_byte SEGS W mem x n 0 kx -> first_byte SEGS W mem y n 0 ky ->
x + Z.min n (kx + 1) <= 2 ^ 63 -> y + Z.min n (ky + 1) <= 2 ^ 63 ->
ain_ok (2 * ESTACK) W regs mem x (Z.min n (kx + 1)) -> ain_ok (2 * ESTACK) W regs mem y (Z.min n (ky + 1)) ->
achecked W mem x (Z.min n (kx + 1)) -> achecked W mem y (Z.min n (ky + 1)) -> rom_view SEGS W mem ->
amem_range x 8 /\ amem_range y 8 ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x (2 * ESTACK) ly S Hp W regs mem md (fun _ => False)
 (fun regs' _ => getr regs' 10 = w64 0 <-> astrn_agree W mem x y n)).

(* W_sites.v:152 astrcmp_realizes *)
Definition astrcmp_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md x y kx ky,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md -> ascratch_ok (2 * ESTACK) ly W regs mem ->
getr regs 10 = w64 x -> getr regs 11 = w64 y ->
0 < x -> 0 < y -> 0 <= kx -> 0 <= ky -> x + kx + 1 <= 2 ^ 63 -> y + ky + 1 <= 2 ^ 63 -> kx + 1 <= 2 ^ 40 ->
first_byte SEGS W mem x (kx + 1) 0 kx -> first_byte SEGS W mem y (ky + 1) 0 ky ->
ain_ok (2 * ESTACK) W regs mem x (kx + 1) -> ain_ok (2 * ESTACK) W regs mem y (ky + 1) ->
achecked W mem x (kx + 1) -> achecked W mem y (ky + 1) -> rom_view SEGS W mem ->
amem_range x 8 /\ amem_range y 8 ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x (2 * ESTACK) ly S Hp W regs mem md (fun _ => False)
 (fun regs' _ => getr regs' 10 = w64 0 <->
  kx = ky /\ forall i, 0 <= i < kx -> aview SEGS (w_H W) mem (x + i) = aview SEGS (w_H W) mem (y + i))).

(* W_sites.v:169 astrrchr_realizes *)
Definition astrrchr_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md x c k,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md -> ascratch_ok (2 * ESTACK) ly W regs mem ->
getr regs 10 = w64 x -> getr regs 11 = w64 c -> 0 <= c < 256 ->
0 < x -> 0 <= k -> x + k + 1 <= 2 ^ 63 -> k < 2 ^ 40 ->
first_byte SEGS W mem x (k + 1) 0 k ->
ain_ok (2 * ESTACK) W regs mem x (k + 1) ->
(forall a, x + k < a < x + k - (x + k) mod 8 + 8 -> aview SEGS (w_H W) mem a <> None) -> rom_view SEGS W mem ->
achecked W mem x (k + 1) -> amem_range x 8 ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x (2 * ESTACK) ly S Hp W regs mem md (fun _ => False)
 (fun regs' _ =>
  ((forall i, 0 <= i <= k -> aview SEGS (w_H W) mem (x + i) <> Some c) /\ getr regs' 10 = w64 0) \/
  (exists i, 0 <= i <= k /\ aview SEGS (w_H W) mem (x + i) = Some c /\
   (forall j, i < j <= k -> aview SEGS (w_H W) mem (x + j) <> Some c) /\ getr regs' 10 = w64 (x + i)))).

(* W_sites.v:190 amemmove_realizes *)
Definition amemmove_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md d x n,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 d -> getr regs 11 = w64 x -> getr regs 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
dest_ok SEGS B ly S W regs mem d n -> amem_range d n ->
range_addressable (aview SEGS (w_H W) mem) SHADOW_OFF d n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) mem) d n) ->
0 <= x -> x + n <= 2 ^ 63 -> src_ok SEGS W regs mem x n -> amem_range x n ->
range_addressable (aview SEGS (w_H W) mem) SHADOW_OFF x n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) mem) x n) ->
rom_view SEGS W mem -> (0 < n -> amem_range d 8 /\ amem_range x 8) ->
(forall a, d <= a < d + n -> ~ in_img SEGS a) ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x ESTACK ly S Hp W regs mem md (fun a => d <= a < d + n)
 (fun regs' mem' => getr regs' 10 = w64 d /\
  forall i, 0 <= i < n -> aview SEGS (w_H W) mem' (d + i) = aview SEGS (w_H W) mem (x + i))).

(* W_sites.v:209 amemcpy_same_realizes *)
Definition amemcpy_same_realizes_x (pc : Z) : Prop :=
forall ly S Hp W regs mem md d n,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
getr regs 10 = w64 d -> getr regs 11 = w64 d -> getr regs 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
dest_ok SEGS B ly S W regs mem d n -> src_ok SEGS W regs mem d n -> achecked W mem d n -> rom_view SEGS W mem ->
(0 < n -> amem_range d 8) -> (forall a, d <= a < d + n -> ~ in_img SEGS a) ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(aentry_post_x ESTACK ly S Hp W regs mem md (fun _ => False) (fun regs' _ => getr regs' 10 = w64 d)).

(* W_sites.v:236 ecall_pre_stk *)
Definition ecall_pre_stk_x (stk : Z) (ly : alayout) (S : astate) (Hp : list Z) (W : world SEGS) (regs : bvmap 5 word)
(mem : word -> option byte) (md : Model) : Prop :=
ecall_pre_x SEGS B ARx ly S Hp W regs mem md /\
ly_stk_lo ly + stk <= spZ regs /\
(forall a, ascratch_stk stk regs a -> apresent (w_H W) mem a).
(* W_sites.v:261 art_post: ARx at the same ly S Hp. *)
Definition art_post_x (stk : Z) (ly : alayout) (S : astate) (Hp : list Z) (W : world SEGS) (regs : bvmap 5 word)
(mem : word -> option byte) (md : Model) (E : Z -> Prop)
(Q : bvmap 5 word -> (word -> option byte) -> Prop) : world SEGS -> config -> Prop :=
fun W' c' => W' = W /\ exists regs' mem' md',
c' = cfg_at SEGS (raZ regs) regs' mem' md' /\
ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
Q regs' mem' /\
(forall a, 0 <= a < 2 ^ 64 -> ~ ascratch_stk stk regs a -> ~ E a ->
aview SEGS (w_H W) mem' a = aview SEGS (w_H W) mem a) /\
(forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a) /\
(forall a, ascratch_stk stk regs a -> apresent (w_H W) mem' a).
(* W_sites.v:306 asnprintf_realizes *)
Definition asnprintf_realizes_x (pc gotw guard : Z) : Prop :=
forall ly S Hp W regs mem md d n f fmt ps args T,
aguard_ok W mem gotw guard ->
ecall_pre_stk_x (3 * ESTACK) ly S Hp W regs mem md ->
getr regs 10 = w64 d -> getr regs 11 = w64 n -> getr regs 12 = w64 f ->
1 <= n < 2 ^ 31 -> 0 < d -> 0 < f ->
astr_at W mem f (printf_facts_c.pf_bytes fmt) ->
printf_facts_c.pf_parse fmt = Some ps ->
(* the four narrowing premises (W_sites.v asnprintf_realizes, a Theorem Labs lane's ruling, a working note, not in this delivery, section 7.5), mirrored:
   the text of a working branch lib/A/RT_pf_snp_srr.v asnprintf_realizes_xn *)
ps = [printf_facts_c.Ps; printf_facts_c.PLit 32; printf_facts_c.Pd; printf_facts_c.PLit 32] ->
65536 <= f -> f + Z.of_nat (length fmt) + 1 <= FR_GOT_GUARD ->
(forall s, hd_error args = Some (printf_facts_c.APtr s) ->
  65536 <= bv_unsigned (getr regs 13) /\ bv_unsigned (getr regs 13) + Z.of_nat (length s) + 1 + 8 <= FR_GOT_GUARD) ->
PF_GLOBALS_TOP <= d ->
printf_facts_c.pf_text ps args = Some T ->
Z.of_nat (length T) < 2 ^ 31 - 1 ->
aread_ok (3 * ESTACK) W regs mem f (Z.of_nat (length fmt) + 1) ->
atail_vis W mem (f + Z.of_nat (length fmt)) ->
apf_args_ok (3 * ESTACK) W regs mem d n
[getr regs 13; getr regs 14; getr regs 15; getr regs 16; getr regs 17] args ->
awrite_ok B (3 * ESTACK) ly S W regs mem d n ->
(* seven bytes past the buffer in application memory (W6, W_sites.v:316-320, mirrored) *)
amem_range d (n + 7) ->
rt_rom_view B W mem ->
SRr SEGS W (cfg_at SEGS pc regs mem md)
(art_post_x (3 * ESTACK) ly S Hp W regs mem md (fun a => d <= a < d + n)
(fun regs' mem' => getr regs' 10 = w64 (Z.of_nat (length T)) /\
abytes_at W mem' d (printf_facts_c.pf_bytes (firstn (Z.to_nat (n - 1)) T ++ [0])))).
(* W_sites.v:353 aentry_post_of_art_post *)
Lemma aentry_post_of_art_post_x : forall stk ly S Hp W regs mem md E Q W' c',
art_post_x stk ly S Hp W regs mem md E Q W' c' -> aentry_post_x stk ly S Hp W regs mem md E Q W' c'.
Proof.
intros stk ly S Hp W regs mem md E Q W' c' (-> & regs' & mem' & md' & Hc & HAR & HP & Hs & HQ & Hfr & Hpr & _).
split; [reflexivity|]. exists regs', mem', md'. split; [exact Hc|]. split; [exact HAR|]. split; [exact HP|].
split; [exact Hs|]. split; [exact HQ|]. split; [|exact Hpr].
intros a Ha HE Hs2. exact (Hfr a Ha Hs2 HE).
Qed.
(* W_sites.v:361 ecall_pre_stk_of *)
Lemma ecall_pre_stk_of_x : forall stk ly S Hp W regs mem md,
ecall_pre_x SEGS B ARx ly S Hp W regs mem md -> ascratch_ok stk ly W regs mem -> ecall_pre_stk_x stk ly S Hp W regs mem md.
Proof. intros stk ly S Hp W regs mem md H1 [H2 H3]. split; [exact H1|]. split; [exact H2 | exact H3]. Qed.
End c.

(* ---- W_sites.v Section d: the journal lifting of every entry, over W_journal_x.ajournal_gx_x. ---- *)
Section d.
Variable B : asyms.
Variable PST : list (Z * Z).
Variable ARx : alayout -> astate -> list Z -> world SEGS -> (word -> option byte) -> Model -> Prop.
Context {hl : Z}.
Hypothesis LAWS : AR_laws_x SEGS B ARx hl.
(* W_sites.v:390 aj_gx_entry_at *)
Lemma aj_gx_entry_at_x : forall G XO OUT (stk pc : Z) (Wr : Z -> Prop) (Pr : bvmap 5 word -> (word -> option byte) -> Prop)
  W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK <= stk -> stk - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, Wr a \/ ~ Wr a) ->
(forall a, Wr a -> inG G a -> aview SEGS (w_H W) memT a <> None) ->
(forall a, Wr a -> ~ inG G a ->
 awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 <= a < sp0 + XO)) ->
(ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc -> ascratch_ok stk lyc W regsT memT ->
 SRr SEGS W (cfg_at SEGS pc regsT memT mdc) (aentry_post_x ARx stk lyc Sc Hpc W regsT memT mdc Wr Pr)) ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ Pr regs2 mem2 /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ Wr a -> ~ (sp0 + o - stk <= a < sp0 + o) ->
  aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros G XO OUT stk pc Wr Pr W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw
HG HX16 HJ Hsp Hal Hneg Hstk Hbud Hgp Htp Hra Hraw HWd HWg HWa AM.
pose proof pa_segs_low as Hsegs.
destruct HJ as (HSTK & HXO & (memS & HJi & Hag) & Hout).
pose proof HJi as (HAR & Hly & _ & _ & _ & Hfrs & Hnev & _ & _ & _ & _ & _ & _ & Hpres & (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop) & _ & HQT).
pose proof Hly as (_ & _ & _ & _ & _ & _ & _ & _ & Etop & Eslo & Eshi & _).
pose proof asan_consts as (C1 & C2 & C3 & C4 & C5). assert (Hes : ESTACK = 4096) by reflexivity.
assert (HPRE : ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc).
{ eapply (ecall_pre_at_x SEGS B PST ARx (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memT mdc k regsT (o - XO) HJi);
  [lia | rewrite <- Zminus_mod_idemp_r, HX16, Z.sub_0_r; exact Hal | lia | lia | rewrite Hra; exact Hraw | exact Hgp | exact Htp]. }
assert (HSC : ascratch_ok stk lyc W regsT memT).
{ split; [rewrite Eslo, Hsp; lia|]. intros a Ha. apply Hpres. rewrite Hsp in Ha. lia. }
eapply SRr_mono; [exact (AM HPRE HSC)|].
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP2 & Hsame & HPr & Hfr & Hgr).
rewrite Hsp in Hfr.
split; [reflexivity|]. exists regs2, mem2, md2.
split; [unfold cfg_at, raZ; rewrite Hra; unfold w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
(* the memory that is the call's outside G and the caller's on G *)
set (memM := fun x : word => if inGb G (bv_unsigned x) then memT x else mem2 x).
assert (MG : forall x, inGb G (bv_unsigned x) = false -> memM x = mem2 x) by (intros x Hx; unfold memM; rewrite Hx; reflexivity).
assert (MT : forall x, inGb G (bv_unsigned x) = true -> memM x = memT x) by (intros x Hx; unfold memM; rewrite Hx; reflexivity).
assert (GLO : forall a, inG G a -> 0 <= a < kLowMemEnd) by (intros a Ha; exact (inG_low SEGS B Hsegs G a HG Ha)).
assert (GB : forall a, 0 <= a < 2 ^ 64 -> inGb G (bv_unsigned (Z_to_bv 64 a)) = inGb G a)
by (intros a Ha; rewrite unsigned_lit_small by lia; reflexivity).
assert (AVT : forall a, 0 <= a < 2 ^ 64 -> inG G a -> aview SEGS (w_H W) memM a = aview SEGS (w_H W) memT a).
{ intros a Ha HGa. apply aview_eq_of. unfold mrestrict. rewrite MT; [reflexivity|]. rewrite GB by exact Ha. apply inGb_spec. exact HGa. }
assert (AV2 : forall a, 0 <= a < 2 ^ 64 -> ~ inG G a -> aview SEGS (w_H W) memM a = aview SEGS (w_H W) mem2 a).
{ intros a Ha HGa. apply aview_eq_of. unfold mrestrict. rewrite MG; [reflexivity|]. rewrite GB by exact Ha. apply inGb_false. exact HGa. }
(* the scratch lies in the stack, far above every global *)
assert (SCG : forall a, inG G a -> ~ (sp0 + o - stk <= a < sp0 + o)) by (intros a Ha Hs; pose proof (GLO a Ha); unfold kLowMemEnd in *; lia).
assert (HARM : ARx lyc Sc Hpc W memM md2).
{ eapply (alx_frame _ _ _ LAWS lyc Sc Hpc W mem2 md2 memM md2 HAR2); [| | reflexivity | reflexivity | reflexivity | |].
  - intros a Ha Ho. apply AV2; [exact Ha|]. intros HGa. destruct (HG a HGa) as (Hi & Hno & _).
    apply Hno. exact (proj1 (alx_owned_image _ _ _ LAWS _ _ _ _ _ _ a HAR2 Hi) Ho).
  - intros a Hv. rewrite (@aview_wrap64 rc PI) in Hv |- *.
    pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Ra. set (a' := a mod 2 ^ 64) in *.
    destruct (inGb G a') eqn:Hg.
    + apply inGb_spec in Hg. rewrite (AVT a' Ra Hg). destruct (HWd a') as [HW | HW].
      * exact (HWg a' HW Hg).
      * rewrite <- (Hfr a' Ra HW (SCG a' Hg)). exact Hv.
    + rewrite (AV2 a' Ra ltac:(apply inGb_false; exact Hg)). exact Hv.
  - intros a _ Hh. unfold memM. destruct (inGb G (bv_unsigned (w64 a))) eqn:Hg; [|reflexivity].
    exfalso. apply inGb_spec in Hg. pose proof (proj1 (HG _ Hg)) as Hi.
    rewrite (hidden_not_img SEGS W _ Hi) in Hh. discriminate.
  - (* QMm W0': a kept byte is not in G (gx_ok's as_kept clause), so memM is mem2 there *)
    intros a Ha (_ & Hk & _). unfold memM. destruct (inGb G (bv_unsigned (w64 a))) eqn:Hg; [|reflexivity].
    exfalso. apply inGb_spec in Hg. rewrite unsigned_lit_small in Hg by lia.
    exact (proj2 (proj2 (HG a Hg)) Hk). }
(* (i) the writes outside G, by YCbqG.v's ajournal_x_after_write *)
assert (HJM : ajournal_x SEGS B PST ARx (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memM md2 k).
{ eapply (ajournal_x_after_write SEGS B PST ARx LAWS Hsegs (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memT mdc k memM md2
    (fun a => (Wr a /\ ~ inG G a) \/ (sp0 + o - stk <= a < sp0 + o)) Sc Hpc own HJi).
  - intros a Ha Hn. destruct (inGb G a) eqn:Hg.
    + apply inGb_spec in Hg. exact (AVT a Ha Hg).
    + assert (HnG : ~ inG G a) by (apply inGb_false; exact Hg). rewrite (AV2 a Ha HnG).
      apply Hfr; [exact Ha | | intros Hs; apply Hn; right; exact Hs].
      intros HW. apply Hn. left. split; [exact HW | exact HnG].
  - intros a [Hh [b Hb]]. split; [exact Hh|]. unfold memM. destruct (inGb G (bv_unsigned (Z_to_bv 64 a))).
    + exists b. exact Hb.
    + exact (proj2 (Hgr a (conj Hh (ex_intro _ b Hb)))).
  - exact Hsame.
  - intros a [[HW HnG] | Hs]; left.
    + destruct (HWa a HW HnG) as [[Hs | Hrest] _]; [left; lia | right; exact Hrest].
    + left. lia.
  - exact HARM.
  - reflexivity.
  - reflexivity.
  - lia.
  - exact Hfrs.
  - exact HQT. }
(* (ii) the writes to G, by W_journal_x.v's ajournal_rebase_x, and (iii) the repack *)
assert (HJ2 : ajournal_x SEGS B PST ARx (STK + XO) (sp0 + XO) FP ly S Hp W0 (gover G memS mem2) md own lyc Sc Hpc W mem2 md2 k).
{ apply (ajournal_rebase_x SEGS B PST ARx LAWS Hsegs G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem2 HG HJM).
  - intros x Hx. symmetry. exact (MG x Hx).
  - intros x Hx. unfold mrestrict in Hx |- *. destruct (w_H W x) eqn:Hh; [exact Hx|].
    destruct (inGb G (bv_unsigned x)) eqn:Hg; [|rewrite (MG x Hg) in Hx; exact Hx].
    rewrite (MT x Hg) in Hx. destruct (memT x) as [b|] eqn:Eb; [|exfalso; exact (Hx eq_refl)].
    assert (Hpx : apresent (w_H W) memT (bv_unsigned x)) by (split; rewrite Z_to_bv_bv_unsigned; [exact Hh | exists b; exact Eb]).
    destruct (Hgr _ Hpx) as [_ [b2 Hb2]]. rewrite Z_to_bv_bv_unsigned in Hb2. rewrite Hb2. discriminate. }
split.
{ apply (ajournal_gx_pack_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k (gover G memS mem2) HSTK HXO HJ2).
  - intros x Hx. unfold mrestrict, gover in *. rewrite Hx. exact (Hag x Hx).
  - intros a Ha Hno. rewrite <- (Hout a Ha Hno). apply Hfr; [lia | | lia].
    intros HW. destruct (inGb G a) eqn:Hg.
    + apply inGb_spec in Hg. pose proof (GLO a Hg). unfold kLowMemEnd in *. lia.
    + destruct (HWa a HW ltac:(apply inGb_false; exact Hg)) as [_ Hn]. exact (Hn Ha). }
split; [exact HP2|]. split; [exact HPr|]. split; [exact Hfr | exact Hgr].
Qed.
(* route R: aj_gx_entry_at_x with the caller's gx journal over R; the entry's contract stays strict (SRr) and
   is lifted by SRr_SRrG (WLE_R); the step relation is SRrG SEGS R. A working note, not in this delivery, section 0 binders. *)
Lemma aj_gx_entry_at_xR {R : world SEGS -> world SEGS -> Prop} (R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3) (WLE_R : forall W W', @wle SEGS W W' -> R W W') : forall G XO OUT (stk pc : Z) (Wr : Z -> Prop) (Pr : bvmap 5 word -> (word -> option byte) -> Prop)
  W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK <= stk -> stk - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, Wr a \/ ~ Wr a) ->
(forall a, Wr a -> inG G a -> aview SEGS (w_H W) memT a <> None) ->
(forall a, Wr a -> ~ inG G a ->
 awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 <= a < sp0 + XO)) ->
(ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc -> ascratch_ok stk lyc W regsT memT ->
 SRr SEGS W (cfg_at SEGS pc regsT memT mdc) (aentry_post_x ARx stk lyc Sc Hpc W regsT memT mdc Wr Pr)) ->
SRrG SEGS R W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ Pr regs2 mem2 /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ Wr a -> ~ (sp0 + o - stk <= a < sp0 + o) ->
  aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros G XO OUT stk pc Wr Pr W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw
HG HX16 HJ Hsp Hal Hneg Hstk Hbud Hgp Htp Hra Hraw HWd HWg HWa AM.
pose proof pa_segs_low as Hsegs.
destruct HJ as (HSTK & HXO & (memS & HJi & Hag) & Hout).
pose proof HJi as (HAR & Hly & _ & _ & _ & Hfrs & Hnev & _ & _ & _ & _ & _ & _ & Hpres & (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop) & _ & HQT).
pose proof Hly as (_ & _ & _ & _ & _ & _ & _ & _ & Etop & Eslo & Eshi & _).
pose proof asan_consts as (C1 & C2 & C3 & C4 & C5). assert (Hes : ESTACK = 4096) by reflexivity.
assert (HPRE : ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc).
{ eapply (ecall_pre_at_xR SEGS B PST ARx (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memT mdc k regsT (o - XO) HJi);
  [lia | rewrite <- Zminus_mod_idemp_r, HX16, Z.sub_0_r; exact Hal | lia | lia | rewrite Hra; exact Hraw | exact Hgp | exact Htp]. }
assert (HSC : ascratch_ok stk lyc W regsT memT).
{ split; [rewrite Eslo, Hsp; lia|]. intros a Ha. apply Hpres. rewrite Hsp in Ha. lia. }
eapply SRrG_mono; [exact (SRr_SRrG SEGS R WLE_R _ _ _ (AM HPRE HSC))|].
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP2 & Hsame & HPr & Hfr & Hgr).
rewrite Hsp in Hfr.
split; [reflexivity|]. exists regs2, mem2, md2.
split; [unfold cfg_at, raZ; rewrite Hra; unfold w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
(* the memory that is the call's outside G and the caller's on G *)
set (memM := fun x : word => if inGb G (bv_unsigned x) then memT x else mem2 x).
assert (MG : forall x, inGb G (bv_unsigned x) = false -> memM x = mem2 x) by (intros x Hx; unfold memM; rewrite Hx; reflexivity).
assert (MT : forall x, inGb G (bv_unsigned x) = true -> memM x = memT x) by (intros x Hx; unfold memM; rewrite Hx; reflexivity).
assert (GLO : forall a, inG G a -> 0 <= a < kLowMemEnd) by (intros a Ha; exact (inG_low SEGS B Hsegs G a HG Ha)).
assert (GB : forall a, 0 <= a < 2 ^ 64 -> inGb G (bv_unsigned (Z_to_bv 64 a)) = inGb G a)
by (intros a Ha; rewrite unsigned_lit_small by lia; reflexivity).
assert (AVT : forall a, 0 <= a < 2 ^ 64 -> inG G a -> aview SEGS (w_H W) memM a = aview SEGS (w_H W) memT a).
{ intros a Ha HGa. apply aview_eq_of. unfold mrestrict. rewrite MT; [reflexivity|]. rewrite GB by exact Ha. apply inGb_spec. exact HGa. }
assert (AV2 : forall a, 0 <= a < 2 ^ 64 -> ~ inG G a -> aview SEGS (w_H W) memM a = aview SEGS (w_H W) mem2 a).
{ intros a Ha HGa. apply aview_eq_of. unfold mrestrict. rewrite MG; [reflexivity|]. rewrite GB by exact Ha. apply inGb_false. exact HGa. }
(* the scratch lies in the stack, far above every global *)
assert (SCG : forall a, inG G a -> ~ (sp0 + o - stk <= a < sp0 + o)) by (intros a Ha Hs; pose proof (GLO a Ha); unfold kLowMemEnd in *; lia).
assert (HARM : ARx lyc Sc Hpc W memM md2).
{ eapply (alx_frame _ _ _ LAWS lyc Sc Hpc W mem2 md2 memM md2 HAR2); [| | reflexivity | reflexivity | reflexivity | |].
  - intros a Ha Ho. apply AV2; [exact Ha|]. intros HGa. destruct (HG a HGa) as (Hi & Hno & _).
    apply Hno. exact (proj1 (alx_owned_image _ _ _ LAWS _ _ _ _ _ _ a HAR2 Hi) Ho).
  - intros a Hv. rewrite (@aview_wrap64 rc PI) in Hv |- *.
    pose proof (Z.mod_pos_bound a (2 ^ 64) ltac:(lia)) as Ra. set (a' := a mod 2 ^ 64) in *.
    destruct (inGb G a') eqn:Hg.
    + apply inGb_spec in Hg. rewrite (AVT a' Ra Hg). destruct (HWd a') as [HW | HW].
      * exact (HWg a' HW Hg).
      * rewrite <- (Hfr a' Ra HW (SCG a' Hg)). exact Hv.
    + rewrite (AV2 a' Ra ltac:(apply inGb_false; exact Hg)). exact Hv.
  - intros a _ Hh. unfold memM. destruct (inGb G (bv_unsigned (w64 a))) eqn:Hg; [|reflexivity].
    exfalso. apply inGb_spec in Hg. pose proof (proj1 (HG _ Hg)) as Hi.
    rewrite (hidden_not_img SEGS W _ Hi) in Hh. discriminate.
  - (* QMm W0': a kept byte is not in G (gx_ok's as_kept clause), so memM is mem2 there *)
    intros a Ha (_ & Hk & _). unfold memM. destruct (inGb G (bv_unsigned (w64 a))) eqn:Hg; [|reflexivity].
    exfalso. apply inGb_spec in Hg. rewrite unsigned_lit_small in Hg by lia.
    exact (proj2 (proj2 (HG a Hg)) Hk). }
(* (i) the writes outside G, by YCbqG.v's ajournal_x_after_write *)
assert (HJM : ajournal_xR SEGS B PST ARx R (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memM md2 k).
{ eapply (ajournal_x_after_writeR SEGS B PST ARx LAWS Hsegs (STK + XO) (sp0 + XO) FP ly S Hp W0 memS md own lyc Sc Hpc W memT mdc k memM md2
    (fun a => (Wr a /\ ~ inG G a) \/ (sp0 + o - stk <= a < sp0 + o)) Sc Hpc own HJi).
  - intros a Ha Hn. destruct (inGb G a) eqn:Hg.
    + apply inGb_spec in Hg. exact (AVT a Ha Hg).
    + assert (HnG : ~ inG G a) by (apply inGb_false; exact Hg). rewrite (AV2 a Ha HnG).
      apply Hfr; [exact Ha | | intros Hs; apply Hn; right; exact Hs].
      intros HW. apply Hn. left. split; [exact HW | exact HnG].
  - intros a [Hh [b Hb]]. split; [exact Hh|]. unfold memM. destruct (inGb G (bv_unsigned (Z_to_bv 64 a))).
    + exists b. exact Hb.
    + exact (proj2 (Hgr a (conj Hh (ex_intro _ b Hb)))).
  - exact Hsame.
  - intros a [[HW HnG] | Hs]; left.
    + destruct (HWa a HW HnG) as [[Hs | Hrest] _]; [left; lia | right; exact Hrest].
    + left. lia.
  - exact HARM.
  - reflexivity.
  - reflexivity.
  - lia.
  - exact Hfrs.
  - exact HQT. }
(* (ii) the writes to G, by W_journal_x.v's ajournal_rebase_x, and (iii) the repack *)
assert (HJ2 : ajournal_xR SEGS B PST ARx R (STK + XO) (sp0 + XO) FP ly S Hp W0 (gover G memS mem2) md own lyc Sc Hpc W mem2 md2 k).
{ apply (ajournal_rebase_xR SEGS B PST ARx LAWS Hsegs G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem2 HG HJM).
  - intros x Hx. symmetry. exact (MG x Hx).
  - intros x Hx. unfold mrestrict in Hx |- *. destruct (w_H W x) eqn:Hh; [exact Hx|].
    destruct (inGb G (bv_unsigned x)) eqn:Hg; [|rewrite (MG x Hg) in Hx; exact Hx].
    rewrite (MT x Hg) in Hx. destruct (memT x) as [b|] eqn:Eb; [|exfalso; exact (Hx eq_refl)].
    assert (Hpx : apresent (w_H W) memT (bv_unsigned x)) by (split; rewrite Z_to_bv_bv_unsigned; [exact Hh | exists b; exact Eb]).
    destruct (Hgr _ Hpx) as [_ [b2 Hb2]]. rewrite Z_to_bv_bv_unsigned in Hb2. rewrite Hb2. discriminate. }
split.
{ apply (ajournal_gx_pack_xR SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k (gover G memS mem2) HSTK HXO HJ2).
  - intros x Hx. unfold mrestrict, gover in *. rewrite Hx. exact (Hag x Hx).
  - intros a Ha Hno. rewrite <- (Hout a Ha Hno). apply Hfr; [lia | | lia].
    intros HW. destruct (inGb G a) eqn:Hg.
    + apply inGb_spec in Hg. pose proof (GLO a Hg). unfold kLowMemEnd in *. lia.
    + destruct (HWa a HW ltac:(apply inGb_false; exact Hg)) as [_ Hn]. exact (Hn Ha). }
split; [exact HP2|]. split; [exact HPr|]. split; [exact Hfr | exact Hgr].
Qed.

(* W_sites.v:499 aj_strlen_gx_at. Its premise is W_contract.v:224 astrlen_realizes B pc over ARx (ecall_pre ->
   ecall_pre_x, AR -> ARx, Hp after S), written out: that twin is W_contract_x.v's, not yet in the tree. *)
Lemma aj_strlen_gx_at_x : forall pc,
(forall ly S Hp W regs mem md x k,
 ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
 ly_stk_lo ly + 2 * ESTACK <= spZ regs -> (forall a, spZ regs - 2 * ESTACK <= a < spZ regs -> apresent (w_H W) mem a) ->
 getr regs 10 = w64 x -> 0 < x ->
 0 <= k -> k + 1 < 2 ^ 32 -> x + k + 1 <= 2 ^ 63 ->
 first_byte SEGS W mem x (k + 1) 0 k ->
 src_ok SEGS W regs mem x (k + 1) -> (forall a, x <= a <= x + k -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs)) ->
 amem_range x (k + 1) -> amem_range x 8 ->
 range_addressable (aview SEGS (w_H W) mem) SHADOW_OFF x (k + 1) ->
 shadow_hull_vis (aview SEGS (w_H W) mem) x (k + 1) ->
 (forall a, x + k < a < x + k - (x + k) mod 8 + 8 -> aview SEGS (w_H W) mem a <> None) ->
 rom_view SEGS W mem ->
 SRr SEGS W (cfg_at SEGS pc regs mem md)
 (fun W' c' => W' = W /\ exists regs' mem' md',
 c' = cfg_at SEGS (raZ regs) regs' mem' md' /\
 ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
 getr regs' 10 = w64 k /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs) -> aview SEGS (w_H W) mem' a = aview SEGS (w_H W) mem a) /\
 (forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a))) ->
forall G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x kk (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 x -> 0 < x -> 0 <= kk -> kk + 1 < 2 ^ 32 -> x + kk + 1 <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
first_byte SEGS W memT x (kk + 1) 0 kk ->
src_ok SEGS W regsT memT x (kk + 1) ->
(forall a, x <= a <= x + kk -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x (kk + 1) -> amem_range x 8 ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x (kk + 1) ->
shadow_hull_vis (aview SEGS (w_H W) memT) x (kk + 1) ->
(forall a, x + kk < a < x + kk - (x + kk) mod 8 + 8 -> aview SEGS (w_H W) memT a <> None) ->
rom_view SEGS W memT ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = w64 kk /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc AST G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x kk o raw
HG HX16 HJ Ha0 Hx0 Hk0 Hk32 Hxk Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hfb Hsx Hbx Hmx Hm8 Hrx Hhx Htail Hrom.
eapply SRr_mono.
{ apply (aj_gx_entry_at_x G XO OUT (2 * ESTACK) pc (fun _ => False) (fun regs' _ => getr regs' 10 = w64 kk)
    W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw HG HX16 HJ Hsp Hal Hneg
    ltac:(unfold ESTACK; lia) Hbud Hgp Htp Hra Hraw).
  - intros a. right. intros [].
  - intros a [].
  - intros a [].
  - intros HPRE [Hlo Hpres]. eapply SRr_mono.
    { exact (AST lyc Sc Hpc W regsT memT mdc x kk HPRE Hlo Hpres Ha0 Hx0 Hk0 Hk32 Hxk Hfb Hsx
        ltac:(rewrite Hsp; exact Hbx) Hmx Hm8 Hrx Hhx Htail Hrom). }
    cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP & Hsame & Hres & Hfr & Hpres2).
    split; [reflexivity|]. exists regs2, mem2, md2.
    split; [reflexivity|]. split; [exact HAR2|]. split; [exact HP|]. split; [exact Hsame|]. split; [exact Hres|].
    split; [intros a Ha _ Hs; exact (Hfr a Ha Hs) | exact Hpres2]. }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HJ2 & HP2 & Hres & Hfr & Hpres2).
split; [reflexivity|]. exists regs2, mem2, md2.
split; [reflexivity|]. split; [exact HJ2|]. split; [exact HP2|]. split; [exact Hres|].
split; [intros a Ha Hs; exact (Hfr a Ha (fun H => H) Hs) | exact Hpres2].
Qed.
(* route R: aj_strlen_gx_at_x over R; the strlen contract stays strict *)
Lemma aj_strlen_gx_at_xR {R : world SEGS -> world SEGS -> Prop} (R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3) (WLE_R : forall W W', @wle SEGS W W' -> R W W') : forall pc,
(forall ly S Hp W regs mem md x k,
 ecall_pre_x SEGS B ARx ly S Hp W regs mem md ->
 ly_stk_lo ly + 2 * ESTACK <= spZ regs -> (forall a, spZ regs - 2 * ESTACK <= a < spZ regs -> apresent (w_H W) mem a) ->
 getr regs 10 = w64 x -> 0 < x ->
 0 <= k -> k + 1 < 2 ^ 32 -> x + k + 1 <= 2 ^ 63 ->
 first_byte SEGS W mem x (k + 1) 0 k ->
 src_ok SEGS W regs mem x (k + 1) -> (forall a, x <= a <= x + k -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs)) ->
 amem_range x (k + 1) -> amem_range x 8 ->
 range_addressable (aview SEGS (w_H W) mem) SHADOW_OFF x (k + 1) ->
 shadow_hull_vis (aview SEGS (w_H W) mem) x (k + 1) ->
 (forall a, x + k < a < x + k - (x + k) mod 8 + 8 -> aview SEGS (w_H W) mem a <> None) ->
 rom_view SEGS W mem ->
 SRr SEGS W (cfg_at SEGS pc regs mem md)
 (fun W' c' => W' = W /\ exists regs' mem' md',
 c' = cfg_at SEGS (raZ regs) regs' mem' md' /\
 ARx ly S Hp W mem' md' /\ aregs_preserved regs regs' /\ same_but_materialized md md' /\
 getr regs' 10 = w64 k /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 2 * ESTACK <= a < spZ regs) -> aview SEGS (w_H W) mem' a = aview SEGS (w_H W) mem a) /\
 (forall a, apresent (w_H W) mem a -> apresent (w_H W) mem' a))) ->
forall G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x kk (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 x -> 0 < x -> 0 <= kk -> kk + 1 < 2 ^ 32 -> x + kk + 1 <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
first_byte SEGS W memT x (kk + 1) 0 kk ->
src_ok SEGS W regsT memT x (kk + 1) ->
(forall a, x <= a <= x + kk -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x (kk + 1) -> amem_range x 8 ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x (kk + 1) ->
shadow_hull_vis (aview SEGS (w_H W) memT) x (kk + 1) ->
(forall a, x + kk < a < x + kk - (x + kk) mod 8 + 8 -> aview SEGS (w_H W) memT a <> None) ->
rom_view SEGS W memT ->
SRrG SEGS R W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = w64 kk /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc AST G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x kk o raw
HG HX16 HJ Ha0 Hx0 Hk0 Hk32 Hxk Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hfb Hsx Hbx Hmx Hm8 Hrx Hhx Htail Hrom.
eapply SRrG_mono.
{ apply (aj_gx_entry_at_xR R_trans WLE_R G XO OUT (2 * ESTACK) pc (fun _ => False) (fun regs' _ => getr regs' 10 = w64 kk)
    W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw HG HX16 HJ Hsp Hal Hneg
    ltac:(unfold ESTACK; lia) Hbud Hgp Htp Hra Hraw).
  - intros a. right. intros [].
  - intros a [].
  - intros a [].
  - intros HPRE [Hlo Hpres]. eapply SRr_mono.
    { exact (AST lyc Sc Hpc W regsT memT mdc x kk HPRE Hlo Hpres Ha0 Hx0 Hk0 Hk32 Hxk Hfb Hsx
        ltac:(rewrite Hsp; exact Hbx) Hmx Hm8 Hrx Hhx Htail Hrom). }
    cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP & Hsame & Hres & Hfr & Hpres2).
    split; [reflexivity|]. exists regs2, mem2, md2.
    split; [reflexivity|]. split; [exact HAR2|]. split; [exact HP|]. split; [exact Hsame|]. split; [exact Hres|].
    split; [intros a Ha _ Hs; exact (Hfr a Ha Hs) | exact Hpres2]. }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HJ2 & HP2 & Hres & Hfr & Hpres2).
split; [reflexivity|]. exists regs2, mem2, md2.
split; [reflexivity|]. split; [exact HJ2|]. split; [exact HP2|]. split; [exact Hres|].
split; [intros a Ha Hs; exact (Hfr a Ha (fun H => H) Hs) | exact Hpres2].
Qed.
(* W_sites.v:543 aj_bcmp_gx_at, over abcmp_realizes_x *)
Lemma aj_bcmp_gx_at_x : forall pc, abcmp_realizes_x SEGS B ARx pc ->
forall G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x y n (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 x -> getr regsT 11 = w64 y -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 ->
0 <= x -> x + n <= 2 ^ 63 -> 0 <= y -> y + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
src_ok SEGS W regsT memT x n -> src_ok SEGS W regsT memT y n ->
(forall a, x <= a < x + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
(forall a, y <= a < y + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x n -> amem_range y n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n) ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF y n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) y n) ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2 (v : word),
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_x SEGS B PST ARx G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = v /\
 (v = w64 0 <-> forall i, 0 <= i < n -> aview SEGS (w_H W) memT (x + i) = aview SEGS (w_H W) memT (y + i)) /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc ABC G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x y n o raw
HG HX16 HJ Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hsx Hsy Hbx Hby Hmx Hmy Hrx Hhx Hry Hhy.
eapply SRr_mono.
{ apply (aj_gx_entry_at_x G XO OUT (2 * ESTACK) pc (fun _ => False)
    (fun regs' _ => exists v, getr regs' 10 = v /\
      (v = w64 0 <-> forall i, 0 <= i < n -> aview SEGS (w_H W) memT (x + i) = aview SEGS (w_H W) memT (y + i)))
    W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw HG HX16 HJ Hsp Hal Hneg
    ltac:(unfold ESTACK; lia) Hbud Hgp Htp Hra Hraw).
  - intros a. right. intros [].
  - intros a [].
  - intros a [].
  - intros HPRE [Hlo Hpres]. eapply SRr_mono.
    { exact (ABC lyc Sc Hpc W regsT memT mdc x y n HPRE Hlo Hpres Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsx Hsy
        ltac:(rewrite Hsp; exact Hbx) ltac:(rewrite Hsp; exact Hby) Hmx Hmy Hrx Hhx Hry Hhy). }
    cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & v & -> & HAR2 & HP & Hsame & Hres & Hcmp & Hfr & Hpres2).
    split; [reflexivity|]. exists regs2, mem2, md2.
    split; [reflexivity|]. split; [exact HAR2|]. split; [exact HP|]. split; [exact Hsame|].
    split; [exists v; split; [exact Hres | exact Hcmp]|].
    split; [intros a Ha _ Hs; exact (Hfr a Ha Hs) | exact Hpres2]. }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HJ2 & HP2 & (v & Hres & Hcmp) & Hfr & Hpres2).
split; [reflexivity|]. exists regs2, mem2, md2, v.
split; [reflexivity|]. split; [exact HJ2|]. split; [exact HP2|]. split; [exact Hres|]. split; [exact Hcmp|].
split; [intros a Ha Hs; exact (Hfr a Ha (fun H => H) Hs) | exact Hpres2].
Qed.
(* route R: aj_bcmp_gx_at_x with the caller's gx journal over R (aj_gx_entry_at_xR); bcmp's contract stays strict *)
Lemma aj_bcmp_gx_at_xR {R : world SEGS -> world SEGS -> Prop} (R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3) (WLE_R : forall W W', @wle SEGS W W' -> R W W') : forall pc, abcmp_realizes_x SEGS B ARx pc ->
forall G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x y n (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 x -> getr regsT 11 = w64 y -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 ->
0 <= x -> x + n <= 2 ^ 63 -> 0 <= y -> y + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
src_ok SEGS W regsT memT x n -> src_ok SEGS W regsT memT y n ->
(forall a, x <= a < x + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
(forall a, y <= a < y + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x n -> amem_range y n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n) ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF y n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) y n) ->
SRrG SEGS R W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2 (v : word),
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 ajournal_gx_xR SEGS B PST ARx R G XO OUT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = v /\
 (v = w64 0 <-> forall i, 0 <= i < n -> aview SEGS (w_H W) memT (x + i) = aview SEGS (w_H W) memT (y + i)) /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc ABC G XO OUT W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k x y n o raw
HG HX16 HJ Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hsx Hsy Hbx Hby Hmx Hmy Hrx Hhx Hry Hhy.
eapply SRrG_mono.
{ apply (aj_gx_entry_at_xR R_trans WLE_R G XO OUT (2 * ESTACK) pc (fun _ => False)
    (fun regs' _ => exists v, getr regs' 10 = v /\
      (v = w64 0 <-> forall i, 0 <= i < n -> aview SEGS (w_H W) memT (x + i) = aview SEGS (w_H W) memT (y + i)))
    W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k o raw HG HX16 HJ Hsp Hal Hneg
    ltac:(unfold ESTACK; lia) Hbud Hgp Htp Hra Hraw).
  - intros a. right. intros [].
  - intros a [].
  - intros a [].
  - intros HPRE [Hlo Hpres]. eapply SRr_mono.
    { exact (ABC lyc Sc Hpc W regsT memT mdc x y n HPRE Hlo Hpres Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsx Hsy
        ltac:(rewrite Hsp; exact Hbx) ltac:(rewrite Hsp; exact Hby) Hmx Hmy Hrx Hhx Hry Hhy). }
    cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & v & -> & HAR2 & HP & Hsame & Hres & Hcmp & Hfr & Hpres2).
    split; [reflexivity|]. exists regs2, mem2, md2.
    split; [reflexivity|]. split; [exact HAR2|]. split; [exact HP|]. split; [exact Hsame|].
    split; [exists v; split; [exact Hres | exact Hcmp]|].
    split; [intros a Ha _ Hs; exact (Hfr a Ha Hs) | exact Hpres2]. }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HJ2 & HP2 & (v & Hres & Hcmp) & Hfr & Hpres2).
split; [reflexivity|]. exists regs2, mem2, md2, v.
split; [reflexivity|]. split; [exact HJ2|]. split; [exact HP2|]. split; [exact Hres|]. split; [exact Hcmp|].
split; [intros a Ha Hs; exact (Hfr a Ha (fun H => H) Hs) | exact Hpres2].
Qed.
(* aj_intrin_at_x and its helper awr_byte_present_x: W2CvPush's text from lib/A/W_lp_tail.v (a working branch,
   lpt_awr_present / lpt_aj_intrin_at), moved into the kit unchanged but for the names, so every walk
   with a memcpy / memset site cites one lemma (W2's request). *)
(* YCbq.v:1928 awr_byte_present over YCbqG.ajournal_x *)
Lemma awr_byte_present_x : forall STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k a,
ajournal_x SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k ->
awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a ->
apresent (w_H Wc) memc a /\ ~ aowned B lyc Sc a.
Proof.
intros STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k a HJ Hw.
pose proof HJ as (HAR & _ & _ & _ & _ & Hfrs & _ & _ & _ & _ & _ & _ & _ & Hpres & _).
split; [|exact (proj1 (awr_byte_cases_x SEGS B PST ARx LAWS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a HJ Hw))].
destruct Hw as [Hs | [(_ & b & n & Hin & Hr) | [(b & n & Hin & _ & Hr) | (cid & pos & Hin & Hr)]]].
- apply Hpres. exact Hs.
- exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (alx_blocks _ _ _ LAWS lyc Sc Hpc Wc memc mdc b n HAR Hin))))) a Hr)).
- exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (alx_blocks _ _ _ LAWS lyc Sc Hpc Wc memc mdc b n HAR Hin))))) a Hr)).
- assert (Hin' : In (cid, pos) (frames Sc)) by (rewrite Hfrs; apply in_or_app; left; exact Hin).
  destruct (alx_frames _ _ _ LAWS lyc Sc Hpc Wc memc mdc cid pos HAR Hin') as (_ & _ & Hb & Hsh).
  destruct Hr as [Hr | Hr]; unfold in_zr, frame_rng in Hr; cbn [fst snd] in Hr; [exact (proj1 (Hb a Hr))|].
  specialize (Hsh (a - shadow_addr (frame_addr lyc cid pos)) ltac:(lia)).
  replace (shadow_addr (frame_addr lyc cid pos) + (a - shadow_addr (frame_addr lyc cid pos))) with a in Hsh by lia.
  exact (proj1 Hsh).
Qed.
(* route R: awr_byte_present_x at a journal over R *)
Lemma awr_byte_present_xR {R : world SEGS -> world SEGS -> Prop} : forall STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k a,
ajournal_xR SEGS B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k ->
awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a ->
apresent (w_H Wc) memc a /\ ~ aowned B lyc Sc a.
Proof.
intros STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc Wc memc mdc k a HJ Hw.
pose proof HJ as (HAR & _ & _ & _ & _ & Hfrs & _ & _ & _ & _ & _ & _ & _ & Hpres & _).
split; [|exact (proj1 (awr_byte_cases_xR SEGS B PST ARx LAWS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a HJ Hw))].
destruct Hw as [Hs | [(_ & b & n & Hin & Hr) | [(b & n & Hin & _ & Hr) | (cid & pos & Hin & Hr)]]].
- apply Hpres. exact Hs.
- exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (alx_blocks _ _ _ LAWS lyc Sc Hpc Wc memc mdc b n HAR Hin))))) a Hr)).
- exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (alx_blocks _ _ _ LAWS lyc Sc Hpc Wc memc mdc b n HAR Hin))))) a Hr)).
- assert (Hin' : In (cid, pos) (frames Sc)) by (rewrite Hfrs; apply in_or_app; left; exact Hin).
  destruct (alx_frames _ _ _ LAWS lyc Sc Hpc Wc memc mdc cid pos HAR Hin') as (_ & _ & Hb & Hsh).
  destruct Hr as [Hr | Hr]; unfold in_zr, frame_rng in Hr; cbn [fst snd] in Hr; [exact (proj1 (Hb a Hr))|].
  specialize (Hsh (a - shadow_addr (frame_addr lyc cid pos)) ltac:(lia)).
  replace (shadow_addr (frame_addr lyc cid pos) + (a - shadow_addr (frame_addr lyc cid pos))) with a in Hsh by lia.
  exact (proj1 Hsh).
Qed.
(* YCbq.v:1956 aj_intrin_at over W_sites_x.aintrin_realizes_x and YCbqG.ajournal_x: the caller's ghost list Hpc is
   kept across the call *)
Lemma aj_intrin_at_x : forall op pc, aintrin_realizes_x SEGS B ARx op pc ->
forall W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n (o : Z) raw,
ajournal_x SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 d -> getr regsT 11 = w64 x -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, d <= a < d + n -> awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 + o - ESTACK <= a < sp0 + o)) ->
amem_range d n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF d n ->
(0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) d n) ->
(match op with
| OCpy => 0 <= x /\ x + n <= 2 ^ 63 /\ src_ok SEGS W regsT memT x n /\ (d + n <= x \/ x + n <= d) /\ amem_range x n /\
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n /\ (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n)
| OSet => True end) ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
ajournal_x SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
aregs_preserved regsT regs2 /\ getr regs2 10 = w64 d /\
(forall i, 0 <= i < n -> aview SEGS (w_H W) mem2 (d + i) =
match op with OCpy => aview SEGS (w_H W) memT (x + i) | OSet => Some (x mod 256) end) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + n) -> ~ (sp0 + o - ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
(forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros op pc AI W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n o raw
HJ Ha0 Ha1 Ha2 Hn Hd0 Hdn Hsp' Hal Hneg Hbud Hgp Htp Hra Hraw Hdest Hamr Hra_d Hhull Hsrc.
pose proof HJ as (HAR & Hly & Hsecs & Hwle & Hio & Hfrs & Hnev & Hk & _ & _ & _ & _ & _ & Hpres & Hstatic & F5 & HQT).
pose proof Hstatic as (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop).
assert (ESTACK = 4096) as Hes by reflexivity. assert (ASTACK = 16384) as Has by reflexivity.
assert (HPRE : ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc).
{ eapply (ecall_pre_at_x SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k regsT o HJ); try eassumption.
  rewrite Hra. exact Hraw. }
assert (HDEST : dest_ok SEGS B lyc Sc W regsT memT d n).
{ intros a Ha. destruct (Hdest a Ha) as [Hw Hns].
  destruct (awr_byte_present_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a HJ Hw) as [Hpa Hno]. rewrite Hsp'.
  split; [apply (apresent_writable SEGS); exact Hpa | auto]. }
(* QMm W1: the wrapper supplies the rule's not-kept premise itself, from the destination's awr_byte, so its callers
   need no change *)
assert (HKEPT : forall a, d <= a < d + n -> ~ kept_x SEGS B a).
{ intros a Ha HK. exact (awr_byte_not_kept_xR SEGS B PST ARx LAWS pa_segs_low (R := @wle SEGS)
    STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k a HJ (proj1 (Hdest a Ha)) HK). }
eapply SRr_mono.
{ exact (AI lyc Sc Hpc W regsT memT mdc d x n HPRE Ha0 Ha1 Ha2 Hn Hd0 Hdn HDEST Hamr HKEPT Hra_d Hhull Hsrc). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP & Hsame & Hres & Heff & Hfr & Hpres2).
rewrite Hsp' in Hfr.
split; [reflexivity|]. exists regs2, mem2, md2.
split; [unfold cfg_at, raZ; rewrite Hra; unfold w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
split.
{ eapply (ajournal_x_after_write SEGS B PST ARx LAWS pa_segs_low STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k
    mem2 md2 (fun a => (d <= a < d + n) \/ (sp0 + o - ESTACK <= a < sp0 + o)) Sc Hpc own HJ).
  - intros a Ha Hna. apply (Hfr a Ha); intros H'; apply Hna; [left | right]; exact H'.
  - exact Hpres2.
  - exact Hsame.
  - intros a [Ha | Ha]; left; [exact (proj1 (Hdest a Ha)) | left; lia].
  - exact HAR2.
  - reflexivity.
  - reflexivity.
  - lia.
  - exact Hfrs.
  - exact HQT. }
split; [exact HP|]. split; [exact Hres|]. split; [exact Heff|]. split; [exact Hfr | exact Hpres2].
Qed.
(* route R: aj_intrin_at_x over R; the intrinsic's contract stays strict, lifted by SRr_SRrG (WLE_R) *)
Lemma aj_intrin_at_xR {R : world SEGS -> world SEGS -> Prop} (R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3) (WLE_R : forall W W', @wle SEGS W W' -> R W W') : forall op pc, aintrin_realizes_x SEGS B ARx op pc ->
forall W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n (o : Z) raw,
ajournal_xR SEGS B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 d -> getr regsT 11 = w64 x -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, d <= a < d + n -> awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 + o - ESTACK <= a < sp0 + o)) ->
amem_range d n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF d n ->
(0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) d n) ->
(match op with
| OCpy => 0 <= x /\ x + n <= 2 ^ 63 /\ src_ok SEGS W regsT memT x n /\ (d + n <= x \/ x + n <= d) /\ amem_range x n /\
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n /\ (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n)
| OSet => True end) ->
SRrG SEGS R W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
ajournal_xR SEGS B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
aregs_preserved regsT regs2 /\ getr regs2 10 = w64 d /\
(forall i, 0 <= i < n -> aview SEGS (w_H W) mem2 (d + i) =
match op with OCpy => aview SEGS (w_H W) memT (x + i) | OSet => Some (x mod 256) end) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + n) -> ~ (sp0 + o - ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
(forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros op pc AI W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n o raw
HJ Ha0 Ha1 Ha2 Hn Hd0 Hdn Hsp' Hal Hneg Hbud Hgp Htp Hra Hraw Hdest Hamr Hra_d Hhull Hsrc.
pose proof HJ as (HAR & Hly & Hsecs & Hwle & Hio & Hfrs & Hnev & Hk & _ & _ & _ & _ & _ & Hpres & Hstatic & F5 & HQT).
pose proof Hstatic as (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop).
assert (ESTACK = 4096) as Hes by reflexivity. assert (ASTACK = 16384) as Has by reflexivity.
assert (HPRE : ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc).
{ eapply (ecall_pre_at_xR SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k regsT o HJ); try eassumption.
  rewrite Hra. exact Hraw. }
assert (HDEST : dest_ok SEGS B lyc Sc W regsT memT d n).
{ intros a Ha. destruct (Hdest a Ha) as [Hw Hns].
  destruct (awr_byte_present_xR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a HJ Hw) as [Hpa Hno]. rewrite Hsp'.
  split; [apply (apresent_writable SEGS); exact Hpa | auto]. }
(* QMm W1: as the strict wrapper, the R twin supplies the rule's not-kept premise itself *)
assert (HKEPT : forall a, d <= a < d + n -> ~ kept_x SEGS B a).
{ intros a Ha HK. exact (awr_byte_not_kept_xR SEGS B PST ARx LAWS pa_segs_low
    STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k a HJ (proj1 (Hdest a Ha)) HK). }
eapply SRrG_mono.
{ exact (SRr_SRrG SEGS R WLE_R _ _ _ (AI lyc Sc Hpc W regsT memT mdc d x n HPRE Ha0 Ha1 Ha2 Hn Hd0 Hdn HDEST Hamr HKEPT Hra_d Hhull Hsrc)). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP & Hsame & Hres & Heff & Hfr & Hpres2).
rewrite Hsp' in Hfr.
split; [reflexivity|]. exists regs2, mem2, md2.
split; [unfold cfg_at, raZ; rewrite Hra; unfold w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
split.
{ eapply (ajournal_x_after_writeR SEGS B PST ARx LAWS pa_segs_low STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k
    mem2 md2 (fun a => (d <= a < d + n) \/ (sp0 + o - ESTACK <= a < sp0 + o)) Sc Hpc own HJ).
  - intros a Ha Hna. apply (Hfr a Ha); intros H'; apply Hna; [left | right]; exact H'.
  - exact Hpres2.
  - exact Hsame.
  - intros a [Ha | Ha]; left; [exact (proj1 (Hdest a Ha)) | left; lia].
  - exact HAR2.
  - reflexivity.
  - reflexivity.
  - lia.
  - exact Hfrs.
  - exact HQT. }
split; [exact HP|]. split; [exact Hres|]. split; [exact Heff|]. split; [exact Hfr | exact Hpres2].
Qed.
(* route R: aj_intrin_at_xR over the R rule aintrin_realizes_xR (the instance at R supplies the R form) *)
Lemma aj_intrin_at_xRR {R : world SEGS -> world SEGS -> Prop} (R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3) (WLE_R : forall W W', @wle SEGS W W' -> R W W') : forall op pc, aintrin_realizes_xR SEGS B ARx R op pc ->
forall W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n (o : Z) raw,
ajournal_xR SEGS B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k ->
getr regsT 10 = w64 d -> getr regsT 11 = w64 x -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 -> 0 <= d -> d + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, d <= a < d + n -> awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 + o - ESTACK <= a < sp0 + o)) ->
amem_range d n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF d n ->
(0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) d n) ->
(match op with
| OCpy => 0 <= x /\ x + n <= 2 ^ 63 /\ src_ok SEGS W regsT memT x n /\ (d + n <= x \/ x + n <= d) /\ amem_range x n /\
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n /\ (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n)
| OSet => True end) ->
SRrG SEGS R W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
ajournal_xR SEGS B PST ARx R STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W mem2 md2 k /\
aregs_preserved regsT regs2 /\ getr regs2 10 = w64 d /\
(forall i, 0 <= i < n -> aview SEGS (w_H W) mem2 (d + i) =
match op with OCpy => aview SEGS (w_H W) memT (x + i) | OSet => Some (x mod 256) end) /\
(forall a, 0 <= a < 2 ^ 64 -> ~ (d <= a < d + n) -> ~ (sp0 + o - ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
(forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros op pc AI W regsT memT STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc mdc k d x n o raw
HJ Ha0 Ha1 Ha2 Hn Hd0 Hdn Hsp' Hal Hneg Hbud Hgp Htp Hra Hraw Hdest Hamr Hra_d Hhull Hsrc.
pose proof HJ as (HAR & Hly & Hsecs & Hwle & Hio & Hfrs & Hnev & Hk & _ & _ & _ & _ & _ & Hpres & Hstatic & F5 & HQT).
pose proof Hstatic as (Hal16 & Hstk0 & Hceil & Hslo & Hshi & H47 & Hbot & Htop2 & Htop).
assert (ESTACK = 4096) as Hes by reflexivity. assert (ASTACK = 16384) as Has by reflexivity.
assert (HPRE : ecall_pre_x SEGS B ARx lyc Sc Hpc W regsT memT mdc).
{ eapply (ecall_pre_at_xR SEGS B PST ARx STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k regsT o HJ); try eassumption.
  rewrite Hra. exact Hraw. }
assert (HDEST : dest_ok SEGS B lyc Sc W regsT memT d n).
{ intros a Ha. destruct (Hdest a Ha) as [Hw Hns].
  destruct (awr_byte_present_xR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a HJ Hw) as [Hpa Hno]. rewrite Hsp'.
  split; [apply (apresent_writable SEGS); exact Hpa | auto]. }
(* QMm W1: as the other two wrappers, this one supplies the rule's not-kept premise itself *)
assert (HKEPT : forall a, d <= a < d + n -> ~ kept_x SEGS B a).
{ intros a Ha HK. exact (awr_byte_not_kept_xR SEGS B PST ARx LAWS pa_segs_low
    STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k a HJ (proj1 (Hdest a Ha)) HK). }
eapply SRrG_mono.
{ exact (AI lyc Sc Hpc W regsT memT mdc d x n HPRE Ha0 Ha1 Ha2 Hn Hd0 Hdn HDEST Hamr HKEPT Hra_d Hhull Hsrc). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & -> & HAR2 & HP & Hsame & Hres & Heff & Hfr & Hpres2).
rewrite Hsp' in Hfr.
split; [reflexivity|]. exists regs2, mem2, md2.
split; [unfold cfg_at, raZ; rewrite Hra; unfold w64; rewrite Z_to_bv_bv_unsigned; reflexivity|].
split.
{ eapply (ajournal_x_after_writeR SEGS B PST ARx LAWS pa_segs_low STK sp0 FP ly S Hp W0 mem md own lyc Sc Hpc W memT mdc k
    mem2 md2 (fun a => (d <= a < d + n) \/ (sp0 + o - ESTACK <= a < sp0 + o)) Sc Hpc own HJ).
  - intros a Ha Hna. apply (Hfr a Ha); intros H'; apply Hna; [left | right]; exact H'.
  - exact Hpres2.
  - exact Hsame.
  - intros a [Ha | Ha]; left; [exact (proj1 (Hdest a Ha)) | left; lia].
  - exact HAR2.
  - reflexivity.
  - reflexivity.
  - lia.
  - exact Hfrs.
  - exact HQT. }
split; [exact HP|]. split; [exact Hres|]. split; [exact Heff|]. split; [exact Hfr | exact Hpres2].
Qed.
End d.

(* THE BRIDGES. At ARx := W_journal_x.ARi (cgif's AR, Hp ignored) and PST := [], every generic definition of this file
   is W_sites.v's one, and every generic lemma gives W_sites.v's statement (LX: the laws at that instance). *)
Section br.
Variable B : asyms.
#[local] Abbreviation ARi := (W_journal_x.ARi SEGS B).
Lemma aentry_post_x_AR : forall stk ly S Hp W regs mem md Wr Pr W' c',
aentry_post_x ARi stk ly S Hp W regs mem md Wr Pr W' c' <-> aentry_post B stk ly S W regs mem md Wr Pr W' c'.
Proof. intros. split; intros H; exact H. Qed.
(* QMm W1 (2026-10-31): the x forms of the lock rules now take one premise the cgif forms do not, that the written
   lock word holds no kept byte, so these are no longer equivalences. The cgif -> x direction is the one with users. *)
Lemma alock_realizes_x_AR : forall pc, alock_realizes B pc -> alock_realizes_x B ARi pc.
Proof.
intros pc H ly S Hp W regs mem md A tb P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 _.
exact (H ly S W regs mem md A tb P1 P2 P3 P4 P5 P6 P7 P8 P9 P10).
Qed.
Lemma aunlock_realizes_x_AR : forall pc, aunlock_realizes B pc -> aunlock_realizes_x B ARi pc.
Proof.
intros pc H ly S Hp W regs mem md A tb P1 P2 P3 P4 P5 P6 P7 P8 P9 _.
exact (H ly S W regs mem md A tb P1 P2 P3 P4 P5 P6 P7 P8 P9).
Qed.
Lemma aerrno_realizes_x_AR : forall pc, aerrno_realizes_x B ARi pc <-> aerrno_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma astrncmp_realizes_x_AR : forall pc, astrncmp_realizes_x B ARi pc <-> astrncmp_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma astrcmp_realizes_x_AR : forall pc, astrcmp_realizes_x B ARi pc <-> astrcmp_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma astrrchr_realizes_x_AR : forall pc, astrrchr_realizes_x B ARi pc <-> astrrchr_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma amemmove_realizes_x_AR : forall pc, amemmove_realizes_x B ARi pc <-> amemmove_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma amemcpy_same_realizes_x_AR : forall pc, amemcpy_same_realizes_x B ARi pc <-> amemcpy_same_realizes B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma ecall_pre_stk_x_AR : forall stk ly S Hp W regs mem md,
ecall_pre_stk_x B ARi stk ly S Hp W regs mem md <-> ecall_pre_stk B stk ly S W regs mem md.
Proof. intros. split; intros H; exact H. Qed.
Lemma art_post_x_AR : forall stk ly S Hp W regs mem md E Q W' c',
art_post_x ARi stk ly S Hp W regs mem md E Q W' c' <-> art_post B stk ly S W regs mem md E Q W' c'.
Proof. intros. split; intros H; exact H. Qed.
Lemma asnprintf_realizes_x_AR : forall pc gotw guard,
asnprintf_realizes_x B ARi pc gotw guard <-> asnprintf_realizes B pc gotw guard.
Proof. intros pc gotw guard. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
Lemma abcmp_realizes_x_AR : forall pc, abcmp_realizes_x SEGS B ARi pc <-> abcmp_realizes SEGS B pc.
Proof. intros pc. split; intros H; [intros ly S; exact (H ly S []) | intros ly S Hp; exact (H ly S)]. Qed.
(* the lemma twins at that instance give W_sites.v's (and YCbq.v's) statements *)
Lemma ecall_pre_at_AR : forall STK sp0 FP ly S W0 mem md own lyc Sc W memc mdc k regsc (o : Z),
ajournal SEGS B STK sp0 FP ly S W0 mem md own lyc Sc W memc mdc k ->
spZ regsc = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK - o <= STK ->
YK0s.ret_ok (getr regsc 1) -> getr regsc 3 = w64 (as_gp B) -> getr regsc 4 = w64 (as_tp B) ->
ecall_pre SEGS B lyc Sc W regsc memc mdc.
Proof.
intros STK sp0 FP ly S W0 mem md own lyc Sc W memc mdc k regsc o HJ.
exact (ecall_pre_at_x SEGS B [] ARi STK sp0 FP ly S [] W0 mem md own lyc Sc [] W memc mdc k regsc o
  (proj2 (@YCe5x.ajournal_x_YCbq fx rc SK SEGS B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HJ)).
Qed.
Lemma aentry_post_of_art_post_AR : forall stk ly S W regs mem md E Q W' c',
art_post B stk ly S W regs mem md E Q W' c' -> aentry_post B stk ly S W regs mem md E Q W' c'.
Proof. intros stk ly S W regs mem md E Q W' c'. exact (aentry_post_of_art_post_x ARi stk ly S [] W regs mem md E Q W' c'). Qed.
Lemma ecall_pre_stk_of_AR : forall stk ly S W regs mem md,
ecall_pre SEGS B ly S W regs mem md -> ascratch_ok stk ly W regs mem -> ecall_pre_stk B stk ly S W regs mem md.
Proof. intros stk ly S W regs mem md. exact (ecall_pre_stk_of_x B ARi stk ly S [] W regs mem md). Qed.
Hypothesis LX : AR_laws_x SEGS B ARi 0.
Lemma aj_gx_entry_at_AR : forall G XO OUT (stk pc : Z) (Wr : Z -> Prop) (Pr : bvmap 5 word -> (word -> option byte) -> Prop)
  W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
@ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W memT mdc k ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> ESTACK <= stk -> stk - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
(forall a, Wr a \/ ~ Wr a) ->
(forall a, Wr a -> inG G a -> aview SEGS (w_H W) memT a <> None) ->
(forall a, Wr a -> ~ inG G a ->
 awr_byte STK sp0 FP (ablocks B ly S) (ablocks B lyc Sc) lyc own a /\ ~ (sp0 <= a < sp0 + XO)) ->
(ecall_pre SEGS B lyc Sc W regsT memT mdc -> ascratch_ok stk lyc W regsT memT ->
 SRr SEGS W (cfg_at SEGS pc regsT memT mdc) (aentry_post B stk lyc Sc W regsT memT mdc Wr Pr)) ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 @ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ Pr regs2 mem2 /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ Wr a -> ~ (sp0 + o - stk <= a < sp0 + o) ->
  aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros G XO OUT stk pc Wr Pr W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k o raw
HG HX16 HJ Hsp Hal Hneg Hstk Hbud Hgp Htp Hra Hraw HWd HWg HWa AM.
eapply SRr_mono.
{ exact (aj_gx_entry_at_x B [] ARi LX G XO OUT stk pc Wr Pr W regsT memT STK sp0 FP ly S [] W0 mem md own lyc Sc [] mdc k o raw
    HG HX16 (proj2 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W memT mdc k) HJ)
    Hsp Hal Hneg Hstk Hbud Hgp Htp Hra Hraw HWd HWg HWa AM). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & Hc & HJ2 & Hrest).
split; [reflexivity|]. exists regs2, mem2, md2. split; [exact Hc|].
split; [exact (proj1 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W mem2 md2 k) HJ2) | exact Hrest].
Qed.
Lemma aj_strlen_gx_at_AR : forall pc, astrlen_realizes B pc ->
forall G XO OUT W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k x kk (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
@ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W memT mdc k ->
getr regsT 10 = w64 x -> 0 < x -> 0 <= kk -> kk + 1 < 2 ^ 32 -> x + kk + 1 <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
first_byte SEGS W memT x (kk + 1) 0 kk ->
src_ok SEGS W regsT memT x (kk + 1) ->
(forall a, x <= a <= x + kk -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x (kk + 1) -> amem_range x 8 ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x (kk + 1) ->
shadow_hull_vis (aview SEGS (w_H W) memT) x (kk + 1) ->
(forall a, x + kk < a < x + kk - (x + kk) mod 8 + 8 -> aview SEGS (w_H W) memT a <> None) ->
rom_view SEGS W memT ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2,
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 @ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = w64 kk /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc AST G XO OUT W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k x kk o raw HG HX16 HJ.
intros Ha0 Hx0 Hk0 Hk32 Hxk Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hfb Hsx Hbx Hmx Hm8 Hrx Hhx Htail Hrom.
eapply SRr_mono.
{ exact (aj_strlen_gx_at_x B [] ARi LX pc (fun ly S _ => AST ly S) G XO OUT W regsT memT STK sp0 FP ly S [] W0 mem md own lyc Sc [] mdc k x kk o raw
    HG HX16 (proj2 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W memT mdc k) HJ)
    Ha0 Hx0 Hk0 Hk32 Hxk Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hfb Hsx Hbx Hmx Hm8 Hrx Hhx Htail Hrom). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & Hc & HJ2 & Hrest).
split; [reflexivity|]. exists regs2, mem2, md2. split; [exact Hc|].
split; [exact (proj1 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W mem2 md2 k) HJ2) | exact Hrest].
Qed.
Lemma aj_bcmp_gx_at_AR : forall pc, abcmp_realizes SEGS B pc ->
forall G XO OUT W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k x y n (o : Z) raw,
gx_ok SEGS B G -> XO mod 16 = 0 ->
@ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W memT mdc k ->
getr regsT 10 = w64 x -> getr regsT 11 = w64 y -> getr regsT 12 = w64 n -> 0 <= n < 2 ^ 32 ->
0 <= x -> x + n <= 2 ^ 63 -> 0 <= y -> y + n <= 2 ^ 63 ->
spZ regsT = sp0 + o -> o mod 16 = 0 -> o <= 0 -> 2 * ESTACK - o <= STK ->
getr regsT 3 = w64 (as_gp B) -> getr regsT 4 = w64 (as_tp B) -> getr regsT 1 = raw -> YK0s.ret_ok raw ->
src_ok SEGS W regsT memT x n -> src_ok SEGS W regsT memT y n ->
(forall a, x <= a < x + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
(forall a, y <= a < y + n -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o)) ->
amem_range x n -> amem_range y n ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF x n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) x n) ->
range_addressable (aview SEGS (w_H W) memT) SHADOW_OFF y n -> (0 < n -> shadow_hull_vis (aview SEGS (w_H W) memT) y n) ->
SRr SEGS W (mkCfg (mkst regsT (Z_to_bv 64 pc) memT (seg_rom SEGS)) mdc)
(fun W2 c2 => W2 = W /\ exists regs2 mem2 md2 (v : word),
 c2 = mkCfg (mkst regs2 raw mem2 (seg_rom SEGS)) md2 /\
 @ajournal_gx _ SK SEGS B G XO OUT STK sp0 FP ly S W0 mem md own lyc Sc W mem2 md2 k /\
 aregs_preserved regsT regs2 /\ getr regs2 10 = v /\
 (v = w64 0 <-> forall i, 0 <= i < n -> aview SEGS (w_H W) memT (x + i) = aview SEGS (w_H W) memT (y + i)) /\
 (forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 + o - 2 * ESTACK <= a < sp0 + o) -> aview SEGS (w_H W) mem2 a = aview SEGS (w_H W) memT a) /\
 (forall a, apresent (w_H W) memT a -> apresent (w_H W) mem2 a)).
Proof.
intros pc ABC G XO OUT W regsT memT STK sp0 FP ly S W0 mem md own lyc Sc mdc k x y n o raw HG HX16 HJ.
intros Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hsx Hsy Hbx Hby Hmx Hmy Hrx Hhx Hry Hhy.
eapply SRr_mono.
{ exact (aj_bcmp_gx_at_x B [] ARi LX pc (proj2 (abcmp_realizes_x_AR pc) ABC) G XO OUT W regsT memT STK sp0 FP ly S [] W0 mem md own lyc Sc [] mdc k x y n o raw
    HG HX16 (proj2 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W memT mdc k) HJ)
    Ha0 Ha1 Ha2 Hn Hx0 Hxn Hy0 Hyn Hsp Hal Hneg Hbud Hgp Htp Hra Hraw Hsx Hsy Hbx Hby Hmx Hmy Hrx Hhx Hry Hhy). }
cbv beta. intros W2 c2 _ (-> & regs2 & mem2 & md2 & v & Hc & HJ2 & Hrest).
split; [reflexivity|]. exists regs2, mem2, md2, v. split; [exact Hc|].
split; [exact (proj1 (ajournal_gx_x_AR SEGS B G XO OUT STK sp0 FP ly S [] W0 mem md own lyc Sc [] W mem2 md2 k) HJ2) | exact Hrest].
Qed.
End br.

(* THE ARi0 BRIDGES (a Theorem Labs lane's HP0 ruling: an AR walk is re-derived from its generic twin at ARx := ARi0 = AR /\
   Hp = []). Each site contract of W_sites.v gives its twin at ARi0: the pre ecall_pre_x at ARi0 gives the AR pre
   (the first conjunct's AR), the AR contract runs, and the post's ARi0 is rebuilt at the pre's Hp, which is []. *)
Section br0.
Variable B : asyms.
#[local] Abbreviation ARi0 := (W_journal_x.ARi0 SEGS B).
(* the posts and the snprintf pre *)
Lemma aentry_post_x_of_AR0 : forall stk ly S Hp W regs mem md Wr Pr W' c', Hp = [] ->
aentry_post B stk ly S W regs mem md Wr Pr W' c' -> aentry_post_x ARi0 stk ly S Hp W regs mem md Wr Pr W' c'.
Proof.
intros stk ly S Hp W regs mem md Wr Pr W' c' HP (EW & regs' & mem' & md' & Hc & HAR & HR). split; [exact EW|].
exists regs', mem', md'. split; [exact Hc|]. split; [exact (conj HAR HP) | exact HR].
Qed.
Lemma art_post_x_of_AR0 : forall stk ly S Hp W regs mem md E Q W' c', Hp = [] ->
art_post B stk ly S W regs mem md E Q W' c' -> art_post_x ARi0 stk ly S Hp W regs mem md E Q W' c'.
Proof.
intros stk ly S Hp W regs mem md E Q W' c' HP (EW & regs' & mem' & md' & Hc & HAR & HR). split; [exact EW|].
exists regs', mem', md'. split; [exact Hc|]. split; [exact (conj HAR HP) | exact HR].
Qed.
Lemma ecall_pre_stk_x_of_AR0 : forall stk ly S W regs mem md,
ecall_pre_stk B stk ly S W regs mem md -> ecall_pre_stk_x B ARi0 stk ly S [] W regs mem md.
Proof. intros stk ly S W regs mem md ((H1 & Hr) & Hs). exact (conj (conj (conj H1 eq_refl) Hr) Hs). Qed.
Lemma ecall_pre_stk_x_ARi0_to_AR : forall stk ly S Hp W regs mem md,
ecall_pre_stk_x B ARi0 stk ly S Hp W regs mem md -> ecall_pre_stk B stk ly S W regs mem md.
Proof. intros stk ly S Hp W regs mem md (((H1 & _) & Hr) & Hs). exact (conj (conj H1 Hr) Hs). Qed.
(* the site contracts *)
Lemma amemmove_realizes_x_of_AR0 : forall pc, amemmove_realizes B pc -> amemmove_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md d x n ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md d x n); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma alock_realizes_x_of_AR0 : forall pc, alock_realizes B pc -> alock_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md A tb ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md A tb); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma aunlock_realizes_x_of_AR0 : forall pc, aunlock_realizes B pc -> aunlock_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md A ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md A); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma aerrno_realizes_x_of_AR0 : forall pc, aerrno_realizes B pc -> aerrno_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md ((HAR & HP) & Hr).
eapply SRr_mono; [exact (H ly S W regs mem md (conj HAR Hr))|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma astrncmp_realizes_x_of_AR0 : forall pc, astrncmp_realizes B pc -> astrncmp_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md x y n kx ky ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md x y n kx ky); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma astrcmp_realizes_x_of_AR0 : forall pc, astrcmp_realizes B pc -> astrcmp_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md x y kx ky ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md x y kx ky); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma astrrchr_realizes_x_of_AR0 : forall pc, astrrchr_realizes B pc -> astrrchr_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md x c k ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md x c k); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma amemcpy_same_realizes_x_of_AR0 : forall pc, amemcpy_same_realizes B pc -> amemcpy_same_realizes_x B ARi0 pc.
Proof.
intros pc H ly S Hp W regs mem md d n ((HAR & HP) & Hr). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md d n); [exact (conj HAR Hr) | eassumption ..]|].
intros W' c' _ HQ. exact (aentry_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
Lemma asnprintf_realizes_x_of_AR0 : forall pc gotw guard,
asnprintf_realizes B pc gotw guard -> asnprintf_realizes_x B ARi0 pc gotw guard.
Proof.
intros pc gotw guard H ly S Hp W regs mem md d n f fmt ps args T Hg (((HAR & HP) & Hr) & Hstk). intros.
eapply SRr_mono; [eapply (H ly S W regs mem md d n f fmt ps args T); [exact Hg | exact (conj (conj HAR Hr) Hstk) | eassumption ..]|].
intros W' c' _ HQ. exact (art_post_x_of_AR0 _ _ _ _ _ _ _ _ _ _ _ _ HP HQ).
Qed.
End br0.
End b.
End a.

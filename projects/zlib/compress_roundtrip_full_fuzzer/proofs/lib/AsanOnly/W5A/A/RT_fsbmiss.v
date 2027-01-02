(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(*             ,                   (the RTB lifts,           /       ).  NEW.  r4         the BOX form.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   r6        (           ): drv_miss (the driver constants, AF_DRV (a)) joins fsb_miss_pair / fsb_miss / fsb_cell;
   fsb_box is r5's box, which the bridge reads.
   The footprint condition the RTB bridge (W5AB/RTB_carry) reads, at the A level so the A runtime's walks (W5A) can
   state it without the product runtime.
   - [fsb_miss L W]: W misses the CLASS-5 BOX, the only cells the bridge reads: the class-5 hint word [FSB+40, +8), its
     flags [FSB+35840, +512), its frames [FSB+0x509000, +0x100000) and their shadow [shad FSB +        , +0x20000)
     (g-residue's W5box plus the hint). The box sits at least         inside both ends of the FSB grant's shadow, so a
     page-rounded footprint next to the grant (a reveal's or an unmap's shadow pages) cannot reach it.
   - [fsb_miss_pair L W]: W misses the whole grant and its whole shadow (r1's form); the region lemmas (RT_fsbgeo)
     prove this one, and [fsb_miss_of_pair] converts.
   - [fsb_keep L m m']: the box's cells are unchanged (            's names and keep form,       ).
   Stated with Frame's disjoint_from, so a segment's set discharges it by cbn [disjoint_from] + lia. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells
  ubsan_halts.Lib.Step ubsan_halts.Lib.Arr ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Lemma dsj_sub : forall W a n b k, disjoint_from W a n -> a <= b -> b + k <= a + n -> disjoint_from W b k.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n b k H Hab Hk; [exact I|].
  destruct H as [H1 H2]. split; [lia| exact (IH a n b k H2 Hab Hk)].
Qed.

Lemma dsj_app2 : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  induction W1 as [|[lo hi] W1 IH]; cbn [app disjoint_from]; intros W2 a n H1 H2; [exact H2|].
  destruct H1 as [A B]. split; [exact A| exact (IH W2 a n B H2)].
Qed.

(** a set that some other set covers misses what that one misses *)
Lemma dsj_in : forall W' a n q, disjoint_from W' a n -> In q W' -> a + n <= fst q \/ snd q <= a.
Proof.
  induction W' as [|[lo hi] W' IH]; cbn [disjoint_from In]; intros a n q D Hq; [destruct Hq|].
  destruct D as (D1 & D2). destruct Hq as [<-|Hq]; [cbn [fst snd]; exact D1| exact (IH a n q D2 Hq)].
Qed.

Lemma dsj_covered : forall W W' a n, Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W ->
  disjoint_from W' a n -> disjoint_from W a n.
Proof.
  intros W W' a n HS D. induction HS as [|[lo hi] W0 (q & Hq & Q1 & Q2) _ IH]; cbn [disjoint_from]; [exact I|].
  split; [|exact IH]. pose proof (dsj_in W' a n q D Hq) as X. cbn [fst snd] in Q1, Q2. lia.
Qed.

(** ** r6 (           ;                     /       , AF_DRV route (a)): the driver constants join the box.
    drv_consts (D_defs) reads 4 GOT / stderr cells (STDERR_VAR +8; GOT_STDERR and GOT_LLVMINIT, adjacent, +16;
    GOT_SSP +8) and, through acc, the SHADOW bytes of S_SHORT .. +31 and S_OVER .. +31 (5 shadow bytes each). A footprint
    that misses all of them keeps drv_consts ([fsb_drv_keep], [fsb_drv_keep_k]). The two shadow windows are concrete
    numbers (the two DRV_SH constants), so no region proof meets a constant divided by 8 (lia in those files' world
    refuses it). *)
(* [A14 build a8p3] carry mis-moves undone here: the FSB frames' shadow window is shad FSB +          / 8 = +        
   to +          / 8 = +         (the carry had made them         /        ), and 11571200 / 8 = 1449216 (made
   1449472); the image bounds         /         are real 1.4 addresses and stay.
   The 1.4 driver buffers (W5A/A/D_defs) are S_SHORT         =        and S_OVER         =      ,
   so their shadow windows start at SHB + 16191 and SHB + 11022; the carry had moved DRV_SH_OVER (and S_* in the
   proof) but not DRV_SH_SHORT or the window bounds. *)
Definition DRV_SH_OVER : Z := 2147461902.
Definition DRV_SH_SHORT : Z := (symaddr (shad (RtSymsA.sec_rodata + 0xf6b2))).

Lemma drv_shad_win : forall a w i, (a = S_SHORT /\ w = DRV_SH_SHORT \/ a = S_OVER /\ w = DRV_SH_OVER) -> 0 <= i < 31 ->
  w <= shad (a + i) < w + 5.
Proof.
  intros a w i [(-> & ->)|(-> & ->)] Hi; unfold shad, SHB, S_SHORT, S_OVER, DRV_SH_SHORT, DRV_SH_OVER.
  - assert (L1 : (symaddr ((RtSymsA.sec_rodata + 0xf6b2) / 8)) <= ((symaddr (RtSymsA.sec_rodata + 0xf6b2)) + i) / 8) by (apply Z.div_le_lower_bound; lia).
    assert (U1 : ((symaddr (RtSymsA.sec_rodata + 0xf6b2)) + i) / 8 < (symaddr ((RtSymsA.sec_rodata + 0xf6b2) / 8 + 5))) by (apply Z.div_lt_upper_bound; lia).
    clear Hi. set (q := ((symaddr (RtSymsA.sec_rodata + 0xf6b2)) + i) / 8) in *. clearbody q. lia.
  - assert (L1 : 11022 <= (88181 + i) / 8) by (apply Z.div_le_lower_bound; lia).
    assert (U1 : (88181 + i) / 8 < 11027) by (apply Z.div_lt_upper_bound; lia).
    clear Hi. set (q := (88181 + i) / 8) in *. clearbody q. lia.
Qed.

(* r-cmp (       ,           s1, form (Y)): drv_consts also carries the bcmp cells (D_defs.cmp_cells: CMP_REALS +16,
   CMP_FLAGS +2), so a footprint that keeps drv_consts must miss them too.  They sit ABOVE the cells' old span
   [       ,        ) and BELOW the two shadow windows; the image zones the runtime writes (IZ, from INST =        )
   lie between CMP_REALS + 16 and CMP_FLAGS, so an interval there needs [cmp_apart] stated, not derived. *)
Notation cmp_apart lo hi := ((hi <= CMP_REALS \/ CMP_REALS + 16 <= lo) /\ (hi <= CMP_FLAGS \/ CMP_FLAGS + 2 <= lo))
  (only parsing).
(** the image-cell premise of the interval lemmas: below the cells' span, or above it AND apart from the bcmp cells
    (r-cmp: a premise's right arm gained the conjunct; the callers' lia reads it, the numerals are notations) *)
Notation img_apart lo hi := (hi <= (symaddr Symbols.Asan.s_stderr) \/ (0xbf2c8 <= lo /\ cmp_apart lo hi)) (only parsing).

Definition drv_miss (W : list ivl) : Prop :=
  disjoint_from W STDERR_VAR 8 /\ disjoint_from W GOT_STDERR 16 /\ disjoint_from W GOT_SSP 8
  /\ disjoint_from W DRV_SH_SHORT 5 /\ disjoint_from W DRV_SH_OVER 5
  /\ disjoint_from W CMP_REALS 16 /\ disjoint_from W CMP_FLAGS 2.

Lemma drv_miss_nil : drv_miss [].
Proof. repeat split; exact I. Qed.

Lemma drv_miss_app : forall W1 W2, drv_miss W1 -> drv_miss W2 -> drv_miss (W1 ++ W2).
Proof.
  intros W1 W2 (A1 & B1 & C1 & D1 & E22 & F1 & G1) (A2 & B2 & C2 & D2 & E2 & F2 & G2).
  split; [apply dsj_app2; assumption|]. split; [apply dsj_app2; assumption|].
  split; [apply dsj_app2; assumption|]. split; [apply dsj_app2; assumption|].
  split; [apply dsj_app2; assumption|]. split; apply dsj_app2; assumption.
Qed.

(** one interval: clear of the cells' span [       ,        ), of the two shadow windows' span, and (r-cmp) of the
    bcmp cells *)
Lemma drv_miss_cons : forall lo hi W, img_apart lo hi ->
  (hi <= DRV_SH_OVER \/ DRV_SH_SHORT + 5 <= lo) -> drv_miss W -> drv_miss ((lo, hi) :: W).
Proof.
  intros lo hi W H1 H2 (A & B & C & D & E & F & G). unfold drv_miss. cbn [disjoint_from].
  unfold DRV_SH_OVER, DRV_SH_SHORT, STDERR_VAR, GOT_STDERR, GOT_SSP in *.
  split; [split; [clear - H1; lia| exact A]|]. split; [split; [clear - H1; lia| exact B]|].
  split; [split; [clear - H1; lia| exact C]|].
  split; [split; [clear - H2; lia| exact D]|]. split; [split; [clear - H2; lia| exact E]|].
  split; [split; [clear - H1; lia| exact F]| split; [clear - H1; lia| exact G]].
Qed.

Lemma drv_miss_sub : forall W W', Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W ->
  drv_miss W' -> drv_miss W.
Proof.
  intros W W' HS (A & B & C & D & E & F & G).
  split; [exact (dsj_covered W W' _ _ HS A)|]. split; [exact (dsj_covered W W' _ _ HS B)|].
  split; [exact (dsj_covered W W' _ _ HS C)|]. split; [exact (dsj_covered W W' _ _ HS D)|].
  split; [exact (dsj_covered W W' _ _ HS E)|]. split; [exact (dsj_covered W W' _ _ HS F)| exact (dsj_covered W W' _ _ HS G)].
Qed.

(** ** the whole-pair form (the region lemmas prove this one); r6: plus drv_miss *)

Definition fsb_miss_pair (L : layoutA) (W : list ivl) : Prop :=
  disjoint_from W (l_FSB L) kFakeStackSize /\ disjoint_from W (shad (l_FSB L)) (kFakeStackSize / 8) /\ drv_miss W.

Lemma fsb_miss_pair_nil : forall L, fsb_miss_pair L [].
Proof. intros L. split; [exact I|]. split; [exact I| exact drv_miss_nil]. Qed.

Lemma fsb_miss_pair_app : forall L W1 W2, fsb_miss_pair L W1 -> fsb_miss_pair L W2 -> fsb_miss_pair L (W1 ++ W2).
Proof.
  intros L W1 W2 (A1 & B1 & D1) (A2 & B2 & D2).
  split; [apply dsj_app2; assumption|]. split; [apply dsj_app2; assumption| exact (drv_miss_app _ _ D1 D2)].
Qed.

Lemma fsb_miss_pair_cons : forall L lo hi W,
  (l_FSB L + kFakeStackSize <= lo \/ hi <= l_FSB L) ->
  (shad (l_FSB L) + kFakeStackSize / 8 <= lo \/ hi <= shad (l_FSB L)) ->
  img_apart lo hi -> (hi <= DRV_SH_OVER \/ DRV_SH_SHORT + 5 <= lo) ->
  fsb_miss_pair L W -> fsb_miss_pair L ((lo, hi) :: W).
Proof.
  intros L lo hi W H1 H2 H3 H4 (A & B & D).
  split; [cbn [disjoint_from]; split; assumption|]. split; [cbn [disjoint_from]; split; assumption|].
  exact (drv_miss_cons lo hi W H3 H4 D).
Qed.

Lemma fsb_miss_pair_sub : forall L W W', Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W ->
  fsb_miss_pair L W' -> fsb_miss_pair L W.
Proof.
  intros L W W' HS (A & B & D).
  split; [exact (dsj_covered W W' _ _ HS A)|]. split; [exact (dsj_covered W W' _ _ HS B)| exact (drv_miss_sub W W' HS D)].
Qed.

(** ** the box form; r6: [fsb_box] is r5's box (the class-5 cells, what the bridge reads), [fsb_miss] adds drv_miss *)

Definition fsb_box (L : layoutA) (W : list ivl) : Prop :=
  disjoint_from W (l_FSB L + 40) 8 /\ disjoint_from W (l_FSB L + 35840) 512
  /\ disjoint_from W (l_FSB L + 0x509000) 0x100000 /\ disjoint_from W (shad (l_FSB L) + 0xa1200) 0x20000.

Lemma fsb_box_nil : forall L, fsb_box L [].
Proof. intros L. split; [exact I|]. split; [exact I|]. split; exact I. Qed.

Lemma fsb_box_app : forall L W1 W2, fsb_box L W1 -> fsb_box L W2 -> fsb_box L (W1 ++ W2).
Proof.
  intros L W1 W2 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2).
  split; [apply dsj_app2; assumption|]. split; [apply dsj_app2; assumption|]. split; apply dsj_app2; assumption.
Qed.

Lemma fsb_box_sub : forall L W W', Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W ->
  fsb_box L W' -> fsb_box L W.
Proof.
  intros L W W' HS (A & B & C & D).
  split; [exact (dsj_covered W W' _ _ HS A)|]. split; [exact (dsj_covered W W' _ _ HS B)|].
  split; [exact (dsj_covered W W' _ _ HS C)| exact (dsj_covered W W' _ _ HS D)].
Qed.

Definition fsb_miss (L : layoutA) (W : list ivl) : Prop := fsb_box L W /\ drv_miss W.

Lemma fsb_miss_nil : forall L, fsb_miss L [].
Proof. intros L. exact (conj (fsb_box_nil L) drv_miss_nil). Qed.

Lemma fsb_miss_app : forall L W1 W2, fsb_miss L W1 -> fsb_miss L W2 -> fsb_miss L (W1 ++ W2).
Proof. intros L W1 W2 (A1 & D1) (A2 & D2). exact (conj (fsb_box_app L W1 W2 A1 A2) (drv_miss_app W1 W2 D1 D2)). Qed.

Lemma fsb_miss_sub : forall L W W', Forall (fun p => exists q, In q W' /\ fst q <= fst p /\ snd p <= snd q) W ->
  fsb_miss L W' -> fsb_miss L W.
Proof. intros L W W' HS (A & D). exact (conj (fsb_box_sub L W W' HS A) (drv_miss_sub W W' HS D)). Qed.

Lemma fsb_miss_box : forall L W, fsb_miss L W -> fsb_box L W.
Proof. intros L W (A & _). exact A. Qed.

Lemma fsb_miss_of_pair : forall L W, fsb_miss_pair L W -> fsb_miss L W.
Proof.
  intros L W (A & B & D). split; [|exact D]. unfold kFakeStackSize in A, B. change (11571200 / 8) with 1446400 in B.
  split; [apply (dsj_sub W _ _ _ _ A); lia|]. split; [apply (dsj_sub W _ _ _ _ A); lia|].
  split; [apply (dsj_sub W _ _ _ _ A); lia| apply (dsj_sub W _ _ _ _ B); lia].
Qed.

(** footprints compose along a run *)
Lemma outside_app_l : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; cbn [app outside]; intros W2 x H; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

Lemma munch_app_trans : forall W1 W2 (m0 m1 m2 : word -> option byte),
  munch W1 m0 m1 -> munch W2 m1 m2 -> munch (W1 ++ W2) m0 m2.
Proof.
  intros W1 W2 m0 m1 m2 H1 H2 x Hx. destruct (outside_app_l W1 W2 _ Hx) as [A B]. rewrite (H2 x B). exact (H1 x A).
Qed.

(** the footprint conjunct as one predicate (the sec front's bpre / bfacts carry it next to their client
    preservation; one name keeps the replayed records' edit to a single application) *)
Definition fsb_fpS (S : rtsA) (m m' : word -> option byte) : Prop :=
  exists W, munch W m m' /\ fsb_miss (lay S) W.

(** ** the keep form (            's drain invariant): the box's cells are unchanged *)
(** r6: a driver-constant cell or shadow byte (drv_miss's five ranges); named fsb_drv_cell because D_defs has its
    own drv_cell (the driver's errno / guard / read stage / init flag cells) *)
Definition fsb_drv_cell (x : Z) : Prop :=
  (STDERR_VAR <= x < STDERR_VAR + 8) \/ (GOT_STDERR <= x < GOT_STDERR + 16) \/ (GOT_SSP <= x < GOT_SSP + 8)
  \/ (DRV_SH_SHORT <= x < DRV_SH_SHORT + 5) \/ (DRV_SH_OVER <= x < DRV_SH_OVER + 5)
  (* r-cmp: the bcmp cells *)
  \/ (CMP_REALS <= x < CMP_REALS + 16) \/ (CMP_FLAGS <= x < CMP_FLAGS + 2).

Definition fsb_cell (L : layoutA) (x : Z) : Prop :=
  (l_FSB L + 40 <= x < l_FSB L + 48) \/ (l_FSB L + 35840 <= x < l_FSB L + 36352)
  \/ (l_FSB L + 0x509000 <= x < l_FSB L + 0x609000) \/ (shad (l_FSB L) + 0xa1200 <= x < shad (l_FSB L) + 0xc1200)
  \/ fsb_drv_cell x.

(** r6: a class-5 box cell is a cell (keep_to_munch reads the box only) *)
Lemma fsb_cell_box : forall L x,
  (l_FSB L + 40 <= x < l_FSB L + 48) \/ (l_FSB L + 35840 <= x < l_FSB L + 36352)
  \/ (l_FSB L + 0x509000 <= x < l_FSB L + 0x609000) \/ (shad (l_FSB L) + 0xa1200 <= x < shad (l_FSB L) + 0xc1200) ->
  fsb_cell L x.
Proof.
  intros L x H. unfold fsb_cell.
  destruct H as [H|[H|[H|H]]]; [left| right; left| right; right; left| right; right; right; left]; exact H.
Qed.

Definition fsb_keep (L : layoutA) (m m' : word -> option byte) : Prop :=
  forall a : word, fsb_cell L (bv_unsigned a) -> m' a = m a.

Lemma fsb_keep_refl : forall L m, fsb_keep L m m.
Proof. intros L m a _. reflexivity. Qed.

Lemma fsb_keep_trans : forall L m1 m2 m3, fsb_keep L m1 m2 -> fsb_keep L m2 m3 -> fsb_keep L m1 m3.
Proof. intros L m1 m2 m3 H1 H2 a Ha. rewrite (H2 a Ha). exact (H1 a Ha). Qed.

Lemma fsb_keep_munch : forall L W m m', munch W m m' -> fsb_miss L W -> fsb_keep L m m'.
Proof.
  intros L W m m' MU ((A & B & C & D) & (E22 & E2 & E3 & E4 & E5 & E6 & E1)) a [H|[H|[H|[H|H]]]]; apply MU.
  - apply (disjoint_outside W (l_FSB L + 40) 8); [exact A| lia].
  - apply (disjoint_outside W (l_FSB L + 35840) 512); [exact B| lia].
  - apply (disjoint_outside W (l_FSB L + 0x509000) 0x100000); [exact C| lia].
  - apply (disjoint_outside W (shad (l_FSB L) + 0xa1200) 0x20000); [exact D| lia].
  - destruct H as [H|[H|[H|[H|[H|[H|H]]]]]].
    + apply (disjoint_outside W STDERR_VAR 8); [exact E22| lia].
    + apply (disjoint_outside W GOT_STDERR 16); [exact E2| lia].
    + apply (disjoint_outside W GOT_SSP 8); [exact E3| lia].
    + apply (disjoint_outside W DRV_SH_SHORT 5); [exact E4| lia].
    + apply (disjoint_outside W DRV_SH_OVER 5); [exact E5| lia].
    + apply (disjoint_outside W CMP_REALS 16); [exact E6| lia].
    + apply (disjoint_outside W CMP_FLAGS 2); [exact E1| lia].
Qed.

(** r6: the driver constants survive a run whose footprint misses them (MALLC / FREEC / FRN's frame line under
    AF_DRV (a);             's RTB_drv.drv_keep is superseded by these, his        note) *)
Lemma fsb_drv_keep : forall W (m m' : word -> option byte), munch W m m' -> drv_miss W -> drv_consts m -> drv_consts m'.
Proof.
  intros W m m' MU (A & B & C & D & E & F & G) ((S1 & S2) & GS & GL & AS & AO & (CF & CR)).
  assert (B1 : disjoint_from W GOT_STDERR 8) by (apply (dsj_sub W _ _ _ _ B); lia).
  assert (B2 : disjoint_from W GOT_LLVMINIT 8) by (apply (dsj_sub W _ _ _ _ B); unfold GOT_LLVMINIT, GOT_STDERR; lia).
  unfold drv_consts, stderr_cells.
  refine (conj (conj _ _) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - exact (ro_cells_transport asegs W m m' GOT_STDERR _ S1 MU B1).
  - exact (ro_cells_transport asegs W m m' STDERR_VAR _ S2 MU A).
  - exact (ro_cells_transport asegs W m m' GOT_SSP _ GS MU C).
  - exact (ro_cells_transport asegs W m m' GOT_LLVMINIT _ GL MU B2).
  - intros i Hi. destruct (AS i Hi) as (b & Hb & Hok). exists b. split; [|exact Hok].
    apply (bytes_at_transport asegs W m m' _ [b] Hb MU). change (Z.of_nat (length [b])) with 1.
    pose proof (drv_shad_win S_SHORT DRV_SH_SHORT i (or_introl (conj eq_refl eq_refl)) Hi) as (W1 & W2).
    apply (dsj_sub W _ _ _ _ D); lia.
  - intros i Hi. destruct (AO i Hi) as (b & Hb & Hok). exists b. split; [|exact Hok].
    apply (bytes_at_transport asegs W m m' _ [b] Hb MU). change (Z.of_nat (length [b])) with 1.
    pose proof (drv_shad_win S_OVER DRV_SH_OVER i (or_intror (conj eq_refl eq_refl)) Hi) as (W1 & W2).
    apply (dsj_sub W _ _ _ _ E); lia.
  - (* r-cmp: the bcmp cells *)
    exact (ro_cells_transport asegs W m m' CMP_FLAGS _ CF MU G).
  - exact (ro_cells_transport asegs W m m' CMP_REALS _ CR MU F).
Qed.

Lemma fsb_drv_keep_k : forall L (m m' : word -> option byte), fsb_keep L m m' -> drv_consts m -> drv_consts m'.
Proof.
  intros L m m' KP DC.
  (* r-cmp: the write set's gaps are the cells' ranges, CMP_REALS and CMP_FLAGS between GOT_SSP and DRV_SH_OVER *)
  set (W := [(0, STDERR_VAR); (STDERR_VAR + 8, GOT_STDERR); (GOT_STDERR + 16, GOT_SSP); (GOT_SSP + 8, CMP_REALS);
             (CMP_REALS + 16, CMP_FLAGS); (CMP_FLAGS + 2, DRV_SH_OVER);
             (DRV_SH_OVER + 5, DRV_SH_SHORT); (DRV_SH_SHORT + 5, 2 ^ 64)]).
  assert (MU : munch W m m').
  { intros x Hx. unfold W in Hx. cbn [outside] in Hx. destruct Hx as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & _).
    apply KP. unfold fsb_cell, fsb_drv_cell. right; right; right; right.
    pose proof (bv_unsigned_in_range 64 x) as Rx. unfold bv_modulus in Rx.
    unfold STDERR_VAR, GOT_STDERR, GOT_SSP, DRV_SH_OVER, DRV_SH_SHORT in *.
    clear - X1 X2 X3 X4 X5 X6 X7 X8 Rx. lia. }
  apply (fsb_drv_keep W m m' MU); [|exact DC].
  unfold drv_miss, W, STDERR_VAR, GOT_STDERR, GOT_SSP, DRV_SH_OVER, DRV_SH_SHORT.
  cbn [disjoint_from]. clear KP DC MU W. repeat split; lia.
Qed.

(** ** a run that may unmap a set G (free's release): writability is kept outside G. The body is free's wmono_out
    (RT_drain_ldefs), word for word, so either name converts to the other. *)
Definition wmono_off (G : list ivl) (m m' : word -> option byte) : Prop :=
  forall x : word, wview asegs m x <> None -> outside G (bv_unsigned x) -> wview asegs m' x <> None.

Lemma wmono_off_nil : forall (m m' : word -> option byte), wmono asegs m m' -> wmono_off [] m m'.
Proof. intros m m' H x Hx _. exact (H x Hx). Qed.

Lemma wr_at_transport_off : forall G (m m' : word -> option byte) A n,
  wr_at asegs m A n -> wmono_off G m m' -> disjoint_from G A n -> wr_at asegs m' A n.
Proof.
  intros G m m' A n (Ha & Hn & H) Hw Hd. split; [exact Ha|]. split; [exact Hn|].
  intros i Hi. apply Hw; [exact (H i Hi)|]. rewrite wa_unsigned by lia.
  apply (disjoint_outside G A n); [exact Hd| lia].
Qed.

Lemma rw_cells_transport_off : forall G W (m m' : word -> option byte) A cs,
  rw_cells asegs m A cs -> munch W m m' -> wmono_off G m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> disjoint_from G A (Z.of_nat (cells_size cs)) ->
  rw_cells asegs m' A cs.
Proof.
  intros G W m m' A cs [[Hwf Hb] Hw] Hm Ho Hd Hg. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb | exact Hm |]. rewrite cells_bytes_length by assumption. exact Hd.
  - exact (wr_at_transport_off G m m' A _ Hw Ho Hg).
Qed.

Lemma u8arr_transport_off : forall G W (m m' : word -> option byte) A bs,
  u8arr asegs m A bs -> munch W m m' -> wmono_off G m m' ->
  disjoint_from W A (Z.of_nat (length bs)) -> disjoint_from G A (Z.of_nat (length bs)) -> u8arr asegs m' A bs.
Proof.
  intros G W m m' A bs [Hb Hw] MU Ho Hd Hg. split.
  - eapply bytes_at_transport; [exact Hb | exact MU | exact Hd].
  - exact (wr_at_transport_off G m m' A _ Hw Ho Hg).
Qed.

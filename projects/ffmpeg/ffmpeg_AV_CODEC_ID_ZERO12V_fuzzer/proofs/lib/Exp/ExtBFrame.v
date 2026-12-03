(* Experiment 7 (harness-structures): the frame condition through ExtB's executor.
   ExtBLoop's run/explore/loop soundness lemmas return st_okB of the end state but drop what the per-step lemmas know
   about memory outside the state's regions (ExtBSnd.step_shape, StepX.sym_stepX_sound's frame_of).  Here:
     outB E sk xbs a   a lies outside every region extent [base+lo, base+hi) of the skeleton sk and outside every
                       extent region [lo, hi) in xbs (under the environment E);
     frameS E sk xbs m m'  memory is unchanged at every such address;
   and the frame-carrying versions of the step (stepB_frame), the run (run_stopsB_frame) and the exploration
   (exploreB_frame).  Skeleton and extent bounds are preserved by every step, and the environment changes only at
   atoms above the state's floor, so the frame is stated over the INITIAL state's skeleton and bounds and the INITIAL
   environment (sk_lt: their atoms lie below the floor). *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Definition sk_t := (option nat * Z * Z * Z * Z)%type.
Definition outB (E : env) (sk : list sk_t) (xbs : list (lin * lin)) (a : Z) : Prop :=
  (forall t, In t sk -> let '(b, _, _, wl, wh) := t in ~ (base_val E b + wl <= a < base_val E b + wh)) /\
  (forall p, In p xbs -> ~ (lden E (fst p) <= a < lden E (snd p))).
Definition frameS (E : env) (sk : list sk_t) (xbs : list (lin * lin)) (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> outB E sk xbs a -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Definition sk_lt (k : nat) (sk : list sk_t) (xbs : list (lin * lin)) : bool :=
  forallb (fun t => let '(b, _, _, _, _) := t in obase_lt k b) sk && forallb (fun p => lin_lt k (fst p) && lin_lt k (snd p)) xbs.
Definition skB (s : bx) : list sk_t := skeleton (ss_mem (bss s)).
Definition xbB (s : bx) : list (lin * lin) := map xb (xs_rs (bxx s)).

Lemma frameS_refl : forall E sk xbs m, frameS E sk xbs m m.
Proof. intros E sk xbs m a _ _. reflexivity. Qed.
Lemma frameS_trans : forall E sk xbs m1 m2 m3, frameS E sk xbs m1 m2 -> frameS E sk xbs m2 m3 -> frameS E sk xbs m1 m3.
Proof. intros E sk xbs m1 m2 m3 A B a Ha Ho. rewrite (B a Ha Ho). exact (A a Ha Ho). Qed.
Lemma outB_agree : forall k E E' sk xbs a, env_agree k E E' -> sk_lt k sk xbs = true -> outB E sk xbs a -> outB E' sk xbs a.
Proof.
intros k E E' sk xbs a HA H [O1 O2]. unfold sk_lt in H. apply andb_prop in H as [H1 H2]. rewrite forallb_forall in H1, H2.
split.
- intros [[[[b lo] hi] wl] wh] Ht. pose proof (H1 _ Ht) as Hb. cbn in Hb. pose proof (O1 _ Ht) as O. cbn in O.
  rewrite (base_val_agree k E E' b HA Hb). exact O.
- intros p Hp. pose proof (H2 _ Hp) as Hl. apply andb_prop in Hl as [L1 L2]. pose proof (O2 _ Hp) as O.
  rewrite (lden_agree k E E' _ HA L1), (lden_agree k E E' _ HA L2). exact O.
Qed.
Lemma frameS_agree : forall k E E' sk xbs m m', env_agree k E E' -> sk_lt k sk xbs = true ->
  frameS E' sk xbs m m' -> frameS E sk xbs m m'.
Proof. intros k E E' sk xbs m m' HA H F a Ha Ho. exact (F a Ha (outB_agree k E E' sk xbs a HA H Ho)). Qed.

(* the region and extent lists of a state, as the skeleton/bounds lists *)
Lemma outB_regions : forall E rs xs a, outB E (skeleton rs) (map xb xs) a ->
  ~ in_wrange E rs a /\ (forall y, In y xs -> ~ in_x E y a).
Proof.
intros E rs xs a [O1 O2]. split.
- intros (r & Hr & Hin). assert (Ht : In (skel r) (skeleton rs)) by (unfold skeleton; apply in_map; exact Hr).
  pose proof (O1 _ Ht) as O. unfold skel in O. cbn in O. exact (O Hin).
- intros y Hy Hin. assert (Hp : In (xb y) (map xb xs)) by (apply in_map; exact Hy).
  pose proof (O2 _ Hp) as O. unfold xb in O. cbn [fst snd] in O. unfold in_x in Hin. exact (O Hin).
Qed.

Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Lemma svcB : forall E s ms, st_okB segs E s ms -> ms_svc_pending ms = None.
Proof. intros E s ms (((_ & _ & Hp & _) & _) & _). exact Hp. Qed.

(* ---------- one plain step: memory unchanged outside the writable windows and the extent regions ---------- *)
Lemma stepE_wframe : forall E s s' ms, st_okFX segs E s ms -> sym_stepE segs tbl s = XRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\
    skeleton (ss_mem (sx_ss s')) = skeleton (ss_mem (sx_ss s)) /\ map xb (xs_rs (sx_x s')) = map xb (xs_rs (sx_x s)) /\
    (forall a, 0 <= a < 2 ^ 64 -> ~ in_wrange E (ss_mem (sx_ss s)) a -> (forall y, In y (xs_rs (sx_x s)) -> ~ in_x E y a) ->
       ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)).
Proof.
intros E [ss X] s' ms [HS HX] H. unfold sym_stepE in H. cbn [sx_ss sx_x] in *.
assert (P : plainE X (sym_stepX segs tbl ss) = XRun s' -> exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\
    skeleton (ss_mem (sx_ss s')) = skeleton (ss_mem ss) /\ map xb (xs_rs (sx_x s')) = map xb (xs_rs X) /\
    (forall a, 0 <= a < 2 ^ 64 -> ~ in_wrange E (ss_mem ss) a -> (forall y, In y (xs_rs X) -> ~ in_x E y a) ->
       ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a))).
{ intros H'. unfold plainE in H'. destruct (sym_stepX segs tbl ss) as [ss1|ss1|w] eqn:Hs; try discriminate.
  injection H' as <-. destruct (sym_stepX_sound segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hst & _ & Hfr).
  exists ms1. split; [exact Hst|]. cbn [sx_ss sx_x]. split; [exact (sym_stepX_skeleton segs tbl ss ss1 Hs)|]. split; [reflexivity|].
  intros a Ha Hn _. apply Hfr. rewrite unsigned_lit, zcanon_small by exact Ha. exact Hn. }
destruct (predict tbl ss) as [[[b off] n]|]; [|exact (P H)].
destruct (find_region (ss_mem ss) b off n); [exact (P H)|].
destruct (materialize X ss b off n) as [ss'|] eqn:Hmat; [|exact (P H)].
destruct (sym_stepX segs tbl ss') as [ss1|ss1|w] eqn:Hs; try discriminate.
destruct (ss_mem ss1) as [|W' rest] eqn:Hmem; [discriminate|].
destruct (xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X)) as [k|] eqn:Hk; [|discriminate].
injection H as <-.
destruct (materialize_ok segs E X ss ms b off n ss' HS HX Hmat) as (HS' & Hn & (z & Hm') & _).
destruct (sym_stepX_sound segs tbl Htbl E ss' ss1 ms HS' Hs) as (ms2 & Hst2 & HS2 & Hfr).
exists ms2. split; [exact Hst2|]. cbn [sx_ss sx_x strip ss_mem xs_rs].
pose proof (sym_stepX_skeleton segs tbl ss' ss1 Hs) as Hsk. rewrite Hmem, Hm' in Hsk. cbn [skeleton map] in Hsk.
injection Hsk as _ _ _ _ _ Hsk. split; [exact Hsk|]. split.
{ apply xb_replace. intros x. reflexivity. }
intros a Ha Hnr Hnx. apply Hfr. rewrite unsigned_lit, zcanon_small by exact Ha. rewrite Hm'.
intros (r & [<-|Hr] & Hin); [|exact (Hnr (ex_intro _ r (conj Hr Hin)))].
destruct (xfind_spec _ _ _ _ _ _ Hk) as (x & Hx & Hl1 & Hl2).
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). pose proof HX as (HF & _).
pose proof (lin_le_sound E _ _ _ _ HG HF Hl1) as L1. pose proof (lin_le_sound E _ _ _ _ HG HF Hl2) as L2.
rewrite !wlin_den in L1, L2. apply (Hnx x (nth_error_In _ _ Hx)). unfold in_x, win_region in *.
cbn [r_base r_wlo r_whi] in Hin. lia.
Qed.

(* ---------- one step ---------- *)
Lemma stepB_frame : forall E s s' ms, st_okB segs E s ms -> sym_stepB segs tbl s = BRun s' ->
  exists ms' E', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okB segs E' s' ms'
    /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s /\ skB s' = skB s /\ xbB s' = xbB s
    /\ frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms').
Proof.
intros E s s' ms HSB H.
destruct (sym_stepB_sound segs tbl Htbl E s s' ms HSB H) as (ms1 & E1 & Hst1 & HS1 & HA1 & Hfl1).
exists ms1, E1. split; [exact Hst1|]. split; [exact HS1|]. split; [exact HA1|]. split; [exact Hfl1|].
unfold sym_stepB in H.
assert (PL : plainB segs tbl s = BRun s' -> skB s' = skB s /\ xbB s' = xbB s /\ frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms1)).
{ intros Hp. unfold plainB in Hp. destruct (sym_stepE segs tbl (bx_e s)) as [e|e|w] eqn:Hs; try discriminate.
  injection Hp as <-.
  destruct (stepE_wframe E (bx_e s) e ms (proj1 HSB) Hs) as (ms2 & Hst2 & Hsk & Hxb & Hfr).
  rewrite Hst1 in Hst2. injection Hst2 as <-.
  unfold skB, xbB, bss, bxx. cbn [bx_e]. split; [exact Hsk|]. split; [exact Hxb|].
  intros a Ha Ho. destruct (outB_regions E _ _ a Ho) as [O1 O2]. exact (Hfr a Ha O1 O2). }
destruct (predictL tbl (bss s)) as [[[b off] n]|]; [|exact (PL H)].
destruct (find_region (ss_mem (bss s)) b off n); [exact (PL H)|].
destruct (dfind (ss_facts (bss s)) (lf_all (ss_facts (bss s)) (xs_le (bxx s))) (wlin b off) (wlin b (off + n)) (bx_d s)) as [x|] eqn:Hdf;
  [|exact (PL H)].
set (k := fresh s) in *.
destruct ((0 <? n) && (n <=? 8) && ss_atoms_ltF k (bss s) && b_atoms_lt k s && obase_lt k b) eqn:Hc; [|exact (PL H)].
repeat rewrite andb_true_iff in Hc. destruct Hc as ((((Hn0 & Hn8) & Hss) & Hba) & Hob).
apply Z.ltb_lt in Hn0. apply Z.leb_le in Hn8.
destruct (sym_stepX segs tbl (dwin_ss (bss s) b off n k)) as [ss1|ss1|w] eqn:Hst; try discriminate.
destruct (ss_mem ss1) as [|W' rest] eqn:Hmem; [discriminate|]. injection H as <-.
destruct (dwin_ok segs E s ms b off n x k HSB Hdf ltac:(lia) Hss Hba Hob) as (HS' & _).
set (E' := ewset E k (Z_to_bv 64 (dval E b off n x))) in *.
destruct (sym_stepX_sound segs tbl Htbl E' _ ss1 ms HS' Hst) as (ms2 & Hstep & _ & Hfr).
rewrite Hst1 in Hstep. injection Hstep as <-.
pose proof (sym_stepX_skeleton segs tbl _ ss1 Hst) as Hsk. rewrite Hmem in Hsk. cbn [dwin_ss ss_mem skeleton map] in Hsk.
injection Hsk as _ _ _ _ _ Hsk. change (map skel rest = map skel (ss_mem (bss s))) in Hsk.
fold (skeleton rest) (skeleton (ss_mem (bss s))) in Hsk.
unfold skB, xbB. cbn [bss bxx bx_e sx_ss sx_x strip ss_mem]. split; [exact Hsk|]. split; [reflexivity|].
(* the data window is not writable; the other regions' bases do not change under E' (their atoms lie below k) *)
assert (HAk : env_agree k E E') by apply env_agree_ewset.
unfold ss_atoms_ltF, ss_atoms_lt in Hss. repeat rewrite andb_true_iff in Hss. destruct Hss as (((( _ & Hm) & _) & _) & _).
intros a Ha Ho. apply Hfr. rewrite unsigned_lit, zcanon_small by exact Ha. intros (r & Hin & Hr). destruct Hin as [<-|Hin].
- cbn [dwin_region r_base r_wlo r_whi] in Hr. lia.
- destruct Ho as [O1 _]. assert (Ht : In (skel r) (skeleton (ss_mem (bss s)))) by (unfold skeleton; apply in_map; exact Hin).
  pose proof (O1 _ Ht) as O. unfold skel in O. cbn in O.
  unfold mem_atoms_lt in Hm. rewrite forallb_forall in Hm. pose proof (Hm r Hin) as Hr1. unfold region_atoms_lt in Hr1.
  apply andb_prop in Hr1 as [Hb _]. rewrite (base_val_agree k E E' _ HAk Hb) in Hr. exact (O Hr).
Qed.

(* ---------- a run, an exploration ---------- *)
Lemma run_stopsB_frame : forall fuel stops E s s' st ms, st_okB segs E s ms -> run_stopsB segs tbl fuel stops s = (s', st) ->
  st <> RS_ecall -> sk_lt (bx_fl s) (skB s) (xbB s) = true ->
  exists ms' E', msteps segs ms ms' /\ st_okB segs E' s' ms' /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s
    /\ skB s' = skB s /\ xbB s' = xbB s /\ frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms').
Proof.
induction fuel as [|fuel IH]; intros stops E s s' st ms HS H Hne Hlt; cbn [run_stopsB] in H.
- injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. apply frameS_refl.
- destruct (existsb (Z.eqb (ss_pc (bss s))) stops).
  { injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. apply frameS_refl. }
  destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs.
  + destruct (stepB_frame E s s1 ms HS Hs) as (ms1 & E1 & Hst & HS1 & HA1 & Hfl1 & Hsk1 & Hxb1 & Hfr1).
    rewrite <- Hfl1, <- Hsk1, <- Hxb1 in Hlt.
    destruct (IH stops E1 s1 s' st ms1 HS1 H Hne Hlt) as (ms' & E' & Hm & HS' & HA' & Hfl' & Hsk' & Hxb' & Hfr').
    exists ms', E'. split; [eapply mst_step; [ | exact Hst | exact Hm]; exact (svcB E s ms HS)|].
    split; [exact HS'|]. split; [rewrite Hfl1 in HA'; exact (env_agree_trans _ _ _ _ HA1 HA')|].
    split; [congruence|]. split; [congruence|]. split; [congruence|].
    rewrite Hsk1, Hxb1 in Hfr'. rewrite Hfl1, Hsk1, Hxb1 in Hlt.
    exact (frameS_trans _ _ _ _ _ _ Hfr1 (frameS_agree _ E E1 _ _ _ _ HA1 Hlt Hfr')).
  + injection H as <- <-. contradiction.
  + injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. apply frameS_refl.
Qed.

Lemma exploreB_frame : forall fuel stops d s leaves E ms, exploreB segs tbl fuel stops d s = Some leaves ->
  st_okB segs E s ms -> sk_lt (bx_fl s) (skB s) (xbB s) = true ->
  exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms' /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s
    /\ skB L = skB s /\ xbB L = xbB s /\ frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms').
Proof.
intros fuel stops d. induction d as [|d IH]; intros s leaves E ms H HS Hlt; cbn [exploreB] in H; [discriminate|].
assert (BR : forall s0 c a b ms0 E0, msteps segs ms ms0 -> st_okB segs E0 s0 ms0 -> env_agree (bx_fl s) E E0 -> bx_fl s0 = bx_fl s ->
  skB s0 = skB s -> xbB s0 = xbB s -> frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms0) ->
  match exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b)), exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b)) with
  | Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end = Some leaves ->
  exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms' /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s
    /\ skB L = skB s /\ xbB L = xbB s /\ frameS E (skB s) (xbB s) (ms_mem ms) (ms_mem ms')).
{ intros s0 c a b ms0 E0 H0 HS0 HA0 Hfl0 Hsk0 Hxb0 Hfr0 Hb.
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b))) as [l1|] eqn:H1; [|discriminate].
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b))) as [l2|] eqn:H2; [|discriminate].
  injection Hb as <-.
  assert (Hlt0 : forall c', sk_lt (bx_fl (add_condB s0 c')) (skB (add_condB s0 c')) (xbB (add_condB s0 c')) = true)
    by (intros c'; change (sk_lt (bx_fl s0) (skB s0) (xbB s0) = true); rewrite Hfl0, Hsk0, Hxb0; exact Hlt).
  apply (st_okB_branch segs E0 s0 ms0 _ c a b HS0); intros _ HSc.
  - destruct (IH _ _ E0 ms0 H1 HSc (Hlt0 _)) as (L & ms' & E' & HL & Hm & HL' & HA' & Hfl' & Hsk' & Hxb' & Hfr').
    exists L, ms', E'. split; [apply in_or_app; left; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl] in HA', Hfl'. change (skB (add_condB s0 (mkAC c a b))) with (skB s0) in Hsk', Hfr'.
    change (xbB (add_condB s0 (mkAC c a b))) with (xbB s0) in Hxb', Hfr'.
    split; [rewrite Hfl0 in HA'; exact (env_agree_trans _ _ _ _ HA0 HA')|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    apply (frameS_trans _ _ _ _ _ _ Hfr0). rewrite Hsk0, Hxb0 in Hfr'.
    exact (frameS_agree _ E E0 _ _ _ _ HA0 Hlt Hfr').
  - destruct (IH _ _ E0 ms0 H2 HSc (Hlt0 _)) as (L & ms' & E' & HL & Hm & HL' & HA' & Hfl' & Hsk' & Hxb' & Hfr').
    exists L, ms', E'. split; [apply in_or_app; right; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl] in HA', Hfl'. change (skB (add_condB s0 (mkAC (neg_bc c) a b))) with (skB s0) in Hsk', Hfr'.
    change (xbB (add_condB s0 (mkAC (neg_bc c) a b))) with (xbB s0) in Hxb', Hfr'.
    split; [rewrite Hfl0 in HA'; exact (env_agree_trans _ _ _ _ HA0 HA')|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    apply (frameS_trans _ _ _ _ _ _ Hfr0). rewrite Hsk0, Hxb0 in Hfr'.
    exact (frameS_agree _ E E0 _ _ _ _ HA0 Hlt Hfr'). }
destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs; [| discriminate |].
- destruct (stepB_frame E s s1 ms HS Hs) as (ms1 & E1 & Hstep & HS1 & HA1 & Hfl1 & Hsk1 & Hxb1 & Hfr1).
  assert (H01 : msteps segs ms ms1) by (eapply mst_step; [exact (svcB E s ms HS) | exact Hstep | apply mst_refl]).
  destruct (run_stopsB segs tbl fuel stops s1) as [s2 st] eqn:Hr.
  assert (Hlt1 : sk_lt (bx_fl s1) (skB s1) (xbB s1) = true) by (rewrite Hfl1, Hsk1, Hxb1; exact Hlt).
  destruct st as [| |why].
  + destruct (run_stopsB_frame fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate) Hlt1) as (ms2 & E2 & H12 & HS2 & HA2 & Hf2 & Hk2 & Hx2 & Hr2).
    injection H as <-. exists s2, ms2, E2. split; [left; reflexivity|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [rewrite Hfl1 in HA2; exact (env_agree_trans _ _ _ _ HA1 HA2)|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    rewrite Hsk1, Hxb1 in Hr2. exact (frameS_trans _ _ _ _ _ _ Hfr1 (frameS_agree _ E E1 _ _ _ _ HA1 Hlt Hr2)).
  + discriminate.
  + destruct (run_stopsB_frame fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate) Hlt1) as (ms2 & E2 & H12 & HS2 & HA2 & Hf2 & Hk2 & Hx2 & Hr2).
    destruct why; try discriminate.
    apply (BR s2 c a b ms2 E2 (msteps_trans _ _ _ _ H01 H12) HS2); [rewrite Hfl1 in HA2; exact (env_agree_trans _ _ _ _ HA1 HA2) | congruence | congruence | congruence | | exact H].
    rewrite Hsk1, Hxb1 in Hr2. exact (frameS_trans _ _ _ _ _ _ Hfr1 (frameS_agree _ E E1 _ _ _ _ HA1 Hlt Hr2)).
- destruct why; try discriminate. exact (BR s c a b ms E (mst_refl _ _) HS (env_agree_refl _ _) eq_refl eq_refl eq_refl (frameS_refl _ _ _ _) H).
Qed.
End c.

Print Assumptions exploreB_frame.

(* ---------- environments that agree on the skeleton's and bounds' atoms ---------- *)
Definition sk_in (ps : list nat) (sk : list sk_t) (xbs : list (lin * lin)) : bool :=
  forallb (fun t => let '(b, _, _, _, _) := t in match b with Some n => existsb (Nat.eqb n) ps | None => true end) sk &&
  forallb (fun p => forallb (fun n => existsb (Nat.eqb n) ps) (fst (fst p) ++ fst (snd p))) xbs.
Lemma asum_same : forall E E' l, (forall n, In n l -> ew E' n = ew E n) -> asum E' l = asum E l.
Proof. intros E E' l H. induction l as [|n t IH]; cbn [asum]; [reflexivity|]. unfold uat. rewrite (H n (or_introl eq_refl)).
  fold (uat E n). rewrite IH by (intros m Hm; apply H; right; exact Hm). reflexivity. Qed.
Lemma outB_params : forall ps E E' sk xbs a, (forall n, In n ps -> ew E' n = ew E n) -> sk_in ps sk xbs = true ->
  outB E sk xbs a -> outB E' sk xbs a.
Proof.
intros ps E E' sk xbs a HP H [O1 O2]. unfold sk_in in H. apply andb_prop in H as [H1 H2]. rewrite forallb_forall in H1, H2.
assert (EX : forall n, existsb (Nat.eqb n) ps = true -> ew E' n = ew E n).
{ intros n Hn. apply existsb_exists in Hn as (m & Hm & He). apply Nat.eqb_eq in He. subst. exact (HP m Hm). }
split.
- intros [[[[b lo] hi] wl] wh] Ht. pose proof (H1 _ Ht) as Hb. cbn in Hb. pose proof (O1 _ Ht) as O. cbn in O.
  destruct b as [n|]; cbn [base_val] in *; [rewrite (EX n Hb)|]; exact O.
- intros [[l1 c1] [l2 c2]] Hp. pose proof (H2 _ Hp) as Hl. cbn [fst snd] in Hl. rewrite forallb_forall in Hl.
  pose proof (O2 _ Hp) as O. cbn [fst snd] in O |- *. unfold lden in *. cbn [fst snd] in *.
  rewrite (asum_same E E' l1), (asum_same E E' l2); [exact O| |];
  intros n Hn; apply EX; apply Hl; apply in_or_app; [right|left]; exact Hn.
Qed.
Lemma frameS_params : forall ps E E' sk xbs m m', (forall n, In n ps -> ew E' n = ew E n) -> sk_in ps sk xbs = true ->
  frameS E' sk xbs m m' -> frameS E sk xbs m m'.
Proof. intros ps E E' sk xbs m m' HP H F a Ha Ho. exact (F a Ha (outB_params ps E E' sk xbs a HP H Ho)). Qed.

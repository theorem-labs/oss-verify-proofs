(* DrvSFr: the memory frame of ExtB's loop rule.  loop_sound_b says nothing about the memory outside the state's
   regions, which the driver needs to keep the allocator relation (MR) across a summarised loop.  Here:
   - stepB_frame: a sym_stepB step (with no ExtMem extent regions, xs_rs = []) writes only inside the state's
     writable ranges, keeps the region skeleton and keeps xs_rs = [];
   - run_stopsB_fr / exploreB_fr: the same over runs and explorations, the frame stated in the start env; the env
     only changes at atoms >= the floor, and the region bases lie below it (bases_lt), so the writable ranges agree;
   - loop_sound_bf: loop_sound_b with params = seq 0 np, plus env_agree np, the frame, and the exits' skeleton. *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Definition bases_lt (k : nat) (rs : smem) : bool := forallb (fun r => obase_lt k (r_base r)) rs.

Lemma bases_lt_skel : forall k rs rs', skeleton rs' = skeleton rs -> bases_lt k rs = true -> bases_lt k rs' = true.
Proof.
intros k rs. induction rs as [|r t IH]; intros rs' Hs Hb; destruct rs' as [|r' t']; try discriminate; [reflexivity|].
change (skel r' :: skeleton t' = skel r :: skeleton t) in Hs.
assert (Hr : skel r' = skel r) by congruence. assert (Ht : skeleton t' = skeleton t) by congruence.
unfold bases_lt in *. cbn [forallb] in *.
apply andb_prop in Hb as [Hq1 Hq2]. unfold skel in Hr. assert (Hb' : r_base r' = r_base r) by congruence.
rewrite Hb', Hq1. cbn. exact (IH t' Ht Hq2).
Qed.

Lemma bases_lt_mono : forall k k' rs, (k <= k')%nat -> bases_lt k rs = true -> bases_lt k' rs = true.
Proof.
intros k k' rs Hk H. unfold bases_lt in *. rewrite forallb_forall in *. intros r Hr. pose proof (H r Hr) as Hq.
unfold obase_lt in *. destruct (r_base r); [apply Nat.ltb_lt in Hq; apply Nat.ltb_lt; lia | reflexivity].
Qed.

Lemma ea_sym : forall k E E', env_agree k E E' -> env_agree k E' E.
Proof. intros k E E' [H D]. split; [intros n Hn; symmetry; exact (H n Hn) | symmetry; exact D]. Qed.

Lemma wr_back : forall k E E' rs rs' a, bases_lt k rs = true -> env_agree k E E' -> skeleton rs' = skeleton rs ->
  in_wrange E' rs' a -> in_wrange E rs a.
Proof.
intros k E E' rs rs' a Hb HA Hs Hw. apply (in_wrange_skeleton E' rs' rs a Hs) in Hw. destruct Hw as (r & Hr & Ha).
exists r. split; [exact Hr|]. unfold bases_lt in Hb. rewrite forallb_forall in Hb.
rewrite <- (base_val_agree k E E' (r_base r) HA (Hb r Hr)). exact Ha.
Qed.

Lemma frame_compose : forall k E E1 rs rs1 m0 m1 m2, bases_lt k rs = true -> env_agree k E E1 ->
  skeleton rs1 = skeleton rs -> frame_of E rs m0 m1 -> frame_of E1 rs1 m1 m2 -> frame_of E rs m0 m2.
Proof.
intros k E E1 rs rs1 m0 m1 m2 Hb HA Hs F1 F2 x Hx. rewrite (F2 x); [exact (F1 x Hx)|].
intros Hw. apply Hx. exact (wr_back k E E1 rs rs1 _ Hb HA Hs Hw).
Qed.

Section f. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Lemma plainB_frame : forall E s s' ms ms', st_okB segs E s ms -> plainB segs tbl s = BRun s' ->
  RiscvSemantics.step segs ms = MachineOk ms' -> xs_rs (bxx s) = [] ->
  frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms') /\ skeleton (ss_mem (bss s')) = skeleton (ss_mem (bss s))
  /\ xs_rs (bxx s') = [].
Proof.
intros E s s' ms ms' ((HS & _) & _) H Hst Hx. unfold plainB in H.
destruct (sym_stepE segs tbl (bx_e s)) as [e|e|w] eqn:Hs; try discriminate. injection H as <-.
assert (Hpl : plainE (sx_x (bx_e s)) (sym_stepX segs tbl (sx_ss (bx_e s))) = XRun e).
{ revert Hs. unfold sym_stepE. destruct (predict tbl (sx_ss (bx_e s))) as [[[b off] n]|]; [|auto].
  destruct (find_region (ss_mem (sx_ss (bx_e s))) b off n); [auto|].
  unfold materialize. unfold bxx in Hx. rewrite Hx. cbn [xfind]. destruct (0 <? n); auto. }
unfold plainE in Hpl. destruct (sym_stepX segs tbl (sx_ss (bx_e s))) as [ss1|ss1|w] eqn:Hx1; try discriminate.
injection Hpl as <-.
destruct (sym_stepX_sound segs tbl Htbl E _ ss1 ms HS Hx1) as (ms1 & Hst1 & _ & Hfr).
rewrite Hst in Hst1. injection Hst1 as <-.
unfold bss, bxx. cbn [bx_e sx_ss sx_x]. split; [exact Hfr|]. split; [exact (sym_stepX_skeleton segs tbl _ ss1 Hx1) | exact Hx].
Qed.

Lemma stepB_frame : forall E s s' ms ms', st_okB segs E s ms -> sym_stepB segs tbl s = BRun s' ->
  RiscvSemantics.step segs ms = MachineOk ms' -> xs_rs (bxx s) = [] ->
  frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms') /\ skeleton (ss_mem (bss s')) = skeleton (ss_mem (bss s))
  /\ xs_rs (bxx s') = [].
Proof.
intros E s s' ms ms' HSB H Hst Hx. unfold sym_stepB in H.
pose proof (plainB_frame E s s' ms ms' HSB) as PL.
destruct (predictL tbl (bss s)) as [[[b off] n]|]; [|exact (PL H Hst Hx)].
destruct (find_region (ss_mem (bss s)) b off n); [exact (PL H Hst Hx)|].
destruct (dfind (ss_facts (bss s)) (lf_all (ss_facts (bss s)) (xs_le (bxx s))) (wlin b off) (wlin b (off + n)) (bx_d s)) as [x|] eqn:Hdf;
  [|exact (PL H Hst Hx)].
set (k := fresh s) in *.
destruct ((0 <? n) && (n <=? 8) && ss_atoms_ltF k (bss s) && b_atoms_lt k s && obase_lt k b) eqn:Hc; [|exact (PL H Hst Hx)].
repeat rewrite andb_true_iff in Hc. destruct Hc as ((((Hn0 & Hn8) & Hss) & Hba) & Hob).
apply Z.ltb_lt in Hn0. apply Z.leb_le in Hn8.
destruct (sym_stepX segs tbl (dwin_ss (bss s) b off n k)) as [ss1|ss1|w] eqn:Hstx; try discriminate.
destruct (ss_mem ss1) as [|W' rest] eqn:Hmem; [discriminate|]. injection H as <-.
destruct (dwin_ok segs E s ms b off n x k HSB Hdf ltac:(lia) Hss Hba Hob) as (HS' & _).
set (E' := ewset E k (Z_to_bv 64 (dval E b off n x))) in *.
destruct (sym_stepX_sound segs tbl Htbl E' _ ss1 ms HS' Hstx) as (ms1 & Hst1 & _ & Hfr).
rewrite Hst in Hst1. injection Hst1 as <-.
pose proof (sym_stepX_skeleton segs tbl _ ss1 Hstx) as Hsk. rewrite Hmem in Hsk. cbn [dwin_ss ss_mem skeleton map] in Hsk.
injection Hsk as _ _ _ _ _ Hsk. change (map skel rest = map skel (ss_mem (bss s))) in Hsk.
assert (Hmb : mem_atoms_lt k (ss_mem (bss s)) = true).
{ unfold ss_atoms_ltF, ss_atoms_lt in Hss. repeat rewrite andb_true_iff in Hss. tauto. }
split; [|split; [exact Hsk | exact Hx]].
intros y Hy. apply Hfr. intros (r & Hr & Ha). apply Hy. cbn [dwin_ss ss_mem] in Hr. destruct Hr as [<-|Hr].
- unfold dwin_region in Ha. cbn [r_wlo r_whi] in Ha. lia.
- exists r. split; [exact Hr|]. unfold mem_atoms_lt in Hmb. rewrite forallb_forall in Hmb.
  pose proof (Hmb r Hr) as Hra. unfold region_atoms_lt in Hra. apply andb_prop in Hra as [Hrb _].
  rewrite <- (base_val_agree k E E' (r_base r) (env_agree_ewset E k _) Hrb). exact Ha.
Qed.

Lemma run_stopsB_fr : forall fuel stops E s s' st ms, st_okB segs E s ms -> run_stopsB segs tbl fuel stops s = (s', st) ->
  st <> RS_ecall -> xs_rs (bxx s) = [] -> bases_lt (bx_fl s) (ss_mem (bss s)) = true ->
  exists ms' E', msteps segs ms ms' /\ st_okB segs E' s' ms' /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s
    /\ frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms') /\ skeleton (ss_mem (bss s')) = skeleton (ss_mem (bss s))
    /\ xs_rs (bxx s') = [].
Proof.
induction fuel as [|fuel IH]; intros stops E s s' st ms HS H Hne Hx Hb; cbn [run_stopsB] in H.
- injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|].
  split; [apply env_agree_refl|]. split; [reflexivity|]. split; [apply frame_of_refl|]. split; [reflexivity | exact Hx].
- destruct (existsb (Z.eqb (ss_pc (bss s))) stops).
  { injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|].
    split; [apply env_agree_refl|]. split; [reflexivity|]. split; [apply frame_of_refl|]. split; [reflexivity | exact Hx]. }
  destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs.
  + destruct (sym_stepB_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & E1 & Hstep & HS1 & HA1 & Hf1).
    destruct (stepB_frame E s s1 ms ms1 HS Hs Hstep Hx) as (Fr1 & Sk1 & X1).
    assert (Hb1 : bases_lt (bx_fl s1) (ss_mem (bss s1)) = true) by (rewrite Hf1; exact (bases_lt_skel _ _ _ Sk1 Hb)).
    destruct (IH stops E1 s1 s' st ms1 HS1 H Hne X1 Hb1) as (ms' & E' & Hms & HS' & HA' & Hf' & Fr' & Sk' & X').
    exists ms', E'. split; [eapply mst_step; [exact (pcB_none segs E s ms HS) | exact Hstep | exact Hms]|].
    split; [exact HS'|]. rewrite Hf1 in HA'. split; [eapply env_agree_trans; eauto|]. split; [congruence|].
    split; [exact (frame_compose _ E E1 _ _ _ _ _ Hb HA1 Sk1 Fr1 Fr')|]. split; [congruence | exact X'].
  + injection H as <- <-. contradiction.
  + injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|].
    split; [apply env_agree_refl|]. split; [reflexivity|]. split; [apply frame_of_refl|]. split; [reflexivity | exact Hx].
Qed.

Lemma exploreB_fr : forall fuel stops d s leaves E ms, exploreB segs tbl fuel stops d s = Some leaves ->
  st_okB segs E s ms -> xs_rs (bxx s) = [] -> bases_lt (bx_fl s) (ss_mem (bss s)) = true ->
  exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms'
    /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s
    /\ frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms') /\ skeleton (ss_mem (bss L)) = skeleton (ss_mem (bss s))
    /\ xs_rs (bxx L) = [].
Proof.
intros fuel stops d. induction d as [|d IH]; intros s leaves E ms H HS Hx Hb; cbn [exploreB] in H; [discriminate|].
assert (BR : forall s0 c a b ms0 E0, msteps segs ms ms0 -> st_okB segs E0 s0 ms0 -> env_agree (bx_fl s) E E0 -> bx_fl s0 = bx_fl s ->
  frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms0) -> skeleton (ss_mem (bss s0)) = skeleton (ss_mem (bss s)) ->
  xs_rs (bxx s0) = [] ->
  match exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b)), exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b)) with
  | Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end = Some leaves ->
  exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms' /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s
    /\ frame_of E (ss_mem (bss s)) (ms_mem ms) (ms_mem ms') /\ skeleton (ss_mem (bss L)) = skeleton (ss_mem (bss s))
    /\ xs_rs (bxx L) = []).
{ intros s0 c a b ms0 E0 H0 HS0 HA0 Hf0 Fr0 Sk0 X0 Hbr.
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b))) as [l1|] eqn:H1; [|discriminate].
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b))) as [l2|] eqn:H2; [|discriminate].
  injection Hbr as <-.
  assert (Hb0 : forall c', bases_lt (bx_fl (add_condB s0 c')) (ss_mem (bss (add_condB s0 c'))) = true).
  { intros c'. cbn [add_condB bx_fl bss bx_e sx_ss]. unfold add_cond. cbn [ss_mem]. rewrite Hf0.
    exact (bases_lt_skel _ _ _ Sk0 Hb). }
  apply (st_okB_branch segs E0 s0 ms0 _ c a b HS0); intros _ HSc.
  - destruct (IH _ _ E0 ms0 H1 HSc X0 (Hb0 _)) as (L & ms' & E' & HL & Hm & HL' & HA' & Hf' & Fr' & Sk' & X').
    exists L, ms', E'. split; [apply in_or_app; left; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl bss bx_e sx_ss] in HA', Hf', Fr', Sk'. unfold add_cond in Fr', Sk'. cbn [ss_mem] in Fr', Sk'.
    rewrite Hf0 in HA', Hf'. split; [eapply env_agree_trans; eauto|]. split; [exact Hf'|].
    split; [exact (frame_compose _ E E0 _ _ _ _ _ Hb HA0 Sk0 Fr0 Fr')|]. split; [congruence | exact X'].
  - destruct (IH _ _ E0 ms0 H2 HSc X0 (Hb0 _)) as (L & ms' & E' & HL & Hm & HL' & HA' & Hf' & Fr' & Sk' & X').
    exists L, ms', E'. split; [apply in_or_app; right; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl bss bx_e sx_ss] in HA', Hf', Fr', Sk'. unfold add_cond in Fr', Sk'. cbn [ss_mem] in Fr', Sk'.
    rewrite Hf0 in HA', Hf'. split; [eapply env_agree_trans; eauto|]. split; [exact Hf'|].
    split; [exact (frame_compose _ E E0 _ _ _ _ _ Hb HA0 Sk0 Fr0 Fr')|]. split; [congruence | exact X']. }
destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs; [| discriminate |].
- destruct (sym_stepB_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & E1 & Hstep & HS1 & HA1 & Hf1).
  destruct (stepB_frame E s s1 ms ms1 HS Hs Hstep Hx) as (Fr1 & Sk1 & X1).
  assert (Hb1 : bases_lt (bx_fl s1) (ss_mem (bss s1)) = true) by (rewrite Hf1; exact (bases_lt_skel _ _ _ Sk1 Hb)).
  assert (H01 : msteps segs ms ms1) by (eapply mst_step; [exact (pcB_none segs E s ms HS) | exact Hstep | apply mst_refl]).
  destruct (run_stopsB segs tbl fuel stops s1) as [s2 st] eqn:Hr.
  destruct st as [| |why]; [| discriminate |].
  + destruct (run_stopsB_fr fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate) X1 Hb1)
      as (ms2 & E2 & H12 & HS2 & HA2 & Hf2 & Fr2 & Sk2 & X2).
    injection H as <-. exists s2, ms2, E2. split; [left; reflexivity|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    rewrite Hf1 in HA2. split; [eapply env_agree_trans; eauto|]. split; [congruence|].
    split; [exact (frame_compose _ E E1 _ _ _ _ _ Hb HA1 Sk1 Fr1 Fr2)|]. split; [congruence | exact X2].
  + destruct (run_stopsB_fr fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate) X1 Hb1)
      as (ms2 & E2 & H12 & HS2 & HA2 & Hf2 & Fr2 & Sk2 & X2).
    destruct why; try discriminate. rewrite Hf1 in HA2.
    exact (BR s2 c a b ms2 E2 (msteps_trans _ _ _ _ H01 H12) HS2 (env_agree_trans _ _ _ _ HA1 HA2) (eq_trans Hf2 Hf1)
      (frame_compose _ E E1 _ _ _ _ _ Hb HA1 Sk1 Fr1 Fr2) (eq_trans Sk2 Sk1) X2 H).
- destruct why; try discriminate.
  exact (BR s c a b ms E (mst_refl _ _) HS (env_agree_refl _ _) eq_refl (frame_of_refl _ _ _) eq_refl Hx H).
Qed.

Theorem loop_sound_bf : forall ls exits np, loop_check_b segs tbl ls = Some exits -> lsb_params ls = seq 0 np ->
  xs_rs (bxx (lsb_inv ls)) = [] -> bases_lt np (ss_mem (bss (lsb_inv ls))) = true -> (np <= bx_fl (lsb_inv ls))%nat ->
  forall E ms, st_okB segs E (lsb_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okB segs E' L ms' /\ env_agree np E E'
    /\ frame_of E (ss_mem (bss (lsb_inv ls))) (ms_mem ms) (ms_mem ms')
    /\ skeleton (ss_mem (bss L)) = skeleton (ss_mem (bss (lsb_inv ls))).
Proof.
intros ls exits np Hck Hpar0 Hx Hbn Hnp. unfold loop_check_b in Hck.
set (P := lsb_inv ls) in *. set (pc := ss_pc (bss P)) in *. set (stops := pc :: lsb_stops ls) in *.
destruct (forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls)) eqn:Hpre; [|discriminate].
apply andb_prop in Hpre as [Hps Hml]. rewrite forallb_forall in Hps.
destruct (exploreB segs tbl (lsb_fuel ls) stops (lsb_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
pose proof (bases_lt_mono _ _ _ Hnp Hbn) as Hbf.
assert (Hind : forall n E ms, brank E (lsb_meas ls) = n -> st_okB segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) /\ msteps segs ms ms'
    /\ st_okB segs E' L ms' /\ env_agree np E E' /\ frame_of E (ss_mem (bss P)) (ms_mem ms) (ms_mem ms')
    /\ skeleton (ss_mem (bss L)) = skeleton (ss_mem (bss P))).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (exploreB_fr _ _ _ P leaves E ms Hex HS Hx Hbf) as (L & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & Fr1 & Sk1 & _).
  pose proof (env_agree_le np _ E E1 Hnp HA1) as HA1n.
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc (bss L)) pc) eqn:Hpc.
  - unfold back_okB in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (s := mk_ren (lsb_params ls) (bss P) (bss L)) in *.
    destruct (bcovers_sound _ _ s P L E1 ms1 Hcov HS1) as (HP & Hpar & Hed).
    pose proof HS1 as (((_ & _ & _ & _ & _ & _ & _ & _ & HG) & (HF & _)) & _).
    pose proof (bmeas_dec_sound E1 _ _ s (lsb_meas ls) HG (lf_all_ok E1 _ _ HG HF) Hdec) as Hlt.
    rewrite (brank_agree _ E E1 _ HA1 Hml) in Hlt.
    assert (HAr : env_agree np E1 (renv E1 s)).
    { split; [|exact Hed]. intros p Hp. apply Hpar. rewrite Hpar0. apply in_seq. lia. }
    pose proof (env_agree_trans _ _ _ _ HA1n HAr) as HAe.
    destruct (IH (brank (renv E1 s) (lsb_meas ls)) ltac:(lia) (renv E1 s) ms1 eq_refl HP)
      as (L2 & ms2 & E2 & HL2 & Hm2 & HS2 & HA2 & Fr2 & Sk2).
    exists L2, ms2, E2. split; [exact HL2|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [exact (env_agree_trans _ _ _ _ HAe HA2)|].
    split; [exact (frame_compose _ E (renv E1 s) _ _ _ _ _ Hbn HAe eq_refl Fr1 Fr2) | exact Sk2].
  - exists L, ms1, E1. split; [apply filter_In; split; [exact HL | rewrite Hpc; reflexivity]|].
    split; [exact Hm1|]. split; [exact HS1|]. split; [exact HA1n|]. split; [exact Fr1 | exact Sk1]. }
intros E ms HS. exact (Hind _ E ms eq_refl HS).
Qed.
End f.

Print Assumptions loop_sound_bf.

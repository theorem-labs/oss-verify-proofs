(* A certificate-checked loop rule over StepX's executor (sym_stepX), after fast_float's FxLoop.loop_sound_fp.
   A loop is data: an invariant sstate at the loop head, a measure, the parameter atoms, a fork depth and the exit
   pcs.  loop_check_x explores the body once from the invariant (forking on undecided branches); every leaf must
   be at an exit pc, or back at the head in a state the invariant covers (LoopCov.ss_covers, under the renaming
   mk_ren) with a smaller measure.  loop_sound_x: from the invariant, the machine reaches one of the exits. *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov.
Import ListNotations.
Open Scope Z_scope.

(* the measure: a word that falls, or a word that rises to a bound *)
Inductive meas := MDown (v : sv) | MUp (v : sv) (bound : Z).
Definition rank (E : env) (m : meas) : nat :=
match m with
| MDown v => Z.to_nat (bv_unsigned (sv_denot E v))
| MUp v b => Z.to_nat (b - bv_unsigned (sv_denot E v))
end.
Definition meas_dec (G : facts) (s : ren) (m : meas) : bool :=
match m with
| MDown v => is_true_ob (decide_cond2 G BC_LTU (subst s v) v)
| MUp v b => is_true_ob (decide_cond2 G BC_LTU v (subst s v)) &&
    match sv_range G (subst s v) with Some (_, h) => Z.leb h b | None => false end
end.

Lemma meas_dec_sound : forall E G s m, facts_ok E G -> meas_dec G s m = true -> (rank (renv E s) m < rank E m)%nat.
Proof.
intros E G s [v|v b] HG H; cbn [meas_dec rank] in *; rewrite subst_denot.
- apply is_true_ob_eq in H. pose proof (decide_cond2_sound E G _ _ _ true HG H) as Hb. cbn [branch_taken] in Hb.
  rewrite bv_ltu_unsigned in Hb. apply Z.ltb_lt in Hb. pose proof (bv_unsigned_in_range _ (sv_denot E (subst s v))) as R.
  unfold bv_modulus in R. lia.
- apply andb_prop in H as [H Hr]. apply is_true_ob_eq in H.
  pose proof (decide_cond2_sound E G _ _ _ true HG H) as Hb. cbn [branch_taken] in Hb.
  rewrite bv_ltu_unsigned in Hb. apply Z.ltb_lt in Hb.
  destruct (sv_range G (subst s v)) as [[l h]|] eqn:Hs; [|discriminate]. apply Z.leb_le in Hr.
  pose proof (sv_range_sound E G _ l h HG Hs). lia.
Qed.

Record loopspec := LS {
  ls_inv : sstate;          (* the symbolic state at the loop head *)
  ls_meas : meas;           (* falls on every way back *)
  ls_params : list nat;     (* word atoms the loop keeps fixed *)
  ls_depth : nat;           (* bound on nested forks + 1 *)
  ls_fuel : nat;            (* steps per straight segment *)
  ls_stops : list Z         (* exit pcs *)
}.

Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.

Fixpoint run_stopsX (fuel : nat) (stops : list Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if existsb (Z.eqb (ss_pc ss)) stops then (ss, RS_running) else
  match sym_stepX segs tbl ss with
  | SRun ss' => run_stopsX f stops ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.

(* one step, then a run to a stop; an undecided branch forks into the condition and its negation *)
Fixpoint explore (fuel : nat) (stops : list Z) (d : nat) (ss : sstate) : option (list sstate) :=
match d with
| O => None
| S d' =>
  let br := fun s c a b =>
    match explore fuel stops d' (add_cond s (mkAC c a b)), explore fuel stops d' (add_cond s (mkAC (neg_bc c) a b)) with
    | Some l1, Some l2 => Some (l1 ++ l2)
    | _, _ => None
    end in
  match sym_stepX segs tbl ss with
  | SRun ss1 =>
    match run_stopsX fuel stops ss1 with
    | (s2, RS_running) => Some [s2]
    | (s2, RS_stopped (SR_branch c a b)) => br s2 c a b
    | _ => None
    end
  | SStop (SR_branch c a b) => br ss c a b
  | _ => None
  end
end.

Definition back_ok (P : sstate) (m : meas) (ps : list nat) (L : sstate) : bool :=
let s := mk_ren ps P L in ss_covers ps s P L && meas_dec (ss_facts L) s m.

Definition loop_check_x (ls : loopspec) : option (list sstate) :=
let P := ls_inv ls in
match explore (ls_fuel ls) (ss_pc P :: ls_stops ls) (ls_depth ls) P with
| None => None
| Some leaves =>
  if forallb (fun L => if Z.eqb (ss_pc L) (ss_pc P) then back_ok P (ls_meas ls) (ls_params ls) L
                       else existsb (Z.eqb (ss_pc L)) (ls_stops ls)) leaves
  then Some (List.filter (fun L => negb (Z.eqb (ss_pc L) (ss_pc P))) leaves) else None
end.

Section g.
Hypothesis Htbl : table_ok segs tbl.

Lemma run_stopsX_sound : forall fuel stops E ss ss' st ms,
st_okF segs E ss ms -> run_stopsX fuel stops ss = (ss', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E ss' ms'
| _ => st_okF segs E ss' ms'
end.
Proof.
induction fuel as [|fuel IH]; intros stops E ss ss' st ms HS H; cbn [run_stopsX] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl | exact HS].
- destruct (existsb (Z.eqb (ss_pc ss)) stops).
  { injection H as <- <-. exists ms. split; [apply mst_refl | exact HS]. }
  destruct (sym_stepX segs tbl ss) as [ss1|ss1|why] eqn:Hs.
  + destruct (sym_stepX_sound segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & _).
    destruct (IH stops E ss1 ss' st ms1 HS1 H) as (ms' & Hms & HS').
    exists ms'. split; [|exact HS'].
    eapply mst_step; [| exact Hstep | exact Hms]. destruct HS as (_ & _ & Hp & _). exact Hp.
  + injection H as <- <-.
    destruct (sym_stepX_ecall segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & _).
    exists ms1. split; [|exact HS1].
    eapply mst_step; [| exact Hstep | apply mst_refl]. destruct HS as (_ & _ & Hp & _). exact Hp.
  + injection H as <- <-. exists ms. split; [apply mst_refl | exact HS].
Qed.

Lemma explore_sound : forall fuel stops d ss leaves E ms, explore fuel stops d ss = Some leaves ->
  st_okF segs E ss ms -> exists L ms', In L leaves /\ msteps segs ms ms' /\ st_okF segs E L ms'.
Proof.
intros fuel stops d. induction d as [|d IH]; intros ss leaves E ms H HS; cbn [explore] in H; [discriminate|].
assert (BR : forall s c a b ms0, msteps segs ms ms0 -> st_okF segs E s ms0 ->
  match explore fuel stops d (add_cond s (mkAC c a b)), explore fuel stops d (add_cond s (mkAC (neg_bc c) a b)) with
  | Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end = Some leaves ->
  exists L ms', In L leaves /\ msteps segs ms ms' /\ st_okF segs E L ms').
{ intros s c a b ms0 H0 HS0 Hb.
  destruct (explore fuel stops d (add_cond s (mkAC c a b))) as [l1|] eqn:H1; [|discriminate].
  destruct (explore fuel stops d (add_cond s (mkAC (neg_bc c) a b))) as [l2|] eqn:H2; [|discriminate].
  injection Hb as <-.
  apply (st_okF_branch segs E s ms0 _ c a b HS0); intros _ HSc.
  - destruct (IH _ _ E ms0 H1 HSc) as (L & ms' & HL & Hm & HL').
    exists L, ms'. split; [apply in_or_app; left; exact HL|]. split; [eapply msteps_trans; eauto | exact HL'].
  - destruct (IH _ _ E ms0 H2 HSc) as (L & ms' & HL & Hm & HL').
    exists L, ms'. split; [apply in_or_app; right; exact HL|]. split; [eapply msteps_trans; eauto | exact HL']. }
destruct (sym_stepX segs tbl ss) as [ss1|ss1|why] eqn:Hs; [| discriminate |].
- destruct (sym_stepX_sound segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hstep & HS1 & _).
  assert (H01 : msteps segs ms ms1)
    by (eapply mst_step; [| exact Hstep | apply mst_refl]; destruct HS as (_ & _ & Hp & _); exact Hp).
  destruct (run_stopsX fuel stops ss1) as [s2 st] eqn:Hr.
  destruct (run_stopsX_sound fuel stops E ss1 s2 st ms1 HS1 Hr) as (ms2 & H12 & HS2).
  assert (H02 : msteps segs ms ms2) by (eapply msteps_trans; eauto).
  destruct st as [| |why]; [| discriminate |].
  + injection H as <-. exists s2, ms2. split; [left; reflexivity|]. split; [exact H02 | exact HS2].
  + destruct why; try discriminate. exact (BR s2 c a b ms2 H02 HS2 H).
- destruct why; try discriminate. exact (BR ss c a b ms (mst_refl _ _) HS H).
Qed.

Theorem loop_sound_x : forall ls exits, loop_check_x ls = Some exits ->
  forall E ms, st_okF segs E (ls_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okF segs E' L ms'
    /\ (forall n, In n (ls_params ls) -> ew E' n = ew E n) /\ ed E' = ed E.
Proof.
intros ls exits Hck. unfold loop_check_x in Hck.
set (P := ls_inv ls) in *. set (stops := ss_pc P :: ls_stops ls) in *.
destruct (explore (ls_fuel ls) stops (ls_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
assert (Hind : forall n E ms, rank E (ls_meas ls) = n -> st_okF segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc L) (ss_pc P))) leaves) /\ msteps segs ms ms'
    /\ st_okF segs E' L ms' /\ (forall n, In n (ls_params ls) -> ew E' n = ew E n) /\ ed E' = ed E).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (explore_sound _ _ _ P leaves E ms Hex HS) as (L & ms1 & HL & Hm1 & HS1).
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc L) (ss_pc P)) eqn:Hpc.
  - unfold back_ok in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (s := mk_ren (ls_params ls) P L) in *.
    destruct (ss_covers_sound segs (ls_params ls) s P L E ms1 Hcov HS1) as (HP & Hpar & Hed).
    pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
    pose proof (meas_dec_sound E _ s (ls_meas ls) HG Hdec) as Hlt.
    destruct (IH (rank (renv E s) (ls_meas ls)) ltac:(lia) (renv E s) ms1 eq_refl HP)
      as (L2 & ms2 & E2 & HL2 & Hm2 & HS2 & Hpar2 & Hed2).
    exists L2, ms2, E2. split; [exact HL2|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [intros x Hx; rewrite (Hpar2 x Hx); exact (Hpar x Hx) | congruence].
  - exists L, ms1, E. split; [apply filter_In; split; [exact HL | rewrite Hpc; reflexivity]|].
    split; [exact Hm1|]. split; [exact HS1|]. split; [reflexivity | reflexivity]. }
intros E ms HS. exact (Hind _ E ms eq_refl HS).
Qed.
End g.
End c.

Print Assumptions loop_sound_x.

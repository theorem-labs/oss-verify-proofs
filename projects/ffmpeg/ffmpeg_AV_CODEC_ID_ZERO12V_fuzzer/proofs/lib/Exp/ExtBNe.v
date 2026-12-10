(* Experiment 4 (harness-structures): use of a disequality exit condition at a back edge.
   A strength-reduced loop that exits on pointer equality (bne p, end) leaves, on the back edge, only the
   condition  p + x <> end + y  (BC_NE), from which ExtBDef.cond_lin derives nothing.  When the invariant
   carries the equality  end = p + k*n + c0  as two linear facts (n = remaining iterations), the condition says
   k*n <> x - y - c0, i.e. n <> v for v = (x - y - c0) / k; if n's range fact has v as an end point, that end
   point moves by one.  narrowB applies this (first matching condition) to the facts of a leaf; narrowB_ok:
   st_okB is kept.  loop_check_bhn / loop_sound_bhn: ExtBHint's rule with the leaf narrowed before the cover
   check. *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBHint.
Import ListNotations.
Open Scope Z_scope.

Fixpoint rep (n k : nat) : list nat := match k with O => [] | S k' => n :: rep n k' end.
Fixpoint natl_eqb (a b : list nat) : bool :=
match a, b with [], [] => true | x :: a', y :: b' => Nat.eqb x y && natl_eqb a' b' | _, _ => false end.
Definition leqb (p q : lin) : bool := natl_eqb (fst p) (fst q) && Z.eqb (snd p) (snd q).

Lemma natl_eqb_eq : forall a b, natl_eqb a b = true -> a = b.
Proof.
induction a as [|x a IH]; destruct b as [|y b]; cbn; intros H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.
Lemma leqb_eq : forall p q, leqb p q = true -> p = q.
Proof.
intros [a x] [b y] H. unfold leqb in H. cbn in H. apply andb_prop in H as [H1 H2].
rewrite (natl_eqb_eq _ _ H1). apply Z.eqb_eq in H2. rewrite H2. reflexivity.
Qed.
Lemma asum_rep : forall E n k, asum E (rep n k) = Z.of_nat k * uat E n.
Proof. intros E n k. induction k as [|k IH]; cbn [rep asum]; [reflexivity|]. rewrite IH. lia. Qed.

(* the value v with  n <> v  read off a NE condition and the equality  b = a + k*n + c0  in F *)
Definition ne_val (F : list (lin * lin)) (n k : nat) (c : acond) : option Z :=
match ac_c c, ac_a c, ac_b c with
| BC_NE, SOff a x, SOff b y =>
  match List.find (fun p => leqb (fst p) ([b], 0) && natl_eqb (fst (snd p)) (a :: rep n k)) F with
  | Some p =>
    let c0 := snd (snd p) in let r := x - y - c0 in
    if existsb (fun q => leqb (fst q) (snd p) && leqb (snd q) ([b], 0)) F && (0 <? Z.of_nat k)
       && Z.eqb (r mod Z.of_nat k) 0
    then Some (r / Z.of_nat k) else None
  | None => None
  end
| _, _, _ => None
end.

Lemma ne_val_sound : forall E F n k c v, lfacts_ok E F -> acond_ok E c -> ne_val F n k c = Some v -> uat E n <> v.
Proof.
intros E F n k [cc ca cb] v HF Hc H. unfold ne_val in H. cbn [ac_c ac_a ac_b] in H.
destruct cc; try discriminate. destruct ca as [| a x | | | | | | | | |]; try discriminate.
destruct cb as [| b y | | | | | | | | |]; try discriminate.
match type of H with context [List.find ?f F] => destruct (List.find f F) as [p|] eqn:Hp end; [|discriminate].
apply List.find_some in Hp as [Hin Hp]. apply andb_prop in Hp as [Hp1 Hp2].
match type of H with context [if ?cnd then _ else _] => destruct cnd eqn:Hq end; [|discriminate]. injection H as <-.
apply andb_prop in Hq as [Hq Hm]. apply andb_prop in Hq as [Hq Hk].
apply existsb_exists in Hq as (q & Hqin & Hq). apply andb_prop in Hq as [Hq1 Hq2].
apply Z.ltb_lt in Hk. apply Z.eqb_eq in Hm.
apply leqb_eq in Hp1. apply natl_eqb_eq in Hp2. apply leqb_eq in Hq1. apply leqb_eq in Hq2.
unfold lfacts_ok in HF. rewrite Forall_forall in HF.
pose proof (HF p Hin) as L1. pose proof (HF q Hqin) as L2. cbv beta in L1, L2.
destruct p as [p1 [pl pc]]. destruct q as [q1 q2]. cbn [fst snd] in *. subst p1 pl q1 q2.
unfold lden in L1, L2. cbn [asum fst snd] in L1, L2. rewrite asum_rep in L1, L2.
unfold acond_ok in Hc. cbn [ac_c ac_a ac_b branch_taken] in Hc.
assert (Hne : uat E a + x <> uat E b + y).
{ intros Heq. assert (Hw : sv_denot E (SOff a x) = sv_denot E (SOff b y)).
  { cbn [sv_denot]. unfold uat in Heq. rewrite Heq. reflexivity. }
  rewrite Hw, bv_eqb_refl in Hc. discriminate. }
intros Hv. apply Hne. set (K := Z.of_nat k) in *.
assert (Hd : x - y - pc = K * ((x - y - pc) / K)) by (rewrite (Z.div_mod (x - y - pc) K) at 1 by lia; lia).
rewrite <- Hv in Hd. lia.
Qed.

Fixpoint ne_first (F : list (lin * lin)) (n k : nat) (cs : list acond) : option Z :=
match cs with
| [] => None
| c :: t => match ne_val F n k c with Some v => Some v | None => ne_first F n k t end
end.
Lemma ne_first_sound : forall E F n k cs v, lfacts_ok E F -> conds_ok E cs -> ne_first F n k cs = Some v -> uat E n <> v.
Proof.
intros E F n k cs. induction cs as [|c t IH]; intros v HF Hc H; cbn in H; [discriminate|].
destruct Hc as [Hc1 Hc2]. destruct (ne_val F n k c) as [w|] eqn:Hw.
- injection H as <-. exact (ne_val_sound E F n k c w HF Hc1 Hw).
- exact (IH v HF Hc2 H).
Qed.

Definition narrow1 (n : nat) (v : Z) (a : nat * afact) : nat * afact :=
let f := snd a in
if Nat.eqb (fst a) n then
  (fst a, if Z.eqb (af_lo f) v then mkAF (v + 1) (af_hi f) (af_al2 f)
          else if Z.eqb (af_hi f) v then mkAF (af_lo f) (v - 1) (af_al2 f) else f)
else a.
Lemma narrow_atoms_ok : forall E n v l, uat E n <> v -> atoms_ok E l -> atoms_ok E (map (narrow1 n v) l).
Proof.
intros E n v l Hn. induction l as [|[m f] t IH]; intros H; [exact I|].
simpl in H. destruct H as [H1 H2]. cbn [map]. unfold narrow1 at 1. cbn [fst snd].
destruct (Nat.eqb m n) eqn:Hm; (split; [|exact (IH H2)]); [|exact H1].
apply Nat.eqb_eq in Hm. subst m.
unfold afact_ok in H1 |- *. destruct H1 as (B & A & W). unfold uat in Hn.
destruct (Z.eqb (af_lo f) v) eqn:Hl; [apply Z.eqb_eq in Hl; split; [cbn; lia | split; assumption]|].
destruct (Z.eqb (af_hi f) v) eqn:Hh; [apply Z.eqb_eq in Hh; split; [cbn; lia | split; assumption]|].
split; [exact B | split; assumption].
Qed.

Definition narrowB (n k : nat) (L : bx) : bx :=
let ss := bss L in let G := ss_facts ss in
match ne_first (xs_le (bxx L)) n k (f_conds G) with
| Some v => BX (SX (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss)
                     (mkFacts (map (narrow1 n v) (f_atoms G)) (f_conds G) (f_alias G))) (bxx L))
               (bx_d L) (bx_w L) (bx_n L) (bx_fl L)
| None => L
end.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Lemma narrowB_ok : forall E L ms n k, st_okB segs E L ms -> st_okB segs E (narrowB n k L) ms.
Proof.
intros E L ms n k H. unfold narrowB.
destruct (ne_first (xs_le (bxx L)) n k (f_conds (ss_facts (bss L)))) as [v|] eqn:Hv; [|exact H].
destruct H as [[HS HX] HR]. pose proof HX as (HLF & _).
destruct HS as (Hf & Hpc & Hsv & Hrs & Hfrm & Hrom & Hr & Hm & HG).
destruct HG as (HA & HC & HAl).
pose proof (ne_first_sound E _ n k _ v HLF HC Hv) as Hne.
split; [split|].
- unfold st_okF. cbn [sx_ss ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts].
  do 8 (split; [assumption|]). split; [exact (narrow_atoms_ok E n v _ Hne HA)|]. split; assumption.
- exact HX.
- exact HR.
Qed.
End s.

(* ---------- the loop rule ---------- *)
Section lc. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition loop_check_bhn (h : ren) (n k : nat) (ls : loopspecB) : option (list bx) :=
let P := lsb_inv ls in
let pc := ss_pc (bss P) in
if forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls) then
match exploreB segs tbl (lsb_fuel ls) (pc :: lsb_stops ls) (lsb_depth ls) P with
| None => None
| Some leaves =>
  if forallb (fun L => if Z.eqb (ss_pc (bss L)) pc then back_okBH h P (lsb_meas ls) (lsb_params ls) (narrowB n k L)
                       else existsb (Z.eqb (ss_pc (bss L))) (lsb_stops ls)) leaves
  then Some (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) else None
end
else None.

Hypothesis Htbl : table_ok segs tbl.

Theorem loop_sound_bhn : forall h n k ls exits, loop_check_bhn h n k ls = Some exits ->
  forall E ms, st_okB segs E (lsb_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okB segs E' L ms'
    /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E.
Proof.
intros h nn kk ls exits Hck. unfold loop_check_bhn in Hck.
set (P := lsb_inv ls) in *. set (pc := ss_pc (bss P)) in *. set (stops := pc :: lsb_stops ls) in *.
destruct (forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls)) eqn:Hpre; [|discriminate].
apply andb_prop in Hpre as [Hps Hml]. rewrite forallb_forall in Hps.
destruct (exploreB segs tbl (lsb_fuel ls) stops (lsb_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
assert (Hind : forall n E ms, brank E (lsb_meas ls) = n -> st_okB segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) /\ msteps segs ms ms'
    /\ st_okB segs E' L ms' /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (exploreB_sound segs tbl Htbl _ _ _ P leaves E ms Hex HS) as (L & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _).
  assert (Hpar1 : forall p, In p (lsb_params ls) -> ew E1 p = ew E p).
  { intros p Hp. apply (proj1 HA1). apply Nat.ltb_lt. exact (Hps p Hp). }
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc (bss L)) pc) eqn:Hpc.
  - unfold back_okBH in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (L' := narrowB nn kk L) in *.
    pose proof (narrowB_ok segs E1 L ms1 nn kk HS1) as HS1'. fold L' in HS1'.
    set (s := h ++ mk_ren (lsb_params ls) (bss P) (bss L')) in *.
    destruct (bcovers_sound segs _ s P L' E1 ms1 Hcov HS1') as (HP & Hpar & Hed).
    pose proof HS1' as (((_ & _ & _ & _ & _ & _ & _ & _ & HG) & (HF & _)) & _).
    pose proof (bmeas_dec_sound E1 _ _ s (lsb_meas ls) HG (lf_all_ok E1 _ _ HG HF) Hdec) as Hlt.
    rewrite (brank_agree _ E E1 _ HA1 Hml) in Hlt.
    destruct (IH (brank (renv E1 s) (lsb_meas ls)) ltac:(lia) (renv E1 s) ms1 eq_refl HP)
      as (L2 & ms2 & E2 & HL2 & Hm2 & HS2 & Hpar2 & Hed2).
    exists L2, ms2, E2. split; [exact HL2|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [intros x Hx; rewrite (Hpar2 x Hx), (Hpar x Hx); exact (Hpar1 x Hx) | rewrite Hed2, Hed; exact (proj2 HA1)].
  - exists L, ms1, E1. split; [apply filter_In; split; [exact HL | rewrite Hpc; reflexivity]|].
    split; [exact Hm1|]. split; [exact HS1|]. split; [exact Hpar1 | exact (proj2 HA1)]. }
intros E ms HS. exact (Hind _ E ms eq_refl HS).
Qed.
End lc.

Print Assumptions loop_sound_bhn.

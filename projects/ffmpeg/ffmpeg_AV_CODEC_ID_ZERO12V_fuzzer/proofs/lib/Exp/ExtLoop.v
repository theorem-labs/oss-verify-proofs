(* The loop rule over sym_stepE (ExtMem): LoopX's loop_check_x with the extent component.
   ss_coversE extends LoopCov.ss_covers in two ways:
   - a renamed atom's range may be shown with the conditions on its new value (ExtLin.vbnd), and its alignment
     from the alignment of the atom its new value is based on (al_ok);
   - the extent component: P's linear facts after renaming follow from L's, P's extent regions have, after renaming,
     the same bounds as L's, and each of P's zero-chunks lies inside one of L's. *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem.
Import ListNotations.
Open Scope Z_scope.

(* ---------- atoms ---------- *)
Definition al_ok (G : facts) (v : sv) (al2 : Z) : bool :=
Z.eqb al2 0 ||
match v with
| SOff m z => match atom_lookup (f_atoms G) m with
              | Some f => (0 <=? al2) && (al2 <=? af_al2 f) && Z.eqb (z mod 2 ^ al2) 0
              | None => false end
| _ => false
end.

Lemma pow2_divide : forall a b, 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof. intros a b H. exists (2 ^ (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.

Lemma al_ok_sound : forall E G v al2, facts_ok E G -> al_ok G v al2 = true -> 0 <= al2 <= 64 ->
  bv_unsigned (sv_denot E v) mod 2 ^ al2 = 0.
Proof.
intros E G v al2 HG H Ha. unfold al_ok in H. apply orb_prop in H as [H|H].
- apply Z.eqb_eq in H. subst. rewrite Z.pow_0_r. apply Z.mod_1_r.
- destruct v; try discriminate. destruct (atom_lookup (f_atoms G) n) as [f|] eqn:Hl; [|discriminate].
  repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3). apply Z.leb_le in H1, H2. apply Z.eqb_eq in H3.
  pose proof (atom_lookup_ok E _ _ _ (proj1 HG) Hl) as (_ & Hm & Hf).
  rewrite denot_SOff. unfold zcanon, M64.
  assert (Hp : 0 < 2 ^ al2) by (apply Z.pow_pos_nonneg; lia).
  rewrite <- (Zmod_div_mod (2 ^ al2) (2 ^ 64)) by (try apply Z.pow_pos_nonneg; try lia; apply pow2_divide; lia).
  rewrite Z.add_mod by lia. rewrite H3, Z.add_0_r, Z.mod_mod by lia.
  rewrite (Zmod_div_mod (2 ^ al2) (2 ^ af_al2 f) (bv_unsigned (ew E n))) by (try apply Z.pow_pos_nonneg; try lia; apply pow2_divide; lia).
  rewrite Hm. reflexivity.
Qed.

Definition range_okX (G : facts) (v : sv) (f : afact) : bool :=
range_ok G v f ||
(let lh := vbnd G v in
 (af_lo f <=? fst lh) && (snd lh <=? af_hi f) && (0 <=? af_al2 f) && (af_al2 f <=? 64) && al_ok G v (af_al2 f)).
Definition atom_covX (s : ren) (G : facts) (a : nat * afact) : bool :=
atom_cov s G a || (let '(n, f) := a in match ren_lookup s n with Some v => range_okX G v f | None => false end).

Lemma atoms_covX_sound : forall E s G l, facts_ok E G -> forallb (atom_covX s G) l = true -> atoms_ok (renv E s) l.
Proof.
intros E s G l HG. induction l as [|[n f] t IH]; cbn [forallb atoms_ok]; intros H; [exact I|].
apply andb_prop in H as [Hn Ht]. split; [|exact (IH Ht)]. unfold atom_covX in Hn. apply orb_prop in Hn as [Hn|Hn].
- assert (H1 : forallb (atom_cov s G) [(n, f)] = true) by (cbn [forallb]; rewrite Hn; reflexivity).
  exact (proj1 (atoms_cov_sound E s G _ HG H1)).
- destruct (ren_lookup s n) as [v|] eqn:Hl; [|discriminate]. unfold afact_ok. cbn [ew renv]. rewrite Hl.
  unfold range_okX in Hn. apply orb_prop in Hn as [Hn|Hn]; [exact (range_ok_sound E G v f HG Hn)|].
  repeat rewrite andb_true_iff in Hn. destruct Hn as ((((H1 & H2) & H3) & H4) & H5).
  apply Z.leb_le in H1, H2, H3, H4. pose proof (vbnd_sound E G v HG) as Hb. unfold inb in Hb.
  split; [lia|]. split; [apply (al_ok_sound E G v); [exact HG | exact H5 | lia] | lia].
Qed.

Definition ss_coversA (ps : list nat) (s : ren) (P L : sstate) : bool :=
let G := ss_facts L in
Z.eqb (ss_pc P) (ss_pc L) && forallb (fixedb s) ps
&& lst_cov s (ss_regs P) (ss_regs L) && lst_cov s (ss_fregs P) (ss_fregs L)
&& resv_cov s (ss_resv P) (ss_resv L)
&& regions_wf (ss_mem P) && mem_cov s (ss_mem P) (ss_mem L)
&& forallb (atom_covX s G) (f_atoms (ss_facts P)) && forallb (cond_cov s G) (f_conds (ss_facts P))
&& forallb (alias_cov s G) (f_alias (ss_facts P)).

Section s.
Variable segs : list Segment.
Context {fx : FPState}.

Theorem ss_coversA_sound : forall ps s P L E ms, ss_coversA ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H (Hf & Hpc & Hsv & Hrs & Hfrm & Hrom & Hr & Hm & HG).
unfold ss_coversA in H. repeat rewrite andb_true_iff in H.
destruct H as (((((((((Hp & Hps) & Hrg) & Hfg) & Hrv) & Hwf) & Hmc) & Ha) & Hc) & Hal).
apply Z.eqb_eq in Hp. rewrite forallb_forall in Hps.
split; [|split; [intros p Hin; apply fixedb_ew; apply Hps; exact Hin | reflexivity]].
unfold st_okF. split; [|split; [rewrite Hp; exact Hpc|]].
{ intros r. rewrite (Hf r). unfold sfr_get. symmetry. apply lst_cov_nth; [exact Hfg | apply ridx_lt]. }
split; [exact Hsv|]. split.
{ rewrite Hrs. unfold resv_cov in Hrv. destruct (ss_resv P) as [a|], (ss_resv L) as [b|]; try discriminate; cbn.
  - rewrite subst_denot, (sv_eqv_sound E _ _ Hrv). reflexivity.
  - reflexivity. }
split; [exact Hfrm|]. split; [exact Hrom|]. split.
{ intros r. rewrite (Hr r). unfold sr_get. destruct (bv_eqb r 0); [reflexivity|].
  symmetry. apply lst_cov_nth; [exact Hrg | apply ridx_lt]. }
split; [exact (mem_ok_cov segs E s (ms_mem ms) _ _ Hwf Hmc Hm)|].
split; [exact (atoms_covX_sound E s _ _ HG Ha)|].
split; [exact (conds_cov_sound E s _ _ HG Hc) | exact (alias_cov_sound E s _ _ HG Hal)].
Qed.
End s.

(* ---------- the extent component ---------- *)
Definition lsub_eq (s : ren) (G : facts) (F : list (lin * lin)) (a b : lin) : bool :=
match lsubst G F s a with Some a' => lin_eqb a' b | None => false end.
Definition xc_cov (s : ren) (G : facts) (F : list (lin * lin)) (l : xregion) (c : xchunk) : bool :=
match lsubst G F s (xc_lo c), lsubst G F s (xc_hi c) with
| Some a, Some b => existsb (fun d => lin_le G F (xc_lo d) a && lin_le G F b (xc_hi d)) (xr_zs l)
| _, _ => false
end.
Definition xr_cov (s : ren) (G : facts) (F : list (lin * lin)) (p l : xregion) : bool :=
lsub_eq s G F (xr_lo p) (xr_lo l) && lsub_eq s G F (xr_hi p) (xr_hi l) && forallb (xc_cov s G F l) (xr_zs p).
Fixpoint xrs_cov (s : ren) (G : facts) (F : list (lin * lin)) (ps ls : list xregion) : bool :=
match ps, ls with
| [], [] => true
| p :: pt, l :: lt => xr_cov s G F p l && xrs_cov s G F pt lt
| _, _ => false
end.
Definition lf_cov (s : ren) (G : facts) (F : list (lin * lin)) (p : lin * lin) : bool :=
match lsubst G F s (fst p), lsubst G F s (snd p) with Some a, Some b => lin_le G F a b | _, _ => false end.
Definition x_cov (s : ren) (G : facts) (XP XL : xst) : bool :=
forallb (lf_cov s G (xs_le XL)) (xs_le XP) && xrs_cov s G (xs_le XL) (xs_rs XP) (xs_rs XL).

Lemma lsub_eq_sound : forall E s G F a b, facts_ok E G -> lfacts_ok E F -> lsub_eq s G F a b = true ->
  lden (renv E s) a = lden E b.
Proof.
intros E s G F a b HG HF H. unfold lsub_eq in H. destruct (lsubst G F s a) as [a'|] eqn:Hs; [|discriminate].
rewrite (lsubst_sound E G F s a a' HG HF Hs). exact (lin_eqb_sound E _ _ H).
Qed.

Lemma xrs_cov_nth : forall s G F ps ls, xrs_cov s G F ps ls = true ->
  forall j p, nth_error ps j = Some p -> exists l, nth_error ls j = Some l /\ xr_cov s G F p l = true.
Proof.
intros s G F ps. induction ps as [|p0 pt IH]; intros ls H j p Hj; destruct ls as [|l0 lt]; cbn in H; try discriminate.
- destruct j; discriminate.
- apply andb_prop in H as [H1 H2]. destruct j as [|j]; cbn in Hj |- *.
  + injection Hj as <-. exists l0. split; [reflexivity | exact H1].
  + exact (IH lt H2 j p Hj).
Qed.

Lemma mem_cov_In : forall s rs rs', mem_cov s rs rs' = true -> forall r, In r rs -> exists r', In r' rs' /\ region_cov s r r' = true.
Proof.
intros s rs. induction rs as [|r0 t IH]; intros rs' H r Hin; destruct rs' as [|r0' t']; cbn in H; try discriminate; [destruct Hin|].
apply andb_prop in H as [H1 H2]. destruct Hin as [<-|Hin].
- exists r0'. split; [left; reflexivity | exact H1].
- destruct (IH t' H2 r Hin) as (r' & Hr' & Hc). exists r'. split; [right; exact Hr' | exact Hc].
Qed.

Section x.
Variable segs : list Segment.

Lemma x_cov_sound : forall E s G XP XL m rsP rsL, facts_ok E G -> x_cov s G XP XL = true ->
  mem_cov s rsP rsL = true -> ext_ok segs E m rsL XL -> ext_ok segs (renv E s) m rsP XP.
Proof.
intros E s G XP XL m rsP rsL HG H Hmc (HF & Hok & Hd & Hpw). unfold x_cov in H. apply andb_prop in H as [Hlf Hxr].
assert (XR : forall j p, nth_error (xs_rs XP) j = Some p -> exists l, nth_error (xs_rs XL) j = Some l
   /\ lden (renv E s) (xr_lo p) = lden E (xr_lo l) /\ lden (renv E s) (xr_hi p) = lden E (xr_hi l)
   /\ forallb (xc_cov s G (xs_le XL) l) (xr_zs p) = true).
{ intros j p Hj. destruct (xrs_cov_nth _ _ _ _ _ Hxr j p Hj) as (l & Hl & Hc). exists l. split; [exact Hl|].
  unfold xr_cov in Hc. repeat rewrite andb_true_iff in Hc. destruct Hc as ((H1 & H2) & H3).
  split; [exact (lsub_eq_sound E s G _ _ _ HG HF H1)|]. split; [exact (lsub_eq_sound E s G _ _ _ HG HF H2) | exact H3]. }
split; [|split; [|split]].
- unfold lfacts_ok. rewrite Forall_forall. intros p Hp. rewrite forallb_forall in Hlf. pose proof (Hlf p Hp) as Hc.
  unfold lf_cov in Hc. destruct (lsubst G (xs_le XL) s (fst p)) as [a|] eqn:Ha; [|discriminate].
  destruct (lsubst G (xs_le XL) s (snd p)) as [b|] eqn:Hb; [|discriminate].
  rewrite (lsubst_sound E G _ s _ _ HG HF Ha), (lsubst_sound E G _ s _ _ HG HF Hb). exact (lin_le_sound E G _ _ _ HG HF Hc).
- apply Forall_forall. intros p Hp. apply In_nth_error in Hp as (j & Hj).
  destruct (XR j p Hj) as (l & Hl & E1 & E2 & Hcs). pose proof (nth_error_In _ _ Hl) as Hlin.
  rewrite Forall_forall in Hok. destruct (Hok l Hlin) as (X1 & X2 & Xw & Xc).
  unfold xreg_ok, in_x. rewrite E1, E2. split; [exact X1|]. split; [exact X2|]. split; [exact Xw|].
  apply Forall_forall. intros c Hc a Ha. rewrite forallb_forall in Hcs. pose proof (Hcs c Hc) as Hcc.
  unfold xc_cov in Hcc. destruct (lsubst G (xs_le XL) s (xc_lo c)) as [lo|] eqn:Hlo; [|discriminate].
  destruct (lsubst G (xs_le XL) s (xc_hi c)) as [hi|] eqn:Hhi; [|discriminate].
  apply existsb_exists in Hcc as (d & Hdin & Hdd). apply andb_prop in Hdd as [D1 D2].
  pose proof (lin_le_sound E G _ _ _ HG HF D1). pose proof (lin_le_sound E G _ _ _ HG HF D2).
  rewrite (lsubst_sound E G _ s _ _ HG HF Hlo), (lsubst_sound E G _ s _ _ HG HF Hhi) in Ha.
  rewrite Forall_forall in Xc. destruct (Xc d Hdin a ltac:(lia)) as [Hx Hz]. unfold in_x in Hx |- *. rewrite E1, E2. split; [exact Hx | exact Hz].
- apply Forall_forall. intros p Hp. apply In_nth_error in Hp as (j & Hj).
  destruct (XR j p Hj) as (l & Hl & E1 & E2 & _). pose proof (nth_error_In _ _ Hl) as Hlin.
  rewrite Forall_forall in Hd. pose proof (Hd l Hlin) as Hdl. rewrite Forall_forall in Hdl |- *. intros r Hr.
  destruct (mem_cov_In s rsP rsL Hmc r Hr) as (r' & Hr' & Hrc). destruct (region_cov_spec E s r r' Hrc) as (Hb & H1 & H2 & _).
  pose proof (Hdl r' Hr') as Hx. unfold xr_disj in *. rewrite E1, E2, Hb, H1, H2. exact Hx.
- intros i j p1 p2 Hij H1 H2. destruct (XR i p1 H1) as (l1 & Hl1 & A1 & A2 & _). destruct (XR j p2 H2) as (l2 & Hl2 & B1 & B2 & _).
  pose proof (Hpw i j l1 l2 Hij Hl1 Hl2) as Hx. unfold xx_disj in *. rewrite A1, A2, B1, B2. exact Hx.
Qed.

Context {fx : FPState}.

Definition ss_coversE (ps : list nat) (s : ren) (P L : sx) : bool :=
ss_coversA ps s (sx_ss P) (sx_ss L) && x_cov s (ss_facts (sx_ss L)) (sx_x P) (sx_x L).

Theorem ss_coversE_sound : forall ps s P L E ms, ss_coversE ps s P L = true -> st_okFX segs E L ms ->
  st_okFX segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H [HS HX]. unfold ss_coversE in H. apply andb_prop in H as [H1 H2].
destruct (ss_coversA_sound segs ps s _ _ E ms H1 HS) as (HP & Hpar & Hed). split; [|split; assumption].
split; [exact HP|]. pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
unfold ss_coversA in H1. repeat rewrite andb_true_iff in H1. destruct H1 as ((((((((( _ & _) & _) & _) & _) & _) & Hmc) & _) & _) & _).
exact (x_cov_sound E s _ _ _ (ms_mem ms) _ _ HG H2 Hmc HX).
Qed.
End x.

(* ---------- the loop rule ---------- *)
Section c. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.

Definition add_condE (s : sx) (c : acond) : sx := SX (add_cond (sx_ss s) c) (sx_x s).

Fixpoint run_stopsE (fuel : nat) (stops : list Z) (s : sx) : sx * run_status :=
match fuel with
| O => (s, RS_running)
| S f => if existsb (Z.eqb (ss_pc (sx_ss s))) stops then (s, RS_running) else
  match sym_stepE segs tbl s with
  | XRun s' => run_stopsE f stops s'
  | XEcall s' => (s', RS_ecall)
  | XStop why => (s, RS_stopped why)
  end
end.

Fixpoint exploreE (fuel : nat) (stops : list Z) (d : nat) (s : sx) : option (list sx) :=
match d with
| O => None
| S d' =>
  let br := fun s c a b =>
    match exploreE fuel stops d' (add_condE s (mkAC c a b)), exploreE fuel stops d' (add_condE s (mkAC (neg_bc c) a b)) with
    | Some l1, Some l2 => Some (l1 ++ l2)
    | _, _ => None
    end in
  match sym_stepE segs tbl s with
  | XRun s1 =>
    match run_stopsE fuel stops s1 with
    | (s2, RS_running) => Some [s2]
    | (s2, RS_stopped (SR_branch c a b)) => br s2 c a b
    | _ => None
    end
  | XStop (SR_branch c a b) => br s c a b
  | _ => None
  end
end.

Record loopspecE := LSE {
  lse_inv : sx; lse_meas : meas; lse_params : list nat; lse_depth : nat; lse_fuel : nat; lse_stops : list Z }.

Definition mk_renE (ps : list nat) (P L : sx) : ren := mk_ren ps (sx_ss P) (sx_ss L).
Definition back_okE (P : sx) (m : meas) (ps : list nat) (L : sx) : bool :=
let s := mk_renE ps P L in ss_coversE ps s P L && meas_dec (ss_facts (sx_ss L)) s m.

Definition loop_check_e (ls : loopspecE) : option (list sx) :=
let P := lse_inv ls in
let pc := ss_pc (sx_ss P) in
match exploreE (lse_fuel ls) (pc :: lse_stops ls) (lse_depth ls) P with
| None => None
| Some leaves =>
  if forallb (fun L => if Z.eqb (ss_pc (sx_ss L)) pc then back_okE P (lse_meas ls) (lse_params ls) L
                       else existsb (Z.eqb (ss_pc (sx_ss L))) (lse_stops ls)) leaves
  then Some (List.filter (fun L => negb (Z.eqb (ss_pc (sx_ss L)) pc)) leaves) else None
end.

Section g.
Hypothesis Htbl : table_ok segs tbl.

Lemma pc_none : forall E s ms, st_okFX segs E s ms -> ms_svc_pending ms = None.
Proof. intros E s ms ((_ & _ & Hp & _) & _). exact Hp. Qed.

Lemma run_stopsE_sound : forall fuel stops E s s' st ms,
st_okFX segs E s ms -> run_stopsE fuel stops s = (s', st) ->
exists ms', msteps segs ms ms' /\
match st with
| RS_ecall => st_okF_ecall segs E (sx_ss s') ms' /\ ext_ok segs E (ms_mem ms') (ss_mem (sx_ss s')) (sx_x s')
| _ => st_okFX segs E s' ms'
end.
Proof.
induction fuel as [|fuel IH]; intros stops E s s' st ms HS H; cbn [run_stopsE] in H.
- injection H as <- <-. exists ms. split; [apply mst_refl | exact HS].
- destruct (existsb (Z.eqb (ss_pc (sx_ss s))) stops).
  { injection H as <- <-. exists ms. split; [apply mst_refl | exact HS]. }
  destruct (sym_stepE segs tbl s) as [s1|s1|why] eqn:Hs.
  + destruct (sym_stepE_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & Hstep & HS1).
    destruct (IH stops E s1 s' st ms1 HS1 H) as (ms' & Hms & HS').
    exists ms'. split; [|exact HS']. eapply mst_step; [exact (pc_none E s ms HS) | exact Hstep | exact Hms].
  + injection H as <- <-.
    destruct (sym_stepE_ecall segs tbl Htbl E s s1 ms HS Hs) as (ms1 & Hstep & HS1 & HX1).
    exists ms1. split; [|split; assumption].
    eapply mst_step; [exact (pc_none E s ms HS) | exact Hstep | apply mst_refl].
  + injection H as <- <-. exists ms. split; [apply mst_refl | exact HS].
Qed.

Lemma exploreE_sound : forall fuel stops d s leaves E ms, exploreE fuel stops d s = Some leaves ->
  st_okFX segs E s ms -> exists L ms', In L leaves /\ msteps segs ms ms' /\ st_okFX segs E L ms'.
Proof.
intros fuel stops d. induction d as [|d IH]; intros s leaves E ms H HS; cbn [exploreE] in H; [discriminate|].
assert (BR : forall s0 c a b ms0, msteps segs ms ms0 -> st_okFX segs E s0 ms0 ->
  match exploreE fuel stops d (add_condE s0 (mkAC c a b)), exploreE fuel stops d (add_condE s0 (mkAC (neg_bc c) a b)) with
  | Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end = Some leaves ->
  exists L ms', In L leaves /\ msteps segs ms ms' /\ st_okFX segs E L ms').
{ intros s0 c a b ms0 H0 HS0 Hb.
  destruct (exploreE fuel stops d (add_condE s0 (mkAC c a b))) as [l1|] eqn:H1; [|discriminate].
  destruct (exploreE fuel stops d (add_condE s0 (mkAC (neg_bc c) a b))) as [l2|] eqn:H2; [|discriminate].
  injection Hb as <-.
  apply (st_okFX_branch segs E s0 ms0 _ c a b HS0); intros _ HSc.
  - destruct (IH _ _ E ms0 H1 HSc) as (L & ms' & HL & Hm & HL').
    exists L, ms'. split; [apply in_or_app; left; exact HL|]. split; [eapply msteps_trans; eauto | exact HL'].
  - destruct (IH _ _ E ms0 H2 HSc) as (L & ms' & HL & Hm & HL').
    exists L, ms'. split; [apply in_or_app; right; exact HL|]. split; [eapply msteps_trans; eauto | exact HL']. }
destruct (sym_stepE segs tbl s) as [s1|s1|why] eqn:Hs; [| discriminate |].
- destruct (sym_stepE_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & Hstep & HS1).
  assert (H01 : msteps segs ms ms1) by (eapply mst_step; [exact (pc_none E s ms HS) | exact Hstep | apply mst_refl]).
  destruct (run_stopsE fuel stops s1) as [s2 st] eqn:Hr.
  destruct (run_stopsE_sound fuel stops E s1 s2 st ms1 HS1 Hr) as (ms2 & H12 & HS2).
  assert (H02 : msteps segs ms ms2) by (eapply msteps_trans; eauto).
  destruct st as [| |why]; [| discriminate |].
  + injection H as <-. exists s2, ms2. split; [left; reflexivity|]. split; [exact H02 | exact HS2].
  + destruct why; try discriminate. exact (BR s2 c a b ms2 H02 HS2 H).
- destruct why; try discriminate. exact (BR s c a b ms (mst_refl _ _) HS H).
Qed.

Theorem loop_sound_e : forall ls exits, loop_check_e ls = Some exits ->
  forall E ms, st_okFX segs E (lse_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okFX segs E' L ms'
    /\ (forall n, In n (lse_params ls) -> ew E' n = ew E n) /\ ed E' = ed E.
Proof.
intros ls exits Hck. unfold loop_check_e in Hck.
set (P := lse_inv ls) in *. set (pc := ss_pc (sx_ss P)) in *. set (stops := pc :: lse_stops ls) in *.
destruct (exploreE (lse_fuel ls) stops (lse_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
assert (Hind : forall n E ms, rank E (lse_meas ls) = n -> st_okFX segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc (sx_ss L)) pc)) leaves) /\ msteps segs ms ms'
    /\ st_okFX segs E' L ms' /\ (forall n, In n (lse_params ls) -> ew E' n = ew E n) /\ ed E' = ed E).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (exploreE_sound _ _ _ P leaves E ms Hex HS) as (L & ms1 & HL & Hm1 & HS1).
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc (sx_ss L)) pc) eqn:Hpc.
  - unfold back_okE in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (s := mk_renE (lse_params ls) P L) in *.
    destruct (ss_coversE_sound segs (lse_params ls) s P L E ms1 Hcov HS1) as (HP & Hpar & Hed).
    pose proof HS1 as ((_ & _ & _ & _ & _ & _ & _ & _ & HG) & _).
    pose proof (meas_dec_sound E _ s (lse_meas ls) HG Hdec) as Hlt.
    destruct (IH (rank (renv E s) (lse_meas ls)) ltac:(lia) (renv E s) ms1 eq_refl HP)
      as (L2 & ms2 & E2 & HL2 & Hm2 & HS2 & Hpar2 & Hed2).
    exists L2, ms2, E2. split; [exact HL2|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [intros x Hx; rewrite (Hpar2 x Hx); exact (Hpar x Hx) | congruence].
  - exists L, ms1, E. split; [apply filter_In; split; [exact HL | rewrite Hpc; reflexivity]|].
    split; [exact Hm1|]. split; [exact HS1|]. split; [reflexivity | reflexivity]. }
intros E ms HS. exact (Hind _ E ms eq_refl HS).
Qed.
End g.
End c.

Print Assumptions loop_sound_e.

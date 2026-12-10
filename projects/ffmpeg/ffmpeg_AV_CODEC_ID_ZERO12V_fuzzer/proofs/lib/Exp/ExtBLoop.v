(* The loop rule over sym_stepB: absence facts (pt_abs, ncover), covering (bcovers), measures over lin terms, and
   loop_sound_b, with an environment that grows at fresh atoms (all >= the invariant's floor). *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin.
Import ListNotations.
Open Scope Z_scope.

(* ---------- closed terms and substitution ---------- *)
Lemma svc_denot : forall E E' v, svc v = true -> sv_denot E v = sv_denot E' v.
Proof.
intros E E' v. induction v; cbn [svc sv_denot]; intros H; try discriminate; try reflexivity;
repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end;
repeat match goal with IH : svc ?a = true -> _, H : svc ?a = true |- _ => rewrite (IH H); clear IH end; reflexivity.
Qed.

Lemma sv_denot_ew : forall E E' v, (forall n, ew E n = ew E' n) -> ed E = ed E' -> sv_denot E v = sv_denot E' v.
Proof.
intros E E' v Hw Hd. induction v; cbn [sv_denot]; try reflexivity;
repeat match goal with IH : sv_denot E ?a = sv_denot E' ?a |- _ => rewrite IH; clear IH end; try reflexivity.
- rewrite Hw. reflexivity.
- unfold data_word. rewrite Hd. reflexivity.
Qed.

Lemma renv_ew_same : forall E sg, Forall (fun p => sv_denot E (snd p) = ew E (fst p)) sg -> forall n, ew (renv E sg) n = ew E n.
Proof.
intros E sg H n. cbn [renv ew]. induction sg as [|[m v] t IH]; cbn [ren_lookup]; [reflexivity|].
inversion H as [|? ? H1 H2]. subst. destruct (Nat.eqb m n) eqn:Hm.
- apply Nat.eqb_eq in Hm. subst. exact H1.
- exact (IH H2).
Qed.

Lemma cond_false_sound : forall E sg c, Forall (fun p => sv_denot E (snd p) = ew E (fst p)) sg -> acond_ok E c ->
  cond_false sg c = true -> False.
Proof.
intros E sg [cc a b] Hs Hc H. unfold cond_false, acond_ok in *. cbn [ac_a ac_b ac_c] in *.
repeat rewrite andb_true_iff in H. destruct H as ((Ha & Hb) & Hn).
assert (EQ : forall v, sv_denot E v = sv_denot E0 (subst sg v) \/ svc (subst sg v) = false).
{ intros v. destruct (svc (subst sg v)) eqn:Hv; [left|right; reflexivity].
  rewrite <- (svc_denot E E0 _ Hv), <- subst_denot. apply sv_denot_ew; [|reflexivity].
  intros n. symmetry. exact (renv_ew_same E sg Hs n). }
destruct (EQ a) as [Ea|Ea]; [|congruence]. destruct (EQ b) as [Eb|Eb]; [|congruence].
rewrite Ea, Eb in Hc. rewrite Hc in Hn. discriminate.
Qed.

(* ---------- input windows that equal the pattern ---------- *)
Lemma skipn_cons_nth : forall A (l : list A) m x, nth_error l m = Some x -> skipn m l = x :: skipn (S m) l.
Proof.
intros A l. induction l as [|y t IH]; intros m x H; destruct m; cbn in *; try discriminate.
- injection H as <-. reflexivity.
- exact (IH m x H).
Qed.

Lemma firstn_skipn_map : forall n m (l : list byte) (f : nat -> byte),
  (forall t, (t < n)%nat -> nth_error l (m + t) = Some (f t)) -> firstn n (skipn m l) = map f (seq 0 n).
Proof.
intros n. induction n as [|n IH]; intros m l f H; [reflexivity|].
rewrite (skipn_cons_nth _ l m (f O)) by (rewrite <- (H O ltac:(lia)); f_equal; lia).
cbn [firstn seq map]. f_equal. rewrite <- seq_shift, map_map.
apply (IH (S m) l (fun t => f (S t))). intros t Ht. rewrite <- (H (S t) ltac:(lia)). f_equal. lia.
Qed.

Lemma pat_word : forall E d i pat j n, pat_at E d i pat -> 0 <= j -> j + Z.of_nat n <= Z.of_nat (length pat) ->
  data_word E d (i + j) (N.of_nat n) = pat_val pat j n.
Proof.
intros E d i pat j n [Hi Hp] Hj Hn. unfold data_word, pat_val. rewrite Nat2N.id. f_equal.
apply firstn_skipn_map. intros t Ht. rewrite Z2Nat.inj_add by lia. rewrite <- Nat.add_assoc. apply Hp. lia.
Qed.

Lemma ldiff_sound : forall E a x j, ldiff a x = Some j -> lden E a = lden E x + j.
Proof.
intros E [xa ca] [xx cx] j H. unfold ldiff in H. cbn [fst snd] in H. pose proof (cancel_sum E xa xx) as Hc.
destruct (cancel xa xx) as [[|] [|]]; try discriminate. injection H as <-. cbn in Hc. unfold lden. cbn [fst snd]. lia.
Qed.

Lemma zl_eqb_eq : forall a b, zl_eqb a b = true -> a = b.
Proof.
intros a. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. subst. f_equal. exact (IH b H2).
Qed.

Lemma wsub_sound : forall E d s x pat ws, pat_at E d (lden E x - lden E s) pat -> Forall (xword_ok E) ws ->
  Forall (fun p => sv_denot E (snd p) = ew E (fst p)) (flat_map (wsub1 d s x pat) ws).
Proof.
intros E d s x pat ws Hp Hw. induction ws as [|w t IH]; cbn [flat_map]; [constructor|].
inversion Hw as [|? ? Hw1 Hw2]. subst. apply Forall_app. split; [|exact (IH Hw2)].
unfold wsub1. destruct (Nat.eqb (xw_d w) d && lin_eqb (xw_s w) s) eqn:H1; [|constructor].
apply andb_prop in H1 as [Hd Hs]. apply Nat.eqb_eq in Hd. pose proof (lin_eqb_sound E _ _ Hs) as Es.
destruct (ldiff (xw_a w) x) as [j|] eqn:Hj; [|constructor]. pose proof (ldiff_sound E _ _ _ Hj) as Ej.
destruct ((0 <=? j) && (j + Z.of_nat (xw_n w) <=? Z.of_nat (length pat)) && (xw_n w <=? 8)%nat) eqn:Hc; [|constructor].
repeat rewrite andb_true_iff in Hc. destruct Hc as ((Hj0 & Hjn) & _). apply Z.leb_le in Hj0, Hjn.
constructor; [|constructor]. cbn [fst snd sv_denot]. unfold xword_ok in Hw1. rewrite Hw1, Ej, Es, Hd.
f_equal. replace (lden E x + j - lden E s) with (lden E x - lden E s + j) by lia. symmetry. apply pat_word; assumption.
Qed.

Lemma conds_ok_In : forall E l c, conds_ok E l -> In c l -> acond_ok E c.
Proof. intros E l. induction l as [|c0 t IH]; intros c H Hin; [destruct Hin|]. destruct H as [H1 H2]. destruct Hin as [<-|Hin]; auto. Qed.

Lemma pt_abs_sound : forall E ws cs d s x pat, Forall (xword_ok E) ws -> conds_ok E cs -> pt_abs ws cs d s x pat = true ->
  ~ pat_at E d (lden E x - lden E s) pat.
Proof.
intros E ws cs d s x pat Hw Hc H Hp. unfold pt_abs in H. apply existsb_exists in H as (c & Hin & Hf).
exact (cond_false_sound E _ c (wsub_sound E d s x pat ws Hp Hw) (conds_ok_In E cs c Hc Hin) Hf).
Qed.

Lemma ncover_sound : forall E G F ns ws d s pat fuel cur hi, facts_ok E G -> lfacts_ok E F ->
  Forall (xnt_ok E) ns -> Forall (xword_ok E) ws -> ncover G F ns ws d s pat fuel cur hi = true ->
  forall a, lden E cur <= a < lden E hi -> ~ pat_at E d (a - lden E s) pat.
Proof.
intros E G F ns ws d s pat fuel. induction fuel as [|f IH]; intros cur hi HG HF Hn Hw H a Ha; cbn [ncover] in H.
- rewrite orb_false_r in H. pose proof (lin_le_sound E G F _ _ HG HF H). lia.
- apply orb_prop in H as [H|H]; [pose proof (lin_le_sound E G F _ _ HG HF H); lia|].
  apply orb_prop in H as [H|H].
  + apply existsb_exists in H as (n & Hin & Hc). repeat rewrite andb_true_iff in Hc. destruct Hc as ((((H1 & H2) & H3) & H4) & H5).
    apply Nat.eqb_eq in H1. pose proof (lin_eqb_sound E _ _ H2) as Es. apply zl_eqb_eq in H3.
    pose proof (lin_le_sound E G F _ _ HG HF H4) as Hl.
    destruct (Z_lt_le_dec a (lden E (xn_hi n))) as [Hlt|Hge].
    * rewrite Forall_forall in Hn. pose proof (Hn n Hin a ltac:(lia)) as Hna. rewrite H1, Es, H3 in Hna. exact Hna.
    * exact (IH (xn_hi n) hi HG HF Hn Hw H5 a ltac:(lia)).
  + apply andb_prop in H as [H1 H2]. destruct (Z.eq_dec a (lden E cur)) as [->|Hne].
    * exact (pt_abs_sound E ws (f_conds G) d s cur pat Hw (proj1 (proj2 HG)) H1).
    * apply (IH (ladd cur ([], 1)) hi HG HF Hn Hw H2 a). rewrite ladd_den. unfold lden at 2. cbn [asum fst snd]. lia.
Qed.

(* ---------- covering ---------- *)
Section c.
Variable segs : list Segment.
Context {fx : FPState}.

Lemma ext_ok_lf : forall E m rs X F, ext_ok segs E m rs X -> lfacts_ok E F -> ext_ok segs E m rs (XS (xs_rs X) F).
Proof. intros E m rs X F (_ & H2 & H3 & H4) HF. split; [exact HF|]. split; [exact H2|]. split; assumption. Qed.

Theorem bcovers_sound : forall ps s P L E ms, bcovers ps s P L = true -> st_okB segs E L ms ->
  st_okB segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H ((HS & HX) & Hd & Hw & Hn). unfold bcovers in H. repeat rewrite andb_true_iff in H.
destruct H as ((((H1 & H2) & H3) & H4) & H5).
set (G := ss_facts (bss L)) in *. set (F := lf_all G (xs_le (bxx L))) in *.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). pose proof HX as (HF0 & _).
assert (HF : lfacts_ok E F) by exact (lf_all_ok E G _ HG HF0).
destruct (ss_coversA_sound segs ps s _ _ E ms H1 HS) as (HP & Hpar & Hed).
split; [|split; assumption].
assert (Hmc : mem_cov s (ss_mem (bss P)) (ss_mem (bss L)) = true).
{ unfold ss_coversA in H1. repeat rewrite andb_true_iff in H1. tauto. }
assert (HX' : ext_ok segs E (ms_mem ms) (ss_mem (bss L)) (XS (xs_rs (bxx L)) F)) by exact (ext_ok_lf E _ _ _ F HX HF).
split; [split; [exact HP | exact (x_cov_sound segs E s G _ _ (ms_mem ms) _ _ HG H2 Hmc HX')]|].
split; [|split].
- (* data extents *)
  rewrite forallb_forall in H3. apply Forall_forall. intros p Hp. pose proof (H3 p Hp) as Hc. unfold dcov in Hc.
  destruct (lsubst G F s (xd_lo p)) as [lo|] eqn:Hlo; [|discriminate].
  destruct (lsubst G F s (xd_hi p)) as [hi|] eqn:Hhi; [|discriminate].
  destruct (lsubst G F s (xd_s p)) as [sb|] eqn:Hsb; [|discriminate].
  apply existsb_exists in Hc as (l & Hl & Hcc). repeat rewrite andb_true_iff in Hcc. destruct Hcc as ((((C0 & C1) & C2) & C3) & C4).
  apply Nat.eqb_eq in C0.
  pose proof (lin_le_sound E G F _ _ HG HF C1). pose proof (lin_le_sound E G F _ _ HG HF C2).
  pose proof (lin_le_sound E G F _ _ HG HF C3). pose proof (lin_le_sound E G F _ _ HG HF C4).
  rewrite Forall_forall in Hd. destruct (Hd l Hl) as (D1 & D2 & D3 & Db & Dr & Dx).
  unfold xdata_ok, in_d. rewrite (lsubst_sound E G F s _ _ HG HF Hlo), (lsubst_sound E G F s _ _ HG HF Hhi), (lsubst_sound E G F s _ _ HG HF Hsb).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [|split].
  + intros a Ha. destruct (Db a ltac:(unfold in_d; lia)) as (b & Hb1 & Hb2). exists b. split; [|exact Hb2].
    cbn [ed renv]. rewrite <- C0. replace (a - lden E sb) with (a - lden E (xd_s l)) by lia. exact Hb1.
  + apply Forall_forall. intros r Hr. destruct (mem_cov_In s _ _ Hmc r Hr) as (r' & Hr' & Hrc).
    destruct (region_cov_spec E s r r' Hrc) as (Hb & E1 & E2 & _). rewrite Forall_forall in Dr. pose proof (Dr r' Hr') as Hdr.
    unfold dr_disj in *. rewrite (lsubst_sound E G F s _ _ HG HF Hlo), (lsubst_sound E G F s _ _ HG HF Hhi), Hb, E1, E2. lia.
  + apply Forall_forall. intros y Hy. apply In_nth_error in Hy as (j & Hj).
    unfold x_cov in H2. apply andb_prop in H2 as [_ Hxr]. cbn [xs_le xs_rs] in Hxr.
    destruct (xrs_cov_nth _ _ _ _ _ Hxr j y Hj) as (yl & Hyl & Hyc). unfold xr_cov in Hyc. repeat rewrite andb_true_iff in Hyc.
    destruct Hyc as ((Y1 & Y2) & _).
    pose proof (lsub_eq_sound E s G F _ _ HG HF Y1) as EY1. pose proof (lsub_eq_sound E s G F _ _ HG HF Y2) as EY2.
    rewrite Forall_forall in Dx. pose proof (Dx yl (nth_error_In _ _ Hyl)) as Hdy.
    unfold dx_disj in *. rewrite (lsubst_sound E G F s _ _ HG HF Hlo), (lsubst_sound E G F s _ _ HG HF Hhi), EY1, EY2. lia.
- (* word facts *)
  destruct (bx_w P); [constructor | discriminate].
- (* absence facts *)
  rewrite forallb_forall in H5. apply Forall_forall. intros p Hp. pose proof (H5 p Hp) as Hc. unfold ncov in Hc.
  destruct (lsubst G F s (xn_lo p)) as [lo|] eqn:Hlo; [|discriminate].
  destruct (lsubst G F s (xn_hi p)) as [hi|] eqn:Hhi; [|discriminate].
  destruct (lsubst G F s (xn_s p)) as [sb|] eqn:Hsb; [|discriminate].
  intros a Ha. rewrite (lsubst_sound E G F s _ _ HG HF Hlo), (lsubst_sound E G F s _ _ HG HF Hhi) in Ha.
  rewrite (lsubst_sound E G F s _ _ HG HF Hsb). unfold pat_at. cbn [ed renv]. fold (pat_at E (xn_d p) (a - lden E sb) (xn_pat p)).
  exact (ncover_sound E G F _ _ _ _ _ 8 lo hi HG HF Hn Hw Hc a Ha).
Qed.

(* ---------- measures ---------- *)
Lemma bmeas_dec_sound : forall E G F s m, facts_ok E G -> lfacts_ok E F -> bmeas_dec G F s m = true ->
  (brank (renv E s) m < brank E m)%nat.
Proof.
intros E G F s [m|hi lo] HG HF H; cbn [bmeas_dec brank] in *; [exact (meas_dec_sound E G s m HG H)|].
destruct (lsubst G F s hi) as [h'|] eqn:Hh; [|discriminate]. destruct (lsubst G F s lo) as [l'|] eqn:Hl; [|discriminate].
apply andb_prop in H as [H1 H2]. pose proof (lin_le_sound E G F _ _ HG HF H1) as L1. pose proof (lin_le_sound E G F _ _ HG HF H2) as L2.
repeat rewrite ladd_den in L1. repeat rewrite ladd_den in L2. rewrite (lsubst_sound E G F s _ _ HG HF Hh), (lsubst_sound E G F s _ _ HG HF Hl).
replace (lden E ([], 1)) with 1 in * by reflexivity. lia.
Qed.

Lemma brank_agree : forall k E E' m, env_agree k E E' -> bmeas_lt k m = true -> brank E' m = brank E m.
Proof.
intros k E E' [[v|v b]|hi lo] HA H; cbn [bmeas_lt brank rank] in *.
- rewrite (sv_denot_agree k E E' v HA H). reflexivity.
- rewrite (sv_denot_agree k E E' v HA H). reflexivity.
- apply andb_prop in H as [H1 H2]. rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2). reflexivity.
Qed.

(* ---------- exploring ---------- *)
Lemma st_okB_branch : forall E s ms (Q : Prop) c a b, st_okB segs E s ms ->
  (branch_taken c (sv_denot E a) (sv_denot E b) = true -> st_okB segs E (add_condB s (mkAC c a b)) ms -> Q) ->
  (branch_taken c (sv_denot E a) (sv_denot E b) = false -> st_okB segs E (add_condB s (mkAC (neg_bc c) a b)) ms -> Q) ->
  Q.
Proof.
intros E s ms Q c a b (HSX & Hd & Hw & Hn) Ht Hf.
apply (st_okFX_branch segs E (bx_e s) ms Q c a b HSX).
- intros Hb HS'. apply Ht; [exact Hb|]. split; [exact HS'|]. split; [exact Hd|]. split; assumption.
- intros Hb HS'. apply Hf; [exact Hb|]. split; [exact HS'|]. split; [exact Hd|]. split; assumption.
Qed.

Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Lemma pcB_none : forall E s ms, st_okB segs E s ms -> ms_svc_pending ms = None.
Proof. intros E s ms (((_ & _ & Hp & _) & _) & _). exact Hp. Qed.

Lemma run_stopsB_sound : forall fuel stops E s s' st ms, st_okB segs E s ms -> run_stopsB segs tbl fuel stops s = (s', st) ->
  st <> RS_ecall -> exists ms' E', msteps segs ms ms' /\ st_okB segs E' s' ms' /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s.
Proof.
induction fuel as [|fuel IH]; intros stops E s s' st ms HS H Hne; cbn [run_stopsB] in H.
- injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl | reflexivity].
- destruct (existsb (Z.eqb (ss_pc (bss s))) stops).
  { injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl | reflexivity]. }
  destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs.
  + destruct (sym_stepB_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & E1 & Hstep & HS1 & HA1 & Hf1).
    destruct (IH stops E1 s1 s' st ms1 HS1 H Hne) as (ms' & E' & Hms & HS' & HA' & Hf').
    exists ms', E'. split; [eapply mst_step; [exact (pcB_none E s ms HS) | exact Hstep | exact Hms]|].
    split; [exact HS'|]. rewrite Hf1 in HA'. split; [eapply env_agree_trans; eauto | congruence].
  + injection H as <- <-. contradiction.
  + injection H as <- <-. exists ms, E. split; [apply mst_refl|]. split; [exact HS|]. split; [apply env_agree_refl | reflexivity].
Qed.

Lemma exploreB_sound : forall fuel stops d s leaves E ms, exploreB segs tbl fuel stops d s = Some leaves ->
  st_okB segs E s ms -> exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms'
    /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s.
Proof.
intros fuel stops d. induction d as [|d IH]; intros s leaves E ms H HS; cbn [exploreB] in H; [discriminate|].
assert (BR : forall s0 c a b ms0 E0, msteps segs ms ms0 -> st_okB segs E0 s0 ms0 -> env_agree (bx_fl s) E E0 -> bx_fl s0 = bx_fl s ->
  match exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b)), exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b)) with
  | Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end = Some leaves ->
  exists L ms' E', In L leaves /\ msteps segs ms ms' /\ st_okB segs E' L ms' /\ env_agree (bx_fl s) E E' /\ bx_fl L = bx_fl s).
{ intros s0 c a b ms0 E0 H0 HS0 HA0 Hf0 Hb.
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC c a b))) as [l1|] eqn:H1; [|discriminate].
  destruct (exploreB segs tbl fuel stops d (add_condB s0 (mkAC (neg_bc c) a b))) as [l2|] eqn:H2; [|discriminate].
  injection Hb as <-.
  apply (st_okB_branch E0 s0 ms0 _ c a b HS0); intros _ HSc.
  - destruct (IH _ _ E0 ms0 H1 HSc) as (L & ms' & E' & HL & Hm & HL' & HA' & Hf').
    exists L, ms', E'. split; [apply in_or_app; left; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl] in HA', Hf'. rewrite Hf0 in HA', Hf'. split; [eapply env_agree_trans; eauto | exact Hf'].
  - destruct (IH _ _ E0 ms0 H2 HSc) as (L & ms' & E' & HL & Hm & HL' & HA' & Hf').
    exists L, ms', E'. split; [apply in_or_app; right; exact HL|]. split; [eapply msteps_trans; eauto|]. split; [exact HL'|].
    cbn [add_condB bx_fl] in HA', Hf'. rewrite Hf0 in HA', Hf'. split; [eapply env_agree_trans; eauto | exact Hf']. }
destruct (sym_stepB segs tbl s) as [s1|s1|why] eqn:Hs; [| discriminate |].
- destruct (sym_stepB_sound segs tbl Htbl E s s1 ms HS Hs) as (ms1 & E1 & Hstep & HS1 & HA1 & Hf1).
  assert (H01 : msteps segs ms ms1) by (eapply mst_step; [exact (pcB_none E s ms HS) | exact Hstep | apply mst_refl]).
  destruct (run_stopsB segs tbl fuel stops s1) as [s2 st] eqn:Hr.
  destruct st as [| |why]; [| discriminate |].
  + destruct (run_stopsB_sound fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate)) as (ms2 & E2 & H12 & HS2 & HA2 & Hf2).
    injection H as <-. exists s2, ms2, E2. split; [left; reflexivity|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    rewrite Hf1 in HA2. split; [eapply env_agree_trans; eauto | congruence].
  + destruct (run_stopsB_sound fuel stops E1 s1 s2 _ ms1 HS1 Hr ltac:(discriminate)) as (ms2 & E2 & H12 & HS2 & HA2 & Hf2).
    destruct why; try discriminate. rewrite Hf1 in HA2.
    exact (BR s2 c a b ms2 E2 (msteps_trans _ _ _ _ H01 H12) HS2 (env_agree_trans _ _ _ _ HA1 HA2) (eq_trans Hf2 Hf1) H).
- destruct why; try discriminate. exact (BR s c a b ms E (mst_refl _ _) HS (env_agree_refl _ _) eq_refl H).
Qed.

Theorem loop_sound_b : forall ls exits, loop_check_b segs tbl ls = Some exits ->
  forall E ms, st_okB segs E (lsb_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okB segs E' L ms'
    /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E.
Proof.
intros ls exits Hck. unfold loop_check_b in Hck.
set (P := lsb_inv ls) in *. set (pc := ss_pc (bss P)) in *. set (stops := pc :: lsb_stops ls) in *.
destruct (forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls)) eqn:Hpre; [|discriminate].
apply andb_prop in Hpre as [Hps Hml]. rewrite forallb_forall in Hps.
destruct (exploreB segs tbl (lsb_fuel ls) stops (lsb_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
assert (Hind : forall n E ms, brank E (lsb_meas ls) = n -> st_okB segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) /\ msteps segs ms ms'
    /\ st_okB segs E' L ms' /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (exploreB_sound _ _ _ P leaves E ms Hex HS) as (L & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _).
  assert (Hpar1 : forall p, In p (lsb_params ls) -> ew E1 p = ew E p).
  { intros p Hp. apply (proj1 HA1). apply Nat.ltb_lt. exact (Hps p Hp). }
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc (bss L)) pc) eqn:Hpc.
  - unfold back_okB in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (s := mk_ren (lsb_params ls) (bss P) (bss L)) in *.
    destruct (bcovers_sound _ s P L E1 ms1 Hcov HS1) as (HP & Hpar & Hed).
    pose proof HS1 as (((_ & _ & _ & _ & _ & _ & _ & _ & HG) & (HF & _)) & _).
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
End c.

Print Assumptions loop_sound_b.

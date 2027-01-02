(* LinCov: LinFM's linear facts in the covers checks and the loop measure.
   strengthen P s G: before a covers check of P under s against a state with facts G, the facts are made stronger
     (an ordinary facts transform, so st_okF lifts by one lemma, st_okF_with_facts):
     - for every atom n of P renamed to SOff m c, m's range is narrowed to [lo_n - c, hi_n - c] (meet the old one)
       when lin_lb / lin_ub prove those bounds for SOff m 0;
     - every condition of P, renamed, that decideL proves is added to the conditions.
   ss_coversL / ss_covers3L: the facts are contradictory (lin_unsat), or ss_covers / ss_covers3 on the strengthened
     state.  Same conclusion as ss_covers_sound / ss_covers3_sound.
   meas_decL: meas_dec, or the same decrease decided by decideL (and, for MUp, the bound by lin_ub). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov JoinCov StepX LoopX EngBr ExtLin LinFM.
Import ListNotations.
Open Scope Z_scope.

Definition with_facts (ss : sstate) (G : facts) : sstate :=
  mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss) G.
Lemma st_okF_with_facts {fx : FPState} : forall segs E ss ms G, st_okF segs E ss ms -> facts_ok E G ->
  st_okF segs E (with_facts ss G) ms.
Proof.
intros segs E ss ms G (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _) HG.
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 HG)))))))).
Qed.

(* ---------- atom ranges ---------- *)
Definition narrow (C : lctx) (G : facts) (t : nat * Z * Z) : facts :=
  let '(m, lo, hi) := t in
  if ctx_lb C (SOff m 0) lo && ctx_ub C (SOff m 0) hi then
    let f := match atom_lookup (f_atoms G) m with
             | Some f => mkAF (Z.max lo (af_lo f)) (Z.min hi (af_hi f)) (af_al2 f)
             | None => mkAF lo hi 0 end in
    mkFacts ((m, f) :: f_atoms G) (f_conds G) (f_alias G)
  else G.
Lemma U_atom0 : forall E m, U E (SOff m 0) = bv_unsigned (ew E m).
Proof.
intros E m. rewrite U_SOff, Z.add_0_r. apply zcanon_id. pose proof (uat_range E m) as H. unfold uat, M64m1 in H.
unfold M64. lia.
Qed.
Lemma narrow_ok : forall E C G t, ctx_ok E C -> facts_ok E G -> facts_ok E (narrow C G t).
Proof.
intros E C G [[m lo] hi] H0 HG. unfold narrow.
destruct (ctx_lb C (SOff m 0) lo && ctx_ub C (SOff m 0) hi) eqn:Hc; [|exact HG].
apply andb_prop in Hc as [Hl Hh]. pose proof (ctx_lb_sound E C _ _ H0 Hl) as L. pose proof (ctx_ub_sound E C _ _ H0 Hh) as R.
rewrite U_atom0 in L, R. destruct HG as (HA & HC & HL). split; [|exact (conj HC HL)]. cbn [f_atoms].
split; [|exact HA].
destruct (atom_lookup (f_atoms G) m) as [f|] eqn:Hf.
- destruct (atom_lookup_ok E _ m f HA Hf) as (Hr & Hm & Ha). unfold afact_ok. cbn [af_lo af_hi af_al2].
  split; [split; [apply Z.max_lub | apply Z.min_glb]; lia|]. exact (conj Hm Ha).
- unfold afact_ok. cbn [af_lo af_hi af_al2]. split; [lia|]. split; [rewrite Z.pow_0_r; apply Z.mod_1_r | lia].
Qed.

(* the targets: an atom of P renamed to SOff m c must lie in P's range, so SOff m 0 in [lo - c, hi - c] *)
Definition targets (P : facts) (s : ren) : list (nat * Z * Z) :=
  flat_map (fun a => let '(n, f) := a in
    match ren_lookup s n with Some (SOff m c) => [(m, af_lo f - c, af_hi f - c)] | _ => [] end) (f_atoms P).
(* the conditions of P, renamed, that the linear facts decide *)
Definition add_dec (C : lctx) (G : facts) (ac : acond) : facts :=
  match ctx_decide C (ac_c ac) (ac_a ac) (ac_b ac) with
  | Some true => mkFacts (f_atoms G) (ac :: f_conds G) (f_alias G)
  | _ => G
  end.
Lemma add_dec_ok : forall E C G ac, ctx_ok E C -> facts_ok E G -> facts_ok E (add_dec C G ac).
Proof.
intros E C G ac H0 HG. unfold add_dec. destruct (ctx_decide C _ _ _) as [[|]|] eqn:Hd; try exact HG.
destruct HG as (HA & HC & HL). split; [exact HA|]. split; [|exact HL]. cbn [f_conds]. split; [|exact HC].
exact (ctx_decide_sound E C _ _ _ true H0 Hd).
Qed.
(* only the atoms and conditions the plain checks do not already cover; one context for all queries *)
Definition strengthen (P : facts) (s : ren) (G : facts) : facts :=
  let ts := List.filter (fun t => let '(m, lo, hi) := t in
              match atom_lookup (f_atoms G) m with Some f => negb ((lo <=? af_lo f) && (af_hi f <=? hi)) | None => true end)
            (targets P s) in
  let cs := List.filter (fun c => (has_atom (ac_a c) || has_atom (ac_b c)) && negb (is_true_ob (decide_cond2 G (ac_c c) (ac_a c) (ac_b c))))
            (map (fun c => mkAC (ac_c c) (subst s (ac_a c)) (subst s (ac_b c))) (f_conds P)) in
  let C := mkctx G (map (fun t => let '(m, _, _) := t in SOff m 0) ts ++ flat_map (fun c => [ac_a c; ac_b c]) cs) in
  fold_left (add_dec C) cs (fold_left (narrow C) ts G).
Lemma fold_narrow_ok : forall E C l G, ctx_ok E C -> facts_ok E G -> facts_ok E (fold_left (narrow C) l G).
Proof. intros E C l. induction l as [|t l IH]; intros G H0 HG; cbn [fold_left]; [exact HG | apply IH, narrow_ok; assumption]. Qed.
Lemma fold_add_dec_ok : forall E C l G, ctx_ok E C -> facts_ok E G -> facts_ok E (fold_left (add_dec C) l G).
Proof. intros E C l. induction l as [|t l IH]; intros G H0 HG; cbn [fold_left]; [exact HG | apply IH, add_dec_ok; assumption]. Qed.
Theorem strengthen_ok : forall E P s G, facts_ok E G -> facts_ok E (strengthen P s G).
Proof.
intros E P s G HG. unfold strengthen.
apply fold_add_dec_ok; [apply mkctx_ok'; exact HG|]. apply fold_narrow_ok; [apply mkctx_ok'; exact HG | exact HG].
Qed.

Definition ss_coversL (ps : list nat) (s : ren) (P L : sstate) : bool :=
  lin_unsat (ss_facts L) || ss_covers ps s P (with_facts L (strengthen (ss_facts P) s (ss_facts L))).
Definition ss_covers3L (ps : list nat) (s : ren) (P L : sstate) : bool :=
  lin_unsat (ss_facts L) || ss_covers3 ps s P (with_facts L (strengthen (ss_facts P) s (ss_facts L))).

Section s.
Variable segs : list Segment.
Context {fx : FPState}.
Lemma st_okF_facts : forall E L ms, st_okF segs E L ms -> facts_ok E (ss_facts L).
Proof. intros E L ms H. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.
Theorem ss_coversL_sound : forall ps s P L E ms, ss_coversL ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H HS. unfold ss_coversL in H. apply orb_prop in H as [H|H].
- exfalso. exact (lin_unsat_sound E _ (st_okF_facts E L ms HS) H).
- apply (ss_covers_sound segs ps s P _ E ms H). apply st_okF_with_facts; [exact HS|].
  apply strengthen_ok. exact (st_okF_facts E L ms HS).
Qed.
Theorem ss_covers3L_sound : forall ps s P L E ms, ss_covers3L ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H HS. unfold ss_covers3L in H. apply orb_prop in H as [H|H].
- exfalso. exact (lin_unsat_sound E _ (st_okF_facts E L ms HS) H).
- apply (ss_covers3_sound segs ps s P _ E ms H). apply st_okF_with_facts; [exact HS|].
  apply strengthen_ok. exact (st_okF_facts E L ms HS).
Qed.
End s.

(* ---------- the measure ---------- *)
Definition is_true_o (o : option bool) : bool := match o with Some true => true | _ => false end.
Definition meas_decL (G : facts) (s : ren) (m : meas) : bool :=
  meas_dec G s m || lin_unsat G ||
  match m with
  | MDown v => is_true_o (decideL G BC_LTU (subst s v) v)
  | MUp v b => is_true_o (decideL G BC_LTU v (subst s v)) && lin_ub G (subst s v) b
  end.
Theorem meas_decL_sound : forall E G s m, facts_ok E G -> meas_decL G s m = true -> (rank (renv E s) m < rank E m)%nat.
Proof.
intros E G s m HG H. unfold meas_decL in H. apply orb_prop in H as [H|H].
1: apply orb_prop in H as [H|H]; [exact (meas_dec_sound E G s m HG H) | exfalso; exact (lin_unsat_sound E G HG H)].
destruct m as [v|v b]; cbn [rank]; rewrite subst_denot.
- destruct (decideL G BC_LTU (subst s v) v) as [[|]|] eqn:Hd; try discriminate H.
  pose proof (decideL_sound E G _ _ _ true HG Hd) as Hb. cbn [branch_taken] in Hb.
  rewrite bv_ltu_unsigned in Hb. apply Z.ltb_lt in Hb. pose proof (bv_unsigned_in_range _ (sv_denot E (subst s v))) as R.
  unfold bv_modulus in R. lia.
- apply andb_prop in H as [H Hu].
  destruct (decideL G BC_LTU v (subst s v)) as [[|]|] eqn:Hd; try discriminate H.
  pose proof (decideL_sound E G _ _ _ true HG Hd) as Hb. cbn [branch_taken] in Hb.
  rewrite bv_ltu_unsigned in Hb. apply Z.ltb_lt in Hb.
  pose proof (lin_ub_sound E G _ b HG Hu) as Hh. unfold U in Hh. lia.
Qed.

Print Assumptions ss_coversL_sound.
Print Assumptions ss_covers3L_sound.
Print Assumptions meas_decL_sound.

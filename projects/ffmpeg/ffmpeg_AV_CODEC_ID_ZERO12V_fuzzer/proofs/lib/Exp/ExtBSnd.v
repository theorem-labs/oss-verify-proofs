(* Soundness of ExtBDef's step: the invariant st_okB, the linear facts from conditions and aliases, the frame of
   ExtMem's step, and sym_stepB_sound (over an environment extended at the fresh atom). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep YN3u.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef.
Import ListNotations.
Open Scope Z_scope.

(* ---------- linear facts from conditions and aliases ---------- *)
Lemma nw_sound : forall E G F a, facts_ok E G -> lfacts_ok E F -> nw G F a = true -> 0 <= lden E a <= M64m1.
Proof.
intros E G F a HG HF H. unfold nw in H. apply andb_prop in H as [H1 H2].
pose proof (lin_le_sound E G F _ _ HG HF H1). pose proof (lin_le_sound E G F _ _ HG HF H2).
unfold lden in *. cbn [asum fst snd] in *. lia.
Qed.

Lemma soff_val : forall E a x, 0 <= lden E ([a], x) <= M64m1 -> bv_unsigned (sv_denot E (SOff a x)) = lden E ([a], x).
Proof.
intros E a x H. rewrite denot_SOff. unfold lden, M64m1 in *. cbn [asum fst snd] in *. unfold uat in *.
rewrite zcanon_small; lia.
Qed.

Lemma cond_lin_sound : forall E G F c, facts_ok E G -> lfacts_ok E F -> acond_ok E c -> lfacts_ok E (cond_lin G F c).
Proof.
intros E G F [cc a b] HG HF Hc. unfold cond_lin, acond_ok, lfacts_ok in *. cbn [ac_a ac_b ac_c] in *.
destruct a as [| a x | | | | | | | | |]; try constructor. destruct b as [| b y | | | | | | | | |]; try constructor.
destruct (nw G F ([a], x)) eqn:H1; cbn [andb]; [|constructor]. destruct (nw G F ([b], y)) eqn:H2; [|constructor].
pose proof (soff_val E a x (nw_sound E G F _ HG HF H1)) as V1. pose proof (soff_val E b y (nw_sound E G F _ HG HF H2)) as V2.
unfold lden in *. cbn [asum fst snd] in *.
destruct cc; cbn [branch_taken] in Hc; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold lden; cbn [asum fst snd].
all: try (apply bv_eqb_true_iff in Hc; rewrite Hc in V1; lia).
all: try (rewrite bv_ltu_unsigned in Hc; apply Z.ltb_lt in Hc; lia).
all: (apply negb_true_iff in Hc; rewrite bv_ltu_unsigned in Hc; apply Z.ltb_ge in Hc; lia).
Qed.

Lemma alias_lin_sound : forall E G F p, facts_ok E G -> lfacts_ok E F -> sv_denot E (fst p) = sv_denot E (snd p) ->
  lfacts_ok E (alias_lin G F p).
Proof.
intros E G F [l r] HG HF Heq. cbn [fst snd] in Heq. unfold alias_lin, lfacts_ok.
destruct l as [| | op l1 l2 | | | | | | | |]; try constructor. destruct op; try constructor.
destruct l1 as [| a x | | | | | | | | |]; try constructor. destruct l2 as [| b y | | | | | | | | |]; try constructor.
destruct r as [| e z | | | | | | | | |]; try constructor.
destruct (nw G F ([a; b], x + y)) eqn:H1; cbn [andb]; [|constructor]. destruct (nw G F ([e], z)) eqn:H2; [|constructor].
pose proof (nw_sound E G F _ HG HF H1) as N1. pose proof (nw_sound E G F _ HG HF H2) as N2.
pose proof (soff_val E e z N2) as V2. rewrite <- Heq in V2. cbn [sv_denot] in V2.
rewrite zalu64_sound, unsigned_lit in V2. unfold zalu64, zalu_raw in V2.
unfold zcanon, M64 in V2. rewrite <- Zplus_mod, Z.mod_mod in V2 by lia.
unfold lden, M64m1 in *. cbn [asum fst snd] in *. unfold uat in *.
rewrite Z.mod_small in V2 by lia.
repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold lden; cbn [asum fst snd]; unfold uat; lia.
Qed.

Lemma lfacts_app : forall E a b, lfacts_ok E a -> lfacts_ok E b -> lfacts_ok E (a ++ b).
Proof. intros E a b Ha Hb. unfold lfacts_ok in *. apply Forall_app. split; assumption. Qed.

Lemma lf_all_ok : forall E G F, facts_ok E G -> lfacts_ok E F -> lfacts_ok E (lf_all G F).
Proof.
intros E G F HG HF. unfold lf_all. apply lfacts_app; [exact HF|]. apply lfacts_app.
- pose proof (proj1 (proj2 HG)) as Hc. induction (f_conds G) as [|c t IH]; cbn [flat_map]; [constructor|].
  destruct Hc as [Hc Ht]. apply lfacts_app; [exact (cond_lin_sound E G F c HG HF Hc) | exact (IH Ht)].
- pose proof (proj2 (proj2 HG)) as Ha. induction (f_alias G) as [|[l r] t IH]; cbn [flat_map]; [constructor|].
  destruct Ha as [Ha Ht]. apply lfacts_app; [exact (alias_lin_sound E G F (l, r) HG HF Ha) | exact (IH Ht)].
Qed.

(* ---------- environment agreement ---------- *)
Lemma lden_agree : forall k E E' a, env_agree k E E' -> lin_lt k a = true -> lden E' a = lden E a.
Proof.
intros k E E' [xs c] [HA _] H. unfold lden, lin_lt in *. cbn [fst snd] in *. f_equal.
induction xs as [|n t IH]; cbn [asum forallb] in *; [reflexivity|].
apply andb_prop in H as [Hn Ht]. apply Nat.ltb_lt in Hn. unfold uat. rewrite (HA n Hn). fold (uat E n). rewrite IH by exact Ht. reflexivity.
Qed.

Section e.
Variable segs : list Segment.
Context {fx : FPState}.

Lemma st_okF_agree : forall k E E' ss ms, st_okF segs E ss ms -> env_agree k E E' -> ss_atoms_ltF k ss = true ->
  st_okF segs E' ss ms.
Proof.
intros k E E' ss ms (Hf & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) HA Hat.
unfold ss_atoms_ltF in Hat. apply andb_prop in Hat as [Hat Hfr].
unfold ss_atoms_lt in Hat. apply andb_prop in Hat as [Hat Hrv]. apply andb_prop in Hat as [Hat HG].
apply andb_prop in Hat as [Hr Hm].
split; [eapply fregs_ok_agree; eauto|]. split; [exact H2|]. split; [exact H3|]. split.
{ rewrite H4. destruct (ss_resv ss) as [a|]; cbn; [|reflexivity]. rewrite (sv_denot_agree k E E') by assumption. reflexivity. }
split; [exact H5|]. split; [exact H6|]. split; [eapply regs_ok_agree; eauto|].
split; [eapply mem_ok_agree; eauto | eapply facts_ok_agree; eauto].
Qed.

Lemma ext_ok_agree : forall k E E' m rs X, env_agree k E E' -> mem_atoms_lt k rs = true -> x_atoms_lt k X = true ->
  ext_ok segs E m rs X -> ext_ok segs E' m rs X.
Proof.
intros k E E' m rs X HA Hm Hx (HF & Hok & Hd & Hpw). unfold x_atoms_lt in Hx. apply andb_prop in Hx as [Hxr Hxl].
rewrite forallb_forall in Hxr, Hxl.
assert (XB : forall x, In x (xs_rs X) -> lden E' (xr_lo x) = lden E (xr_lo x) /\ lden E' (xr_hi x) = lden E (xr_hi x)
   /\ forall c, In c (xr_zs x) -> lden E' (xc_lo c) = lden E (xc_lo c) /\ lden E' (xc_hi c) = lden E (xc_hi c)).
{ intros x Hin. pose proof (Hxr x Hin) as H. repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3).
  rewrite forallb_forall in H3. split; [exact (lden_agree k E E' _ HA H1)|]. split; [exact (lden_agree k E E' _ HA H2)|].
  intros c Hc. pose proof (H3 c Hc) as H4. apply andb_prop in H4 as [H4 H5].
  split; [exact (lden_agree k E E' _ HA H4) | exact (lden_agree k E E' _ HA H5)]. }
split; [|split; [|split]].
- unfold lfacts_ok in *. rewrite Forall_forall in HF |- *. intros p Hp. pose proof (Hxl p Hp) as H. apply andb_prop in H as [H1 H2].
  rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2). exact (HF p Hp).
- rewrite Forall_forall in Hok |- *. intros x Hin. destruct (XB x Hin) as (E1 & E2 & E3). destruct (Hok x Hin) as (X1 & X2 & Xw & Xc).
  unfold xreg_ok, in_x. rewrite E1, E2. split; [exact X1|]. split; [exact X2|]. split; [exact Xw|].
  rewrite Forall_forall in Xc |- *. intros c Hc a Ha. destruct (E3 c Hc) as [C1 C2]. rewrite C1, C2 in Ha.
  destruct (Xc c Hc a Ha) as [Hx Hz]. unfold in_x in Hx |- *. rewrite E1, E2. split; [exact Hx | exact Hz].
- rewrite Forall_forall in Hd |- *. intros x Hin. destruct (XB x Hin) as (E1 & E2 & _). pose proof (Hd x Hin) as Hdx.
  rewrite Forall_forall in Hdx |- *. intros r Hr. unfold xr_disj. rewrite E1, E2.
  unfold mem_atoms_lt in Hm. rewrite forallb_forall in Hm. pose proof (Hm r Hr) as Hra. unfold region_atoms_lt in Hra.
  apply andb_prop in Hra as [Hb _]. rewrite (base_val_agree k E E' _ HA Hb). exact (Hdx r Hr).
- intros i j x y Hij Hi Hj. destruct (XB x (nth_error_In _ _ Hi)) as (A1 & A2 & _). destruct (XB y (nth_error_In _ _ Hj)) as (B1 & B2 & _).
  unfold xx_disj. rewrite A1, A2, B1, B2. exact (Hpw i j x y Hij Hi Hj).
Qed.

(* ---------- the invariant ---------- *)
Definition in_d (E : env) (x : xdata) (a : Z) : Prop := lden E (xd_lo x) <= a < lden E (xd_hi x).
Definition dr_disj (E : env) (x : xdata) (r : region) : Prop :=
  lden E (xd_hi x) <= base_val E (r_base r) + r_lo r \/ base_val E (r_base r) + r_hi r <= lden E (xd_lo x).
Definition dx_disj (E : env) (x : xdata) (y : xregion) : Prop :=
  lden E (xd_hi x) <= lden E (xr_lo y) \/ lden E (xr_hi y) <= lden E (xd_lo x).
Definition xdata_ok (E : env) (m : word -> option byte) (rs : smem) (xs : list xregion) (x : xdata) : Prop :=
  0 <= lden E (xd_lo x) /\ lden E (xd_hi x) <= 2 ^ 64 /\ lden E (xd_s x) <= lden E (xd_lo x)
  /\ (forall a, in_d E x a -> exists b, nth_error (ed E (xd_d x)) (Z.to_nat (a - lden E (xd_s x))) = Some b
                                        /\ mbyte segs m a = Some b)
  /\ Forall (dr_disj E x) rs /\ Forall (dx_disj E x) xs.
Definition xword_ok (E : env) (w : xword) : Prop :=
  ew E (xw_k w) = Z_to_bv 64 (data_word E (xw_d w) (lden E (xw_a w) - lden E (xw_s w)) (N.of_nat (xw_n w))).
Definition pat_at (E : env) (d : nat) (i : Z) (pat : list Z) : Prop :=
  0 <= i /\ forall j, (j < length pat)%nat -> nth_error (ed E d) (Z.to_nat i + j) = Some (Z_to_bv 8 (nth j pat 0)).
Definition xnt_ok (E : env) (x : xnt) : Prop :=
  forall a, lden E (xn_lo x) <= a < lden E (xn_hi x) -> ~ pat_at E (xn_d x) (a - lden E (xn_s x)) (xn_pat x).
Definition st_okB (E : env) (s : bx) (ms : machine_state) : Prop :=
  st_okFX segs E (bx_e s) ms
  /\ Forall (xdata_ok E (ms_mem ms) (ss_mem (bss s)) (xs_rs (bxx s))) (bx_d s)
  /\ Forall (xword_ok E) (bx_w s) /\ Forall (xnt_ok E) (bx_n s).

Lemma st_okB_FX : forall E s ms, st_okB E s ms -> st_okFX segs E (bx_e s) ms.
Proof. intros E s ms H. exact (proj1 H). Qed.
Lemma st_okFX_B : forall E e ms fl, st_okFX segs E e ms -> st_okB E (BX e [] [] [] fl) ms.
Proof. intros E e ms fl H. split; [exact H|]. split; [constructor|]. split; constructor. Qed.

Definition xb (x : xregion) : lin * lin := (xr_lo x, xr_hi x).

Lemma dr_disj_skel : forall E x rs rs', skeleton rs' = skeleton rs -> Forall (dr_disj E x) rs -> Forall (dr_disj E x) rs'.
Proof.
intros E x rs. induction rs as [|r t IH]; intros rs' Hs Hd; destruct rs' as [|r' t']; try discriminate; [constructor|].
cbn in Hs. injection Hs as Hb Hlo Hhi _ _ Ht. inversion Hd as [|? ? Hd1 Hd2]. subst. constructor; [|exact (IH t' Ht Hd2)].
unfold dr_disj in *. rewrite Hb, Hlo, Hhi. exact Hd1.
Qed.
Lemma dx_disj_xb : forall E x xs xs', map xb xs' = map xb xs -> Forall (dx_disj E x) xs -> Forall (dx_disj E x) xs'.
Proof.
intros E x xs. induction xs as [|y t IH]; intros xs' Hs Hd; destruct xs' as [|y' t']; try discriminate; [constructor|].
cbn in Hs. injection Hs as Hlo Hhi Ht. inversion Hd as [|? ? Hd1 Hd2]. subst. constructor; [|exact (IH t' Ht Hd2)].
unfold dx_disj in *. rewrite Hlo, Hhi. exact Hd1.
Qed.
Lemma xb_replace : forall k f l, (forall x, xb (f x) = xb x) -> map xb (replace_nth k f l) = map xb l.
Proof.
intros k f l Hf. revert k. induction l as [|x t IH]; intros k; destruct k; cbn; try reflexivity.
- rewrite Hf. reflexivity.
- rewrite IH. reflexivity.
Qed.

Lemma not_wr_of : forall E r x a, region_wf r = true -> dr_disj E x r -> in_d E x a -> ~ wr E r a.
Proof.
intros E r x a Hwf Hd Ha Hw. pose proof (region_wf_facts r Hwf) as (H1 & H2 & _). unfold dr_disj, in_d, wr in *. lia.
Qed.

(* ---------- ExtMem's step: its frame and shape ---------- *)
Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Definition in_ext (E : env) (r : region) (a : Z) : Prop :=
  base_val E (r_base r) + r_lo r <= a < base_val E (r_base r) + r_hi r.

Lemma frame_ext : forall E rs m m' a, regions_wf rs = true -> frame_of E rs m m' -> 0 <= a < 2 ^ 64 ->
  (forall r, In r rs -> ~ in_ext E r a) -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof.
intros E rs m m' a Hwf Hfr Ha Hn. apply (frame_at E rs); [exact Hfr | exact Ha|].
intros r Hr Hw. apply (Hn r Hr). pose proof (region_wf_facts r (regions_wf_In rs r Hwf Hr)) as (H1 & H2 & _).
unfold in_ext, wr in *. lia.
Qed.

Definition step_shape (E : env) (s s' : sx) (ms ms' : machine_state) : Prop :=
  skeleton (ss_mem (sx_ss s')) = skeleton (ss_mem (sx_ss s)) /\ map xb (xs_rs (sx_x s')) = map xb (xs_rs (sx_x s))
  /\ (forall a, 0 <= a < 2 ^ 64 -> (forall r, In r (ss_mem (sx_ss s)) -> ~ in_ext E r a) ->
        (forall y, In y (xs_rs (sx_x s)) -> ~ in_x E y a) -> ms_mem ms' (Z_to_bv 64 a) = ms_mem ms (Z_to_bv 64 a)).

Lemma plain_shape : forall E ss X ms s', st_okF segs E ss ms -> plainE X (sym_stepX segs tbl ss) = XRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ step_shape E (SX ss X) s' ms ms'.
Proof.
intros E ss X ms s' HS H. unfold plainE in H. destruct (sym_stepX segs tbl ss) as [ss1|ss1|w] eqn:Hs; try discriminate.
injection H as <-. destruct (sym_stepX_sound segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hst & _ & Hfr).
exists ms1. split; [exact Hst|]. cbn [sx_ss sx_x]. split; [exact (sym_stepX_skeleton segs tbl ss ss1 Hs)|]. split; [reflexivity|].
intros a Ha Hn _. pose proof HS as (_ & _ & _ & _ & _ & _ & _ & (Hwf & _) & _). exact (frame_ext E _ _ _ a Hwf Hfr Ha Hn).
Qed.

Lemma stepE_shape : forall E s s' ms, st_okFX segs E s ms -> sym_stepE segs tbl s = XRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okFX segs E s' ms' /\ step_shape E s s' ms ms'.
Proof.
intros E s s' ms HSX H.
destruct (sym_stepE_sound segs tbl Htbl E s s' ms HSX H) as (ms1 & Hst1 & HS1).
assert (SH : exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ step_shape E s s' ms ms').
{ destruct s as [ss X]. destruct HSX as [HS HX]. cbn [sx_ss sx_x] in *. unfold sym_stepE in H. cbn [sx_ss sx_x] in H.
  destruct (predict tbl ss) as [[[b off] n]|]; [|exact (plain_shape E ss X ms s' HS H)].
  destruct (find_region (ss_mem ss) b off n); [exact (plain_shape E ss X ms s' HS H)|].
  destruct (materialize X ss b off n) as [ss'|] eqn:Hmat; [|exact (plain_shape E ss X ms s' HS H)].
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
  intros a Ha Hnr Hnx.
  pose proof HS' as (_ & _ & _ & _ & _ & _ & _ & (Hwf & _) & _).
  apply (frame_ext E (ss_mem ss') _ _ a Hwf Hfr Ha). rewrite Hm'. intros r [<-|Hr]; [|exact (Hnr r Hr)].
  destruct (xfind_spec _ _ _ _ _ _ Hk) as (x & Hx & Hl1 & Hl2).
  pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). pose proof HX as (HF & _).
  pose proof (lin_le_sound E _ _ _ _ HG HF Hl1) as L1. pose proof (lin_le_sound E _ _ _ _ HG HF Hl2) as L2.
  rewrite !wlin_den in L1, L2. intros Hin. apply (Hnx x (nth_error_In _ _ Hx)). unfold in_x, in_ext, win_region in *.
  cbn [r_base r_lo r_hi] in Hin. lia. }
destruct SH as (ms2 & Hst2 & Hsh). rewrite Hst1 in Hst2. injection Hst2 as <-.
exists ms1. split; [exact Hst1|]. split; [exact HS1 | exact Hsh].
Qed.

Lemma stepE_ecall_mem : forall E s s' ms, st_okFX segs E s ms -> sym_stepE segs tbl s = XEcall s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ ms_mem ms' = ms_mem ms.
Proof.
intros E [ss X] s' ms [HS HX] H. unfold sym_stepE in H. cbn [sx_ss sx_x] in *.
assert (P : plainE X (sym_stepX segs tbl ss) = XEcall s' -> exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ ms_mem ms' = ms_mem ms).
{ intros H'. unfold plainE in H'. destruct (sym_stepX segs tbl ss) as [ss1|ss1|w] eqn:Hs; try discriminate.
  destruct (sym_stepX_ecall segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hst & _ & Hm & _). exists ms1. split; assumption. }
destruct (predict tbl ss) as [[[b off] n]|]; [|exact (P H)].
destruct (find_region (ss_mem ss) b off n); [exact (P H)|].
destruct (materialize X ss b off n) as [ss'|] eqn:Hmat; [|exact (P H)].
destruct (sym_stepX segs tbl ss') as [ss1|ss1|w]; try discriminate.
destruct (ss_mem ss1) as [|W' rest]; [discriminate|].
destruct (xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X)); discriminate.
Qed.

(* the plain path of sym_stepB keeps the data extents *)
Lemma plainB_sound : forall E s s' ms, st_okB E s ms -> plainB segs tbl s = BRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okB E s' ms' /\ bx_fl s' = bx_fl s.
Proof.
intros E s s' ms (HSX & Hd & Hw & Hn) H. unfold plainB in H.
destruct (sym_stepE segs tbl (bx_e s)) as [e|e|w] eqn:Hs; try discriminate. injection H as <-.
destruct (stepE_shape E (bx_e s) e ms HSX Hs) as (ms1 & Hst & HS1 & Hsk & Hxb & Hfr).
exists ms1. split; [exact Hst|]. split; [|reflexivity].
split; [exact HS1|]. cbn [bx_d bx_w bx_n bss bxx]. split; [|split; assumption].
pose proof HSX as ((_ & _ & _ & _ & _ & _ & _ & (Hwf & Hrok & _) & _) & (_ & Hxok & _)).
rewrite Forall_forall in Hd |- *. intros x Hx. destruct (Hd x Hx) as (D1 & D2 & D3 & Db & Dr & Dx).
split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [|split].
- intros a Ha. destruct (Db a Ha) as (b & Hb & Hm). exists b. split; [exact Hb|].
  rewrite (mbyte_same segs (ms_mem ms) (ms_mem ms1) a); [exact Hm|].
  apply Hfr.
  + unfold in_d in Ha. lia.
  + intros r Hr Hin. rewrite Forall_forall in Dr. pose proof (Dr r Hr) as Hdr. unfold dr_disj, in_ext, in_d in *. lia.
  + intros y Hy Hin. rewrite Forall_forall in Dx. pose proof (Dx y Hy) as Hdy. unfold dx_disj, in_x, in_d in *. lia.
- exact (dr_disj_skel E x _ _ Hsk Dr).
- exact (dx_disj_xb E x _ _ Hxb Dx).
Qed.
End e.

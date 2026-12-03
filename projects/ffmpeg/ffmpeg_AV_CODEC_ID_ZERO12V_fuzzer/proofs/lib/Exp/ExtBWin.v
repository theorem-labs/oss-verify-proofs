(* The data-window step of ExtBDef.sym_stepB and sym_stepB_sound: a load inside a data extent reads, through a
   non-writable window region, a fresh atom k whose value (in the environment extended at k) is the input word. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep YN3u.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd.
Import ListNotations.
Open Scope Z_scope.

Lemma nmax_ge : forall x l, In x l -> (x <= nmax l)%nat.
Proof. intros x l. induction l as [|y t IH]; cbn; intros H; [destruct H|]. destruct H as [<-|H]; [apply Nat.le_max_l|]. specialize (IH H). eapply Nat.le_trans; [exact IH | apply Nat.le_max_r]. Qed.
Lemma fl_le_fresh : forall s, (bx_fl s <= fresh s)%nat.
Proof. intros s. unfold fresh, b_max. apply nmax_ge. cbn. tauto. Qed.

Lemma dfind_spec : forall G F lo hi ds x, dfind G F lo hi ds = Some x ->
  In x ds /\ lin_le G F (xd_lo x) lo = true /\ lin_le G F hi (xd_hi x) = true.
Proof.
intros G F lo hi ds. induction ds as [|y t IH]; intros x H; cbn in H; [discriminate|].
destruct (lin_le G F (xd_lo y) lo && lin_le G F hi (xd_hi y)) eqn:Hc.
- injection H as <-. apply andb_prop in Hc as [H1 H2]. split; [left; reflexivity | split; assumption].
- destruct (IH x H) as (Hin & H1 & H2). split; [right; exact Hin | split; assumption].
Qed.

Section e.
Variable segs : list Segment.
Context {fx : FPState}.

Lemma xdata_agree : forall k E E' m rs xs x, env_agree k E E' -> mem_atoms_lt k rs = true ->
  forallb (fun y => lin_lt k (xr_lo y) && lin_lt k (xr_hi y)) xs = true ->
  lin_lt k (xd_lo x) && lin_lt k (xd_hi x) && lin_lt k (xd_s x) = true ->
  xdata_ok segs E m rs xs x -> xdata_ok segs E' m rs xs x.
Proof.
intros k E E' m rs xs x HA Hm Hxs Hx (D1 & D2 & D3 & Db & Dr & Dx).
repeat rewrite andb_true_iff in Hx. destruct Hx as ((H1 & H2) & H3).
assert (HE : ed E' = ed E) by exact (proj2 HA).
unfold xdata_ok, in_d. rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2), (lden_agree k E E' _ HA H3), HE.
split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [exact Db|]. split.
- rewrite Forall_forall in Dr |- *. intros r Hr. unfold dr_disj. rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2).
  unfold mem_atoms_lt in Hm. rewrite forallb_forall in Hm. pose proof (Hm r Hr) as Hra. unfold region_atoms_lt in Hra.
  apply andb_prop in Hra as [Hb _]. rewrite (base_val_agree k E E' _ HA Hb). exact (Dr r Hr).
- rewrite Forall_forall in Dx |- *. intros y Hy. unfold dx_disj. rewrite forallb_forall in Hxs. pose proof (Hxs y Hy) as Hyl.
  apply andb_prop in Hyl as [Y1 Y2].
  rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2), (lden_agree k E E' _ HA Y1), (lden_agree k E E' _ HA Y2).
  exact (Dx y Hy).
Qed.

Lemma xdata_frame : forall E m m' rs rs0 rs' xs y, xdata_ok segs E m rs xs y -> regions_wf rs = true ->
  frame_of E rs0 m m' -> (forall r, In r rs0 -> In r rs \/ r_whi r <= r_wlo r) -> skeleton rs' = skeleton rs ->
  xdata_ok segs E m' rs' xs y.
Proof.
intros E m m' rs rs0 rs' xs y (D1 & D2 & D3 & Db & Dr & Dx) Hwf Hfr H0 Hsk.
split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [|split; [exact (dr_disj_skel E y _ _ Hsk Dr) | exact Dx]].
intros a Ha. destruct (Db a Ha) as (b & Hb & Hm). exists b. split; [exact Hb|].
rewrite (mbyte_same segs m m' a); [exact Hm|]. apply (frame_at E rs0); [exact Hfr | unfold in_d in Ha; lia |].
intros r Hr Hw. destruct (H0 r Hr) as [Hin|He].
- rewrite Forall_forall in Dr. exact (not_wr_of E r y a (regions_wf_In rs r Hwf Hin) (Dr r Hin) Ha Hw).
- unfold wr in Hw. lia.
Qed.

Lemma ext_ok_tail : forall E m r rs X, ext_ok segs E m (r :: rs) X -> ext_ok segs E m rs X.
Proof.
intros E m r rs X (HF & Hok & Hd & Hpw). split; [exact HF|]. split; [exact Hok|]. split; [|exact Hpw].
rewrite Forall_forall in Hd |- *. intros x Hx. pose proof (Hd x Hx) as H. inversion H; assumption.
Qed.
Lemma ext_ok_cons : forall E m r rs X, ext_ok segs E m rs X -> Forall (fun x => xr_disj E x r) (xs_rs X) ->
  ext_ok segs E m (r :: rs) X.
Proof.
intros E m r rs X (HF & Hok & Hd & Hpw) Hr. split; [exact HF|]. split; [exact Hok|]. split; [|exact Hpw].
rewrite Forall_forall in Hd, Hr |- *. intros x Hx. constructor; [exact (Hr x Hx) | exact (Hd x Hx)].
Qed.

Lemma len_firstn_le : forall A n (l : list A), (length (firstn n l) <= n)%nat.
Proof. intros A n l. apply firstn_le_length. Qed.

Lemma dwin_wf : forall b o n k, 0 <= n -> region_wf (dwin_region b o n k) = true.
Proof.
intros b o n k Hn. unfold dwin_region, region_wf, chunk_inside, c_len, cv_len. cbn [r_lo r_hi r_wlo r_whi r_chunks c_off c_val forallb].
rewrite Z2N.id by exact Hn. repeat rewrite andb_true_iff. repeat rewrite orb_true_iff. repeat rewrite Z.leb_le. lia.
Qed.

Definition dval (E : env) (b : option nat) (off n : Z) (x : xdata) : Z :=
  data_word E (xd_d x) (base_val E b + off - lden E (xd_s x)) (N.of_nat (Z.to_nat n)).

Lemma dwin_ok : forall E s ms b off n x k,
  st_okB segs E s ms ->
  dfind (ss_facts (bss s)) (lf_all (ss_facts (bss s)) (xs_le (bxx s))) (wlin b off) (wlin b (off + n)) (bx_d s) = Some x ->
  0 < n <= 8 -> ss_atoms_ltF k (bss s) = true -> b_atoms_lt k s = true -> obase_lt k b = true ->
  let E' := ewset E k (Z_to_bv 64 (dval E b off n x)) in
  st_okF segs E' (dwin_ss (bss s) b off n k) ms
  /\ ext_ok segs E' (ms_mem ms) (dwin_region b off n k :: ss_mem (bss s)) (bxx s)
  /\ Forall (xdata_ok segs E' (ms_mem ms) (ss_mem (bss s)) (xs_rs (bxx s))) (bx_d s)
  /\ Forall (xword_ok E') (XW k (xd_d x) (xd_s x) (wlin b off) (Z.to_nat n) :: bx_w s)
  /\ Forall (xnt_ok E') (bx_n s).
Proof.
intros E s ms b off n x k (HSX & Hd & Hw & Hn) Hdf Hn8 Hss Hba Hob E'.
destruct HSX as [HS HX].
set (ss := bss s) in *. set (X := bxx s) in *. set (G := ss_facts ss) in *.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & Hmo & HG). pose proof HX as (HF & _ & _ & _).
pose proof (lf_all_ok E G _ HG HF) as HF'.
destruct (dfind_spec _ _ _ _ _ _ Hdf) as (Hxin & Hl1 & Hl2).
pose proof (lin_le_sound E _ _ _ _ HG HF' Hl1) as L1. pose proof (lin_le_sound E _ _ _ _ HG HF' Hl2) as L2.
rewrite !wlin_den in L1, L2.
unfold b_atoms_lt in Hba. repeat rewrite andb_true_iff in Hba. destruct Hba as (((Hxa & Hda) & Hwa) & Hna).
rewrite forallb_forall in Hda, Hwa, Hna.
assert (HA : env_agree k E E') by apply env_agree_ewset.
assert (Hmem : mem_atoms_lt k (ss_mem ss) = true).
{ unfold ss_atoms_ltF, ss_atoms_lt in Hss. repeat rewrite andb_true_iff in Hss. tauto. }
assert (Hxs : forallb (fun y => lin_lt k (xr_lo y) && lin_lt k (xr_hi y)) (xs_rs X) = true).
{ unfold x_atoms_lt in Hxa. apply andb_prop in Hxa as [Hxa _]. rewrite forallb_forall in Hxa |- *. intros y Hy.
  pose proof (Hxa y Hy) as H. cbn beta in H |- *. apply andb_prop in H as [H _]. exact H. }
assert (HB : base_val E' b = base_val E b) by exact (base_val_agree k E E' b HA Hob).
assert (HED : ed E' = ed E) by reflexivity.
(* the data extent x, in E' *)
pose proof Hd as Hd0. rewrite Forall_forall in Hd0. destruct (Hd0 x Hxin) as (D1 & D2 & D3 & Db & Dr & Dx).
set (Bs := base_val E b) in *. set (sx0 := lden E (xd_s x)) in *.
set (i := Bs + off - sx0).
set (bs := firstn (Z.to_nat n) (skipn (Z.to_nat i) (ed E (xd_d x)))).
assert (Hi : 0 <= i) by (unfold i; lia).
assert (Hbt : forall t, (t < Z.to_nat n)%nat -> exists bt, nth_error bs t = Some bt /\ mbyte segs (ms_mem ms) (Bs + off + Z.of_nat t) = Some bt).
{ intros t Ht. destruct (Db (Bs + off + Z.of_nat t) ltac:(unfold in_d; lia)) as (bt & Hb1 & Hb2). exists bt. split; [|exact Hb2].
  unfold bs. rewrite nth_error_firstn. replace (Nat.ltb t (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; exact Ht).
  rewrite nth_error_skipn. rewrite <- Hb1. f_equal. unfold i, sx0. lia. }
assert (Hlen : (length bs <= 8)%nat) by (pose proof (len_firstn_le _ (Z.to_nat n) (skipn (Z.to_nat i) (ed E (xd_d x)))); fold bs in H; lia).
assert (Hdv : dval E b off n x = bytes_le_to_Z bs).
{ unfold dval, data_word. rewrite Nat2N.id. reflexivity. }
assert (Hdr : 0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs))).
{ split; [apply bytes_le_to_Z_nonneg | apply bytes_le_to_Z_bound]. }
assert (Hpow : 2 ^ (8 * Z.of_nat (length bs)) <= 2 ^ (8 * n)).
{ apply Z.pow_le_mono_r; [lia|]. pose proof (len_firstn_le _ (Z.to_nat n) (skipn (Z.to_nat i) (ed E (xd_d x)))). fold bs in H. lia. }
assert (Hp64 : 2 ^ (8 * n) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
assert (Hkv : bv_unsigned (ew E' k) = bytes_le_to_Z bs).
{ unfold E'. rewrite ew_ewset_same, Hdv. apply unsigned_lit_small. lia. }
assert (HdisjW : forall r, In r (ss_mem ss) -> extent_disjoint E' (dwin_region b off n k) r).
{ intros r Hr. rewrite Forall_forall in Dr. pose proof (Dr r Hr) as Hdr0. unfold dr_disj in Hdr0.
  unfold mem_atoms_lt in Hmem. rewrite forallb_forall in Hmem. pose proof (Hmem r Hr) as Hra. unfold region_atoms_lt in Hra.
  apply andb_prop in Hra as [Hrb _]. unfold extent_disjoint, dwin_region. cbn [r_base r_lo r_hi].
  rewrite HB, (base_val_agree k E E' _ HA Hrb). fold Bs. lia. }
split; [|split; [|split; [|split]]].
- (* the state with the window *)
  pose proof (st_okF_agree segs k E E' ss ms HS HA Hss) as HS'.
  destruct HS' as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & (Hwf & Hrok & Hpd) & HG').
  unfold st_okF, dwin_ss. cbn [ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts].
  do 7 (split; [assumption|]). split.
  + split; [cbn [regions_wf]; rewrite (dwin_wf b off n k ltac:(lia)), Hwf; reflexivity|]. split; [constructor; [|exact Hrok]|].
    * unfold region_ok, dwin_region. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite HB. fold Bs.
      split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
      unfold chunk_ok, c_len, cv_len. cbn [c_off c_val]. rewrite Z2N.id by lia. intros t Ht.
      destruct (Hbt (Z.to_nat t) ltac:(lia)) as (bt & Hb1 & Hb2). exists bt. split.
      -- cbn [cbyte sv_denot]. rewrite Z.add_0_r, Hkv. f_equal. replace t with (Z.of_nat (Z.to_nat t)) by lia.
         rewrite byte_of_word_le; [eapply nth_error_nth; exact Hb1 | exact Hlen |].
         apply nth_error_Some. rewrite Hb1. discriminate.
      -- replace (Bs + off + t) with (Bs + off + Z.of_nat (Z.to_nat t)) by lia. exact Hb2.
    * cbn [pairwise_disjoint]. split; [apply all_disj_of; exact HdisjW | exact Hpd].
  + apply facts_ok_add_atom; [exact HG'|]. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite Hkv.
    split; [lia|]. split; [rewrite Z.pow_0_r; apply Z.mod_1_r | lia].
- (* the extent component *)
  apply ext_ok_cons; [exact (ext_ok_agree segs k E E' _ _ X HA Hmem Hxa HX)|].
  rewrite Forall_forall in Dx |- *. intros y Hy. pose proof (Dx y Hy) as Hdy. unfold dx_disj in Hdy.
  rewrite forallb_forall in Hxs. pose proof (Hxs y Hy) as Hyl. apply andb_prop in Hyl as [Y1 Y2].
  unfold xr_disj, dwin_region. cbn [r_base r_lo r_hi]. rewrite HB, (lden_agree k E E' _ HA Y1), (lden_agree k E E' _ HA Y2). fold Bs. lia.
- (* the data extents *)
  rewrite Forall_forall in Hd |- *. intros y Hy. exact (xdata_agree k E E' _ _ _ y HA Hmem Hxs (Hda y Hy) (Hd y Hy)).
- (* the word facts *)
  constructor.
  + unfold xword_ok. cbn [xw_k xw_d xw_s xw_a xw_n]. unfold E' at 1. rewrite ew_ewset_same. rewrite wlin_den, HB.
    pose proof (Hda x Hxin) as Hxl. repeat rewrite andb_true_iff in Hxl. destruct Hxl as ((_ & _) & Hxs').
    rewrite (lden_agree k E E' _ HA Hxs'). f_equal.
  + rewrite Forall_forall in Hw |- *. intros w Hwi. pose proof (Hwa w Hwi) as Hwl. repeat rewrite andb_true_iff in Hwl.
    destruct Hwl as ((Hk & Hs1) & Ha1). apply Nat.ltb_lt in Hk. unfold xword_ok in *.
    rewrite (proj1 HA _ Hk), (lden_agree k E E' _ HA Hs1), (lden_agree k E E' _ HA Ha1). exact (Hw w Hwi).
- (* the absence facts *)
  rewrite Forall_forall in Hn |- *. intros y Hy. pose proof (Hna y Hy) as Hyl. repeat rewrite andb_true_iff in Hyl.
  destruct Hyl as ((Y1 & Y2) & Y3). unfold xnt_ok, pat_at in *.
  rewrite (lden_agree k E E' _ HA Y1), (lden_agree k E E' _ HA Y2), (lden_agree k E E' _ HA Y3), HED. exact (Hn y Hy).
Qed.

Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Theorem sym_stepB_sound : forall E s s' ms, st_okB segs E s ms -> sym_stepB segs tbl s = BRun s' ->
  exists ms' E', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okB segs E' s' ms'
    /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s.
Proof.
intros E s s' ms HSB H. unfold sym_stepB in H.
assert (PL : plainB segs tbl s = BRun s' -> exists ms' E', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okB segs E' s' ms'
    /\ env_agree (bx_fl s) E E' /\ bx_fl s' = bx_fl s).
{ intros Hp. destruct (plainB_sound segs tbl Htbl E s s' ms HSB Hp) as (ms' & H1 & H2 & H3).
  exists ms', E. split; [exact H1|]. split; [exact H2|]. split; [apply env_agree_refl | exact H3]. }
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
destruct (dwin_ok E s ms b off n x k HSB Hdf ltac:(lia) Hss Hba Hob) as (HS' & HX' & Hd' & Hw' & Hn').
set (E' := ewset E k (Z_to_bv 64 (dval E b off n x))) in *.
destruct (sym_stepX_sound segs tbl Htbl E' _ ss1 ms HS' Hst) as (ms1 & Hstep & HS1 & Hfr).
pose proof (sym_stepX_skeleton segs tbl _ ss1 Hst) as Hsk. rewrite Hmem in Hsk. cbn [dwin_ss ss_mem skeleton map] in Hsk.
injection Hsk as _ _ _ _ _ Hsk. change (map skel rest = map skel (ss_mem (bss s))) in Hsk.
fold (skeleton rest) (skeleton (ss_mem (bss s))) in Hsk.
pose proof HS' as (_ & _ & _ & _ & _ & _ & _ & (Hwf' & _) & _). cbn [dwin_ss ss_mem regions_wf] in Hwf'.
apply andb_prop in Hwf' as [_ Hwf].
exists ms1, E'. split; [exact Hstep|]. split; [|split; [apply (env_agree_le _ k); [apply fl_le_fresh | apply env_agree_ewset] | reflexivity]].
pose proof HS1 as (Hf1 & Hpc1 & Hsv1 & Hrs1 & Hfrm1 & Hrom1 & Hr1 & Hm1 & HG1).
rewrite Hmem in Hm1. destruct Hm1 as (Hwf1 & Hok1 & Hpd1). cbn [regions_wf] in Hwf1. apply andb_prop in Hwf1 as [_ Hwf1].
apply Forall_cons_iff in Hok1 as [_ Hok1']. destruct Hpd1 as [_ Hpd1].
split; [split|].
- unfold st_okF, strip. cbn [sx_ss ss_pc ss_regs ss_fregs ss_resv ss_facts ss_mem].
  do 7 (split; [assumption|]). split; [split; [exact Hwf1 | split; assumption] | exact HG1].
- cbn [sx_ss sx_x ss_mem strip]. apply (ext_ok_tail E' _ W').
  apply (ext_frame segs E' (ms_mem ms) (ms_mem ms1) (dwin_region b off n k :: ss_mem (bss s)) (W' :: rest) (bxx s)).
  + cbn [regions_wf]. rewrite (dwin_wf b off n k ltac:(lia)), Hwf. reflexivity.
  + exact HX'.
  + exact Hfr.
  + cbn [skeleton map]. f_equal; [|exact Hsk].
    pose proof (sym_stepX_skeleton segs tbl _ ss1 Hst) as Hsk2. rewrite Hmem in Hsk2. cbn [dwin_ss ss_mem skeleton map] in Hsk2.
    injection Hsk2 as H1 H2 H3 H4 H5 _. unfold skel. rewrite H1, H2, H3, H4, H5. reflexivity.
- cbn [bx_d bx_w bx_n bss bxx sx_ss sx_x strip ss_mem]. split; [|split; assumption].
  rewrite Forall_forall in Hd' |- *. intros y Hy.
  apply (xdata_frame E' (ms_mem ms) (ms_mem ms1) (ss_mem (bss s)) (dwin_region b off n k :: ss_mem (bss s)) rest _ y (Hd' y Hy) Hwf Hfr).
  + intros r [<-|Hr]; [right; cbn; lia | left; exact Hr].
  + exact Hsk.
Qed.
End e.

Print Assumptions sym_stepB_sound.

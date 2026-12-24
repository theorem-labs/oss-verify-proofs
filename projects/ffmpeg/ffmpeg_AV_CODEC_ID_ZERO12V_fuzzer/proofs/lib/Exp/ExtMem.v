(* Symbolic-extent regions beside ss_mem.  An extent region is [lo, hi) with lin bounds, writable throughout, with
   zero-chunks [clo, chi) (lin bounds).  ext_ok is the invariant; st_okFX := st_okF /\ ext_ok.
   The step sym_stepE reuses StepX's sym_stepX unchanged: before a load/store whose address atom+o lies in no
   ordinary region but inside an extent region, it materializes the window [atom+o, atom+o+n) as an ordinary
   region (with a CZero chunk when a zero-chunk covers it), steps, strips the window and absorbs what the step
   left there.  The decoder that predicts the access is only a hint: materializing is sound whatever follows. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov ExtLin.
Import ListNotations.
Open Scope Z_scope.

Record xchunk := XC { xc_lo : lin; xc_hi : lin }.
Record xregion := XR { xr_lo : lin; xr_hi : lin; xr_zs : list xchunk }.
Record xst := XS { xs_rs : list xregion; xs_le : list (lin * lin) }.
Definition xnil : xst := XS [] [].
Record sx := SX { sx_ss : sstate; sx_x : xst }.

Fixpoint replace_nth {A} (k : nat) (f : A -> A) (l : list A) : list A :=
match l, k with
| [], _ => []
| x :: t, O => f x :: t
| x :: t, S k' => x :: replace_nth k' f t
end.
Lemma nth_replace : forall A k f (l : list A) j,
  nth_error (replace_nth k f l) j = if Nat.eqb j k then option_map f (nth_error l k) else nth_error l j.
Proof.
intros A k f l. revert k. induction l as [|x t IH]; intros k j.
- destruct k, j; cbn; try reflexivity; destruct (Nat.eqb j k); reflexivity.
- destruct k, j; cbn; try reflexivity; try (rewrite IH; reflexivity); try (destruct j; reflexivity).
Qed.

Section e.
Variable segs : list Segment.

Definition in_x (E : env) (x : xregion) (a : Z) : Prop := lden E (xr_lo x) <= a < lden E (xr_hi x).
Definition zchunk_ok (E : env) (m : word -> option byte) (x : xregion) (c : xchunk) : Prop :=
  forall a, lden E (xc_lo c) <= a < lden E (xc_hi c) -> in_x E x a /\ mbyte segs m a = Some (Z_to_bv 8 0).
Definition xreg_ok (E : env) (m : word -> option byte) (x : xregion) : Prop :=
  0 <= lden E (xr_lo x) /\ lden E (xr_hi x) <= 2 ^ 64
  /\ (forall a, in_x E x a -> writable_at segs m a) /\ Forall (zchunk_ok E m x) (xr_zs x).
Definition xr_disj (E : env) (x : xregion) (r : region) : Prop :=
  lden E (xr_hi x) <= base_val E (r_base r) + r_lo r \/ base_val E (r_base r) + r_hi r <= lden E (xr_lo x).
Definition xx_disj (E : env) (x y : xregion) : Prop :=
  lden E (xr_hi x) <= lden E (xr_lo y) \/ lden E (xr_hi y) <= lden E (xr_lo x).
Definition xpw (E : env) (xs : list xregion) : Prop :=
  forall i j x y, i <> j -> nth_error xs i = Some x -> nth_error xs j = Some y -> xx_disj E x y.
Definition ext_ok (E : env) (m : word -> option byte) (rs : smem) (X : xst) : Prop :=
  lfacts_ok E (xs_le X) /\ Forall (xreg_ok E m) (xs_rs X)
  /\ Forall (fun x => Forall (xr_disj E x) rs) (xs_rs X) /\ xpw E (xs_rs X).

Context {fx : FPState}.
Definition st_okFX (E : env) (s : sx) (ms : machine_state) : Prop :=
  st_okF segs E (sx_ss s) ms /\ ext_ok E (ms_mem ms) (ss_mem (sx_ss s)) (sx_x s).

(* the two lifts that keep every st_okF theorem usable *)
Lemma st_okFX_F : forall E s ms, st_okFX E s ms -> st_okF segs E (sx_ss s) ms.
Proof. intros E s ms H. exact (proj1 H). Qed.
Lemma st_okF_X : forall E ss ms, st_okF segs E ss ms -> st_okFX E (SX ss xnil) ms.
Proof.
intros E ss ms H. split; [exact H|]. split; [constructor|]. split; [constructor|]. split; [constructor|].
intros i j x y _ Hi. destruct i; discriminate.
Qed.

(* ---------- frame facts ---------- *)
Definition wr (E : env) (r : region) (a : Z) : Prop :=
  base_val E (r_base r) + r_wlo r <= a < base_val E (r_base r) + r_whi r.

Lemma mbyte_same : forall m m' a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) -> mbyte segs m' a = mbyte segs m a.
Proof. intros m m' a H. unfold mbyte. rewrite H. reflexivity. Qed.
Lemma writable_same : forall m m' a, m' (Z_to_bv 64 a) = m (Z_to_bv 64 a) -> writable_at segs m a -> writable_at segs m' a.
Proof. intros m m' a H. unfold writable_at, wview. rewrite H. auto. Qed.

Lemma frame_at : forall E rs m m' a, frame_of E rs m m' -> 0 <= a < 2 ^ 64 -> (forall r, In r rs -> ~ wr E r a) ->
  m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof.
intros E rs m m' a H Ha Hn. apply H. rewrite unsigned_lit. unfold zcanon, M64. rewrite Z.mod_small by lia.
intros (r & Hin & Hr). exact (Hn r Hin Hr).
Qed.

Lemma x_not_wr : forall E rs x a, regions_wf rs = true -> Forall (xr_disj E x) rs -> in_x E x a -> forall r, In r rs -> ~ wr E r a.
Proof.
intros E rs x a Hwf Hd Ha r Hin Hr. rewrite Forall_forall in Hd. pose proof (Hd r Hin) as Hx.
pose proof (region_wf_facts r (regions_wf_In rs r Hwf Hin)) as (H1 & H2 & _). unfold wr, in_x, xr_disj in *. lia.
Qed.

Lemma xr_disj_skel : forall E x rs rs', skeleton rs' = skeleton rs -> Forall (xr_disj E x) rs -> Forall (xr_disj E x) rs'.
Proof.
intros E x rs. induction rs as [|r t IH]; intros rs' Hs Hd; destruct rs' as [|r' t']; try discriminate; [constructor|].
cbn in Hs. injection Hs as Hb Hlo Hhi _ _ Ht. inversion Hd as [|? ? Hd1 Hd2]. subst. constructor; [|exact (IH t' Ht Hd2)].
unfold xr_disj in *. rewrite Hb, Hlo, Hhi. exact Hd1.
Qed.

Lemma xreg_ok_same : forall E m m' x, xreg_ok E m x -> (forall a, in_x E x a -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)) ->
  xreg_ok E m' x.
Proof.
intros E m m' x (H1 & H2 & Hw & Hc) Hs. split; [exact H1|]. split; [exact H2|].
split; [intros a Ha; apply (writable_same m m'); [exact (Hs a Ha) | exact (Hw a Ha)]|].
rewrite Forall_forall in Hc |- *. intros c Hin a Ha. destruct (Hc c Hin a Ha) as [Hx Hz].
split; [exact Hx|]. rewrite (mbyte_same m m' a (Hs a Hx)). exact Hz.
Qed.

Lemma in_x_range : forall E m x a, xreg_ok E m x -> in_x E x a -> 0 <= a < 2 ^ 64.
Proof. intros E m x a (H1 & H2 & _) Ha. unfold in_x in Ha. lia. Qed.

(* a plain step keeps ext_ok *)
Lemma ext_frame : forall E m m' rs rs' X, regions_wf rs = true -> ext_ok E m rs X -> frame_of E rs m m' ->
  skeleton rs' = skeleton rs -> ext_ok E m' rs' X.
Proof.
intros E m m' rs rs' X Hwf (HF & Hok & Hd & Hpw) Hfr Hsk. split; [exact HF|]. split.
- rewrite Forall_forall in Hok, Hd |- *. intros x Hin. apply (xreg_ok_same E m); [exact (Hok x Hin)|].
  intros a Ha. apply (frame_at E rs); [exact Hfr | exact (in_x_range E m x a (Hok x Hin) Ha) |].
  exact (x_not_wr E rs x a Hwf (Hd x Hin) Ha).
- split; [|exact Hpw]. rewrite Forall_forall in Hd |- *. intros x Hin. exact (xr_disj_skel E x rs rs' Hsk (Hd x Hin)).
Qed.

(* ---------- windows ---------- *)
Definition wlin (b : option nat) (o : Z) : lin := (match b with Some k => [k] | None => [] end, o).
Lemma wlin_den : forall E b o, lden E (wlin b o) = base_val E b + o.
Proof. intros E [k|] o; unfold lden, wlin, base_val; cbn [asum fst snd]; unfold uat; lia. Qed.

Fixpoint xfind (G : facts) (F : list (lin * lin)) (lo hi : lin) (xs : list xregion) : option nat :=
match xs with
| [] => None
| x :: t => if lin_le G F (xr_lo x) lo && lin_le G F hi (xr_hi x) then Some O else option_map S (xfind G F lo hi t)
end.
Lemma xfind_spec : forall G F lo hi xs k, xfind G F lo hi xs = Some k ->
  exists x, nth_error xs k = Some x /\ lin_le G F (xr_lo x) lo = true /\ lin_le G F hi (xr_hi x) = true.
Proof.
intros G F lo hi xs. induction xs as [|x t IH]; intros k H; cbn in H; [discriminate|].
destruct (lin_le G F (xr_lo x) lo && lin_le G F hi (xr_hi x)) eqn:Hc.
- injection H as <-. apply andb_prop in Hc as [H1 H2]. exists x. auto.
- destruct (xfind G F lo hi t) as [k'|] eqn:Ht; [|discriminate]. injection H as <-. exact (IH k' eq_refl).
Qed.

Definition zcov (G : facts) (F : list (lin * lin)) (x : xregion) (lo hi : lin) : bool :=
  existsb (fun c => lin_le G F (xc_lo c) lo && lin_le G F hi (xc_hi c)) (xr_zs x).

Definition win_region (b : option nat) (o n : Z) (z : bool) : region :=
  mkRegion b o (o + n) o (o + n) (if z then [mkChunk o (CZero n)] else []).

Definition materialize (X : xst) (ss : sstate) (b : option nat) (o n : Z) : option sstate :=
let G := ss_facts ss in let F := xs_le X in
let lo := wlin b o in let hi := wlin b (o + n) in
if 0 <? n then
  match xfind G F lo hi (xs_rs X) with
  | Some k => match nth_error (xs_rs X) k with
              | Some x => Some (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss)
                                 (win_region b o n (zcov G F x lo hi) :: ss_mem ss) (ss_resv ss) G)
              | None => None end
  | None => None
  end
else None.

Lemma win_wf : forall b o n z, 0 <= n -> region_wf (win_region b o n z) = true.
Proof.
intros b o n z Hn. unfold win_region.
destruct z; cbv beta iota delta [region_wf chunk_inside c_len cv_len forallb]; cbn [r_lo r_hi r_wlo r_whi r_chunks c_off c_val];
repeat rewrite andb_true_iff; repeat rewrite orb_true_iff; repeat rewrite andb_true_iff; repeat rewrite Z.leb_le;
repeat match goal with |- _ /\ _ => split | |- _ \/ _ => right end; try reflexivity; lia.
Qed.

Lemma all_disj_of : forall E W rs, (forall r, In r rs -> extent_disjoint E W r) -> all_disjoint E W rs.
Proof.
intros E W rs. induction rs as [|r t IH]; intros H; cbn; [exact I|].
split; [apply H; left; reflexivity | apply IH; intros r' Hr'; apply H; right; exact Hr'].
Qed.

Lemma materialize_ok : forall E X ss ms b o n ss', st_okF segs E ss ms -> ext_ok E (ms_mem ms) (ss_mem ss) X ->
  materialize X ss b o n = Some ss' ->
  st_okF segs E ss' ms /\ 0 < n /\ (exists z, ss_mem ss' = win_region b o n z :: ss_mem ss)
  /\ ss_pc ss' = ss_pc ss /\ ss_regs ss' = ss_regs ss /\ ss_fregs ss' = ss_fregs ss /\ ss_resv ss' = ss_resv ss
  /\ ss_facts ss' = ss_facts ss.
Proof.
intros E X ss ms b o n ss' HS HX H. unfold materialize in H.
destruct (0 <? n) eqn:Hn; [|discriminate]. apply Z.ltb_lt in Hn.
destruct (xfind (ss_facts ss) (xs_le X) (wlin b o) (wlin b (o + n)) (xs_rs X)) as [k|] eqn:Hk; [|discriminate].
destruct (xfind_spec _ _ _ _ _ _ Hk) as (x & Hx & Hlo & Hhi). rewrite Hx in H. injection H as <-.
cbn [ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
split; [|split; [exact Hn | split; [eexists; reflexivity | repeat split]]].
destruct HS as (Hf & Hpc & Hsv & Hrs & Hfrm & Hrom & Hr & Hm & HG).
destruct HX as (HF & Hok & Hd & Hpw).
pose proof (nth_error_In _ _ Hx) as Hin.
rewrite Forall_forall in Hok, Hd. pose proof (Hok x Hin) as Hxo. pose proof (Hd x Hin) as Hxd.
pose proof (lin_le_sound E _ _ _ _ HG HF Hlo) as L1. pose proof (lin_le_sound E _ _ _ _ HG HF Hhi) as L2.
rewrite wlin_den in L1, L2. destruct Hxo as (X1 & X2 & Xw & Xc).
unfold st_okF. cbn [ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
do 7 (split; [assumption|]). split; [|exact HG].
destruct Hm as (Hwf & Hok' & Hpd). unfold mem_ok. cbn [regions_wf pairwise_disjoint].
split; [rewrite Hwf, andb_true_r|split; [constructor|split]].
- apply win_wf. lia.
- unfold region_ok, win_region. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks].
  split; [lia|]. split; [lia|]. split.
  + intros o' Ho'. apply Xw. unfold in_x. lia.
  + destruct (zcov (ss_facts ss) (xs_le X) x (wlin b o) (wlin b (o + n))) eqn:Hz; [|constructor].
    constructor; [|constructor]. unfold zcov in Hz. apply existsb_exists in Hz as (c & Hc & Hcc).
    apply andb_prop in Hcc as [C1 C2]. pose proof (lin_le_sound E _ _ _ _ HG HF C1) as K1.
    pose proof (lin_le_sound E _ _ _ _ HG HF C2) as K2. rewrite wlin_den in K1, K2.
    rewrite Forall_forall in Xc. intros i Hi. unfold c_len in Hi. cbn [c_off c_val cv_len] in Hi |- *.
    exists (Z_to_bv 8 0). split; [reflexivity|]. destruct (Xc c Hc (base_val E b + o + i) ltac:(lia)) as [_ Hb]. exact Hb.
- exact Hok'.
- apply all_disj_of. intros r Hrr. rewrite Forall_forall in Hxd. pose proof (Hxd r Hrr) as Hdr.
  unfold extent_disjoint, xr_disj, win_region in *. cbn [r_base r_lo r_hi]. lia.
- exact Hpd.
Qed.

(* ---------- absorbing the window after the step ---------- *)
Definition is_zero_cv (cv : cval) : bool :=
match cv with CZero _ => true | CVal _ (SLit z) => Z.eqb (zcanon z) 0 | _ => false end.
Definition wzero (W : region) : bool :=
  existsb (fun c => (c_off c <=? r_lo W) && (r_hi W <=? c_off c + c_len c) && is_zero_cv (c_val c)) (r_chunks W).

Fixpoint zmerge (lo hi : lin) (zs : list xchunk) : list xchunk :=
match zs with
| [] => [XC lo hi]
| c :: t => if lin_eqb (xc_hi c) lo then XC (xc_lo c) hi :: t else c :: zmerge lo hi t
end.
Lemma zmerge_In : forall lo hi zs c, In c (zmerge lo hi zs) ->
  In c zs \/ c = XC lo hi \/ exists c0, In c0 zs /\ lin_eqb (xc_hi c0) lo = true /\ c = XC (xc_lo c0) hi.
Proof.
intros lo hi zs. induction zs as [|c0 t IH]; intros c H; cbn in H.
- destruct H as [<-|[]]. right; left; reflexivity.
- destruct (lin_eqb (xc_hi c0) lo) eqn:He.
  + destruct H as [<-|H]; [right; right; exists c0; split; [left; reflexivity | split; [exact He | reflexivity]]|].
    left; right; exact H.
  + destruct H as [<-|H]; [left; left; reflexivity|].
    destruct (IH c H) as [H1|[H1|(c1 & H1 & H2 & H3)]]; [left; right; exact H1 | right; left; exact H1 |].
    right; right; exists c1; split; [right; exact H1 | split; assumption].
Qed.

Definition absorb1 (G : facts) (F : list (lin * lin)) (lo hi : lin) (wz : bool) (x : xregion) : xregion :=
XR (xr_lo x) (xr_hi x)
   (if wz then (if zcov G F x lo hi then xr_zs x else zmerge lo hi (xr_zs x))
    else List.filter (fun c => lin_le G F (xc_hi c) lo || lin_le G F hi (xc_lo c)) (xr_zs x)).

Lemma nth_replace_shape : forall A k f (l : list A) j y, nth_error (replace_nth k f l) j = Some y ->
  exists y0, nth_error l j = Some y0 /\ ((j <> k /\ y = y0) \/ (j = k /\ y = f y0)).
Proof.
intros A k f l j y H. rewrite nth_replace in H. destruct (Nat.eqb j k) eqn:Hj.
- apply Nat.eqb_eq in Hj. subst j. destruct (nth_error l k) as [y0|]; cbn in H; [|discriminate].
  injection H as <-. exists y0. split; [reflexivity | right; split; reflexivity].
- exists y. split; [exact H | left; split; [apply Nat.eqb_neq; exact Hj | reflexivity]].
Qed.

Lemma ext_absorb : forall E G m m' rs rs' X k x wl wh wz,
  facts_ok E G -> regions_wf rs = true -> ext_ok E m rs X -> nth_error (xs_rs X) k = Some x ->
  lden E (xr_lo x) <= lden E wl -> lden E wh <= lden E (xr_hi x) ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (lden E wl <= a < lden E wh) -> (forall r, In r rs -> ~ wr E r a) ->
     m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)) ->
  (forall a, lden E wl <= a < lden E wh -> writable_at segs m' a) ->
  (wz = true -> forall a, lden E wl <= a < lden E wh -> mbyte segs m' a = Some (Z_to_bv 8 0)) ->
  skeleton rs' = skeleton rs ->
  ext_ok E m' rs' (XS (replace_nth k (absorb1 G (xs_le X) wl wh wz) (xs_rs X)) (xs_le X)).
Proof.
intros E G m m' rs rs' X k x wl wh wz HG Hwf (HF & Hok & Hd & Hpw) Hx Hlo Hhi Hfr Hww Hwz Hsk.
assert (Hin : In x (xs_rs X)) by exact (nth_error_In _ _ Hx).
assert (SAME : forall y a, In y (xs_rs X) -> in_x E y a -> ~ (lden E wl <= a < lden E wh) -> m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
{ intros y a Hy Ha Hnw. rewrite Forall_forall in Hok, Hd. apply Hfr; [exact (in_x_range E m y a (Hok y Hy) Ha) | exact Hnw |].
  exact (x_not_wr E rs y a Hwf (Hd y Hy) Ha). }
assert (Hxo : xreg_ok E m x) by (rewrite Forall_forall in Hok; exact (Hok x Hin)).
split; [exact HF|]. cbn [xs_rs xs_le]. split; [|split].
- apply Forall_forall. intros y Hy. apply In_nth_error in Hy as (j & Hj).
  destruct (nth_replace_shape _ _ _ _ _ _ Hj) as (y0 & Hj0 & [[Hne ->]|[-> ->]]).
  + pose proof (nth_error_In _ _ Hj0) as Hy0. apply (xreg_ok_same E m); [rewrite Forall_forall in Hok; exact (Hok y0 Hy0)|].
    intros a Ha. apply (SAME y0 a Hy0 Ha). intros Hw.
    pose proof (Hpw j k y0 x Hne Hj0 Hx) as Hdx. unfold xx_disj, in_x in *. lia.
  + rewrite Hx in Hj0. injection Hj0 as <-. destruct Hxo as (X1 & X2 & Xw & Xc).
    unfold xreg_ok, absorb1, in_x. cbn [xr_lo xr_hi xr_zs]. split; [exact X1|]. split; [exact X2|]. split.
    * intros a Ha. destruct (Z_lt_le_dec a (lden E wl)) as [H1|H1]; [|destruct (Z_lt_le_dec a (lden E wh)) as [H2|H2]].
      -- apply (writable_same m m'); [apply (SAME x a Hin Ha); lia | apply Xw; exact Ha].
      -- apply Hww. lia.
      -- apply (writable_same m m'); [apply (SAME x a Hin Ha); lia | apply Xw; exact Ha].
    * rewrite Forall_forall in Xc |- *.
      assert (OLD : forall c a, In c (xr_zs x) -> lden E (xc_lo c) <= a < lden E (xc_hi c) ->
                    (wz = true \/ ~ (lden E wl <= a < lden E wh)) -> in_x E x a /\ mbyte segs m' a = Some (Z_to_bv 8 0)).
      { intros c a Hc Ha Hor. destruct (Xc c Hc a Ha) as [Hxa Hz]. split; [exact Hxa|].
        destruct (Z_lt_le_dec a (lden E wl)) as [H1|H1]; [|destruct (Z_lt_le_dec a (lden E wh)) as [H2|H2]].
        - rewrite (mbyte_same m m' a (SAME x a Hin Hxa ltac:(lia))). exact Hz.
        - destruct Hor as [Hw|Hw]; [exact (Hwz Hw a ltac:(lia)) | exfalso; lia].
        - rewrite (mbyte_same m m' a (SAME x a Hin Hxa ltac:(lia))). exact Hz. }
      destruct wz.
      -- destruct (zcov G (xs_le X) x wl wh).
         ++ intros c Hc a Ha. exact (OLD c a Hc Ha (or_introl eq_refl)).
         ++ intros c Hc a Ha. destruct (zmerge_In _ _ _ _ Hc) as [H1|[H1|(c0 & H1 & H2 & H3)]].
            ** exact (OLD c a H1 Ha (or_introl eq_refl)).
            ** subst c. cbn [xc_lo xc_hi] in Ha. unfold in_x; cbn [xr_lo xr_hi]. split; [lia | exact (Hwz eq_refl a Ha)].
            ** subst c. cbn [xc_lo xc_hi] in Ha. pose proof (lin_eqb_sound E _ _ H2) as He.
               destruct (Z_lt_le_dec a (lden E (xc_hi c0))) as [H4|H4].
               --- exact (OLD c0 a H1 ltac:(lia) (or_introl eq_refl)).
               --- unfold in_x; cbn [xr_lo xr_hi]. split; [lia | exact (Hwz eq_refl a ltac:(lia))].
      -- intros c Hc a Ha. apply filter_In in Hc as [Hc Hk]. apply OLD with (c := c); [exact Hc | exact Ha | right].
         apply orb_prop in Hk as [Hk|Hk]; pose proof (lin_le_sound E _ _ _ _ HG HF Hk); lia.
- apply Forall_forall. intros y Hy. apply In_nth_error in Hy as (j & Hj).
  destruct (nth_replace_shape _ _ _ _ _ _ Hj) as (y0 & Hj0 & Hy).
  pose proof (nth_error_In _ _ Hj0) as Hy0. rewrite Forall_forall in Hd. pose proof (xr_disj_skel E y0 rs rs' Hsk (Hd y0 Hy0)) as H0.
  destruct Hy as [[_ ->]|[_ ->]]; [exact H0|]. exact H0.
- intros i j y1 y2 Hij H1 H2.
  destruct (nth_replace_shape _ _ _ _ _ _ H1) as (z1 & Hz1 & Hy1). destruct (nth_replace_shape _ _ _ _ _ _ H2) as (z2 & Hz2 & Hy2).
  pose proof (Hpw i j z1 z2 Hij Hz1 Hz2) as Hdz. unfold xx_disj in *.
  destruct Hy1 as [[_ ->]|[_ ->]]; destruct Hy2 as [[_ ->]|[_ ->]]; exact Hdz.
Qed.

Lemma wzero_sound : forall E m W, region_ok segs E m W -> wzero W = true ->
  forall a, base_val E (r_base W) + r_lo W <= a < base_val E (r_base W) + r_hi W -> mbyte segs m a = Some (Z_to_bv 8 0).
Proof.
intros E m W (_ & _ & _ & Hc) Hz a Ha. unfold wzero in Hz. apply existsb_exists in Hz as (c & Hin & Hcc).
repeat rewrite andb_true_iff in Hcc. destruct Hcc as ((H1 & H2) & H3). apply Z.leb_le in H1, H2.
rewrite Forall_forall in Hc. pose proof (Hc c Hin) as Hok. unfold chunk_ok in Hok.
set (base := base_val E (r_base W)) in *.
destruct (Hok (a - base - c_off c) ltac:(lia)) as (b & Hb & Hm).
replace (base + c_off c + (a - base - c_off c)) with a in Hm by lia. rewrite Hm. f_equal.
destruct (c_val c) as [w v| | |]; cbn [is_zero_cv cbyte] in H3, Hb; try discriminate.
- destruct v; try discriminate. apply Z.eqb_eq in H3. injection Hb as <-. unfold byte_of_word. cbn [sv_denot].
  rewrite unsigned_lit, H3, Z.shiftr_0_l. reflexivity.
- injection Hb as <-. reflexivity.
Qed.

Variable tbl : ctable.

Definition predict (ss : sstate) : option (option nat * Z * Z) :=
let G := ss_facts ss in let R := sr_get (ss_regs ss) in
match clookup tbl (ss_pc ss) with
| None => None
| Some wz =>
  match decode_any (Z_to_bv 32 wz) with
  | Some (Load sz _ _ rs1 imm, _) =>
      match addr_of (s_alu2 G ALU_ADD (R rs1) (SLit (bv_signed imm))) with
      | Some (b, off) => Some (b, off, Z.of_nat (nbytes sz)) | None => None end
  | Some (Store sz rs1 _ imm, _) =>
      match addr_of (s_alu2 G ALU_ADD (R rs1) (SLit (bv_signed imm))) with
      | Some (b, off) => Some (b, off, Z.of_nat (nbytes sz)) | None => None end
  | _ => None
  end
end.

Inductive xres := XRun (s : sx) | XEcall (s : sx) | XStop (why : stop_reason).
Definition plainE (X : xst) (r : sres) : xres :=
match r with SRun s1 => XRun (SX s1 X) | SEcall s1 => XEcall (SX s1 X) | SStop w => XStop w end.
Definition strip (ss : sstate) (rest : smem) : sstate :=
  mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) rest (ss_resv ss) (ss_facts ss).

Definition sym_stepE (s : sx) : xres :=
let ss := sx_ss s in let X := sx_x s in
match predict ss with
| None => plainE X (sym_stepX segs tbl ss)
| Some (b, off, n) =>
  match find_region (ss_mem ss) b off n with
  | Some _ => plainE X (sym_stepX segs tbl ss)
  | None =>
    match materialize X ss b off n with
    | None => plainE X (sym_stepX segs tbl ss)
    | Some ss' =>
      match sym_stepX segs tbl ss' with
      | SRun ss1 =>
        match ss_mem ss1, xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X) with
        | W' :: rest, Some k =>
            XRun (SX (strip ss1 rest)
                     (XS (replace_nth k (absorb1 (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (wzero W'))
                                      (xs_rs X)) (xs_le X)))
        | _, _ => XStop SR_unsupported
        end
      | SEcall _ => XStop SR_unsupported
      | SStop w => XStop w
      end
    end
  end
end.

Section g.
Hypothesis Htbl : table_ok segs tbl.

Lemma mem_ok_wf : forall E m rs, mem_ok segs E m rs -> regions_wf rs = true.
Proof. intros E m rs H. exact (proj1 H). Qed.

Lemma plainE_run : forall E ss X ms s', st_okF segs E ss ms -> ext_ok E (ms_mem ms) (ss_mem ss) X ->
  plainE X (sym_stepX segs tbl ss) = XRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okFX E s' ms'.
Proof.
intros E ss X ms s' HS HX H. unfold plainE in H. destruct (sym_stepX segs tbl ss) as [ss1|ss1|w] eqn:Hs; try discriminate.
injection H as <-. destruct (sym_stepX_sound segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hst & HS1 & Hfr).
exists ms1. split; [exact Hst|]. split; [exact HS1|]. cbn [sx_ss sx_x].
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & Hm & _).
exact (ext_frame E _ _ _ _ X (mem_ok_wf E _ _ Hm) HX Hfr (sym_stepX_skeleton segs tbl ss ss1 Hs)).
Qed.

Lemma plainE_ecall : forall E ss X ms s', st_okF segs E ss ms -> ext_ok E (ms_mem ms) (ss_mem ss) X ->
  plainE X (sym_stepX segs tbl ss) = XEcall s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E (sx_ss s') ms'
    /\ ext_ok E (ms_mem ms') (ss_mem (sx_ss s')) (sx_x s').
Proof.
intros E ss X ms s' HS HX H. unfold plainE in H. destruct (sym_stepX segs tbl ss) as [ss1|ss1|w] eqn:Hs; try discriminate.
injection H as <-. destruct (sym_stepX_ecall segs tbl Htbl E ss ss1 ms HS Hs) as (ms1 & Hst & HS1 & Hm & Hsk).
exists ms1. split; [exact Hst|]. split; [exact HS1|]. cbn [sx_ss sx_x]. rewrite Hm.
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & Hmo & _).
exact (ext_frame E _ _ _ _ X (mem_ok_wf E _ _ Hmo) HX (frame_of_refl E _ _) Hsk).
Qed.

Lemma win_step : forall E X ss ms b off n ss' ss1 W' rest k,
  st_okF segs E ss ms -> ext_ok E (ms_mem ms) (ss_mem ss) X ->
  materialize X ss b off n = Some ss' -> sym_stepX segs tbl ss' = SRun ss1 -> ss_mem ss1 = W' :: rest ->
  xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X) = Some k ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\
    st_okFX E (SX (strip ss1 rest)
                  (XS (replace_nth k (absorb1 (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (wzero W'))
                                   (xs_rs X)) (xs_le X))) ms'.
Proof.
intros E X ss ms b off n ss' ss1 W' rest k HS HX Hmat Hst Hmem Hk.
destruct (materialize_ok E X ss ms b off n ss' HS HX Hmat) as (HS' & Hn & (z & Hm') & _ & _ & _ & _ & Hfa).
destruct (sym_stepX_sound segs tbl Htbl E ss' ss1 ms HS' Hst) as (ms1 & Hstep & HS1 & Hfr).
pose proof (sym_stepX_skeleton segs tbl ss' ss1 Hst) as Hsk. rewrite Hmem, Hm' in Hsk. cbn [skeleton map] in Hsk.
injection Hsk as Hb Hlo Hhi Hwlo Hwhi Hsk. change (map skel rest = map skel (ss_mem ss)) in Hsk.
fold (skeleton rest) (skeleton (ss_mem ss)) in Hsk.
cbn [win_region r_base r_lo r_hi r_wlo r_whi] in Hb, Hlo, Hhi, Hwlo, Hwhi.
exists ms1. split; [exact Hstep|].
pose proof HS as (_ & _ & _ & _ & _ & _ & _ & Hmo & HG).
pose proof HX as (HF & _).
pose proof HS1 as (Hf1 & Hpc1 & Hsv1 & Hrs1 & Hfrm1 & Hrom1 & Hr1 & Hm1 & HG1).
rewrite Hmem in Hm1. destruct Hm1 as (Hwf1 & Hok1 & Hpd1). cbn [regions_wf] in Hwf1. apply andb_prop in Hwf1 as [_ Hwf1].
apply Forall_cons_iff in Hok1 as [HW' Hok1']. destruct Hpd1 as [_ Hpd1].
split.
- unfold st_okF, strip. cbn [ss_pc ss_regs ss_fregs ss_resv ss_facts ss_mem].
  do 7 (split; [assumption|]). split; [split; [exact Hwf1 | split; assumption] | exact HG1].
- cbn [sx_ss sx_x ss_mem strip].
  destruct (xfind_spec _ _ _ _ _ _ Hk) as (x & Hx & Hl1 & Hl2).
  pose proof (lin_le_sound E _ _ _ _ HG HF Hl1) as L1. pose proof (lin_le_sound E _ _ _ _ HG HF Hl2) as L2.
  apply (ext_absorb E (ss_facts ss) (ms_mem ms) (ms_mem ms1) (ss_mem ss) rest X k x); try assumption.
  + exact (mem_ok_wf E _ _ Hmo).
  + intros a Ha Hnw Hnr. apply (frame_at E (ss_mem ss')); [exact Hfr | exact Ha |]. rewrite Hm'.
    intros r [<-|Hr] Hw; [|exact (Hnr r Hr Hw)]. apply Hnw. unfold wr, win_region in Hw. cbn [r_base r_wlo r_whi] in Hw.
    rewrite !wlin_den. lia.
  + intros a Ha. rewrite !wlin_den in Ha. destruct HW' as (_ & _ & Hw & _). rewrite Hb, Hwlo, Hwhi in Hw.
    replace a with (base_val E b + (a - base_val E b)) by lia. apply Hw. lia.
  + intros Hz a Ha. rewrite !wlin_den in Ha. apply (wzero_sound E _ W' HW' Hz). rewrite Hb, Hlo, Hhi. lia.
Qed.

Theorem sym_stepE_sound : forall E s s' ms, st_okFX E s ms -> sym_stepE s = XRun s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okFX E s' ms'.
Proof.
intros E [ss X] s' ms [HS HX] H. unfold sym_stepE in H. cbn [sx_ss sx_x] in *.
destruct (predict ss) as [[[b off] n]|]; [|exact (plainE_run E ss X ms s' HS HX H)].
destruct (find_region (ss_mem ss) b off n); [exact (plainE_run E ss X ms s' HS HX H)|].
destruct (materialize X ss b off n) as [ss'|] eqn:Hmat; [|exact (plainE_run E ss X ms s' HS HX H)].
destruct (sym_stepX segs tbl ss') as [ss1|ss1|w] eqn:Hst; try discriminate.
destruct (ss_mem ss1) as [|W' rest] eqn:Hmem; [discriminate|].
destruct (xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X)) as [k|] eqn:Hk; [|discriminate].
injection H as <-. exact (win_step E X ss ms b off n ss' ss1 W' rest k HS HX Hmat Hst Hmem Hk).
Qed.

Theorem sym_stepE_ecall : forall E s s' ms, st_okFX E s ms -> sym_stepE s = XEcall s' ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_okF_ecall segs E (sx_ss s') ms'
    /\ ext_ok E (ms_mem ms') (ss_mem (sx_ss s')) (sx_x s').
Proof.
intros E [ss X] s' ms [HS HX] H. unfold sym_stepE in H. cbn [sx_ss sx_x] in *.
destruct (predict ss) as [[[b off] n]|]; [|exact (plainE_ecall E ss X ms s' HS HX H)].
destruct (find_region (ss_mem ss) b off n); [exact (plainE_ecall E ss X ms s' HS HX H)|].
destruct (materialize X ss b off n) as [ss'|] eqn:Hmat; [|exact (plainE_ecall E ss X ms s' HS HX H)].
destruct (sym_stepX segs tbl ss') as [ss1|ss1|w] eqn:Hst; try discriminate.
destruct (ss_mem ss1) as [|W' rest]; [discriminate|].
destruct (xfind (ss_facts ss) (xs_le X) (wlin b off) (wlin b (off + n)) (xs_rs X)); discriminate.
Qed.

Lemma st_okFX_branch : forall E s ms (Q : Prop) c a b, st_okFX E s ms ->
  (branch_taken c (sv_denot E a) (sv_denot E b) = true -> st_okFX E (SX (add_cond (sx_ss s) (mkAC c a b)) (sx_x s)) ms -> Q) ->
  (branch_taken c (sv_denot E a) (sv_denot E b) = false -> st_okFX E (SX (add_cond (sx_ss s) (mkAC (neg_bc c) a b)) (sx_x s)) ms -> Q) ->
  Q.
Proof.
intros E [ss X] ms Q c a b [HS HX] Ht Hf. cbn [sx_ss sx_x] in *.
apply (st_okF_branch segs E ss ms Q c a b HS).
- intros Hb HS'. apply Ht; [exact Hb|]. split; [exact HS' | exact HX].
- intros Hb HS'. apply Hf; [exact Hb|]. split; [exact HS' | exact HX].
Qed.
End g.

End e.

Print Assumptions sym_stepE_sound.
Print Assumptions sym_stepE_ecall.

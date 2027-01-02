(* ExtD0: the input block as a data extent, and back; extent facts across calls.
   - ext_enter a s: the first ordinary region of the form  mkRegion (Some a) lo hi wlo whi [mkChunk lo (CData d sd (hi-lo))]
     with whi <= wlo (not writable) and 0 <= sd leaves ss_mem; the data extent  XD ([a],lo) ([a],hi) d ([a],lo-sd)
     (byte at address x is input byte x - (a + lo - sd)) joins bx_d.  ext_enter_ok: st_okB is kept.
   - ext_exit j a s: a data extent  XD ([a],lo) ([a],hi) d ([a],c)  (lo <= hi) becomes the non-writable ordinary region
     in_region a lo hi d (lo - c), inserted at position j of ss_mem; all data extents are dropped (they may overlap
     each other); word and absence facts are kept.  ext_exit_ok: st_okB is kept, so st_okF holds of the result.
     For b_in (lo = 0, hi = SZ, sd = 0) and j = the entry position, exit(enter(ss)) gives back ss's region list.
   - xfacts_agree: word facts (XW) and absence facts (XN) depend only on the environment; they hold under every E'
     that agrees with E below k (env_agree k: every site's post env) when their atoms lie below k.
   - xd_bytes_frame / xd_bytes_block: a data extent's byte content survives a memory change that keeps its bytes
     (e.g. call_post_frame_k's clause for a kept user block), under such an E'.
   - stB_after_call: an ordinary post-call state plus the pre-call word/absence facts is an st_okB state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd.
Import ListNotations.
Open Scope Z_scope.

(* ---------- computable parts ---------- *)
Definition in_region (a : nat) (lo hi : Z) (d : nat) (sd : Z) : region :=
  mkRegion (Some a) lo hi 0 0 [mkChunk lo (CData d sd (hi - lo))].

Definition in_shape (a : nat) (r : region) : option (Z * Z * nat * Z) :=
match r_base r, r_chunks r with
| Some b, [c] =>
  match c_val c with
  | CData d sd n =>
    if Nat.eqb a b && Z.eqb (c_off c) (r_lo r) && Z.eqb n (r_hi r - r_lo r) && Z.leb (r_whi r) (r_wlo r) && Z.leb 0 sd
    then Some (r_lo r, r_hi r, d, sd) else None
  | _ => None
  end
| _, _ => None
end.

Fixpoint pick (a : nat) (rs : smem) : option (smem * region * smem) :=
match rs with
| [] => None
| r :: t =>
  match in_shape a r with
  | Some _ => Some ([], r, t)
  | None => match pick a t with Some (l1, x, l2) => Some (r :: l1, x, l2) | None => None end
  end
end.

Definition xd_of (a : nat) (lo hi : Z) (d : nat) (sd : Z) : xdata := XD ([a], lo) ([a], hi) d ([a], lo - sd).
Definition set_mem (ss : sstate) (rs : smem) : sstate :=
  mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) rs (ss_resv ss) (ss_facts ss).

Definition ext_enter (a : nat) (s : bx) : option bx :=
match pick a (ss_mem (bss s)) with
| Some (l1, r, l2) =>
  match in_shape a r with
  | Some (lo, hi, d, sd) =>
    Some (BX (SX (set_mem (bss s) (l1 ++ l2)) (bxx s)) (xd_of a lo hi d sd :: bx_d s) (bx_w s) (bx_n s) (bx_fl s))
  | None => None
  end
| None => None
end.
Definition ext_pos (a : nat) (rs : smem) : nat :=
  match pick a rs with Some (l1, _, _) => length l1 | None => O end.
Definition ext_enterF (a : nat) (fl : nat) (ss : sstate) : option bx := ext_enter a (BX (SX ss xnil) [] [] [] fl).

Definition xd_shape (a : nat) (x : xdata) : option (Z * Z * nat * Z) :=
match xd_lo x, xd_hi x, xd_s x with
| ([b1], lo), ([b2], hi), ([b3], c) =>
  if Nat.eqb a b1 && Nat.eqb a b2 && Nat.eqb a b3 && Z.leb lo hi then Some (lo, hi, xd_d x, lo - c) else None
| _, _, _ => None
end.
Fixpoint xd_find (a : nat) (ds : list xdata) : option (Z * Z * nat * Z) :=
match ds with
| [] => None
| x :: t => match xd_shape a x with Some q => Some q | None => xd_find a t end
end.
Definition ins_at (j : nat) (r : region) (rs : smem) : smem := firstn j rs ++ r :: skipn j rs.
Definition ext_exit (j : nat) (a : nat) (s : bx) : option bx :=
match xd_find a (bx_d s) with
| Some (lo, hi, d, sd) =>
  Some (BX (SX (set_mem (bss s) (ins_at j (in_region a lo hi d sd) (ss_mem (bss s)))) (bxx s)) [] (bx_w s) (bx_n s) (bx_fl s))
| None => None
end.

Definition xfacts_lt (k : nat) (ws : list xword) (ns : list xnt) : bool :=
  forallb (fun w => Nat.ltb (xw_k w) k && lin_lt k (xw_s w) && lin_lt k (xw_a w)) ws
  && forallb (fun x => lin_lt k (xn_lo x) && lin_lt k (xn_hi x) && lin_lt k (xn_s x)) ns.

(* ---------- list helpers ---------- *)
Lemma Forall_mid : forall {A} (P : A -> Prop) l1 r l2, Forall P (l1 ++ r :: l2) <-> P r /\ Forall P (l1 ++ l2).
Proof. intros A P l1 r l2. rewrite !Forall_app, Forall_cons_iff. tauto. Qed.

Lemma rwf_F : forall rs, regions_wf rs = true <-> Forall (fun r => region_wf r = true) rs.
Proof.
induction rs as [|r t IH]; cbn; [split; auto|]. rewrite andb_true_iff, Forall_cons_iff, IH. tauto.
Qed.

Lemma ad_F : forall E x l, all_disjoint E x l <-> Forall (extent_disjoint E x) l.
Proof. intros E x l. induction l as [|y t IH]; cbn; [split; auto|]. rewrite Forall_cons_iff, IH. tauto. Qed.

Lemma ed_sym : forall E x y, extent_disjoint E x y -> extent_disjoint E y x.
Proof. intros E x y H. unfold extent_disjoint in *. lia. Qed.

Lemma pd_mid : forall E l1 r l2,
  pairwise_disjoint E (l1 ++ r :: l2) <-> pairwise_disjoint E (l1 ++ l2) /\ Forall (extent_disjoint E r) (l1 ++ l2).
Proof.
intros E l1 r l2. induction l1 as [|x t IH]; cbn [app pairwise_disjoint].
- rewrite ad_F. tauto.
- rewrite !ad_F, IH, Forall_mid, Forall_cons_iff. split.
  + intros ((H1 & H2) & H3 & H4). split; [split; assumption|]. split; [apply ed_sym; exact H1 | exact H4].
  + intros ((H1 & H2) & H3 & H4). split; [split; [apply ed_sym; exact H3 | exact H1]|]. split; assumption.
Qed.

Lemma pick_spec : forall a rs l1 r l2, pick a rs = Some (l1, r, l2) -> rs = l1 ++ r :: l2.
Proof.
intros a rs. induction rs as [|x t IH]; intros l1 r l2 H; cbn in H; [discriminate|].
destruct (in_shape a x); [injection H as <- <- <-; reflexivity|].
destruct (pick a t) as [[[m1 y] m2]|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
rewrite (IH m1 y m2 eq_refl). reflexivity.
Qed.

Lemma lden1 : forall E a c, lden E ([a], c) = bv_unsigned (ew E a) + c.
Proof. intros E a c. unfold lden. cbn [asum fst snd]. unfold uat. lia. Qed.

Lemma in_shape_spec : forall a r lo hi d sd, in_shape a r = Some (lo, hi, d, sd) ->
  r_base r = Some a /\ r_chunks r = [mkChunk lo (CData d sd (hi - lo))] /\ r_lo r = lo /\ r_hi r = hi
  /\ r_whi r <= r_wlo r /\ 0 <= sd.
Proof.
intros a r lo hi d sd H. unfold in_shape in H.
destruct (r_base r) as [b|] eqn:Hb; [|discriminate].
destruct (r_chunks r) as [|c [|c' t]] eqn:Hc; try discriminate.
destruct (c_val c) as [| | |d0 s0 n] eqn:Hv; try discriminate.
destruct (Nat.eqb a b && Z.eqb (c_off c) (r_lo r) && Z.eqb n (r_hi r - r_lo r) && Z.leb (r_whi r) (r_wlo r) && Z.leb 0 s0) eqn:Hk;
  [|discriminate].
injection H as <- <- <- <-. repeat rewrite andb_true_iff in Hk. destruct Hk as ((((H1 & H2) & H3) & H4) & H5).
apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. apply Z.leb_le in H4. apply Z.leb_le in H5. subst.
split; [reflexivity|]. split; [|repeat split; assumption]. destruct c as [o v]. cbn in *. subst. reflexivity.
Qed.

Lemma xd_find_spec : forall a ds lo hi d sd, xd_find a ds = Some (lo, hi, d, sd) ->
  exists x, In x ds /\ xd_d x = d /\ lo <= hi /\ (forall E, lden E (xd_lo x) = bv_unsigned (ew E a) + lo
     /\ lden E (xd_hi x) = bv_unsigned (ew E a) + hi /\ lden E (xd_s x) = bv_unsigned (ew E a) + lo - sd).
Proof.
intros a ds. induction ds as [|x t IH]; intros lo hi d sd H; cbn in H; [discriminate|].
destruct (xd_shape a x) as [q|] eqn:Hs.
- injection H as ->. exists x. split; [left; reflexivity|]. unfold xd_shape in Hs.
  destruct x as [[l1 c1] [l2 c2] dx [l3 c3]]. cbn [xd_lo xd_hi xd_s xd_d] in *.
  destruct l1 as [|b1 [|]]; try discriminate. destruct l2 as [|b2 [|]]; try discriminate. destruct l3 as [|b3 [|]]; try discriminate.
  destruct (Nat.eqb a b1 && Nat.eqb a b2 && Nat.eqb a b3 && Z.leb c1 c2) eqn:Hk; [|discriminate].
  injection Hs as <- <- <- <-. repeat rewrite andb_true_iff in Hk. destruct Hk as (((H1 & H2) & H3) & H4).
  apply Nat.eqb_eq in H1, H2, H3. apply Z.leb_le in H4. subst. split; [reflexivity|]. split; [exact H4|].
  intros E. rewrite !lden1. lia.
- destruct (IH lo hi d sd H) as (y & Hy & R). exists y. split; [right; exact Hy | exact R].
Qed.

Lemma in_region_wf : forall a lo hi d sd, lo <= hi -> region_wf (in_region a lo hi d sd) = true.
Proof.
intros a lo hi d sd H. unfold region_wf, in_region, chunk_inside, c_len, cv_len. cbn [r_lo r_hi r_wlo r_whi r_chunks c_off c_val forallb].
repeat rewrite andb_true_iff. repeat rewrite orb_true_iff. repeat rewrite Z.leb_le.
split; [split; [lia | left; lia]|]. split; [|reflexivity]. split; [split|]; lia.
Qed.

Section e.
Variable segs : list Segment.
Context {fx : FPState}.

(* ---------- entry ---------- *)
Theorem ext_enter_ok : forall E s ms a s', st_okB segs E s ms -> ext_enter a s = Some s' -> st_okB segs E s' ms.
Proof.
intros E s ms a s' ((HS & HX) & Hd & Hw & Hn) H. unfold ext_enter in H.
destruct (pick a (ss_mem (bss s))) as [[[l1 r] l2]|] eqn:Hp; [|discriminate].
destruct (in_shape a r) as [[[[lo hi] d] sd]|] eqn:Hsh; [|discriminate]. injection H as <-.
pose proof (pick_spec a _ l1 r l2 Hp) as Hrs.
destruct (in_shape_spec a r lo hi d sd Hsh) as (Hb & Hc & Hlo & Hhi & Hnw & Hsd).
destruct HS as (Hf & Hpc & Hsv & Hrv & Hfrm & Hrom & Hr & Hm & HG).
destruct Hm as (Hwf & Hok & Hpd). unfold bss in Hrs. rewrite Hrs in Hwf, Hok, Hpd.
apply rwf_F, Forall_mid in Hwf as [Hwr Hwf]. apply Forall_mid in Hok as [Hokr Hok]. apply pd_mid in Hpd as [Hpd Hpdr].
destruct HX as (HF & Hxo & Hxd & Hpw).
assert (Hxd' : Forall (fun x => Forall (xr_disj E x) (l1 ++ l2)) (xs_rs (bxx s))
            /\ Forall (fun x => xr_disj E x r) (xs_rs (bxx s))).
{ rewrite Forall_forall in Hxd. split; rewrite Forall_forall; intros x Hx; pose proof (Hxd x Hx) as Hq;
  unfold bss in Hrs; unfold bxx, bss in *; rewrite Hrs in Hq; apply Forall_mid in Hq; tauto. }
destruct Hxd' as [Hxd1 Hxdr].
unfold st_okB, st_okFX, bss, bxx, set_mem. cbn [bx_e sx_ss sx_x bx_d bx_w bx_n ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
split; [split|split; [|split; assumption]].
- unfold st_okF. cbn [ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
  do 7 (split; [assumption|]). split; [|exact HG]. split; [apply rwf_F; exact Hwf|]. split; assumption.
- split; [exact HF|]. split; [exact Hxo|]. split; [exact Hxd1 | exact Hpw].
- constructor.
  + destruct Hokr as (R1 & R2 & _ & Rc). rewrite Hb in R1, R2, Rc. cbn [base_val] in R1, R2, Rc. rewrite Hlo in R1. rewrite Hhi in R2.
    unfold xdata_ok, xd_of, in_d. cbn [xd_lo xd_hi xd_s xd_d]. rewrite !lden1.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [|split].
    * intros x Hx. rewrite Hc in Rc. apply Forall_cons_iff in Rc as [Rc1 _].
      destruct (Rc1 (x - bv_unsigned (ew E a) - lo)) as (b & Hb1 & Hb2); [unfold c_len; cbn [c_val cv_len]; lia|].
      exists b. cbn [cbyte c_off c_val] in Hb1, Hb2. split.
      -- rewrite <- Hb1. f_equal. lia.
      -- rewrite <- Hb2. f_equal. lia.
    * rewrite Forall_forall in Hpdr |- *. intros r' Hr'. pose proof (Hpdr r' Hr') as Hq. unfold extent_disjoint in Hq.
      unfold dr_disj. cbn [xd_lo xd_hi]. rewrite !lden1. rewrite Hb, Hlo, Hhi in Hq. cbn [base_val] in Hq. lia.
    * rewrite Forall_forall in Hxdr |- *. intros y Hy. pose proof (Hxdr y Hy) as Hq. unfold xr_disj in Hq.
      unfold dx_disj. cbn [xd_lo xd_hi]. rewrite !lden1. rewrite Hb, Hlo, Hhi in Hq. cbn [base_val] in Hq. lia.
  + rewrite Forall_forall in Hd |- *. intros x Hx. destruct (Hd x Hx) as (D1 & D2 & D3 & D4 & D5 & D6).
    unfold xdata_ok. do 4 (split; [assumption|]). split; [|exact D6].
    unfold bss in D5. rewrite Hrs in D5. apply Forall_mid in D5. tauto.
Qed.

Corollary ext_enterF_ok : forall E ss ms a fl s', st_okF segs E ss ms -> ext_enterF a fl ss = Some s' -> st_okB segs E s' ms.
Proof.
intros E ss ms a fl s' H He. apply (ext_enter_ok E (BX (SX ss xnil) [] [] [] fl) ms a s'); [|exact He].
apply st_okFX_B. apply st_okF_X. exact H.
Qed.

(* ---------- exit ---------- *)
Theorem ext_exit_ok : forall E s ms j a s', st_okB segs E s ms -> ext_exit j a s = Some s' -> st_okB segs E s' ms.
Proof.
intros E s ms j a s' ((HS & HX) & Hd & Hw & Hn) H. unfold ext_exit in H.
destruct (xd_find a (bx_d s)) as [[[[lo hi] d] sd]|] eqn:Hf; [|discriminate]. injection H as <-.
destruct (xd_find_spec a _ lo hi d sd Hf) as (x & Hx & Hxd & Hlh & Hden).
destruct (Hden E) as (L1 & L2 & L3).
rewrite Forall_forall in Hd. destruct (Hd x Hx) as (D1 & D2 & D3 & D4 & D5 & D6).
rewrite L1 in D1, D3. rewrite L2 in D2. rewrite L3 in D3.
set (rs := ss_mem (bss s)) in *. set (r := in_region a lo hi d sd).
assert (Hsp : rs = firstn j rs ++ skipn j rs) by (symmetry; apply firstn_skipn).
destruct HS as (Hf0 & Hpc & Hsv & Hrv & Hfrm & Hrom & Hr & Hm & HG).
destruct Hm as (Hwf & Hok & Hpd). change (ss_mem (sx_ss (bx_e s))) with rs in Hwf, Hok, Hpd. rewrite Hsp in Hwf, Hok, Hpd, D5.
destruct HX as (HF & Hxo & Hxdj & Hpw).
assert (Hrok : region_ok segs E (ms_mem ms) r).
{ unfold region_ok, r, in_region. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
  split; [lia|]. split; [lia|]. split; [intros o Ho; lia|]. constructor; [|constructor].
  intros i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
  destruct (D4 (bv_unsigned (ew E a) + lo + i)) as (b & Hb1 & Hb2); [unfold in_d; rewrite L1, L2; lia|].
  exists b. split; [|exact Hb2]. cbn [cbyte]. rewrite Hxd, L3 in Hb1. rewrite <- Hb1. f_equal. f_equal. lia. }
assert (Hrd : Forall (extent_disjoint E r) (firstn j rs ++ skipn j rs)).
{ rewrite Forall_forall in D5 |- *. intros r' Hr'. pose proof (D5 r' Hr') as Hq. unfold dr_disj in Hq. rewrite L1, L2 in Hq.
  unfold extent_disjoint, r, in_region. cbn [r_base r_lo r_hi base_val]. lia. }
unfold st_okB, st_okFX, bss, bxx, set_mem, ins_at. cbn [bx_e sx_ss sx_x bx_d bx_w bx_n ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
fold rs. fold r.
split; [split|split; [constructor|split; assumption]].
- unfold st_okF. cbn [ss_mem ss_pc ss_regs ss_fregs ss_resv ss_facts].
  do 7 (split; [assumption|]). split; [|exact HG]. split; [|split].
  + apply rwf_F, Forall_mid. split; [apply in_region_wf; exact Hlh | apply rwf_F; exact Hwf].
  + apply Forall_mid. split; assumption.
  + apply pd_mid. split; assumption.
- split; [exact HF|]. split; [exact Hxo|]. split; [|exact Hpw].
  rewrite Forall_forall in Hxdj, D6 |- *. intros y Hy. pose proof (Hxdj y Hy) as Hq. change (ss_mem (sx_ss (bx_e s))) with rs in Hq. rewrite Hsp in Hq.
  apply Forall_mid. split; [|exact Hq]. pose proof (D6 y Hy) as Hq2. unfold dx_disj in Hq2. rewrite L1, L2 in Hq2.
  unfold xr_disj, r, in_region. cbn [r_base r_lo r_hi base_val]. lia.
Qed.

Corollary ext_exit_okF : forall E s ms j a s', st_okB segs E s ms -> ext_exit j a s = Some s' -> st_okF segs E (bss s') ms.
Proof. intros E s ms j a s' H He. exact (st_okFX_F segs E _ ms (st_okB_FX segs E s' ms (ext_exit_ok E s ms j a s' H He))). Qed.

(* ---------- facts across calls ---------- *)
Lemma pat_at_ed : forall E E' d i pat, ed E' = ed E -> (pat_at E' d i pat <-> pat_at E d i pat).
Proof. intros E E' d i pat He. unfold pat_at. rewrite He. tauto. Qed.

Theorem xfacts_agree : forall k E E' ws ns, env_agree k E E' -> xfacts_lt k ws ns = true ->
  Forall (xword_ok E) ws -> Forall (xnt_ok E) ns -> Forall (xword_ok E') ws /\ Forall (xnt_ok E') ns.
Proof.
intros k E E' ws ns HA Hlt Hw Hn. unfold xfacts_lt in Hlt. apply andb_prop in Hlt as [Hlw Hln].
rewrite forallb_forall in Hlw, Hln. rewrite Forall_forall in Hw, Hn. split; rewrite Forall_forall.
- intros w Hin. pose proof (Hlw w Hin) as H. repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3).
  apply Nat.ltb_lt in H1. pose proof (Hw w Hin) as Hq. unfold xword_ok in *.
  rewrite (proj1 HA _ H1), (lden_agree k E E' _ HA H2), (lden_agree k E E' _ HA H3). unfold data_word. rewrite (proj2 HA). exact Hq.
- intros x Hin. pose proof (Hln x Hin) as H. repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & H3).
  pose proof (Hn x Hin) as Hq. unfold xnt_ok in *. intros a Ha. rewrite (lden_agree k E E' _ HA H1), (lden_agree k E E' _ HA H2) in Ha.
  rewrite (lden_agree k E E' _ HA H3). rewrite (pat_at_ed E E' _ _ _ (proj2 HA)). exact (Hq a Ha).
Qed.

(* an ordinary state after a call, with the word and absence facts held before it *)
Theorem stB_after_call : forall k E E' ws ns ss' ms' fl, Forall (xword_ok E) ws -> Forall (xnt_ok E) ns ->
  env_agree k E E' -> xfacts_lt k ws ns = true -> st_okF segs E' ss' ms' ->
  st_okB segs E' (BX (SX ss' xnil) [] ws ns fl) ms'.
Proof.
intros k E E' ws ns ss' ms' fl Hw Hn HA Hlt HS. destruct (xfacts_agree k E E' ws ns HA Hlt Hw Hn) as [Hw' Hn'].
split; [apply st_okF_X; exact HS|]. split; [constructor|]. split; assumption.
Qed.

(* the byte part of a data extent, and its frame *)
Definition xd_bytes (E : env) (m : word -> option byte) (x : xdata) : Prop :=
  0 <= lden E (xd_lo x) /\ lden E (xd_hi x) <= 2 ^ 64 /\ lden E (xd_s x) <= lden E (xd_lo x)
  /\ (forall a, in_d E x a -> exists b, nth_error (ed E (xd_d x)) (Z.to_nat (a - lden E (xd_s x))) = Some b
                                        /\ mbyte segs m a = Some b).
Lemma xdata_ok_bytes : forall E m rs xs x, xdata_ok segs E m rs xs x -> xd_bytes E m x.
Proof. intros E m rs xs x (H1 & H2 & H3 & H4 & _). repeat split; assumption. Qed.
Lemma xdata_ok_of_bytes : forall E m rs xs x, xd_bytes E m x -> Forall (dr_disj E x) rs -> Forall (dx_disj E x) xs ->
  xdata_ok segs E m rs xs x.
Proof. intros E m rs xs x (H1 & H2 & H3 & H4) H5 H6. repeat split; assumption. Qed.

Theorem xd_bytes_frame : forall k E E' m m' x, xd_bytes E m x -> env_agree k E E' ->
  lin_lt k (xd_lo x) && lin_lt k (xd_hi x) && lin_lt k (xd_s x) = true ->
  (forall a, in_d E x a -> mbyte segs m' a = mbyte segs m a) -> xd_bytes E' m' x.
Proof.
intros k E E' m m' x (H1 & H2 & H3 & H4) HA Hlt Hm. repeat rewrite andb_true_iff in Hlt. destruct Hlt as ((T1 & T2) & T3).
unfold xd_bytes, in_d in *. rewrite (lden_agree k E E' _ HA T1), (lden_agree k E E' _ HA T2), (lden_agree k E E' _ HA T3).
split; [lia|]. split; [lia|]. split; [lia|]. intros a Ha. destruct (H4 a Ha) as (b & Hb1 & Hb2). exists b.
rewrite (proj2 HA), (Hm a Ha). split; assumption.
Qed.

(* the frame clause of a kept user block (call_post_frame_k, free_site, the site lemmas' Inv): block n of size sz *)
Corollary xd_bytes_block : forall k E E' m m' n sz lo hi d sx, xd_bytes E m (XD ([n], lo) ([n], hi) d sx) ->
  env_agree k E E' -> (n < k)%nat -> lin_lt k sx = true -> 0 <= lo -> hi <= sz ->
  (forall i, 0 <= i < sz -> mbyte segs m' (bv_unsigned (ew E n) + i) = mbyte segs m (bv_unsigned (ew E n) + i)) ->
  xd_bytes E' m' (XD ([n], lo) ([n], hi) d sx).
Proof.
intros k E E' m m' n sz lo hi d sx H HA Hn Hs Hlo Hhi Hb. apply (xd_bytes_frame k E E' m m' _ H HA).
- cbn [xd_lo xd_hi xd_s lin_lt fst forallb]. rewrite Hs. apply Nat.ltb_lt in Hn. rewrite Hn. reflexivity.
- intros a Ha. unfold in_d in Ha. cbn [xd_lo xd_hi] in Ha. rewrite !lden1 in Ha.
  replace a with (bv_unsigned (ew E n) + (a - bv_unsigned (ew E n))) by lia. apply Hb. lia.
Qed.
End e.

Print Assumptions ext_enter_ok.
Print Assumptions ext_exit_ok.
Print Assumptions xfacts_agree.
Print Assumptions stB_after_call.
Print Assumptions xd_bytes_block.

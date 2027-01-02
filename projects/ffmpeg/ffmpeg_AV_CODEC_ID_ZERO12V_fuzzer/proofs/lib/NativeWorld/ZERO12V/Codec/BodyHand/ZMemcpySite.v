(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YI04.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YI04.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YI04.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YI04.v: its memcpy_spec, renamed mc_spec and restated for every floating-point state. *)
(*
   Decoder-neutral memcpy call-site adapter for the engine-state world (Exp.ExtBSnd.st_okB).
   No decoder data: a section over the image segments `segs`, the memcpy entry `A`, and the callee
   behaviour `mc_spec` (exactly the statement form of the image-local `YN3b.src0_memcpy`, for any FPState).
   At a call state L (pc = A, ra in x1) whose destination [d, d+n) lies inside one extent x of the state
   (an xregion with no zero chunks; every extent of the state without zero chunks) and whose source
   [s, s+n) lies inside one region r of the state with every source byte present, the call returns to ra
   with the copied bytes written, and the state invariant holds at `mcret ra k L` (the clobbered
   registers 5,6,7,11..17,28 become the fresh atoms k..k+10) in `mcE E k regs'`.
   Reuse (FRWU, CYUV): import ZBr and this file; instantiate MC with YN3b.src0_memcpy (segs := zsegs = src0segs,
   A := src0_A_memcpy); the atom bounds (ss_atoms_ltF / mem_atoms_lt / b_atoms_lt k), the extent and region
   membership and the "no zero chunks" check are booleans/vm facts on the concrete leaf. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr.
Import ListNotations.
Open Scope Z_scope.

Definition MCL : list nat := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28]%nat.
Definition mc_regs (k : nat) (rs : list sv) : list sv :=
  fold_left (fun rs (p : nat * nat) => sr_upd rs (fst p) (SOff (k + snd p) 0)) (combine MCL (seq 0 11)) rs.
Definition mcret (ra : Z) (k : nat) (L : bx) : bx :=
  let ss := bss L in
  BX (SX (mkSST ra (mc_regs k (ss_regs ss)) (ss_fregs ss) (ss_mem ss) None (ss_facts ss)) (bxx L))
     (bx_d L) (bx_w L) (bx_n L) (bx_fl L).

Fixpoint posn (i : nat) (l : list nat) (j : nat) : option nat :=
  match l with [] => None | c :: t => if Nat.eqb c i then Some j else posn i t (S j) end.
Definition mcsel (k i : nat) (v : sv) : sv := match posn i MCL 0 with Some j => SOff (k + j) 0 | None => v end.
Lemma mc_regs_nth : forall k rs i, nth i (mc_regs k rs) (SLit 0) = mcsel k i (nth i rs (SLit 0)).
Proof.
intros k rs i. unfold mc_regs. cbn [fold_left combine seq MCL fst snd]. rewrite !nth_sr_upd.
do 29 (destruct i as [|i]; [reflexivity|]). reflexivity.
Qed.
Lemma posn_some : forall i l j0 j, posn i l j0 = Some j -> (j0 <= j)%nat /\ (j < j0 + length l)%nat /\ nth (j - j0) l 0%nat = i.
Proof.
intros i l. induction l as [|c t IH]; intros j0 j H; [discriminate|]. cbn [posn] in H.
destruct (Nat.eqb_spec c i) as [<-|Hne].
- injection H as <-. cbn [length]. rewrite Nat.sub_diag. cbn. split; [lia|]. split; [lia|reflexivity].
- destruct (IH (S j0) j H) as (H1 & H2 & H3). cbn [length]. split; [lia|]. split; [lia|].
  replace (j - j0)%nat with (S (j - S j0)) by lia. exact H3.
Qed.
Lemma posn_none : forall i l j0, posn i l j0 = None -> ~ In i l.
Proof.
intros i l. induction l as [|c t IH]; intros j0 H Hin; [exact Hin|]. cbn [posn] in H.
destruct (Nat.eqb_spec c i) as [<-|Hne]; [discriminate|]. destruct Hin as [->|Hin]; [exact (Hne eq_refl)|exact (IH _ H Hin)].
Qed.

Definition mcw (regs' : bvmap 5 word) (j : nat) : word := getr regs' (Z_to_bv 5 (Z.of_nat (nth j MCL 0%nat))).
Definition mcE (E : env) (k : nat) (regs' : bvmap 5 word) : env :=
  mkEnv (fun n => if (k <=? n)%nat && (n <? k + 11)%nat then mcw regs' (n - k) else ew E n) (ed E).
Lemma mcE_agree : forall E k regs', env_agree k E (mcE E k regs').
Proof.
intros E k regs'. split; [|reflexivity]. intros n Hn. cbn [ew mcE].
destruct (Nat.leb_spec k n); [lia|reflexivity].
Qed.
Lemma mcE_at : forall E k regs' j, (j < 11)%nat -> ew (mcE E k regs') (k + j) = mcw regs' j.
Proof.
intros E k regs' j Hj. cbn [ew mcE]. destruct (Nat.leb_spec k (k + j)); [|lia].
destruct (Nat.ltb_spec (k + j) (k + 11)); [|lia]. cbn. f_equal. lia.
Qed.

Lemma soff0 : forall E n, sv_denot E (SOff n 0) = ew E n.
Proof.
intros E n. apply bv_eq. rewrite den_soff. unfold u. rewrite Z.add_0_r. apply Z.mod_small.
pose proof (u_range E n) as R. unfold u in R. exact R.
Qed.
Lemma reg_of_ridx : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
intros r. unfold ridx. pose proof (u5_range r). rewrite Z2Nat.id by lia. apply Z_to_bv_bv_unsigned.
Qed.

Section m. Context {fx : FPState}.
Variable segs : list Segment.
Variable A : Z.

(* the callee: exactly the statement form of YN3b.src0_memcpy, for every FPState *)
Definition mc_spec : Prop :=
  forall (fx' : FPState) (bs : list byte) (d s n : word) (mem rom : word -> option byte) (regs : bvmap 5 word),
  getr regs 10 = d -> getr regs 11 = s -> getr regs 12 = n ->
  bv_unsigned n = Z.of_nat (length bs) ->
  rdn segs mem s (length bs) = Some bs ->
  store_ok segs mem d (length bs) = true ->
  bv_unsigned d + Z.of_nat (length bs) <= 2^64 ->
  bv_unsigned s + Z.of_nat (length bs) <= 2^64 ->
  (bv_unsigned d + Z.of_nat (length bs) <= bv_unsigned s \/ bv_unsigned s + Z.of_nat (length bs) <= bv_unsigned d) ->
  exists regs',
  msteps segs (@mkst fx' regs (Z_to_bv 64 A) mem rom) (@mkst fx' regs' (v_jalr (getr regs 1) 0) (wbytes mem d bs) rom)
  /\ getr regs' 10 = d
  /\ (forall r : reg, r <> 5%bv -> r <> 6%bv -> r <> 7%bv -> r <> 11%bv -> r <> 12%bv ->
      r <> 13%bv -> r <> 14%bv -> r <> 15%bv -> r <> 16%bv -> r <> 17%bv -> r <> 28%bv ->
      getr regs' r = getr regs r).

(* ---------- registers ---------- *)
Lemma mc_regs_ok : forall E' k sr regs regs',
  regs_ok E' sr regs -> (forall j, (j < 11)%nat -> ew E' (k + j) = mcw regs' j) ->
  (forall r : reg, r <> 5%bv -> r <> 6%bv -> r <> 7%bv -> r <> 11%bv -> r <> 12%bv ->
      r <> 13%bv -> r <> 14%bv -> r <> 15%bv -> r <> 16%bv -> r <> 17%bv -> r <> 28%bv ->
      getr regs' r = getr regs r) ->
  regs_ok E' (mc_regs k sr) regs'.
Proof.
intros E' k sr regs regs' HR HE Hfr r. pose proof (HR r) as Hr. unfold sr_get in Hr |- *.
destruct (bv_eqb r 0) eqn:H0.
- unfold getr in Hr |- *. rewrite H0 in Hr |- *. exact Hr.
- rewrite mc_regs_nth. unfold mcsel. destruct (posn (ridx r) MCL 0) as [j|] eqn:Hp.
  + destruct (posn_some _ _ _ _ Hp) as (_ & Hj & Hn). rewrite Nat.sub_0_r in Hn. cbn [length] in Hj.
    rewrite soff0, (HE j Hj). unfold mcw. rewrite Hn, reg_of_ridx. reflexivity.
  + pose proof (posn_none _ _ _ Hp) as Hn. rewrite <- Hr. apply Hfr; intros Hc; apply Hn; rewrite Hc;
      repeat (first [left; reflexivity | right]).
Qed.

(* ---------- memory: the written range lies inside an extent ---------- *)
Lemma u64_lit : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a H. apply unsigned_lit_small. exact H. Qed.
Lemma wb_raw_out : forall m d bs a, 0 <= d -> d + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= a < 2 ^ 64 ->
  (a < d \/ d + Z.of_nat (length bs) <= a) -> wbytes m (Z_to_bv 64 d) bs (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof.
intros m d bs a Hd Hn Ha HH. destruct bs as [|b0 bs']; [reflexivity|]. set (bs := b0 :: bs') in *.
assert (Hl : 1 <= Z.of_nat (length bs)) by (subst bs; cbn [length]; lia). destruct HH as [H|H].
- apply wbytes_below; rewrite !u64_lit by lia; lia.
- apply wbytes_above; rewrite !u64_lit by lia; lia.
Qed.
Lemma wb_mbyte_out : forall m d bs a, 0 <= d -> d + Z.of_nat (length bs) <= 2 ^ 64 -> 0 <= a < 2 ^ 64 ->
  (a < d \/ d + Z.of_nat (length bs) <= a) -> mbyte segs (wbytes m (Z_to_bv 64 d) bs) a = mbyte segs m a.
Proof. intros m d bs a Hd Hn Ha H. unfold mbyte. rewrite (wb_raw_out m d bs a Hd Hn Ha H). reflexivity. Qed.

Lemma region_ok_wb : forall E m r d bs, region_wf r = true -> region_ok segs E m r ->
  0 <= d -> d + Z.of_nat (length bs) <= 2 ^ 64 ->
  (d + Z.of_nat (length bs) <= base_val E (r_base r) + r_lo r \/ base_val E (r_base r) + r_hi r <= d) ->
  region_ok segs E (wbytes m (Z_to_bv 64 d) bs) r.
Proof.
intros E m r d bs Hwf (H1 & H2 & Hw & Hc) Hd Hn Hdj. split; [exact H1|]. split; [exact H2|].
split; [intros o Ho; apply (writable_at_grows segs m); [apply wbytes_grows|exact (Hw o Ho)]|].
unfold region_wf in Hwf. apply andb_prop in Hwf as [_ Hci]. rewrite forallb_forall in Hci.
rewrite Forall_forall in Hc |- *. intros c Hin. pose proof (Hci c Hin) as Hi. unfold chunk_inside in Hi.
apply andb_prop in Hi as [Hi H3]. apply andb_prop in Hi as [Hi1 Hi2]. apply Z.leb_le in Hi1, Hi2, H3.
apply chunk_ok_wbytes_out; try lia. exact (Hc c Hin).
Qed.
Lemma mem_ok_wb : forall E m rs d bs, mem_ok segs E m rs -> 0 <= d -> d + Z.of_nat (length bs) <= 2 ^ 64 ->
  Forall (fun r => d + Z.of_nat (length bs) <= base_val E (r_base r) + r_lo r \/ base_val E (r_base r) + r_hi r <= d) rs ->
  mem_ok segs E (wbytes m (Z_to_bv 64 d) bs) rs.
Proof.
intros E m rs d bs (Hwf & Hok & Hpd) Hd Hn Hdj. split; [exact Hwf|]. split; [|exact Hpd].
rewrite Forall_forall in Hok, Hdj |- *. intros r Hin.
exact (region_ok_wb E m r d bs (regions_wf_In rs r Hwf Hin) (Hok r Hin) Hd Hn (Hdj r Hin)).
Qed.
Lemma ext_ok_wb : forall E m rs X d bs, ext_ok segs E m rs X -> Forall (fun y => xr_zs y = []) (xs_rs X) ->
  ext_ok segs E (wbytes m (Z_to_bv 64 d) bs) rs X.
Proof.
intros E m rs X d bs (HF & Hok & Hd & Hpw) Hz. split; [exact HF|]. split; [|split; [exact Hd|exact Hpw]].
rewrite Forall_forall in Hok, Hz |- *. intros y Hin. destruct (Hok y Hin) as (X1 & X2 & Xw & _).
split; [exact X1|]. split; [exact X2|]. split.
- intros a Ha. apply (writable_at_grows segs m); [apply wbytes_grows|exact (Xw a Ha)].
- rewrite (Hz y Hin). constructor.
Qed.
Lemma xdata_ok_wb : forall E m rs xs x xd d bs, xdata_ok segs E m rs xs xd -> In x xs ->
  lden E (xr_lo x) <= d -> d + Z.of_nat (length bs) <= lden E (xr_hi x) -> 0 <= d -> d + Z.of_nat (length bs) <= 2 ^ 64 ->
  xdata_ok segs E (wbytes m (Z_to_bv 64 d) bs) rs xs xd.
Proof.
intros E m rs xs x xd d bs (H1 & H2 & H3 & Hb & Hr & Hx) Hin Hlo Hhi Hd Hn.
split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|split; [exact Hr|exact Hx]].
intros a Ha. destruct (Hb a Ha) as (b & Hb1 & Hb2). exists b. split; [exact Hb1|].
rewrite Forall_forall in Hx. pose proof (Hx x Hin) as Hdx. unfold dx_disj, in_d in *.
rewrite wb_mbyte_out by lia. exact Hb2.
Qed.

(* ---------- source bytes ---------- *)
Lemma rdn_present : forall m n a, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  (forall i, 0 <= i < Z.of_nat n -> m (Z_to_bv 64 (a + i)) <> None) ->
  exists bs, rdn segs m (Z_to_bv 64 a) n = Some bs /\ length bs = n.
Proof.
intros m n. induction n as [|n IH]; intros a Ha Hnw Hp; [exists []; split; reflexivity|].
pose proof (Hp 0 ltac:(lia)) as H0. rewrite Z.add_0_r in H0.
destruct (m (Z_to_bv 64 a)) as [b|] eqn:Hb; [|exact (False_ind _ (H0 eq_refl))].
destruct (IH (a + 1) ltac:(lia) ltac:(lia) ltac:(intros i Hi; replace (a + 1 + i) with (a + (1 + i)) by lia; apply Hp; lia))
  as (bs & Hbs & Hlen).
exists (b :: bs). cbn [rdn]. rewrite Hb. rewrite Z_to_bv64_add1. rewrite Hbs. split; [reflexivity|cbn; lia].
Qed.

(* ---------- agreement of extents and bases ---------- *)
Lemma base_agree_in : forall k E E' rs r, env_agree k E E' -> mem_atoms_lt k rs = true -> In r rs ->
  base_val E' (r_base r) = base_val E (r_base r).
Proof.
intros k E E' rs r HA Hm Hr. unfold mem_atoms_lt in Hm. rewrite forallb_forall in Hm. pose proof (Hm r Hr) as Hra.
unfold region_atoms_lt in Hra. apply andb_prop in Hra as [Hb _]. exact (base_val_agree k E E' _ HA Hb).
Qed.
Lemma x_agree_in : forall k E E' L x, env_agree k E E' -> b_atoms_lt k L = true -> In x (xs_rs (bxx L)) ->
  lden E' (xr_lo x) = lden E (xr_lo x) /\ lden E' (xr_hi x) = lden E (xr_hi x).
Proof.
intros k E E' L x HA Hb Hx. unfold b_atoms_lt, x_atoms_lt in Hb. repeat rewrite andb_true_iff in Hb.
destruct Hb as ((((Hb & _) & _) & _) & _). rewrite forallb_forall in Hb. pose proof (Hb x Hx) as H.
repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & _).
split; [exact (lden_agree k E E' _ HA H1)|exact (lden_agree k E E' _ HA H2)].
Qed.

(* ---------- the call site ---------- *)
Lemma okB_eta : forall E L ms, st_okB segs E L ms -> ss_resv (bss L) = None ->
  ms = @mkst (mkFP (ms_fregs ms) (ms_fcsr ms)) (ms_regs ms) (Z_to_bv 64 (ss_pc (bss L))) (ms_mem ms) (ms_rom ms).
Proof.
intros E L ms HS Hrv. destruct HS as ((HF & _) & _). destruct HF as (_ & Hpc & Hsvc & Hres & _).
unfold bss in Hrv. rewrite Hrv in Hres. cbn in Hres. unfold bss. destruct ms as [regs fregs pcv pend resv fcsr mem rom]; cbn in *. subst. reflexivity.
Qed.

Hypothesis MC : mc_spec.

Theorem mc_site : forall E L ms k ra x r d s n,
  st_okB segs E L ms -> ss_pc (bss L) = A -> ss_resv (bss L) = None ->
  sr_get (ss_regs (bss L)) 1%bv = SLit ra -> v_jalr (Z_to_bv 64 ra) 0 = Z_to_bv 64 ra ->
  ss_atoms_ltF k (bss L) = true -> mem_atoms_lt k (ss_mem (bss L)) = true -> b_atoms_lt k L = true ->
  getr (ms_regs ms) 10%bv = Z_to_bv 64 d -> getr (ms_regs ms) 11%bv = Z_to_bv 64 s ->
  getr (ms_regs ms) 12%bv = Z_to_bv 64 n -> 0 <= n ->
  In x (xs_rs (bxx L)) -> Forall (fun y => xr_zs y = []) (xs_rs (bxx L)) ->
  lden E (xr_lo x) <= d -> d + n <= lden E (xr_hi x) -> d < 2 ^ 64 ->
  In r (ss_mem (bss L)) -> base_val E (r_base r) + r_lo r <= s -> s + n <= base_val E (r_base r) + r_hi r -> s < 2 ^ 64 ->
  (forall i, 0 <= i < n -> ms_mem ms (Z_to_bv 64 (s + i)) <> None) ->
  exists ms' regs' bs, msteps segs ms ms' /\ Z.of_nat (length bs) = n /\
    ms_mem ms' = wbytes (ms_mem ms) (Z_to_bv 64 d) bs /\
    env_agree k E (mcE E k regs') /\ st_okB segs (mcE E k regs') (mcret ra k L) ms'.
Proof.
intros E L ms k ra x r d s n HS Hpc Hrv Hra Hjr Hk1 Hk2 Hk3 H10 H11 H12 Hn Hx Hz Hd1 Hd2 Hd3 Hr Hs1 Hs2 Hs3 Hp.
pose proof HS as ((HF & HX) & HD & HW & HN).
pose proof HX as (_ & Hxok & Hxd & _).
rewrite Forall_forall in Hxok, Hxd. pose proof (Hxok x Hx) as (X1 & X2 & Xw & _).
pose proof (Hxd x Hx) as Hxr. rewrite Forall_forall in Hxr. pose proof (Hxr r Hr) as Hxr1. unfold xr_disj in Hxr1.
pose proof HF as (_ & _ & _ & _ & _ & Hrom & HR & HM & HG).
pose proof HM as (Hwf & Hrok & _). rewrite Forall_forall in Hrok. pose proof (Hrok r Hr) as (R1 & R2 & _).
destruct (rdn_present (ms_mem ms) (Z.to_nat n) s ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
  ltac:(intros i Hi; rewrite Z2Nat.id in Hi by lia; exact (Hp i Hi))) as (bs & Hbs & Hlen).
assert (HL : Z.of_nat (length bs) = n) by (rewrite Hlen; lia).
set (fx' := mkFP (ms_fregs ms) (ms_fcsr ms)).
assert (Hst : store_ok segs (ms_mem ms) (Z_to_bv 64 d) (length bs) = true).
{ apply store_ok_of_all; [rewrite u64_lit by lia; lia|]. intros w Hw. rewrite u64_lit in Hw by lia.
  pose proof (Xw (bv_unsigned w) ltac:(unfold in_x; lia)) as Hw'. unfold writable_at in Hw'.
  rewrite Z_to_bv_bv_unsigned in Hw'. exact Hw'. }
destruct (MC fx' bs (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 n) (ms_mem ms) (ms_rom ms) (ms_regs ms) H10 H11 H12
  ltac:(rewrite u64_lit by lia; lia) ltac:(rewrite <- Hlen in Hbs; exact Hbs) Hst
  ltac:(rewrite u64_lit by lia; lia) ltac:(rewrite u64_lit by lia; lia) ltac:(rewrite !u64_lit by lia; lia))
  as (regs' & Hms & _ & Hfr).
set (E' := mcE E k regs').
assert (HA : env_agree k E E') by apply mcE_agree.
pose proof (st_okB_agree_w segs k E E' L ms HS HA Hk1 Hk2 Hk3) as HS'.
assert (Hj : v_jalr (getr (ms_regs ms) 1%bv) 0 = Z_to_bv 64 ra).
{ rewrite (HR 1%bv). change (sr_get (ss_regs (bss L)) 1%bv) with (sr_get (ss_regs (sx_ss (bx_e L))) 1%bv) in Hra. rewrite Hra. exact Hjr. }
rewrite Hj in Hms.
exists (@mkst fx' regs' (Z_to_bv 64 ra) (wbytes (ms_mem ms) (Z_to_bv 64 d) bs) (ms_rom ms)), regs', bs.
split; [rewrite (okB_eta E L ms HS Hrv) at 1; rewrite Hpc; exact Hms|].
split; [exact HL|]. split; [reflexivity|]. split; [exact HA|].
destruct HS' as ((HF' & HX') & HD' & HW' & HN').
destruct HF' as (Hfr' & _ & _ & _ & Hfcsr' & _ & HR' & HM' & HG').
assert (Hd0 : 0 <= d) by lia. assert (Hdn : d + Z.of_nat (length bs) <= 2 ^ 64) by lia.
split; [split; [|]|split; [|split; [exact HW'|exact HN']]].
- split; [exact Hfr'|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hfcsr'|]. split; [exact Hrom|]. split.
  + apply (mc_regs_ok E' k _ (ms_regs ms) regs' HR'); [intros j Hjj; apply mcE_at; exact Hjj|exact Hfr].
  + split; [|exact HG']. apply mem_ok_wb; [exact HM'|exact Hd0|exact Hdn|].
    pose proof HX as (_ & _ & Hxd0 & _). rewrite Forall_forall in Hxd0. pose proof (Hxd0 x Hx) as Hxx.
    rewrite Forall_forall in Hxx |- *. intros r' Hr'. pose proof (Hxx r' Hr') as Hq. unfold xr_disj in Hq.
    pose proof (base_agree_in k E E' (ss_mem (bss L)) r' HA Hk2 Hr') as Hb. unfold E' in Hb |- *. rewrite Hb.
    clear - Hq Hd1 Hd2 HL. lia.
- apply ext_ok_wb; [exact HX'|exact Hz].
- rewrite Forall_forall in HD' |- *. intros xd Hin. pose proof (HD' xd Hin) as Hxd'.
  destruct (x_agree_in k E E' L x HA Hk3 Hx) as [Q1 Q2].
  apply (xdata_ok_wb E' _ _ _ x xd d bs Hxd' Hx); clear - Q1 Q2 Hd1 Hd2 HL Hd0 Hdn; lia.
Qed.
End m.

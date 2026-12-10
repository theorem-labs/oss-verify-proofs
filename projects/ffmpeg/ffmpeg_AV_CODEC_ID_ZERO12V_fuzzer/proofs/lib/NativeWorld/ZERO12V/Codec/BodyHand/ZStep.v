(* SCRATCH (runs/zero12v-body, job zero12v-body link 3 / B142; rule 9).  ZERO12V: one full group of the inner loop
   (GF -> GF | GT_k | LATCH).  Shape of V210X VStep.phase_step: the target state is chosen from E BEFORE ZBr.seg;
   the preparation of the continue leaf is addQ stepA T, sound by ZPrep.addQ_ok with ZInv.Qgf / Qgt at the moved
   group head. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZPrep.
Import ListNotations.
Open Scope Z_scope.

Definition rchk (r : ren) (l : list (nat * sv)) : bool :=
  forallb (fun p => match ren_lookup r (fst p) with Some v => sv_eqb v (snd p) | None => false end) l.
Lemma rchk_ok : forall r l n v, rchk r l = true -> In (n, v) l -> ren_lookup r n = Some v.
Proof.
intros r l n v H Hin. unfold rchk in H. rewrite forallb_forall in H. pose proof (H _ Hin) as Hp. cbn [fst snd] in Hp.
destruct (ren_lookup r n) as [v'|]; [|discriminate]. apply sv_eqb_eq in Hp. subst. reflexivity.
Qed.
Definition nob (r : ren) : bool := forallb (fun n => match ren_lookup r n with None => true | Some _ => false end) base_ps.
Lemma nob_ok : forall r n, nob r = true -> In n base_ps -> ren_lookup r n = None.
Proof.
intros r n H Hn. unfold nob in H. rewrite forallb_forall in H. pose proof (H _ Hn) as Hp.
destruct (ren_lookup r n); [discriminate|reflexivity].
Qed.
Lemma u_renv_none : forall E r n, ren_lookup r n = None -> u (renv E r) n = u E n.
Proof. intros E r n H. unfold u, renv. cbn [ew]. rewrite H. reflexivity. Qed.
Lemma base_lt : forall n, In n base_ps -> (n < 200)%nat.
Proof. intros n Hn. assert (H : forallb (fun n => Nat.ltb n 200) base_ps = true) by (vm_compute; reflexivity).
rewrite forallb_forall in H. apply Nat.ltb_lt. exact (H n Hn). Qed.
Lemma geo_base : forall E E', (forall n, In n base_ps -> u E' n = u E n) -> geo E -> geo E'.
Proof. intros E E' B G. unfold geo in *. rewrite !B by (vm_compute; tauto). exact G. Qed.

(* the latch invariant: row L finished *)
Definition HL (E : env) (L : Z) : Prop :=
  geo E /\ 0 <= L < u E aH /\ u E aL = L /\ u E aE = u E PKT + (L + 1) * u E aST.

Lemma HG_next : forall E E' L x, HG E L x -> x + 6 < u E aW ->
  (forall n, In n base_ps -> u E' n = u E n) ->
  u E' aL = (u E aL + 0) mod 2 ^ 64 -> u E' aE = (u E aE + 0) mod 2 ^ 64 -> u E' aS = (u E aS + 16) mod 2 ^ 64 ->
  u E' aX = (u E aX + 6) mod 2 ^ 64 -> u E' aD = (u E aD + -6) mod 2 ^ 64 -> u E' aD2 = (u E aD2 + -12) mod 2 ^ 64 ->
  u E' aYp = (u E aYp + 12) mod 2 ^ 64 -> u E' aUp = (u E aUp + 6) mod 2 ^ 64 -> u E' aVp = (u E aVp + 6) mod 2 ^ 64 ->
  HG E' L (x + 6).
Proof.
intros E E' L x HI Hw B HL0 HE HS HX HD HD2 HY HU HV.
pose proof HI as (G & HLr & Hx & Hm & HaL & HaX & HaD & HaD2 & HaY & HaU & HaV & HaE & HaS).
pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
pose proof (rem_full (u E aW) (u E aST) x ltac:(clear - Hx; lia) ltac:(clear - Hw; lia) Hm G3) as RF.
pose proof (Z.div_pos x 6 ltac:(clear - Hx; lia) ltac:(lia)) as X6.
pose proof (u_range E 85). pose proof (u_range E 86). pose proof (u_range E 87). pose proof (u_range E aST) as RST.
pose proof (mul_le_h (u E 85) L (u E aH) ltac:(lia) HLr) as M0.
pose proof (mul_le_h (u E 86) L (u E aH) ltac:(lia) HLr) as M1.
pose proof (mul_le_h (u E 87) L (u E aH) ltac:(lia) HLr) as M2.
assert (M3 : 0 <= u E 85 * L) by (apply Z.mul_nonneg_nonneg; lia).
assert (M4 : 0 <= u E 86 * L) by (apply Z.mul_nonneg_nonneg; lia).
assert (M5 : 0 <= u E 87 * L) by (apply Z.mul_nonneg_nonneg; lia).
assert (M6 : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; lia).
assert (M7 : (L + 1) * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (M8 : (L + 1) * u E aST = L * u E aST + u E aST) by ring.
pose proof (hw2_ge (u E aW) ltac:(lia)) as HW.
assert (D6 : (x + 6) / 6 = x / 6 + 1) by (replace (x + 6) with (x + 1 * 6) by ring; rewrite Z.div_add by lia; reflexivity).
assert (Dm : (x + 6) mod 6 = 0) by (replace (x + 6) with (x + 1 * 6) by ring; rewrite Z_mod_plus_full; exact Hm).
assert (BW : u E' aW = u E aW) by (apply B; vm_compute; tauto).
assert (BH : u E' aH = u E aH) by (apply B; vm_compute; tauto).
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (B82 : u E' 82 = u E 82) by (apply B; vm_compute; tauto).
assert (B83 : u E' 83 = u E 83) by (apply B; vm_compute; tauto).
assert (B84 : u E' 84 = u E 84) by (apply B; vm_compute; tauto).
assert (B85 : u E' 85 = u E 85) by (apply B; vm_compute; tauto).
assert (B86 : u E' 86 = u E 86) by (apply B; vm_compute; tauto).
assert (B87 : u E' 87 = u E 87) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).

assert (VS : (u E aS + 16) mod 2 ^ 64 = u E aS + 16) by (apply Z.mod_small; rewrite HaS; clear - M6 RF M7 M8 G17 G18 G22 X6; lia).
assert (VL : (u E aL + 0) mod 2 ^ 64 = u E aL + 0) by (apply Z.mod_small; rewrite HaL; clear - HLr G2; lia).
assert (VE : (u E aE + 0) mod 2 ^ 64 = u E aE + 0) by (apply Z.mod_small; rewrite HaE; clear - RST M6 M7 M8 G17 G18 G22; lia).
assert (VX : (u E aX + 6) mod 2 ^ 64 = u E aX + 6) by (apply Z.mod_small; rewrite HaX; clear - Hx G1; lia).
assert (VD : (u E aD + -6) mod 2 ^ 64 = u E aD + -6) by (apply Z.mod_small; rewrite HaD; clear - Hx Hw G1; lia).
assert (VD2 : (u E aD2 + -12) mod 2 ^ 64 = u E aD2 + -12) by (apply Z.mod_small; rewrite HaD2; clear - Hx Hw G1; lia).
assert (VY : (u E aYp + 12) mod 2 ^ 64 = u E aYp + 12) by (apply Z.mod_small; rewrite HaY; clear - Hx Hw M0 M3 G11 G12 G19; lia).
assert (VU : (u E aUp + 6) mod 2 ^ 64 = u E aUp + 6) by (apply Z.mod_small; rewrite HaU; clear - Hx Hw M1 M4 G13 G14 G20 HW; lia).
assert (VV : (u E aVp + 6) mod 2 ^ 64 = u E aVp + 6) by (apply Z.mod_small; rewrite HaV; clear - Hx Hw M2 M5 G15 G16 G21 HW; lia).
rewrite VS in HS; rewrite VL in HL0; rewrite VE in HE; rewrite VX in HX; rewrite VD in HD; rewrite VD2 in HD2; rewrite VY in HY; rewrite VU in HU; rewrite VV in HV.
unfold HG. rewrite BW, BH, BT, B82, B83, B84, B85, B86, B87, BP, HL0, HE, HS, HX, HD, HD2, HY, HU, HV.
rewrite HaL, HaE, HaS, HaX, HaD, HaD2, HaY, HaU, HaV, D6, Dm.
split; [exact (geo_base E E' B G)|]. clear - HLr Hw Hx BW. lia.
Qed.

Lemma HL_latch : forall E E' L x, HG E L x -> u E aW <= x + 6 ->
  (forall n, In n base_ps -> u E' n = u E n) ->
  u E' aL = (u E aL + 0) mod 2 ^ 64 -> u E' aE = (u E aE + 0) mod 2 ^ 64 -> HL E' L.
Proof.
intros E E' L x HI Hw B HL0 HE.
pose proof HI as (G & HLr & _ & _ & HaL & _ & _ & _ & _ & _ & _ & HaE & _).
assert (BH : u E' aH = u E aH) by (apply B; vm_compute; tauto).
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).
pose proof (u_range E aL). pose proof (u_range E aE).
unfold HL. rewrite BH, BT, BP, HL0, HE, !Z.add_0_r, !Z.mod_small by lia.
split; [exact (geo_base E E' B G)|]. clear - HLr HaL HaE. lia.
Qed.

Lemma kof_in : forall r, In (kof r) [0;1;2;3;4]%nat.
Proof.
intros r. assert (H : (kof r <= 4)%nat) by (unfold kof; lia).
destruct (kof r) as [|[|[|[|[|n]]]]]; cbn; try tauto; lia.
Qed.

(* ---------- the group step ---------- *)
Definition tgts : list bx := gf_st :: map gt_st [0;1;2;3;4]%nat.
Definition gtgt (E : env) : bx := if u E aX + 12 <=? u E aW then gf_st else gt_st (kof (u E aE - (u E aS + 16))).
Lemma gtgt_in : forall E, In (gtgt E) tgts.
Proof.
intros E. unfold gtgt, tgts. destruct (u E aX + 12 <=? u E aW); [left; reflexivity|right; apply in_map, kof_in].
Qed.
Definition gL0 : bx := nth 0 gfLeaves pro_inv.
Definition gL1 : bx := nth 1 gfLeaves pro_inv.
Definition QG (T L : bx) : bx := if Z.eqb (ss_pc (bss L)) GH then T else latch_st.
Definition prepG (T L : bx) : bx := if Z.eqb (ss_pc (bss L)) GH then addQ stepA T L else L.
Definition mvF : list (nat * sv) :=
  [(aL, SOff aL 0); (aE, SOff aE 0); (aS, SOff aS 16); (aX, SOff aX 6); (aD, SOff aD (-6)); (aD2, SOff aD2 (-12));
   (aYp, SOff aYp 12); (aUp, SOff aUp 6); (aVp, SOff aVp 6)].
Definition mvL : list (nat * sv) := [(aL, SOff aL 0); (aE, SOff aE 0)].
Definition contC : acond := mkAC BC_LT (SOff aX 6) (SOff aW 0).
Definition endC : acond := mkAC BC_GE (SOff aX 6) (SOff aW 0).

Section f. Context {fx : FPState}.
Lemma gf_shape : gfLeaves = [gL0; gL1] /\ ss_pc (bss gL0) = GH /\ ss_pc (bss gL1) = LATCH /\
  has_cond gL0 contC = true /\ has_cond gL1 endC = true /\
  nob (ren_of base_ps [] latch_st gL1) = true /\ rchk (ren_of base_ps [] latch_st gL1) mvL = true /\
  bx_fl gf_st = 200%nat /\ sk_lt 200 (skB gf_st) (xbB gf_st) = true.
Proof. vm_compute. repeat split. Qed.
Lemma gf_tgt : forall T, In T tgts ->
  nob (ren_of base_ps [] T gL0) = true /\ rchk (ren_of base_ps [] T gL0) mvF = true /\
  forallb (fun L => bcovers base_ps (ren_of base_ps [] (QG T L) (prepG T L)) (QG T L) (prepG T L) &&
    forallb (fun n => Nat.ltb n 200) base_ps) gfLeaves = true.
Proof. intros T H. unfold tgts in H. cbn [map In] in H. repeat destruct H as [<-|H]; try contradiction; vm_compute; repeat split. Qed.
End f.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.

Definition pres (E : env) (P : bx) (ms ms1 : machine_state) (E' : env) : Prop :=
  msteps segs ms ms1 /\ agree_on base_ps E E' /\ frameS E (skB P) (xbB P) (ms_mem ms) (ms_mem ms1).

Lemma lt_of_cond : forall E1 ms1 L, st_okB segs E1 L ms1 -> has_cond L contC = true ->
  0 <= u E1 aX + 6 < 2 ^ 63 -> 0 <= u E1 aW < 2 ^ 63 -> u E1 aX + 6 < u E1 aW.
Proof.
intros E1 ms1 L HS Hc H1 H2. pose proof (cond_lt _ _ _ (has_cond_ok segs E1 L ms1 _ HS Hc)) as C.
rewrite (sden_soff E1 aX 6 H1), (sden_soff E1 aW 0 ltac:(lia)) in C. lia.
Qed.
Lemma ge_of_cond : forall E1 ms1 L, st_okB segs E1 L ms1 -> has_cond L endC = true ->
  0 <= u E1 aX + 6 < 2 ^ 63 -> 0 <= u E1 aW < 2 ^ 63 -> u E1 aW <= u E1 aX + 6.
Proof.
intros E1 ms1 L HS Hc H1 H2. pose proof (cond_ge _ _ _ (has_cond_ok segs E1 L ms1 _ HS Hc)) as C.
rewrite (sden_soff E1 aX 6 H1), (sden_soff E1 aW 0 ltac:(lia)) in C. lia.
Qed.

(* the continue leaf: the moved group head *)
Lemma gL0_next : forall E E1 ms1 L x T, HG E L x -> In T tgts -> st_okB segs E1 gL0 ms1 -> env_agree 200 E E1 ->
  x + 6 < u E aW /\ HG (renv E1 (ren_of base_ps [] T gL0)) L (x + 6).
Proof.
intros E E1 ms1 L x T HI HT HS1 HA1.
pose proof gf_shape as (_ & _ & _ & Hc & _). destruct (gf_tgt T HT) as (Hn & Hr & _).
assert (AU : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
pose proof HI as (G & _ & Hx & _ & _ & HaX & _). pose proof G as (G1 & _).
assert (Hw : x + 6 < u E aW).
{ pose proof (lt_of_cond E1 ms1 gL0 HS1 Hc) as C. rewrite (AU aX ltac:(vm_compute; lia)), (AU aW ltac:(vm_compute; lia)) in C. lia. }
split; [exact Hw|].
assert (MV : forall n c, In (n, SOff n c) mvF -> (n < 200)%nat ->
  u (renv E1 (ren_of base_ps [] T gL0)) n = (u E n + c) mod 2 ^ 64).
{ intros n c Hin Hn'. rewrite (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr Hin)), den_soff, (AU n Hn'). reflexivity. }
apply (HG_next E _ L x HI Hw).
- intros n Hn'. rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn Hn')). exact (AU n (base_lt n Hn')).
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
- apply MV; [cbn; tauto|vm_compute; lia].
Qed.

(* the seeded conditions and windows of the chosen target hold at the moved head *)
Lemma tgt_Q : forall E E' L x, HG E L x -> HG E' L (x + 6) -> (forall n, In n base_ps -> u E' n = u E n) ->
  conds_ok E' (f_conds (ss_facts (bss (gtgt E)))) /\ lfacts_ok E' (xs_le (bxx (gtgt E))).
Proof.
intros E E' L x HI HI' B.
assert (BW : u E' aW = u E aW) by (apply B; vm_compute; tauto).
pose proof HI as (_ & _ & _ & _ & _ & HaX & _ & _ & _ & _ & _ & HaE & HaS).
pose proof HI' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaE' & HaS').
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).
assert (D6 : (x + 6) / 6 = x / 6 + 1) by (replace (x + 6) with (x + 1 * 6) by ring; rewrite Z.div_add by lia; reflexivity).
unfold gtgt. rewrite HaX. destruct (Z.leb_spec (x + 12) (u E aW)) as [H|H].
- exact (Qgf E' L (x + 6) HI' ltac:(lia)).
- replace (u E aE - (u E aS + 16)) with (u E' aE - u E' aS) by (rewrite HaE', HaS', HaE, HaS, BT, BP, D6; ring).
  exact (Qgt E' L (x + 6) HI' ltac:(lia)).
Qed.

Theorem gf_step : forall E ms L x, HG E L x -> x + 6 <= u E aW -> st_okB segs E gf_st ms ->
  exists ms1 E', pres E gf_st ms ms1 E' /\
    ((x + 6 < u E aW /\ st_okB segs E' (gtgt E) ms1 /\ HG E' L (x + 6)) \/
     (u E aW = x + 6 /\ st_okB segs E' latch_st ms1 /\ HL E' L)).
Proof.
intros E ms L x HI Hle HS.
pose proof gf_shape as (Hlv & P0 & P1 & Hc0 & Hc1 & Hn1 & Hr1 & Hfl & Hsk).
assert (NE : Z.eqb LATCH GH = false) by reflexivity.
pose proof (gtgt_in E) as HT. destruct (gf_tgt _ HT) as (Hn0 & Hr0 & Hcov).
pose proof HI as (G & _ & Hx & _ & _ & HaX & _). pose proof G as (G1 & _).
destruct (seg segs dtbl Htbl gf_st [GH; LATCH; MEMCPY] gfLeaves (QG (gtgt E)) (fun _ => base_ps)
  (fun L => ren_of base_ps [] (QG (gtgt E) L) (prepG (gtgt E) L)) (prepG (gtgt E)) (fun _ E1 => E1) E ms
  (gfE_eq segs) HS Hfl ltac:(rewrite Hfl; exact Hsk)) as (Lf & ms1 & E1 & HL & Hm & HS1 & HA1 & _ & HS3 & Hag & Hf).
- intros Lf E1 ms1 HL HS1 HA1. split; [|apply env_agree_refl']. rewrite Hlv in HL.
  destruct HL as [<-|[<-|[]]]; unfold prepG; [rewrite P0, Z.eqb_refl|rewrite P1, NE; exact HS1].
  destruct (gL0_next E E1 ms1 L x _ HI HT HS1 HA1) as (Hw & HI').
  assert (AU : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
  apply addQ_ok; [exact HS1| | |].
  + pose proof HI as (_ & _ & _ & _ & _ & _ & HaD & _ & HaY & HaU & HaV & HaE & HaS).
    pose proof (HG_ranges E L x HI) as (_ & _ & _ & _ & RP). pose proof G as GG. unfold geo in GG.
    destruct GG as (_ & _ & G3 & _ & G5 & G6 & G7 & _ & _ & _ & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
    pose proof HI as (_ & HLr & _ & Hm & _).
    pose proof (rem_full (u E aW) (u E aST) x ltac:(clear - Hx; lia) ltac:(clear - Hw; lia) Hm G3) as RF.
    pose proof (u_range E 85). pose proof (u_range E 86). pose proof (u_range E 87). pose proof (u_range E aST).
    pose proof (mul_le_h (u E 85) L (u E aH) ltac:(lia) HLr) as M0.
    pose proof (mul_le_h (u E 86) L (u E aH) ltac:(lia) HLr) as M1.
    pose proof (mul_le_h (u E 87) L (u E aH) ltac:(lia) HLr) as M2.
    assert (M3 : 0 <= u E 85 * L) by (apply Z.mul_nonneg_nonneg; lia).
    assert (M4 : 0 <= u E 86 * L) by (apply Z.mul_nonneg_nonneg; lia).
    assert (M5 : 0 <= u E 87 * L) by (apply Z.mul_nonneg_nonneg; lia).
    assert (M6 : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; lia).
    pose proof (hw2_ge (u E aW) ltac:(lia)) as HW.
    unfold stepA. cbn [atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    change (bv_unsigned (ew E1 aX)) with (u E1 aX). change (bv_unsigned (ew E1 aD)) with (u E1 aD).
    change (bv_unsigned (ew E1 aYp)) with (u E1 aYp). change (bv_unsigned (ew E1 aUp)) with (u E1 aUp).
    change (bv_unsigned (ew E1 aVp)) with (u E1 aVp). change (bv_unsigned (ew E1 aS)) with (u E1 aS).
    rewrite !AU by (vm_compute; lia). rewrite HaX, HaD, HaY, HaU, HaV, HaS, Z.pow_0_r, !Z.mod_1_r.
    pose proof (Z.div_pos x 6 ltac:(clear - Hx; lia) ltac:(lia)) as X6.
    assert (M8 : (L + 1) * u E aST = L * u E aST + u E aST) by ring.
    clear - G1 M8 Hw Hx HaD HaY HaU HaV HaS RP RF G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 M0 M1 M2 M3 M4 M5 M6 HW X6.
    repeat split; lia.
  + exact (proj1 (tgt_Q E _ L x HI HI' (fun n Hn' => ltac:(rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn0 Hn'));
      exact (AU n (base_lt n Hn')))))).
  + exact (proj2 (tgt_Q E _ L x HI HI' (fun n Hn' => ltac:(rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn0 Hn'));
      exact (AU n (base_lt n Hn')))))).
- exact Hcov.
- exists ms1, (renv E1 (ren_of base_ps [] (QG (gtgt E) Lf) (prepG (gtgt E) Lf))).
  split; [split; [exact Hm|split; [exact Hag|exact Hf]]|].
  rewrite Hlv in HL. destruct HL as [<-|[<-|[]]].
  + left. unfold QG, prepG in *. rewrite P0, Z.eqb_refl in *. rewrite ren_addQ in *.
    destruct (gL0_next E E1 ms1 L x _ HI HT HS1 HA1) as (Hw & HI'). split; [exact Hw|]. split; [exact HS3|exact HI'].
  + right. unfold QG, prepG in *. rewrite P1 in *. cbn [Z.eqb] in *.
    assert (AU : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
    assert (Hw : u E aW <= x + 6).
    { pose proof (ge_of_cond E1 ms1 gL1 HS1 Hc1) as C. rewrite (AU aX ltac:(vm_compute; lia)), (AU aW ltac:(vm_compute; lia)) in C. lia. }
    split; [lia|]. split; [exact HS3|].
    assert (MV : forall n c, In (n, SOff n c) mvL -> (n < 200)%nat ->
      u (renv E1 (ren_of base_ps [] latch_st gL1)) n = (u E n + c) mod 2 ^ 64).
    { intros n c Hin Hn'. rewrite (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr1 Hin)), den_soff, (AU n Hn'). reflexivity. }
    apply (HL_latch E _ L x HI Hw).
    * intros n Hn'. rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn1 Hn')). exact (AU n (base_lt n Hn')).
    * apply MV; [cbn; tauto|vm_compute; lia].
    * apply MV; [cbn; tauto|vm_compute; lia].
Qed.
End s.

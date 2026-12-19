(* SCRATCH (runs/zero12v-body, job zero12v-body link 4 / B142; rule 9).  ZERO12V: one memcpy call of the tail group
   (run to the MEMCPY leaf, ZMemcpySite.mc_site, cover through memret), and the value of the chroma copy length term
   (2 * floor((w + 1 - x) / 2), computed by the binary with addw/srliw/and -2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YI04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZMemcpySite ZFrame.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the chroma length term ---------- *)
Definition aT : sv := SAlu ALU_ADD (SOff aW 1) (SMd M_MUL (SOff aX 0) (SLit (-1))).
Definition Tsv : sv := SAlu ALU_AND (SAluw ALU_ADD aT (SAluw ALU_SRL aT (SLit 31))) (SLit (-2)).

Lemma land_m2 : forall D, 0 <= D < 2 ^ 64 -> Z.land D (2 ^ 64 - 2) = 2 * (D / 2).
Proof.
intros D HD. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
replace (2 ^ 64 - 2) with (2 * Z.ones 63) by (rewrite Z.ones_equiv; reflexivity).
destruct (Z.eq_dec n 0) as [->|Hn0].
- rewrite !Z.testbit_even_0. apply andb_false_r.
- replace n with (Z.succ (n - 1)) by lia. rewrite !Z.testbit_even_succ by lia.
  replace (D / 2) with (Z.shiftr D 1) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite Z.shiftr_spec by lia. replace (n - 1 + 1) with (Z.succ (n - 1)) by lia.
  rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec (n - 1) 63) as [H|H]; [rewrite andb_true_r; reflexivity|].
  rewrite andb_false_r. destruct (Z.eq_dec D 0) as [->|HD0]; [rewrite Z.testbit_0_l; reflexivity|].
  symmetry. apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; [lia|]. apply (Z.lt_le_trans _ (2 ^ 64)); [lia|apply Z.pow_le_mono_r; lia].
Qed.

Lemma zden_aT : forall E, 0 <= u E aX < u E aW -> u E aW <= 2 ^ 21 -> zden E aT = u E aW + 1 - u E aX.
Proof.
intros E H1 H2. pose proof (u_range E aW). pose proof (u_range E aX). cbn [zden aT].
unfold zalu64, zmd64, zalu_raw, zmd_raw. unfold zcanon, M64.
rewrite (Z.mod_small (u E aW + 1)) by lia. rewrite (Z.mod_small (u E aX + 0)) by lia.
rewrite !(Z.mod_small (u E aW + 1)) by lia. rewrite Z.add_0_r.
change ((-1) mod 2 ^ 64) with (2 ^ 64 - 1). rewrite !Zmod_mod.
rewrite Zplus_mod_idemp_r. rewrite (Z.mod_small (u E aX)) by lia. rewrite (Z.mod_small (2 ^ 64 - 1)) by lia.
replace (u E aW + 1 + u E aX * (2 ^ 64 - 1)) with (u E aW + 1 - u E aX + u E aX * 2 ^ 64) by ring.
rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Lemma zden_T : forall E, 0 <= u E aX < u E aW -> u E aW <= 2 ^ 21 -> zden E Tsv = 2 * ((u E aW + 1 - u E aX) / 2).
Proof.
intros E H1 H2. unfold Tsv. cbn [zden]. rewrite zden_aT by assumption.
set (D := u E aW + 1 - u E aX). assert (HD : 2 <= D <= 2 ^ 21 + 1) by (unfold D; lia).
unfold zalu32, zalu64, zalu_raw. unfold zu32, zcanon, M32, M64.
change (Z.land ((31 mod 2 ^ 64) mod 2 ^ 32) 31) with 31. change ((-2 mod 2 ^ 64) mod 2 ^ 64) with (2 ^ 64 - 2).
rewrite (Z.mod_small D (2 ^ 32)) by lia.
rewrite Z.shiftr_div_pow2 by lia. rewrite (Z.div_small D (2 ^ 31)) by lia.
change (bv_swrap 32 0) with 0. change (0 mod 2 ^ 64) with 0. change (0 mod 2 ^ 32) with 0. rewrite Z.add_0_r.
try rewrite (Z.mod_small D (2 ^ 32)) by lia.
rewrite swrap32_small by lia. rewrite !(Z.mod_small D (2 ^ 64)) by lia.
rewrite land_m2 by lia. apply Z.mod_small. pose proof (Z.div_pos D 2). pose proof (Z.mul_div_le D 2). lia.
Qed.

(* ---------- concrete facts of a memcpy leaf ---------- *)
Definition cleaf (L : bx) (ra : Z) (v10 v11 v12 : sv) (xi : nat) (lo hi : lin) : bool :=
  (ss_pc (bss L) =? MEMCPY) && match ss_resv (bss L) with None => true | Some _ => false end &&
  sv_eqb (sr_get (ss_regs (bss L)) 1%bv) (SLit ra) && sv_eqb (sr_get (ss_regs (bss L)) 10%bv) v10 &&
  sv_eqb (sr_get (ss_regs (bss L)) 11%bv) v11 && sv_eqb (sr_get (ss_regs (bss L)) 12%bv) v12 &&
  ss_atoms_ltF 410 (bss L) && mem_atoms_lt 410 (ss_mem (bss L)) && b_atoms_lt 410 L &&
  forallb (fun y => match xr_zs y with [] => true | _ => false end) (xs_rs (bxx L)) &&
  match nth_error (xs_rs (bxx L)) xi with Some x => lin_eqb (xr_lo x) lo && lin_eqb (xr_hi x) hi | None => false end &&
  match nth_error (ss_mem (bss L)) 0 with
  | Some r => obase_eqb (r_base r) (Some (rA 2)) && (r_lo r =? 0) && (176 <=? r_hi r) | None => false end.

Lemma cleaf_sound : forall L ra v10 v11 v12 xi lo hi, cleaf L ra v10 v11 v12 xi lo hi = true ->
  ss_pc (bss L) = MEMCPY /\ ss_resv (bss L) = None /\ sr_get (ss_regs (bss L)) 1%bv = SLit ra /\
  sr_get (ss_regs (bss L)) 10%bv = v10 /\ sr_get (ss_regs (bss L)) 11%bv = v11 /\ sr_get (ss_regs (bss L)) 12%bv = v12 /\
  ss_atoms_ltF 410 (bss L) = true /\ mem_atoms_lt 410 (ss_mem (bss L)) = true /\ b_atoms_lt 410 L = true /\
  Forall (fun y => xr_zs y = []) (xs_rs (bxx L)) /\
  (exists x, In x (xs_rs (bxx L)) /\ xr_lo x = lo /\ xr_hi x = hi) /\
  (exists r, In r (ss_mem (bss L)) /\ r_base r = Some (rA 2) /\ r_lo r = 0 /\ 176 <= r_hi r).
Proof.
intros L ra v10 v11 v12 xi lo hi H. unfold cleaf in H. repeat rewrite andb_true_iff in H.
destruct H as (((((((((((H1 & H2) & H3) & H4) & H5) & H6) & H7) & H8) & H9) & H10) & H11) & H12).
apply Z.eqb_eq in H1. apply sv_eqb_eq in H3, H4, H5, H6.
split; [exact H1|]. split; [destruct (ss_resv (bss L)); [discriminate|reflexivity]|].
do 7 (split; [assumption|]). split.
{ rewrite Forall_forall. rewrite forallb_forall in H10. intros y Hy. pose proof (H10 y Hy) as Hz.
  destruct (xr_zs y); [reflexivity|discriminate]. }
split.
{ destruct (nth_error (xs_rs (bxx L)) xi) as [x|] eqn:Hx; [|discriminate]. apply andb_prop in H11 as [A B].
  exists x. split; [exact (nth_error_In _ _ Hx)|]. split; [exact (lin_eqb_eq _ _ A)|exact (lin_eqb_eq _ _ B)]. }
destruct (nth_error (ss_mem (bss L)) 0) as [r|] eqn:Hr; [|discriminate]. repeat rewrite andb_true_iff in H12.
destruct H12 as ((A & B) & C). exists r. split; [exact (nth_error_In _ _ Hr)|].
destruct (r_base r) as [b|]; [|discriminate]. cbn in A. apply Nat.eqb_eq in A. subst b.
apply Z.eqb_eq in B. apply Z.leb_le in C. split; [reflexivity|]. split; [exact B|exact C].
Qed.

Lemma den_soffZ : forall E n c, 0 <= u E n + c < 2 ^ 64 -> sv_denot E (SOff n c) = Z_to_bv 64 (u E n + c).
Proof.
intros E n c H. apply bv_eq. rewrite den_soff, unsigned_lit_small by exact H. apply Z.mod_small. exact H.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis MC : mc_spec segs MEMCPY.

Lemma memret_mcret : forall ra k L, memret ra k L = mcret ra k L. Proof. reflexivity. Qed.

(* one copy: run P to its single MEMCPY leaf, call memcpy, cover through memret ra 410 into Q *)
Theorem copy_step : forall P stops L0 Q ra v10 v11 v12 xi lo hi d s n E ms,
  exploreB segs dtbl 200 stops 4 P = Some [L0] -> bx_fl P = 200%nat -> sk_lt 200 (skB P) (xbB P) = true ->
  st_okB segs E P ms -> cleaf L0 ra v10 v11 v12 xi lo hi = true -> v_jalr (Z_to_bv 64 ra) 0 = Z_to_bv 64 ra ->
  cov (memret ra 410) Q L0 = true ->
  (forall E1 ms1, st_okB segs E1 L0 ms1 -> env_agree 200 E E1 ->
     sv_denot E1 v10 = Z_to_bv 64 d /\ sv_denot E1 v11 = Z_to_bv 64 s /\ sv_denot E1 v12 = Z_to_bv 64 n /\
     lden E1 lo <= d /\ d + n <= lden E1 hi /\ u E1 (rA 2) + 0 <= s /\ s + n <= u E1 (rA 2) + 176) ->
  0 <= n -> d < 2 ^ 64 -> s < 2 ^ 64 ->
  (forall i, 0 <= i < n -> ms_mem ms (Z_to_bv 64 (s + i)) <> None) ->
  exists ms1 ms2 Eb bs, msteps segs ms ms2 /\ env_agree 200 E Eb /\
     st_okB segs (renv Eb (ren_of base_ps [] Q (memret ra 410 L0))) Q ms2 /\
     agree_on base_ps E (renv Eb (ren_of base_ps [] Q (memret ra 410 L0))) /\
     frameS E (skB P) (xbB P) (ms_mem ms) (ms_mem ms1) /\ Z.of_nat (length bs) = n /\
     ms_mem ms2 = wbytes (ms_mem ms1) (Z_to_bv 64 d) bs.
Proof.
intros P stops L0 Q ra v10 v11 v12 xi lo hi d s n E ms Hx Hfl Hsk HS Hc Hjr Hcov Hval Hn Hd Hs Hp.
destruct (exploreB_frame segs dtbl Htbl _ _ _ P _ E ms Hx HS ltac:(rewrite Hfl; exact Hsk))
  as (L & ms1 & E1 & HL & Hm & HS1 & HA1 & _ & _ & _ & Hf).
rewrite Hfl in HA1. destruct HL as [<-|[]].
destruct (cleaf_sound _ _ _ _ _ _ _ _ Hc) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & (x & Hxin & Hxlo & Hxhi) &
  (r & Hrin & Hrb & Hrlo & Hrhi)).
destruct (Hval E1 ms1 HS1 HA1) as (V10 & V11 & V12 & X1 & X2 & S1 & S2).
pose proof HS1 as ((HF1 & _) & _). pose proof HF1 as (_ & _ & _ & _ & _ & _ & HR1 & _).
assert (Hgrow := YI04.msteps_mem_grows segs ms ms1 Hm).
assert (R10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 d) by (rewrite (HR1 10%bv); unfold bss in C4; rewrite C4; exact V10).
assert (R11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 s) by (rewrite (HR1 11%bv); unfold bss in C5; rewrite C5; exact V11).
assert (R12 : getr (ms_regs ms1) 12%bv = Z_to_bv 64 n) by (rewrite (HR1 12%bv); unfold bss in C6; rewrite C6; exact V12).
assert (Hb : base_val E1 (r_base r) = u E1 (rA 2)) by (rewrite Hrb; reflexivity).
destruct (mc_site segs MEMCPY MC E1 L0 ms1 410 ra x r d s n HS1 C1 C2 C3 Hjr C7 C8 C9
  R10 R11 R12
  Hn Hxin C10 ltac:(rewrite Hxlo; exact X1) ltac:(rewrite Hxhi; exact X2) Hd Hrin
  ltac:(rewrite Hb, Hrlo; lia) ltac:(rewrite Hb; lia) Hs ltac:(intros i Hi; apply Hgrow; apply Hp; exact Hi))
  as (ms2 & regs' & bs & Hm2 & Hlen & Hmem & HA2 & HS2).
rewrite <- memret_mcret in HS2.
destruct (bcovers_sound segs _ _ _ _ _ ms2 Hcov HS2) as (HS3 & Hpar & _).
exists ms1, ms2, (mcE E1 410 regs'), bs.
split; [exact (msteps_trans segs _ _ _ Hm Hm2)|].
assert (HAb : env_agree 200 E (mcE E1 410 regs')) by exact (env_agree_trans_le _ _ _ _ _ HA1 HA2 ltac:(lia)).
split; [exact HAb|]. split; [exact HS3|]. split; [|split; [exact Hf|split; [exact Hlen|exact Hmem]]].
intros p Hp'. rewrite (Hpar p Hp'). destruct HAb as [HAb _]. apply HAb.
assert (H : forallb (fun n => Nat.ltb n 200) base_ps = true) by (vm_compute; reflexivity).
apply Nat.ltb_lt. exact (In_forallb _ _ _ H Hp').
Qed.
End s.

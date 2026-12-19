(* SCRATCH (runs/zero12v-body, job zero12v-body link 4 / B142; rule 9).  ZERO12V loop nest: inner induction on the
   groups of a row (w - x: ZStep.gf_step, ZTail.tail_step) to the latch, outer induction on the rows (h - L:
   ZLatch.latch_step) to the got state, carrying geo2, the frame frE and the presence of the stack temporaries.
   Shape of V210X VLoop (got_res, got_res_back), restated for two nested inductions. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YI04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZStep ZRow ZLatch ZMemcpySite ZFrame ZCopy ZTail.
Import ListNotations.
Open Scope Z_scope.

(* the group-head state chosen from the head environment *)
Definition gst (E : env) : bx := if u E aX + 6 <=? u E aW then gf_st else gt_st (kof (u E aE - u E aS)).
Definition stk_pres (E : env) (ms : machine_state) : Prop :=
  forall i, 40 <= i < 72 -> ms_mem ms (Z_to_bv 64 (u E (rA 2) + i)) <> None.

Lemma gtgt_gst : forall E E' L x, HG E L x -> HG E' L (x + 6) -> (forall n, In n base_ps -> u E' n = u E n) -> gtgt E = gst E'.
Proof.
intros E E' L x HI HI' B. unfold gtgt, gst.
pose proof HI as (_ & _ & _ & _ & _ & HaX & _ & _ & _ & _ & _ & HaE & HaS).
pose proof HI' as (_ & _ & _ & _ & _ & HaX' & _ & _ & _ & _ & _ & HaE' & HaS').
rewrite (B aW), (B PKT), (B aST) in * by (vm_compute; tauto). rewrite HaX, HaX'.
assert (D6 : (x + 6) / 6 = x / 6 + 1) by (replace (x + 6) with (x + 1 * 6) by ring; rewrite Z.div_add by lia; reflexivity).
replace (u E' aE - u E' aS) with (u E aE - (u E aS + 16)) by (rewrite HaE', HaS', HaE, HaS, D6; ring).
replace (x + 6 + 6) with (x + 12) by ring. reflexivity.
Qed.
Lemma rtgt_gst : forall E E' L, HL E L -> HG E' (L + 1) 0 -> (forall n, In n base_ps -> u E' n = u E n) -> rtgt E = gst E'.
Proof.
intros E E' L HI HI' B. unfold rtgt, gst.
pose proof HI' as (_ & _ & _ & _ & _ & HaX' & _ & _ & _ & _ & _ & HaE' & HaS').
rewrite (B aW) by (vm_compute; tauto). rewrite HaX'.
replace (u E' aE - u E' aS) with (u E aST) by (rewrite HaE', HaS', (B aST), (B PKT) by (vm_compute; tauto);
  change (0 / 6) with 0; ring).
reflexivity.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis MC : mc_spec segs MEMCPY.

Lemma pres_move : forall E E' ms ms', agree_on base_ps E E' -> msteps segs ms ms' -> stk_pres E ms -> stk_pres E' ms'.
Proof.
intros E E' ms ms' HA Hm H i Hi. rewrite (base_u _ _ HA (rA 2)) by (vm_compute; tauto).
exact (YI04.msteps_mem_grows segs ms ms' Hm _ (H i Hi)).
Qed.
Lemma frE_move : forall E E' m m', agree_on base_ps E E' -> frE E' m m' -> frE E m m'.
Proof.
intros E E' m m' HA H. pose proof frchk_ok as (_ & H19 & H2 & Hpl).
exact (frE_agree base_ps E' E _ _ (agree_sym _ _ _ HA) Hpl H19 H2 H).
Qed.
Lemma pres_frE : forall E P ms ms1 E', st_okB segs E P ms -> fr_chk P = true -> pres segs E P ms ms1 E' ->
  msteps segs ms ms1 /\ agree_on base_ps E E' /\ frE E (ms_mem ms) (ms_mem ms1).
Proof.
intros E P ms ms1 E' HS Hc (Hm & HA & Hf). split; [exact Hm|]. split; [exact HA|].
exact (frame_bound segs E P ms _ _ HS Hc Hf).
Qed.
Lemma frc : forall P, In P [gf_st; gt_st 0; gt_st 1; gt_st 2; gt_st 3; gt_st 4; yret_st; uret_st; latch_st] -> fr_chk P = true.
Proof. intros P H. pose proof frchk_ok as (FC & _). rewrite forallb_forall in FC. exact (FC P H). Qed.

Definition row_res (E : env) (ms : machine_state) (L : Z) : Prop :=
  exists ms' E', msteps segs ms ms' /\ agree_on base_ps E E' /\ frE E (ms_mem ms) (ms_mem ms') /\
    st_okB segs E' latch_st ms' /\ HL E' L /\ stk_pres E' ms'.

Theorem row : forall m E ms L x, Z.to_nat (u E aW - x) = m -> HG E L x -> st_okB segs E (gst E) ms -> stk_pres E ms ->
  row_res E ms L.
Proof.
induction m as [m IH] using lt_wf_ind. intros E ms L x Hm HI HS HP.
pose proof HI as (G & _ & Hx & _ & _ & HaX & _).
unfold gst in HS. rewrite HaX in HS. destruct (Z.leb_spec (x + 6) (u E aW)) as [Hle|Hgt].
- destruct (gf_step segs Htbl E ms L x HI Hle HS) as (ms1 & E1 & Hpr & [(Hlt & HS1 & HI1)|(Heq & HS1 & HL1)]);
  destruct (pres_frE E gf_st ms ms1 E1 HS (frc gf_st (or_introl eq_refl)) Hpr) as (Hm1 & HA1 & Hf1);
  pose proof (pres_move E E1 ms ms1 HA1 Hm1 HP) as HP1.
  + assert (B : forall n, In n base_ps -> u E1 n = u E n) by exact (base_u _ _ HA1).
    rewrite (gtgt_gst E E1 L x HI HI1 B) in HS1.
    assert (Hlt' : (Z.to_nat (u E1 aW - (x + 6)) < m)%nat) by (rewrite (B aW) by (vm_compute; tauto); clear - Hm Hlt Hx; lia).
    destruct (IH _ Hlt' E1 ms1 L (x + 6) eq_refl HI1 HS1 HP1) as (ms2 & E2 & Hm2 & HA2 & Hf2 & HS2 & HL2 & HP2).
    exists ms2, E2. split; [exact (msteps_trans segs _ _ _ Hm1 Hm2)|]. split; [exact (agree_trans _ _ _ _ HA1 HA2)|].
    split; [exact (frE_trans _ _ _ _ Hf1 (frE_move E E1 _ _ HA1 Hf2))|]. split; [exact HS2|]. split; [exact HL2|exact HP2].
  + exists ms1, E1. split; [exact Hm1|]. split; [exact HA1|]. split; [exact Hf1|]. split; [exact HS1|]. split; [exact HL1|exact HP1].
- destruct (tail_step segs Htbl MC E ms L x HI Hgt HS HP) as (ms1 & E1 & Hm1 & HA1 & Hf1 & HS1 & HL1).
  exists ms1, E1. split; [exact Hm1|]. split; [exact HA1|]. split; [exact Hf1|]. split; [exact HS1|]. split; [exact HL1|].
  exact (pres_move E E1 ms ms1 HA1 Hm1 HP).
Qed.

Definition got_res (E : env) (ms : machine_state) : Prop :=
  exists ms' E', msteps segs ms ms' /\ agree_on base_ps E E' /\ frE E (ms_mem ms) (ms_mem ms') /\
    st_okB segs E' got_inv ms' /\ geo E'.

Theorem rows : forall m E ms L, Z.to_nat (u E aH - L) = m -> HL E L -> geo2 E -> st_okB segs E latch_st ms -> stk_pres E ms ->
  got_res E ms.
Proof.
induction m as [m IH] using lt_wf_ind. intros E ms L Hm HI G2 HS HP.
destruct (latch_step segs Htbl E ms L HI G2 HS) as (ms1 & E1 & Hpr & [(Hlt & HS1 & HI1)|(Heq & HS1 & G1)]);
destruct (pres_frE E latch_st ms ms1 E1 HS (frc latch_st ltac:(do 8 right; left; reflexivity)) Hpr) as (Hm1 & HA1 & Hf1);
pose proof (pres_move E E1 ms ms1 HA1 Hm1 HP) as HP1.
- assert (B : forall n, In n base_ps -> u E1 n = u E n) by exact (base_u _ _ HA1).
  rewrite (rtgt_gst E E1 L HI HI1 B) in HS1.
  destruct (row _ E1 ms1 (L + 1) 0 eq_refl HI1 HS1 HP1) as (ms2 & E2 & Hm2 & HA2 & Hf2 & HS2 & HL2 & HP2).
  assert (B2 : forall n, In n base_ps -> u E2 n = u E n) by (intros n Hn; rewrite (base_u _ _ HA2 n Hn); exact (B n Hn)).
  assert (Hlt' : (Z.to_nat (u E2 aH - (L + 1)) < m)%nat) by (rewrite (B2 aH) by (vm_compute; tauto); clear - Hm Hlt; lia).
  destruct (IH _ Hlt' E2 ms2 (L + 1) eq_refl HL2 (geo2_base E E2 B2 G2) HS2 HP2) as (ms3 & E3 & Hm3 & HA3 & Hf3 & HS3 & G3).
  exists ms3, E3. split; [exact (msteps_trans segs _ _ _ (msteps_trans segs _ _ _ Hm1 Hm2) Hm3)|].
  split; [exact (agree_trans _ _ _ _ (agree_trans _ _ _ _ HA1 HA2) HA3)|].
  split; [|split; [exact HS3|exact G3]].
  exact (frE_trans _ _ _ _ (frE_trans _ _ _ _ Hf1 (frE_move E E1 _ _ HA1 Hf2))
    (frE_move E E2 _ _ (agree_trans _ _ _ _ HA1 HA2) Hf3)).
- exists ms1, E1. split; [exact Hm1|]. split; [exact HA1|]. split; [exact Hf1|]. split; [exact HS1|exact G1].
Qed.
(* the whole loop nest from the head of row L (group 0) *)
Theorem loop_all : forall E ms L, HG E L 0 -> geo2 E -> st_okB segs E (gst E) ms -> stk_pres E ms -> got_res E ms.
Proof.
intros E ms L HI G2 HS HP.
destruct (row _ E ms L 0 eq_refl HI HS HP) as (ms1 & E1 & Hm1 & HA1 & Hf1 & HS1 & HL1 & HP1).
assert (B : forall n, In n base_ps -> u E1 n = u E n) by exact (base_u _ _ HA1).
destruct (rows _ E1 ms1 L eq_refl HL1 (geo2_base E E1 B G2) HS1 HP1) as (ms2 & E2 & Hm2 & HA2 & Hf2 & HS2 & G3).
exists ms2, E2. split; [exact (msteps_trans segs _ _ _ Hm1 Hm2)|]. split; [exact (agree_trans _ _ _ _ HA1 HA2)|].
split; [exact (frE_trans _ _ _ _ Hf1 (frE_move E E1 _ _ HA1 Hf2))|]. split; [exact HS2|exact G3].
Qed.
End s.

(* SCRATCH (runs/zero12v-body, job zero12v-body link 4 / B142; rule 9).  ZERO12V: the tail group GT_k through the three
   memcpy calls (Y from sp+56, U from sp+48, V from sp+40) to the row latch, with the latch invariant HL and the frame
   frE (writes only in the planes, the got word and the stack temporaries). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YI04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZStep ZMemcpySite ZFrame ZCopy.
Import ListNotations.
Open Scope Z_scope.

Definition mvY : list (nat * sv) := [(aX, SOff aX 0); (aUp, SOff aUp 0); (aVp, SOff aVp 0); (aL, SOff aL 0); (aE, SOff aE 0)].
Definition mvU : list (nat * sv) := (aN, Tsv) :: mvY.
Definition mvV : list (nat * sv) := [(aL, SOff aL 0); (aE, SOff aE 0)].
Definition v12U : sv := SAlu ALU_ADD Tsv (SLit 0).
Definition cdone (Lf : bx) (ra : Z) (Q : bx) (mv : list (nat * sv)) : bool :=
  cov (memret ra 410) Q Lf && nob (ren_of base_ps [] Q (memret ra 410 Lf)) && rchk (ren_of base_ps [] Q (memret ra 410 Lf)) mv.
Lemma cdone_sound : forall Lf ra Q mv, cdone Lf ra Q mv = true ->
  cov (memret ra 410) Q Lf = true /\ nob (ren_of base_ps [] Q (memret ra 410 Lf)) = true /\
  rchk (ren_of base_ps [] Q (memret ra 410 Lf)) mv = true.
Proof. intros Lf ra Q mv H. unfold cdone in H. repeat rewrite andb_true_iff in H. tauto. Qed.

Section f. Context {fx : FPState}.
Lemma gt_leaf : forall segs k, In k [0;1;2;3;4]%nat -> exists L0,
  exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st k) = Some [L0] /\
  cleaf L0 YRET (SOff aYp 0) (SOff (rA 2) 56) (SOff aD2 0) 0 ([AY], 0) ([YEND], 0) = true /\
  cdone L0 YRET yret_st mvY = true /\ bx_fl (gt_st k) = 200%nat /\ sk_lt 200 (skB (gt_st k)) (xbB (gt_st k)) = true /\
  has_af (gt_st k) (rA 2) SPF = true.
Proof.
intros segs k H. repeat destruct H as [<-|H]; try contradiction.
- exists (nth 0 gt0Leaves pro_inv). rewrite (gt0E_eq segs). vm_compute. repeat split.
- exists (nth 0 gt1Leaves pro_inv). rewrite (gt1E_eq segs). vm_compute. repeat split.
- exists (nth 0 gt2Leaves pro_inv). rewrite (gt2E_eq segs). vm_compute. repeat split.
- exists (nth 0 gt3Leaves pro_inv). rewrite (gt3E_eq segs). vm_compute. repeat split.
- exists (nth 0 gt4Leaves pro_inv). rewrite (gt4E_eq segs). vm_compute. repeat split.
Qed.
Lemma y_leaf : forall segs, exists L0,
  exploreB segs dtbl 200 [MEMCPY] 4 yret_st = Some [L0] /\
  cleaf L0 URET (SOff aUp 0) (SOff (rA 2) 48) v12U 1 ([AU], 0) ([UEND], 0) = true /\
  cdone L0 URET uret_st mvU = true /\ bx_fl yret_st = 200%nat /\ sk_lt 200 (skB yret_st) (xbB yret_st) = true /\
  has_af yret_st (rA 2) SPF = true.
Proof. intros segs. exists (nth 0 yretLeaves pro_inv). rewrite (yretE_eq segs). vm_compute. repeat split. Qed.
Lemma u_leaf : forall segs, exists L0,
  exploreB segs dtbl 200 [MEMCPY] 4 uret_st = Some [L0] /\
  cleaf L0 LATCH (SOff aVp 0) (SOff (rA 2) 40) (SOff aN 0) 2 ([AV], 0) ([VEND], 0) = true /\
  cdone L0 LATCH latch_st mvV = true /\ bx_fl uret_st = 200%nat /\ sk_lt 200 (skB uret_st) (xbB uret_st) = true.
Proof. intros segs. exists (nth 0 uretLeaves pro_inv). rewrite (uretE_eq segs). vm_compute. repeat split. Qed.
Lemma jalr_ok : v_jalr (Z_to_bv 64 YRET) 0 = Z_to_bv 64 YRET /\ v_jalr (Z_to_bv 64 URET) 0 = Z_to_bv 64 URET /\
  v_jalr (Z_to_bv 64 LATCH) 0 = Z_to_bv 64 LATCH.
Proof. vm_compute. repeat split. Qed.
End f.

Lemma lden1 : forall E n c, lden E ([n], c) = u E n + c.
Proof. intros E n c. unfold lden. cbn [fst snd asum]. unfold uat. change (bv_unsigned (ew E n)) with (u E n). ring. Qed.
Lemma agree_sym : forall l E E', agree_on l E E' -> agree_on l E' E.
Proof. intros l E E' H n Hn. symmetry. exact (H n Hn). Qed.
Lemma base_u : forall E E', agree_on base_ps E E' -> forall n, In n base_ps -> u E' n = u E n.
Proof. intros E E' H n Hn. exact (agree_u _ _ _ _ H Hn). Qed.
Lemma mv_same : forall E Eb r l n, rchk r l = true -> In (n, SOff n 0) l -> env_agree 200 E Eb -> (n < 200)%nat ->
  u (renv Eb r) n = u E n.
Proof.
intros E Eb r l n Hr Hin HA Hn. rewrite (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr Hin)), den_soff, (env_agree_u _ _ _ _ HA Hn).
rewrite Z.add_0_r. apply Z.mod_small. apply u_range.
Qed.
Lemma wb_frE : forall E m d bs lo hi, In (lo, hi) [(u E AY, u E YEND); (u E AU, u E UEND); (u E AV, u E VEND)] ->
  lo <= d -> d + Z.of_nat (length bs) <= hi -> 0 <= d -> hi <= 2 ^ 64 -> frE E m (wbytes m (Z_to_bv 64 d) bs).
Proof.
intros E m d bs lo hi Hin H1 H2 H3 H4 a Ha Ny Nu Nv _ _. apply wb_raw_out; try lia.
cbn in Hin. destruct Hin as [Hp|[Hp|[Hp|[]]]]; injection Hp as <- <-; lia.
Qed.

Definition stkP (E : env) (ms : machine_state) : Prop :=
  forall i, 40 <= i < 72 -> ms_mem ms (Z_to_bv 64 (u E (rA 2) + i)) <> None.
Definition nCv (E : env) (x : Z) : Z := 2 * ((u E aW + 1 - x) / 2).

Ltac tprep E L x HI Hw :=
  pose proof HI as (G & HLr & Hx & Hm & HaL & HaX & HaD & HaD2 & HaY & HaU & HaV & HaE & HaS);
  pose proof G as GG; unfold geo in GG;
  destruct GG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22);
  pose proof (mul_le_h (u E 85) L (u E aH) ltac:(pose proof (u_range E 85); lia) HLr) as M0;
  pose proof (mul_le_h (u E 86) L (u E aH) ltac:(pose proof (u_range E 86); lia) HLr) as M1;
  pose proof (mul_le_h (u E 87) L (u E aH) ltac:(pose proof (u_range E 87); lia) HLr) as M2;
  assert (M3 : 0 <= u E 85 * L) by (apply Z.mul_nonneg_nonneg; [pose proof (u_range E 85)|]; lia);
  assert (M4 : 0 <= u E 86 * L) by (apply Z.mul_nonneg_nonneg; [pose proof (u_range E 86)|]; lia);
  assert (M5 : 0 <= u E 87 * L) by (apply Z.mul_nonneg_nonneg; [pose proof (u_range E 87)|]; lia).

Lemma nC_facts : forall w x, 0 <= x < w -> w < x + 6 -> x mod 6 = 0 ->
  x + 2 * ((w + 1 - x) / 2) = hw2 w /\ 2 <= 2 * ((w + 1 - x) / 2) <= 6.
Proof.
intros w x Hx Hw Hm. unfold hw2. pose proof (Z.div_mod x 6 ltac:(lia)) as Hq. rewrite Hm, Z.add_0_r in Hq.
replace (w + 1 - x) with (w + 1 + (- 3 * (x / 6)) * 2) by lia. rewrite Z.div_add by lia.
pose proof (Z.div_pos (w + 1) 2 ltac:(lia) ltac:(lia)). pose proof (Z.mul_div_le (w + 1) 2 ltac:(lia)).
pose proof (Z.mod_pos_bound (w + 1) 2 ltac:(lia)). pose proof (Z.div_mod (w + 1) 2 ltac:(lia)).
clear - Hq Hx Hw H H0 H1 H2. split; lia.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis MC : mc_spec segs MEMCPY.

Lemma frE_of_run : forall E Ei P ms m1, agree_on base_ps E Ei -> st_okB segs Ei P ms -> fr_chk P = true ->
  frameS Ei (skB P) (xbB P) (ms_mem ms) m1 -> frE E (ms_mem ms) m1.
Proof.
intros E Ei P ms m1 HA HS Hc Hf. pose proof frchk_ok as (_ & H19 & H2 & Hpl).
exact (frE_agree base_ps Ei E _ _ (agree_sym _ _ _ HA) Hpl H19 H2 (frame_bound segs Ei P ms _ _ HS Hc Hf)).
Qed.

Lemma tail_Y : forall E ms L x, HG E L x -> u E aW < x + 6 ->
  st_okB segs E (gt_st (kof (u E aE - u E aS))) ms -> stkP E ms ->
  exists ms2 E2, msteps segs ms ms2 /\ agree_on base_ps E E2 /\ (forall n, In (n, SOff n 0) mvY -> u E2 n = u E n) /\
    st_okB segs E2 yret_st ms2 /\ frE E (ms_mem ms) (ms_mem ms2).
Proof.
intros E ms L x HI Hw HS Hp. tprep E L x HI Hw.
destruct (gt_leaf segs _ (kof_in (u E aE - u E aS))) as (L0 & Hx0 & Hc0 & Hd0 & Hfl0 & Hsk0 & Hsp0).
destruct (cdone_sound _ _ _ _ Hd0) as (Hcov0 & Hn0 & Hr0).
pose proof (has_af_range segs E _ ms _ _ _ _ HS Hsp0) as SP. unfold SPF in SP. cbn [af_lo af_hi] in SP.
pose proof jalr_ok as (J1 & _ & _).
destruct (copy_step segs Htbl MC _ _ L0 yret_st YRET _ _ _ 0 _ _ (u E aYp) (u E (rA 2) + 56) (2 * (u E aW - x)) E ms
  Hx0 Hfl0 Hsk0 HS Hc0 J1 Hcov0) as (ms1 & ms2 & Eb & bs & Hm2 & HAb & HS2 & Hag2 & Hf1 & Hl2 & Hmem2).
{ intros E1 ms1 _ HA1. assert (Ag : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
  rewrite !lden1, !Ag by (vm_compute; lia). pose proof (u_range E aYp). pose proof (u_range E aD2).
  rewrite !den_soffZ; rewrite ?Ag by (vm_compute; lia); try lia. rewrite !Z.add_0_r, HaD2.
  repeat split; try lia. }
{ lia. } { pose proof (u_range E aYp). lia. } { lia. }
{ intros i Hi. replace (u E (rA 2) + 56 + i) with (u E (rA 2) + (56 + i)) by ring. apply Hp. lia. }
exists ms2, (renv Eb (ren_of base_ps [] yret_st (memret YRET 410 L0))).
split; [exact Hm2|]. split; [exact Hag2|]. split.
{ intros n Hin. apply (mv_same E Eb _ mvY n Hr0 Hin HAb). cbn in Hin. repeat destruct Hin as [Hin|Hin]; try contradiction;
  injection Hin as <-; vm_compute; lia. }
split; [exact HS2|].
pose proof frchk_ok as (FC & _). rewrite forallb_forall in FC.
assert (FCk : fr_chk (gt_st (kof (u E aE - u E aS))) = true).
{ destruct (kof_in (u E aE - u E aS)) as [H0|[H0|[H0|[H0|[H0|[]]]]]]; rewrite <- H0; apply FC;
  [do 1 right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left]; reflexivity. }
assert (Ag0 : agree_on base_ps E E) by (intros n _; reflexivity).
pose proof (frE_of_run E E _ ms _ Ag0 HS FCk Hf1) as F1. pose proof (u_range E aYp).
assert (W2 : frE E (ms_mem ms1) (ms_mem ms2)).
{ rewrite Hmem2. apply (wb_frE E _ _ _ (u E AY) (u E YEND)); [left; reflexivity|lia|rewrite Hl2, HaY; lia|lia|lia]. }
exact (frE_trans _ _ _ _ F1 W2).
Qed.

Lemma tail_U : forall E E2 ms2 L x, HG E L x -> u E aW < x + 6 -> agree_on base_ps E E2 ->
  (forall n, In (n, SOff n 0) mvY -> u E2 n = u E n) -> st_okB segs E2 yret_st ms2 -> stkP E2 ms2 ->
  exists ms4 E4, msteps segs ms2 ms4 /\ agree_on base_ps E2 E4 /\ (forall n, In (n, SOff n 0) mvY -> u E4 n = u E n) /\
    u E4 aN = nCv E x /\ st_okB segs E4 uret_st ms4 /\ frE E (ms_mem ms2) (ms_mem ms4).
Proof.
intros E E2 ms2 L x HI Hw Hag HV2 HS2 Hp. tprep E L x HI Hw.
assert (B2 : forall n, In n base_ps -> u E2 n = u E n) by exact (base_u _ _ Hag).
pose proof (nC_facts (u E aW) x Hx Hw Hm) as HnC. fold (nCv E x) in HnC.
destruct (y_leaf segs) as (L1 & Hx1 & Hc1 & Hd1 & Hfl1 & Hsk1 & Hsp1).
destruct (cdone_sound _ _ _ _ Hd1) as (Hcov1 & Hn1 & Hr1).
pose proof (has_af_range segs E2 _ ms2 _ _ _ _ HS2 Hsp1) as SP. unfold SPF in SP. cbn [af_lo af_hi] in SP.
rewrite (B2 (rA 2)) in SP by (vm_compute; tauto).
pose proof jalr_ok as (_ & J2 & _).
destruct (copy_step segs Htbl MC yret_st _ L1 uret_st URET _ _ _ 1 _ _ (u E aUp) (u E (rA 2) + 48) (nCv E x) E2 ms2
  Hx1 Hfl1 Hsk1 HS2 Hc1 J2 Hcov1) as (ms3 & ms4 & Eb' & bs' & Hm4 & HAb' & HS4 & Hag4 & Hf3 & Hl4 & Hmem4).
{ intros E1 ms1' _ HA1. assert (Ag : forall n, (n < 200)%nat -> u E1 n = u E2 n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
  assert (X1 : u E1 aUp = u E aUp) by (rewrite Ag by (vm_compute; lia); apply HV2; right; left; reflexivity).
  assert (X2 : u E1 (rA 2) = u E (rA 2)) by (rewrite Ag by (vm_compute; lia); apply B2; vm_compute; tauto).
  assert (X3 : u E1 AU = u E AU) by (rewrite Ag by (vm_compute; lia); apply B2; vm_compute; tauto).
  assert (X4 : u E1 UEND = u E UEND) by (rewrite Ag by (vm_compute; lia); apply B2; vm_compute; tauto).
  assert (X5 : u E1 aX = x) by (rewrite Ag by (vm_compute; lia); rewrite HV2 by (left; reflexivity); exact HaX).
  assert (X6 : u E1 aW = u E aW) by (rewrite Ag by (vm_compute; lia); apply B2; vm_compute; tauto).
  assert (ZT : zden E1 Tsv = nCv E x) by (rewrite zden_T by (rewrite ?X5, ?X6; lia); rewrite X5, X6; reflexivity).
  pose proof (u_range E aUp).
  rewrite !lden1, X3, X4. rewrite !den_soffZ by (rewrite ?X1, ?X2; lia). rewrite X1, X2, !Z.add_0_r.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - rewrite zden_ok. f_equal. change (zden E1 v12U) with (zalu64 ALU_ADD (zden E1 Tsv) (zcanon 0)). rewrite ZT.
    unfold zalu64, zalu_raw, zcanon, M64. change (0 mod 2 ^ 64) with 0.
    rewrite Z.add_0_r, !Zmod_mod. apply Z.mod_small. lia.
  - rewrite HaU. clear - HnC G6 G13 G14 M1 M4 Hx HLr. unfold hw2 in *. repeat split; lia. }
{ lia. } { pose proof (u_range E aUp). lia. } { lia. }
{ intros i Hi. replace (u E (rA 2) + 48 + i) with (u E2 (rA 2) + (48 + i)) by (rewrite B2 by (vm_compute; tauto); ring).
  apply Hp. lia. }
exists ms4, (renv Eb' (ren_of base_ps [] uret_st (memret URET 410 L1))).
split; [exact Hm4|]. split; [exact Hag4|]. split.
{ intros n Hin. rewrite (mv_same E2 Eb' _ mvU n Hr1 ltac:(right; exact Hin) HAb'); [exact (HV2 n Hin)|].
  cbn in Hin. repeat destruct Hin as [Hin|Hin]; try contradiction; injection Hin as <-; vm_compute; lia. }
split.
{ rewrite (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr1 (or_introl eq_refl))), u_den.
  assert (Ag : forall n, (n < 200)%nat -> u Eb' n = u E2 n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HAb' Hn')).
  assert (X5 : u Eb' aX = x) by (rewrite Ag by (vm_compute; lia); rewrite HV2 by (left; reflexivity); exact HaX).
  assert (X6 : u Eb' aW = u E aW) by (rewrite Ag by (vm_compute; lia); apply B2; vm_compute; tauto).
  rewrite zden_T by (rewrite ?X5, ?X6; lia). rewrite X5, X6. apply Z.mod_small. unfold M64.
  pose proof HnC as [_ HH]. unfold nCv in HH. lia. }
split; [exact HS4|].
pose proof frchk_ok as (FC & _). rewrite forallb_forall in FC.
assert (FY : fr_chk yret_st = true) by (apply FC; do 6 right; left; reflexivity).
pose proof (frE_of_run E E2 _ ms2 _ Hag HS2 FY Hf3) as F3. pose proof (u_range E aUp).
assert (W4 : frE E (ms_mem ms3) (ms_mem ms4)).
{ rewrite Hmem4. apply (wb_frE E _ _ _ (u E AU) (u E UEND)); [right; left; reflexivity|lia|rewrite Hl4, HaU; unfold hw2 in *; lia|lia|lia]. }
exact (frE_trans _ _ _ _ F3 W4).
Qed.

Lemma tail_V : forall E E4 ms4 L x, HG E L x -> u E aW < x + 6 -> agree_on base_ps E E4 ->
  (forall n, In (n, SOff n 0) mvY -> u E4 n = u E n) -> u E4 aN = nCv E x -> st_okB segs E4 uret_st ms4 -> stkP E4 ms4 ->
  exists ms6 E6, msteps segs ms4 ms6 /\ agree_on base_ps E4 E6 /\ (forall n, In (n, SOff n 0) mvV -> u E6 n = u E n) /\
    st_okB segs E6 latch_st ms6 /\ frE E (ms_mem ms4) (ms_mem ms6).
Proof.
intros E E4 ms4 L x HI Hw Hag HV4 N4 HS4 Hp. tprep E L x HI Hw.
assert (B4 : forall n, In n base_ps -> u E4 n = u E n) by exact (base_u _ _ Hag).
pose proof (nC_facts (u E aW) x Hx Hw Hm) as HnC. fold (nCv E x) in HnC.
destruct (u_leaf segs) as (L2 & Hx2 & Hc2 & Hd2 & Hfl2 & Hsk2).
destruct (cdone_sound _ _ _ _ Hd2) as (Hcov2 & Hn2 & Hr2).
pose proof jalr_ok as (_ & _ & J3).
assert (SPx : forall E1, (forall n, (n < 200)%nat -> u E1 n = u E4 n) -> u E1 (rA 2) = u E (rA 2))
  by (intros E1 Ag; rewrite Ag by (vm_compute; lia); apply B4; vm_compute; tauto).
assert (SP : 4096 <= u E (rA 2) <= 2 ^ 63).
{
  assert (H : has_af uret_st (rA 2) SPF = true) by (vm_compute; reflexivity).
  pose proof (has_af_range segs E4 _ ms4 _ _ _ _ HS4 H) as R. unfold SPF in R. cbn [af_lo af_hi] in R.
  rewrite (B4 (rA 2)) in R by (vm_compute; tauto). exact R. }
destruct (copy_step segs Htbl MC uret_st _ L2 latch_st LATCH _ _ _ 2 _ _ (u E aVp) (u E (rA 2) + 40) (nCv E x) E4 ms4
  Hx2 Hfl2 Hsk2 HS4 Hc2 J3 Hcov2) as (ms5 & ms6 & Eb'' & bs'' & Hm6 & HAb'' & HS6 & Hag6 & Hf5 & Hl6 & Hmem6).
{ intros E1 ms1' _ HA1. assert (Ag : forall n, (n < 200)%nat -> u E1 n = u E4 n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
  assert (X1 : u E1 aVp = u E aVp) by (rewrite Ag by (vm_compute; lia); apply HV4; right; right; left; reflexivity).
  assert (X2 : u E1 (rA 2) = u E (rA 2)) by exact (SPx E1 Ag).
  assert (X3 : u E1 AV = u E AV) by (rewrite Ag by (vm_compute; lia); apply B4; vm_compute; tauto).
  assert (X4 : u E1 VEND = u E VEND) by (rewrite Ag by (vm_compute; lia); apply B4; vm_compute; tauto).
  assert (X7 : u E1 aN = nCv E x) by (rewrite Ag by (vm_compute; lia); exact N4).
  pose proof (u_range E aVp).
  rewrite !lden1, X3, X4. rewrite !den_soffZ by (rewrite ?X1, ?X2, ?X7; lia). rewrite X1, X2, X7, !Z.add_0_r.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite HaV. clear - HnC G7 G15 G16 M2 M5 Hx HLr. unfold hw2 in *. repeat split; lia. }
{ lia. } { pose proof (u_range E aVp). lia. } { lia. }
{ intros i Hi. replace (u E (rA 2) + 40 + i) with (u E4 (rA 2) + (40 + i)) by (rewrite B4 by (vm_compute; tauto); ring).
  apply Hp. lia. }
exists ms6, (renv Eb'' (ren_of base_ps [] latch_st (memret LATCH 410 L2))).
split; [exact Hm6|]. split; [exact Hag6|]. split.
{ intros n Hin. rewrite (mv_same E4 Eb'' _ mvV n Hr2 Hin HAb'').
  - apply HV4. destruct Hin as [Hin|[Hin|[]]]; injection Hin as <-; [do 3 right; left | do 4 right; left]; reflexivity.
  - destruct Hin as [Hin|[Hin|[]]]; injection Hin as <-; vm_compute; lia. }
split; [exact HS6|].
pose proof frchk_ok as (FC & _). rewrite forallb_forall in FC.
assert (FU : fr_chk uret_st = true) by (apply FC; do 7 right; left; reflexivity).
pose proof (frE_of_run E E4 _ ms4 _ Hag HS4 FU Hf5) as F5. pose proof (u_range E aVp).
assert (W6 : frE E (ms_mem ms5) (ms_mem ms6)).
{ rewrite Hmem6. apply (wb_frE E _ _ _ (u E AV) (u E VEND)); [right; right; left; reflexivity|lia|rewrite Hl6, HaV; unfold hw2 in *; lia|lia|lia]. }
exact (frE_trans _ _ _ _ F5 W6).
Qed.

Lemma stkP_move : forall E E' ms ms', agree_on base_ps E E' -> msteps segs ms ms' -> stkP E ms -> stkP E' ms'.
Proof.
intros E E' ms ms' HA Hm H i Hi. rewrite (base_u _ _ HA (rA 2)) by (vm_compute; tauto).
exact (YI04.msteps_mem_grows segs ms ms' Hm _ (H i Hi)).
Qed.

Theorem tail_step : forall E ms L x, HG E L x -> u E aW < x + 6 ->
  st_okB segs E (gt_st (kof (u E aE - u E aS))) ms -> stkP E ms ->
  exists ms' E', msteps segs ms ms' /\ agree_on base_ps E E' /\ frE E (ms_mem ms) (ms_mem ms') /\
    st_okB segs E' latch_st ms' /\ HL E' L.
Proof.
intros E ms L x HI Hw HS Hp.
destruct (tail_Y E ms L x HI Hw HS Hp) as (ms2 & E2 & Hm2 & HA2 & V2 & HS2 & F2).
destruct (tail_U E E2 ms2 L x HI Hw HA2 V2 HS2 (stkP_move E E2 ms ms2 HA2 Hm2 Hp)) as (ms4 & E4 & Hm4 & HA4 & V4 & N4 & HS4 & F4).
assert (HA4' : agree_on base_ps E E4) by exact (agree_trans _ _ _ _ HA2 HA4).
destruct (tail_V E E4 ms4 L x HI Hw HA4' V4 N4 HS4 (stkP_move E E4 ms ms4 HA4' (msteps_trans segs _ _ _ Hm2 Hm4) Hp))
  as (ms6 & E6 & Hm6 & HA6 & V6 & HS6 & F6).
assert (HA6' : agree_on base_ps E E6) by exact (agree_trans _ _ _ _ HA4' HA6).
exists ms6, E6. split; [exact (msteps_trans segs _ _ _ (msteps_trans segs _ _ _ Hm2 Hm4) Hm6)|].
split; [exact HA6'|]. split; [exact (frE_trans _ _ _ _ (frE_trans _ _ _ _ F2 F4) F6)|]. split; [exact HS6|].
pose proof HI as (G & HLr & _ & _ & HaL & _ & _ & _ & _ & _ & _ & HaE & _).
pose proof (base_u _ _ HA6') as B6.
split; [exact (geo_base E E6 B6 G)|].
rewrite (B6 aH), (B6 PKT), (B6 aST) by (vm_compute; tauto).
rewrite (V6 aL) by (left; reflexivity). rewrite (V6 aE) by (right; left; reflexivity).
split; [exact HLr|]. split; [exact HaL|exact HaE].
Qed.
End s.

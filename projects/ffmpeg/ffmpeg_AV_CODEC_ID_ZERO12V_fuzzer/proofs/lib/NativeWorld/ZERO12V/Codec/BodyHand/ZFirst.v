(* SCRATCH (runs/zero12v-body, job zero12v-body link 5 / B142; PLAYBOOK rule 9: not a checked result).
   ZERO12V: from the post-buffer state (GB_RET 0x95104, a0 >= 0) to the got state: the prologue run to CLD, the image
   load (ZCld.cld_step), the cld2 run with the first-row preparation (row 0 variant of ZLatch.rowl_ok / lR_next /
   latch_step, written by hand after them) and the loop nest (ZLoop.loop_all).  End: body_from_gb. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZPrep ZStep ZRow ZLatch ZMemcpySite ZFrame ZCopy ZTail ZLoop ZCld.
Import ListNotations.
Open Scope Z_scope.

(* Plane intervals avoid the image constant; got and stack temporaries lie above it. *)
Definition ro_below (E : env) : Prop :=
  (u E YEND <= RO_Z \/ RO_Z + 8 <= u E AY) /\ (u E UEND <= RO_Z \/ RO_Z + 8 <= u E AU) /\ (u E VEND <= RO_Z \/ RO_Z + 8 <= u E AV) /\ RO_Z + 8 <= u E (rA 19) /\ RO_Z + 8 <= u E (rA 2).

Definition fY : sv := SAlu ALU_ADD (SOff 82 0) (SMdw M_MUL (SExt true 32 (SOff 85 0)) (SLit 0)).
Definition fY' : sv := SAlu ALU_ADD (SOff 82 0) (SMd M_MUL (SExt true 32 (SOff 85 0)) (SLit 0)).
Definition fU : sv := SAlu ALU_ADD (SOff 83 0) (SMd M_MUL (SExt true 32 (SOff 86 0)) (SLit 0)).
Definition fU' : sv := SAlu ALU_ADD (SOff 83 0) (SMdw M_MUL (SExt true 32 (SOff 86 0)) (SLit 0)).
Definition fV : sv := SAlu ALU_ADD (SOff 84 0) (SMd M_MUL (SExt true 32 (SOff 87 0)) (SLit 0)).
Definition fV' : sv := SAlu ALU_ADD (SOff 84 0) (SMdw M_MUL (SExt true 32 (SOff 87 0)) (SLit 0)).
Definition fE : sv := SAlu ALU_ADD (SOff PKT 0) (SOff aST 0).
Definition mvF : list (nat * sv) :=
  [(aL, SLit 0); (aS, SOff PKT 0); (aE, SOff KE 0); (aX, SLit 0); (aD, SOff aW 0);
   (aD2, SAlu ALU_SLL (SOff aW 0) (SLit 1)); (aYp, SOff KY 0); (aUp, SOff KU 0); (aVp, SOff KV 0)].
Definition envF (E E1 : env) : env :=
  env_set (env_set (env_set (env_set E1 KY (Z_to_bv 64 (u E 82))) KU (Z_to_bv 64 (u E 83))) KV (Z_to_bv 64 (u E 84)))
    KE (Z_to_bv 64 (u E PKT + u E aST)).
Lemma envF_lo : forall E E1 n, (n < 400)%nat -> u (envF E E1) n = u E1 n.
Proof. intros E E1 n Hn. unfold envF. rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia). reflexivity. Qed.
Lemma envF_agree : forall E E1, env_agree 400 E1 (envF E E1).
Proof.
intros E E1. split; [|reflexivity]. intros n Hn. unfold envF, env_set. cbn [ew].
rewrite !(proj2 (Nat.eqb_neq n _)) by (unfold KY, KU, KV, KE; lia). reflexivity.
Qed.

Section f. Context {fx : FPState}.
Lemma first_shape : cld2Leaves = [cldL] /\ ss_pc (bss cldL) = GH /\ rowl cldL = set_regB (r6 cldL) 26 (SOff KE 0) /\
  nth 10 (ss_regs (bss cldL)) (SLit 0) = fY /\ nth 15 (ss_regs (bss (r1 cldL))) (SLit 0) = fY' /\
  nth 13 (ss_regs (bss (r2 cldL))) (SLit 0) = fU /\ nth 22 (ss_regs (bss (r3 cldL))) (SLit 0) = fU' /\
  nth 14 (ss_regs (bss (r4 cldL))) (SLit 0) = fV /\ nth 21 (ss_regs (bss (r5 cldL))) (SLit 0) = fV' /\
  nth 26 (ss_regs (bss (r6 cldL))) (SLit 0) = fE /\
  ss_atoms_ltF 400 (bss cldL) = true /\ mem_atoms_lt 400 (ss_mem (bss cldL)) = true /\ b_atoms_lt 400 cldL = true /\
  bx_w cldL = [] /\ bx_n cldL = [] /\
  bx_fl cld2_st = 200%nat /\ sk_lt 200 (skB cld2_st) (xbB cld2_st) = true /\ fr_chk pro_inv = true /\ fr_chk cld2_st = true.
Proof. vm_compute. repeat split. Qed.
Lemma first_tgt : forall T, In T tgts ->
  nob (ren_of base_ps [] T (rowl cldL)) = true /\ rchk (ren_of base_ps [] T (rowl cldL)) mvF = true /\
  forallb (fun L => bcovers base_ps (ren_of base_ps [] T (addQ rowA T (rowl L))) T (addQ rowA T (rowl L)) &&
    forallb (fun n => Nat.ltb n 200) base_ps) cld2Leaves = true.
Proof. intros T H. unfold tgts in H. cbn [map In] in H. repeat destruct H as [<-|H]; try contradiction; vm_compute; repeat split. Qed.
End f.

Lemma row_z0 : forall b p, 0 <= b < 2 ^ 47 -> 0 <= p < 2 ^ 31 ->
  zalu64 ALU_ADD (zcanon (b + 0)) (zmd64 M_MUL (zext_low true 32 (zcanon (p + 0))) (zcanon 0)) = b /\
  zalu64 ALU_ADD (zcanon (b + 0)) (zmd32 M_MUL (zext_low true 32 (zcanon (p + 0))) (zcanon 0)) = b.
Proof.
intros b p Hb Hp.
destruct (row_z b p 0 Hb Hp ltac:(lia) ltac:(lia) ltac:(lia)) as (Z1 & Z2).
change (zcanon 0) with (zcanon (0 + 1 - 1)).
assert (A : forall x, zmd64 M_MUL x (zcanon 0) = zcanon 0 /\ zmd32 M_MUL x (zcanon 0) = zcanon 0).
{ intros x. unfold zmd64, zmd32, zu32, M32. cbn [zmd_raw]. rewrite !Z.mul_0_r. split; reflexivity. }
change (zcanon (0 + 1 - 1)) with (zcanon 0). rewrite (proj1 (A _)), (proj2 (A _)).
rewrite Z.add_0_r, (zc_id b) by lia. unfold zalu64. cbn [zalu_raw]. rewrite (zc_id b) by lia.
change (zcanon 0) with 0. rewrite Z.add_0_r, (zc_id b) by lia. split; reflexivity.
Qed.

Lemma den_row0 : forall E' b p K vb vp, u E' b = vb -> u E' p = vp -> u E' K = vb ->
  0 <= vb < 2 ^ 47 -> 0 <= vp < 2 ^ 31 ->
  sv_denot E' (SOff K 0) = sv_denot E' (SAlu ALU_ADD (SOff b 0) (SMd M_MUL (SExt true 32 (SOff p 0)) (SLit 0))) /\
  sv_denot E' (SOff K 0) = sv_denot E' (SAlu ALU_ADD (SOff b 0) (SMdw M_MUL (SExt true 32 (SOff p 0)) (SLit 0))).
Proof.
intros E' b p K vb vp Hb Hp HK R1 R2.
destruct (row_z0 vb vp R1 R2) as (Z1 & Z2).
rewrite !zden_ok. cbn [zden]. rewrite Hb, Hp, HK, Z1, Z2, Z.add_0_r, zc_id by lia. split; reflexivity.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis MC : mc_spec segs MEMCPY.
Hypothesis IMG : forall i, 0 <= i < 8 -> seg_rom segs (Z_to_bv 64 (RO_Z + i)) = Some (byte_of_word (Z_to_bv 64 KCONST) i).

Lemma rowl0_ok : forall E E1 ms1, geo E -> env_agree 200 E E1 ->
  st_okB segs E1 cldL ms1 -> st_okB segs (envF E E1) (rowl cldL) ms1.
Proof.
intros E E1 ms1 G HA1 HS1.
pose proof first_shape as (_ & _ & HRw & T10 & T15 & T13 & T22 & T14 & T21 & T26 & A1 & A2 & A3 & A4 & A5 & _).
pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2' & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
set (E' := envF E E1).
assert (U : forall n, (n < 200)%nat -> u E' n = u E n).
{ intros n Hn'. unfold E'. rewrite envF_lo by lia. exact (env_agree_u _ _ _ _ HA1 Hn'). }
pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
pose proof (u_range E 85) as R5. pose proof (u_range E 86) as R6. pose proof (u_range E 87) as R7.
pose proof (u_range E aST) as RT. pose proof (u_range E 82) as R82. pose proof (u_range E 83) as R83. pose proof (u_range E 84) as R84.
assert (AT : 1 * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; [exact (proj1 RT)|clear - G2'; lia]).
assert (M5 : 0 <= u E 85 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R5)|clear - G2'; lia]).
assert (M6 : 0 <= u E 86 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R6)|clear - G2'; lia]).
assert (M7 : 0 <= u E 87 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R7)|clear - G2'; lia]).
assert (KYv : u E' KY = u E 82) by (unfold E', envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R82]; lia).
assert (KUv : u E' KU = u E 83) by (unfold E', envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R83]; lia).
assert (KVv : u E' KV = u E 84) by (unfold E', envF; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R84]; lia).
assert (KEv : u E' KE = u E PKT + u E aST) by (unfold E', envF; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - G17 G18 G22 AT RT]; lia).
destruct (den_row0 E' 82 85 KY (u E 82) (u E 85) (U 82%nat ltac:(lia)) (U 85%nat ltac:(lia)) KYv
  ltac:(clear - G11 G12 G19 G1 M5; lia) ltac:(clear - G8 R5; lia)) as (DY & DY').
destruct (den_row0 E' 83 86 KU (u E 83) (u E 86) (U 83%nat ltac:(lia)) (U 86%nat ltac:(lia)) KUv
  ltac:(clear - G13 G14 G20 G1 M6 HW; lia) ltac:(clear - G9 R6; lia)) as (DU & DU').
destruct (den_row0 E' 84 87 KV (u E 84) (u E 87) (U 84%nat ltac:(lia)) (U 87%nat ltac:(lia)) KVv
  ltac:(clear - G15 G16 G21 G1 M7 HW; lia) ltac:(clear - G10 R7; lia)) as (DV & DV').
assert (DE : sv_denot E' (SOff KE 0) = sv_denot E' fE).
{ unfold fE. rewrite !zden_ok. cbn [zden]. rewrite KEv, (U aST ltac:(vm_compute; lia)), (U PKT ltac:(vm_compute; lia)).
  pose proof (u_range E PKT) as RP.
  unfold zalu64. cbn [zalu_raw]. rewrite !Z.add_0_r, !(zc_id (u E aST)), !(zc_id (u E PKT)), zc_id by (clear - G17 G18 G22 AT RT RP; lia).
  reflexivity. }
assert (S0 : st_okB segs E' cldL ms1) by (exact (st_okB_agree segs 400 E1 E' cldL ms1 HS1 (envF_agree E E1) A1 A2 A3 A4 A5)).
rewrite HRw.
apply st_okB_set_reg; [|lia|rewrite T26; exact DE].
apply st_okB_set_reg; [|lia|rewrite T21; exact DV'].
apply st_okB_set_reg; [|lia|rewrite T14; exact DV].
apply st_okB_set_reg; [|lia|rewrite T22; exact DU'].
apply st_okB_set_reg; [|lia|rewrite T13; exact DU].
apply st_okB_set_reg; [|lia|rewrite T15; exact DY].
apply st_okB_set_reg; [exact S0|lia|rewrite T10; exact DY'].
Qed.

Lemma first_next : forall E E1 T, geo E -> In T tgts -> env_agree 200 E E1 ->
  HG (renv (envF E E1) (ren_of base_ps [] T (rowl cldL))) 0 0.
Proof.
intros E E1 T G HT HA1.
destruct (first_tgt T HT) as (Hn & Hr & _).
assert (U1 : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2' & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
set (E' := envF E E1). set (E'' := renv E' (ren_of base_ps [] T (rowl cldL))).
assert (U : forall n, (n < 200)%nat -> u E' n = u E n).
{ intros n Hn'. unfold E'. rewrite envF_lo by lia. exact (U1 n Hn'). }
pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
pose proof (u_range E aST) as RT. pose proof (u_range E 82) as R82. pose proof (u_range E 83) as R83. pose proof (u_range E 84) as R84.
pose proof (u_range E PKT) as RP.
assert (AT : 1 * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; [exact (proj1 RT)|clear - G2'; lia]).
assert (B : forall n, In n base_ps -> u E'' n = u E n).
{ intros n Hn'. unfold E''. rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn Hn')). exact (U n (base_lt n Hn')). }
assert (MV : forall n v, In (n, v) mvF -> u E'' n = bv_unsigned (sv_denot E' v)).
{ intros n v Hin. unfold E''. exact (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr Hin)). }
assert (KYv : u E' KY = u E 82) by (unfold E', envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R82]; lia).
assert (KUv : u E' KU = u E 83) by (unfold E', envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R83]; lia).
assert (KVv : u E' KV = u E 84) by (unfold E', envF; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - R84]; lia).
assert (KEv : u E' KE = u E PKT + u E aST) by (unfold E', envF; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - G17 G18 G22 AT RT]; lia).
assert (XL : u E'' aL = 0) by (rewrite (MV aL _ ltac:(cbn; tauto)), u_den; reflexivity).
assert (XS : u E'' aS = u E PKT).
{ rewrite (MV aS _ ltac:(cbn; tauto)), den_soff, (U PKT ltac:(vm_compute; lia)), Z.add_0_r. apply Z.mod_small. exact RP. }
assert (XE : u E'' aE = u E PKT + u E aST).
{ rewrite (MV aE _ ltac:(cbn; tauto)), den_soff, KEv, Z.add_0_r. apply Z.mod_small. clear - G17 G18 G22 AT RT RP; lia. }
assert (XX : u E'' aX = 0) by (rewrite (MV aX _ ltac:(cbn; tauto)), u_den; reflexivity).
assert (XD : u E'' aD = u E aW).
{ rewrite (MV aD (SOff aW 0) ltac:(cbn; tauto)), den_soff, (U aW ltac:(vm_compute; lia)), Z.add_0_r. apply Z.mod_small. apply u_range. }
assert (XD2 : u E'' aD2 = 2 * u E aW).
{ rewrite (MV aD2 (SAlu ALU_SLL (SOff aW 0) (SLit 1)) ltac:(cbn; tauto)), u_den. cbn [zden]. rewrite (U aW ltac:(vm_compute; lia)). unfold zalu64. cbn [zalu_raw].
  rewrite Z.add_0_r, !(zc_id (u E aW)) by (clear - G1; lia). change (Z.land (zcanon (zcanon 1)) 63) with 1.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite !(zc_id (u E aW * 2 ^ 1)) by (clear - G1; lia). lia. }
assert (XY : u E'' aYp = u E 82).
{ rewrite (MV aYp _ ltac:(cbn; tauto)), den_soff, KYv, Z.add_0_r. apply Z.mod_small. exact R82. }
assert (XU : u E'' aUp = u E 83).
{ rewrite (MV aUp _ ltac:(cbn; tauto)), den_soff, KUv, Z.add_0_r. apply Z.mod_small. exact R83. }
assert (XV : u E'' aVp = u E 84).
{ rewrite (MV aVp _ ltac:(cbn; tauto)), den_soff, KVv, Z.add_0_r. apply Z.mod_small. exact R84. }
assert (BW : u E'' aW = u E aW) by (apply B; vm_compute; tauto).
assert (BH : u E'' aH = u E aH) by (apply B; vm_compute; tauto).
assert (BT : u E'' aST = u E aST) by (apply B; vm_compute; tauto).
assert (B82 : u E'' 82 = u E 82) by (apply B; vm_compute; tauto).
assert (B83 : u E'' 83 = u E 83) by (apply B; vm_compute; tauto).
assert (B84 : u E'' 84 = u E 84) by (apply B; vm_compute; tauto).
assert (B85 : u E'' 85 = u E 85) by (apply B; vm_compute; tauto).
assert (B86 : u E'' 86 = u E 86) by (apply B; vm_compute; tauto).
assert (B87 : u E'' 87 = u E 87) by (apply B; vm_compute; tauto).
assert (BP : u E'' PKT = u E PKT) by (apply B; vm_compute; tauto).
unfold HG. split; [exact (geo_base E E'' B G)|].
rewrite BW, BH, BT, B82, B83, B84, B85, B86, B87, BP, XL, XS, XE, XX, XD, XD2, XY, XU, XV.
change (0 / 6) with 0. change (0 mod 6) with 0. clear - G1 G2'. repeat split; lia.
Qed.

Lemma first_Q : forall E E', HG E' 0 0 -> (forall n, In n base_ps -> u E' n = u E n) ->
  conds_ok E' (f_conds (ss_facts (bss (rtgt E)))) /\ lfacts_ok E' (xs_le (bxx (rtgt E))).
Proof.
intros E E' HI' B.
assert (BW : u E' aW = u E aW) by (apply B; vm_compute; tauto).
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).
pose proof HI' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaE' & HaS').
unfold rtgt. destruct (Z.leb_spec 6 (u E aW)) as [H|H].
- exact (Qgf E' 0 0 HI' ltac:(clear - H BW; lia)).
- replace (u E aST) with (u E' aE - u E' aS) by (rewrite HaE', HaS', BT, BP; change (0 / 6) with 0; ring).
  exact (Qgt E' 0 0 HI' ltac:(clear - H BW; lia)).
Qed.

Lemma first_gst : forall E E', HG E' 0 0 -> (forall n, In n base_ps -> u E' n = u E n) -> rtgt E = gst E'.
Proof.
intros E E' HI' B.
assert (BW : u E' aW = u E aW) by (apply B; vm_compute; tauto).
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).
pose proof HI' as (_ & _ & _ & _ & _ & HaX & _ & _ & _ & _ & _ & HaE' & HaS').
unfold rtgt, gst. rewrite HaX, BW, HaE', HaS', BT, BP. change (0 / 6) with 0.
replace (u E PKT + (0 + 1) * u E aST - (u E PKT + 0 * u E aST + 16 * 0)) with (u E aST) by ring. reflexivity.
Qed.

(* the cld2 run and the first-row preparation *)
Theorem first_run : forall E ms1, geo E -> st_okB segs E cld2_st ms1 ->
  exists ms2 E2, msteps segs ms1 ms2 /\ agree_on base_ps E E2 /\ frE E (ms_mem ms1) (ms_mem ms2) /\
    st_okB segs E2 (gst E2) ms2 /\ HG E2 0 0.
Proof.
intros E ms1 G HS.
pose proof first_shape as (Hlv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfl & Hsk & _ & Hfc).
pose proof (rtgt_in E) as HT. destruct (first_tgt _ HT) as (Hn0 & _ & Hcov).
destruct (seg segs dtbl Htbl cld2_st [GH] cld2Leaves (fun _ => rtgt E) (fun _ => base_ps)
  (fun L => ren_of base_ps [] (rtgt E) (addQ rowA (rtgt E) (rowl L))) (fun L => addQ rowA (rtgt E) (rowl L))
  (fun _ E1 => envF E E1) E ms1 (cld2E_eq segs) HS Hfl ltac:(rewrite Hfl; exact Hsk))
  as (Lf & ms2 & E1 & HL & Hm & HS1 & HA1 & _ & HS3 & Hag & Hf).
- intros Lf E1 ms1' HL HS1 HA1. rewrite Hlv in HL. destruct HL as [<-|[]]. split; [|apply envF_agree].
  assert (U : forall n, (n < 200)%nat -> u (envF E E1) n = u E n).
  { intros n Hn'. rewrite envF_lo by lia. exact (env_agree_u _ _ _ _ HA1 Hn'). }
  pose proof (first_next E E1 _ G HT HA1) as HI'.
  assert (B : forall n, In n base_ps -> u (renv (envF E E1) (ren_of base_ps [] (rtgt E) (rowl cldL))) n = u E n).
  { intros n Hn'. rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn0 Hn')). exact (U n (base_lt n Hn')). }
  pose proof G as GG. unfold geo in GG.
  destruct GG as (G1 & G2' & _ & _ & _ & _ & _ & _ & _ & _ & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
  pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
  apply addQ_ok; [exact (rowl0_ok E E1 ms1' G HA1 HS1)| |exact (proj1 (first_Q E _ HI' B))|exact (proj2 (first_Q E _ HI' B))].
  unfold rowA, PTR. cbn [app atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2].
  pose proof (u_range E aST) as RT. pose proof (u_range E 85) as R5. pose proof (u_range E 86) as R6. pose proof (u_range E 87) as R7.
  assert (AT : 1 * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; [exact (proj1 RT)|clear - G2'; lia]).
  assert (M5 : 0 <= u E 85 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R5)|clear - G2'; lia]).
  assert (M6 : 0 <= u E 86 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R6)|clear - G2'; lia]).
  assert (M7 : 0 <= u E 87 * (u E aH - 1)) by (apply Z.mul_nonneg_nonneg; [exact (proj1 R7)|clear - G2'; lia]).
  assert (KYv : u (envF E E1) KY = u E 82) by (unfold envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|pose proof (u_range E 82); clear - H]; lia).
  assert (KUv : u (envF E E1) KU = u E 83) by (unfold envF; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|pose proof (u_range E 83); clear - H]; lia).
  assert (KVv : u (envF E E1) KV = u E 84) by (unfold envF; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|pose proof (u_range E 84); clear - H]; lia).
  assert (KEv : u (envF E E1) KE = u E PKT + u E aST) by (unfold envF; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - G17 G18 G22 AT RT]; lia).
  change (bv_unsigned (ew (envF E E1) ?n)) with (u (envF E E1) n).
  rewrite KYv, KUv, KVv, KEv, Z.pow_0_r, !Z.mod_1_r.
  clear - G1 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 M5 M6 M7 HW AT RT. repeat split; lia.
- exact Hcov.
- rewrite Hlv in HL. destruct HL as [<-|[]].
  set (E2 := renv (envF E E1) (ren_of base_ps [] (rtgt E) (addQ rowA (rtgt E) (rowl cldL)))).
  assert (HI2 : HG E2 0 0) by (unfold E2; rewrite ren_addQ; exact (first_next E E1 _ G HT HA1)).
  assert (B2 : forall n, In n base_ps -> u E2 n = u E n) by (intros n Hn'; exact (agree_u _ _ _ n Hag Hn')).
  exists ms2, E2. split; [exact Hm|]. split; [exact Hag|].
  split; [exact (frame_bound segs E cld2_st ms1 _ _ HS Hfc Hf)|].
  split; [rewrite <- (first_gst E E2 HI2 B2); exact HS3|exact HI2].
Qed.

(* ---------- the post-buffer state and the body theorem ---------- *)
Definition PostGB (E : env) (ms : machine_state) : Prop :=
  st_okB segs E pro_inv ms /\ geo E /\ geo2 E /\ stk_pres E ms /\ rod_m segs ms /\ ro_below E.

Lemma agree_of_env : forall E E1, env_agree 200 E E1 -> agree_on base_ps E E1.
Proof. intros E E1 [H _] n Hn. exact (H n (base_lt n Hn)). Qed.

Theorem body_from_gb : forall E ms, PostGB E ms -> got_res segs E ms.
Proof.
intros E ms (HS & G & G2 & SP & R & RB).
pose proof L0_shape as (Hpl & _ & _ & _ & _ & _ & _ & _ & Hfl & Hsk).
pose proof first_shape as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfcp & _).
destruct (exploreB_frame segs dtbl Htbl 200 [CLD; GOT_ST] 4 pro_inv proLeaves E ms (proE_eq segs) HS
  ltac:(rewrite Hfl; exact Hsk)) as (L & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
rewrite Hpl in HL. destruct HL as [<-|[]]. rewrite Hfl in HA1.
pose proof (frame_bound segs E pro_inv ms _ _ HS Hfcp Hf1) as Hfr1.
assert (R1 : rod_m segs ms1).
{ intros i Hi. destruct RB as (B1 & B2 & B3 & B4 & B5).
  rewrite (mbyte_same segs (ms_mem ms) (ms_mem ms1) (RO_Z + i)); [exact (R i Hi)|].
  apply Hfr1; unfold RO_Z in *; clear - Hi B1 B2 B3 B4 B5; lia. }
destruct (cld_step segs Htbl IMG E1 ms1 HS1 R1) as (ms2 & Hsv & Hst & HS2 & Hx).
pose proof (agree_of_env E E1 HA1) as A1.
assert (G1 : geo E1) by (exact (geo_base E E1 (fun n Hn => agree_u _ _ _ n A1 Hn) G)).
destruct (first_run E1 ms2 G1 HS2) as (ms3 & E2 & Hm3 & A2 & Hfr3 & HS3 & HI3).
pose proof (agree_trans _ _ _ _ A1 A2) as A12.
assert (Hm13 : msteps segs ms ms3) by (eapply msteps_trans; [exact Hm1|]; eapply mst_step; [exact Hsv|exact Hst|exact Hm3]).
assert (G23 : geo2 E2) by (exact (geo2_base E E2 (fun n Hn => agree_u _ _ _ n A12 Hn) G2)).
destruct (loop_all segs Htbl MC E2 ms3 0 HI3 G23 HS3 (pres_move segs E E2 ms ms3 A12 Hm13 SP))
  as (ms4 & E4 & Hm4 & A4 & Hfr4 & HS4 & G4).
exists ms4, E4. split; [exact (msteps_trans segs _ _ _ Hm13 Hm4)|]. split; [exact (agree_trans _ _ _ _ A12 A4)|].
split; [|split; [exact HS4|exact G4]].
apply (frE_trans E _ (ms_mem ms1)); [exact Hfr1|].
apply (frE_trans E _ (ms_mem ms2)); [intros a _ _ _ _ _ _; apply Hx|].
apply (frE_trans E _ (ms_mem ms3)); [exact (frE_move E E1 _ _ A1 Hfr3)|].
exact (frE_move E E2 _ _ A12 Hfr4).
Qed.
End s.

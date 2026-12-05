(* SCRATCH (runs/zero12v-body, job zero12v-body link 3 / B142; rule 9).  ZERO12V: the latch step
   LATCH -> next row (GH, rowl + addQ (rowA ++ latA)) | GOT_ST (dropX). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZPrep ZStep ZRow.
Import ListNotations.
Open Scope Z_scope.

Definition vY (E : env) : Z := u E 82 + u E 85 * (u E aL + 1).
Definition vU (E : env) : Z := u E 83 + u E 86 * (u E aL + 1).
Definition vV (E : env) : Z := u E 84 + u E 87 * (u E aL + 1).
Definition vE (E : env) : Z := u E aST + u E aE.
Definition envR (E E1 : env) : env :=
  env_set (env_set (env_set (env_set E1 KY (Z_to_bv 64 (vY E))) KU (Z_to_bv 64 (vU E))) KV (Z_to_bv 64 (vV E)))
    KE (Z_to_bv 64 (vE E)).
Lemma envR_lo : forall E E1 n, (n < 400)%nat -> u (envR E E1) n = u E1 n.
Proof. intros E E1 n Hn. unfold envR. rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia). reflexivity. Qed.
Lemma envR_agree : forall E E1, env_agree 400 E1 (envR E E1).
Proof.
intros E E1. split; [|reflexivity]. intros n Hn. unfold envR, env_set. cbn [ew].
rewrite !(proj2 (Nat.eqb_neq n _)) by (unfold KY, KU, KV, KE; lia). reflexivity.
Qed.

(* the row values at a finished row, in clean Z *)
Lemma row_vals : forall E L, HL E L -> geo2 E -> L + 1 < u E aH ->
  4096 <= vY E /\ vY E + 2 * u E aW <= u E YEND /\ 4096 <= vU E /\ vU E + hw2 (u E aW) <= u E UEND /\
  4096 <= vV E /\ vV E + hw2 (u E aW) <= u E VEND /\ vE E = u E PKT + (L + 2) * u E aST /\
  vE E <= u E PEND /\ u E 85 * (L + 1) < 2 ^ 31 /\ u E 86 * (L + 1) < 2 ^ 31 /\ u E 87 * (L + 1) < 2 ^ 31.
Proof.
intros E L (G & HLr & HaL & HaE) (Q1 & Q2 & Q3) Hn. pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
pose proof (u_range E 85) as R5. pose proof (u_range E 86) as R6. pose proof (u_range E 87) as R7. pose proof (u_range E aST) as RT.
assert (A5 : u E 85 * (L + 1) <= u E 85 * (u E aH - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (A6 : u E 86 * (L + 1) <= u E 86 * (u E aH - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (A7 : u E 87 * (L + 1) <= u E 87 * (u E aH - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
assert (N5 : 0 <= u E 85 * (L + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (N6 : 0 <= u E 86 * (L + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (N7 : 0 <= u E 87 * (L + 1)) by (apply Z.mul_nonneg_nonneg; lia).
assert (AT : (L + 2) * u E aST <= u E aH * u E aST) by (apply Z.mul_le_mono_nonneg_r; lia).
assert (ET : (L + 2) * u E aST = (L + 1) * u E aST + u E aST) by ring.
unfold vY, vU, vV, vE. rewrite HaL, HaE.
clear - G11 G12 G13 G14 G15 G16 G17 G18 G22 Q1 Q2 Q3 A5 A6 A7 N5 N6 N7 AT ET. repeat split; lia.
Qed.

Lemma den_row : forall E' b p K vb vp vl, u E' b = vb -> u E' p = vp -> u E' aL = vl -> u E' K = vb + vp * (vl + 1) ->
  0 <= vb < 2 ^ 47 -> 0 <= vp < 2 ^ 31 -> 0 <= vl -> vl + 1 < 2 ^ 31 -> vp * (vl + 1) < 2 ^ 31 ->
  sv_denot E' (SOff K 0) = sv_denot E' (SAlu ALU_ADD (SOff b 0) (SMd M_MUL (SExt true 32 (SOff p 0)) (SOff aL 1))) /\
  sv_denot E' (SOff K 0) = sv_denot E' (SAlu ALU_ADD (SOff b 0) (SMdw M_MUL (SExt true 32 (SOff p 0)) (SOff aL 1))).
Proof.
intros E' b p K vb vp vl Hb Hp Hl HK R1 R2 R3 R4 R5.
destruct (row_z vb vp vl R1 R2 R3 R4 R5) as (Z1 & Z2).
assert (P0 : 0 <= vp * (vl + 1)) by (apply Z.mul_nonneg_nonneg; lia).
rewrite !zden_ok. cbn [zden]. rewrite Hb, Hp, Hl, HK, Z1, Z2, Z.add_0_r, zc_id by lia. split; reflexivity.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.

Lemma rowl_ok : forall E E1 ms1 L, HL E L -> geo2 E -> L + 1 < u E aH -> env_agree 200 E E1 ->
  st_okB segs E1 lR ms1 -> st_okB segs (envR E E1) (rowl lR) ms1.
Proof.
intros E E1 ms1 L HI G2 Hn HA1 HS1.
pose proof latch_shape as (_ & _ & _ & _ & _ & HRw & T10 & T15 & T13 & T22 & T14 & T21 & T26 & A1 & A2 & A3 & A4 & A5 & _).
pose proof (row_vals E L HI G2 Hn) as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & W5 & W6 & W7).
pose proof HI as (G & HLr & HaL & HaE). pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2' & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
set (E' := envR E E1).
assert (U : forall n, (n < 200)%nat -> u E' n = u E n).
{ intros n Hn'. unfold E'. rewrite envR_lo by lia. exact (env_agree_u _ _ _ _ HA1 Hn'). }
pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
assert (KYv : u E' KY = vY E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V1 V2 G19 G1; lia]).
assert (KUv : u E' KU = vU E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V3 V4 G20 HW G1; lia]).
assert (KVv : u E' KV = vV E) by (unfold E', envR; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V5 V6 G21 HW G1; lia]).
assert (KEv : u E' KE = vE E) by (unfold E', envR; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V8 G22; unfold vE in *; pose proof (u_range E aST); pose proof (u_range E aE); lia]).
pose proof (u_range E 82). pose proof (u_range E 83). pose proof (u_range E 84).
destruct (den_row E' 82 85 KY (u E 82) (u E 85) L (U 82%nat ltac:(lia)) (U 85%nat ltac:(lia))
  ltac:(rewrite U by (vm_compute; lia); exact HaL) ltac:(rewrite KYv; unfold vY; rewrite HaL; reflexivity)
  ltac:(clear - G11 G12 G19 G1 G2; unfold geo2 in G2; lia) ltac:(clear - G8; pose proof (u_range E 85); lia) ltac:(clear - HLr; lia)
  ltac:(clear - HLr G2'; lia) W5) as (DY & DY').
destruct (den_row E' 83 86 KU (u E 83) (u E 86) L (U 83%nat ltac:(lia)) (U 86%nat ltac:(lia))
  ltac:(rewrite U by (vm_compute; lia); exact HaL) ltac:(rewrite KUv; unfold vU; rewrite HaL; reflexivity)
  ltac:(clear - G13 G14 G20 G1 G2 HW; unfold geo2 in G2; lia) ltac:(clear - G9; pose proof (u_range E 86); lia) ltac:(clear - HLr; lia)
  ltac:(clear - HLr G2'; lia) W6) as (DU & DU').
destruct (den_row E' 84 87 KV (u E 84) (u E 87) L (U 84%nat ltac:(lia)) (U 87%nat ltac:(lia))
  ltac:(rewrite U by (vm_compute; lia); exact HaL) ltac:(rewrite KVv; unfold vV; rewrite HaL; reflexivity)
  ltac:(clear - G15 G16 G21 G1 G2 HW; unfold geo2 in G2; lia) ltac:(clear - G10; pose proof (u_range E 87); lia) ltac:(clear - HLr; lia)
  ltac:(clear - HLr G2'; lia) W7) as (DV & DV').
assert (DE : sv_denot E' (SOff KE 0) = sv_denot E' tE).
{ unfold tE. rewrite !zden_ok. cbn [zden]. rewrite KEv, (U aST ltac:(vm_compute; lia)), (U aE ltac:(vm_compute; lia)).
  pose proof (u_range E aST) as RS. pose proof (u_range E aE) as RE. unfold vE in *.
  unfold zalu64. cbn [zalu_raw]. rewrite !Z.add_0_r, !(zc_id (u E aST)), !(zc_id (u E aE)), zc_id by (clear - V7 V8 G17 G22 RS RE; lia).
  reflexivity. }
assert (S0 : st_okB segs E' lR ms1) by (exact (st_okB_agree segs 400 E1 E' lR ms1 HS1 (envR_agree E E1) A1 A2 A3 A4 A5)).
rewrite HRw.
apply st_okB_set_reg; [|lia|rewrite T26; exact DE].
apply st_okB_set_reg; [|lia|rewrite T21; exact DV'].
apply st_okB_set_reg; [|lia|rewrite T14; exact DV].
apply st_okB_set_reg; [|lia|rewrite T22; exact DU'].
apply st_okB_set_reg; [|lia|rewrite T13; exact DU].
apply st_okB_set_reg; [|lia|rewrite T15; exact DY].
apply st_okB_set_reg; [exact S0|lia|rewrite T10; exact DY'].
Qed.
End s.

Section g. Context {fx : FPState}.
Lemma got_nob : nob (ren_of base_ps [] got_inv (dropX lG)) = true.
Proof. vm_compute. reflexivity. Qed.
End g.

Section t. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.

Lemma rtgt_in : forall E, In (rtgt E) tgts.
Proof. intros E. unfold rtgt, tgts. destruct (6 <=? u E aW); [left; reflexivity|right; apply in_map, kof_in]. Qed.

(* the next-row head *)
Lemma lR_next : forall E E1 ms1 L T, HL E L -> geo2 E -> In T tgts -> st_okB segs E1 lR ms1 -> env_agree 200 E E1 ->
  L + 1 < u E aH /\ HG (renv (envR E E1) (ren_of base_ps [] T (rowl lR))) (L + 1) 0.
Proof.
intros E E1 ms1 L T HI G2 HT HS1 HA1.
pose proof latch_shape as (_ & _ & _ & _ & Hc & _). destruct (latch_tgt T HT) as (Hn & Hr & _).
assert (U1 : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
pose proof HI as (G & HLr & HaL & HaE). pose proof G as G'. unfold geo in G'.
destruct G' as (G1 & G2' & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21 & G22).
assert (Hlt : L + 1 < u E aH).
{ pose proof (cond_lt _ _ _ (has_cond_ok segs E1 lR ms1 _ HS1 Hc)) as C.
  rewrite (sden_soff E1 aL 1), (sden_soff E1 aH 0) in C by (rewrite U1 by (vm_compute; lia); clear - HLr HaL G2'; lia).
  rewrite !U1 in C by (vm_compute; lia). clear - C HaL. lia. }
split; [exact Hlt|].
pose proof (row_vals E L HI G2 Hlt) as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & W5 & W6 & W7).
set (E' := envR E E1). set (E'' := renv E' (ren_of base_ps [] T (rowl lR))).
assert (U : forall n, (n < 200)%nat -> u E' n = u E n).
{ intros n Hn'. unfold E'. rewrite envR_lo by lia. exact (U1 n Hn'). }
pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
assert (B : forall n, In n base_ps -> u E'' n = u E n).
{ intros n Hn'. unfold E''. rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn Hn')). exact (U n (base_lt n Hn')). }
assert (MV : forall n v, In (n, v) mvR -> u E'' n = bv_unsigned (sv_denot E' v)).
{ intros n v Hin. unfold E''. exact (u_renv _ _ _ _ (rchk_ok _ _ _ _ Hr Hin)). }
assert (KYv : u E' KY = vY E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V1 V2 G19 G1; lia]).
assert (KUv : u E' KU = vU E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V3 V4 G20 HW G1; lia]).
assert (KVv : u E' KV = vV E) by (unfold E', envR; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V5 V6 G21 HW G1; lia]).
assert (KEv : u E' KE = vE E) by (unfold E', envR; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V8 G22; unfold vE in *; pose proof (u_range E aST); pose proof (u_range E aE); lia]).
assert (XL : u E'' aL = L + 1).
{ rewrite (MV aL _ ltac:(cbn; tauto)), den_soff, (U aL ltac:(vm_compute; lia)), HaL. apply Z.mod_small. clear - HLr G2'; lia. }
assert (XS : u E'' aS = u E aE).
{ rewrite (MV aS _ ltac:(cbn; tauto)), den_soff, (U aE ltac:(vm_compute; lia)), Z.add_0_r. apply Z.mod_small. apply u_range. }
assert (XE : u E'' aE = vE E).
{ rewrite (MV aE _ ltac:(cbn; tauto)), den_soff, KEv, Z.add_0_r. apply Z.mod_small. clear - V8 G22; unfold vE in *; pose proof (u_range E aST); pose proof (u_range E aE); lia. }
assert (XX : u E'' aX = 0) by (rewrite (MV aX _ ltac:(cbn; tauto)), u_den; reflexivity).
assert (XD : u E'' aD = u E aW).
{ rewrite (MV aD (SOff aW 0) ltac:(cbn; tauto)), den_soff, (U aW ltac:(vm_compute; lia)), Z.add_0_r. apply Z.mod_small. apply u_range. }
assert (XD2 : u E'' aD2 = 2 * u E aW).
{ rewrite (MV aD2 (SAlu ALU_SLL (SOff aW 0) (SLit 1)) ltac:(cbn; tauto)), u_den. cbn [zden]. rewrite (U aW ltac:(vm_compute; lia)). unfold zalu64. cbn [zalu_raw].
  rewrite Z.add_0_r, !(zc_id (u E aW)) by (clear - G1; lia). change (Z.land (zcanon (zcanon 1)) 63) with 1.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite !(zc_id (u E aW * 2 ^ 1)) by (clear - G1; lia). lia. }
assert (XY : u E'' aYp = vY E).
{ rewrite (MV aYp _ ltac:(cbn; tauto)), den_soff, KYv, Z.add_0_r. apply Z.mod_small. clear - V1 V2 G19 G1; lia. }
assert (XU : u E'' aUp = vU E).
{ rewrite (MV aUp _ ltac:(cbn; tauto)), den_soff, KUv, Z.add_0_r. apply Z.mod_small. clear - V3 V4 G20 HW G1; lia. }
assert (XV : u E'' aVp = vV E).
{ rewrite (MV aVp _ ltac:(cbn; tauto)), den_soff, KVv, Z.add_0_r. apply Z.mod_small. clear - V5 V6 G21 HW G1; lia. }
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
rewrite BW, BH, BT, B82, B83, B84, B85, B86, B87, BP, XL, XS, XE, XX, XD, XD2, XY, XU, XV, HaE.
unfold vY, vU, vV. rewrite HaL. change (0 / 6) with 0. change (0 mod 6) with 0.
replace (L + 1 + 1) with (L + 2) by ring. clear - Hlt HLr G1 V7. repeat split; lia.
Qed.

Lemma rtgt_Q : forall E E' L, HL E L -> HG E' (L + 1) 0 -> (forall n, In n base_ps -> u E' n = u E n) ->
  conds_ok E' (f_conds (ss_facts (bss (rtgt E)))) /\ lfacts_ok E' (xs_le (bxx (rtgt E))).
Proof.
intros E E' L HI HI' B.
assert (BW : u E' aW = u E aW) by (apply B; vm_compute; tauto).
assert (BT : u E' aST = u E aST) by (apply B; vm_compute; tauto).
assert (BP : u E' PKT = u E PKT) by (apply B; vm_compute; tauto).
pose proof HI' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaE' & HaS').
unfold rtgt. destruct (Z.leb_spec 6 (u E aW)) as [H|H].
- exact (Qgf E' (L + 1) 0 HI' ltac:(lia)).
- replace (u E aST) with (u E' aE - u E' aS) by (rewrite HaE', HaS', BT, BP; change (0 / 6) with 0; ring).
  exact (Qgt E' (L + 1) 0 HI' ltac:(lia)).
Qed.

Theorem latch_step : forall E ms L, HL E L -> geo2 E -> st_okB segs E latch_st ms ->
  exists ms1 E', pres segs E latch_st ms ms1 E' /\
    ((L + 1 < u E aH /\ st_okB segs E' (rtgt E) ms1 /\ HG E' (L + 1) 0) \/
     (L + 1 = u E aH /\ st_okB segs E' got_inv ms1 /\ geo E')).
Proof.
intros E ms L HI G2 HS.
pose proof latch_shape as (Hlv & P0 & P1 & Hc0 & Hc1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfl & Hsk).
assert (NE : Z.eqb GOT_ST GH = false) by reflexivity.
pose proof (rtgt_in E) as HT. destruct (latch_tgt _ HT) as (Hn0 & Hr0 & Hcov).
pose proof HI as (G & HLr & HaL & HaE). pose proof G as (G1 & G2' & _).
destruct (seg segs dtbl Htbl latch_st [GH; GOT_ST] latchLeaves (QR (rtgt E)) (fun _ => base_ps)
  (fun L => ren_of base_ps [] (QR (rtgt E) L) (prepR (rtgt E) L)) (prepR (rtgt E))
  (fun L E1 => if Z.eqb (ss_pc (bss L)) GH then envR E E1 else E1) E ms
  (latchE_eq segs) HS Hfl ltac:(rewrite Hfl; exact Hsk)) as (Lf & ms1 & E1 & HL & Hm & HS1 & HA1 & _ & HS3 & Hag & Hf).
- intros Lf E1 ms1 HL HS1 HA1. rewrite Hlv in HL.
  destruct HL as [<-|[<-|[]]]; unfold prepR; [rewrite P0, NE; split; [exact (dropX_ok segs E1 lG ms1 HS1)|apply env_agree_refl']|].
  rewrite P1, Z.eqb_refl. split; [|apply envR_agree].
  destruct (lR_next E E1 ms1 L _ HI G2 HT HS1 HA1) as (Hlt & HI').
  assert (U : forall n, (n < 200)%nat -> u (envR E E1) n = u E n).
  { intros n Hn'. rewrite envR_lo by lia. exact (env_agree_u _ _ _ _ HA1 Hn'). }
  pose proof (row_vals E L HI G2 Hlt) as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & _).
  pose proof G as GG. unfold geo in GG.
  destruct GG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G17 & G18 & G19 & G20 & G21 & G22).
  pose proof (hw2_ge (u E aW) ltac:(clear - G1; lia)) as HW.
  apply addQ_ok; [exact (rowl_ok segs E E1 ms1 L HI G2 Hlt HA1 HS1)| | |].
  + unfold rowA, latA, PTR. cbn [app atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2].
    set (E' := envR E E1) in *.
    assert (KYv : u E' KY = vY E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V1 V2 G19 G1; lia]).
    assert (KUv : u E' KU = vU E) by (unfold E', envR; rewrite !u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V3 V4 G20 HW G1; lia]).
    assert (KVv : u E' KV = vV E) by (unfold E', envR; rewrite u_set_ne by (unfold KY, KU, KV, KE; lia); rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V5 V6 G21 HW G1; lia]).
    assert (KEv : u E' KE = vE E) by (unfold E', envR; rewrite u_set_eq, unsigned_lit, zc_id; [reflexivity|clear - V8 G22; unfold vE in *; pose proof (u_range E aST); pose proof (u_range E aE); lia]).
    change (bv_unsigned (ew E' ?n)) with (u E' n).
    rewrite KYv, KUv, KVv, KEv, (U aL ltac:(vm_compute; lia)), (U aE ltac:(vm_compute; lia)), HaL, HaE, Z.pow_0_r, !Z.mod_1_r.
    assert (M : 0 <= L * u E aST) by (apply Z.mul_nonneg_nonneg; [lia|apply u_range]).
    assert (M1 : (L + 1) * u E aST = L * u E aST + u E aST) by ring.
    assert (M2 : (L + 2) * u E aST = (L + 1) * u E aST + u E aST) by ring.
    pose proof (u_range E aST) as RS. clear - V1 V2 V3 V4 V5 V6 V7 V8 G17 G19 G20 G21 G22 HW G1 G2' HLr M M1 M2 RS. repeat split; lia.
  + exact (proj1 (rtgt_Q E _ L HI HI' (fun n Hn' => ltac:(rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn0 Hn'));
      exact (U n (base_lt n Hn')))))).
  + exact (proj2 (rtgt_Q E _ L HI HI' (fun n Hn' => ltac:(rewrite (u_renv_none _ _ _ (nob_ok _ _ Hn0 Hn'));
      exact (U n (base_lt n Hn')))))).
- exact Hcov.
- exists ms1, (renv (if Z.eqb (ss_pc (bss Lf)) GH then envR E E1 else E1) (ren_of base_ps [] (QR (rtgt E) Lf) (prepR (rtgt E) Lf))). split; [split; [exact Hm|split; [exact Hag|exact Hf]]|].
  rewrite Hlv in HL. destruct HL as [<-|[<-|[]]].
  + right. unfold QR, prepR in *. rewrite P0, NE in *.
    assert (U1 : forall n, (n < 200)%nat -> u E1 n = u E n) by (intros n Hn'; exact (env_agree_u _ _ _ _ HA1 Hn')).
    assert (Hge : u E aH <= L + 1).
    { pose proof (cond_ge _ _ _ (has_cond_ok segs E1 lG ms1 _ HS1 Hc0)) as C.
      rewrite (sden_soff E1 aL 1), (sden_soff E1 aH 0) in C by (rewrite U1 by (vm_compute; lia); clear - HLr HaL G2'; lia).
      rewrite !U1 in C by (vm_compute; lia). clear - C HaL. lia. }
    split; [clear - Hge HLr; lia|]. split; [exact HS3|].
    refine (geo_base E _ _ G). intros n Hn'. rewrite (u_renv_none _ _ _ (nob_ok _ _ got_nob Hn')). exact (U1 n (base_lt n Hn')).
  + left. unfold QR, prepR in *. rewrite P1, Z.eqb_refl in *. rewrite ren_addQ in *.
    destruct (lR_next E E1 ms1 L _ HI G2 HT HS1 HA1) as (Hlt & HI'). split; [exact Hlt|]. split; [exact HS3|exact HI'].
Qed.
End t.

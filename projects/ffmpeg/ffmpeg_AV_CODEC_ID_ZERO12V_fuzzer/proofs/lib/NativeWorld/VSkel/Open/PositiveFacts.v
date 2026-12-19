(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/Structure/Open/PositiveFacts.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YO0b YO0c YP0l YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvJ2EntOk.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel Require Import ZERO12VClassEnv ZERO12VHarnessFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData Require Import ZERO12VClassData.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VClasses.
Require Import OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.OpenCK.CkPosData.
Import ListNotations. Open Scope Z_scope.
Lemma U_subw0 : forall E v x, U E v = zcanon x -> -2^31 < x < 2^31 ->
 U E (SAluw ALU_SUB (SLit 0) v) = zcanon (-x).
Proof.
intros E v x H R. rewrite U_of_S, S_SAluw, U_SLit, H.
cbn [zalu_raw]. change (zcanon 0 mod 2^32) with 0.
replace (0 - zcanon x mod 2^32) with (- (zcanon x mod 2^32)) by ring.
assert (M: zcanon x mod 2^32 = x mod 2^32).
{ unfold zcanon, M64. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity|lia|lia|exists (2^32);reflexivity]. }
rewrite M. rewrite <- (bv_swrap_wrap' 32).
unfold bv_wrap. change (bv_modulus 32) with (2^32).
replace (- (x mod 2^32)) with (0-x mod 2^32) by ring.
rewrite Zminus_mod_idemp_r.
change (bv_swrap 32 (bv_wrap 32 (0-x)) mod bv_modulus 64 = zcanon (-x)).
rewrite bv_swrap_wrap'. rewrite swrap32_id by lia. reflexivity.
Qed.
Lemma U_sraw0 : forall E v x, U E v = zcanon x -> -2^31 < x < 2^31 ->
 U E (SAluw ALU_SRA v (SLit 0)) = zcanon x.
Proof.
intros E v x H R. rewrite U_of_S, S_SAluw, H, U_SLit.
cbn [zalu_raw]. change (Z.land (zcanon 0 mod 2^32) 31) with 0.
rewrite Z.shiftr_0_r.
assert (M: zcanon x mod 2^32 = x mod 2^32).
{ unfold zcanon, M64. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity|lia|lia|exists (2^32);reflexivity]. }
rewrite M. change (x mod 2^32) with (bv_wrap 32 x).
rewrite bv_swrap_wrap'. rewrite (swrap32_id x) by lia.
rewrite swrap32_id by lia. reflexivity.
Qed.
Lemma U_mask64 : forall E v, U E (SAlu ALU_AND v (SLit 18446744073709551615)) = U E v.
Proof.
intros E v. rewrite U_SAlu, U_SLit. cbn [zalu_raw].
change (zcanon 18446744073709551615) with (Z.ones 64).
rewrite Z.land_ones by lia. rewrite Z.mod_small by (pose proof (U_range E v);unfold M64 in *;lia).
apply zcanon_id. apply U_range.
Qed.
Lemma U_ceil0 : forall E v x, U E v = zcanon x -> 0<x<2^31 -> U E (ceil_rshift0 v) = x.
Proof.
intros E v x H R. unfold ceil_rshift0.
rewrite (U_subw0 E _ (-x)); [rewrite zcanon_small by lia;f_equal;lia| |lia].
apply U_sraw0; [apply U_subw0;[rewrite U_mask64;exact H|lia]|lia].
Qed.
Lemma U_ext32_pos : forall E v x, U E v = x -> 0<=x<2^31 -> U E (SExt true 32 v) = x.
Proof. intros E v x H R. rewrite U_SExt,H. change (Z.of_N 32) with 32. rewrite Z.mod_small by lia. rewrite swrap32_id by lia. apply zcanon_small;lia. Qed.
Lemma U_low32_pos : forall E v x, U E v = x -> 0<=x<2^31 ->
 U E (SAlu ALU_SRL (SAlu ALU_SLL v (SLit 32)) (SLit 32)) = x.
Proof.
intros E v x H R. rewrite !U_SAlu,H,!U_SLit. cbn [zalu_raw].
change (Z.land (zcanon 32) 63) with 32.
rewrite Z.shiftl_mul_pow2 by lia. rewrite (zcanon_small (x*2^32)) by nia.
rewrite Z.shiftr_div_pow2, Z.div_mul by lia. apply zcanon_small;lia.
Qed.
Lemma U_stride_pos : forall E v x, U E v = x -> 0<=x<2^31 -> U E (stride_of v) = 8*x.
Proof.
intros E v x H R. unfold stride_of. rewrite !U_SAlu,H,!U_SLit. cbn [zalu_raw].
change (Z.land (zcanon 32) 63) with 32. change (Z.land (zcanon 29) 63) with 29.
rewrite Z.shiftl_mul_pow2 by lia. rewrite (zcanon_small (x*2^32)) by nia.
rewrite Z.shiftr_div_pow2 by lia. replace (x*2^32) with ((8*x)*2^29) by ring.
rewrite Z.div_mul by lia. apply zcanon_small;lia.
Qed.
Lemma U_plus : forall E v x c, U E v = x -> 0<=x+c<2^64 -> 0<=c<2^64 ->
 U E (SAlu ALU_ADD v (SLit c)) = x+c.
Proof. intros E v x c H R Rc. rewrite U_SAlu,H,U_SLit. cbn [zalu_raw]. rewrite (zcanon_small c) by lia. apply zcanon_small;lia. Qed.
Lemma U_times : forall E v w x y, U E v=x -> U E w=y -> 0<=x*y<2^64 -> U E (SMd M_MUL v w)=x*y.
Proof. intros E v w x y H H' R. rewrite U_SMd,H,H'. cbn [zmd_raw]. apply zcanon_small;lia. Qed.
Lemma chk2_valid : forall E a b w h,
 U E a=w -> U E b=h -> 0<w<2^31 -> 0<h<2^31 ->
 (w+128)*(h+128)<2^28 -> w*h<=2^24 -> conds_ok E (chk2 a b).
Proof.
intros E a b w h Ua Ub Rw Rh D M.
assert (S: U E (stride_of a)=8*w) by (apply U_stride_pos;lia || assumption).
assert (P: U E (SMd M_MUL (SAlu ALU_ADD (stride_of a) (SLit 1024)) (SAlu ALU_ADD b (SLit 128))) = (8*w+1024)*(h+128)).
{ apply U_times; [apply U_plus;try exact S|apply U_plus;try exact Ub|];nia. }
assert (Px: U E (SMd M_MUL b (SAlu ALU_SRL (SAlu ALU_SLL a (SLit 32)) (SLit 32)))=h*w).
{ apply U_times;[exact Ub|apply U_low32_pos;[exact Ua|lia]|nia]. }
unfold chk2. cbn [conds_ok neg_bc]. repeat split; unfold acond_ok; cbn [ac_c ac_a ac_b];
 rewrite ?branch_lt,?branch_ge,?branch_ltu; change (bv_unsigned (sv_denot E a)) with (U E a); change (bv_unsigned (sv_denot E b)) with (U E b).
- change (Z.ltb (s64 (U E (SLit 0))) (s64 (U E a))=true). rewrite U_SLit,Ua, <- (zcanon_small w) at 1 by lia. rewrite !s64_canon by lia. apply Z.ltb_lt;lia.
- change (Z.ltb (s64 (U E (SLit 0))) (s64 (U E b))=true). rewrite U_SLit,Ub, <- (zcanon_small h) at 1 by lia. rewrite !s64_canon by lia. apply Z.ltb_lt;lia.
- change (negb (Z.ltb (s64 (U E (SLit 2147482622))) (s64 (U E (stride_of a))))=true).
  rewrite U_SLit,S, <- (zcanon_small (8*w)) at 1 by lia. rewrite !s64_canon by lia. apply negb_true_iff,Z.ltb_ge;nia.
- fold (U E (SMd M_MUL (SAlu ALU_ADD (stride_of a) (SLit 1024)) (SAlu ALU_ADD b (SLit 128)))). fold (U E (SLit 2147483647)). rewrite P,U_SLit. apply Z.ltb_lt. change (zcanon 2147483647) with 2147483647;nia.
- fold (U E (SLit 16777216)). fold (U E (SMd M_MUL b (SAlu ALU_SRL (SAlu ALU_SLL a (SLit 32)) (SLit 32)))).
  rewrite Px,U_SLit, <- (zcanon_small (h*w)) at 1 by nia. rewrite !s64_canon by nia. apply negb_true_iff,Z.ltb_ge;nia.
Qed.
Section Trailer.
Variables (regs fregs:bvmap 5 word) (v40 v41 v43:Z) (pl:list byte) (p:Z).
Local Notation E := (l_envJ regs fregs v40 v41 v43 pl p).
Let n := Z.of_nat (length pl).
Hypothesis Hn : 1024<n.
Hypothesis HD : dims_pass (trailer_w n pl) (trailer_h n pl).
Let w := trailer_w n pl.
Let h := trailer_h n pl.
Lemma positive_W : U E QS_WT = w.
Proof. unfold QS_WT. apply U_ceil0;[apply U_W0;exact Hn|]. pose proof (trailer_w_range pl). destruct HD;unfold w;unfold n in *;lia. Qed.
Lemma positive_H : U E QS_HT = h.
Proof. unfold QS_HT. apply U_ceil0;[apply U_H0;exact Hn|]. pose proof (trailer_h_range pl). destruct HD as [_ [HH _]];unfold h;unfold n in *;lia. Qed.
Lemma positive_CW : U E QS_CW = w.
Proof. unfold QS_CW. apply U_ext32_pos;[rewrite U_mask64,U_W0 by exact Hn;apply zcanon_small|]; pose proof (trailer_w_range pl);destruct HD;unfold w;unfold n in *;lia. Qed.
Lemma positive_CH : U E QS_CH = h.
Proof. unfold QS_CH. apply U_ext32_pos;[rewrite U_mask64,U_H0 by exact Hn;apply zcanon_small|]; pose proof (trailer_h_range pl);destruct HD as [_ [HH _]];unfold h;unfold n in *;lia. Qed.
Lemma positive_WL : U E QS_WL = w.
Proof. unfold QS_WL. apply U_ext32_pos;[apply positive_W|]; pose proof (trailer_w_range pl);destruct HD;unfold w;unfold n in *;lia. Qed.
Lemma positive_HL : U E QS_HL = h.
Proof. unfold QS_HL. apply U_ext32_pos;[apply positive_H|]; pose proof (trailer_h_range pl);destruct HD as [_ [HH _]];unfold h;unfold n in *;lia. Qed.
Lemma positive_PIX : U E PIX = h*w.
Proof.
assert (W:U E W2=w) by (unfold W2;rewrite U_add0,U_W0 by exact Hn;apply zcanon_small;destruct HD;pose proof (trailer_w_range pl);unfold w;unfold n in *;lia).
assert (H:U E H3=h) by (unfold H3;rewrite !U_add0,U_H0 by exact Hn;apply zcanon_small;destruct HD as [_ [HH _]];pose proof (trailer_h_range pl);unfold h;unfold n in *;lia).
unfold PIX. apply U_times; [exact H|apply U_low32_pos;[exact W|]|];
 pose proof (trailer_w_range pl);pose proof (trailer_h_range pl);destruct HD as [HW [HH D]];unfold w,h;unfold n in *;nia.
Qed.
Hypothesis HM : w*h<=2^24.
Lemma maxpix_pass_valid : conds_ok E CF_MAXPIX_PASS.
Proof.
unfold CF_MAXPIX_PASS;split;[|exact I]. apply acond_ge.
rewrite positive_PIX,U_SLit. rewrite <- (zcanon_small (h*w)) at 1 by (destruct HD as [HW [HH D]];unfold w,h in *;unfold n in *;nia).
rewrite !s64_canon by (destruct HD as [HW [HH D]];unfold w,h in *;unfold n in *;nia). nia.
Qed.
Lemma open2_valid : conds_ok E CF_OPEN2.
Proof.
pose proof (trailer_w_range pl) as WR.
pose proof (trailer_h_range pl) as HR.
assert (RW:0<w<2^31) by (destruct HD;unfold w;unfold n in *;lia).
assert (RH:0<h<2^31) by (destruct HD as [_ [HH _]];unfold h;unfold n in *;lia).
assert (D:(w+128)*(h+128)<2^28) by (destruct HD as [_ [_ D]];exact D).
unfold CF_OPEN2. apply conds_ok_app.
- split;[|exact I]. unfold acond_ok;cbn [ac_c ac_a ac_b]. rewrite branch_ne.
  change (negb (Z.eqb (U E QS_CW) (U E (SLit 0)))=true).
  rewrite positive_CW,U_SLit. apply negb_true_iff,Z.eqb_neq. change (zcanon 0) with 0;unfold n in *;lia.
- apply conds_ok_app.
  + apply (chk2_valid E _ _ w h);try assumption;unfold add0;rewrite !U_add0;[exact positive_CW|exact positive_CH].
  + apply conds_ok_app.
    * apply (chk2_valid E _ _ w h);try assumption;unfold add0;rewrite !U_add0;[exact positive_WL|exact positive_HL].
    * cbn [conds_ok neg_bc]. split;[|split;[|exact I]]; apply acond_lt;
      rewrite U_SLit; [rewrite positive_WL, <- (zcanon_small w) at 1 by lia|rewrite positive_HL, <- (zcanon_small h) at 1 by lia];rewrite !s64_canon by lia;unfold n in *;lia.
Qed.
Lemma positive_valid : 0<=trailer_bpcs n pl -> conds_ok E CF_POSITIVE.
Proof.
intro B. unfold CF_POSITIVE. apply conds_ok_app;[apply check_conds;assumption|].
apply conds_ok_app;[apply nz_conds;assumption|]. apply conds_ok_app;[apply check2_conds;assumption|].
apply conds_ok_app;[apply maxpix_pass_valid|]. apply conds_ok_app;[apply open2_valid|].
split;[apply bpcs_nonneg_cond;assumption|exact I].
Qed.
Lemma frame_entry_valid : conds_ok E frame_entry_conds.
Proof.
pose proof (trailer_w_range pl) as WR.
pose proof (trailer_h_range pl) as HR.
destruct HD as [HW [HH D]]. fold w in HW,WR,D. fold h in HH,HR,D.
assert (P:U E (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod QS_WT QS_HT)=(w+128)*(h+128)).
{ unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod. apply U_times;[apply U_plus;[apply positive_W|lia|lia]|apply U_plus;[apply positive_H|lia|lia]|nia]. }
unfold frame_entry_conds. cbn [conds_ok]. repeat split.
- apply acond_ltu. rewrite positive_W,U_SLit. change (zcanon (2^31)) with (2^31);unfold n in *;lia.
- apply acond_ltu. rewrite positive_H,U_SLit. change (zcanon (2^31)) with (2^31);unfold n in *;lia.
- apply acond_ltu. rewrite P,U_SLit. change (zcanon (2^28)) with (2^28);unfold n in *;lia.
- unfold acond_ok;cbn [ac_c ac_a ac_b]. rewrite branch_eq.
  change (Z.eqb (U E QS_WT) (U E (SAlu ALU_AND W0 (SLit 18446744073709551615)))=true).
  rewrite positive_W,U_mask64,U_W0 by exact Hn. unfold w,h,n in *;rewrite zcanon_small by lia;apply Z.eqb_refl.
- unfold acond_ok;cbn [ac_c ac_a ac_b]. rewrite branch_eq.
  change (Z.eqb (U E QS_HT) (U E (SAlu ALU_AND ZERO12VClassData.H0 (SLit 18446744073709551615)))=true).
  rewrite positive_H,U_mask64,U_H0 by exact Hn. unfold w,h,n in *;rewrite zcanon_small by lia;apply Z.eqb_refl.
Qed.
End Trailer.
Lemma positive_entry_truth : forall regs fregs v40 v41 v43 pl p,
 C_open (Z.of_nat (length pl)) pl ->
 conditions_hold (l_envJ regs fregs v40 v41 v43 pl p) (CF_POSITIVE++frame_entry_conds).
Proof.
intros regs fregs v40 v41 v43 pl p [N [D [M B]]].
change (conds_ok (l_envJ regs fregs v40 v41 v43 pl p) (CF_POSITIVE++frame_entry_conds)).
apply conds_ok_app;[apply positive_valid|apply frame_entry_valid];assumption.
Qed.
Print Assumptions positive_entry_truth.

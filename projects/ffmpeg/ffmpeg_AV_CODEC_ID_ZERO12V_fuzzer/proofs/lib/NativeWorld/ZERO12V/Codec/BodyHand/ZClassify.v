From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* Conditional SCRATCH, runtime receipt pending. Classification of the ten actual entry leaves. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From LinuxProcessSemantics.Common Require Import PropExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ExtBDef ExtBSnd ExtBFrame LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZTerms ZArithZ ZEntryLeaves ZSiteTools ZSpec.
Import ListNotations. Open Scope Z_scope.
Section defs. Context {fx : FPState}.
Definition EL (i : nat) : bx := nth i entLeaves ent_inv.
Definition strideT (i : nat) : sv := if Nat.ltb i 8 then thr_sv else selT.
Lemma leaf_guards : forall i, (2 <= i < 10)%nat ->
 has_cond (EL i) (mkAC BC_GE (SOff 200 0) (SLit 2)) = true /\
 has_cond (EL i) (mkAC BC_LT (SLit 0) (SOff 201 0)) = true /\
 has_cond (EL i) (mkAC (if Nat.even i then BC_GE else BC_LT) (SOff 203 0) (prodT (strideT i))) = true /\
 ss_pc (bss (EL i)) = (if Nat.even i then FF_GET_BUFFER else AV_LOG) /\
 sr_get (ss_regs (bss (EL i))) 24%bv = strideT i.
Proof.
intros i Hi. do 10 (destruct i as [|i]; [first [exfalso; clear - Hi; lia | vm_compute; repeat split]|]). clear - Hi; lia.
Qed.
Lemma selected_guards : forall i, (8 <= i < 10)%nat ->
 has_cond (EL i) (mkAC BC_EQ remTz (SLit 0)) = true /\
 has_cond (EL i) (mkAC BC_GE cmpT thr_t) = true.
Proof.
intros i Hi. do 10 (destruct i as [|i]; [first [exfalso; clear - Hi; lia | vm_compute; split; reflexivity]|]). clear - Hi; lia.
Qed.
End defs.
Section proof. Context {fx : FPState}. Variable segs : list Segment.
Lemma classify_entry : forall i E ms w ht sz,
 (i < 10)%nat -> st_okB segs E (EL i) ms ->
 u E 200 = w -> u E 201 = ht -> u E 203 = sz ->
 0 <= w < 2 ^ 21 -> 0 <= ht < 2 ^ 21 -> w * ht < 2 ^ 28 -> 0 <= sz < 2 ^ 31 ->
 (ss_pc (bss (EL i)) = AV_LOG /\ ~ accepts_z w ht sz) \/
 (ss_pc (bss (EL i)) = FF_GET_BUFFER /\ accepts_z w ht sz /\
  exists st, zden E (strideT i) = st /\ B3 w <= st /\
  ht * st <= sz /\ 1 <= st < 2 ^ 31 /\ 0 <= ht * st < 2 ^ 31).
Proof.
intros i E ms w ht sz Hi HS Uw Uh Us Rw Rh Hwh Rs.
assert (SW : bv_signed (sv_denot E (SOff 200 0)) = w).
{ rewrite sden_soff, Uw by (rewrite Uw; clear - Rw; lia). clear - Rw; lia. }
assert (SH : bv_signed (sv_denot E (SOff 201 0)) = ht).
{ rewrite sden_soff, Uh by (rewrite Uh; clear - Rh; lia). clear - Rh; lia. }
assert (SS : bv_signed (sv_denot E (SOff 203 0)) = sz).
{ rewrite sden_soff, Us by (rewrite Us; clear - Rs; lia). clear - Rs; lia. }
assert (L0 : bv_signed (sv_denot E (SLit 0)) = 0) by reflexivity.
assert (L2 : bv_signed (sv_denot E (SLit 2)) = 2) by reflexivity.
destruct i as [|i].
{ left. split; [vm_compute; reflexivity|].
  pose proof (cond_lt _ _ _ (has_cond_ok segs E (EL 0) ms (mkAC BC_LT (SOff 200 0) (SLit 2)) HS ltac:(vm_compute; reflexivity))) as C.
  change (bv_signed (sv_denot E (SOff 200 0)) < bv_signed (sv_denot E (SLit 2))) in C.
  rewrite SW, L2 in C. unfold accepts_z. clear - C; lia. }
destruct i as [|i].
{ left. split; [vm_compute; reflexivity|].
  pose proof (cond_ge _ _ _ (has_cond_ok segs E (EL 1) ms (mkAC BC_GE (SLit 0) (SOff 201 0)) HS ltac:(vm_compute; reflexivity))) as C.
  rewrite SH, L0 in C. unfold accepts_z. clear - C; lia. }
rename i into j. set (i := S (S j)) in *.
assert (Ri : (2 <= i < 10)%nat) by (unfold i in *; clear - Hi; lia).
destruct (leaf_guards i Ri) as (GW & GH & GC & PC & ST).
pose proof (cond_ge _ _ _ (has_cond_ok segs E (EL i) ms _ HS GW)) as CW.
pose proof (cond_lt _ _ _ (has_cond_ok segs E (EL i) ms _ HS GH)) as CH.
rewrite SW, L2 in CW. rewrite SH, L0 in CH.
assert (D : dom w ht sz) by (unfold dom; clear - CW CH Rw Rh Hwh Rs; lia).
assert (HB : 0 <= ht * B3 w < 2 ^ 31) by exact (hB_small w ht sz D).
assert (RB : 1 <= B3 w < 2 ^ 31).
{ unfold B3. split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; clear - CW Rw; lia. }
destruct (Nat.ltb i 8) eqn:IX.
- assert (TV : zden E (strideT i) = B3 w).
  { unfold strideT. rewrite IX. rewrite thr_val by (rewrite Uw; exact Rw). rewrite Uw. reflexivity. }
  assert (PV : bv_signed (sv_denot E (prodT (strideT i))) = ht * B3 w).
  { rewrite (prod_val E (strideT i) (B3 w)); [rewrite Uh; ring | rewrite Uh; clear - CH Rh; lia | clear - RB; lia |exact TV| rewrite Uh; clear - HB; nia]. }
  destruct (Nat.even i) eqn:IE.
  + right. split; [exact PC|].
    pose proof (cond_ge _ _ _ (has_cond_ok segs E (EL i) ms _ HS GC)) as C.
    rewrite SS, PV in C. split; [unfold accepts_z, need_z; unfold B3 in C; clear - CW CH C; lia|].
    exists (B3 w). split; [exact TV|]. split; [scalar_lia|]. split; [clear - C; nia|]. split; [exact RB|exact HB].
  + left. split; [exact PC|].
    pose proof (cond_lt _ _ _ (has_cond_ok segs E (EL i) ms _ HS GC)) as C.
    rewrite SS, PV in C. unfold accepts_z, need_z. unfold B3 in C. clear - C; lia.
- assert (IS : (8 <= i < 10)%nat) by (apply Nat.ltb_ge in IX; clear - IX Ri; lia).
  destruct (selected_guards i IS) as [GM GP].
  pose proof (cond_eq_ok _ _ _ (has_cond_ok segs E (EL i) ms _ HS GM)) as RM.
  assert (MOD : sz mod ht = 0).
  { apply (f_equal (@bv_unsigned 64)) in RM. rewrite ZBr.u_den, rem_val in RM by (rewrite ?Us, ?Uh; clear - Rs CH Rh; lia).
    rewrite Us, Uh in RM. rewrite zc_small in RM by (pose proof (Z.mod_pos_bound sz ht ltac:(clear - CH; lia)); clear - H Rh; lia).
    exact RM. }
  assert (QP : ht * (sz / ht) = sz) by (pose proof (Z.div_mod sz ht ltac:(clear - CH; lia)); clear - H MOD; nia).
  assert (Q : 0 <= sz / ht <= sz).
  { split; [apply Z.div_pos | apply Z.div_le_upper_bound]; clear - Rs CH; nia. }
  pose proof (cond_ge _ _ _ (has_cond_ok segs E (EL i) ms _ HS GP)) as C3.
  assert (T8 : bv_signed (sv_denot E thr_t) = 8 * w).
  { rewrite zden_ok. unfold thr_t. cbn [zden]. rewrite Z.add_0_r, zc_u. rewrite Uw.
    unfold zalu64, zalu_raw. rewrite (zc_small w) by (clear - Rw; lia).
    change (zcanon (zcanon 3)) with 3. change (Z.land 3 63) with 3.
    rewrite Z.shiftl_mul_pow2 by scalar_lia. change (2 ^ 3) with 8. rewrite zc_small by (clear - Rw; lia).
    rewrite sgn_lit by (clear - Rw; lia). ring. }
  rewrite T8, cmp_val in C3 by (rewrite ?Us, ?Uh; clear - Rs CH Rh; lia). rewrite Us, Uh in C3.
  pose proof (wrap32_le (3 * (sz / ht)) ltac:(clear - Q; lia)) as LE.
  assert (BQ : B3 w <= sz / ht) by (unfold B3; apply Z.div_le_upper_bound; clear - C3 LE; lia).
  assert (TV : zden E (strideT i) = sz / ht).
  { unfold strideT. rewrite IX. rewrite sel_val by (rewrite ?Us, ?Uh; clear - Rs CH Rh; lia). rewrite Us, Uh. reflexivity. }
  assert (PV : bv_signed (sv_denot E (prodT (strideT i))) = sz).
  { rewrite (prod_val E (strideT i) (sz / ht)); [rewrite Uh; clear - QP; nia| rewrite Uh; clear - CH Rh; lia|clear - Q Rs; lia|exact TV|rewrite Uh; clear - QP Rs; nia]. }
  destruct (Nat.even i) eqn:IE.
  + right. split; [exact PC|]. split.
    * unfold accepts_z, need_z. unfold B3 in BQ. clear - CW CH BQ QP; nia.
    * exists (sz / ht). split; [exact TV|]. split; [exact BQ|]. split; [clear - QP; nia|].
      split; [clear - RB BQ Q Rs; lia|clear - QP Rs; nia].
  + exfalso.
    pose proof (cond_lt _ _ _ (has_cond_ok segs E (EL i) ms _ HS GC)) as C. rewrite SS, PV in C. clear - C; lia.
Qed.
End proof.

(* The normalization agrees with the existing scalar accept_iff theorem. *)
Lemma acceptance_iff_machine : forall t w ht sz, dom w ht sz ->
 (sw32 (ht * stride_m t w ht sz) <= sz <-> accepts_z w ht sz).
Proof.
intros t w ht sz D. rewrite (accept_iff t w ht sz D).
unfold accepts_z, need_z. destruct D as [W [H _]]. unfold B3. clear - W H; lia.
Qed.

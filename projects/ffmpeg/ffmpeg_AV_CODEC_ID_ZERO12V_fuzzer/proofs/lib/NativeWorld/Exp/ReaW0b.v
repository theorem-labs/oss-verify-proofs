(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation ERRNO2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.ERRNO2 native_image_ctx) (only parsing).
Local Notation ERRNO2_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW07.ERRNO2_val native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.HW native_image_ctx) (only parsing).
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW06.M native_image_ctx) (only parsing).
Local Notation S10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S10 native_image_ctx) (only parsing).
Local Notation S2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2 native_image_ctx) (only parsing).
Local Notation S2_mem := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2_mem native_image_ctx) (only parsing).
Local Notation S2no := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2no native_image_ctx) (only parsing).
Local Notation S4 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S4 native_image_ctx) (only parsing).
Local Notation S8 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S8 native_image_ctx) (only parsing).
Local Notation in_img1_img := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img native_image_ctx) (only parsing).
Local Notation nat_to_reg_ridx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg_ridx native_image_ctx) (only parsing).
Local Notation source_img_equiv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.source_img_equiv native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ReaW0b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require NativeSuffix.
(* Rea port: copied from omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/YW0b.v for ANULL, module paths changed. *)



From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YP0n YM06 YK0s YM02 YK1j YK1a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0a YO0b YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW01 ReaW00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25 YN26 YN28.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0d YN07.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma rdn_of_present : forall (m : word -> option byte) n a,
(forall i, 0 <= i < Z.of_nat n -> present m (a + i)) -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
exists bs, rdn src0segs m (Z_to_bv 64 a) n = Some bs /\ length bs = n.
Proof.
intros m n. induction n as [|n IH]; intros a Hp Ha Hnw.
- exists []. split; reflexivity.
- destruct (Hp 0 ltac:(lia)) as [b Hb]. rewrite Z.add_0_r in Hb.
destruct (IH (a + 1)) as (bs & Hbs & Hlen); [intros i Hi; replace (a + 1 + i) with (a + (1 + i)) by lia; apply Hp; lia | lia | lia |].
exists (b :: bs). split; [|cbn; lia]. cbn [rdn]. rewrite Hb.
replace (Z_to_bv 64 a + 1)%bv with (Z_to_bv 64 (a + 1)); [rewrite Hbs; reflexivity|].
apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap.
change (bv_unsigned 1) with 1. rewrite <- Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma store_ok_of_present : forall (m : word -> option byte) n a,
(forall i, 0 <= i < Z.of_nat n -> present m (a + i)) -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
store_ok src0segs m (Z_to_bv 64 a) n = true.
Proof.
intros m n a Hp Ha Hnw. destruct n as [|n']; [reflexivity|].
apply store_ok_of_all; [rewrite lit64_small by lia; lia|].
intros x Hx. rewrite lit64_small in Hx by lia.
destruct (Hp (bv_unsigned x - a) ltac:(lia)) as [b Hb]. replace (a + (bv_unsigned x - a)) with (bv_unsigned x) in Hb by lia.
rewrite Z_to_bv_bv_unsigned in Hb. unfold wview. rewrite Hb. discriminate.
Qed.
Lemma same_byte_views2 m m' x : m' (Z_to_bv 64 x) = m (Z_to_bv 64 x) ->
mbyte src0segs m' x = mbyte src0segs m x /\ (writable_at src0segs m x <-> writable_at src0segs m' x).
Proof. intros E. unfold mbyte, writable_at, wview. rewrite E. tauto. Qed.
Lemma present_same m m' x : m' (Z_to_bv 64 x) = m (Z_to_bv 64 x) -> present m x -> present m' x.
Proof. intros E [b Hb]. exists b. rewrite E. exact Hb. Qed.
Lemma writable_same2 m m' x : m' (Z_to_bv 64 x) = m (Z_to_bv 64 x) -> writable_at src0segs m x -> writable_at src0segs m' x.
Proof. intros E. apply (proj1 (proj2 (same_byte_views2 m m' x E))). Qed.
Lemma src0_img_range a : in_img src0_msyms a -> in_img1 a.
Proof.
intro H. apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ReaW0b.src0_img_range a). apply (proj1 (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.source_img_equiv native_image_ctx a)). exact H.
Qed.
Lemma writable_off_img_present2 m a : 0 <= a < 2 ^ 64 -> ~ in_img1 a -> writable_at src0segs m a -> present m a.
Proof.
intros Ha Hni Hw. exact (NativeSuffix.native_writable_off_img_present nri_input nri_sp nri_mbase m a Ha Hni Hw).
Qed.
Lemma src0_errno_img x : ERRNO2 <= x < ERRNO2 + 4 -> in_img src0_msyms x.
Proof.
intros Hx. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1.
rewrite ERRNO2_val in Hx. unfold src0_tp in Hx. lia.
Qed.
Lemma src0_errno_not_footprint : forall L A mem md x,
MRc src0_msyms L A mem md -> ERRNO2 <= x < ERRNO2 + 4 -> ~ in_footprint L A x.
Proof.
intros L A mem md x M Hx (rg & Hrg & Hin).
destruct (In_footprint_inv A rg Hrg) as [-> | [(ar & Har & ->) | (k & r & Hr & Hk & Hl & ->)]]; cbn [fst snd loc_addr] in Hin.
- rewrite (mc_ctx _ _ _ _ _ M) in Hin. cbn in Hin. rewrite ERRNO2_val in Hx. unfold CTX_SIZE, src0_D_malloc_context, src0_tp in *. lia.
- destruct (inv_areas (mc_wf _ _ _ _ _ M)) as (_ & Hareas & _).
destruct (Hareas ar Har) as (r & o & rg & -> & _ & Ho & Hr & Hl & Hlen & _). cbn [loc_addr] in Hin.
destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ M) r rg Hr Hl) as (_ & _ & _ & Himg).
apply (Himg x); [unfold PGSZ in *; lia|]. apply src0_errno_img. exact Hx.
- destruct (lg_placed _ _ _ _ (mc_ledger _ _ _ _ _ M) k r Hr Hl) as (_ & _ & _ & Himg).
apply (Himg x); [lia|]. apply src0_errno_img. exact Hx.
Qed.
Lemma src0_errno_not_owned : forall L A mem md x,
MRc src0_msyms L A mem md -> ERRNO2 <= x < ERRNO2 + 4 -> ~ owned src0_msyms L A x.
Proof.
intros L A mem md x M Hx [[Hfp Hnb] | Hs].
- exact (src0_errno_not_footprint L A mem md x M Hx Hfp).
- unfold static_owned in Hs. cbn in Hs. rewrite ERRNO2_val in Hx. unfold src0_tp, src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard,
src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes, src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock in *. lia.
Qed.
Lemma init_done_of_block : forall A b, WF A -> In b (user_blocks A) -> st_init_done A = true.
Proof.
intros A b HW Hin. destruct (st_init_done A) eqn:E; [reflexivity|]. exfalso.
destruct HW as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinit) & _).
destruct (Hinit E) as (Hm & _). unfold user_blocks, used_metas in Hin. rewrite Hm in Hin. cbn in Hin. exact Hin.
Qed.
Lemma fetch_realloc_ret : fetch_word src0segs (Z_to_bv 64 REALLOC_RET) = Some (0x00008067%bv : bv 32).
Proof. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma decode_ret : decode_any (0x00008067%bv : bv 32) = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl_bv. Qed.
Lemma SR_realloc_ret E ss ms md Q :
st_ok src0segs E ss ms -> ss_resv ss = None -> ss_pc ss = REALLOC_RET ->
sr_get (ss_regs ss) 1 = SOff 1 0 -> Hoare.ret_ok (ew E 1) ->
m_halted md = None -> m_vm_lazy md = [] ->
Q (mkCfg (mkst (ms_regs ms) (ew E 1) (ms_mem ms) (seg_rom src0segs)) md) ->
SR src0segs (mkCfg ms md) Q.
Proof.
intros HS Hrv Hpc Hra Hret Hh Hlz HQ.
pose proof (st_ok_reg src0segs E ss ms 1 HS) as R1. rewrite Hra in R1. cbn [sv_denot] in R1.
rewrite Z.add_0_r, Z_to_bv_bv_unsigned in R1.
rewrite (st_ok_mkst src0segs E ss ms HS Hrv). rewrite Hpc.
eapply SR_step; [exact Hh | exact Hlz | reflexivity | |].
- eapply step_jalr_x0; [apply fetch_realloc_ret | reflexivity | apply decode_ret | exact R1].
- cbn [ms_regs ms_mem mkst]. change (bv_signed (0%bv : bv 12)) with 0. unfold Hoare.ret_ok in Hret. rewrite Hret.
apply SR_ret. exact HQ.
Qed.
Lemma Z_to_bv5_nat_to_reg r : 0 <= r < 32 -> Z_to_bv 5 r = nat_to_reg (Z.to_nat r).
Proof.
intros Hr. rewrite <- (nat_to_reg_ridx (Z_to_bv 5 r)). f_equal. f_equal.
rewrite Z_to_bv_unsigned. rewrite bv_wrap_small; [reflexivity|]. change (bv_modulus 5) with 32. lia.
Qed.
Lemma callee_saved_cases r : callee_saved r ->
0 <= r < 32 /\ In (Z.to_nat r) [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Proof.
intros Hr. unfold callee_saved in Hr. split; [lia|].
destruct Hr as [->|[->|[->|[->|[->|Hr]]]]]; [cbn; tauto | cbn; tauto | cbn; tauto | cbn; tauto | cbn; tauto |].
assert (H : (18 <= Z.to_nat r <= 27)%nat) by lia. revert H. generalize (Z.to_nat r) as m. intros m H.
do 18 (destruct m as [|m]; [lia|]).
do 10 (destruct m as [|m]; [cbn; tauto|]). lia.
Qed.
Lemma skel_S2 : forall r, skeleton (ss_mem (S2 r)) = skeleton (entry_mem r).
Proof. intros r. rewrite S2_mem. destruct r; reflexivity. Qed.

Lemma mem_S2no : forall r e, ss_mem (S2no r e) = ss_mem (S2 r).
Proof.
intros r e. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW0e.S2no. rewrite S2_mem. destruct r; vm_compute; reflexivity. Qed.
Lemma wr_entry : forall E r x, in_wrange E (entry_mem r) x ->
(base_val E (Some aSP) - 8256 <= x < base_val E (Some aSP)) \/ (base_val E (Some aTP) - 164 <= x < base_val E (Some aTP) - 160).
Proof.
intros E r x (rg & Hin & Hx). unfold entry_mem in Hin. apply in_app_iff in Hin as [Hin|Hin].
- destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];
cbn [r_base r_wlo r_whi reg_hdr0 reg_grp reg_meta0 reg_area reg_ctx reg_nl reg_stkR reg_got reg_guard reg_errnoR] in Hx; lia.
- assert (H0 : r_wlo rg = 0 /\ r_whi rg = 0).
{ destruct r; cbn [r_mem] in Hin;
repeat (destruct Hin as [<-|Hin]; [split; reflexivity|]); destruct Hin. }
lia.
Qed.
Lemma wr_after : forall E x, in_wrange E after_memR x -> base_val E (Some aSP) - 8256 <= x < base_val E (Some aSP).
Proof. intros E x (rg & [<-|[]] & Hx). cbn [r_base r_wlo r_whi] in Hx. lia. Qed.
Lemma S4_view2 : forall r e, e = 12 \/ e = 22 -> view [19; 20; 21; 22]%nat (S4 r e) = [SOff aB16 0; SLit 4095; SOff aP 0; SOff aN 0].
Proof. intros r e [-> | ->]; destruct r; vm_compute; reflexivity. Qed.
Lemma S8_view2 : view [19; 20; 21; 22]%nat S8 = [SOff aB16 0; SLit 4095; SOff aP 0; SOff aN 0].
Proof. vm_compute. reflexivity. Qed.
Lemma S10_view2 : view [19; 20; 21; 22]%nat S10 = [SOff aB16 0; SLit 4095; SOff aP 0; SOff aN 0].
Proof. vm_compute. reflexivity. Qed.
Lemma app_mid_cases {T} (x y : T) : forall l1 l2 k1 k2,
l1 ++ x :: l2 = k1 ++ y :: k2 -> x <> y ->
(exists u, k1 = l1 ++ x :: u /\ l2 = u ++ y :: k2) \/ (exists u, l1 = k1 ++ y :: u /\ k2 = u ++ x :: l2).
Proof.
induction l1 as [|a l1 IH]; intros l2 k1 k2 H Hne.
- destruct k1 as [|b k1]; cbn in H.
+ injection H as -> ->. exfalso. exact (Hne eq_refl).
+ injection H as -> ->. left. exists k1. auto.
- destruct k1 as [|b k1]; cbn in H.
+ injection H as -> <-. right. exists l1. auto.
+ injection H as -> H. destruct (IH l2 k1 k2 H Hne) as [(u & -> & ->) | (u & -> & ->)].
* left. exists u. auto.
* right. exists u. auto.
Qed.
Lemma with_vmmaps_twice : forall v1 v2 md, with_vmmaps v2 (with_vmmaps v1 md) = with_vmmaps v2 md.
Proof. intros v1 v2 md. destruct md. reflexivity. Qed.
End c.

End NativeWorldImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ReaW0b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.RunSegmentsPrototype Require NativeSuffix.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YP0n YM06 YK0s YM02 YK1j YK1a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0a YO0b YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0i YO0f YO0g YO0w YO0s YO0u YO15 YO10 YO0t YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03 YN02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW01 ReaW00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b YN25 YN26 YN28.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaW03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaW0e ReaW06 ReaW07 ReaW0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0d YN07.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

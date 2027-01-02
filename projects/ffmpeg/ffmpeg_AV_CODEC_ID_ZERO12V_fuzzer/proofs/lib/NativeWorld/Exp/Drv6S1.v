From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation wr_region_okb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb native_image_ctx) (only parsing).
(* Drv6: the ghost heap with exact sizes gbx E gs (each size term's value) against the checker's lower bounds
   gbL G gs, and monotonicity of every check that reads block sizes (block_sep_check, wr_checkb, call_frame_check,
   slot_avoid_check, site_check_k / site_check_ks / site_check, free_check): a check that passes with smaller sizes
   passes with larger ones.  Also: a writable block region may be shrunk (mem_ok_shrink). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YN2j.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv5Defs Drv5Lem Drv6Defs Drv6S0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition gbx (E : env) (gs : list (nat * sv)) : list (nat * Z) := map (fun p => (fst p, U E (snd p))) gs.
Definition le_gb (l x : list (nat * Z)) : Prop := Forall2 (fun a b => fst a = fst b /\ snd a <= snd b) l x.

Lemma gbL_le : forall E G gs, facts_ok E G -> le_gb (gbL G gs) (gbx E gs).
Proof.
intros E G gs HG. induction gs as [|[a s] gs IH]; constructor; [|exact IH]. cbn. split; [reflexivity|]. apply lo_of_le. exact HG.
Qed.
Lemma le_gb_refl : forall l, le_gb l l.
Proof. induction l; constructor; [split; lia | assumption]. Qed.

Definition osz_le (a b : option Z) : Prop := match a, b with Some x, Some y => x <= y | None, None => True | _, _ => False end.
Lemma blk_size_le : forall l x n, le_gb l x -> osz_le (blk_size l n) (blk_size x n).
Proof.
intros l x n H. induction H as [|[a s] [b t] l x [E1 E2] H IH]; cbn [blk_size]; [exact I|]. cbn in E1, E2. subst b.
destruct (Nat.eqb a n); [exact E2 | exact IH].
Qed.
Lemma le_gb_drop : forall kb l x, le_gb l x -> le_gb (drop_gb kb l) (drop_gb kb x).
Proof.
intros kb l x H. induction H as [|[a s] [b t] l x [E1 E2] H IH]; cbn; [constructor|]. cbn in E1, E2. subst b.
destruct (negb (Nat.eqb a kb)); [constructor; [split; cbn; lia | exact IH] | exact IH].
Qed.
Lemma le_gb_cons : forall a s t l x, s <= t -> le_gb l x -> le_gb ((a, s) :: l) ((a, t) :: x).
Proof. intros. constructor; [split; cbn; lia | assumption]. Qed.

Ltac osz H l x n := pose proof (blk_size_le l x n H) as ?Ho;
  destruct (blk_size l n), (blk_size x n); cbn [osz_le] in *; try contradiction.

Section mono.
Variables l x : list (nat * Z).
Hypothesis H : le_gb l x.

Lemma block_sep_check_mono : forall G rs, block_sep_check B G l rs = true -> block_sep_check B G x rs = true.
Proof.
intros G rs Hc. unfold block_sep_check in *. rewrite forallb_forall in *. intros r Hr. specialize (Hc r Hr).
destruct (r_base r) as [n|]; [|exact Hc]. osz H l x n; [|exact Hc].
repeat rewrite andb_true_iff, ?Z.leb_le in *. lia.
Qed.
Lemma wr_checkb_mono : forall G keep rs, wr_checkb G keep l rs = true -> wr_checkb G keep x rs = true.
Proof.
intros G keep rs Hc. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb in *. apply andb_prop in Hc as [Hc1 Hc]. rewrite Hc1. cbn.
rewrite forallb_forall in *. intros r Hr. specialize (Hc r Hr). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_region_okb in *.
apply orb_prop in Hc as [Hc|Hc]; [rewrite Hc; reflexivity|]. apply orb_true_intro. right.
destruct (r_base r) as [n|]; [|discriminate]. osz H l x n; [|discriminate].
repeat rewrite andb_true_iff, ?Z.leb_le in *. lia.
Qed.
Lemma call_frame_check_mono : forall G sp stk keep wnew rs,
  call_frame_check G sp stk keep wnew l rs = true -> call_frame_check G sp stk keep wnew x rs = true.
Proof.
intros G sp stk keep wnew rs Hc. unfold call_frame_check in *. apply andb_prop in Hc as [Hc Hs].
apply andb_prop in Hc as [Hh Hc]. rewrite Hs, andb_true_r. apply andb_true_intro. split.
- apply existsb_exists in Hh as (r & Hr & Hh). apply existsb_exists. exists r. split; [exact Hr|].
  unfold scratch_home in *. osz H l x 0%nat; [rewrite andb_false_r in Hh; discriminate | exact Hh].
- rewrite forallb_forall in *. intros r Hr. specialize (Hc r Hr). unfold region_call_ok in *.
  destruct (r_base r) as [n|]; [|exact Hc]. osz H l x n; [|exact Hc].
  repeat rewrite ?andb_true_iff, ?orb_true_iff, ?Z.leb_le in *. lia.
Qed.
Lemma slot_avoid_check_mono : forall G slot rs, slot_avoid_check G l slot rs = true -> slot_avoid_check G x slot rs = true.
Proof.
intros G slot rs Hc. unfold slot_avoid_check in *. rewrite forallb_forall in *. intros r Hr. specialize (Hc r Hr).
unfold slot_region_avoid in *. destruct (r_base r) as [n|]; [|exact Hc]. destruct (Nat.eqb n 0); [exact Hc|].
osz H l x n; [|discriminate]. repeat rewrite andb_true_iff, ?Z.leb_le, ?Z.ltb_lt in *. lia.
Qed.
Lemma site_check_k_mono : forall stk ss pc ra sp keep k l1,
  site_check_k B stk ss pc ra sp keep l k l1 = true -> site_check_k B stk ss pc ra sp keep x k l1 = true.
Proof.
intros stk ss pc ra sp keep k l1 Hc. unfold site_check_k in *. apply andb_prop in Hc as [Hc Hf].
rewrite Hc. cbn. exact (call_frame_check_mono _ _ _ _ _ _ Hf).
Qed.
Lemma site_check_ks_mono : forall ss pc ra sp slot keep k l0 l1,
  site_check_ks B ss pc ra sp slot keep l k l0 l1 = true -> site_check_ks B ss pc ra sp slot keep x k l0 l1 = true.
Proof.
intros ss pc ra sp slot keep k l0 l1 Hc. unfold site_check_ks in *. repeat rewrite andb_true_iff in *.
repeat match goal with Hx : _ /\ _ |- _ => destruct Hx end.
repeat split; first [assumption | eapply site_check_k_mono; eassumption | eapply call_frame_check_mono; eassumption
  | eapply slot_avoid_check_mono; eassumption].
Qed.
Lemma site_check_mono : forall ss pc ra sp keep k l1,
  site_check_hw B ss pc ra sp keep l k l1 = true -> site_check_hw B ss pc ra sp keep x k l1 = true.
Proof.
intros ss pc ra sp keep k l1 Hc. unfold site_check_hw in *. apply andb_prop in Hc as [Hc Hf].
rewrite Hc. cbn. exact (call_frame_check_mono _ _ _ _ _ _ Hf).
Qed.
End mono.

Lemma free_check_mono : forall l x s fi k, le_gb l x -> free_check s fi k l = true -> free_check s fi k x = true.
Proof.
intros l x s fi k H Hc. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in *. repeat rewrite andb_true_iff in *.
destruct Hc as (((Hb & Hs) & Hr) & Hk). split; [split; [split|] |]; try assumption.
- osz H l x (fi_kb fi); [reflexivity | discriminate].
- exact (site_check_mono _ _ (le_gb_drop _ _ _ H) _ _ _ _ _ _ _ Hs).
Qed.

(* gbx under an env change that keeps the size terms' atoms *)
Definition gs_atoms_lt (k : nat) (gs : list (nat * sv)) : bool := forallb (fun p => sv_atoms_lt k (snd p)) gs.
Lemma gbx_agree : forall k E E' gs, env_agree k E E' -> gs_atoms_lt k gs = true -> gbx E' gs = gbx E gs.
Proof.
intros k E E' gs HA H. induction gs as [|[a s] gs IH]; [reflexivity|]. cbn in H |- *. apply andb_prop in H as [H1 H2].
f_equal; [| exact (IH H2)]. f_equal. unfold U. rewrite (sv_denot_agree k E E' s HA H1). reflexivity.
Qed.
Lemma gs_atoms_lt_mono : forall k k' gs, (k <= k')%nat -> gs_atoms_lt k gs = true -> gs_atoms_lt k' gs = true.
Proof.
intros k k' gs Hk H. unfold gs_atoms_lt in *. rewrite forallb_forall in *. intros p Hp. exact (sv_atoms_lt_mono k k' _ Hk (H p Hp)).
Qed.
Lemma gbx_drop : forall E kb gs, gbx E (drop_gs kb gs) = drop_gb kb (gbx E gs).
Proof. intros E kb gs. induction gs as [|[a s] gs IH]; cbn; [reflexivity|]. destruct (negb (Nat.eqb a kb)); cbn; [f_equal|]; exact IH. Qed.
Lemma gs_atoms_drop : forall k kb gs, gs_atoms_lt k gs = true -> gs_atoms_lt k (drop_gs kb gs) = true.
Proof.
intros k kb gs H. unfold gs_atoms_lt, drop_gs in *. rewrite forallb_forall in *. intros p Hp.
apply filter_In in Hp as [Hp _]. exact (H p Hp).
Qed.
Lemma gsz_gbx : forall E gs n s, gsz gs n = Some s -> blk_size (gbx E gs) n = Some (U E s).
Proof.
intros E gs n s H. unfold gsz in H. induction gs as [|[a t] gs IH]; cbn in H |- *; [discriminate|].
destruct (Nat.eqb a n); [injection H as ->; reflexivity | exact (IH H)].
Qed.

(* shrinking a writable block region *)
Lemma submem_refl : forall rs, submem rs rs.
Proof.
induction rs as [|r rs IH]; constructor; [|exact IH]. unfold subregion.
split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [right; lia | auto].
Qed.
Lemma mem_ok_shrink : forall segs E m n sz lo cs rs,
  mem_ok segs E m (wblock_region n sz cs :: rs) -> 0 <= lo <= sz ->
  forallb (chunk_inside (wblock_region n lo cs)) cs = true ->
  mem_ok segs E m (wblock_region n lo cs :: rs).
Proof.
intros segs E m n sz lo cs rs H Hlo Hci.
apply (mem_ok_sub segs E m (wblock_region n sz cs :: rs)); [| | exact H].
- apply submem_keep; [|apply submem_refl]. unfold subregion, wblock_region; cbn.
  split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [right; lia | auto].
- destruct H as (Hwf & _). cbn [regions_wf] in Hwf |- *. apply andb_prop in Hwf as [_ Hwf]. rewrite Hwf, andb_true_r.
  unfold region_wf, wblock_region in *; cbn [YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks] in *. rewrite Hci, andb_true_r.
  apply andb_true_intro; split; [apply Z.leb_le; lia|]. apply orb_true_intro; right.
  apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Print Assumptions block_sep_check_mono.
Print Assumptions site_check_ks_mono.
Print Assumptions free_check_mono.
Print Assumptions mem_ok_shrink.

End NativeWorldImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YN2j.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv5Defs Drv5Lem Drv6Defs Drv6S0.
Import ListNotations.
Open Scope Z_scope.
Ltac osz H l x n := pose proof (blk_size_le l x n H) as ?Ho;
  destruct (blk_size l n), (blk_size x n); cbn [osz_le] in *; try contradiction.

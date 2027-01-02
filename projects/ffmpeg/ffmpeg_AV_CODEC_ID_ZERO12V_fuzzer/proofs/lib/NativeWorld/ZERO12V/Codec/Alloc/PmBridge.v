(* Experiment 14: posix_memalign(res, 16, n) as an FnForm2 contract.
   pm_leaf / pm16_realizes_all are the root's own definitions (NativeWorld.Exp.PmGlue / AlBig4, imported, not copied).
   The result slot res lies in the CALLER's frame, above the callee's sp.  The driver-level precondition for that is
   spZ regs <= res.  An scontract precondition sees only the heap view, but the contract's footprint sc_fp is checked
   against the callee's scratch area [sp - stk, sp) by to_fc.  Declaring the footprint to be [res, 2^64) therefore
   states exactly "res is at or above the callee's sp" (pm_sp_le): no extension of FnForm2 is needed. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlPre PmPre PmGlue AlBig4.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Import ListNotations.
Open Scope Z_scope.

Section c. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.
(* success under the harness resource bound: the posix_memalign analogue of YO0o.malloc_SR_res *)
Theorem pm_SR_res : forall pc repl, pm16_realizes_all B MR pc repl ->
  forall L A regs mem md n res b,
  call_pre_k B MR PM_STACK L A regs mem md ->
  getr regs 10 = Z_to_bv 64 res -> getr regs 11 = Z_to_bv 64 16 -> getr regs 12 = Z_to_bv 64 n ->
  0 < n < 2 ^ 62 -> spZ regs <= res -> res + 8 <= 2 ^ 64 ->
  (forall i, 0 <= i < 8 -> writable_at segs mem (res + i)) ->
  (forall i, 0 <= i < 4 -> mbyte segs mem (repl + i) = Some (Z_to_bv 8 0)) ->
  res_ok A b -> room b n ->
  SR segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
    (fun c' => exists p A' tr, cpath04 (malloc n A) tr (Some p, A') /\ pm_leaf B MR L A regs mem md n res (Some p, A') c' /\ res_ok A' (rb_malloc b n)).
Proof.
intros pc repl PMR L A regs mem md n res b Hpre H10 H11 H12 Hn Hsp Hr8 Hw Hrepl HR HRm.
assert (HW : WF A) by (destruct Hpre as (_ & HW & _); exact HW).
eapply SR_mono; [apply (mreal_SR04 segs _ _ _ (PMR L A regs mem md n res Hpre H10 H11 H12 Hn Hsp Hr8 Hw Hrepl)); [apply malloc_safe; [exact HW | lia] | exact (malloc_ok04_res A b n HW HR HRm)]|].
intros c' ([r A'] & tr & Hp & HL). destruct (malloc_leaf04_res A b n tr r A' HW HR HRm Hp) as [[p ->] HR'].
exists p, A', tr. auto.
Qed.
End c.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Hypothesis PMR : forall fx : PropExec.FPState, @pm16_realizes_all fx rc B MR PM_ENTRY REPL.
Lemma SEGSp : ms_segs B = zsegs. Proof. reflexivity. Qed.
Hypothesis IMG_rng : forall a, in_img B a -> 0 <= a < 2 ^ 64.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).

(* ---------- the FnForm2 contract ---------- *)
(* the footprint "everything from res upward": disjoint from the callee's scratch area iff sp <= res *)
Definition pm_fp (res : Z) : Z -> Prop := fun x => res <= x < 2 ^ 64.
Lemma pm_sp_le : forall stk regs res, 0 < stk -> 0 <= res < 2 ^ 64 -> spZ regs < 2 ^ 64 ->
  (forall x, pm_fp res x -> ~ scratch_k B stk regs x) -> spZ regs <= res.
Proof.
intros stk regs res Hs Hr Hsp H. destruct (Z_le_gt_dec (spZ regs) res) as [Hle|Hgt]; [exact Hle|].
exfalso. apply (H (Z.max res (spZ regs - stk))); [unfold pm_fp; lia | left; lia].
Qed.

Definition S_posix_memalign : scontract (Z * Z * rbound) :=
  SC PM_STACK (fun a => let '(res, n, _) := a in [res; 16; n]) (fun _ a x => let '(res, _, _) := a in pm_fp res x)
     (fun h a => let '(res, n, b) := a in
        0 < n < 2 ^ 62 /\ 0 <= res /\ res + 8 <= 2 ^ 64 /\
        (forall i, 0 <= i < 8 -> writable_at zsegs (h_mem h) (res + i)) /\
        (forall i, 0 <= i < 4 -> mbyte zsegs (h_mem h) (REPL + i) = Some (Z_to_bv 8 0)) /\
        res_ok (h_A h) b /\ room b n)
     (fun h a h' r => let '(res, n, b) := a in exists p l1 l2,
        user_blocks (h_A h') = l1 ++ (p, n) :: l2 /\ user_blocks (h_A h) = l1 ++ l2 /\
        r = 0 /\ ptr_addr (h_L h') p <> 0 /\ res_ok (h_A h') (rb_malloc b n) /\
        hframe (rng res 8) (fun _ => False) h h' /\
        word_mem zsegs (h_mem h') res (ptr_addr (h_L h') p) /\
        (forall x, res <= x < res + 8 -> writable_at zsegs (h_mem h') x) /\
        (allzero_block (h_A h') p = true -> forall i, 0 <= i < n -> mbyte zsegs (h_mem h') (ptr_addr (h_L h') p + i) = Some (Z_to_bv 8 0)) /\
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep (h_A h) p n (h_A h'))
     s_noexit.

Theorem pm_holds : s_holds API S_posix_memalign PM_ENTRY.
Proof.
intros [fx L A regs mem md] [[res n] b] ((Hfrm & Harg & Hcp) & Hfp & (Hn & Hres0 & Hres8 & Hwres & Hrepl & HR & HRm)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_posix_memalign] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 res).
{ specialize (Harg 0%nat res eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
assert (H11 : getr regs 11 = Z_to_bv 64 16).
{ specialize (Harg 1%nat 16 eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
assert (H12 : getr regs 12 = Z_to_bv 64 n).
{ specialize (Harg 2%nat n eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
assert (Hsple : spZ regs <= res).
{ apply (pm_sp_le PM_STACK regs res); [unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia | lia | lia | exact Hfp]. }
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
pose proof (@pm_SR_res fx rc B MR PM_ENTRY REPL (PMR fx) L A regs mem md n res b Hcp H10 H11 H12 Hn Hsple Hres8) as K.
rewrite SEGSp in K. specialize (K Hwres Hrepl HR HRm).
eapply SR_mono; [exact K|].
intros c' (p & A' & tr & Hcp' & (L' & regs' & mem' & md' & -> & Hpost & (H10' & Hnz & Hbl & Hz & Hwm & Hww)) & HR').
rewrite SEGSp in *. cbn [fst snd] in *.
destruct Hpost as (HMR' & HWF' & Hbd' & Hlay & Hadr & Hpres & Hvm & Hmem & Hblk & Hscr).
change (ms_segs B) with zsegs in Hmem, Hblk, Hscr, Hz, Hwm, Hww.
pose proof YM05.alloc_ceiling_val as ACV.
set (sp := spZ regs) in *.
set (scb := fun a => ((sp - PM_STACK <=? a) && (a <? sp)) || ((errno_addr B <=? a) && (a <? errno_addr B + 4))).
assert (SCB : forall a, scb a = false -> ~ scratch_k B PM_STACK regs a).
{ intros a Hb Hc. unfold scb in Hb. unfold scratch_k in Hc. fold sp in Hc.
  destruct Hc as [Hc|Hc]; [assert (Q : (sp - PM_STACK <=? a) && (a <? sp) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)
                          | assert (Q : (errno_addr B <=? a) && (a <? errno_addr B + 4) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)];
    rewrite Q in Hb; [discriminate | rewrite orb_true_r in Hb; discriminate]. }
assert (SCB' : forall a, ~ scratch_k B PM_STACK regs a -> scb a = false).
{ intros a Hn0. unfold scb. destruct ((sp - PM_STACK <=? a) && (a <? sp)) eqn:Q1; [apply andb_prop in Q1 as [Q1 Q2]; apply Z.leb_le in Q1; apply Z.ltb_lt in Q2;
    exfalso; apply Hn0; left; fold sp; lia|].
  destruct ((errno_addr B <=? a) && (a <? errno_addr B + 4)) eqn:Q3; [apply andb_prop in Q3 as [Q3 Q4]; apply Z.leb_le in Q3; apply Z.ltb_lt in Q4;
    exfalso; apply Hn0; right; lia | reflexivity]. }
set (m' := fun x : word => if scb (bv_unsigned x) then mem x else mem' x).
assert (MI : forall a, 0 <= a < 2 ^ 64 -> scb a = true -> m' (Z_to_bv 64 a) = mem (Z_to_bv 64 a))
  by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
assert (MO : forall a, 0 <= a < 2 ^ 64 -> scb a = false -> m' (Z_to_bv 64 a) = mem' (Z_to_bv 64 a))
  by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
destruct Hbl as (l1 & l2 & E1 & E2).
assert (Ip : In (p, n) (user_blocks A')) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
pose proof (mr_blocks_range B MR (aa_laws API) L' A' mem' md' p n HMR' Ip) as [Rp1 Rp2].
assert (RESo : forall x, res <= x < res + 8 -> scb x = false) by (intros x Hx; apply SCB'; apply Hfp; unfold pm_fp; lia).
exists (FS fx L' A' regs' mem' md'). left. split; [reflexivity|].
split; [split; [split; [exact Hfrm | intros r; reflexivity] | split; [exact Hpres | exact HMR']]|].
split; [exact Hscr|].
exists (HS L' A' m' md'). split.
{ split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros a Ha Hn0. cbn [h_mem s_mem].
  assert (Mx : m' (Z_to_bv 64 a) = mem' (Z_to_bv 64 a)) by exact (MO a Ha (SCB' a Hn0)).
  destruct (mb_eq mem' m' a Mx) as [Q1 Q2]. split; [exact Q1 | exact (iff_sym Q2)]. }
cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs].
change (h_mem (hs (FS fx L A regs mem md))) with mem. change (h_A (hs (FS fx L A regs mem md))) with A.
change (h_L (hs (FS fx L A regs mem md))) with L.
exists p, l1, l2. split; [exact E1|]. split; [exact E2|].
split; [rewrite H10'; apply U64g; lia|]. split; [exact Hnz|]. split; [exact HR'|]. split; [|split; [|split; [|split]]].
- split; [exact HWF'|]. split; [exact Hbd'|]. split; [exact Hlay|]. split; [exact Hadr|]. split; [exact Hvm|]. split.
  + intros a Ha N1 N2 _ Nfp. assert (Hr0 : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (IMG_rng a Ha); lia]).
    destruct (scb a) eqn:Hb.
    * exact (mb_eq mem m' a (MI a Hr0 Hb)).
    * destruct (Hmem a Ha N1 N2 (SCB a Hb) ltac:(cbn [pm_E fst]; exact Nfp)) as [Q1 Q2].
      destruct (mb_eq mem' m' a (MO a Hr0 Hb)) as [Q3 Q4]. cbn [h_mem hs s_mem]. split; [congruence|]. rewrite <- Q4. exact Q2.
  + intros q k i Hq Hq' Hi _. cbn [h_mem h_L h_A hs s_L s_A s_mem] in *. pose proof (mr_blocks_range B MR (aa_laws API) L A mem md q k HMR0 Hq) as [Rq1 Rq2].
    destruct (scb (ptr_addr L q + i)) eqn:Hb.
    * exact (proj1 (mb_eq mem m' (ptr_addr L q + i) (MI (ptr_addr L q + i) ltac:(lia) Hb))).
    * rewrite (proj1 (mb_eq mem' m' (ptr_addr L q + i) (MO (ptr_addr L q + i) ltac:(lia) Hb))). exact (Hblk q k i Hq Hq' Hi).
- intros k Hk. cbn [h_mem]. rewrite (proj1 (mb_eq mem' m' (res + Z.of_nat k) (MO (res + Z.of_nat k) ltac:(lia) (RESo (res + Z.of_nat k) ltac:(lia))))). exact (Hwm k Hk).
- intros x Hx. cbn [h_mem]. apply (proj2 (mb_eq mem' m' x (MO x ltac:(lia) (RESo x Hx)))). exact (Hww x Hx).
- intros Hzb i Hi. cbn [h_mem h_L h_A hs s_L s_A s_mem] in *.
  assert (Nc : scb (ptr_addr L' p + i) = false).
  { apply SCB'. intros Hc. unfold scratch_k in Hc. fold sp in Hc. destruct Hc as [Hc|Hc]; [clear - Hc Hceil Rp2 Hi; lia|].
    exact (ERRNO_blk L' A' mem' md' p n i HMR' Ip Hi Hc). }
  rewrite (proj1 (mb_eq mem' m' (ptr_addr L' p + i) (MO (ptr_addr L' p + i) ltac:(lia) Nc))).
  exact (Hz Hzb i Hi).
- split; [exact HWF'|]. split; [exists tr; exact Hcp'|]. exists l1, l2. split; assumption.
Qed.
End d.
End NativeWorldImage.
Print Assumptions pm_holds.

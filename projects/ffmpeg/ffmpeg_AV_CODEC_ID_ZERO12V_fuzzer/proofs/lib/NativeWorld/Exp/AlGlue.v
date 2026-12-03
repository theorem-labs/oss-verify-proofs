From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Exp5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B_errno := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.B_errno native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation M := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.M native_image_ctx) (only parsing).
Local Notation MX := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.MX native_image_ctx) (only parsing).
Local Notation Mg := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0k.Mg native_image_ctx) (only parsing).
Local Notation POST := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.POST native_image_ctx) (only parsing).
Local Notation auxv_pre_ext := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.auxv_pre_ext native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation malloc_impl_realizes := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Exp5.malloc_impl_realizes native_image_ctx) (only parsing).
Local Notation null_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.null_SR native_image_ctx) (only parsing).
Local Notation pre_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.pre_SR native_image_ctx) (only parsing).
Local Notation src0_img_range := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.src0_img_range native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation suffix_SR := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.suffix_SR native_image_ctx) (only parsing).
(* aligned_alloc(16, n) meets its contract: the entry run (AlPre), malloc's contract at __libc_malloc_impl (Exp5),
   and the two return runs (AlProof for a slot, AlNull for 0), joined. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0i YO0f YK1a YM05 YO0x YO10 YO0u YO0s YO0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a YN1d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Exp5.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull AlPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlCtr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
Lemma mreal_SR_pre {fx : PropExec.FPState} {R} : forall segs (t : itree astate R) c (P : config -> Prop) Q,
  SR segs c P -> (forall c', P c' -> mreal segs c' t Q) -> mreal segs c t Q.
Proof.
intros segs t c P Q H HP. destruct t as [r | q s k | f]; cbn in *.
- eapply SR_bind; [exact H | intros c' Hc'; exact (HP c' Hc')].
- eapply SR_bind; [exact H | intros c' Hc'; exact (HP c' Hc')].
- exact I.
Qed.
Lemma bv5_2 : Z_to_bv 5 2 = (2%bv : bv 5). Proof. apply bv_eq. reflexivity. Qed.
Lemma pres_rest : forall r1 r2, regs_preserved r1 r2 ->
  forall i, In i callee_rest -> getr r2 (nat_to_reg i) = getr r1 (nat_to_reg i).
Proof.
intros r1 r2 P i Hi. unfold callee_rest in Hi. cbn [In] in Hi.
repeat (destruct Hi as [<- | Hi];
  [match goal with |- getr _ (nat_to_reg ?k) = _ =>
     replace (nat_to_reg k) with (Z_to_bv 5 (Z.of_nat k)) by (apply bv_eq; reflexivity);
     apply P; unfold callee_saved; cbn; lia end |]).
destruct Hi.
Qed.
Lemma pres_intro : forall r1 r2,
  getr r2 2 = getr r1 2 -> getr r2 8 = getr r1 8 -> getr r2 9 = getr r1 9 ->
  (forall i, In i callee_rest -> getr r2 (nat_to_reg i) = getr r1 (nat_to_reg i)) -> regs_preserved r1 r2.
Proof.
intros r1 r2 H2 H8 H9 HC r Hr. unfold callee_saved in Hr.
assert (C : forall i, In i callee_rest -> r = Z.of_nat i -> getr r2 (Z_to_bv 5 r) = getr r1 (Z_to_bv 5 r)).
{ intros i Hi ->. replace (Z_to_bv 5 (Z.of_nat i)) with (nat_to_reg i). { apply HC. exact Hi. }
  unfold callee_rest in Hi. cbn [In] in Hi. apply bv_eq.
  repeat (destruct Hi as [<- | Hi]; [reflexivity |]). destruct Hi. }
destruct Hr as [-> | [-> | [-> | [-> | [-> | Hr]]]]].
- replace (Z_to_bv 5 2) with (2%bv : bv 5) by (apply bv_eq; reflexivity). exact H2.
- apply (C 3%nat); [cbn; tauto | reflexivity].
- apply (C 4%nat); [cbn; tauto | reflexivity].
- replace (Z_to_bv 5 8) with (8%bv : bv 5) by (apply bv_eq; reflexivity). exact H8.
- replace (Z_to_bv 5 9) with (9%bv : bv 5) by (apply bv_eq; reflexivity). exact H9.
- assert (E : r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
  match goal with |- getr _ (Z_to_bv 5 ?z) = _ => apply (C (Z.to_nat z)); [cbn; tauto | reflexivity] end.
Qed.
Lemma bytes_frame : forall m m' a v,
  (forall k, (k < 8)%nat -> mbyte src0segs m' (a + Z.of_nat k) = mbyte src0segs m (a + Z.of_nat k)) ->
  bytes_are m a 8 v -> bytes_are m' a 8 v.
Proof. intros m m' a v H Hb k Hk. rewrite H by exact Hk. apply Hb. exact Hk. Qed.
Section g. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Notation B := src0_msyms.
Lemma errno_low : 0 <= errno_addr B /\ errno_addr B + 4 <= CEIL_MIN.
Proof. rewrite B_errno. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma img_low : 0 <= AX_page_ro /\ AX_page_end <= CEIL_MIN.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma libc_low : 0 <= ms_libc B /\ ms_libc B + 16 <= CEIL_MIN.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma ret_ok_AL_RET : Hoare.ret_ok (Z_to_bv 64 AL_RET).
Proof. unfold Hoare.ret_ok. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma post_k : forall L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'',
  call_pre_k B (MRx B) CALLOC_STACK L A regs mem md ->
  spZ regs1 = spZ regs - 32 ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 8192 <= a < spZ regs) ->
     mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)) ->
  (forall a, spZ regs - 8192 <= a < spZ regs -> writable_at src0segs mem1 a) ->
  call_post B (MRx B) L A regs1 mem1 md (fun _ => False) L' A' regs' mem' md' ->
  (forall z, mbyte src0segs mem'' z = mbyte src0segs mem' z) ->
  (forall z, present mem' z -> present mem'' z) ->
  (forall z, writable_at src0segs mem' z <-> writable_at src0segs mem'' z) ->
  regs_preserved regs regs'' ->
  call_post_k B (MRx B) CALLOC_STACK L A regs mem md (fun _ => False) L' A' regs'' mem'' md'.
Proof.
intros L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'' PRE SP1 Fm Wm POST Em Pm Wm2 PRS.
pose proof PRE as (MX & HW & HB & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
pose proof (MRx_MRc _ _ _ _ _ MX) as M.
destruct POST as (MX' & HW' & HB' & LE & PA & PR1 & VM & FR & BLK & SCR).
pose proof (MRx_MRc _ _ _ _ _ MX') as M'. destruct (mc_md _ _ _ _ _ M') as (Hh' & Hlz' & Hmat').
pose proof alloc_ceiling_val as ACV. pose proof errno_low as EL. pose proof img_low as IL.
change (ms_segs B) with src0segs in *.
unfold CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (NS1 : forall a, ~ (spZ regs1 - ALLOC_STACK <= a < spZ regs1) -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ scratch B regs1 a)
  by (intros a H1 H2 [H|H]; contradiction).
unfold call_post_k.
split.
{ apply (mr_frame _ _ (MRx_laws B) L' A' mem' mem'' md' md' MX').
  - intros x _. apply Em.
  - intros x _ Hx. apply Pm. exact Hx.
  - intros p k i Hin Hi. apply Pm. exact (proj1 (blocks_facts B L' A' mem' md' p k i M' Hin Hi)).
  - reflexivity. - exact Hh'. - exact Hlz'. - exact Hmat'. - reflexivity. }
split; [exact HW'|]. split; [exact HB'|]. split; [exact LE|]. split; [exact PA|]. split; [exact PRS|]. split; [exact VM|].
split.
{ intros a Ha No No' Ns _.
  assert (Ha64 : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | apply src0_img_range in Ha; lia]).
  assert (Nst : ~ (spZ regs - 8224 <= a < spZ regs)) by (intros H; apply Ns; left; unfold CALLOC_STACK, ALLOC_STACK; lia).
  assert (Ner : ~ (errno_addr B <= a < errno_addr B + 4)) by (intros H; apply Ns; right; exact H).
  destruct (FR a Ha No No' (NS1 a ltac:(rewrite SP1; unfold ALLOC_STACK; lia) Ner) (fun x => x)) as (E1 & W1).
  destruct (Fm a Ha64 ltac:(lia)) as (E2 & W2).
  rewrite Em. split; [rewrite E1; exact E2 |]. pose proof (Wm2 a). tauto. }
split.
{ intros p k i Hin Hin' Hi. rewrite Em. rewrite (BLK p k i Hin Hin' Hi).
  destruct (blocks_facts B L A mem md p k i M Hin Hi) as (_ & Hlo & Hhi & _).
  exact (proj1 (Fm (ptr_addr L p + i) ltac:(lia) ltac:(lia))). }
{ intros a Hs. apply Wm2. destruct Hs as [Hs | Hs].
  - destruct (Z_lt_dec a (spZ regs - 32)) as [Hlt|Hge].
    + apply SCR. left. rewrite SP1. unfold ALLOC_STACK. unfold CALLOC_STACK, ALLOC_STACK in Hs. lia.
    + assert (Ha : alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) by (left; lia).
      assert (No : ~ owned B L A a) by (intros Ho; pose proof (owned_low B L A mem md a M Ho); lia).
      assert (No' : ~ owned B L' A' a) by (intros Ho; pose proof (owned_low B L' A' mem' md' a M' Ho); lia).
      destruct (FR a Ha No No' (NS1 a ltac:(rewrite SP1; unfold ALLOC_STACK; lia) ltac:(lia)) (fun x => x)) as (_ & W1).
      apply W1. apply Wm. lia.
  - apply SCR. right. exact Hs. }
Qed.
Theorem src0_aligned16 : malloc_realizes B (MRx B) -> aligned16_realizes B (MRx B) AL_ENTRY REPL.
Proof.
intros HM L A regs mem md n PRE H10 H11 Hn Hrepl.
pose proof PRE as (MX & HW & HB & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
pose proof (MRx_MRc _ _ _ _ _ MX) as M. destruct (mc_md _ _ _ _ _ M) as (Hh & Hlz & Hmat).
pose proof alloc_ceiling_val as ACV. pose proof errno_low as EL. pose proof img_low as IL. pose proof libc_low as LL.
change (ms_segs B) with src0segs in *.
unfold CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (Hn11 : bv_unsigned (getr regs 11) = n) by (rewrite H11; apply u64_lit; unfold MMAP_THRESHOLD in Hn; lia).
eapply mreal_SR_pre.
{ apply (pre_SR regs mem md H10).
  - unfold spZ in *. lia.
  - intros a Ha. apply Hstk. lia.
  - rewrite Hn11. lia.
  - exact Hrepl.
  - exact Hh. - exact Hlz. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R9 & R10 & RC & Fm & Wm & B8 & B16 & B24).
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (SP1 : spZ regs1 = spZ regs - 32) by (unfold spZ at 1; rewrite R2; apply u64_lit; lia).
assert (Fm' : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 8192 <= a < spZ regs) ->
  mbyte src0segs mem1 a = mbyte src0segs mem a /\ (writable_at src0segs mem1 a <-> writable_at src0segs mem a)).
{ intros a Ha Hn'. assert (E : mem1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) by (apply Fm; rewrite u64_lit by lia; exact Hn').
  unfold mbyte, writable_at, wview. rewrite E. tauto. }
assert (PRE1 : call_pre B (MRx B) L A regs1 mem1 md).
{ unfold call_pre. split.
  { apply (mr_frame _ _ (MRx_laws B) L A mem mem1 md md MX).
    - intros x Ho. pose proof (owned_low B L A mem md x M Ho). apply Fm'; lia.
    - intros x Ho (b & Hb). pose proof (owned_low B L A mem md x M Ho). exists b. rewrite Fm; [exact Hb|].
      rewrite u64_lit by lia. lia.
    - intros p k i Hin Hi. destruct (blocks_facts B L A mem md p k i M Hin Hi) as ((b & Hb) & Hlo & Hhi & _).
      exists b. rewrite Fm; [exact Hb|]. rewrite u64_lit by lia. lia.
    - reflexivity. - exact Hh. - exact Hlz. - exact Hmat. - reflexivity. }
  split; [exact HW|]. split; [exact HB|].
  split; [rewrite R1; exact ret_ok_AL_RET|].
  rewrite SP1. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|]. split; [unfold ALLOC_STACK; lia|]. split; [lia|].
  split.
  { intros a Ha. unfold ALLOC_STACK in Ha. destruct (Z_lt_dec a (spZ regs - 8192)) as [Hlt|Hge].
    - apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Hstk. lia.
    - apply Wm. lia. }
  split; [exact (eq_trans (RC 4%nat ltac:(cbn; tauto)) Htp)|].
  split.
  { intros a Ha. apply (proj2 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Herr. exact Ha. }
  intros Hid. apply (auxv_pre_mono B (ly_sec L) (spZ regs)); [lia|].
  apply (auxv_pre_ext (ly_sec L) (spZ regs) mem); [| | exact (Hauxv Hid)].
  - intros x Hx. apply Fm'; lia.
  - intros x Hx. apply Fm'; lia. }
eapply mreal_SR_post.
{ apply (malloc_impl_realizes (MRx B) HM L A regs1 mem1 md n PRE1); [rewrite R10; exact H11 | unfold MMAP_THRESHOLD in Hn; lia | exact Hh | exact Hlz]. }
intros [r A'] c' (L' & regs' & mem' & md' & -> & POST & LEAF). cbn [fst snd] in LEAF |- *.
rewrite R1.
pose proof POST as (MX' & HW' & HB' & LE & PA & PRS & VM & FR & BLK & SCR).
pose proof (MRx_MRc _ _ _ _ _ MX') as M'. destruct (mc_md _ _ _ _ _ M') as (Hh' & Hlz' & Hmat').
change (ms_segs B) with src0segs in *.
assert (SP' : spZ regs' = spZ regs - 32) by (unfold spZ at 1; rewrite <- SP1; unfold spZ; rewrite <- bv5_2, (PRS 2 ltac:(unfold callee_saved; lia)); reflexivity).
assert (G8 : getr regs' 8 = Z_to_bv 64 16).
{ replace (8%bv : bv 5) with (Z_to_bv 5 8) by (apply bv_eq; reflexivity). rewrite (PRS 8 ltac:(unfold callee_saved; lia)).
  replace (Z_to_bv 5 8) with (8%bv : bv 5) by (apply bv_eq; reflexivity). exact R8. }
assert (G9 : getr regs' 9 = Z_to_bv 64 n).
{ replace (9%bv : bv 5) with (Z_to_bv 5 9) by (apply bv_eq; reflexivity). rewrite (PRS 9 ltac:(unfold callee_saved; lia)).
  replace (Z_to_bv 5 9) with (9%bv : bv 5) by (apply bv_eq; reflexivity). rewrite R9. exact H11. }
(* the saved ra, s0 and s1 are in the 32-byte frame, which malloc did not touch *)
assert (FRm : forall x, spZ regs - 32 <= x < spZ regs -> mbyte src0segs mem' x = mbyte src0segs mem1 x).
{ intros x Hx.
  assert (No : ~ owned B L A x) by (intros Ho; pose proof (owned_low B L A mem md x M Ho); lia).
  assert (No' : ~ owned B L' A' x) by (intros Ho; pose proof (owned_low B L' A' mem' md' x M' Ho); lia).
  apply (FR x ltac:(left; lia) No No'); [| exact (fun h => h)].
  intros [Hs|Hs]; [rewrite SP1 in Hs; unfold ALLOC_STACK in Hs; lia | lia]. }
assert (Bf : forall o v, 8 <= o <= 24 -> bytes_are mem1 (spZ regs - 32 + o) 8 v -> bytes_are mem' (spZ regs' + o) 8 v).
{ intros o v Ho Hb. rewrite SP'. apply (bytes_frame mem1); [|exact Hb]. intros k Hk. apply FRm. lia. }
assert (Hvals : 0 <= xp regs 9 < 2 ^ 64 /\ 0 <= xp regs 8 < 2 ^ 64 /\ 0 <= xp regs 1 < 2 ^ 64)
  by (pose proof (xp_range regs 9); pose proof (xp_range regs 8); pose proof (xp_range regs 1); lia).
assert (Hret1 : Hoare.ret_ok (Z_to_bv 64 (xp regs 1))) by (rewrite regp; exact Hret).
assert (RA : Z_to_bv 64 (xp regs 1) = getr regs 1) by (rewrite regp; reflexivity).
assert (Pfin : forall regs'', getr regs'' 2 = Z_to_bv 64 (spZ regs' + 32) -> getr regs'' 8 = Z_to_bv 64 (xp regs 8) ->
  getr regs'' 9 = Z_to_bv 64 (xp regs 9) ->
  (forall i, In i callee_rest -> getr regs'' (nat_to_reg i) = getr regs' (nat_to_reg i)) -> regs_preserved regs regs'').
{ intros regs'' Q2 Q8 Q9 QC. apply pres_intro.
  - rewrite Q2, SP'. replace (spZ regs - 32 + 32) with (spZ regs) by lia. unfold spZ. apply Z_to_bv_bv_unsigned.
  - rewrite Q8. apply (regp regs 8).
  - rewrite Q9. apply (regp regs 9).
  - intros i Hi. rewrite (QC i Hi), (pres_rest _ _ PRS i Hi). exact (RC i Hi). }
destruct r as [q|].
- (* malloc returned a slot: aligned_alloc's set_size rewrites its header to what it was *)
  destruct LEAF as (Ha0 & Hnz & (l1 & l2 & Hl1 & Hl2) & Hz).
  assert (Hin : In (q, n) (user_blocks A')) by (rewrite Hl1; apply in_or_app; right; left; reflexivity).
  destruct (user_blocks_frame A' q n HW' Hin) as (g & am & idx & fr & Hu & Hidx & Hfr & Hk & Hnn & Hq).
  pose proof (proj1 (usedX_MT _ _ _ _ Hu)) as Mg.
  destruct (meta_in_area A' g (MUsed am) HW' (In_of_mlookup _ _ _ Mg)) as (a & ka & Hain & Hka & Eg).
  destruct (used_group_region [] None U0 A' g am HW' Hu) as (rg & Hrg & Hkd & Hl & Ho & Hext & _).
  subst q.
  eapply SR_mono.
  { apply (suffix_SR L' A' regs' mem' md' g am idx fr a ka rg M' (MRx_rsv _ _ _ _ _ MX') Hu Hidx Hfr Hk
      ltac:(rewrite Hnn; exact Hin) Ha0).
    - rewrite SP'. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|]. unfold ALLOC_STACK. lia.
    - intros x Hx. apply SCR. left. rewrite SP1. rewrite SP' in Hx. exact Hx.
    - split; [exact Hain | split; [exact Hka | exact Eg]].
    - split; [exact Hrg | split; [exact Hkd | split; [exact Hl | split; [exact Ho | exact Hext]]]].
    - rewrite Hnn. unfold MMAP_THRESHOLD in *. lia.
    - exact G8.
    - rewrite Hnn. exact G9.
    - exact Hvals.
    - apply (Bf 8); [lia | exact B8].
    - apply (Bf 16); [lia | exact B16].
    - apply (Bf 24); [lia | exact B24].
    - exact Hret1.
    - exact Hh'. - exact Hlz'. }
  intros c'' (regs'' & mem'' & -> & Q10 & Q2 & Q8 & Q9 & QC & Qm & Qp & Qw).
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split.
  { apply (post_k L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'' PRE SP1 Fm' Wm POST Qm Qp Qw).
    apply Pfin; assumption. }
  split; [rewrite Q10; exact Ha0|]. split; [exact Hnz|]. split; [exists l1, l2; split; assumption|].
  intros HZ i Hi. rewrite Qm. apply Hz; [exact HZ | exact Hi].
- (* malloc returned 0 *)
  destruct LEAF as (Ha0 & Hub).
  eapply SR_mono.
  { apply (null_SR regs' mem' md' (xp regs 9) (xp regs 8) (xp regs 1) Ha0).
    - rewrite SP'. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|]. lia.
    - exact Hvals.
    - apply (Bf 8); [lia | exact B8].
    - apply (Bf 16); [lia | exact B16].
    - apply (Bf 24); [lia | exact B24].
    - exact Hret1.
    - exact Hh'. - exact Hlz'. }
  intros c'' (regs'' & mem'' & -> & Qm & Q10 & Q2 & Q8 & Q9 & QC).
  exists L', regs'', mem'', md'. split; [rewrite RA; reflexivity|].
  split.
  { apply (post_k L A regs mem md L' A' regs1 mem1 regs' mem' md' regs'' mem'' PRE SP1 Fm' Wm POST).
    - intros z. unfold mbyte. rewrite Qm. reflexivity.
    - intros z (b & Hb). exists b. rewrite Qm. exact Hb.
    - intros z. unfold writable_at, wview. rewrite Qm. reflexivity.
    - apply Pfin; assumption. }
  split; [exact Q10 | exact Hub].
Qed.
End g.
Print Assumptions src0_aligned16.

End NativeWorldImage.

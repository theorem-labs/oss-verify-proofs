(* Experiment 14: av_mallocz as an FnForm2 contract.
   av_mallocz inlines av_malloc's body: it calls posix_memalign(sp, 16, n) with the result slot in its OWN frame, then
   memset(p, 0, n).  The proof composes the three straight-line runs of AvmzRun/AvmzRun2 with
     - posix_memalign's FnForm2 contract (PmBridge.S_posix_memalign, hypothesis PMH) through the unchanged call rule
       NativeWorld.ZERO12V.Codec.Lang.CallSiteK.call_site_k: the footprint obligation "[res, 2^64) misses the callee's scratch" is discharged
       by res = the callee's sp;
     - memset's machine-level theorem (root Mset0.src0_memset), with the allocator invariant carried over the write
       into the fresh block by Exp7.MR_after.
   Post: one fresh block of n bytes, every byte zero (unconditionally), res_ok with rb_malloc, hframe with no footprint. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlProof AlPre AlGlue PostK PmPre PmGlue AlBig4 Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Import ListNotations.
Open Scope Z_scope.

Definition AVZ_STACK : Z := PM_STACK + 48.

Lemma pairwise_mid : forall {T} (R : T -> T -> Prop) l1 x l2, pairwise R (l1 ++ x :: l2) ->
  (forall y, In y l1 -> R y x) /\ (forall y, In y l2 -> R x y).
Proof.
intros T R l1 x l2. induction l1 as [|a l1 IH]; cbn [app pairwise]; intros P.
- split; [intros y [] | exact (proj1 P)].
- destruct P as [P1 P2]. destruct (IH P2) as [I1 I2]. split; [|exact I2].
  intros y [<- | Hy]; [apply P1; apply in_or_app; right; left; reflexivity | exact (I1 y Hy)].
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMH : s_holds API S_posix_memalign PM_ENTRY.
Hypothesis IMG_rng : forall a, in_img B a -> 0 <= a < 2 ^ 64.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).

(* the fresh block of a list split is disjoint from every other live block *)
Lemma new_disj : forall L A m md l1 l2 p n q k, MR L A m md -> user_blocks A = l1 ++ (p, n) :: l2 -> In (q, k) (l1 ++ l2) ->
  ptr_addr L p + n <= ptr_addr L q \/ ptr_addr L q + k <= ptr_addr L p.
Proof.
intros L A m md l1 l2 p n q k HMR E Hq. pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as P.
unfold blocks in P. rewrite E, map_app in P. cbn [map fst snd] in P.
destruct (pairwise_mid _ _ _ _ P) as [P1 P2].
apply in_app_or in Hq as [Hq|Hq].
- pose proof (P1 _ (in_map (fun b => (ptr_addr L (fst b), snd b)) _ _ Hq)) as R. cbv [YO0f.ranges_disjoint fst snd] in R. lia.
- pose proof (P2 _ (in_map (fun b => (ptr_addr L (fst b), snd b)) _ _ Hq)) as R. cbv [YO0f.ranges_disjoint fst snd] in R. lia.
Qed.

Definition S_av_mallocz : scontract (Z * rbound) :=
  SC AVZ_STACK (fun a => let '(n, _) := a in [n]) (fun _ _ x => av_cells x)
     (fun h a => let '(n, b) := a in
        0 < n <= MAXV /\ word_mem zsegs (h_mem h) MAXA MAXV /\
        (forall i, 0 <= i < 4 -> mbyte zsegs (h_mem h) (REPL + i) = Some (Z_to_bv 8 0)) /\
        res_ok (h_A h) b /\ room b n)
     (fun h a h' r => let '(n, b) := a in exists p l1 l2,
        user_blocks (h_A h') = l1 ++ (p, n) :: l2 /\ user_blocks (h_A h) = l1 ++ l2 /\
        r = ptr_addr (h_L h') p /\ r <> 0 /\ res_ok (h_A h') (rb_malloc b n) /\
        hframe (fun _ => False) (fun _ => False) h h' /\
        (forall i, 0 <= i < n -> mbyte zsegs (h_mem h') (r + i) = Some (Z_to_bv 8 0)) /\
        OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mstep (h_A h) p n (h_A h'))
     s_noexit.

Theorem av_mallocz_holds : s_holds API S_av_mallocz AVZ_ENTRY.
Proof.
intros [fx L A regs mem md] [n b] ((Hfrm & Harg & Hcp) & Hfp & (Hn & Hmax & Hrepl & HR & HRm)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_av_mallocz] in *.
assert (H10 : getr regs 10 = Z_to_bv 64 n).
{ specialize (Harg 0%nat n eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
destruct (mr_model B MR LAWS _ _ _ _ HMR0) as (Hh & Hlz & Hmat).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (@errno_low native_image_ctx) as EL. pose proof (@libc_low native_image_ctx) as LL.
unfold AVZ_STACK, PM_STACK, CALLOC_STACK, ALLOC_STACK in Hceil, Hstk.
assert (HSP0 : 0 <= spZ regs) by (unfold spZ; apply bv_unsigned_in_range).
assert (Hn10 : bv_unsigned (getr regs 10) = n) by (rewrite H10; apply U64g; unfold MAXV in Hn; lia).
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
eapply SR_bind.
{ apply (@avz_pre_SR native_image_ctx fx regs mem md).
  - split; [exact Hal | lia].
  - intros a Ha. apply Hstk. lia.
  - rewrite Hn10. lia.
  - exact Hmax.
  - exact Hh. - exact Hlz. }
intros c' (regs1 & mem1 & -> & R1 & R2 & R8 & R10 & R11 & R12 & RC & Fm & Wm & B0 & B16 & B24 & B32 & B40).
assert (SP1 : spZ regs1 = spZ regs - 48) by (unfold spZ at 1; rewrite R2; apply U64g; lia).
assert (Fm' : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 48 <= a < spZ regs) ->
  mbyte zsegs mem1 a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs mem1 a)).
{ intros a Ha Hn'. apply mb_eq. apply Fm. rewrite U64g by lia. exact Hn'. }
assert (MR1 : MR L A mem1 md).
{ apply (MR_after API AX L A mem mem1 md (fun x => spZ regs - 48 <= x < spZ regs) HMR0); [intros x; lia | exact Fm | |].
  - intros x Hx Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR0 Ho). lia.
  - intros x Hx Hl. lia. }
assert (PRE1 : call_pre_k B MR PM_STACK L A regs1 mem1 md).
{ unfold call_pre_k. split; [exact MR1|]. split; [exact HWF0|]. split; [exact Hbd0|].
  split; [rewrite R1; unfold Hoare.ret_ok; apply bv_eq; vm_compute; reflexivity|].
  rewrite SP1. split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity|].
  split; [unfold PM_STACK, CALLOC_STACK, ALLOC_STACK; lia|]. split; [lia|].
  split.
  { intros a Ha. unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Ha. destruct (Z_lt_dec a (spZ regs - 48)) as [Hlt|Hge].
    - apply (proj1 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Hstk. lia.
    - apply Wm. lia. }
  split; [exact (eq_trans (RC 4%nat ltac:(cbn; tauto)) Htp)|].
  split.
  { intros a Ha. apply (proj1 (proj2 (Fm' a ltac:(lia) ltac:(lia)))). apply Herr. exact Ha. }
  intros Hid. apply (auxv_pre_mono B (ly_sec L) (spZ regs)); [lia|].
  apply (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0c.auxv_pre_ext native_image_ctx (ly_sec L) (spZ regs) mem); [| | exact (Hauxv Hid)].
  - intros x Hx. apply Fm'; lia.
  - intros x Hx. apply Fm'; lia. }
set (res := spZ regs - 48).
eapply (call_site_k API S_posix_memalign PM_ENTRY (res, n, b) _ fx L A md regs1 mem1 PMH PRE1 Hfrm).
- intros i v Hi Hlt. cbn [sc_a S_posix_memalign] in Hi.
  destruct i as [|[|[|i]]]; cbn [nth_error] in Hi.
  + injection Hi as <-. replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) by (apply bv_eq; reflexivity). exact R10.
  + injection Hi as <-. replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) by (apply bv_eq; reflexivity). exact R11.
  + injection Hi as <-. replace (Z_to_bv 5 (10 + Z.of_nat 2)) with (12%bv : reg) by (apply bv_eq; reflexivity). rewrite R12. exact H10.
  + destruct i; discriminate.
- intros h h' x Hx. exact Hx.
- cbn [sc_pre S_posix_memalign h_mem h_A]. split; [unfold MAXV in Hn; lia|]. split; [unfold res; lia|]. split; [unfold res; lia|].
  split; [intros i Hi; apply Wm; unfold res; lia|].
  split; [intros i Hi; rewrite (proj1 (Fm' (REPL + i) ltac:(unfold REPL; lia) ltac:(unfold REPL; lia))); apply Hrepl; exact Hi|].
  split; [exact HR | exact HRm].
- cbn [sc_fp sc_stk S_posix_memalign]. intros x Hx [Hs|Hs]; unfold pm_fp in Hx; [rewrite SP1 in Hs; unfold res in Hx; lia | unfold res in Hx; unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in *; lia].
- { intros fx2 L2 A2 regs2 mem2 md2 h' Hfrm2 Hfx2 PRS HMR2 Hscr OL OA Omd Om Hret2.
  cbn [sc_stk S_posix_memalign] in Hscr, Om.
  cbv beta iota delta [sc_ret S_posix_memalign] in Hret2.
  destruct Hret2 as (p & l1 & l2 & E1 & E2 & Hr0 & Hnz & HR' & HF & Hwm & Hww & _ & Hms).
  destruct h' as [hL hA hm hmd]. cbn [h_L h_A h_mem h_md] in *. subst hL hA hmd.
  destruct HF as (HWF2 & Hbd2 & Hlay & Hadr & Hvm & Hmem & Hblk). cbn [h_L h_A h_mem h_md] in *.
  set (pv := ptr_addr L2 p) in *.
  assert (Ip : In (p, n) (user_blocks A2)) by (rewrite E1; apply in_app_iff; right; left; reflexivity).
  pose proof (mr_blocks_range B MR LAWS L2 A2 mem2 md2 p n HMR2 Ip) as [Rp1 Rp2]. fold pv in Rp1, Rp2.
  destruct (mr_model B MR LAWS _ _ _ _ HMR2) as (Hh2 & Hlz2 & _).
  assert (G2 : getr regs2 2 = getr regs1 2) by (replace (2%bv : reg) with (Z_to_bv 5 2) by (apply bv_eq; reflexivity); apply PRS; unfold callee_saved; lia).
  assert (G8 : getr regs2 8 = getr regs1 8) by (replace (8%bv : reg) with (Z_to_bv 5 8) by (apply bv_eq; reflexivity); apply PRS; unfold callee_saved; lia).
  assert (SP2 : spZ regs2 = spZ regs - 48) by (unfold spZ at 1; rewrite G2; exact SP1).
  assert (NS : forall x, spZ regs - 48 <= x < 2 ^ 64 -> ~ scratch_k B PM_STACK regs1 x).
  { intros x Hx [Hs|Hs]; [rewrite SP1 in Hs; unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Hs; lia | lia]. }
  assert (NoA : forall x, alloc_ceiling <= x -> ~ owned B L A x) by (intros x Hx Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR0 Ho); lia).
  assert (NoA2 : forall x, alloc_ceiling <= x -> ~ owned B L2 A2 x) by (intros x Hx Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ x HMR2 Ho); lia).
  assert (T12 : forall x, spZ regs - 48 <= x < 2 ^ 64 -> ~ (res <= x < res + 8) ->
    mbyte zsegs mem2 x = mbyte zsegs mem1 x /\ (writable_at zsegs mem1 x <-> writable_at zsegs mem2 x)).
  { intros x Hx Hnr. destruct (Om x ltac:(lia) (NS x Hx)) as [O1 O2].
    assert (Hc : alloc_ceiling <= x < 2 ^ 64) by lia.
    destruct (Hmem x (or_introl Hc) (NoA x ltac:(lia)) (NoA2 x ltac:(lia)) (fun f => f) Hnr) as [M1 M2].
    split; [rewrite <- O1; exact M1 | tauto]. }
  assert (Hsp2 : spZ regs2 mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs2 < 2 ^ 63)
    by (rewrite SP2; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
  assert (Hn2 : 1 <= bv_unsigned (getr regs2 8) <= MAXV) by (rewrite G8, R8, Hn10; lia).
  assert (Hw2 : forall a, spZ regs2 <= a < spZ regs2 + 8 -> writable_at zsegs mem2 a).
  { rewrite SP2. intros a Ha. apply (proj1 (proj2 (Om a ltac:(lia) (NS a ltac:(lia))))). apply Hww. unfold res. lia. }
  assert (H10z : getr regs2 10 = Z_to_bv 64 0) by (apply bv_eq; rewrite Hr0; reflexivity).
  assert (B0' : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem2 (spZ regs2 + 0) 8 pv).
  { intros k Hk. rewrite SP2. replace (spZ regs - 48 + 0 + Z.of_nat k) with (res + Z.of_nat k) by (unfold res; lia).
    exact (eq_trans (eq_sym (proj1 (Om (res + Z.of_nat k) ltac:(unfold res; lia) (NS (res + Z.of_nat k) ltac:(unfold res; lia))))) (Hwm k Hk)). }
  rewrite R1.
  eapply SR_bind; [apply (@avz_mid_SR native_image_ctx fx2 regs2 mem2 md2 0 0 0 0 pv Hsp2 ltac:(lia) Hh2 Hlz2 Hn2 ltac:(lia) Hw2 H10z B0')|].
  intros c' (regs3 & mem3 & -> & Fm3 & Wm3 & Q1 & Q2 & Q8 & Q9 & Q10 & Q11 & Q12 & QC).
  (* memset(p, 0, n) *)
  assert (Hst : store_ok (ms_segs B) mem3 (Z_to_bv 64 pv) (Z.to_nat n) = true).
  { apply (store_ok_of_present B mem3 (Z.to_nat n) pv); [| lia | rewrite Z2Nat.id by lia; lia].
    intros i Hi. rewrite Z2Nat.id in Hi by lia.
    destruct (mr_blocks B MR LAWS L2 A2 mem2 md2 p n i HMR2 Ip Hi) as ((bb & Hb) & _). fold pv in Hb.
    exists bb. rewrite Fm3; [exact Hb|]. rewrite U64g by lia. rewrite SP2. lia. }
  assert (Hnw : bv_unsigned (getr regs3 12) = Z.of_nat (Z.to_nat n)) by (rewrite Q12, G8, R8, Hn10, Z2Nat.id by lia; reflexivity).
  destruct (@src0_memset native_image_ctx fx2 (Z_to_bv 64 pv) (Z_to_bv 64 0) (getr regs3 12) (Z.to_nat n) mem3 (seg_rom zsegs) regs3 Q10 Q11 eq_refl
      Hnw Hst ltac:(rewrite U64g, Z2Nat.id by lia; lia)) as (regs4 & Hms4 & Q4a & Q4r).
  replace (Z_to_bv 64 MSET) with (Z_to_bv 64 YH03.src0_A_memset) by reflexivity.
  eapply SR_msteps; [exact Hh2 | exact Hlz2 | exact Hms4 |].
  rewrite Q1. replace (SeqExec.v_jalr (Z_to_bv 64 AVZ_BACK) 0) with (Z_to_bv 64 AVZ_BACK) by (apply bv_eq; vm_compute; reflexivity).
  set (mem4 := CatExec.wbytes mem3 (Z_to_bv 64 pv) (repeat (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 0) mod 256)) (Z.to_nat n))).
  assert (M4 : forall x : word, mem4 x = if (pv <=? bv_unsigned x) && (bv_unsigned x <? pv + n) then Some (Z_to_bv 8 0) else mem3 x).
  { intros x. unfold mem4. rewrite wbytes_repeat_spec by (rewrite U64g, Z2Nat.id by lia; lia). rewrite U64g, Z2Nat.id by lia. reflexivity. }
  clearbody mem4.
  assert (SP4 : spZ regs4 = spZ regs - 48) by (unfold spZ; rewrite Q4r by discriminate; rewrite Q2; exact SP2).
  assert (M34 : forall a, 0 <= a < 2 ^ 64 -> ~ (pv <= a < pv + n) -> mem4 (Z_to_bv 64 a) = mem3 (Z_to_bv 64 a)).
  { intros a Ha Hna. rewrite M4, U64g by lia. destruct ((pv <=? a) && (a <? pv + n)) eqn:E; [|reflexivity].
    apply andb_prop in E as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb. lia. }
  assert (M23 : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 48 <= a < spZ regs - 40) -> mem3 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a)).
  { intros a Ha Hna. apply Fm3. rewrite U64g, SP2 by lia. lia. }
  assert (T14 : forall x, spZ regs - 40 <= x < spZ regs ->
    mbyte zsegs mem4 x = mbyte zsegs mem1 x /\ (writable_at zsegs mem1 x <-> writable_at zsegs mem4 x)).
  { intros x Hx. destruct (T12 x ltac:(lia) ltac:(unfold res; lia)) as [T1 T2].
    destruct (mb_eq mem2 mem4 x (eq_trans (M34 x ltac:(lia) ltac:(lia)) (M23 x ltac:(lia) ltac:(lia)))) as [U1 U2].
    split; [rewrite U1; exact T1 | tauto]. }
  assert (Hsp4 : spZ regs4 mod 16 = 0 /\ CEIL_MIN + 8192 <= spZ regs4 < 2 ^ 63)
    by (rewrite SP4; split; [rewrite <- Zminus_mod_idemp_l, Hal; reflexivity | lia]).
  assert (Hw4 : forall a, spZ regs4 + 16 <= a < spZ regs4 + 48 -> writable_at zsegs mem4 a).
  { rewrite SP4. intros a Ha. apply (proj1 (proj2 (T14 a ltac:(lia)))). apply Wm. lia. }
  assert (BT : forall o v, 16 <= o <= 40 -> OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem1 (spZ regs - 48 + o) 8 v ->
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are mem4 (spZ regs4 + o) 8 v).
  { intros o v Ho Hb k Hk. rewrite SP4. exact (eq_trans (proj1 (T14 (spZ regs - 48 + o + Z.of_nat k) ltac:(lia))) (Hb k Hk)). }
  assert (Hvals4 : 0 <= xp regs 1 < 2 ^ 64 /\ 0 <= xp regs 8 < 2 ^ 64 /\ 0 <= xp regs 9 < 2 ^ 64 /\ 0 <= xp regs 18 < 2 ^ 64 /\ 0 <= 0 < 2 ^ 64)
    by (pose proof (xp_range regs 1); pose proof (xp_range regs 8); pose proof (xp_range regs 9); pose proof (xp_range regs 18); lia).
  assert (Hret1 : Hoare.ret_ok (Z_to_bv 64 (xp regs 1))) by (rewrite regp; exact Hret).
  eapply SR_bind; [apply (@avz_tail_SR native_image_ctx fx2 regs4 mem4 md2 (xp regs 1) (xp regs 8) (xp regs 9) (xp regs 18) 0 Hsp4 Hvals4 Hh2 Hlz2 Hw4
    (BT 16 _ ltac:(lia) B16) (BT 24 _ ltac:(lia) B24) (BT 32 _ ltac:(lia) B32) (BT 40 _ ltac:(lia) B40) Hret1)|].
  intros c' (regs5 & mem5 & -> & Fm5 & Wm5 & T10 & T2 & T8 & T9 & T18 & TC).
  apply SR_ret.
  (* ---- the return state ---- *)
  set (W := fun a : Z => (spZ regs - 48 <= a < spZ regs) \/ (pv <= a < pv + n)).
  assert (MW : forall x : word, ~ W (bv_unsigned x) -> mem5 x = mem2 x).
  { intros x Hx. unfold W in Hx. rewrite Fm5 by (rewrite SP4; lia). rewrite M4.
    destruct ((pv <=? bv_unsigned x) && (bv_unsigned x <? pv + n)) eqn:E.
    - apply andb_prop in E as [Ea Eb]. apply Z.leb_le in Ea. apply Z.ltb_lt in Eb. lia.
    - apply Fm3. rewrite SP2. lia. }
  assert (E25 : forall a, 0 <= a < 2 ^ 64 -> ~ W a -> mem5 (Z_to_bv 64 a) = mem2 (Z_to_bv 64 a))
    by (intros a Ha Hw; apply MW; rewrite U64g by lia; exact Hw).
  assert (E45 : forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 32 <= a < spZ regs) -> mem5 (Z_to_bv 64 a) = mem4 (Z_to_bv 64 a))
    by (intros a Ha Hw; apply Fm5; rewrite U64g, SP4 by lia; lia).
  assert (Z5 : forall i, 0 <= i < n -> mem5 (Z_to_bv 64 (pv + i)) = Some (Z_to_bv 8 0)).
  { intros i Hi. rewrite E45 by lia. rewrite M4, U64g by lia.
    assert (C : (pv <=? pv + i) && (pv + i <? pv + n) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    rewrite C. reflexivity. }
  assert (K4 : forall i, In i callee_rest -> getr regs4 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg i) = getr regs3 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg i)).
  { intros i Hi. unfold callee_rest in Hi. cbn [In] in Hi.
    repeat (destruct Hi as [<- | Hi]; [apply Q4r; discriminate|]). destruct Hi. }
  assert (HMR5 : MR L2 A2 mem5 md2).
  { apply (MR_after API AX L2 A2 mem2 mem5 md2 W HMR2); [intros a; unfold W; lia | exact MW | |].
    - intros a [Hs|Hb]; [apply NoA2; lia|].
      destruct (mr_blocks B MR LAWS L2 A2 mem2 md2 p n (a - pv) HMR2 Ip ltac:(lia)) as (_ & _ & _ & Hno). fold pv in Hno.
      replace (pv + (a - pv)) with a in Hno by lia. exact Hno.
    - intros a [Hs|Hb] Hlt; [lia|].
      unfold writable_at, wview. replace a with (pv + (a - pv)) by lia. rewrite (Z5 (a - pv) ltac:(lia)). discriminate. }
  assert (Hr5 : bv_unsigned (getr regs5 10) = pv) by (rewrite T10, Q4r by discriminate; rewrite Q9; apply U64g; lia).
  assert (PR5 : regs_preserved regs regs5).
  { apply pres_intro.
    - rewrite T2, SP4. replace (spZ regs - 48 + 48) with (spZ regs) by lia. unfold spZ. apply Z_to_bv_bv_unsigned.
    - rewrite T8. apply (regp regs 8).
    - rewrite T9. apply (regp regs 9).
    - intros i Hi. destruct (rest_17 i Hi) as [-> | Hi'].
      + exact (eq_trans T18 (regp regs 18)).
      + rewrite (TC i Hi'), (K4 i Hi), (QC i Hi), (pres_rest regs1 regs2 PRS i Hi). exact (RC i Hi'). }
  set (sp := spZ regs) in *.
  set (scb := fun a => ((sp - AVZ_STACK <=? a) && (a <? sp)) || ((errno_addr B <=? a) && (a <? errno_addr B + 4))).
  assert (SCB : forall a, scb a = false -> ~ scratch_k B AVZ_STACK regs a).
  { intros a Hb Hc. unfold scb in Hb. unfold scratch_k in Hc. fold sp in Hc.
    destruct Hc as [Hc|Hc]; [assert (Q : (sp - AVZ_STACK <=? a) && (a <? sp) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)
                            | assert (Q : (errno_addr B <=? a) && (a <? errno_addr B + 4) = true) by (apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia)];
      rewrite Q in Hb; [discriminate | rewrite orb_true_r in Hb; discriminate]. }
  assert (SCB' : forall a, ~ scratch_k B AVZ_STACK regs a -> scb a = false).
  { intros a Hn0. unfold scb. destruct ((sp - AVZ_STACK <=? a) && (a <? sp)) eqn:Q1'; [apply andb_prop in Q1' as [Q1' Q2']; apply Z.leb_le in Q1'; apply Z.ltb_lt in Q2';
      exfalso; apply Hn0; left; fold sp; lia|].
    destruct ((errno_addr B <=? a) && (a <? errno_addr B + 4)) eqn:Q3; [apply andb_prop in Q3 as [Q3 Q4]; apply Z.leb_le in Q3; apply Z.ltb_lt in Q4;
      exfalso; apply Hn0; right; lia | reflexivity]. }
  assert (SCN : forall a, scb a = false -> ~ (sp - AVZ_STACK <= a < sp) /\ ~ (errno_addr B <= a < errno_addr B + 4)).
  { intros a Hb. pose proof (SCB a Hb) as Hs. unfold scratch_k in Hs. fold sp in Hs. tauto. }
  set (m' := fun x : word => if scb (bv_unsigned x) then mem x else mem5 x).
  assert (MI : forall a, 0 <= a < 2 ^ 64 -> scb a = true -> m' (Z_to_bv 64 a) = mem (Z_to_bv 64 a))
    by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
  assert (MO : forall a, 0 <= a < 2 ^ 64 -> scb a = false -> m' (Z_to_bv 64 a) = mem5 (Z_to_bv 64 a))
    by (intros a Ha Hb; unfold m'; rewrite U64g by exact Ha; rewrite Hb; reflexivity).
  assert (AVZS : AVZ_STACK = 8192 + 32 + 16 + 48) by reflexivity.
  (* off the scratch area and off the fresh block, the final memory is the entry memory seen through the callee's frame rule *)
  assert (CH : forall a, 0 <= a < 2 ^ 64 -> scb a = false -> ~ (pv <= a < pv + n) ->
     (mbyte zsegs hm a = mbyte zsegs mem1 a /\ (writable_at zsegs mem1 a <-> writable_at zsegs hm a)) ->
     mbyte zsegs m' a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs m' a)).
  { intros a Ha Hb Hnb (H1 & H2). destruct (SCN a Hb) as [N1 N2].
    assert (Nw : ~ W a) by (unfold W; fold sp; lia).
    destruct (mb_eq mem5 m' a (MO a Ha Hb)) as [X1 X2].
    destruct (mb_eq mem2 mem5 a (E25 a Ha Nw)) as [Y1 Y2].
    assert (Nsc : ~ scratch_k B PM_STACK regs1 a).
    { intros [Hs|Hs]; [rewrite SP1 in Hs; fold sp in Hs; unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Hs; lia | lia]. }
    destruct (Om a Ha Nsc) as [C1 C2].
    destruct (Fm' a Ha ltac:(fold sp; lia)) as [D1 D2].
    split; [rewrite X1, Y1, <- C1, H1; exact D1 | tauto]. }
  exists (FS fx2 L2 A2 regs5 mem5 md2). left. split; [unfold f_at; cbn [s_fx s_regs s_mem s_md]; rewrite (regp regs 1); reflexivity|].
  split; [split; [split; [exact Hfrm2 | exact Hfx2] | split; [exact PR5 | exact HMR5]]|].
  split.
  { intros x Hsx. assert (Hsx' : scratch_k B AVZ_STACK regs x) by exact Hsx. clear Hsx. destruct Hsx' as [Hs|Hs].
    - fold sp in Hs. rewrite AVZS in Hs. destruct (Z_lt_dec x (sp - 48)) as [Hlt|Hge].
      + apply (proj2 (mb_eq mem2 mem5 x (E25 x ltac:(lia) ltac:(unfold W; fold sp; lia)))). apply Hscr. left. rewrite SP1. fold sp. unfold PM_STACK, CALLOC_STACK, ALLOC_STACK. lia.
      + destruct (Z_lt_dec x (sp - 40)) as [Hl2|Hg2]; [| destruct (Z_lt_dec x (sp - 32)) as [Hl3|Hg3]].
        * apply (proj2 (mb_eq mem4 mem5 x (E45 x ltac:(lia) ltac:(fold sp; lia)))).
          apply (proj2 (mb_eq mem3 mem4 x (M34 x ltac:(lia) ltac:(lia)))). apply Wm3. rewrite SP2. fold sp. lia.
        * apply (proj2 (mb_eq mem4 mem5 x (E45 x ltac:(lia) ltac:(fold sp; lia)))).
          apply (proj1 (proj2 (T14 x ltac:(fold sp; lia)))). apply Wm. fold sp. lia.
        * apply Wm5. rewrite SP4. fold sp. lia.
    - assert (Nw : ~ W x).
      { unfold W. fold sp. intros [Hw|Hw]; [lia|]. exact (ERRNO_blk L2 A2 mem2 md2 p n (x - pv) HMR2 Ip ltac:(lia) ltac:(fold pv; lia)). }
      apply (proj2 (mb_eq mem2 mem5 x (E25 x ltac:(lia) Nw))). apply Hscr. right. exact Hs. }
  exists (HS L2 A2 m' md2). split.
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros a Ha Hn0. cbn [h_mem s_mem].
    destruct (mb_eq mem5 m' a (MO a Ha (SCB' a Hn0))) as [Q1' Q2']. split; [exact Q1' | exact (iff_sym Q2')]. }
  cbn [h_L h_A h_mem h_md hs s_L s_A s_mem s_md s_regs sc_ret S_av_mallocz].
  exists p, l1, l2. split; [exact E1|]. split; [exact E2|]. fold pv.
  split; [exact Hr5|]. split; [rewrite Hr5; lia|]. split; [exact HR'|]. split; [|split].
  - split; [exact HWF2|]. split; [exact Hbd2|]. split; [exact Hlay|]. split; [exact Hadr|]. split; [exact Hvm|]. split.
    + intros a Ha N1 N2 _ _. assert (Hr0' : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (IMG_rng a Ha); lia]).
      cbn [h_L h_A h_mem] in N1, N2.
      destruct (scb a) eqn:Hb; [exact (mb_eq mem m' a (MI a Hr0' Hb))|].
      destruct (SCN a Hb) as [S1 S2].
      apply (CH a Hr0' Hb).
      * intros Hin. destruct Ha as [Ha|Ha]; [lia|]. exact (ax_blocks_img AX L2 A2 mem2 md2 p n (a - pv) HMR2 Ip ltac:(lia) ltac:(fold pv; replace (pv + (a - pv)) with a by lia; exact Ha)).
      * apply (Hmem a Ha N1 N2 (fun f => f)). unfold rng, res. fold sp. rewrite AVZS in S1. lia.
    + intros q k i Hq Hq' Hi _. cbn [h_mem h_L h_A] in *.
      pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Rq1 Rq2].
      destruct (scb (ptr_addr L q + i)) eqn:Hb; [exact (proj1 (mb_eq mem m' (ptr_addr L q + i) (MI (ptr_addr L q + i) ltac:(lia) Hb)))|].
      assert (Dj : ptr_addr L2 p + n <= ptr_addr L2 q \/ ptr_addr L2 q + k <= ptr_addr L2 p)
        by (apply (new_disj L2 A2 mem2 md2 l1 l2 p n q k HMR2 E1); rewrite <- E2; exact Hq).
      rewrite (Hadr q k Hq Hq') in Dj. fold pv in Dj.
      assert (Hra : 0 <= ptr_addr L q + i < 2 ^ 64) by lia.
      assert (Hnb : ~ (pv <= ptr_addr L q + i < pv + n)) by lia.
      refine (proj1 (CH (ptr_addr L q + i) Hra Hb Hnb (conj _ _))).
      * apply (Hblk q k i Hq Hq' Hi). unfold rng, res. fold sp. lia.
      * destruct (mr_blocks B MR LAWS L A mem md q k i HMR0 Hq Hi) as ((b0 & Hb0) & _).
        destruct (mr_blocks B MR LAWS L2 A2 mem2 md2 q k i HMR2 Hq' Hi) as ((b2 & Hb2) & _). rewrite (Hadr q k Hq Hq') in Hb2.
        assert (Nsc : ~ scratch_k B PM_STACK regs1 (ptr_addr L q + i)).
        { destruct (SCN _ Hb) as [S1 S2]. intros [Hs|Hs]; [rewrite SP1 in Hs; fold sp in Hs; unfold PM_STACK, CALLOC_STACK, ALLOC_STACK in Hs; lia | lia]. }
        split; intros _.
        -- apply (proj2 (proj2 (Om (ptr_addr L q + i) ltac:(lia) Nsc))). unfold writable_at, wview. rewrite Hb2. discriminate.
        -- apply (proj1 (proj2 (Fm' (ptr_addr L q + i) ltac:(lia) ltac:(fold sp; lia)))). unfold writable_at, wview. rewrite Hb0. discriminate.
  - rewrite Hr5. intros i Hi.
    assert (Nc : scb (pv + i) = false).
    { apply SCB'. intros [Hc|Hc]; [fold sp in Hc; rewrite AVZS in Hc; lia | exact (ERRNO_blk L2 A2 mem2 md2 p n i HMR2 Ip Hi Hc)]. }
    unfold mbyte. rewrite (MO (pv + i) ltac:(lia) Nc), (Z5 i Hi). reflexivity.
  - exact Hms. }
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_mallocz_holds.

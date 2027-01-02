(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Copied from proofs/omx-clap-core/fuzz_manifest/lib/A/FMgxaSeamShadow.v; relocated to plugin-hostd/fuzz_command.asan by the GXA address relocator (target fuzz_command.asan): module paths changed; 7 address numerals moved (address checker 0767e70e074a, predict mode, fm.asan -> fuzz_command.asan, symbol + offset; the relocator's table for this file); by hand (each with its reason in that table): 0x20d00 -> 0x210a0; GXA symbol keys kept (0x1029e); names: TfibSyms -> SegBSyms. *)
(* Modified by Theorem Labs, 2026-10: relocated from lib/A/<same path> to fuzz_command.asan-ubsan by the image-B address relocator (the A-to-B address map, keyed by the image maps' symbol names and by code; GXA symbol keys kept), whose check table lists every changed numeral *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded; its first line is now the comment for machine-generated data.
   *)
(* Step 2 of the evt -> SRr seam at musl vfprintf: the ASAN SHADOW, on fuzz_segconf.asan-ubsan.
   (Its code is that of plugin-hostd/fuzz_command's lib/B/FMgxaSeamShadow.v with names, module paths and image numbers changed and its Require lines regrouped to take this library's lib/B copies of YG0n, YG0f, YG0d, YG0q and YA0n where that file takes lib/Reusable's; the two comments before this one give that file's history, except that the first ends on `TfibSyms -> SegBSyms` where that file's ends on `TfibSyms -> CmdBSyms`: this copy renamed CmdBSyms to SegBSyms.)
   The harness states ASan facts over its reader `aview tfibsegs H mem` (YG0n.v:24):
   `range_addressable rd SHADOW_OFF p n` (common/Reusable/YG0v.v) asks, for each byte x of [p, p + n), a shadow byte
   s at `shadow_of_addr SHADOW_OFF x = SHADOW_OFF + x / 8` with `saddr_ok x s` (common/Reusable/YG0v.v), and
   `amem_range p n` (YG0d.v:330) puts the range in low or high application memory.
   GXA states them over the CJ store (lib/CJ/RL/GXA/AsanFacts.v): `addr_byte`, `addressable`,
   `pf_rng`, `shadow_rw`, with the shadow byte at `a / 8 + ASAN_K` read SIGNED (`shadow_ok`).

   The two readers are the same function (FMgxaSeamBase.aview_mrd), the two shadow maps are the same
   map (ASAN_K = SHADOW_OFF), and a shadow byte the harness accepts is below 8, where the signed and
   unsigned readings agree (byte_signed_small).  So each harness fact becomes the GXA fact over
   `cjstore H mem` with no new premise, except pf_rng: GXA reads up to 7 bytes past each byte of the
   range (`app_mem (p + i + 7)`) and the byte just past it (`end_in_app`), which `amem_range p (n + 8)`
   gives.

   The musl prefix (GXA's musl_prefix_addressable, AsanFacts.v:83): the nine image bytes at
   `sym 0x1029e` = 0x10b77 (RT_IImgA.v:43) lie in this image's first zero-shadow range
   (0x10000, 0x20ff8 - 0x10000) (YF0m.v:2582-2583), which AR's am_zshadow (YG0n.v:224) covers whenever that
   range is in `as_zero_shadow B` (SegBSyms' ts_zsh gives it).  musl_prefix_of_AR states it for AR;
   musl_prefix_of_ARU states it for ARU (lib/B/Rt/RtPFupoison.v), the form the shared contract's
   ecall_preU carries: a user-poisoned shadow byte is the shadow of a live block's granule, and no
   live block meets the image (AR_client_img_law, YG0d.v:503). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK04 YK0i YK0s YK14 YK1b YK1a YK18 YP09.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0n.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG0a YG01.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0d YG0q YA0n.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05.

From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YB1v YF0m.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Rt Require Import RtPFupoison.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib Require Mem.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.Reloc Require Import RStep.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA Require AsanFacts.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import RT_IImgA FMgxaSeamBase.
Import ListNotations.
Local Open Scope Z_scope.

(* this image's first segment is [0x10000, 0x31000) *)
Lemma in_img_seg0 : forall a, 0x10000 <= a < 0x31000 -> in_img tfibsegs a.
Proof.
intros a Ha. unfold in_img.
assert (P : nth_error (map (fun s : Segment => (Z.of_N (seg_base s), Z.of_N (seg_size s))) tfibsegs) 0
            = Some (65536, 135168)) by (vm_compute; reflexivity).
destruct tfibsegs as [|s1 rest]; [discriminate|].
cbn [map nth_error] in P. injection P as P1 P2.
exists s1. split; [left; reflexivity|]. lia.
Qed.

(* GXA's musl prefix symbol on this image *)
Lemma sym_musl_prefix : @sym A_img 0x1029e = 0x10b77.
Proof. vm_compute. reflexivity. Qed.

Section Sh. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Variable B : asyms.

(* ---- one shadow byte ---- *)
Lemma byte_signed_small : forall b : byte, bv_unsigned b < 8 -> bv_signed b = bv_unsigned b.
Proof.
intros b Hb. pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R.
unfold bv_signed, bv_swrap, bv_wrap.
change (bv_half_modulus 8) with 128. change (bv_modulus 8) with 256.
Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_ok_of_saddr_ok : forall (b : byte) a,
  saddr_ok a (bv_unsigned b) -> @AsanFacts.shadow_ok a (bv_signed b).
Proof.
intros b a Hs. assert (H8 : bv_unsigned b < 8) by (destruct Hs as [H0|[_ H1]]; lia).
rewrite (byte_signed_small b H8). unfold AsanFacts.shadow_ok.
destruct Hs as [H0|[H1 H2]]; [left; exact H0 | right; lia].
Qed.

(* ---- application memory ---- *)
Lemma app_mem_of_amem_range : forall p n a,
  amem_range p n -> 0 <= p -> p <= a -> a < p + n -> @AsanFacts.app_mem a.
Proof.
intros p n a Hr Hp Hpa Ha. unfold amem_range, kLowMemEnd, kHighMemBeg, kHighMemEnd in Hr.
unfold AsanFacts.app_mem, AsanFacts.LOWMEM_END, AsanFacts.HIGHMEM_BEG, AsanFacts.APPMEM_END. lia.
Qed.

(* ---- addressable bytes and ranges ---- *)
Lemma addr_byte_of_view : forall H mem a,
  0 <= a -> @AsanFacts.app_mem a ->
  (exists s, aview tfibsegs H mem (shadow_of_addr SHADOW_OFF a) = Some s /\ saddr_ok a s) ->
  @AsanFacts.addr_byte A_img (cjstore H mem) a.
Proof.
intros H mem a _ Happ (s & Hs & Hok).
split; [exact Happ|].
assert (Hsa : shadow_of_addr SHADOW_OFF a = AsanFacts.shadow_addr a)
  by (unfold shadow_of_addr, SHADOW_OFF, AsanFacts.shadow_addr, AsanFacts.ASAN_K; lia).
rewrite Hsa, aview_mrd in Hs.
match type of Hs with option_map _ ?X = _ => destruct X as [b|] eqn:Eb end; cbn in Hs; [|discriminate].
injection Hs as <-.
exists b. split; [exact Eb | exact (shadow_ok_of_saddr_ok b a Hok)].
Qed.

Lemma addressable_of_view : forall H mem p n,
  0 <= p -> 0 <= n -> amem_range p n ->
  range_addressable (aview tfibsegs H mem) SHADOW_OFF p n ->
  @AsanFacts.addressable A_img (cjstore H mem) p n.
Proof.
intros H mem p n Hp Hn Hr HRA.
split; [exact Hp|]. split; [exact Hn|]. split.
- unfold amem_range, kLowMemEnd, kHighMemBeg, kHighMemEnd in Hr. unfold AsanFacts.APPMEM_END. lia.
- intros i Hi. apply addr_byte_of_view; [lia | | apply HRA; lia].
  exact (app_mem_of_amem_range p n (p + i) Hr Hp ltac:(lia) ltac:(lia)).
Qed.

Lemma pf_rng_of_view : forall H mem p n,
  0 <= p -> 0 <= n -> n <= 2 ^ 40 -> amem_range p (n + 8) ->
  range_addressable (aview tfibsegs H mem) SHADOW_OFF p n ->
  @AsanFacts.pf_rng A_img (cjstore H mem) p n.
Proof.
intros H mem p n Hp Hn Hn40 Hr HRA.
assert (Hr0 : amem_range p n) by (unfold amem_range in *; lia).
unfold AsanFacts.pf_rng, AsanFacts.end_in_app.
split; [exact Hn40|]. split; [exact (addressable_of_view H mem p n Hp Hn Hr0 HRA)|]. split.
- right. exact (app_mem_of_amem_range p (n + 8) (p + n) Hr Hp ltac:(lia) ltac:(lia)).
- intros i Hi. exact (app_mem_of_amem_range p (n + 8) (p + i + 7) Hr Hp ltac:(lia) ltac:(lia)).
Qed.

(* ---- the shadow is mapped, writable and readable ---- *)
Lemma shadow_rw_of_view : forall H mem,
  (forall a, @AsanFacts.in_shadow a -> apresent H mem a) ->
  @AsanFacts.shadow_rw A_img (cjstore H mem).
Proof.
intros H mem HP a Ha. destruct (HP a Ha) as (Hh & b & Hb).
pose proof (aview_vis_byte tfibsegs H mem a b Hh Hb) as Hv.
pose proof (mrd_of_view H mem a (bv_unsigned b) Hv) as Hm. rewrite byte_roundtrip in Hm.
assert (E : cjstore H mem (Mem.wa a) = Some b).
{ unfold cjstore, mrestrict, Mem.wa. rewrite Hh. exact Hb. }
split; [|exists b; exact Hm].
unfold wview. rewrite E. discriminate.
Qed.

(* ---- GXA's musl prefix ---- *)
(* the nine bytes at sym 0x1029e are addressable once their shadow reads as the harness accepts *)
Lemma musl_prefix_of_ra : forall H mem,
  range_addressable (aview tfibsegs H mem) SHADOW_OFF 0x10b77 9 ->
  @AsanFacts.musl_prefix_addressable A_img (cjstore H mem).
Proof.
intros H mem HRA. unfold AsanFacts.musl_prefix_addressable. rewrite sym_musl_prefix.
apply pf_rng_of_view; [lia | lia | lia | | exact HRA].
unfold amem_range, kLowMemEnd. lia.
Qed.

(* the one fact about B the prefix needs: this image's first zero-shadow range is B's *)
Lemma zsh_rodata_of_tfib : SegBSyms B -> In (0x10000, 0x20ff8 - 0x10000) (as_zero_shadow B).
Proof. intros HB. rewrite (ts_zsh B HB). unfold Tfib_zero_shadow. apply in_eq. Qed.

Lemma prefix_ra_of_AR : forall ly S W mem md,
  In (0x10000, 0x20ff8 - 0x10000) (as_zero_shadow B) -> AR tfibsegs B ly S W mem md ->
  range_addressable (aview tfibsegs (w_H W) mem) SHADOW_OFF 0x10b77 9.
Proof.
intros ly S W mem md HIn HAR.
pose proof (am_zshadow _ _ _ _ (proj1 HAR)) as HZ. unfold zshadow_ok in HZ.
rewrite Forall_forall in HZ.
pose proof (HZ (0x10000, 0x20ff8 - 0x10000) ltac:(unfold zero_shadow_ranges; right; exact HIn)) as HZ0.
cbn [fst snd] in HZ0.
apply (range_addressable_sub _ _ 0x10000 (0x20ff8 - 0x10000)); [| lia | lia].
apply zero_shadow_range; [reflexivity | reflexivity | exact HZ0].
Qed.

Lemma musl_prefix_of_AR : forall ly S W mem md,
  In (0x10000, 0x20ff8 - 0x10000) (as_zero_shadow B) -> AR tfibsegs B ly S W mem md ->
  @AsanFacts.musl_prefix_addressable A_img (cjstore (w_H W) mem).
Proof.
intros ly S W mem md HIn HAR. apply musl_prefix_of_ra.
exact (prefix_ra_of_AR ly S W mem md HIn HAR).
Qed.

(* the same under ARU: the walk runs on mem, AR holds of unpoison U mem; the prefix's shadow bytes are
   not user-poisoned, because no live block meets the image *)
Lemma musl_prefix_of_ARU : forall ly S U W mem md,
  In (0x10000, 0x20ff8 - 0x10000) (as_zero_shadow B) -> ARU tfibsegs B ly S U W mem md ->
  @AsanFacts.musl_prefix_addressable A_img (cjstore (w_H W) mem).
Proof.
intros ly S U W mem md HIn HU. pose proof (ARU_AR tfibsegs B ly S U W mem md HU) as HAR.
apply musl_prefix_of_ra. intros x Hx.
destruct (prefix_ra_of_AR ly S W (unpoison U mem) md HIn HAR x Hx) as (s & Hs & Hok).
exists s. split; [|exact Hok].
assert (NB : forall p n, In (p, n) (ablocks B ly S) -> ~ (p <= x < p + req_size n)).
{ intros p n Hb Hpx.
  destruct (al_client_img _ _ (AR_laws_ok tfibsegs B) ly S W (unpoison U mem) md x HAR
              (or_introl (ex_intro _ p (ex_intro _ n (conj Hb Hpx))))) as [_ NI].
  apply NI. apply in_img_seg0. lia. }
pose proof (ARU_shadow_out_block tfibsegs B ly S U W mem md x HU ltac:(lia) NB) as E.
rewrite (ARU_view_out tfibsegs B ly S U W mem md (shadow_of_addr SHADOW_OFF x) HU E). exact Hs.
Qed.

End Sh.

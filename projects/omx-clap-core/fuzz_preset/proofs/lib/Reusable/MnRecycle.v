(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: 3 line numbers in comments corrected. *)
(* Theorem Labs, 2026-10-29 (p102 row N9-MNARM; task MEMNORM): statements.
   rule 24: no function proved (kind: statements - the memnorm-keeping twins of QuarantineCallback::Recycle
   (0x3359c) and SizeClassAllocator64LocalCache::Deallocate (0x339a0) inside the drain's DoRecycle; cgif proofs
   DGif1dr.dgif1_rchunk_cgif (YFfs / YFg7 primary arm, YFg9 / YFg8 secondary arm) and dgif1_cdealloc_cgif (YFg0),
   through DGif1dI).
   WHY INSIDE THE WALK.  At cgif the owned set [aowned] meets the read-only segment [0x10000, 0x30000) (YF0m.v:280-287
   Tfib_owned_static: (0x102e8, 8) .. (0x20e62, 0x1e), (0x1cccb, 21) .. (0x2146c, 2)), so the callee post's raw frame
   DIfaceR.acall_raw_x (outside the owned sets, the scratch and E: mem' = mem) admits a ROM byte copied into the overlay
   at an owned address and does not give the keep.  The keep is proved inside the callee walk, per runner phase, from
   the phase's own write window (proof route: st_ok + frame_of as preset's YGcallMxmn.v:1010
   memnorm_frame_of; the mmap / munmap nodes by MemnormGk.klaw_commit3 / klaw_munmap and MemnormG.amreal_m_node, in    lib/Reusable/MemnormGk.v / MemnormG.v; this tree no longer has those files).
   STATEMENT SHAPE: ErrnoG's raw add-on with `MemnormT.memnorm_keep im_segs mem mem'` next to
   `errno_kept B mem mem'` in the SAME post (amreal has no rule that joins two contracts). Additive: ErrnoG, DIfaceR and
   every existing statement are unchanged.
   - [de_rchunk_m_t] / [de_cdealloc_m_t]: ErrnoG.de_rchunk_t / de_cdealloc_t (ErrnoG.v:276-288 / :300-311) with the
     keep right after errno_kept;
   - [de_rchunk_em_e] / [de_cdealloc_em_e]: they give the ErrnoG forms (drop the keep; Qed);
   - [DIfaceREm]: ErrnoG.DIfaceRE's four fields at the keep forms, and [DIfaceREm_RE] (Qed). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG0a YG01 YG04 YG03 YG0f YG0v YG0n YG0d YG0s YG0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import DMspec DMiface.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import DeallocG ImgBase ImgBaseDG DGif0 DIfaceR.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require ErrnoG MemnormT.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import MnEnq MnDrain.
Import ListNotations.
Open Scope Z_scope.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {IM : AImg} {DI : DImg}.
Local Open Scope am_scope.
Section rc.
Variable B : asyms.
Variable ARXr : Z -> alayout -> astate -> world im_segs -> (word -> option byte) -> Model -> Prop.
Variable AOX : alayout -> astate -> Z -> Prop.
Variable DRq : astate -> list chunk -> list Z -> Prop.
Definition de_rchunk_m_t : Prop :=
forall inst ly X k ks zs cbp W regs mem md,
rcc_pre_x B ARXr inst ly X k cbp W regs mem md -> DRq X (k :: ks) zs ->
amreal im_segs (recycle_chunk k X) W (cfg_at im_segs dg_rchunk regs mem md)
(fun r W' c' => exists regs' mem' md',
  c' = cfg_at im_segs (raZ regs) regs' mem' md' /\
  acall_post_x B ARXr AOX inst KSTACK_CF ly X W regs mem md (fun _ => False) ly (snd r) W' regs' mem' md' /\
  acall_raw_x B AOX inst KSTACK_CF ly X W regs mem md (fun _ => False) ly (snd r) W' regs' mem' md' /\
  ErrnoG.errno_kept B mem mem' /\
  MemnormT.memnorm_keep im_segs mem mem' /\
  (forall a, 0 <= a < 2 ^ 64 -> YFeuC.puser ly X a -> ~ (ck_base B ly k <= a < ck_base B ly k + ck_extent k) ->
   aview im_segs (w_H W') mem' a = aview im_segs (w_H W) mem a) /\
  (forall a, YFeuC.puser ly X a -> YFeuC.puser ly (snd r) a) /\
  DRq (snd r) ks zs /\ st_cache_inited (snd r) = true /\ (forall a, AOX ly (snd r) a -> AOX ly X a)).
Definition de_cdealloc_m_t : Prop :=
forall inst ly X its z zs W regs mem md,
cd_pre_x B ARXr inst ly X z W regs mem md -> DRq X its (z :: zs) ->
amreal im_segs (cache_dealloc kBatchClass z X) W (cfg_at im_segs dg_cdealloc regs mem md)
(fun r W' c' => exists regs' mem' md',
  c' = cfg_at im_segs (raZ regs) regs' mem' md' /\
  acall_post_x B ARXr AOX inst KSTACK_CF ly X W regs mem md (fun _ => False) ly (snd r) W' regs' mem' md' /\
  acall_raw_x B AOX inst KSTACK_CF ly X W regs mem md (fun _ => False) ly (snd r) W' regs' mem' md' /\
  ErrnoG.errno_kept B mem mem' /\
  MemnormT.memnorm_keep im_segs mem mem' /\
  (forall a, 0 <= a < 2 ^ 64 -> YFeuC.puser ly X a -> aview im_segs (w_H W') mem' a = aview im_segs (w_H W) mem a) /\
  (forall a, YFeuC.puser ly X a -> YFeuC.puser ly (snd r) a) /\
  DRq (snd r) its zs /\ st_cache_inited (snd r) = true /\ (forall a, AOX ly (snd r) a -> AOX ly X a)).

Lemma de_rchunk_em_e : de_rchunk_m_t -> ErrnoG.de_rchunk_t B ARXr AOX DRq.
Proof.
intros H inst ly X k ks zs cbp W regs mem md P D.
eapply amreal_mono; [| exact (H inst ly X k ks zs cbp W regs mem md P D)].
intros r W' c' (regs' & mem' & md' & Hc & HP & HR & HE & _ & HT).
exists regs', mem', md'. split; [exact Hc|]. split; [exact HP|]. split; [exact HR|]. split; [exact HE | exact HT].
Qed.
Lemma de_cdealloc_em_e : de_cdealloc_m_t -> ErrnoG.de_cdealloc_t B ARXr AOX DRq.
Proof.
intros H inst ly X its z zs W regs mem md P D.
eapply amreal_mono; [| exact (H inst ly X its z zs W regs mem md P D)].
intros r W' c' (regs' & mem' & md' & Hc & HP & HR & HE & _ & HT).
exists regs', mem', md'. split; [exact Hc|]. split; [exact HP|]. split; [exact HR|]. split; [exact HE | exact HT].
Qed.
End rc.

(* ErrnoG.DIfaceRE at the keep forms *)
Section b.
Variable B : asyms.
Variable U : list Z -> astate -> Prop.
Variable ARX : Z -> alayout -> astate -> world im_segs -> (word -> option byte) -> Model -> Prop.
Variable ARXr : Z -> alayout -> astate -> world im_segs -> (word -> option byte) -> Model -> Prop.
Variable AOX : alayout -> astate -> Z -> Prop.
Variable rpre : astate -> Z -> Prop.
Variable lpost : astate -> Prop.
Variable fpre : alayout -> astate -> world im_segs -> (word -> option byte) -> sptr -> Z -> Prop.
Variable dpost : Z -> alayout -> astate -> world im_segs -> list Z -> Z -> (word -> option byte) -> Prop.
Variable dbody : astate -> M unit.
Variable L24 : Z.
Variable QB : astate -> Prop.
Variable DRq : astate -> list chunk -> list Z -> Prop.
(* DGif0.DIface's memory predicate at Put's call of Enqueue (DIfaceR.enq_spec_g's premise). *)
Variable MP : (word -> option byte) -> Prop.
Record DIfaceREm : Prop := {
  dem_enqueue : de_enqueue_m_t B U ARX AOX rpre lpost fpre dpost L24 QB MP;
  dem_drain : de_drain_m_t B ARX AOX dbody L24 QB;
  dem_rchunk : de_rchunk_m_t B ARXr AOX DRq;
  dem_cdealloc : de_cdealloc_m_t B ARXr AOX DRq
}.
Lemma DIfaceREm_RE : DIfaceREm -> ErrnoG.DIfaceRE B U ARX ARXr AOX rpre lpost fpre dpost dbody L24 QB DRq MP.
Proof.
intros [HE HD HR HC]. constructor.
- exact (de_enqueue_em_e B U ARX AOX rpre lpost fpre dpost L24 QB MP HE).
- exact (de_drain_em_e B ARX AOX dbody L24 QB HD).
- exact (de_rchunk_em_e B ARXr AOX DRq HR).
- exact (de_cdealloc_em_e B ARXr AOX DRq HC).
Qed.
End b.
End d.

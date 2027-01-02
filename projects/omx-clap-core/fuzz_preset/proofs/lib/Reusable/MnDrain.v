(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: 2 line numbers in comments corrected. *)
(* Theorem Labs, 2026-10-29 (p102 row N9-MNARM; task MEMNORM): statements.
   rule 24: no function proved (kind: statements - the memnorm-keeping twin of the Quarantine::Drain callee
   contract at Put's call, used by the Deallocate drain arm (DGfz); cgif proof DGif1d.dr_drain_cgif (removed in this series) =
   DGif1df.tfib_drain_ok_cf with DGif1dr's recycle fields (in the released files lib/AU/DGif1df.v / DGif1dr.v, deleted in this series), cut memory DMiface.dmem_q over dwin_q).
   WHY INSIDE THE WALK.  At cgif the owned set [aowned] meets the read-only segment [0x10000, 0x30000) (YF0m.v:280-287
   Tfib_owned_static: (0x102e8, 8) .. (0x20e62, 0x1e), (0x1cccb, 21) .. (0x2146c, 2)), so the callee post's raw frame
   DIfaceR.acall_raw_x (outside the owned sets, the scratch and E: mem' = mem) admits a ROM byte copied into the overlay
   at an owned address and does not give the keep.  The keep is proved inside the callee walk, per runner phase, from
   the phase's own write window (proof route: st_ok + frame_of as preset's YGcallMxmn.v:1010
   memnorm_frame_of; the mmap / munmap nodes by MemnormGk.klaw_commit3 / klaw_munmap and MemnormG.amreal_m_node, in    lib/Reusable/MemnormGk.v / MemnormG.v; this tree no longer has those files).
   STATEMENT SHAPE: ErrnoG's raw add-on with `MemnormT.memnorm_keep im_segs mem mem'` next to
   `errno_kept B mem mem'` in the SAME post (amreal has no rule that joins two contracts). Additive: ErrnoG, DIfaceR and
   every existing statement are unchanged.
   - [de_drain_m_t]: ErrnoG.de_drain_t (ErrnoG.v:366) at MnEnq.acall_raw_em_x;
   - [de_drain_em_e]: it gives ErrnoG.de_drain_t (drop the keep; Qed). *)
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
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import MnEnq.
Import ListNotations.
Open Scope Z_scope.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {IM : AImg} {DI : DImg}.
Local Open Scope am_scope.
Section b.
Variable B : asyms.
Variable ARX : Z -> alayout -> astate -> world im_segs -> (word -> option byte) -> Model -> Prop.
Variable AOX : alayout -> astate -> Z -> Prop.
Variable dbody : astate -> M unit.
Variable L24 : Z.
Variable QB : astate -> Prop.

(* Quarantine::Drain at Put's call: ErrnoG.de_drain_t with the keep *)
Definition de_drain_m_t : Prop := drain_spec_g B ARX AOX dbody L24 QB (acall_raw_em_x B AOX).

Lemma de_drain_em_e : de_drain_m_t -> ErrnoG.de_drain_t B ARX AOX dbody L24 QB.
Proof.
intros H inst ly X W regs mem md PRE.
eapply amreal_mono; [| exact (H inst ly X W regs mem md PRE)].
intros r W' c' (regs' & mem' & md' & Hc & HP & (HR & HE & _)).
exists regs', mem', md'. split; [exact Hc|]. split; [exact HP | split; [exact HR | exact HE]].
Qed.
End b.
End d.

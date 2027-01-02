(* A call site inside an FP-capable run: the site lemmas (YL0d.v, AvSiteSR.v) are stated with legacy st_ok at a
   fixed FP state, which pins the machine's FP registers; so st_okF before the call (at fx := fp_of ms) and st_ok
   after it give st_okF after it, with the symbolic FP registers kept. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
FStep YN3v YL01 YL0d.
Import ListNotations.
Open Scope Z_scope.
Section d.
Variable segs : list Segment.
Definition post_stateF (ss : sstate) (ra : Z) (k : nat) (rs2 : smem) : sstate :=
mkSST ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (ss_fregs ss) rs2 None (ss_facts ss).
Lemma st_okF_post : forall E E' ss ms ms' ra k rs2,
st_okF segs E ss ms -> env_agree k E E' -> regs_atoms_lt k (ss_fregs ss) = true ->
@st_ok segs (fp_of ms) E' (post_state ss ra k rs2) ms' ->
st_okF segs E' (post_stateF ss ra k rs2) ms'.
Proof.
intros E E' ss ms ms' ra k rs2 HF HA Hat HS.
pose proof (st_okF_fregs_ok segs E ss ms HF) as Hf. pose proof (st_okF_frm segs E ss ms HF) as Hc.
apply (st_ok_to_F segs (fp_of ms)).
- exact HS.
- cbn [fp_regs fp_of]. exact (fregs_ok_agree k E E' _ _ HA Hat Hf).
- exact Hc.
Qed.
End d.
Print Assumptions st_okF_post.

(** * GzInst.GzBridgesSW — strerror's callee contract at GzStW (       , HNE-3     (v) at the W env; gzio row 1 under
      R1 at alloc_forced_cfg; DRAFT in        's R1 twin)

    R0's [MgU.GzR.GzReadCallsG.strerror_spec] at the GzStW instance with musl's table as the model ([GzStrerrorW]), from
    g-residue's walk [MgU.GzInst.GzStrerrorP.gz_strerror_ok] (17:34Z): its env facts are GzEnvW's [gW_env_facts], its frame
    reflexivity GzEnv's with [rd_keepW]'s. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzStrerrorP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS IS : Type}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation opsW := (gzopsW gm_strerrorW vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                                i_reset i_end).

Lemma br_strerrorW : forall ss, MgU.GzR.GzReadCallsG.strerror_spec usegs opsW ss genvW gframeW.
Proof.
  intros ss. apply (gz_strerror_ok opsW (fun _ _ => eq_refl) (fun _ => eq_refl) ss genvW gframeW).
  - intros c s m sp X. split; [apply g_frame_refl| apply rd_keepW_refl].
  - intros c s m O sp tp lo H. exact (proj1 (gW_env_facts c s m O sp tp lo H)).
  - intros c s m O sp tp lo H. exact (proj1 (proj2 (gW_env_facts c s m O sp tp lo H))).
  - intros c s m O sp tp lo H. exact (proj2 (proj2 (gW_env_facts c s m O sp tp lo H))).
Qed.

End WithCeiling.

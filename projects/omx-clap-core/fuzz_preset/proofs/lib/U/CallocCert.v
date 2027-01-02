From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YM05 YO0d YN2b.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.U.Reusable Require Import YH02.
Theorem src0_calloc_realizes {fx : YK11.FPState} {rc : YM05.RunCeil} : calloc_realizes src0_msyms (MRx src0_msyms).
Proof. intros pc L A regs mem md m n Hpc. cbn in Hpc. discriminate Hpc. Qed.

(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                       md5                                 ; copied; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* unit-d            (W6 restate,          ): copy of                       md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (0 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (M0 inflate bridge): W5R's region-form inflate statement at any totals, closed
   (Zr_probe_rgM.inflate_proofGR_PM's proof, without the      's planted axiom), for the bridge to cite. NEW file. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.Prog asan_agrees.Spec.ZApi plain_halts.Spec.ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_inffast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_updwin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_infl_rgM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_inflate_ok_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem inflate_closedGR_PM : forall R : zreps, zr_i R = zr_i_def -> inflate_stmtGR_PM R.
Proof.
  intros R ER.
  exact (inflate_okGR_PM rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof
           inflate_fast_proof adler32_g updwin_have_g updwin_ret_block_g R ER).
Qed.

End WithCeiling0.

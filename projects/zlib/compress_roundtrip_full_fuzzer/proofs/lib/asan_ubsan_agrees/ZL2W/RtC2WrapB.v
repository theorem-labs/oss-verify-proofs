(*                           (          s2, the compress2 B J proof): pc-inflate's pipeline carry of ZL2W/RtC2Wrap.v (bx/both/c2j4-out, relocated A -> B, md5                                 ) under its B name, with the B names of its carried siblings and the W5BD layer (W5AD -> W5BD). *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*               (          ): ZL2W/RtC2WrapB.v from ZL2W/RtC2WrapB.v, stage md5                                  *)
(** * ZL2W.RtC2WrapB — deflateInit_ (       ), compress2's callee: the 7-instruction wrapper to deflateInit2_ (       )
      at Z_DEFLATED / windowBits 15 / memLevel 8 / Z_DEFAULT_STRATEGY (              ,           ).  NEW.
    mv a7, a3 (stream_size); mv a6, a2 (version); li a2, 8; li a3, 15; li a4, 8; li a5, 0;          . *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA ITree Nodes RzCPS Arr Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma dinit_wrap_w : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt asegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz 8) (wz 15) (wz 8) (wz 0) a2 a3 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz 0x882c0) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x882a4) fc None m (seg_rom asegs)).
Proof.
  intros.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

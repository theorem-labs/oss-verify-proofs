(** * W5V.U.Z_trees_ifaceGE — _tr_flush_block's contract at every deflateInit2 geometry AS THE UBSAN DEFLATE SIDE
      USES IT (                  , the UBSan deflate-arm G layer).

    The U base's deflate sites assume [tr_flush_block_stmtE] (W5V/U/Z_defl_iface): Z_trees_iface's contract plus the
    premise [fb_entry s last], because the UBSan trees prove [tr_flush_block_stmtU] (with [fb_ubsan]) and
    W5V/U/Z_tr_fbubsan.flush_ubsan_facts gives [fb_ubsan] from [fb_entry].  mmap-port's pkg-w5v-r1b
    [tr_flush_block_stmtG] (plain's form) has no such premise, so the trees could close it only with [fb_ubsan] from
    [fb_safe] and [BINV] alone, which the U base never proves.  [tr_flush_block_stmtEG] is pkg's
    [tr_flush_block_stmtG] with [fb_entry s last] after [fb_safe] (stmtE's place); the U G deflate sites assume it, and
    Z_tr_fb11G.tr_flush_block_of_entryG derives it from [tr_flush_block_stmtUG].  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees SendModel RefFlushBlk13 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition tr_flush_block_stmtEG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (buf : option Z) (len last lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L s -> dszG s WS HS LB -> mem_inv psegs m -> relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) s -> fb_safe s buf len last -> fb_entry s last -> fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  a0 = wz (dl_As L) -> a1 = wz (match buf with Some off => dl_Aw L + off | None => 0 end) -> a2 = wz len -> a3 = wz last ->
  evt psegs (tr_flush_block_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s buf len last lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_TR_FLUSH_BLOCK) fc None m (seg_rom psegs)).

(** pkg's contract implies this one (one more premise). *)
Lemma tr_flush_block_stmtEG_of_G : tr_flush_block_stmtG -> tr_flush_block_stmtEG.
Proof.
  intros H. unfold tr_flush_block_stmtEG. intros. eapply H; eassumption.
Qed.

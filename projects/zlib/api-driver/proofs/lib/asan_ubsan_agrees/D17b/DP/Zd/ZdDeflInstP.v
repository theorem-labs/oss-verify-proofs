(*              (Part D, ZD2_P,           ): the P instance of Defl6xApip.deflate_run6pg at ZdSafe0bP.SAFEG6pB, all five
   strategies with FB6 for the four that flush a block, as U's D6U/DeflInst6x:           's       ZProbeInstFHR with
   FB6 in place of fb_safe. P's only flush-block instance is TFB6_14p's at fb_safe; its contract is contravariant in the
   SAFE and FB6 implies fb_safe (FB6's first conjunct), so tfb6p_FB6 is one line. NEW. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Memset6_runp TrStored6p DeflSlow6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p TrFlushBits6p TrAlign6p TreesApi6p DeflSlow6_11p TFB6_14p
  DeflStored6p_B Defl6p_calls Defl6xApip Defl6x_Tp DeflInst6xp DeflHuff6p_3 DeflHuff6p_8 DeflRle6p_5 DeflRle6p_8
  DeflFast6p_6 DeflFast6p_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafe0bP.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** _tr_flush_block at FB6 *)
Lemma tfb6p_FB6 : TreesApi6p.tr_flush_block_run6p FB6.
Proof.
  intros F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC BR SUB RET BR6 BI RC SAFE.
  exact (TFB6_14p.tr_flush_block_run6p_ok F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC BR SUB RET BR6 BI RC
           (proj1 SAFE)).
Qed.

(** deflate() at any gzhead on the dsl plain image, every strategy *)
Theorem deflate_run6pg_PB : Defl6x_T0.CORE_NULL -> Defl6xApip.deflate_run6pg CalleeKits6p.ROM6p ZdSafe0bP.SAFEG6pB.
Proof.
  intros NULLG.
  exact (Defl6x_Tp.deflate_run6p_okgx NULLG CalleeKits6p.ROM6p ZdSafe0bP.STS6pB ZdSafe0bP.FAS6pB ZdSafe0bP.SLS6pB
           ZdSafe0bP.HUS6pB ZdSafe0bP.RLS6pB CalleeKits6p.memcpy_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
           (DeflInst6xp.lz_arm6p_stored CalleeKits6p.ROM6p ZdSafe0bP.STS6pB
              (DeflStored6p_B.deflate_stored_run6p_ok CalleeKits6p.ROM6p CalleeKits6p.memcpy_run6p_ok
                 TrFlushBits6p.tr_flush_bits_run6p_ok CalleeKits6p.adler32_run6p_ok CalleeKits6p.rom_local6p_ok))
           (DeflFast6p_8.lz_arm6p_fast CalleeKits6p.ROM6p ZdSafe0bP.FAS6pB
              (DeflFast6p_6.deflate_fast_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (Defl6p_calls.lz_arm6p_slow CalleeKits6p.ROM6p ZdSafe0bP.SLS6pB
              (DeflSlow6_11p.deflate_slow_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (DeflHuff6p_8.lz_arm6p_huff CalleeKits6p.ROM6p ZdSafe0bP.HUS6pB
              (DeflHuff6p_3.deflate_huff_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (DeflRle6p_8.lz_arm6p_rle CalleeKits6p.ROM6p ZdSafe0bP.RLS6pB
              (DeflRle6p_5.deflate_rle_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           CalleeKits6p.rom_local6p_ok memset_run6p_ok tr_stored_block_run6p_ok TrAlign6p.tr_align_run6p_ok).
Qed.
End FXG.

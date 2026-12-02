(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState FB6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Memset6_runp TrStored6p DeflSlow6_1pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p TrFlushBits6p TrAlign6p TreesApi6p DeflSlow6_11pE TFB6_14p DeflStored6p_BE Defl6p_callsE Defl6xApipE Defl6x_TpE DeflInst6xpE DeflHuff6p_3E DeflHuff6p_8E DeflRle6p_5E DeflRle6p_8E DeflFast6p_6E DeflFast6p_8E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdSafe0bPE.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma tfb6p_FB6 : TreesApi6p.tr_flush_block_run6p FB6.
Proof.
  intros F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC BR SUB RET BR6 BI RC SAFE.
  exact (TFB6_14p.tr_flush_block_run6p_ok F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC BR SUB RET BR6 BI RC
           (proj1 SAFE)).
Qed.

 
Theorem deflate_run6pg_PB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U.Defl6x_T0.CORE_NULL -> Defl6xApipE.deflate_run6pg CalleeKits6p.ROM6p ZdSafe0bPE.SAFEG6pB.
Proof.
  intros NULLG.
  exact (Defl6x_TpE.deflate_run6p_okgx NULLG CalleeKits6p.ROM6p ZdSafe0bPE.STS6pB ZdSafe0bPE.FAS6pB ZdSafe0bPE.SLS6pB
           ZdSafe0bPE.HUS6pB ZdSafe0bPE.RLS6pB CalleeKits6p.memcpy_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
           (DeflInst6xpE.lz_arm6p_stored CalleeKits6p.ROM6p ZdSafe0bPE.STS6pB
              (DeflStored6p_BE.deflate_stored_run6p_ok CalleeKits6p.ROM6p CalleeKits6p.memcpy_run6p_ok
                 TrFlushBits6p.tr_flush_bits_run6p_ok CalleeKits6p.adler32_run6p_ok CalleeKits6p.rom_local6p_ok))
           (DeflFast6p_8E.lz_arm6p_fast CalleeKits6p.ROM6p ZdSafe0bPE.FAS6pB
              (DeflFast6p_6E.deflate_fast_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (Defl6p_callsE.lz_arm6p_slow CalleeKits6p.ROM6p ZdSafe0bPE.SLS6pB
              (DeflSlow6_11pE.deflate_slow_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (DeflHuff6p_8E.lz_arm6p_huff CalleeKits6p.ROM6p ZdSafe0bPE.HUS6pB
              (DeflHuff6p_3E.deflate_huff_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           (DeflRle6p_8E.lz_arm6p_rle CalleeKits6p.ROM6p ZdSafe0bPE.RLS6pB
              (DeflRle6p_5E.deflate_rle_run6p_ok CalleeKits6p.ROM6p FB6 CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 tfb6p_FB6 CalleeKits6p.rom_local6p_ok))
           CalleeKits6p.rom_local6p_ok memset_run6p_ok tr_stored_block_run6p_ok TrAlign6p.tr_align_run6p_ok).
Qed.
End FXG.

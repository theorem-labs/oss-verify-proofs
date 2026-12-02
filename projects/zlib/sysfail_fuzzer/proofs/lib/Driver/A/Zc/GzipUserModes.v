(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserTableFrame UncompressDecodeLayoutA.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHpA UncompressModesA GzipUserTableService.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA GzipOutputAllModesA GzipOutputLengthExtraA GzipOutputLenA7aA
  GzipOutputTabR3aA GzipOutputLlR6aA GzipOutputClR11aA.
Local Open Scope Z_scope.
Module T := GzipOutputTableInputA.
Module M := GzipOutputAllModesA.
Module E := GzipOutputLengthExtraA.
Module D := GzipOutputLenA7aA.
Module I := AInstanceFSA.

Section Decoder.
Context {fx : FPState} {rc : runConstT}.
Local Notation hp := (ZcHpA.HPZ I.AI_SA).

Lemma run : T.native_loop hp.
Proof.
  pose proof (D.len_armA_L7K E.lenext_nzA_ok E.lenext_ztailA_ok) as len.
  pose proof (D.len__armA_L7K E.lenext_nzA_ok E.lenext_ztailA_ok) as start_len.
  assert (tables := GzipUserTableService.ITCZ I.AI_SA UncompressModesA.ITF_Z).
  specialize (tables ltac:(intros L r r' s s' blocks mem mem' h h'; rewrite I.AI_SA_E in h, h';
    exact (I.AHI_fixed L r r' s s' blocks mem mem' h h'))).
  apply T.run_loop. intros m range.
  destruct (Z.eq_dec m TABLE) as [->|n1].
  { apply T.from_table. exact (GzipOutputTabR3aA.arm_TABLE_H hp (GzipUserTableFrame.HP_mfIZ _ UncompressDecodeLayoutA.shadow UncompressDecodeLayoutA.blocks) tables start_len). }
  destruct (Z.eq_dec m LENLENS) as [->|n2].
  { apply T.from_table. exact (GzipOutputLlR6aA.arm_LENLENS_H hp (GzipUserTableFrame.HP_mfIZ _ UncompressDecodeLayoutA.shadow UncompressDecodeLayoutA.blocks) tables start_len). }
  destruct (Z.eq_dec m CODELENS) as [->|n3].
  { apply T.from_table, T.from_frame. exact (GzipOutputClR11aA.arm_CODELENS_W hp (GzipUserTableFrame.HP_mfIZ _ UncompressDecodeLayoutA.shadow UncompressDecodeLayoutA.blocks) tables start_len). }
  destruct (Z.eq_dec m LEN_) as [->|n4]; [exact (T.from_length _ _ start_len)|].
  destruct (Z.eq_dec m LEN) as [->|n5]; [exact (T.from_length _ _ len)|].
  assert (known : In m M.modes \/ In m M.headers).
  { unfold M.modes, M.headers. cbn [In].
    unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE,
      TYPEDO, STORED, COPY_, COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST,
      DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in *. lia. }
  intros v rng w regs mem input. exact (M.covered hp m known v rng w regs mem (proj1 (proj2 input))).
Qed.
End Decoder.

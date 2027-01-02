(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAIface.

 
Record ck_call_siteSA_stmt : Prop := mkCkCallSA {
  ckc_adler32_z : adler32_z_stmtA;           ckc_adler32 : adler32_stmtA;
  ckc_crc32_z : crc32_z_stmtA;               ckc_crc32 : crc32_stmtA;
  ckc_adler32_z_null : adler32_z_null_stmtA; ckc_adler32_null : adler32_null_stmtA;
  ckc_crc32_z_null : crc32_z_null_stmtA;     ckc_crc32_null : crc32_null_stmtA;
  ckc_crc32_combine : crc32_combine_stmtA;   ckc_crc32_combine_gen : crc32_combine_gen_stmtA;
  ckc_crc32_combine_op : crc32_combine_op_stmtA;
  ckc_adler32_combine : adler32_combine_stmtA }.

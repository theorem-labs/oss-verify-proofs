(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition GZ_FETCH : Z := (addr! AddrUS.f_gz_fetch).
Definition GZ_ERROR_FN : Z := (addr! AddrUS.f_gz_error).
Definition GDC_DECOMP : Z := (addr! AddrUS.f_gz_decomp).
Definition GI_READ : Z := (addr! AddrUS.f_tramp_sys_read).    
Definition GI_MALLOC : Z := (addr! AddrUS.f_tramp_malloc).    
Definition GI_MEMCPY : Z := (addr! AddrUS.f_memcpy).
Definition GAV_STRERROR : Z := (addr! AddrUS.f_strerror).
Definition GAV_GZERROR : Z := (addr! AddrUS.f_gz_error).

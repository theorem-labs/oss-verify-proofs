(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition GZ_FETCH : Z := (addr! AddrPS.f_gz_fetch).
Definition GZ_ERROR_FN : Z := (addr! AddrPS.f_gz_error).
Definition GDC_DECOMP : Z := (addr! AddrPS.f_gz_decomp).
Definition GI_READ : Z := (addr! AddrPS.f_tramp_sys_read).    
Definition GI_MALLOC : Z := (addr! AddrPS.f_tramp_malloc).    
Definition GI_MEMCPY : Z := (addr! AddrPS.f_memcpy).
Definition GAV_STRERROR : Z := (addr! AddrPS.f_strerror).
Definition GAV_GZERROR : Z := (addr! AddrPS.f_gz_error).

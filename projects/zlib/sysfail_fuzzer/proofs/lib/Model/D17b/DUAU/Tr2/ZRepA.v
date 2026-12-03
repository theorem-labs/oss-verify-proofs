(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require AddrAUo.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookStmt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

 
Record hook_kindA : Type := mkHKA { hka_za : Z; hka_zf : Z; hka_hdr : Z }.
Definition HKA_FA : hook_kindA :=
  mkHKA A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE A_hookStmt.HOOK_HDR_A.



Definition grant_atA (hdr : Z) (L : N -> option ablk3) (b : N) (ptr n : Z) : Prop :=
  exists blk, L b = Some blk /\ ptr = snd (fst blk) + hdr /\ ptr + n <= snd (fst blk) + snd blk.
Definition ogrant_atA (hdr : Z) (L : N -> option ablk3) (ob : option N) (ptr n : Z) : Prop :=
  match ob with Some b => grant_atA hdr L b ptr n | None => ptr = 0 end.



Definition gzh_addrA (HA : Z -> option Z) (id a : Z) : Prop :=
  if id =? 0 then a = 0 else 0 < id /\ HA id = Some a /\ 0 < a < 2^64.



Definition zsrepA (mok : Z -> Z -> Prop) (za zf : Z) (m : mem) (pv S : Z) (z : zstrm) : Prop :=
  rw_cells psegs m (pv + AddrAUo.o_z_stream__state) [C8 (Z_to_bv 64 S)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__zalloc) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__zfree) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__opaque) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
  /\ (exists ma, mok (zs_msg z) ma /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__msg) [C8 (Z_to_bv 64 ma)])
  /\ (exists ni ai no ao rs : word,
        rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [C4 ai]
        /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [C4 ao]
        /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__reserved) [C8 rs])
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ 0 <= zs_adler z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64.

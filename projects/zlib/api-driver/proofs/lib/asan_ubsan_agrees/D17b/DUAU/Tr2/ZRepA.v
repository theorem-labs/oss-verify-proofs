(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/ZRepA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/ZRepA.v (            unreplayed edition, md5
   7d3d496e2158e5cf07e61a6abeb5796f) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 G1 (                  ): struct offsets AddrA.o_<x> -> D17b/DUAU/Tr2/AddrAUo.o_<x> (      AddrAU has no o_ rows;
   AddrAUo = the 121 identical rows of r2 DUA AddrA). *)
(* pc-inflate (the ASan librep instance, ZRepA r0,           ,          ): the pieces srep_infA (pc-inflate's ZiRepA)
   and srep_defA (            's ZdRepA) share, on the dsl ASan image: the twin of          
   What differs from U:
   - a grant lies in an ASan heap block of LibRepA's block map (ablk3 = (model pointer, address, request size)); the
     dsl's fault-injection hooks (DUA/Zi/A_hookStmt: A_FA_ZALLOC / A_FA_ZFREE) put the same 32-byte header first;
   - strm->msg is a RELATION [mok] (          on ASan each file keeps its own copy of a message text, and inflate_fast
     stores inffast.c's copy): each representation passes its own (ZiRepA: Z_NULL or inflate's texts; ZdRepA:
     deflate's z_errmsg entries), so the z_stream part is written once;
   - addresses through AddrAU. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (*             G1: struct offsets *)   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.   (* A_FA_ZALLOC, A_FA_ZFREE, HOOK_HDR_A *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** *** the hook kind (U's hook_kind): the zalloc / zfree a stream carries and where a grant's payload sits in its block *)
Record hook_kindA : Type := mkHKA { hka_za : Z; hka_zf : Z; hka_hdr : Z }.
Definition HKA_FA : hook_kindA :=
  mkHKA A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE A_hookStmt.HOOK_HDR_A.

(** *** the blocks: block [b] of the D-state's table holds a grant; the payload sits [hdr] bytes in, with room for [n]
    bytes *)
Definition grant_atA (hdr : Z) (L : N -> option ablk3) (b : N) (ptr n : Z) : Prop :=
  exists blk, L b = Some blk /\ ptr = snd (fst blk) + hdr /\ ptr + n <= snd (fst blk) + snd blk.
Definition ogrant_atA (hdr : Z) (L : N -> option ablk3) (ob : option N) (ptr n : Z) : Prop :=
  match ob with Some b => grant_atA hdr L b ptr n | None => ptr = 0 end.

(** *** a gz header pointer (U's gzh_addr, restated): id 0 is Z_NULL, a nonzero id is positive and the header-id map
    files it under a non-NULL address *)
Definition gzh_addrA (HA : Z -> option Z) (id a : Z) : Prop :=
  if id =? 0 then a = 0 else 0 < id /\ HA id = Some a /\ 0 < a < 2^64.

(** *** the z_stream at [pv] between two calls (U's zsrep_hz with the message relation [mok]): state = [S], the hooks,
    opaque = 0, the counters / msg / data_type / adler of [z]; next_in / avail_in / next_out / avail_out / reserved are
    whatever the last call left; 8-aligned and far from the top of the address space *)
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

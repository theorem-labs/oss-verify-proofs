(*                       SITE zlibVersion_seg_r2, the ASan+UBSan (AU) twin (        R3,    ,     ;                                 ;
              's word       ) of                                       (         ,         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2 (tree path D17b/DUAU/Tr2/Sites/zlibVersion_seg_r2.v).
   11-15             DU statement                      l.98 (zlibVersion_seg); the 11-15 AU arm walked zlibVersion inline
   (      Both/DUA/Sp/A_tr_IAW.v tr_I0A, four zsteps), so there is no 11-15 AU statement to carry; this is the DU statement
   in the AU walk form (LibA/ExecF.evtF over the footprint RNG, as the 11-15 AU leaves zlibCompileFlags_segA / compressBound_segA
   state theirs), on DAUImg.psegs. r2 AU pin 82286177 (symbol + offset): zlibVersion+0x0 auipc a0 ; +0x4 add a0,a0,96 ; +0x8 ret,
   the same three instructions as the UBSan pin; the auipc/add result is the string "1.4" of zutil.c, AddrAU.d_zutil____str__9
   (AddrAU.p_zlibVersion__0 is the auipc half alone, 96 below it). Nothing stronger.
   USE (an AU arm row): Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt. Proof: zlibVersion_seg_r2_proof.v here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
Open Scope Z_scope.

Definition A_ZLIBVERSION : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zlibVersion.
Definition A_ZVERSION : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__9.   (** the version string "1.4" *)

Definition zlibVersion_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A_ZVERSION) x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 A_ZLIBVERSION) fc None m
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of             (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(* pc-inflate (ASan (B),           ): the read-only range of the set-16 dsl ASan image that the inflate-side walks read
   through the ROM (the static tables), as J6U/InflRod6's ROD6_LO / ROD6_HI / rod6_clear on U. The bounds are        's
   (IfSpec6a,       ): ROD6a_HI is the end of .rodata, not U's a___init_ssp_1, since on ASan the shadow variable's
   .got slot lies in the RW / RELRO load and shbase_ok states it rw_cells. Shared by inflate_fast (J6A/IfSpec6a) and
   inflate_table (J6A/Callee6ia). *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Local Open Scope Z_scope.

Definition ROD6a_LO : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo.
Definition ROD6a_HI : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.sec_rodata_hi.
Definition rod6a_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6a_LO <= bv_unsigned x < ROD6a_HI -> mem x = None.

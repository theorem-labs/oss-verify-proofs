(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (          P1, claim                         ): AddrAU names by                    the 11-15 AddrA aliases
   d_inflate__fixedtables__* / d_infback__fixedtables__* (:= d_lenfix / d_distfix, 11-15 AddrA l.14783-14786) -> AddrAU
   d_lenfix / d_distfix; names only AddrAUo defines (struct size / offsets,           G1) -> AddrAUo. *)
(* b2 (                ), seat of             ,             the both image's edition of                (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        IfSpec6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): the ASan twin of              , inflate_fast's call contract on the set-16
   dsl ASan image: IfSpeca's inflate_fast_spec_at at s6a_segs, with every address from DUA/AddrAU.
   - LFIX6a / DFIX6a: inflate.c's fixed tables (2048 / 128 bytes of codes, each followed by its ASan redzone);
   - ROD6a_LO / ROD6a_HI: the image's base up to the end of .rodata. NOT U's choice (ROD6_HI = the .got datum
     __init_ssp_1): on ASan the .got slot of the shadow variable (       ) is in the RW LOAD segment (        ..)
     and shbase_ok states it as rw_cells, so a read-only range reaching into the .got would contradict shbase_ok.
     inflate_fast reads only .rodata (the fixed tables) through the ROM;
   - IMG6a_TOP: the image top (Run.reserved_top). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition A6a_INFLATE_FAST : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast.
Definition LFIX6a : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_lenfix.
Definition DFIX6a : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_distfix.
Definition ROD6a_LO : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo.
Definition ROD6a_HI : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.sec_rodata_hi.
Definition IMG6a_TOP : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi.

Definition inflate_fast_spec6a : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpeca.inflate_fast_spec_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP A6a_INFLATE_FAST.

(** the read-only layout facts iff_pre asks for, on this image *)
Lemma if6a_RO : 0 <= ROD6a_LO /\ ROD6a_LO <= DFIX6a /\ DFIX6a + 128 <= ROD6a_HI /\ ROD6a_LO <= LFIX6a
  /\ LFIX6a + 2048 <= ROD6a_HI /\ ROD6a_HI <= IMG6a_TOP.
Proof. unfold ROD6a_LO, ROD6a_HI, DFIX6a, LFIX6a, IMG6a_TOP. repeat split; lia. Qed.
End FXG.

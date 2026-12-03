(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Z_irep.v md5                                  over W5R/P/Z_irep.v) on W5V/U/Z_irep.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Z_irep.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_win.   (* [N4] *)
Local Notation usegs := RtImageU.rtu_psegs.
Ltac2 kr_t_Z_irep () := "C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5bkmaxK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState6LENEXTI47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState4DISTC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7DISTEXTI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3isAc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_AsC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview8agree_onc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9isA_cellsC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview>rw_cells_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3isTK47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9isT_cellsC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step8rw_cellsK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4ZL2W8RtImageU9rtu_psegsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5ilensC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_lensC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview4av16C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC47Corelib4Init9Datatypes6lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;av16_lengthC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u16arr_agreeI47Corelib4Init9Datatypes3nat00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5iworkC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState7is_workc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep6icodesC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState8is_codesC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview4av32C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;av32_lengthC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<u32arr_agreeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5munchC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame=disjoint_fromC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Step>rw_cells_boundC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07C:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drepAagree_on_of_munchc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9isA_agreeK46Stdlib9micromega5Tauto8GFormula08C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Frame3ivlI47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9isT_agreeC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep<u16arr_boundC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr05c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep;ilens_agreeC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep;iwork_agreeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr<u32arr_boundc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep<icodes_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4iwinI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=is_window_blkC47Corelib4Init5Logic3notc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5il_AwC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState9is_windowC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview3av8C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr5u8arrK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Arr;u8arr_boundC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview:av8_lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview;u8arr_agreeC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z5ZProg3blkI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3izsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4il_Sc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep>izs_call_cellsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState5icall00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3izqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface8zs_adlerC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface6zs_msgc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep>izs_priv_cellsI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z6ZIface5zstrm00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9izs_agreei:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3IST00c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5iarrsc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep7ilay_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5U1U7Z_dview<agree_on_subk:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep3IST01c:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep:iag_blocksc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5IREPqc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9izq_agreec:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9IST_agreeK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Malloc<MallocBlocks5blockC46Stdlib5Lists4List9in_or_appC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec4Prog4bptrC47Corelib4Init9Datatypes3appc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep8zr_i_defC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Mem2waC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z7ZTaintI4IRELC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z@RefInflateSafeTY3ATYc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep5PATIqC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z8ZApiInst4iz_zc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep7ist_layC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep6blk_okC:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5V1U6Z_drep5apartC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Malloc<Malloc_iface8in_blockc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep9iblk_listC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Malloc<MallocBlocks8blk_addrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees6Malloc<MallocBlocks8blk_sizeI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC47Corelib4Init5Logic3iffc:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep;IREPq_agreeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC56Stdlib6ZArith6BinInt1Z6moduloK46Stdlib9micromega=RingMicromega3Op205I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z8ZApiInst7istream00I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1Z<InflateState=inflate_state00i:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3W5W1U6Z_irep4ilay00K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell05C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib3Tac?rw_cells_forgetI99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Cells4cell00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition Z_LENFIX : Z := (symaddr Symbols.Ubsan.s_lenfix).
Definition Z_DISTFIX : Z := (symaddr Symbols.Ubsan.s_distfix).
Definition Z_ORDER : Z := (symaddr Symbols.Ubsan.s_inflate_order).

Notation ZI_SIZE := 7176 (only parsing).
Notation ZI_WIN := 32768 (only parsing).

(* [N4->U] new in W5N *)
Definition iwsz (s : inflate_state) : Z := 2 ^ is_wbits s.
(* [N4->U] new in W5N *)
Lemma iwsz_range : forall s, 8 <= is_wbits s <= 15 -> 256 <= iwsz s <= 32768.
Proof.
  intros s H. unfold iwsz. split.
  - change 256 with (2 ^ 8). apply Z.pow_le_mono_r; lia.
  - change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.
(* [N4->U] new in W5N *)
Lemma iwsz_nonneg : forall s, 0 <= iwsz s.
Proof. intros s. unfold iwsz. apply Z.pow_nonneg. lia. Qed.
Lemma iwsz_nat : forall s, Z.of_nat (Z.to_nat (iwsz s)) = iwsz s.
Proof. intros s. apply Z2Nat.id, iwsz_nonneg. Qed.

(*          entry 6 (MSG 16, "invalid stored block lengths") is .rodata + 81 of the v6 UBSan image; the relay had
   moved it 4 bytes short (it read the tail of another string).  Every other entry checked against the image. *)
Definition Z_IMSGS : list Z :=
  [(symaddr (Symbols.Ubsan.Sec.s_rodata + 0x20c)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2a7)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1a4)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xff)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x302)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x186)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x51)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x13d)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x316)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xa)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x223)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xb2)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x274)%Z);
   (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1f0)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x81)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x24)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2c2)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1b8)%Z);
     (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1f0)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x81)%Z); (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x24)%Z)].
Definition imsg_ptr (k : Z) : Z := if k <? 10 then msg_ptr k else nth (Z.to_nat (k - 10)) Z_IMSGS 0.

Record ilay : Type := mkIL {
  il_S : Z;
  il_As : Z;
  il_Aw : Z;
  il_NI : Z;
  il_NO : Z
}.

Definition cp_addr (L : ilay) (p : codeptr) : Z :=
  match p with CDyn ofs => il_As L + 1384 + 4 * ofs | CLenfix => Z_LENFIX | CDistfix => Z_DISTFIX end.

Definition win_addr (L : ilay) (wb : option ZProg.blk) : Z :=
  match wb with Some _ => il_Aw L | None => 0 end.

(* [N4->U] definition merged *)
Definition ilay_ok (L : ilay) (s : inflate_state) : Prop :=
  blk_ok (il_As L) ZI_SIZE
  /\ (is_window_blk s <> None -> blk_ok (il_Aw L) (iwsz s) /\ apart (il_As L) ZI_SIZE (il_Aw L) (iwsz s)).   (* [N4] *)

Section Groups.
Variables (m m' : mem) (L : ilay) (s : inflate_state).

Definition isA_cells : list cell :=
  [C8 (wz (il_S L));
   C4 (wz (is_mode s)); C4 (wz (is_last s)); C4 (wz (is_wrap s)); C4 (wz (is_reqwrap s));   (* [N4 at 1.4] W5N's cell (route Z's zlib-only U had 5) *)
   C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);
   C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s));
   C4 (wz (is_reqbits s)); C4 (wz (is_wbits s));   (* [N4 at 1.4] W5N's cell (route Z's zlib-only U had 15) *) C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);
   C8 (wz (win_addr L (is_window_blk s)));
   C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
   C8 (wz (cp_addr L (is_lencode s))); C8 (wz (cp_addr L (is_distcode s)));
   C4 (wz (is_lenbits s)); C4 (wz (is_distbits s)); C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s));
   C8 (wz (il_As L + 1384 + 4 * is_next s))].
Definition isA : Prop := rw_cells usegs m (il_As L) isA_cells.

Definition isT_cells (pad : list byte) : list cell :=
  [C4 (wz (is_sane s)); C4 (wz (is_back s)); C4 (wz (is_was s)); CB 4 pad].
Definition isT : Prop := exists pad, rw_cells usegs m (il_As L + 7160) (isT_cells pad).

Definition ilens : Prop := u16arr usegs m (il_As L + 168) (av16 (is_lens s) 320).
Definition iwork : Prop := u16arr usegs m (il_As L + 808) (av16 (is_work s) 288).
Definition icodes : Prop := u32arr usegs m (il_As L + 1384) (av32 (is_codes s) 1444).
Definition iwin : Prop :=
  match is_window_blk s with Some _ => u8arr usegs m (il_Aw L) (av8 (is_window s) (iwsz s)) | None => True end.   (* [N4] *)
End Groups.

(* [N4->U] definition merged *)
Definition iarrs (s : inflate_state) : Prop :=
  arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
  /\ (is_window_blk s <> None -> arr_len (is_window s) = iwsz s).   (* [N4] *)

Record IST (m : mem) (L : ilay) (s : inflate_state) : Prop := mkIST {
  ist_A : isA m L s;
  ist_T : isT m L s;
  ist_lens : ilens m L s;
  ist_work : iwork m L s;
  ist_codes : icodes m L s;
  ist_win : iwin m L s;
  ist_arrs : iarrs s;
  ist_lay : ilay_ok L s
}.

Definition izs_priv_cells (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (imsg_ptr msg)); C8 (wz (il_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
   C4 dt; CB 4 p3; C8 (wz adler); C8 resv].

Definition izs_call_cells (L : ilay) (c : icall) (p1 p2 : list byte) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (il_NI L + ic_next_in c)); C4 (wz (ic_avail_in c)); CB 4 p1; C8 (wz (ic_total_in c));
   C8 (wz (il_NO L + ic_next_out c)); C4 (wz (ic_avail_out c)); CB 4 p2; C8 (wz (ic_total_out c))]
  ++ izs_priv_cells L (ic_msg c) (ic_adler c) dt p3 resv.
Definition izs (m : mem) (L : ilay) (c : icall) : Prop :=
  exists p1 p2 dt p3 resv, rw_cells usegs m (il_S L) (izs_call_cells L c p1 p2 dt p3 resv).

Definition izq (m : mem) (L : ilay) (z : zstrm) : Prop :=
  exists dt p3 resv, rw_cells usegs m (il_S L + 48) (izs_priv_cells L (zs_msg z) (zs_adler z) dt p3 resv).

Definition IREP (m : mem) (L : ilay) (s : inflate_state) (c : icall) : Prop := izs m L c /\ IST m L s.
Definition IREPq (m : mem) (L : ilay) (s : inflate_state) (z : zstrm) : Prop := izq m L z /\ IST m L s.

(* [rt-lineage, pc-inflate 11-11] the back-pointer bound lives here, as in the round trip's 1.3.1 W5U/U/Z_irep
   (cv2 kept it in Z_infl_defs); same bodies. *)
(* [N4->U] new in W5N *)
Definition PATIq0 (s : inflate_state) : Prop :=   (* [N6] was PATIq: a stream outside a gzip header *)
  (is_wrap s = 0 \/ is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7)   (* [N6] zlib, gzip, auto-detect (was is_wrap s = 5); [N7] raw 0 *)
  /\ (8 <= is_wbits s <= 15   (* [N4] was is_wbits s = 15 *)
      (* [N4] the header window 0 (inflateInit2_ windowBits 0): no window yet; wbits 0 before the zlib header, or a failed
         header (BAD) with wbits 0 or the header's own 16..23 *)
      \/ (is_wrap s <> 0 /\ is_flags s = -1 /\ is_window_blk s = None /\ is_wsize s = 0   (* [N4b] every wrap 5..7 ([N6] was zlib only); [N7] not raw *)
          /\ ((is_mode s = HEAD /\ is_wbits s = 0) \/ (is_mode s = BAD /\ (is_wbits s = 0 \/ 16 <= is_wbits s <= 23)))))
  /\ is_head s = 0
  /\ (((is_flags s = 0 \/ ((0 < is_flags s < 65536 /\ Z.land (is_flags s) 255 = 8 /\ Z.land (is_flags s) 57344 = 0)
                           /\ 0 <= is_check s < 2^32))   (* [N6] FL0 *)
       \/ (is_wrap s = 0 /\ is_flags s = -1))   (* [N7] raw keeps the flags -1 (Zg_infl_defs.FLW) *)
      \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)))
  /\ ~ (FLAGS <= is_mode s <= HCRC)

  /\ (is_last s = 0 \/ is_last s = 1) /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256).

(** [N6] a gzip stream that stopped inside its header (an inflate call can return there when its input runs out), or
    failed there (BAD, the flags word possibly a bad header's): wrap 6 / 7, mode FLAGS..HCRC or BAD, the flags a gzip
    header's past FLAGS, the check a crc32 value, and at FLAGS 0 or 8 saved bits (FLAGS's NEEDBITS 16 then ends at
    exactly 16, so flags := hold fits in 16 bits) *)
Definition PATIqh (s : inflate_state) : Prop :=
  (is_wrap s = 6 \/ is_wrap s = 7)
  /\ 8 <= is_wbits s <= 15
  /\ is_head s = 0
  /\ ((FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
  /\ (is_mode s = FLAGS \/ is_mode s = BAD
      \/ (0 < is_flags s < 65536 /\ Z.land (is_flags s) 255 = 8 /\ Z.land (is_flags s) 57344 = 0))
  /\ 0 <= is_check s < 2^32
  /\ (is_mode s = FLAGS -> is_bits s = 0 \/ is_bits s = 8)
  /\ (is_last s = 0 \/ is_last s = 1) /\ (is_havedict s = 0 \/ is_havedict s = 1)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256).

Definition bkmax (m : Z) : Z :=
  if m =? LENEXT then 510 else if m =? DIST then 525 else if m =? DISTEXT then 1035 else 1050.
Definition bk_ok (s : inflate_state) : Prop := -1 <= is_back s <= bkmax (is_mode s).
Lemma bkmax_range : forall m, 510 <= bkmax m <= 1050.
Proof.
  intros m. unfold bkmax.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

(** [N6] the statement's per-call state predicate: outside a gzip header (PATIq0, the N4 predicate), or inside one *)
(* [U] (pc-inflate                  )        's hand merge restored: W5N's PATIq with W5V's bk_ok. The UBSan inflate
   needs state->back bounded (its signed adds to back are checked). My w5w-relayout took the world's PATIq without it;
   every W5W consumer (Zg_inflate_glue, Zr_inflate_top_rgM, Zr_inflate_ok_rgM, Zr_iinit, Zn_iinit_wb) states [U]. *)
Definition PATIq (s : inflate_state) : Prop := (PATIq0 s \/ PATIqh s) /\ bk_ok s.

Section Frame.
Variables (m m' : mem) (L : ilay) (s : inflate_state).

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma isA_agree : isA m L s -> agree_on (il_As L) (il_As L + 168) m m' -> isA m' L s.
Proof. intros H AG. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma isT_agree : isT m L s -> agree_on (il_As L + 7160) (il_As L + 7160 + 16) m m' -> isT m' L s.
Proof. intros (pad & H) AG. exists pad. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ilens_agree : ilens m L s -> agree_on (il_As L + 168) (il_As L + 168 + 640) m m' -> ilens m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length. exact AG. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma iwork_agree : iwork m L s -> agree_on (il_As L + 808) (il_As L + 808 + 576) m m' -> iwork m' L s.
Proof. intros H AG. apply (u16arr_agree m); [exact H|]. rewrite av16_length. exact AG. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma icodes_agree : icodes m L s -> agree_on (il_As L + 1384) (il_As L + 1384 + 5776) m m' -> icodes m' L s.
Proof. intros H AG. apply (u32arr_agree m); [exact H|]. rewrite av32_length. exact AG. Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma isA_munch : forall W, isA m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_As L) 168 -> isA m' L s.
Proof.
  intros W H MU WM D. apply isA_agree; [exact H|]. pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma isT_munch : forall W, isT m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_As L + 7160) 16 -> isT m' L s.
Proof.
  intros W H MU WM D. apply isT_agree; [exact H|]. destruct H as (pad & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma ilens_munch : forall W, ilens m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_As L + 168) 640 -> ilens m' L s.
Proof.
  intros W H MU WM D. apply ilens_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma iwork_munch : forall W, iwork m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_As L + 808) 576 -> iwork m' L s.
Proof.
  intros W H MU WM D. apply iwork_agree; [exact H|]. pose proof (u16arr_bound m _ _ H) as B. rewrite av16_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
(* [N4->U] *)
Lemma icodes_munch : forall W, icodes m L s -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_As L + 1384) 5776 -> icodes m' L s.
Proof.
  intros W H MU WM D. apply icodes_agree; [exact H|]. pose proof (u32arr_bound usegs m _ _ H) as B. rewrite av32_length in B.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.
Lemma iwin_munch : forall W, iwin m L s -> munch W m m' -> wmono usegs m m' ->
  (is_window_blk s <> None -> disjoint_from W (il_Aw L) (iwsz s)) -> iwin m' L s.   (* [N4] *)
Proof.
  intros W H MU WM D. unfold iwin in *. destruct (is_window_blk s) eqn:E; [|exact I].
  apply (u8arr_agree m); [exact H|]. pose proof (u8arr_bound usegs m _ _ H) as B. rewrite av8_length in *.
  rewrite iwsz_nat in *.   (* [N4] *)
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| apply D; discriminate].
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma izs_agree : forall c, izs m L c -> agree_on (il_S L) (il_S L + 112) m m' -> izs m' L c.
Proof. intros c (p1 & p2 & dt & p3 & resv & H) AG. exists p1, p2, dt, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.
Lemma izq_agree : forall z, izq m L z -> agree_on (il_S L + 48) (il_S L + 48 + 64) m m' -> izq m' L z.
Proof. intros z (dt & p3 & resv & H) AG. exists dt, p3, resv. apply (rw_cells_agree m); [exact H| exact AG]. Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma izs_munch : forall W c, izs m L c -> munch W m m' -> wmono usegs m m' -> disjoint_from W (il_S L) 112 -> izs m' L c.
Proof.
  intros W c H MU WM D. apply izs_agree; [exact H|]. destruct H as (p1 & p2 & dt & p3 & resv & H). pose proof (rw_cells_bound usegs m _ _ H) as B.
  match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

(* [N4->U] definition merged *)
Definition iag_blocks : Prop :=
  agree_on (il_As L) (il_As L + ZI_SIZE) m m' /\ (is_window_blk s <> None -> agree_on (il_Aw L) (il_Aw L + iwsz s) m m').   (* [N4] *)

(* [N4->U] *)
Lemma IST_agree : IST m L s -> iag_blocks -> IST m' L s.
Proof.
  intros [HA HT Hl Hw Hc Hwin Harr Hlay] (A0 & A1).
  assert (G : forall lo hi, il_As L <= lo -> hi <= il_As L + 7176 -> agree_on lo hi m m') by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply isA_agree; [assumption| apply G; lia].
  - apply isT_agree; [assumption| apply G; lia].
  - apply ilens_agree; [assumption| apply G; lia].
  - apply iwork_agree; [assumption| apply G; lia].
  - apply icodes_agree; [assumption| apply G; lia].
  - unfold iwin in *. destruct (is_window_blk s) eqn:E; [|exact I].
    apply (u8arr_agree m); [exact Hwin|]. rewrite av8_length, iwsz_nat. apply A1. discriminate.   (* [N4] *)
  - assumption.
  - assumption.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma IREPq_agree : forall z, IREPq m L s z -> iag_blocks -> agree_on (il_S L + 48) (il_S L + 112) m m' -> IREPq m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply izq_agree; [exact Z|]| apply IST_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
End Frame.

(* [N4->U] definition merged *)
(* [N4] the window block's size is a parameter (the stream's 1 << wbits) *)
Definition iblk_list (w : option bptr) (Aw Wn : Z) (sp_ : bptr) (As : Z) : list block :=
  match w with Some wp => [(wp, Aw, Wn)] | None => [] end ++ [(sp_, As, ZI_SIZE)].

(* [N4->U] definition merged *)
Definition zr_i_def (m : mem) (S : Z) (LBz : list block) (x : istream) : Prop :=
  exists (s_a : inflate_state) (L : ilay) (w : option bptr) (sp_ : bptr),
    il_S L = S
    /\ LBz = iblk_list w (il_Aw L) (iwsz s_a) sp_ (il_As L)   (* [N4] *)
    /\ (w = None <-> is_window_blk s_a = None)
    /\ IREPq m L s_a (iz_z x)
    /\ IREL s_a x
    /\ ATY s_a
    /\ PATIq s_a.

(* [N4->U] *)
Lemma zr_i_def_frame : forall m m' S LBz x, zr_i_def m S LBz x ->
  (forall a, 0 <= a < 2^64 -> (S + 48 <= a < S + 112 \/ in_block LBz a) ->
     m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None)) ->
  zr_i_def m' S LBz x.
Proof.
  intros m m' S LBz x (s_a & L & w & sp_ & ES & EL & HW & HR & HI & HRe & HP) AG.
  exists s_a, L, w, sp_. repeat (split; [assumption|]). split; [|repeat (split; [assumption|]); assumption].
  pose proof HR as [HZ HS]. pose proof (ist_lay _ _ _ HS) as [(s1 & _ & s2 & _) HLW].
  apply (IREPq_agree m); [exact HR| |].
  - split.
    + intros a Ha. apply AG; [lia|]. right. subst LBz. exists (sp_, il_As L, 7176). split.
      * unfold iblk_list. apply in_or_app. right. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
    + intros NE. destruct (HLW NE) as [(w1 & _ & w2 & _) _]. destruct w as [wp|]; [|exfalso; apply NE; apply HW; reflexivity].
      intros a Ha. apply AG; [lia|]. right. subst LBz. exists (wp, il_Aw L, iwsz s_a). split.   (* [N4] *)
      * unfold iblk_list. apply in_or_app. left. left. reflexivity.
      * unfold blk_addr, blk_size. cbn [fst snd]. lia.
  - destruct HZ as (dt & p3 & resv & HZ). pose proof (rw_cells_bound usegs m _ _ HZ) as B.
    match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.
    intros a Ha. apply AG; [lia|]. left. lia.
Qed.

(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma zr_i_def_stream : forall m S LBz x, zr_i_def m S LBz x -> exists j : list byte, rw_cells usegs m (S + 48) [CB 64 j].
Proof.
  intros m S LBz x (s_a & L & w & sp_ & ES & _ & _ & [(dt & p3 & resv & HZ) _] & _). subst S.
  destruct (rw_cells_forget usegs m _ _ HZ) as (j & Hj). exists j. exact Hj.
Qed.

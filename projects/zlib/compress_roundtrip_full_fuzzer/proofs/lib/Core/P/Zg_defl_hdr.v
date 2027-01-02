(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 97675e1a3ba2e0b056bdaed1ee425473 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface ubsan_halts.W5U.U.Z_slow_model
  Core.P.Z_slow_kit ubsan_halts.P.Z_defl_model Core.P.Z_defl_kit Core.P.Z_defl_arms Core.P.Z_defl_put4
  Core.P.Z_flushpend Core.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition hflags (X : deflate_state) : Z :=
  if ds_level X <? 2 then 0 else if ds_level X <? 6 then 1 else if ds_level X =? 6 then 2 else 3.
Definition hb0 (f : Z) : Z := if f =? 0 then 1 else if f =? 1 then 94 else if f =? 2 then 156 else 218.
Definition hb1 (f : Z) : Z := if f =? 0 then 63 else if f =? 1 then 125 else if f =? 2 then 187 else 249.

Lemma hflags_range : forall X, hflags X = 0 \/ hflags X = 1 \/ hflags X = 2 \/ hflags X = 3.
Proof. intros X. unfold hflags. destruct (_ <? 2); [tauto|]. destruct (_ <? 6); [tauto|]. destruct (_ =? 6); tauto. Qed.

Lemma zhdr_eqg : forall s, ds_w_bits s = 15 -> 0 <= ds_strategy s <= 1 ->
  zhdr_st s =
  (let s2 := put_byte (put_byte s 120) (if ds_strstart s =? 0 then hb0 (hflags s) else hb1 (hflags s)) in
   let s3 := if ds_strstart s =? 0 then s2 else put_adler s2 in
   set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE).
Proof.
  intros s WB SG. unfold zhdr_st. rewrite WB.
  replace (Z_HUFFMAN_ONLY <=? ds_strategy s) with false by (symmetry; apply Z.leb_gt; unfold Z_HUFFMAN_ONLY; lia). cbn [orb].
  replace (if ds_level s <? 2 then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3) with (hflags s) by reflexivity.
  destruct (hflags_range s) as [E|[E|[E|E]]]; rewrite E; cbv zeta;
    change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s);
    destruct (ds_strstart s =? 0); cbn [negb]; cbv beta iota; unfold hb0, hb1; cbn [Z.eqb Pos.eqb];
    [ change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 0 6)) with 30720;
      change (30720 + (31 - 30720 mod 31)) with 30721; unfold putShortMSB; change (Z.shiftr 30721 8) with 120; change (Z.land 30721 255) with 1; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 0 6)) with 30720;
      change (Z.lor 30720 PRESET_DICT + (31 - Z.lor 30720 PRESET_DICT mod 31)) with 30783; unfold put_adler; unfold putShortMSB at 5;
      change (Z.shiftr 30783 8) with 120; change (Z.land 30783 255) with 63; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 1 6)) with 30784;
      change (30784 + (31 - 30784 mod 31)) with 30814; unfold putShortMSB; change (Z.shiftr 30814 8) with 120; change (Z.land 30814 255) with 94; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 1 6)) with 30784;
      change (Z.lor 30784 PRESET_DICT + (31 - Z.lor 30784 PRESET_DICT mod 31)) with 30845; unfold put_adler; unfold putShortMSB at 5;
      change (Z.shiftr 30845 8) with 120; change (Z.land 30845 255) with 125; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 2 6)) with 30848;
      change (30848 + (31 - 30848 mod 31)) with 30876; unfold putShortMSB; change (Z.shiftr 30876 8) with 120; change (Z.land 30876 255) with 156; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 2 6)) with 30848;
      change (Z.lor 30848 PRESET_DICT + (31 - Z.lor 30848 PRESET_DICT mod 31)) with 30907; unfold put_adler; unfold putShortMSB at 5;
      change (Z.shiftr 30907 8) with 120; change (Z.land 30907 255) with 187; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 3 6)) with 30912;
      change (30912 + (31 - 30912 mod 31)) with 30938; unfold putShortMSB; change (Z.shiftr 30938 8) with 120; change (Z.land 30938 255) with 218; reflexivity
    | change (Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8) (Z.shiftl 3 6)) with 30912;
      change (Z.lor 30912 PRESET_DICT + (31 - Z.lor 30912 PRESET_DICT mod 31)) with 30969; unfold put_adler; unfold putShortMSB at 5;
      change (Z.shiftr 30969 8) with 120; change (Z.land 30969 255) with 249; reflexivity ].
Qed.

Section HDRG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).

End HDRG.

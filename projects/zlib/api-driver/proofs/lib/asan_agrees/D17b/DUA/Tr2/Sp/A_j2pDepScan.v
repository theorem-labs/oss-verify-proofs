(* r2 port (             , claim                      ;                        ;            brief          ),            
   from 11-15 tree A1 D17b/DUA/Sp/A_j2pDepScan.v 5a310edd (0 replay lines) to its r2 home D17b/DUA/Tr2/Sp (       path
   rule: image-dependent). Every 11-15 name is kept (   ); the image is r2's (D17b/DUA/Tr2/AsanW/AImg).
   STATEMENT CHANGES (r2 image values, by AddrA name, no image literal): segment 3's bounds [       ,         ) are
   [AddrA.seg3_lo, AddrA.img_hi) (r2 AImg.a_find_segment_1's terms); the depot table's base         and end         (= base
   + 4 MiB) are AddrA.d__ZN11__sanitizerL8theDepotE (= r2 ADepot.TAB) and that + 2 ^ 22; the size 4194304 is 2 ^ 22.
   PROOF CHANGE (     no sentence over 2 s): tab_scan was ONE kernel VM run over the 4 MiB (about 70 s). Here the table's
   bytes are checked with hex_byte_at's own terms (zbyte: the index bound and both hex digits 0), in 64 pieces of 128
   blocks of 512 bytes (tab_p00 .. tab_p63, each one kernel VM check of about 0.6 s); tab_byte / tab_s3z carry the pieces
   to s3z, and allz_pos_of (the converse of allz_pos_ok) gives tab_scan. No Uint63 / PrimString specification lemma is
   used: zbyte's tests are the very boolean terms hex_byte_at branches on. seg3_find rewrites the five segment tests
   AImg.a_find_segment_1 branches on (the 11-15 proof destructed eight literal tests). *)
(*              (               )            D17b/DUA/Sp/A_j2pDepScan.v r0, MADE at the DELIVERED ASan image, over
                                                               (book tree                    ) through the Orig to D17b
   path transform (c_d17_lib         ); the scan is over the image's segment 3 (rules                                ) *)
(*            (J2-P,           ): the image's own bytes over the depot's 4 MiB bucket table (ADepot.TAB, .bss in the
   data segment) are zero, all of them: each world's start-up wrote its one bucket word into the overlay. The scan reads
   segment 3's bytes with the spec's own reader (segment_byte_at); [seg3_rom] / [seg3_wview] link it to seg_rom and to
   the writable view. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Uint63.
From Stdlib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation seg3 :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.World.Tgt_checksum_fuzzer_dsl_asan.Tgt_checksum_fuzzer_dsl_asan_segment_003.

(** segment 3 (rw, [AddrA.seg3_lo, AddrA.img_hi)): its byte at a is zero *)
Definition s3z (a : Z) : bool :=
  match segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrA.seg3_lo)) with
  | Some b => Z.eqb (bv_unsigned b) 0
  | None => false
  end.
(** every byte of [a, a + p) *)
Fixpoint allz_pos (p : positive) (a : Z) : bool :=
  match p with
  | xH => s3z a
  | xO q => allz_pos q a && allz_pos q (a + Zpos q)
  | xI q => s3z a && allz_pos q (a + 1) && allz_pos q (a + 1 + Zpos q)
  end.

Lemma allz_pos_ok : forall p a, allz_pos p a = true -> forall i, 0 <= i < Zpos p -> s3z (a + i) = true.
Proof.
  induction p as [q IH | q IH |]; intros a H i Hi; cbn [allz_pos] in H.
  - rewrite Pos2Z.inj_xI in Hi. apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
    destruct (Z.eq_dec i 0) as [->|N0]; [rewrite Z.add_0_r; exact H0|].
    destruct (Z_lt_le_dec i (1 + Zpos q)) as [Lq|Gq].
    + replace (a + i) with (a + 1 + (i - 1)) by ring. apply IH; [exact H1 | lia].
    + replace (a + i) with (a + 1 + Zpos q + (i - 1 - Zpos q)) by ring. apply IH; [exact H2 | lia].
  - rewrite Pos2Z.inj_xO in Hi. apply andb_prop in H as [H1 H2].
    destruct (Z_lt_le_dec i (Zpos q)) as [Lq|Gq].
    + apply IH; [exact H1 | lia].
    + replace (a + i) with (a + Zpos q + (i - Zpos q)) by ring. apply IH; [exact H2 | lia].
  - assert (i = 0) by lia. subst i. rewrite Z.add_0_r. exact H.
Qed.

(* r2 port: the converse of allz_pos_ok (tab_scan is derived from the per-byte facts, not computed in one run) *)
Lemma allz_pos_of : forall p a, (forall i, 0 <= i < Zpos p -> s3z (a + i) = true) -> allz_pos p a = true.
Proof.
  induction p as [q IH | q IH |]; intros a H; cbn [allz_pos].
  - rewrite Pos2Z.inj_xI in H. apply andb_true_intro; split; [apply andb_true_intro; split|].
    + rewrite <- (Z.add_0_r a). apply H. lia.
    + apply IH. intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by ring. apply H. lia.
    + apply IH. intros i Hi. replace (a + 1 + Zpos q + i) with (a + (1 + Zpos q + i)) by ring. apply H. lia.
  - rewrite Pos2Z.inj_xO in H. apply andb_true_intro; split.
    + apply IH. intros i Hi. apply H. lia.
    + apply IH. intros i Hi. replace (a + Zpos q + i) with (a + (Zpos q + i)) by ring. apply H. lia.
  - rewrite <- (Z.add_0_r a). apply H. lia.
Qed.

Lemma seg3_find : forall a, AddrA.seg3_lo <= a < AddrA.img_hi -> find_segment asegs a 1 = Some seg3.
Proof.
  intros a Ha. rewrite AImg.a_find_segment_1 by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrA.seg0_hi)) by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrA.seg1_hi)) by lia.
  rewrite (proj2 (Z.leb_gt (a + 1) AddrA.seg2_hi)) by lia.
  rewrite (proj2 (Z.leb_le AddrA.seg3_lo a)) by lia.
  rewrite (proj2 (Z.leb_le (a + 1) AddrA.img_hi)) by lia.
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma seg3_rom : forall a, AddrA.seg3_lo <= a < AddrA.img_hi ->
  seg_rom asegs (wa a) = segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrA.seg3_lo)).
Proof.
  intros a Ha. unfold seg_rom, memory_read. rewrite wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (seg3_find a Ha).
  replace (seg_readable seg3) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base seg3)) with AddrA.seg3_lo by (vm_compute; reflexivity).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _); reflexivity.
Qed.

Lemma seg3_wview : forall a, AddrA.seg3_lo <= a < AddrA.img_hi ->
  wview asegs (fun _ => None) (wa a) = segment_byte_at (seg_bytes seg3) (Z.to_N (a - AddrA.seg3_lo)).
Proof.
  intros a Ha. unfold wview. rewrite wa_unsigned by lia. rewrite (seg3_find a Ha).
  replace (seg_writable seg3) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base seg3)) with AddrA.seg3_lo by (vm_compute; reflexivity).
  reflexivity.
Qed.

Lemma s3z_byte : forall a, s3z a = true -> AddrA.seg3_lo <= a < AddrA.img_hi ->
  seg_rom asegs (wa a) = Some (Z_to_bv 8 0) /\ wview asegs (fun _ => None) (wa a) <> None.
Proof.
  intros a H Ha. unfold s3z in H. rewrite (seg3_rom a Ha), (seg3_wview a Ha).
  destruct (segment_byte_at _ _) as [b|]; [|discriminate]. apply Z.eqb_eq in H.
  split; [|discriminate]. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned, H. reflexivity.
Qed.

(** * r2 port: the depot table's bytes, checked in pieces *)
Module DSDflt.
  Import PrimString.
  Definition empty : PrimString.string := ""%pstring.
End DSDflt.
(** segment 3 is ONE hex chunk on r2 *)
Definition chunk3 : PrimString.string := match seg_bytes seg3 with [c] => c | _ => DSDflt.empty end.
Lemma seg3_bytes : seg_bytes seg3 = [chunk3].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk3_bytes : Z.to_N (Uint63.to_Z (PrimString.length chunk3) / 2) = Z.to_N (AddrA.img_hi - AddrA.seg3_lo).
Proof. vm_compute. reflexivity. Qed.

(** byte i of a chunk is a zero byte: hex_byte_at's index bound and both digits' value 0, in hex_byte_at's own terms *)
Definition zbyte (s : PrimString.string) (i : N) : bool :=
  let ci := Uint63.of_Z (Z.of_N (2 * i)) in
  let ci1 := Uint63.of_Z (Z.of_N (2 * i + 1)) in
  andb (Uint63.ltb ci1 (PrimString.length s))
    (andb (N.eqb (hex_nybble (PrimString.get s ci)) 0) (N.eqb (hex_nybble (PrimString.get s ci1)) 0)).
Fixpoint zr (s : PrimString.string) (n : nat) (i : N) {struct n} : bool :=
  match n with O => true | S k => andb (zbyte s i) (zr s k (N.succ i)) end.
Fixpoint zo (s : PrimString.string) (nb : nat) (i : N) {struct nb} : bool :=
  match nb with O => true | S b => andb (zr s 512%nat i) (zo s b (i + 512)%N) end.

Lemma zbyte_ok : forall s i, zbyte s i = true -> hex_byte_at s i = Some (Z_to_bv 8 0).
Proof.
  intros s i H. unfold zbyte in H. cbv zeta in H.
  apply andb_prop in H as [HL H]. apply andb_prop in H as [H0 H1]. apply N.eqb_eq in H0, H1.
  unfold hex_byte_at. cbv zeta. rewrite HL. cbn [orb]. rewrite H0, H1. reflexivity.
Qed.

Lemma zr_ok : forall s n i, zr s n i = true -> forall j, (j < N.of_nat n)%N -> zbyte s (i + j) = true.
Proof.
  intros s n. induction n as [|n IH]; intros i H j Hj; [lia|].
  change (zr s (S n) i) with (andb (zbyte s i) (zr s n (N.succ i))) in H.
  apply andb_prop in H as [H1 H2].
  destruct (N.eq_dec j 0) as [->|NZ].
  - rewrite N.add_0_r. exact H1.
  - replace (i + j)%N with (N.succ i + (j - 1))%N by lia. apply IH; [exact H2 | lia].
Qed.

Lemma zo_ok : forall s nb i, zo s nb i = true -> forall j, (j < N.of_nat nb * 512)%N -> zbyte s (i + j) = true.
Proof.
  intros s nb. induction nb as [|nb IH]; intros i H j Hj; [lia|].
  change (zo s (S nb) i) with (andb (zr s 512%nat i) (zo s nb (i + 512)%N)) in H.
  apply andb_prop in H as [H1 H2].
  destruct (N.lt_ge_cases j 512) as [L|G].
  - apply (zr_ok s 512 i H1 j). change (N.of_nat 512) with 512%N. exact L.
  - replace (i + j)%N with (i + 512 + (j - 512))%N by lia. apply IH; [exact H2 | lia].
Qed.

(** the table's first byte, relative to segment 3 *)
Definition TOFF : N := Z.to_N (AddrA.d__ZN11__sanitizerL8theDepotE - AddrA.seg3_lo).

Lemma tab_p00 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 0)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p01 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 1)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p02 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 2)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p03 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 3)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p04 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 4)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p05 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 5)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p06 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 6)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p07 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 7)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p08 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 8)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p09 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 9)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p10 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 10)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p11 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 11)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p12 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 12)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p13 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 13)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p14 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 14)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p15 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 15)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p16 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 16)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p17 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 17)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p18 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 18)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p19 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 19)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p20 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 20)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p21 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 21)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p22 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 22)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p23 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 23)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p24 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 24)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p25 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 25)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p26 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 26)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p27 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 27)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p28 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 28)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p29 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 29)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p30 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 30)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p31 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 31)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p32 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 32)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p33 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 33)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p34 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 34)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p35 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 35)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p36 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 36)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p37 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 37)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p38 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 38)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p39 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 39)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p40 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 40)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p41 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 41)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p42 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 42)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p43 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 43)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p44 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 44)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p45 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 45)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p46 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 46)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p47 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 47)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p48 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 48)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p49 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 49)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p50 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 50)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p51 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 51)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p52 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 52)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p53 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 53)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p54 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 54)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p55 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 55)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p56 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 56)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p57 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 57)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p58 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 58)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p59 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 59)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p60 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 60)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p61 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 61)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p62 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 62)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tab_p63 : zo chunk3 128 (TOFF + 128 * 512 * N.of_nat 63)%N = true. Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma tab_piece : forall k, (k < 64)%nat -> zo chunk3 128 (TOFF + 128 * 512 * N.of_nat k)%N = true.
Proof.
  intros k Hk.
  destruct k as [|k]; [exact tab_p00|].
  destruct k as [|k]; [exact tab_p01|].
  destruct k as [|k]; [exact tab_p02|].
  destruct k as [|k]; [exact tab_p03|].
  destruct k as [|k]; [exact tab_p04|].
  destruct k as [|k]; [exact tab_p05|].
  destruct k as [|k]; [exact tab_p06|].
  destruct k as [|k]; [exact tab_p07|].
  destruct k as [|k]; [exact tab_p08|].
  destruct k as [|k]; [exact tab_p09|].
  destruct k as [|k]; [exact tab_p10|].
  destruct k as [|k]; [exact tab_p11|].
  destruct k as [|k]; [exact tab_p12|].
  destruct k as [|k]; [exact tab_p13|].
  destruct k as [|k]; [exact tab_p14|].
  destruct k as [|k]; [exact tab_p15|].
  destruct k as [|k]; [exact tab_p16|].
  destruct k as [|k]; [exact tab_p17|].
  destruct k as [|k]; [exact tab_p18|].
  destruct k as [|k]; [exact tab_p19|].
  destruct k as [|k]; [exact tab_p20|].
  destruct k as [|k]; [exact tab_p21|].
  destruct k as [|k]; [exact tab_p22|].
  destruct k as [|k]; [exact tab_p23|].
  destruct k as [|k]; [exact tab_p24|].
  destruct k as [|k]; [exact tab_p25|].
  destruct k as [|k]; [exact tab_p26|].
  destruct k as [|k]; [exact tab_p27|].
  destruct k as [|k]; [exact tab_p28|].
  destruct k as [|k]; [exact tab_p29|].
  destruct k as [|k]; [exact tab_p30|].
  destruct k as [|k]; [exact tab_p31|].
  destruct k as [|k]; [exact tab_p32|].
  destruct k as [|k]; [exact tab_p33|].
  destruct k as [|k]; [exact tab_p34|].
  destruct k as [|k]; [exact tab_p35|].
  destruct k as [|k]; [exact tab_p36|].
  destruct k as [|k]; [exact tab_p37|].
  destruct k as [|k]; [exact tab_p38|].
  destruct k as [|k]; [exact tab_p39|].
  destruct k as [|k]; [exact tab_p40|].
  destruct k as [|k]; [exact tab_p41|].
  destruct k as [|k]; [exact tab_p42|].
  destruct k as [|k]; [exact tab_p43|].
  destruct k as [|k]; [exact tab_p44|].
  destruct k as [|k]; [exact tab_p45|].
  destruct k as [|k]; [exact tab_p46|].
  destruct k as [|k]; [exact tab_p47|].
  destruct k as [|k]; [exact tab_p48|].
  destruct k as [|k]; [exact tab_p49|].
  destruct k as [|k]; [exact tab_p50|].
  destruct k as [|k]; [exact tab_p51|].
  destruct k as [|k]; [exact tab_p52|].
  destruct k as [|k]; [exact tab_p53|].
  destruct k as [|k]; [exact tab_p54|].
  destruct k as [|k]; [exact tab_p55|].
  destruct k as [|k]; [exact tab_p56|].
  destruct k as [|k]; [exact tab_p57|].
  destruct k as [|k]; [exact tab_p58|].
  destruct k as [|k]; [exact tab_p59|].
  destruct k as [|k]; [exact tab_p60|].
  destruct k as [|k]; [exact tab_p61|].
  destruct k as [|k]; [exact tab_p62|].
  destruct k as [|k]; [exact tab_p63|].
  lia.
Qed.

Lemma tab_byte : forall j, (j < 2 ^ 22)%N -> zbyte chunk3 (TOFF + j) = true.
Proof.
  intros j Hj. change (2 ^ 22)%N with (128 * 512 * 64)%N in Hj.
  assert (E : j =(128 * 512 * (j / (128 * 512)) + j mod (128 * 512))%N) by (apply N.Div0.div_mod).
  assert (R : (j mod (128 * 512) < 128 * 512)%N) by (apply N.mod_lt; discriminate).
  assert (K : (N.to_nat (j / (128 * 512)) < 64)%nat).
  { assert ((j / (128 * 512) < 64)%N) by (apply N.Div0.div_lt_upper_bound; exact Hj). lia. }
  pose proof (tab_piece _ K) as P. rewrite N2Nat.id in P.
  pose proof (zo_ok chunk3 128 _ P (j mod (128 * 512))) as Z0.
  change (N.of_nat 128) with 128%N in Z0.
  rewrite E at 1. rewrite N.add_assoc. exact (Z0 R).
Qed.

Lemma tab_s3z : forall i, 0 <= i < 2 ^ 22 -> s3z (AddrA.d__ZN11__sanitizerL8theDepotE + i) = true.
Proof.
  intros i Hi. change (2 ^ 22) with (128 * 512 * 64) in Hi. unfold s3z. rewrite seg3_bytes. cbn [segment_byte_at]. rewrite chunk3_bytes.
  replace (Z.to_N (AddrA.d__ZN11__sanitizerL8theDepotE + i - AddrA.seg3_lo)) with (TOFF + Z.to_N i)%N
    by (unfold TOFF; lia).
  destruct (N.ltb_spec (TOFF + Z.to_N i) (Z.to_N (AddrA.img_hi - AddrA.seg3_lo))) as [L|L];
    [| exfalso; unfold TOFF in L; lia].
  rewrite (zbyte_ok _ _ (tab_byte (Z.to_N i) ltac:(change (2 ^ 22)%N with (128 * 512 * 64)%N; lia))). reflexivity.
Qed.

(** the whole table [AddrA.d__ZN11__sanitizerL8theDepotE, + 2 ^ 22) (the start-up's bucket word is in the overlay, either
    world's) *)
Lemma tab_scan : allz_pos (2 ^ 22) AddrA.d__ZN11__sanitizerL8theDepotE = true.
Proof.
  apply allz_pos_of. intros i Hi. apply tab_s3z.
  change (Zpos (2 ^ 22)) with (128 * 512 * 64) in Hi. change (2 ^ 22) with (128 * 512 * 64). exact Hi.
Qed.

Lemma tab_img_zero : forall x, AddrA.d__ZN11__sanitizerL8theDepotE <= x < AddrA.d__ZN11__sanitizerL8theDepotE + 2 ^ 22 ->
  seg_rom asegs (wa x) = Some (Z_to_bv 8 0) /\ wview asegs (fun _ => None) (wa x) <> None.
Proof.
  intros x H1. change (2 ^ 22) with (128 * 512 * 64) in H1. apply s3z_byte; [|lia].
  replace x with (AddrA.d__ZN11__sanitizerL8theDepotE + (x - AddrA.d__ZN11__sanitizerL8theDepotE)) by ring.
  apply (allz_pos_ok (2 ^ 22) AddrA.d__ZN11__sanitizerL8theDepotE tab_scan).
  change (Zpos (2 ^ 22)) with (128 * 512 * 64). lia.
Qed.
